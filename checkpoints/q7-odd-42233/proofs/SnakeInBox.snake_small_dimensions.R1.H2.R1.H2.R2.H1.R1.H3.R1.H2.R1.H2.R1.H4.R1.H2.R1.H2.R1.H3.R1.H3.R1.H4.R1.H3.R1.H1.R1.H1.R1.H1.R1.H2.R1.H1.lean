import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1821655 : Store4 := (node (node (node (node (node (lf 286739) (lf 12148170915) (lf 972895731106496662) (lf 3391797)) (node (lf 819742003801809042) (lf 855787295844221082) (lf 6913024035) (lf 3457393)) (node (lf 14966579351) (lf 125907840311491) (lf 1071986469458493610) (lf 125356808634426)) (node (lf 1400875) (lf 100344827939109294114947140) (lf 7986798679) (lf 1400875))) (node (node (lf 1417373) (lf 846776247694688404) (lf 104576584825608357357961290) (lf 3506497)) (node (lf 1269787) (lf 103916399665325) (lf 129757741613220) (lf 3416479)) (node (lf 11476983971) (lf 118211393167559) (lf 130307900350637) (lf 126458199326806)) (node (lf 1053944579064422562) (lf 7449862223) (lf 1711434936395595836) (lf 1053944579064422562))) (node (node (lf 14161191059) (lf 1515577) (lf 6241869853) (lf 3408215)) (node (lf 981886983952621714) (lf 12819325111) (lf 7047274597) (lf 128653061865496)) (node (lf 125906229502117) (lf 119310502125765) (lf 16040911055) (lf 125906229502117)) (node (lf 3288719403) (lf 663625) (lf 3449251) (lf 3288719403))) (node (node (lf 1237015) (lf 101716973658265) (lf 14967070879) (lf 3375461)) (node (lf 14832607389) (lf 6644392003) (lf 15638241481) (lf 119858847760436)) (node (lf 127005875298467) (lf 58829979639883) (lf 958547) (lf 127005875298467)) (node (lf 401455) (lf 981902380672499858) (lf 3211543) (lf 401455)))) (node (node (node (lf 1597603) (lf 12282388627) (lf 5973401673) (lf 3359031)) (node (lf 1253401) (lf 1548349) (lf 107598678076773038304280644) (lf 3359091)) (node (lf 2214846489) (lf 125358017388738) (lf 7315742821) (lf 117661166649416)) (node (lf 10994520702001000833058) (lf 15906480331) (lf 1908921) (lf 10994520702001000833058))) (node (node (lf 148439304618014) (lf 34638307680295) (lf 122610379350219) (lf 3342661)) (node (lf 10404224882845128286226) (lf 103916332482716) (lf 56631493189671) (lf 3539325)) (node (lf 1351717) (lf 127007486173379) (lf 130307430383788) (lf 126459138850916)) (node (lf 4094009381) (lf 13893198023) (lf 1711431637323710524) (lf 4094009381))) (node (node (lf 12013756563) (lf 3825655849) (lf 14832844956) (lf 3211609)) (node (lf 6241361941) (lf 12819292319) (lf 7047274537) (lf 109962437656616)) (node (lf 1026919682631049378) (lf 119310502125705) (lf 7449944145) (lf 1026919682631049378)) (node (lf 7449600047) (lf 1728595) (lf 3178761) (lf 7449600047))) (node (node (lf 47832447049751) (lf 833265998702641304) (lf 6376104017) (lf 3359079)) (node (lf 2214846487) (lf 13624729795) (lf 1049465172316979368) (lf 102266795671606)) (node (lf 1035927981531660455) (lf 129206375243971) (lf 1007715) (lf 1035927981531660455)) (node (lf 11879694504) (lf 103367511432038939215151174) (lf 3424537) (lf 11879694504)))) (node (node (node (lf 145138219417609) (lf 1482805) (lf 1549287205854838808) (lf 3359035)) (node (lf 119307280507017) (lf 4094124085) (lf 107598678076773038304034852) (lf 3506547)) (node (lf 10805821596) (lf 56630151028807) (lf 7315742821) (lf 128656283091016)) (node (lf 102815948431523) (lf 14832738501) (lf 1007723) (lf 102815948431523))) (node (node (lf 13825851550) (lf 93696104730989123407757334) (lf 122610245001371) (lf 3375433)) (node (lf 102814874558611) (lf 4228341807) (lf 108203214755541699262988326) (lf 100065759117336)) (node (lf 55528357437477) (lf 1035941177416278210) (lf 7449960495) (lf 55528357437477)) (node (lf 15906218155) (lf 16040714439) (lf 16040845503) (lf 15906218155))) (node (node (lf 29139004497941) (lf 3825639449) (lf 6376087631) (lf 3318163)) (node (lf 10537361557) (lf 1441185969646010400) (lf 57731139051561) (lf 125355600674856)) (node (lf 56628540203047) (lf 8560262142083443769540) (lf 1657385143260479568) (lf 56628540203047)) (node (lf 11745452199) (lf 6107586627) (lf 3293453) (lf 11745452199))) (node (node (lf 100615582834835) (lf 94905178124558541550600218) (lf 1585318752055656480) (lf 3506535)) (node (lf 86441664369572614550798358) (lf 1613893) (lf 109412288176133265261609034) (lf 119858981978166)) (node (lf 89464347826477860678582280) (lf 129207314800843) (lf 811059) (lf 89464347826477860678582280)) (node (lf 3557187603) (lf 103367511432038939215052822) (lf 3408159) (lf 3557187603)))) (node (node (node (lf 11275534473) (lf 103916265447589) (lf 14564270233) (lf 3375425)) (node (lf 7969714099905612644488) (lf 4094074909) (lf 130307497435301) (lf 3187075)) (node (lf 6644080675) (lf 12027664488512367419458) (lf 893005) (lf 1884262)) (node (lf 129205167055019) (lf 5436465223) (lf 8255266875) (lf 129205167055019))) (node (node (lf 3422724115) (lf 855785096552530070) (lf 990912328639266970) (lf 3162443)) (node (lf 120409073901723) (lf 34638576148527) (lf 127558852591782) (lf 117657945423896)) (node (lf 95119098552483) (lf 1646665) (lf 131407411994831) (lf 95119098552483)) (node (lf 12684992677) (lf 5436465225) (lf 3195139) (lf 12684992677))) (node (node (lf 99516339658901) (lf 12416639157) (lf 52232909938719) (lf 3473761)) (node (lf 12684894365) (lf 5033730115) (lf 128108608659625) (lf 102266661453876)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 1657384043480219696) (lf 127005338443943)) (node (lf 16040452263) (lf 14430134467) (lf 3244303) (lf 16040452263))) (node (node (lf 118209782161559) (lf 103916399583387) (lf 6913040483) (lf 3285391)) (node (lf 10671579287) (lf 55530505183301) (lf 131407546245291) (lf 109963645616186)) (node (lf 8560081976655523119240) (lf 1053962173398212802) (lf 1720498) (lf 8560081976655523119240)) (node (lf 3959840803) (lf 122609976631447) (lf 3424553) (lf 3959840803))))) (node (node (node (node (lf 141841429446674) (lf 12148170899) (lf 999917878962077846) (lf 3424565)) (node (lf 963857191877664914) (lf 855787295844155546) (lf 7181459491) (lf 3482023)) (node (lf 14966841503) (lf 125907840344261) (lf 129758144315562) (lf 126456320278586)) (node (lf 58827831877675) (lf 14027432139) (lf 7986798647) (lf 58827831877675))) (node (node (lf 1679517) (lf 846777897163456660) (lf 104576584825608357357961242) (lf 3522881)) (node (lf 50031738724379) (lf 103916399665309) (lf 1892455) (lf 3441021)) (node (lf 12013854883) (lf 127007486189767) (lf 130307833233612) (lf 128657222615126)) (node (lf 3288703019) (lf 14027448523) (lf 1711434936395464764) (lf 3288703019))) (node (node (lf 10403111059) (lf 3825655861) (lf 761933) (lf 3424599)) (node (lf 1286173) (lf 12819325103) (lf 57731273498697) (lf 98967321215016)) (node (lf 810742502202319010) (lf 128106595147973) (lf 16040911023) (lf 810742502202319010)) (node (lf 3288719399) (lf 14027440332) (lf 3482023) (lf 3288719399))) (node (node (lf 47830836387863) (lf 12416622761) (lf 14967038159) (lf 3391845)) (node (lf 8117414157133615939732) (lf 13356277955) (lf 15638241449) (lf 125356405981236)) (node (lf 127005875364007) (lf 58829979607107) (lf 958515) (lf 127005875364007)) (node (lf 401453) (lf 1761367) (lf 3227927) (lf 401453)))) (node (node (node (lf 13020446866) (lf 12550824099) (lf 5973401625) (lf 3408183)) (node (lf 84628054252200188107210760) (lf 4094124085) (lf 107598678076773038304280612) (lf 3391859)) (node (lf 270367) (lf 125358017413317) (lf 893035) (lf 119860189937736)) (node (lf 10994736874783114616866) (lf 14027432133) (lf 1777849) (lf 10994736874783114616866))) (node (node (lf 1433759) (lf 93696104730989123407855654) (lf 122610379350171) (lf 3211591)) (node (lf 10404369013426501148690) (lf 103915929829532) (lf 61029808136231) (lf 3383707)) (node (lf 55528088969251) (lf 127008023044291) (lf 1957999) (lf 128658162139236)) (node (lf 11879686315) (lf 14966972619) (lf 1958111) (lf 11879686315))) (node (node (lf 7748434236364146507923) (lf 3825655833) (lf 14832730268) (lf 3359067)) (node (lf 6241624093) (lf 860289795624386718) (lf 57731273269289) (lf 1376296)) (node (lf 1368103) (lf 119311039013061) (lf 7449747505) (lf 1368103)) (node (lf 11879702695) (lf 6107619411) (lf 3211529) (lf 11879702695))) (node (node (lf 10256632915856673923090) (lf 1531963) (lf 6376103969) (lf 3408231)) (node (lf 4228128799) (lf 14161600707) (lf 1925227) (lf 109963377180726)) (node (lf 1035927981531652258) (lf 129207314784459) (lf 1007699) (lf 1035927981531652258)) (node (lf 1466419) (lf 103366625961301253300994070) (lf 3195163) (lf 1466419)))) (node (node (node (lf 145140366901257) (lf 93091568025198314593337380) (lf 14564384969) (lf 3391803)) (node (lf 119307280490633) (lf 4094124077) (lf 130307766132933) (lf 3539315)) (node (lf 10805821592) (lf 56630687899719) (lf 893029) (lf 1753174)) (node (lf 129205167038635) (lf 15906480325) (lf 1007707) (lf 129205167038635))) (node (node (lf 1204243) (lf 101717107957911) (lf 999920078253867210) (lf 3408201)) (node (lf 120407060603027) (lf 4228341791) (lf 108203214782563297027211302) (lf 102264782405656)) (node (lf 55528894308389) (lf 1035945575462789314) (lf 7449927759) (lf 55528894308389)) (node (lf 11879686309) (lf 16040845519) (lf 15973728446) (lf 11879686309))) (node (node (lf 1243008891927830546) (lf 3825541145) (lf 6376087583) (lf 3375457)) (node (lf 12684861595) (lf 1441185969377509408) (lf 7047028777) (lf 126455112319016)) (node (lf 100616656707747) (lf 7969930299079227113608) (lf 1657385143260479536) (lf 100616656707747)) (node (lf 12819226795) (lf 6107586579) (lf 3326221) (lf 12819226795))) (node (node (lf 118207768879251) (lf 94905178124557991190806554) (lf 1585318752055590944) (lf 3359083)) (node (lf 10805829787) (lf 42336097181763) (lf 109412288176133265261609002) (lf 125356540198966)) (node (lf 89464347826477860678565896) (lf 129207314768067) (lf 679987) (lf 89464347826477860678565896)) (node (lf 3959873587) (lf 119311441748167) (lf 3178789) (lf 3959873587)))) (node (node (node (lf 13423018121) (lf 846777897163571364) (lf 119311374549144) (lf 3408193)) (node (lf 7969822186296669536392) (lf 499765) (lf 129757943210180) (lf 3219847)) (node (lf 11208532131) (lf 12027736546106405347394) (lf 892973) (lf 1917034)) (node (lf 129205167022243) (lf 5302214727) (lf 8255135803) (lf 129205167022243))) (node (node (lf 10134659219) (lf 828762948696850582) (lf 999919527894007962) (lf 3457357)) (node (lf 120409073868947) (lf 34638576148511) (lf 1071984270166769830) (lf 119856968712216)) (node (lf 125905424130211) (lf 99135754527527676485877828) (lf 131407411994799) (lf 125905424130211)) (node (lf 15906218149) (lf 663631) (lf 3219847) (lf 15906218149))) (node (node (lf 85772108734610) (lf 101717107875993) (lf 122610245099727) (lf 3490145)) (node (lf 14832378013) (lf 5570601027) (lf 15638257865) (lf 109963242962996)) (node (lf 127005875314855) (lf 8560262142083443753096) (lf 974965) (lf 127005875314855)) (node (lf 16040583343) (lf 14430134419) (lf 3260687) (lf 16040583343))) (node (node (lf 100615985488019) (lf 105015911276699) (lf 7181475939) (lf 3375473)) (node (lf 12819095707) (lf 1459208065542299714) (lf 130307900137643) (lf 1523770)) (node (lf 8560118005452542083208) (lf 5167996997) (lf 958565) (lf 8560118005452542083208)) (node (lf 3959840787) (lf 122609976533143) (lf 3162411) (lf 3959840787))))) (node (node (node (node (lf 1335443) (lf 12550856883) (lf 999917328870719638) (lf 3473717)) (node (lf 963870386017198226) (lf 846779546229620890) (lf 1876069) (lf 3506545)) (node (lf 8191210140627843104918) (lf 112163609419970) (lf 130857655943338) (lf 128655343566906)) (node (lf 58827831894059) (lf 13758980293) (lf 7986667575) (lf 58827831894059))) (node (node (lf 1679533) (lf 1499191) (lf 104576584816600607743361050) (lf 3547567)) (node (lf 50031738740763) (lf 103916332548268) (lf 57731273482279) (lf 3473789)) (node (lf 12013887651) (lf 127008023060679) (lf 130307833233580) (lf 125358956118106)) (node (lf 3020251173) (lf 14966989007) (lf 1711434935858593852) (lf 3020251173))) (node (node (lf 12013723795) (lf 31339772813353) (lf 761885) (lf 3473751)) (node (lf 1946378261) (lf 12819325087) (lf 57731273498665) (lf 100066832859176)) (node (lf 1026915284316102818) (lf 110514274869385) (lf 1076488969238724782) (lf 1026915284316102818)) (node (lf 4228243495) (lf 14027440328) (lf 3547567) (lf 4228243495))) (node (node (lf 47832447000599) (lf 12416622745) (lf 14967038111) (lf 3424613)) (node (lf 1302559) (lf 13624713411) (lf 128108474212521) (lf 126455917625396)) (node (lf 819750800968704162) (lf 12175256455500821782594) (lf 1007735) (lf 819750800968704162)) (node (lf 401449) (lf 52232641470535) (lf 3277079) (lf 401449)))) (node (node (node (lf 1122313) (lf 12550824083) (lf 48934106505241) (lf 3424567)) (node (lf 84628054252200188107194376) (lf 499771) (lf 107598382910851810972958756) (lf 3424627)) (node (lf 270365) (lf 1630279) (lf 7315742797) (lf 125357748158536)) (node (lf 102816082665643) (lf 14832771277) (lf 15638143161) (lf 102816082665643))) (node (node (lf 1695903) (lf 93696104730989123407855638) (lf 121510733439179) (lf 3227975)) (node (lf 102815008792731) (lf 1564735) (lf 108203214782563847118798918) (lf 92369177608216)) (node (lf 55528894275619) (lf 127008023109831) (lf 7449960551) (lf 128658296356966)) (node (lf 11611234469) (lf 16040714443) (lf 1958079) (lf 11611234469))) (node (node (lf 1220629) (lf 31339772715033) (lf 1826911) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 4228259873) (lf 7047258185) (lf 117659019165736)) (node (lf 56628540153895) (lf 128107668906181) (lf 7315726417) (lf 56628540153895)) (node (lf 12819243183) (lf 5839151171) (lf 3178765) (lf 12819243183))) (node (node (lf 10256777031044749778962) (lf 94905178124558541550665770) (lf 6241787937) (lf 3424615)) (node (lf 6375596055) (lf 14161633475) (lf 61030076801099) (lf 1490998)) (node (lf 1384489) (lf 120410416439491) (lf 1007667) (lf 1384489)) (node (lf 3691421747) (lf 103367511432038939215151126) (lf 3244315) (lf 3691421747)))) (node (node (node (lf 145140367032329) (lf 93091568025198314593337364) (lf 119311441666201) (lf 3522875)) (node (lf 119307817394313) (lf 4094124061) (lf 130307766132901) (lf 3252619)) (node (lf 10805805208) (lf 56630687883331) (lf 7315693645) (lf 1785946)) (node (lf 102816082649251) (lf 15906611405) (lf 1007675) (lf 102816082649251))) (node (node (lf 1543675923) (lf 105015642742935) (lf 999920078253867162) (lf 3424585)) (node (lf 120409073885339) (lf 4228309039) (lf 130857454854342) (lf 109961363914776)) (node (lf 55528894341157) (lf 1035945575865450695) (lf 7449927727) (lf 55528894341157)) (node (lf 12685025453) (lf 8781650092566125297862) (lf 3162371) (lf 12685025453))) (node (node (lf 99516071190675) (lf 101717107974313) (lf 6376054863) (lf 3408225)) (node (lf 14832345243) (lf 1441184869865881632) (lf 15638257893) (lf 128654135607336)) (node (lf 127004935774371) (lf 8560226109437932765320) (lf 1657385143260282928) (lf 127004935774371)) (node (lf 16040452267) (lf 12470404365078690807826) (lf 3162383) (lf 16040452267))) (node (node (lf 100615985504407) (lf 105016045559963) (lf 1585318751787155488) (lf 3391851)) (node (lf 12819112095) (lf 55530236715075) (lf 109412288167125515646877738) (lf 126456051843126)) (node (lf 101716168335525) (lf 981897982156300482) (lf 111830139851395718072385586) (lf 101716168335525)) (node (lf 3691405347) (lf 119311441748119) (lf 3227941) (lf 3691405347)))) (node (node (node (lf 13423149193) (lf 846777897163571348) (lf 1794139) (lf 3440961)) (node (lf 7969822190145161576584) (lf 499757) (lf 129757943210148) (lf 3375485)) (node (lf 11476967587) (lf 118210990497987) (lf 7315693645) (lf 119861129461846)) (node (lf 837765199746654370) (lf 7449731147) (lf 7852630077) (lf 837765199746654370))) (node (node (lf 10403094675) (lf 855785096552431766) (lf 1810525) (lf 3342675)) (node (lf 837756402579759250) (lf 105015911309487) (lf 130857387475110) (lf 125354526933016)) (node (lf 125906229436579) (lf 99135754527527676485877768) (lf 16040943823) (lf 125906229436579)) (node (lf 15906349229) (lf 5436448841) (lf 3227907) (lf 15906349229))) (node (node (lf 98966248267922) (lf 12416639145) (lf 14967070935) (lf 3514795)) (node (lf 12684861589) (lf 5033746499) (lf 15638257833) (lf 1474612)) (node (lf 100617059360931) (lf 1663051) (lf 1007733) (lf 100617059360931)) (node (lf 1450033) (lf 14698569923) (lf 3178773) (lf 1450033))) (node (node (lf 118209782145171) (lf 105015911211163) (lf 7181492323) (lf 3408241)) (node (lf 14966579355) (lf 112713432342723) (lf 130857723322570) (lf 117660227125306)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 958517) (lf 8560118009301034123400)) (node (lf 12282405043) (lf 999917878962176198) (lf 3195179) (lf 12282405043))))) (node (node (node (node (lf 1597587) (lf 12282388643) (lf 1777753) (lf 3522869)) (node (lf 963870386419851410) (lf 855786745484361882) (lf 59930162274341) (lf 3539313)) (node (lf 2214846489) (lf 125357748953282) (lf 1941613) (lf 1638472)) (node (lf 58827831861283) (lf 14832738507) (lf 1908953) (lf 58827831861283))) (node (node (lf 13691617436) (lf 31339772796967) (lf 122610379350227) (lf 3178821)) (node (lf 50031738707987) (lf 103916332548252) (lf 57731273252903) (lf 3506557)) (node (lf 801734203301724323) (lf 118211393151171) (lf 130307833036972) (lf 128657491050586)) (node (lf 3288703013) (lf 16040730831) (lf 14020074998952721350716) (lf 3288703013))) (node (node (lf 14161207443) (lf 31339772813337) (lf 14832845004) (lf 3490135)) (node (lf 6241394717) (lf 12819292335) (lf 7047274569) (lf 102265856147496)) (node (lf 1026919682362613922) (lf 128107668906183) (lf 7449976881) (lf 1026919682362613922)) (node (lf 7449468967) (lf 14027423944) (lf 3383707) (lf 7449468967))) (node (node (lf 47832446984211) (lf 12416524441) (lf 1004422578034032798) (lf 3457381)) (node (lf 2214846491) (lf 14161584323) (lf 15638012073) (lf 128654940913716)) (node (lf 1035923583082487970) (lf 120410416455883) (lf 974899) (lf 1035923583082487970)) (node (lf 11879694508) (lf 52232641470487) (lf 3408153) (lf 11879694508)))) (node (node (node (lf 40134926082057) (lf 6863008549520194945170) (lf 5973286937) (lf 3506487)) (node (lf 119307280507029) (lf 33539064504349) (lf 107598678058756990325784612) (lf 3473779)) (node (lf 270361) (lf 47833655337027) (lf 7315742765) (lf 126457259802696)) (node (lf 129204361732267) (lf 15906513101) (lf 15571026104) (lf 129204361732267))) (node (node (lf 1695919) (lf 93696104703966975552176150) (lf 122610245066907) (lf 3342663)) (node (lf 120407194837147) (lf 4228341815) (lf 108203214782563847118798886) (lf 98966247473176)) (node (lf 29140078370853) (lf 963883583378350274) (lf 7449960527) (lf 29140078370853)) (node (lf 12684992683) (lf 14966972615) (lf 1827007) (lf 12684992683))) (node (node (lf 29138736029715) (lf 3825639465) (lf 6376087639) (lf 3490139)) (node (lf 10805813403) (lf 1441185969646010416) (lf 7047258153) (lf 119858042454056)) (node (lf 56628540137507) (lf 119310502109321) (lf 7047094321) (lf 56628540137507)) (node (lf 16040468655) (lf 5839151123) (lf 3195149) (lf 16040468655))) (node (node (lf 10256777044239291965458) (lf 94905178124558541550665754) (lf 1585318752055656528) (lf 3457383)) (node (lf 6375858207) (lf 945866985711370435) (lf 61030076604459) (lf 117659958689846)) (node (lf 57727649128485) (lf 129206509461699) (lf 811091) (lf 57727649128485)) (node (lf 3959857203) (lf 103367511405016791359471638) (lf 3522845) (lf 3959857203)))) (node (node (node (lf 110512261243017) (lf 93091568025196665124454420) (lf 14564384921) (lf 3350935)) (node (lf 6789122479188201341064) (lf 4094074925) (lf 128108474179749) (lf 3449251)) (node (lf 2885984291) (lf 56630687948871) (lf 7315693613) (lf 1867876)) (node (lf 129204361715875) (lf 8707854109071898132676) (lf 8255266907) (lf 129204361715875))) (node (node (lf 1812111379) (lf 855785096552530086) (lf 999920078253801626) (lf 3457353)) (node (lf 120407194820755) (lf 4228309023) (lf 130857454854310) (lf 1245208)) (node (lf 10773348923201055662114) (lf 1035945575865442498) (lf 16040943847) (lf 10773348923201055662114)) (node (lf 15906250925) (lf 1712209) (lf 3187075) (lf 15906250925))) (node (node (lf 99516339626131) (lf 101717107974297) (lf 6376054815) (lf 3440993)) (node (lf 10805813397) (lf 4765294659) (lf 128108608659657) (lf 100067638165556)) (node (lf 100617059377319) (lf 8560262138234951729288) (lf 1657385142991847472) (lf 100617059377319)) (node (lf 12819226791) (lf 14698602707) (lf 3211535) (lf 12819226791))) (node (node (lf 118208171548823) (lf 103916399648923) (lf 1585317652275527712) (lf 3457387)) (node (lf 14966595743) (lf 55530505150531) (lf 131407546245323) (lf 128655075131446)) (node (lf 6789194545579406164104) (lf 1053955576194228418) (lf 1728691) (lf 6789194545579406164104)) (node (lf 3691405331) (lf 122609976631495) (lf 3309861) (lf 3691405331)))) (node (node (node (lf 147339658756124) (lf 828761849185206420) (lf 52232909905995) (lf 3473729)) (node (lf 7969822190145161560200) (lf 4094074909) (lf 127558718357668) (lf 3391869)) (node (lf 12013838499) (lf 127007083520195) (lf 130307900350669) (lf 125358687682646)) (node (lf 1053937981860438178) (lf 6375989319) (lf 1711434936395595868) (lf 1053937981860438178))) (node (node (lf 12013707411) (lf 855784546461073558) (lf 761947) (lf 3359063)) (node (lf 981871590655615122) (lf 105015911309471) (lf 1908841) (lf 126454038577176)) (node (lf 125906229469349) (lf 99135754527527676485861384) (lf 16040943791) (lf 125906229469349)) (node (lf 8707709976289488486564) (lf 663629) (lf 3326211) (lf 8707709976289488486564))) (node (node (lf 98966516703378) (lf 12416639129) (lf 14967070927) (lf 3539297)) (node (lf 14832345237) (lf 5570617411) (lf 128108608430249) (lf 117659824472116)) (node (lf 127005338427555) (lf 58829979623499) (lf 958563) (lf 127005338427555)) (node (lf 3288719401) (lf 14698569875) (lf 3195157) (lf 3288719401))) (node (node (lf 118209782210711) (lf 855787295844221098) (lf 6913024067) (lf 3441009)) (node (lf 12819095703) (lf 125907571876035) (lf 130857723322538) (lf 119859250413626)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 7852564533) (lf 8560118009301034107016)) (node (lf 12550840499) (lf 999917878962176150) (lf 3375413) (lf 12550840499))))))
set_option maxRecDepth 524288 in
private def p1821655 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185631286148c7b1974327463b8cba191a1c0c683070115d634985748be31a442ba45ef8d1a15d22e9c6890ae916fe347857487ab18f41ea43818c760e02078c5f101e103362f780cc803f174c00f40038b7e000a2dec5bd000520262c18808883f164420f47e58afe1f921d0c58107411d1e2bd87468ca315f432841c98afa07223e5c57b0f95210e1038842900715f440147858afa1e123e4c5910ee919e627087ee834706b44374189834606222f9c3850cf115ce118822d029615cc3e484ba8b6b11e423f8481000604dc2da86990be5225610288469127043c12882d091230384225888f804a0aaa446c37109f9222e1b8853909f922263f086b6910f1d6c219488586e20ed233bc6830ced180e34b86028ceb1a8433a45d58a3e13f41c2849a853f03f414040298baa00a20e4c445053e168a0e3c1c9038e08aa328c051053e08522e8c01f0ca21742441c5911103142c2d0487f887e1c5243ec2f1067521ee0ee817e8d031a04341865890f307b42c28065048e08bc3f383f090ef1a7c32046358d2e18d419e487589c6163a439c4790e2d16e62dc800290e300f4068805e90df04740a4486d8b2621ae21f859e90d3019435b4867863e12d2432c4190b1d1cd639a8736829f160c0a78481095d218e0cd827e90c30ecc018485f863a100242ec50b0e35216e18e83fc90b311742d9417783ba052c0bb485787ae15e23fec7370af119a63fe866890ab139c3f7485389ce163a428c1010061213e1e58714909b154c2d0884b8d3e19f2292c28704fe034c3aa45238a4600942924849858a175a3bcc5910ef1211e0ad8236908b133c3ef484382c208fa420c3c10a5a131c2858550907f087c10d80dd00b520f61468704907709240f982af04551a2e3458574907311942318030906f0b1c01847f183de07b437447e582661f943f8483581fe1012419c435086e0bb41bb483188f211ec39645d58d3217523f2c791042519e617283768bcb15d43f283e88bb715fc38b406b805201ac2ed86790bc920be0f78212905b027404f803b010d20ae0f6876290531644288859e904f07942ac482589821222411c2050af1199634b86648bd31a5c2f4482184d2163a40ec1ed1022090c40e481f8d2e18d240ec6a30c1a08b240dc049017920660fe8578902f19bc3224815901e187a3f4c4090fd1204e0aa84b690230a6c2be85a2901f1a0c340480d827e136424f480b8a12202a1f0c00500120f82405c47b091520261168769045517662ec80288cb7197432d48078b22142c2cf47738ee613ca402c10f0fc2194c23848038b2a0a442d147958b2a1e52329c63f0ca520063c1869c8fff1aa430382128ffb1aac33d47fb83fe0a023fcc69f0ca91fde12f809c8feb14b423e84ac8fe707b410947f18afe04cc0e047ef8826163a3f6c10f08e11fae0a684ae8fd30f04237460d8d2e1832336c6970cd91f9e323865d0c1d1f9632086a10d151f862c287e08fc707940b847e180ca0fb23efc1e50aa51f761ef80bc8fb7097411d47d982c212f2311c161097117162e286228b83170433247d784b207f410d47d5878215423e9c3c10ab11f4617c84888f9f0f342db47cd855e08b23e5c5110b4116e634d85b88b9f173c01447c9861a0fba3e3c1a9034e0b523e2c065045d1f0e0f6822c8f83042c15b82d28e9b014410a45cd8b9a007a2dbc5b70e991efe18983e888b70f5c22d47bd8f22122a31cc6990c710a9e172838506110a96153802105491eee0ad817c8f730e44182467380fe00c22e3c3910611169e2d386c9099e1c322d3c4d3099a1b4220fc5a70d3a171c339868909e2107c2ba47b7864612d23dac54100611ece0a9823a8c6f1a0c31b47b18a0e126a3d7c16104751eb622784708c871a5c321463f8d5618fa3d5c31309591ea612c858e8f4f02ec14345f98d2e17e23d2c5a30f47170430147a188f212b2248c47909611236246855f09211e7e0ad84b68f3b081416082808f370c9425a466383ae00c2300c61b0d42180230cc6a10cc5182630486ab0c311e6627387928bd71a6c2f5479783fa096411c4795851a168a2ffc5750bfe1aac344445b88b60dc421d469f8d421a7a303c5c50c0d1e4e131858e8f23170c302478f88ba10123c6c43f0b4518462e3861087430c5c1f483a109591e2e19284b88c5b1a54316478983fa096411d4787864a136c25c478583de0a4410947838d5619a20e0c479091506260e081888f03127c24e839306091dfe1d8876e8efb150c1d880308ef7066c282477988f61424279477782aa137425c477588f6144427847738d3a1dc635586728edf076c01847458afa1d123b6c57704ee10d23b5c2c5058600c23b4c06900ce1d9a337c6830cdd1d9e0a781510e7b1cf40014765858a11942d94667817610d22e1c5c30ccd1d8e032822c8ec30534115475f88be00c23aec4a10936138c0a14749800604d43a4475b87be0f74005475984161d5e106800a8eab13fc28281bd0ea70e24013475186d6009a2ebc53f0a7a00c22e7c5d70b77007c2dd85ce8e9f14b4257474d8b6a000a3a5c0030e93007c2da86990b991d1e2898745853616823a1c32507f91d062c084ac8e7f0db4177473d805216e434d85d68e77175c01445c18b821a8a39cc2e509f91cde1ec83db00151cd60aa84b88e6701e4200473182b612e2397c13f093d) (ReplayFast.packedGroup 6 0x12ba49dc1fd127527261eb8822938f15ec288847b0c2e122c144812904352716174833093870f6c2bc499183c226424e0c51b03c6154a1cdc239073608f2333c3df0ccd1ec617887b0937f165414685a0937b0dcc21949bb89b21cc24dcc2e70af111b623682d4936f02ec14244c58a26131424449b58b1605f24d9c97905a126c605d8438898b170c352859e848b091426249af86b2252c1ad497d866e0ba427e47bd89a204cc3de8690920708ec4be82388d1b0abc0f9868d120609b24d6c19b0a05269610f821b01ba26924d5c1ff043626a615082a3004d269e100821f0436127424f80dd072626960de8026925713743c947838f0618fc49549a384c6099400c49a18af621324cfc39501c2009a471c3d111c51a662bd86988fa3056425b451d8af614743e8499d896e12d418f81610015266e023889e933307b4121822a932f15dc11b823b01fe020a4cac6c30dca1b5c32786d892471c8437e85831245264e10f8041107d26460f185ce931f038406a8282928f09144a341b5836a079a4c6c0d30179262e28981c0931306b40ce4131853616a2095c13102561d2a3d1c7a30f09261e14581ef0989261603f823e92db059c0ec896c93070f2c22783ec8ca31374328498188660ecc27e497f8a7a117c2d941cd839a079a4bec1d702cd25ee2be81e5053621324bcc69f0c3507160e281c3059d25de3f383ee8ae7161430686430ae525d60f289738782155a4b8c297025e084a0d3c1a7059d25be30d869f102125b60e884fe92d70664282496983320b0c14340698b0a07b412182b700d208b24b3c4dd0b1d23de22a88f692cb144c2d449638afa24642d0439d82ca12f21b2c39d05b20d924b0c2ad12bf11342d948e78566239a0e3c1e1038e154a4aec44f0fd1256e0bd817f0396079a4acc80f0fa5255e0f2868c8e830c4c23e874092ab04cc26781e506f6187416747638b0a1d8a4a9c4db065d25463f486570caa190c34f83e90ad6167a4a7c5d30d39253607d82ca81ef03dc08847bf8b021efa3a0c52d0e811cf6290851f004d0c5e18a83170e79252e171833692930a040d78286928f07b414d84c4928b0a343274943827e12724a0c57b0536093c099837a927f21142b8c6190cf90dee3328603091615c410942fb86f60bea497c92f091124f6290851f0436087c06e80268e9304b43a4493b84b208da49cc4630a8216ca49bc0f9010119460ad825d02f507260e4856d0ca11d3e02781f10429062e23e874e822f045c0d2818a926b144c2a849338d3a189421046158c2a1aa2498c4cf0266202a497c5c30b7d004e01485c9002524b62048313125712b42b783e89253249c49485cd088614642cf4929888a0a542d14905840e2412493c2930a361682492c253021e0b4a491c14d118d24863fc8476922f23e4401491192220cea475c12911d50c3e1878916819304340648470923f1064345491d8d3e182a48dc49d0942138418247a38f46200a48cc7a30429245e1e683e8922b10fc489c8030ff211ba488c63f0c61243e26d879a8c5718ac18c469388321a4a3fbc079082e1fda3a1c4130e85235614588d4920f241c219490d87be08242bc490988822422286c28b1125031e20483c10fd2031c23a43bd877a14342a8490b840e15e2484c0a30845241e07e8438920b057411b49038c26186a480c4d70f351d364608474851f07bc147874c91ff060427f48fd851a043c16840ef81de115439d48fb8c6e0cea47cc6a70cb611c247bc3b908e923d633785be91e7233c195878091e304840ce48ef840e082400548ed865a00c2475c2f1094123a61e485d291cf0a2c08582d0867f003c19f45158a2a0efc2a8448d82661232472c3ab0be5238e1e985bc91c301e41ff48df893e126c0dd814291bb01e411c468383ca1a0a46dc3c10e21234e1e088d291b3194c3f448d788121c1a46ac1e5049e0b3a469c4d509c21c3a468c3b1065d233e26a84b4919b1c7c22787248c9f079432748cb800618a22f6c5bd0bd918be2f185d88737081c0b3431b87360c6c001862e91931c5422787128d230a2c34848c783e608aa462c3a5075e0d62461c2af051a0b3a292c19b0a4923061df83bb0b9d22fe2b5859107da1b0403286f6917b01941f848bb83aa076409348b982be12f245bc02f075622d62828689033922ce2ca85910e0922c60878472915f0ebc19b48ad8b26164439348ab887e1c9a454c52d09e1229e07e80bc914b20c42888488914711ec24448a18782003c19e489f8202020a44ec7e7045d226e0808086913308042bc4897912e1b1412586ac912f094c12486b090df142c289872a8fcb1aec03286f08f97002409283750a091bfe03e82388d57164c2ca86fe8d330a442ca85130d321e8c2d046a1804602f234dc4fd0d1214a232ec11d0cb91a6609987848d2f13043694695843e08740dc81448d27136c2c7469183de1a3e127813304251a361578249059d0bbe1b982ee8d1713842c7468989fa06c4282464f8b06193a341c10f04a60b5232ec1ad0285193e0f982af04920534115864d8c120b3a262c4c50fc9185e2c887ca803f185c00f40038c2e000a2dec6950b7917d634a85f48bc71a542f145fd8d3617f22efc69b0bbd17ee34c85fa8bdf1a5c2f7464b8d421a2a323c6a10c99184e35086128ba71aac2e946258d56192a066c6250199)) (q (ReplayFast.packedGroup 6 0x2b0e37186db0d86121c3574ac1828e06fa1cec4dd07392afe3ad84390176002a55ec14d03151a863508abb854e2a3c55cc75b08722ade13d85788d432a3c35082a715560a9c018888788be221a350c2a7151e1d6c3508438953f00f454f46a180561a8425f84db152a2a5c1788ab590de1c5c559c4890b861bec35289be813f010c0418a9f013d1a86183830b000e1a82558c023004a0aa2554c29b0dc50fc603283f0891f15ec247480b8af6202a547ca8f0ed62aa2556c20b03ae06540934aa9951e2aa42708aac955f076c0e984fe955b002418482a71556008c00280bd0b5e10da554c009060e0c1424b8023070a2aa4555c10301f610da554c0050062198c05e81d3087215dc0934a9f81a202f23a0c7410cd22102547c009153e125c54783671235017e04d809d01ae017a553c47d095d2a9638d847d0e312a8e1eb83fc951f2a7c24b8a8f005a00240028a9d154302f4011891a953f2a3c0168009000a0c241538023017a2a7622f84368e531224395871f0e521d043864a9b84c6086a391c3130e452a660b48126952f20c4395847d0e512a3e105802f00120b0422f8a8f09c2125c26a84e302d2049c182827d070a10da547c00908be0a9c2d68a8e952b15ec38b4a938e26102c35b4a91952216142c1872095231bbc2c086f48bb721bc2ed86190d3e1d142b4859109121caa547c309060e0e2c1a183b4951b0e5427e49bd81f2010c04342bb813e21d400e42b987ba26f2084c2b905761cea076c10908e203b404547f588fa1fd2545c5370b652a2652a8578950f1364542c13b0f011ec640786370aa21ec419d407787fa0ffc196807700612a0e26c84b695030a9c1aa493f9262142449f429f81fa0814143829f035e067a539c97911a929be23284631502058c539820714dd29ce0b1823f14e60fec45c4a81841200c40b18a1a94ff1a943a24a7d8522275c53dc61504dd29e6164803094ef20e40ab823c8e63137c18f87309473150451c4a758656002a539c9851436296c537ca6f00152616164898494e30a6c1684a6f865612f23b7c3b302061dba536c07d07b61012535c373144129a60f2884c80df00d40374a678a9e0b52532c28d11fa186c34f878c94c705f40bd81b303cd298629e85b284ab07f412a89f294bf20fc02d8021028929760b182c7046d296e2a085430061296604b80cf0221295e16085b294ab080c100800a94a7016410e4751886a10cc05a8750901318342f7847f10111d2e282868911e10a56167860104250a4e12f825d003109ce12a81fd134909c64cb8153001507ee1638a1683f309cc13881f903f60a54149874a94a31f044604a4f8276127a526c1e5124917fe348857f08f217fa468c4b711a212e20cbc1970061292e23385b2949312f425b84d7065d291e26b87b686bf0d7c2e74a45871214a2521c47b0c2e14443b941a78352069a520c19104fd28fe2bd857d0dc528f613e88168f1b1074355878c947702d40134a39864612ea347c3cb089e1efa2b3c5670ab61a3a12dc25b11b928de128874e946b15f40278214946704fc4a1849f07262692518c3db010128be07082a8945b06f40dd8222945725e44df4a2989b60d541a88419003127c611d84b913e212da513c84b0aa10ee606a89fe853f040c14f431186220ee419e4a2583b20592488c91107dd288e20487be9443140c27e81d5033917862ef85e0902f074c0ce440d829a132c25843f1862610342c08741102e0fc250fc3a905d20dd250ec4dd096d1e2e26f878a943701f411f4a19827622ea50bc5430b6527fe07c89fe942b142c3734a1389ae12da14ec29d03c60b3a508c0b71086002a507c413138928360b184b694171b640f986d694130e1c1bb47cd84861f324a7c94f0b3d265636c828d1329281e07f82ca940b10ec21980d50179280e010844a9403144c38049ff808602f24fec6d70d5e1b644fdc24b055e23f24fcc479104927de351881f06750e361d1843b086603541c6844a87470e8c1c183c293eb0a9c21d843301aa0e4422548f58b2e1fd647a87f493e7055c11b49f181fe1dfa41bc2c9106d26860ec803092ab21fc2cf49478a26251a494c595125123ce2bf8954914b1354479482b89d62292123c247105525c62608970926315fc49846ff84121bfa224c0d1004d111e22380230891255612789549317144c4d044c58af61312496c581125922fe2b288be8f0716043c1437b8afe0dea479c90111e522962bd88a4905716144154987849e261a47bc40911ed04c62be813092cb15ec4b249718af6262a493c24f12e124262ca89268637166c48442dd85ba0c6a45bc3b3116d22f62c288bc93af16544eb48298af620a23a0c4c70e811a462bf869085f714dc25e42d985b20bea478c1d111e127161d489c4931304744c44937808624da4f7c5810e311ede3db803093db15043be8663097127ae12f891e93d3001409e883e93cf15f44f2c29b0fe7090c3f949e385ce0c124f0c20b0af105ce007825302e5277e176837493bb0814160823692c71654148896293b70a344ab49d984c2087a3ffc29b0ffd275e2be82910b412756091816493a713542c749d1823a05124e7c19b09fd1e3e1eb878e92bf0ab44af8470939b07b411744d18b1608e2243c4d1001e094c08781e5078211d432b86590bf2207c4078173067e121c3e949cb88f2) (ReplayFast.packedGroup 6 0x12fc24682fd09b6009c54b871714160634244828904fe18640a3867d037e1c640ee85530b8f14b438d448d90de12fc4f784e9003a150c25e85870b1215e40b1882d03fe2b0c2ed848d0c8222fc389448d952a1d143518665091a1c5a247c2ff09aa138c411801d0b0e162441683f0891b123445186e6891b228c24686d4886307fc2bc42a78dda1f1435b42798dba04cc365427787ba241c4c08af6811f023c24784310cc209dc219843515b2171c3b685f304f21d7c0dc802f054e138c3964277891e023c330843111ca10e413b85788e5b208c54c46618862023c24783430cc22b642e3820b148119864f088e5157d10c6047848f086219843338433086a1d443b680b903720dc4396800a8cc310c41a1848f0ef22afc153848f011e138455086608863123c1a1877315ba0d0c2478773157e10c43ab82808ef326b421881948ee7082c4314661887209e42814195841606521d5c461041a02ec4b483aa8b8f10cc21a8385147510be05c8286811f123c1ef85c7054e2c4c2e38309004a008c3af848f011e0d0c1788a970aee12fc51f886f05561c5c13f82810912060421786610b661dc429587790e35171e1ef848f09c22a84589849712360094011875f091e023c1a18ad50aee0aac13f8281030210bc2d9852b0e361b74552829b0b1b1644285877311010d3614d8880832b066c143408f811e171c27087b8811f24441a6830709aa123c0ff8343161a24441a6830710ae26c41828023092e106c271858d16162c5c10f8579011e1d6c3cb81951176049a488c48f06862c344d882f1097e244418483070046136c00589ad153a0a24505ca9710de2a5438b84890b861a945054a9d83fe09fc08e8b0a9417185c38d4911891e0d0c58689b103fe12fc24b84d509c6138448d8023161607fc1788b050af20f2458b875b032a049c48888ba832b09e40ca8a0b153a2c5245dc169024222ec143842f0b652446588879700c227bc38987190e0e0f041898910962f26c45894b1588c200c2589c9ad00152c360ff8385054e26a424b827f0ff62aec05d844903222b2255cc8d50d89123e247875f89aa136c183448f85e212fc3af85c706120c1c15384e7091d261e37d871715721c62247c6fb091e1c5c38c85c18d961b742898986891f008c58486fb004a2a542bc83df161a04a40a2811d0a0622cc54b8717091e0a342e08ad696231c64587c5810e2527be46b87128ebf13843dc8aa1092e246c0118b090af20f5c38986fb13de13843dc8aa1092e246c0118b090af20f5c38988d709c61d7c14687190d961fd632786ec8ebf125c48d8023068613843dc8aa1161215e41ef8b0d07ae0f2401282f1097e2b5438387190e261b742ca8313078207bc3fa89110e3601843af8502961b008c5588b0b8442086c132805a961315dc21c8907103520ee0a6883a960f168c14688110db12c16551885907620cc2581c28d05361b6203ac075006120f62d1859f0a1620f2580c50b0aa5010e021800a95bf040407c843693030dc44c0472d832e13fc4d08ade8e471cb438888db0e460cea57fc4350872117c2f94afd8e421f8435f4afb80622bec0054a0b8b66282c21b49238d6e1a0c36546fd8dfa1bbc157892295f715dc57cc15d047d288e38c871314461c1a57bcaef00612bd615786ec95e707943684af1806222e40054aef89fa07542814a018272049a2d4c5a90b461654500418f8a7e063c27f4a0b875a17ca3f8c19709fd03f621980fd08711d7e478823e8e731fc450546a18aee08fc11b8257133503f607e8a9e86871a841a1873907ba1dbc17283dd0ebe2bb21a1c34307222bbc24b891a95df171c1a1414783fe051a430c43b01aa112a39cc2e507ba140c557873904fa10ec08188608ebf0b0c3af4aed956e10ea575c1930a051dbe081876e95d31d642bc41478416051a442c45f0a7a2212551c45d15452aee0ff8aba95cf142c37b4ae58b22142c571c52d12f518562ca828d0c2a200a05ec3dd000e0dcc05e46a18b5e1a822d8cae30b62167a350c3430d42001c1ee82e501792b8e4018ae1900e1b9a420c84b10811ace37e80650d651a86350849706860e4448d4adf824e002a30ac61504d92ae62ca847909892a3e3ca8700817b02f421d476f805a03ec2f9843a8d430d0c2e382a7000e02f41ee85af087502f606a80fb01790d0e55c84e10d420d0c550876e8d431a841a18a8f05722b76333800a957726a41104ab995761a823b7c76f09f91a861a18aaf151e1a8408188b700611a861a186a1151e0ae42708ab895b703ec00583df08692ae65508ab906091a861a18a8f054e2aac35080310eb622dc2194ab9804a2882350c1db09f90d0e54786a1068613845508ab895b3199c5648432875700c41d589b187be26c256bc8810e352b562be86dc94fb07bc53e4ad3880a0ff420b8936959b088c54f843895430e14172830492471bbc49186cc8b63142c3824343959a1a8424b8a8f1542113422f85b108ba17cc3318343097a13843ad85790872012454f88a701a620dc568c20f04462b3e13283f18e361c4c37687070e320fc435b4acd805a17cc555426f83de0a2c1374aa1951e2a843ad8435086603ec2f98acb805e0b2a550c6a1092e2a3c1648acb07ba0f7c5648aa1086d2b2e2bc843508660124564c2e500150d0e1a18ac785c60cba562c29b11e5))) (q (q (ReplayFast.packedGroup 6 0x1c64001856500361bec38b86dd0b821c1c35b828d0a2613043a382510d461a941bd880f025221ec3e9400381de0f8c54a841d0df61c5c36e828d0b2a144c23c84c10e8e07bc3dc86a30d6e199430185ef04a21d3c4b8848905b6000a077cb110e32220403a8a950df61c5c38986dd0b820a3423c84c10e8e07bc4c08a270d461a9c35488650cca180c2f7865b0b8a2a4c35b8971079a0f3c1288893051e043c09a812d0b72239c46080ef08e91ee603a841710ca262a3a8c03d043a087c55888fe80b707f41ef83dd132e263441f403d807a034402d474984ce163a394c24b11f91c062e2850c8db31c0436386d9127e1c12326c6e3108a1b0a03ec07d120513a655587b887cf2944413407580ea1c62122c85d0ea101d6122807513d10cce326899880eb1bec12284e109c627443a086cb0e52091427084e313a21b742ca808f097e01d42c483330a5614fc2d6853d073600c419a888500f60bbc4cb800b02361284283897a80eb138c12f83330a7e16b429e807507350cce27085b3066620da1a3c3e71011000e0968002848b1ca41a384e90e2e139c28986fb0dba1b2c12286ec89d31c5c1a38729147e12fc37d84790b2a0a3428987390dba1bb438387470486261c3518ab306f6258c01b80c505ea0be43a443478e5213a41eb89d1068e104c03e807f07fa0c8418e803100161624163890489d313a451dc71709ce17062e086fa89d312fc274825d144f1c5c4f78a3f0e2605de0bb86fa94170f5c21a8433138a2b4a501c3950a5126c606a881a8eaf1d5c544472993621ca44f4c4e3117f251437d47299362138412c8729117e1d0638d87070e821c4a45fc1fd011e22fa4f2c20113d1271e047825903fa22fe40c83d507be0f7445f84a0936326c44e384e713a3161c4c549c787ae13a4209885b90b615e24dbca270b3d1d462ca87510d9526c637d87171362139c4f78263152a12fc4db49b1936221bc4598a95097e1c6c365852d0ea126c625f89b109ce1bec38b89ef04c62a544dbc71302ef160438383c10a260c4c4df86a30d4a199440f866d101e25c419e84910fa604a4006817693631bec38b89b1128b1b2c4a286ec936312fc30bc8190b2a2a5436585130ea214ac2d98617059220dc1b8882900461ee24d6c63b0be1263608d800a93170f5c1ff83fd138a0ee621983b908751dc614687df1096169234dc7710cf5185e21686170d35261e0f98595051a26fc1578a7a9303078429a898a92231c5c4888718927b00b456549118a5a1dd247fc1b901a6009a472c2af0ec5236e016802b0a89223629e888c8b6319d434f88b30b62215e21e87190e3610cc2858856910b15e4477875785720c24292c37305721d5c292485786ba22a2199c02f06e21a2428284fd033a049428f8009078e221442b8332917f04f400548a988fa22a2344c3710d1120ae40089ca90530dc434d480b8eaa06bc15447c581ea03fc04e4639951e144c2cf461786d62a322e6c59514f913d601183950f710f96162800b05230f7c1f240cb8c321a7c33a80ca848b07cc148824486cb0a342ca869f0c2626fc136850711fd06a62cc87c481971644414882b0c2e1444405837f0512032c0d4827f0b9a060431c84f306ca13d245dc6fb0e2e1c6c28889be914f0b0c213800a84ef0dcc13b48a38b4222062ca86fa85df0f74177487788c22b6a039c0730015218e2d78a3d0875070e337880f0a6a272c0e1855290c30f5c1ee83df04e103660cd812681af035c06c821c90b7216c52a47dd84160a123e4c1d305011f160f785d28f7310cc3ee84368ef308342bc4525801229aa213c20b0a490f96106842687330e6425641ad835a27421cfc6190d3e271a16fc39f07ca0b7c18c44298cea1a7c41484290f911db6030808a8ebf236c2a847578876035439e4751851a29a21eac4951279000e00183d4868f10141a383fe8e5b04844b6472987ae2062047c493011d1c8e189830b096119862c8881c8bb70ddc4d8449790ee2042215c20d136d10a621e835d0865109e05d8667050210ec070838708950db61b6803086130094501418d87ba00c405c843a811f023c1c8842706120f740c689f4884f125c0c6808f0722138448d8aa107ba21821f8c3c10e0d0d0e4d481ff16150c2e365814d0dd90aee30189e4831b11740c641bf8d961c6c38b893f0db90636230845f0686023c2158429072210f417884bf089603840c6830b09b600c45778987152a1c5c4378a970912170c352828103fe282c14d8ae0831b023c1c8844b01c2036c06f846108be10a4213844d092e135427184e10af2246c003800900622bbc0c681bf15a1063600e80db01be1134102889b0b0e02641f841478df21b24387883b0dd503f64a086a2811f023c1ee82e50866023c172827707ba001c17884bf028e03f40c684db152a2a5c55a418d95fe229c011830a81fb11841ee8aff000e229c067898d05ca03f422e844d0012125c17f84d50af206340dfc81909c606fc12f85870575123e4598ad6837f2b5437d86dd05221c6c0df848d8d520bf62e28922837f22cc440418d841e2b3c5664147811e0b941ee8439016a241c226827706860bc425f80f708be1174018848f028e139c26e818d08621b720c6c9ef0bb618cc0c685910e4506362ed866b152e2a5443787450d4619943944147891e2a5443782e305e2) (ReplayFast.packedGroup 6 0x138c09f89ef0e0e0fc4511849f0626131c32282f111f506a614687130b021d0438d88d50fde14b4163825512761b2c491814b099218743368aa6831f063c29f81a900b7096440c89c7068e247c02d41a98e262bd43768945026a07cc271813f13de1c1c1f88365093e0c4c263863310f9063e14685950e822b5c46a87ef0d520b1c12a82fc82ef000c230845f006205dc12c82c7120a1d6c40c4177898215ec389874f128a04d413089ef02ed04d63a7894508321e62077c00301de1c64230845f08f215bc2b4844d0df62a9438b8135006214fc389821111aa0fc44f7870714460c4c26386410c8a1a7c31b87450676141c17887f1031e1d72077c719161e000c37d845f0b2a07bc2be844d04221c4c0d4813501de23541f889ef066a1c1c4898313098e10f42f283c90af20a3c4868207001609dc177850705e227dc4df428f8e0e131c1f8857d04222bd437689450486138c14a820f800e002410740ef81de1c5c2e085130982289c4518a3b0832005c17885ab06ae0d6c4be838f078504d6230845f04220a342be844d15261adc3a7810f122e10f409a8717121a227c247800b051e09dc1f8850708ea1fe44df448f8062081c41b8af8851f138400582ff006220dc46f815704ba08f209ac6b704a216542be87470a26130443286a30d4e1aa41bd86030cb6171409a828e83531c4c108828d0b2a15f40d4848f0e8218d438d86a30d4a1a9c354850b0a5a199430186770cb61714454858d030e06140c185470c4e0b6414788250e2e23564f587ee851f2a4c35b8251021e0a3c473874c8a2f145c09a81c08ee316543b848bf84d62992243c40f090d016e1eb805a80fb001403e485b858e216a14fc103053d215e2648856914f082450d48a38af62aca442ca9f14b107e62ca81f890f710244a8486988fa23d2199c243066518560f78614907b22cc41e407d841201f2432c4c11301070e26081c2869b16441a6409f81f2027a42dc54314dd0a7e015829e8f7b15fc3de47eb8b061faa42bc583157920ee0048a868f5716043d5481d8b22290a206c583081907c60f88a34903707bc4b147cd83da1f323e7c53f114d0eae1d58666817b02f415c47858b0620ea347c4090d1d0fe61fc899a8eaf06f44cf41c58a6a071425747518a661cea363c3dd0f0107361ff8a0f0809048e57e86f4823f1c4c35b87010dd9035620b858e80eb1bb438986dd0d6e14343048246802321a4389400381aa00441eb80030b16216c4c5400381aa0044001858b1315000e06a824100220f5c001807508260ffc1fe806106420c741dc87510af207ac11980450016047c091849f093a0d14283852109ee16cc15681cd02f2265456a87190eae1ba4363829b0b0605340f283328eaf26fc35186a90c1a171455c858304591d462f9860506ed16c626384c90d9103562d88011000601d42c7841707ae1d5c06a46358e36210456b45b18df61654008800300ea163c20b86b70e322b54203867907ae16c450582db087a186c34f8b068c0b0e2424d45c98e262a4c4444547879e1f3a292c13d134d0e461c8849a84e3090c12586ae80970f7c1ee8a850015004638c8271000601d4008804b068f20641ef83dd0016085e09e878080971bec03a874f0e82099445f813f1466250c3c085770a421492008c71304e227bc001807515aa0d1c2a387410e0e131c1f880890dba0c4c37d8595002210f415c878100961a8c3a2850709362a84038caef1312140a025c12903de0a34301881f0f0a085c19d824f009a0bc4365849b02761cf400583df00e20824059804a8023131c1898595160e244c35186a50d52115422b881f0f62171419e852b0a6a16cc01482ad0b92235400845478e2609c438383130df60a344f780750d6e106c2c783f1098e09743658923001e18d430e43478dba1c4c38383130df627bc03a86ed15ea090c3a083f1098e0d1c21e82b9052b07bc14685950f0204a43c282950c0a180c3d886a30a8e1d121a3c24303de16042ca8b07122620743518455068d120620c874884e309c437d447f84ca247a138c0030ea209c412c891f00b62062138c28d0e2616043a8859500062b5436e81ef04e21a2c12f825d15261adc49185b10c3a186c1e486030bde1a7c51b847f090216dc494427195aa0a343a8800300ea101c20c86b70b620f7c1ee858b001609c44cb89230236186c24e869f0a0e228a0d4c6dd15aa0a3438d8aa5091e06a434e45b1910a1b74128810f03de2b5414685950e362a942d8848f0a1614b42c681850306186c32a86a512c6239c33b805110ae230423b47518fde000a06fc93d0b65035644c80750ede037c3a882031036008c01080d50a4e219421940df886a10ec1848387089628bc29380df043a080c432cac909351dbe46d85b301f61dbc21a843b06120e1c293849a901303d408947ef928a1d3c3dcc267123d1d3e57a86ed0d6e092c38986ed0d6e23f4394c6090e0307cc12588e48c2f1c5c36e86990d95000e001861704b2098c45f87188c2f1c5c380800300ea163c20c8417080e2a5437d87190e261d0426081770c2e22fa380c003152a1bec38c86b70b2a0a3428985a10d461aa433285c512e204a416d81fd107e0f7c40c42db95ea1ca4376400380061c64077c6fb0e2e1b742e085950e8e097413386a915ea1c0435b400380ea03bc3f7898b082e)) (q (ReplayFast.packedGroup 6 0x16c60ec8504811f0e541eb89e10af207fc0a1849d011e1d721cac3950a4d032e03c825f019623722d0c7c9050915a64f0800a8ab3002c040885e8aaf0f5c569843a87171c1c20786b683bb0f5c1fe83ff138a07721abc35906ae0e2c1e1454784ca035228dc4e70a33099c06a45018d6e092c37644a789c6098c0d4448f85561b72240c25d10a511b62d886d309a61c3a1f2c19f05050eae21d8a0908690af610282bd13e50d1e12182490d850aae12187c283bb24dc21d417d839e05f20dcc1bd055504d603c87b28197198c11d405b9232168a009c0130e25012e09f8a9a8027012c0dc8a9700b6004c0ff841d10de077438c87170e361b2c260852d026a2114376867d0582032a0eec01304c606e4025805b10de07fc38c87170e3611a42c084c10a5a139c3cc839f080e10642f3866b0cfa1adc0c583ab0aa6043c0a586ed03ba05f4008824b068d0c5e0fb85bc857f0afc03d87968373016c0258316828b06b40a281b908550d0e23083e48097016c009804b03fe15e41ef875b027a0d0c270846888d7008c2354343893a127c1c9834308d7008429344698e821c6222ac1ff027a0362222c0550015110e13283a0879b138c1318a32874307fc4d489ab043a050402c80268027004c389433b898e25ca18ac9ef13d62a4a025c04b0ed614f434483710ef614143ad886280970bbc02542d39292067a0f0c29b0d05072615a81e105a5055e1e089910aad022618988a0802b07b42f7401382ae016c38c86dd0026187432b867f0d4600542998315053604c422284430392132426386cb01121c1a0e4c443088a0a6c0b880890d96093c0f2846d104d02263dc808882e327bc38383f10fa62644085845708e9022635b83ab04a2043c44986ed05aa0adc4c84015802a1b2c26483150fbd005636e8ad505360d3438d801505de131c38387b90d6e224c156804b92fe0e8200ac315002a1adc2a887b907e1005608786dd04a22b5418a8131069a270453885530aa2111438d82ad03c22304177897f01ca00c2009c05b02ae1c6436e85f90c06183440f86430cda005456a80130992131c36587070f7212041e6401380b61c6418a85330a6a012c36581e50112235c0098a9281131b2c0f2824f05361c642c081c900261c1c3e9867d0d0e022434f85c5026211ac16a40898e0e1c642c08a23079215bc411872280270224365824f067227ac376830b00d2004c0b841c98d960794127829b0d6e248c30d861f0d3e203c09885a1039215642b5856d08d20fb449380631181012e02d804b0902235a025c4e30e3214b438d82ef079a099c3dc870707e20c4c19e833b001a0bc4531849f023605ac0258822879b14ac35b825107561bb41e681ed12c21d8a1e6c6b70b021bb40f688bd09560a9a00ac05b02ae005438c40cd8f721ada055c28f0d6d005636e826b083a2b5418a801508aa115c05584c9098e1b2c38387b909021adc128810f019a153c0f88335888a110c4c841f1924204c2066c29b05aa186c30f869f101e04c423485548157115c22a829b0cda180c05586b7019a1b2c12781e50fbe0cd433e846b0d3e04c2066c4e30f7227bc38383f106261eac3d8856914fd02ae1e6829b04a2043c0f8833503c2264439d8445039201442f586a90156033219ac553102a0b5200ac3150536005426484c70d961c1c24087b90d6e094408783350d4e1aa432d85c514ce11d219ac6b704a21324365829b0b4215b419a83ab9046097443043358dda190c30685810d6e0a9c25388bc802b0c5414d866d0c8616044968707002a1b2c3ef897b0d0e15a42e284af124627ac18543158a0e142c19a40158cda190c49687070536120418a8015021a111423886550d3e04c41a68507066b1c6c177888d06690e8615c8030862b19b4321858103c6146c4e0884d0cf615a42b58783095e0fb41d08315029601843b483aa802b0a6c00a8519079912062038a9304ce1a2a1e6c3bf088615444258130802b05b438385e9090a16ec2e885cb0bee00541e686ed040a0b044f5825d0d6e08e4128810f0ed90f3633686030fe6053c09b43ab8dda08143ed4347801a022a0abc1570db90cd601882c50571055e51f8156862f09f43b582b900620bbe177820d017625a215cc0b9032a06360158461031a0f92147c41909ce1d220c6c3730319055e02d87190e2e0a6c14785910e3609f43b581570d46259421e83ab05de00c423080b905720c5a177c53f03321f3c1b9850482af016c38c828f0b221c6c2b584c10a2611e433286430cda250441286cb05e2055a13ec45f12fe0dc429e877b0eb6221c21d8309140609f428041578e261c642c0805b0ed6055c2d982910a5614fc2568031061a02e41778317832a002a0abc44d08c2288c0ab84e70dda12042e4428f8982144c14d84790e2616043a388650d461994336894112e21b2c096828f0dda0b0412e89dd02961244257818b062614ac38d870714ae25fc2308156852b0c24501428f8cda18340f680690bde0f341e783170b7a12b429985d884ef138c4a1425589c61e4a0d4c13f0a4a063e0bf817b039605aa02dc71900b61bea0abc4e704ba163c2d780310832055c11e82370412020a0bbc10f11f103be0f989ad0fc1016e077805b0db904d626088450cd21faa02dc00308c2117c018844d02ee1c5c0c785610352016c3898945026a) (q (ReplayFast.packedGroup 6 0xdf409543338e26150c36e828b0d0e135425b814b02c605643768af50d96161419946878dba150c38b847b0a121a1c38384db141a01d636e828b15ea23cc03a828f0d951a1e3de86cb0c0b1374302467b9426135c0af845b0eb60c7c54445cb89be172a334c02b005e0454545423f82b628e20f8c10f03e10576163815d040e08fa1bfc4e5149d0df61bf837d08dd191648489790539025e00e80968c6b042c4c845f384c228ca1c3c69b0aa10db622e802f065a037c536836c82d70e1c2f9849b08d605aa319c5b301be0452304c02d0b2112ee2d98609058e056c01883a90975182616586058a861f422fbc6eb12ae1b222b4c5690061179e3e986da8bb7056454143b98d221e44498437787720ddc1d5802313fd038622f846101c1172e0ac84ba85a3043416845918b6603ec1d5843b05d212d21cec02b0b6603ec1d5843b00120ba41ce40df8a82037a1f2c1ed05360f920d0c1a115810db61b68a048a77056c531436d86da1724005448792960d5a23ac2c70b65115e12786ac80b70a6c02d442f88da209c369442b8b222b8a1f2c91902610e7e3328970866b0f0432a867d11ee11d423b87d308ae0cd20bec031134205f21a1c57b0e3d0a4639489fa828b1ce435186a90c0617140a289fc839b19a44ba419f845a182453841458536084a044c40b0992022208ec53b0fa103de29c882881c30cbc22d40bb8f02237c0a18025060902e60ad825d13e2211a05ac38705d2116a042ca5f0d2901560018055005a118416280b90b662a2c2958291016a0024105857905020a1c1eb82890856060409082a3127602140e8832f097213542f3871a816b02e41628461005600b41a181d507ba07fc21a842b06120f9202ac00300aa081416080f7016a001c05d80e10502117c0188a5d05de09640cf40f782c2296c4ee8589096d02d602a8205000602d4322845f0062162452e40b580aa000c2ed845f0062150c506405580060474226845d08be02d426e84d509b60a0c0e68007041a02ec01881450b420bbc2c4819f043e015407b4283801200c419785431171073608e845d010e000c05a84db09ba007426a844d0eb6161c2c4843100be03de36587070e2e121c35b40b5823a117c00180f7016a00c416181cc83a3099434940f7841600c43b58543085d02d608e845d073e021c22f80030062150c161875b001612d417484b703a210c40ac801d01ee02d42fb40f7850610e205ac0b510e2181407b8634873f047422f8003006209d62a1886700150476001863701c218cc25f84dd09aa136c00e8645041600c42a085cb0b66161c2c48579152a21bc15683d7010e09d43308667013a20fc08e828505120e7c39586d10d7a2bcc441897912490e7e00185cb04161c6c36583f1073e19f4413466781ae0442330c86f0cc109d6156886f003a02d413a8111013a00f410e86618e2e1b2c56286dc8c8b000c26a80e1000618dc01880030eb6002c4fa856881c3000c31b800507be02ec333803108760dc41b380e08c6f0b0c50b46338006176c0188541064e0e1c2d987b7023618cc3638aec8c67176c01880030a821edc2d983270242046c0aa85cb070e082c3198637086e0a1421e82890e2e21bc2d386cb07e2259442588268c6f02d413a8b0a8c67176c01880030a8212d41968087064e05543db801d02420e1c10585f70c6602d44388605022218d62c580968c6710dc44882848c0b02d44388111013117de20d88208bb7000c0058329022a285c01843298a820ca425a419f833e22442ed45e7903a1c5a2f2c51310f507360e881cc8ba30ebc1d984b485a71d640eac2d3050d07460e881d5096d0a9e153871288572244419819f8046223a070c3090896067c070842a8b970dc429c877a8b930eb41d487d883230644142411588b6198c3bf84b6810b021408a810485072244141456986521cfa199c1e50665155e37181ed0de510be25b815f024210bc01844ad84ba225222dc4b9134212d2214c32f0eee002a1d8c32f057a1e021c3c3ad075212d2193c4b7076212e215ec98d09710ae621b8833070a181213ec25d057909ee01e828483bb11f427941cf89921f7a0dcc46b0371073610687a683770bfc005418d8eb209fa0b5c08f0ea6126a047c49f0376126a02dc1ed0486016a039c7f30dd9004e13388748007004c1eb845d000601cc2098aa306420c740c6803105860a442b440738026117400183d70862004c22e800302d606340e783d7011e1de403981cd0dda1c5c36e8719128e1b2a039c08f0026117400181cf04fa05ac37683d7141610f42c38073113209ec22e83d715460ffc1938061160a0ab40ee427b8b061c620eec71b0cc21b720e6c45d07ae1464040878f039a0ec421d8ab710b1073e009845d000606340b58a0b011e0f5c01882c305de21644378a970dda1c5c29581d50e32263c2c184c108960e1c2ab830d095a19ac336867f08521d7a0c6c02d0eca0b1415c88da82d7004c22e89c90005023e009845d00060f5c4f089c914160c240b581cf011e07740c68030811f004c22e800314160c2404741dd87ae15e44bf827b08b501ce22e83d7154607741ff832700e5073e177808e82d7004c22e800313920f5c4f084e30a32077400d85c9039e00bc0b5858b14c5073e01882c310b226840e789b48b932784016818d0edd170601180210a51) (ReplayFast.packedGroup 6 0xb2c07a894d054a038c02686fb10361b72057c003011e14dc04f88cf00aa011454580bd01660cbc14780da813f0114001808f0a6e2a2c02a8075015e2534503809f07ae10d41ff80b50b0e12da04fc05500ea0114001808f151614dc05782cb129a02f4156809f09b612dc0a580b5155610d443b836b0aee0f7c0aa8121023613fc2948021037a2c2c02a8739152a1bec37683650c160382063c6170df502d6184829511e213fa057ca8b05de0b241b8888b09ea03da04fc0450006023c29b8055151602f403a80b3140e0b2c19780f5096a13742c38589003a027406d408f808a000c02a809f09aa05ac04783d70af210cc21d80af1361023e001809f09aa05ac02a88b300ea02d406389eb121a26742a0808f015e0b242bb875b0172210c0b08adf127610f456a8b070d52171436e829b1245031e05a8003013e135402a80450166031c21e871b0572028437d86ed0a16261c56a817188fe036a063c003008a027c26a80b500ea02cc04780af0eb601540638507093a04a409e8ad511662b9c5838a1502770aec35140c78006011404f84d5016a01d4059808f015e15dc3ad80c700aa22cc06fc6fb0dda1b2c14689db12f21692063c15502760dfc24e8127072606c4293408f89aa1edc3be808e816b027c02280b5016f000c26a8329064e02cc3c0890d131902d6001809f09aa01d401880af07ba0f7c1d840af8006027c26a816b008a10cc21d8309072a02bc1c880268167015406f8002813f000c022809f016e0f5c059886f0a561d0c02a81e90006011404f80b707ae02cc4378743016902de001817109b6060429585ad016e15dc3ad80c70172058449d81be818f0604295817100aa000c0d080da816f06042d68171013e0154001804513ea0e3406380b683430a3c0e881be818f00b406381a106ee28441d541a189b60c7c05c8a28818f23bc398831f145102de022838d13ea06040b8809f005a015400181a10756028405b800b0af20804295886f152a036c14786d9130e031c37b41a189b60c7c1a8841901b50606001817109b6027c0168a9500aa01142d980b303020ab416480fb079215dc1ee83df096e052c4c681a1087a1c6c37d883300462ac458580c71176247407041a190de0682070c34705f203820d0ca9511661c4c38d86fb0dda1c5c2c281f308f6253a0b8c09f005a2a5402a800302e214ac0d083dd07be10a42d382450df50be62c288c6834305c4295886f013e01540d081e9887a241c1ae8386816b14ac02a88b3152a1c5c1f880b50e0d05c604f802d000601142d982ad016615dc1ee83df08520cbc00e84bd096a26342c385890f8a20fc33040b38b660b240168003073a164204fc055000601d404f836d0061027e1e7800300ea16b404f84db0f6d027e02a8075079e0b2c2d68003008a02cc2bb83dd07be00c400581610b920c9c50e84bf0b0e162400e823b013e10f40b8409f886e13a4067809e82e32a5437d8171048902ce02a8075079e0b2c2d68003008a27d42b481a1087a10cc05985c9106d06864378a9500aa22cc38b83f10e0e05c405ac4cd136d02ce2918055086a10cc018800b06ce02cc01380b510320a940d040b580aa000c26e80b4834307a40d0417193de21bc54a88b30e261c6c38b8707107a11ec29784cd0d4a1a9c34f84c5101e196c19a82f9021a05c21e7c00300ea01143da85b2877b161437543878e361bec38b83f10e0e166426683870ee90ee638986fb0dda004408f858512ed09be309826e839b07343f5436d805a0f5c1b6437d891e1bb21b9caf506650a0e29a828286671b7428686b685df29e454540b58b660b2405a84bb110d078e0f1850f0aa50a0e0a889ca84eb056c54141d38e0a0abc37b418189be1824409875a816b05541934075808a000c02a8a170a86074c03a83d7016a19a4557850509aa161c14a83890a520ffc21a802113fd02d6022807507ae000c015854300aa285c0eb80b5005e0ddc1ff8587022901d6022802b0006150c02a8a1703ae02d4017818100ea19a44a982fa8303000c2a1802b005e1d6c25b84db050501d601780030a86011450b81d70056015405a8a4910de0b1c1bb83ab03021bec06d871703a201d20c0c02b0a86285c16386050c6600742c4888501b5055e1de815682c70e8c54040b5800e12f41ee82e91409011622f8461008a00c2047c4d508b501160228003009214fc17786fb0d96023c0b1812b096e1b7426a824f0d321c5a047c003008a012436581e505de1bec2ca828d0a7e117c22e86ed01b62bd40f989570d1a186c0c083650a0a2a5456a8373119e11fc197404989ba0472022c45d0006011405a804900aa023c09581d101b5056638f84cf0d99036e3a786fa811f1c6c19986fa809318142d340458006150c22f845d09aa233c04784b702c605640af88df0eb62b1c1a283410af209d418189d3008a012401f826915fe026406d844a861f15c43e940e18dbe1c7c34c86cc818f1bcc36b83b90d8902d602a800308ba1134389871b0df60ccc04780c711ae0744549408f8006150c02a846108be117426a867b119e038456383dd016a126c047857908d60e5458440c78256166438b847b0a12031a095c25903fa2972063c6ed018e1c1c0e8874e818f07cc38985850e2e0f0430286cb104e19fc34286430cb60c3c0638a950cca17bc2458489079e))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c1d388ce81131adc54a8ad5011215e41ec82eb08361ea419340898e0e015438a86cb15aa1c64044843107b21c4a038c02315aa2a540088141004e04f4283859d070a126c1d7807100aa111c07189b90015038e01f805701621fec40480e280e30504013813d09360ebc01f813f0d961bec03883050016015c10e82590dda1d3c3278719064a0c9a038c2e500e10ebe0ff8203159228821c2c02315aa2a540088141004e167409f86cb027a138426a80030e320e140ff81fd0fea1bea1c2c7150e0e00fc35b837781121ff4389403f84ca294a008ca95004600fc00885070b3a1bec24e84a11236135417387190af22b5454a82770d9608060fe87f4807f2a5456a855d00221bec1b48223043607f401f800310fe080402c873d04ee037a100ca9515aa157406f816589c606a443a849f069e006a01fcad50aba2a5400886fb06d2086c1008223007e002c26a849d093e148417182e504c1004654a8ad50046158c2ad8055088626ac0ff8abb10fe1adc01e824104b2098c14085a1071a1bb436582ad02ca293430e86210c1a196c1168761073a004438c87870e0d0da612c826b04c6037c022887e857f137428c4023952a147c011830309c2126a011ca9515aa147c15f8003004a008c1b484a1070a0c0443f871904ee1b2c281872d151215dc1bb82650436087c020800b08aa0aa21bbc7070d6e0e2c17d824105950da654a8ad5027a1c1c28f82770d960afc00187150e32157c1d7852b12da13f41b4800b040615e439b80470e261e2418986ed06ee10321d7ca9515aa04f415f87190a3e09dc36587070996000c38a855f08520da40058203075e15e2214c13d0e3209dc36584cb00061c542af807108620ebe39b87130f560dde338863b0d1d0afe56a8a950a3e135413b849b093a0c0c1c28301027a002c2ea807115de083429c803111a20afc1bb43a9875e21421ccc77301a6065217bc4c10a660e642a841db8b720bdc2dd41ad880e0d420ccc1ad03fe00bc0cc827f03b615e41c4c3d907ae13fc282838906e906b60ff83a9035a086a1d4c1ff04b20ea40cd87fc875309fc14280fb126e00c4231853d0b16100c1d4850487df0fa41f7844f0fc905ce0f284d3104e141c0b9440f91b21a3a1efc44f07610a0e2c18282841b08344e143dd90aa006a1e7c20b07c215e21d8c7070e2a1c4c15c89ef12ba194c3df43ab8d5e1b6c1cec3c104dd0e4632182b91445020e12c8525027e0e540fe89030f520e44041439583fa0964481802b01fe059c49d439187ea206206cc16901b10e360cd87dc870f10fc499886c8273298c015817c81e304e40788a00866b100419a83fc85f715dc4c942618a6e098417d437f8712287c1bf438394ea12f4331810310690dfe27b84b483c30e0c27e41598e061bd438086be810b1c7404286b90dbe1b342c9881112f2078203dc4bf096a0c343cf837f0b4e26743cd87b704120b2403d82390f2e097c0228a3f071a05641c8843f08160e1a1c8c6bd099e1ab21c6c725099e1b3a1c3c3cb089e164c1c386a30d4a1a9c3018643101e196c1f4846f08e215242a6810f0c9a1af4356829b0acd0e1e1598aa90b450a4e2c7829311890dfe017802b03f6216c070437b88c6119419285cb0061095e12b88dc86ef046c0b2423f858e0b2411f803084c323c428241bb84c2139409f85f30a4a127c10181ba85f309d417c815b13761dfc07f823b065623ba1b8c04506e213fc27e8817004a287a1b8c0450a3e148450f88170a090db61e0843f136d044e1088a3f0516084c13c87168183030408980e286d7096410e43678816201213dc6c10e4e1bdc20583cb100906b610e81ad04f50d9624d84d514450cfe4628356856715ec289886c82e705cc475833e84df043c2078476839f14b40e741ab89b212e2083c1b703cd03c60d5817880c7166c052810705661164031826f01e10d6e0f785fe867b07f4519433587f6040422d403b82c200ea07ac26503fa1fdc46e80f50ccd0cbe26e81fd01710ca651588c2864f233c51284b8861304fc24c801906b50be64dd832b02b613641938275114e002c1038843143219ca177c25d10e905c622780450de102260b880888597079426383c1001e043c23b86570cb217e440f880f0fc60cf4255833a82eb233c195890109aa229408d8175017509b60c2826c83d307a42384085887e1c7201dc6950076021215dc0450573213c3894231918e1acc11842b18fca1c7214ac7ed0d7107a608786b683bf0a342d240f381e604420c8c20b0321068603285850816260a0c0c07900bd05c6318863f0d1d04ce09984cf0a260dea0b5c5af14ed049626e80b8820b0fc423740f791e216c2075c10101c103a618f82ff06a90386022846681b721fc2d440bd83be0ac449240b7853607944b782ce816b1ba44eb86d6816716ac2d68104815f01142828125116a205c017802b1495027e07580e90459023e29f847480eb13644a1404d901e0edc4134045808a01d40018055011e2a2c29b80bd013e233c05782ef129a281c02683d7114a2a2421a83ff025210f420b86fb0a021e8c36e40af80060c8c05b404d813e000c0478537119e01540228a8b017a02cc1978171013e000c26a808f0a6e233c02a8045151602f4059832f096e01d405781650236127c1a0858f0482048427f873d0a0e27542bc874b085a) (ReplayFast.packedGroup 6 0x15dc3d787368197097c20b88e10e66032c37f81ba8197105c399832d11c2040c065877f040e08241c141bb94ea0fec4214197820604520c4c3250c461cdc0cb401f8c4e18a42fd80290b6e007c0c4845307a60c6a0d9c2710d62094436b417182e21bba0cbc1bb0f35052626e825d10aa242c00d86510f7606cc0a4418184ba259a0bec32b096904e602288ac826b134c0f28509061e24c2092c1d702d1005600a87370aee097c0928135003904ce4528716824b105c1ed825f030104861278747053604cc35140f189c62a1205cc5770249020604084570d5d020612882530d8500561e4873707ae02e400a80110b5a21fc07886570d460eac0908081033613fc283813082431aac58340f18e3221fc156801101e20b040398b070d52171419986fa81e31bb413886dd0b061834301887f002207b4155876105361fcc10a8073102200d42f786a90b6a17140d340738b261c5200ac0b907ae0f24078807308c6298404080150dd9020643f86570d460eac4568810802b1c642c1871b08fa004436e88ad002901ce07880b900220f5c1ed83d90e6e15dc19881970b6621fc38c807308060184040893711b606543558b070d461a9c306865b0dda0eac2c187cd0df5041e2c9836c80e7006c203858b0b0e05f42a2807302722634090817f020e079c281802506e901ce0b4871910fe225c0df80730252049c3c0819b05b501ce38a859300e506fe36186af05961b6a039c01105362044351860300e505f62c3858b003600ac0be84070e3221fc0d1c6cb0d6e1c1c28082ca832f02e41eb871908ca00442d58179115a1c1c38d87150b8e131c285836c82f31cdc0cb838881e30f6c1ec80f108ca118c1fc8afa81e302e42bb85b301e208dc4c2825d0bae05e2078c0b90b661cdc0a980f10a7a05e623687190dba1c6c57286ca81e30f642bb8331134201fc268840281731cdc2bb82a7127205e450b8031017205844c240b9854e24e40bc80b907b60f6413480f109aa274c3c083f3057905e61ed83d907ee11942d58af081e316cc545852b037d02e615383d7088e24e41e2801b07b21cdc2bb84dd10761ddc0aa80b901e20c1c1f983f7143a259c50b8a8b0efa09040f383790a4605e41cb81290346009c10c80ad050d0a9e39b85ad05d20a9c0aa8a1c85d320dc19687d8854f16b415385af07b609a44e982db0ed60b14196808108050b6e3768271018d0a9e2c383f3096904061ec8009000e2154209831d04ba0ff420081010ab109ce2718519094e098c1ee424d82aa1e2a10cc0110dba1bec14583730c0220ba10bc36106bd080e37783cb0de1080638b86fb0d961c641ad86dc812f025c20d40ef80221bec38986ed154a03ba0ddc41309b60c943a183b3066906de0f286db09a6179a0d4c44f100901d640c808f0e6e1a82038c263027e01d40bf81b700e10506213873680e304fc4ad402d867e0d5c1fe8403005a28c201ec009042d008e1f0889880232b5403880450e2a008c008871b02821bec0ff8a9510fe142c1e686cb03ca00f42a381d10e261c1c4ae84d312b2196201ec1410df62a540ff8023079a15e40388019007a062e39b83d9042e104c48083250a820d5a01ec6b7008a21fc0ff87150ac21c4c549844f100a0224376828904b21e7401e821c8283011438a802300221c6c2ae81410d6e043c0c58707152a21fc28581df06d21a9c33c865b0e262a4c3d6418b8d6e01140c586210cb621fc1ce418b8d6e0b6c197828d1245050603880450e2a008c008871b0aba151c0e887130e0e21fc285895d0ff2077a038c02309aa2a5202bc4d312e9008e01186cb0e32004438d80570dda215c336867f03ca1c6426485c716021c6a02bc0230d96079438c84c90022171c001871b0ab62b5443f82590a162c043b8867f0df619b44ee814b0315008e54a802304ba138c19e8ad480472b5427182630352008c131813f09c606a400b81648047138c00d854708d200460118ad5152a00444d480570282098c13b83cd027e138c13988750eae06f439e8577093e1e040698aa105c610e438a82610e32059420b80708283008c56a801113522a540a084d5008a14dc25a84b7143e1d2a0a0c6cb15aa008c00889a90df60a2438c82010e321b2c0a0857900ae2b54011801113521bec1448a9513c61cdc09e84a1134a193c12c86ec8283015c38c800301d31c54038c71310fe0f7a02bc02315aa2a5400889a90df6015c270828908fe01c433c87131526022635b810f12461884022865b0e2a21fc3d6407180462b5400889a90df62a542ae8219093a141c1b4405784c609dc09f8273037621543a74011952a2b54008813d00ae080c00581fd03fe050409f807109aa0c9c53a82e90a6e02ba038ca9515aa004409f805703fa07fc038855d000621fc06f405780462b5454a80110282009c09e813f007e1adc02b84e109aa093202bcad500462a540088141004e00fc35b8071027a04fc2ae80890df60da410e805701d209344e987fd08350936365870700061c641bb871481d32a5456a813d001604fc00c86b70d96008c074867900061c64041871506161bb412682a681132a5456a8011027e008c0a08027007e006435b86cb027a015438a844701c6002c04480e90e32020c18586ed049a0a9c182c73708610a9e37686b70ac6156c38982a70fce0682074c0e9063e)) (q (ReplayFast.packedGroup 6 0x1e6400c84db064a1ea4016410383e616f42dc85d9021209b2077ca9101dd017e065805e820306cc0a240db8022036a078c1ed033d03a62be81ba81c711e417b40d980222b5a05bc24f016d016e2be805a8187132421540c180222552004c00901e102fe2ca81de8167130428b40af89820a0a056c57d069902560fe8256811f14dc27e40418e6223ba005c0410015011e023800a806700cc0054007800e02fa002c005017d022600887190df6171c122408580e62062041c253059501ce2bb83db0e6e0f64039823b047205740a9898d106e20e404182fb010a007407a40858642105420140838cf20052039c3f50e6e01e44f2868b00290176017802b01c2023a027c507008a0164027807310fe004438c87150e26167c22786a70762196c3dc8a9303d1013e02c84e3007a011439e85210a0e013c1778413002221fc28c801510461aac00d825d088e1c6415286dd160615e40f5820900ba030401582c908ca079c2d9817f0a5604a40dd82510d6a1aec2638106809f016427185190a0e011401e807f020206cc43f801102da1c6436e87150dda1adc04a886d0b26160c0f6810f07ca1a74354804f0b8a0dcc3e386fb0b6a23a4574407f90fe01f61c586dd0d6e0fc40f8405980b201f402285070105016603e8045007a1cf4061850700b2125403f80ad03d621fc27084bf010a0222056c57907b202ca044c4e10dca234c098884b085d021600880e90d461a9435486030c1a203c2e280af068e160c0088085038e1b6c364892703ca0f9a042c3c1024901fe02c804509c2021202cc05900fa00f4022873d0186141c2c7824100fe0224056849f05fe02cc06c887f0022038c074c13110da1b82071c6dd0d4a203c351860d15221c4c38c86cb0dda1324097820703da01a40e388c081b321fc04a40b38af2083439b87cf01b102b602285210e7a12640a183cf015a14f4190877b07460d42056c00500121f3c018876b0159022603f8579007a01f402c858f0482011443f808900121e04094809481631b84378813b026102be36286eb0782209a04ac0110dba1c5437681ed0205022605d82e711bd01fe01e807d00b201142bb820b0eb2237c17182ff011201fc042c0e90e3101fe41c83fc80b301f4022887f080e01fc042841700b10226022851f005e14fc3e580bb11be083c172896a810b02bc03fc41308321384203807d008a00f439e8507010a020c1e788df06960d0417f800b0eb202c4044807f050102262d685af0ed60ed427d828500ff0a24044407d808a00f404a807d09c2104c06988df05fe002c1048579008e162c481407d812a0114223803d0e7a02bc20b80150b16208c03e82a500fd02be01e80450a0e02ca04ac045007a141c04a80af13d602ce236801101661c74366870910da079406b40b388da21fc05986cf0dc21c2c0f2813101af212c3e940b38022113c43683910d4502be04a8315008a21fc01e8507003202bc38c8081037e04c414d848c815f011404a80d3015e02ca069c3e1121502ce270803d0a42237c243802f0a7a22dc0ce85b30a0a0dc41d18358815f138404a803d008a0b041e788df090e0a4c5304095807a011439e80af002a1cdc4f5809505820e6204ac50710fe2c0c2468094815f0114223803d0e7a208c2bc890b054a082400580af11be13842c4805f00ff0174060802b059201fc1cd40af89260b8c2c78233080102b60568194812b1aac58185a4810f102c0d4403d807a07fc0fe85210e7a021c13184a7027e059443a87b909c609cc04a80910126088c24f80d3154202bc29f853d016600c2043c04510fe00f40ff81fd0a0e01d2041c87f00eb1aac06f405983461c6201ec0450e7a147c28383cd0af20f2403a8059003200f44d48083010e138406b8737088e21fc071800b05ce0bac1aa83b70e26048c093c44f0e29048e549846f0cae1964321880f0246049610386ca81af04f422a8427155a05a2043c03d0a3e26a4041805900ea15e41e483cd008a148406b87fb0ee616cc2248737089a0874549887f0482049404386f50d7e201439040879526021c35c82cb0d99021e3df8643010d049638486b5100a1baa06bc51f007a0f1c4d4808300ea15e41e680450e7a049416282c30b5e1154018844701c6002c17582ed0769021e32b8104810714fc29e84f900620b1413f403d807a16241ea403d80b201d41e680450a0e020c1208087007a035a07bc5f70df1035e2bc83c90e6e2a44008887f15261aac2cf86a30c1a190c0a386fd02b20c4c1f740878106090402c8045010e0ab404bc0110e2a1bec45f86b6810f147c03a8083010e0f3402c80190af2025c2c588c50b1616ac4d7846502f1025e1e68059003201d42bc8a610b66162c29f84f9135e0c240b481270e6d020e1e68059003201d42bc851f134a163c29284990e6e106c043835505d60cdc4578082810f0f0c1d28083927a298202cc0750af20f34022873d0a3e141c221805904ca11fc1ea80d70b1e035423680971522004443f8047010e226c355859f01fe1a8c35285b30c1a203c29587d5028d01d62bc83cd0a42147c12c83d5134a14941ca8903008e020c005844305da084c16380f700e9084e0ce80310a7a1412103c4c9104d047608e81d7806214e43db405f80f2097c00e807d01ea017a0ddc7a50425040e2c987ff1021032e12f80790196) (q (ReplayFast.packedGroup 6 0x1bc4125829108161bec03e86e1086203041e4804c80fb161408780bb00fa11341568a8a818307fc1e680c10a261c9205fc04309ba14dc0a184b5061a12dc0a5804902aa026402280b5017e080c0b886ef087e043c20584710cae1954321869f0c8e0fbc210855b06ba21b4283808e817f010c12584dd0a6e050c25a830d096e052c02481550132011405a843f010e2a4c05f8295089a2a2c156839d0e12075c16286fb06e20d0c45f40bf887e021c26e86550cbe1a7c2e2881113f61b7c37d826303fe28cc159871e8087137429b8143096a0c3425b814b0092055404c8045016a1ae435d86b1089e161405f86af1526010a05fc6b10b0a1aec1e5843f089e0c3426e892b080e0fbc32086430d3e195c15987e90d7a1ad41a48070816b02d42c986ba816b164c05a824b0de102ee2058878816b15b42b585650b261c7415886f10d76102c44e83ee804b14dc25b84b5008a22d41bf8a1f09fe009447840998a6e12d4022817d0e6e20e44768a8b016a1d9415684171512022e0d9809680ef20e403b407f91ae0fa203ec24301e101ae022806a80f717440cb406b90fe1a7c401405987761144237402f89c2016424e849b0cba0c0c17f802e80cb0acc1cf86a28067043c129808a800b03ec002402f89fe140c1d68374803301f4389813102ca02ec00c8041008a0ce403e84a30a5604e400882bb10fe0a3c5498033005e113c35d824b00c9010611f825d0082211a026c06b0d45006605d81650272006436a850b008a1b3c227843f009a1b1409d86ad0816043c0c58470809b10fc227850b0b0a021c35681d10d8615f40f680fc8033217403e8019008a01340b280bb03a21064098852b027202fc03d80d5119e284c03f89bd10e20d1404c80cf01e5035609c804510fe02ec03e81650a5601ec4678323063e037c3b5802b079e0b4a05fc1390242074436e407b947e1c9446685570de61cac2c280fc80cb01142058065021e021c39388070d461a9c2b9865b12bd01ae321858501a9013600c80bb067201f40b28139008a21fc54982bb0022128c0198127005f09ec1b3850b01ce1aea015c02f0056038431b40338dee05c43588177100d006602280bb02ca04c4295813b003200cc16082c7059200c4523832300f621bc00888bb02c616bc352804d076900ce0b280bb0a5604c403e85b3089a04ec112852b027212d425b8a0d0f6e0c3418f83a902c2039447780330f2e0a7c2bc8b030792004443f8a93160e1c6c35186a90a6214bc32185c507d61a0c03540bb80fa1c4c05f816500fa02ec02284a30272035c38886eb0e16142c00889ef01cf113c2c2886d01fa0e1c35181f703ea190c16e83e881af14ac0b28045017604c405f8715087e257406b86550ab6161434f8ae710d9035e204844f087e257432b864307d20c3425a40d587da25842b940bf80fa0aea05dc52b02ca050c02287070e3621fc00886cb03ca134c28580d68137142c435407f893e046c46f407d82ca04c4295817d00fa026c03f8ae90df6011443f84b7114a046c09480d51202006c008883d0d4e196c073850b01ee02ec52a8085017d03de13a8071020102fe35485c50d4a203c080828d146602fc07b86ad0782048a073c711073a1b0203fc07d026201fc2c740b5896a0cb41ff85b301fe045203fc1650a56105c48780b5008a21bc03f40b582ca01f4098852b02fa2a2404dc4b507e6163a03ec165026214ac022807d0e6e12dc4878155023622940a3407d82ca04c4295815301ce054c022887f016a0594295886f013601f41bd8742813704e405a804502a621bc0848165026214ac00c826900f6026c1928413067e1d0a0a9c165026214ac0be8a88828f169c0bc40bf8a160a3405f86a70d52196c2e2839d01ed039e0ba84b6816b0424285804504ca099c2958165121e032c29782410272054c37d8b03016a051c36786c90d8a1b0c21f83c10afa02b430a85cd027a0ca4352869d09de061c07380a701462644308810305e60e020a3c50b03ca051c1678815036d054e295815302c902d637d82af0d8a02d437581e50d4a134c4ac410982ca04e402281090196099c13286d50dce22ac0ca81d3016d042609c81090d820114455815e82131b04022816504b2098c4d186d503ca067449281d3026a00b40848710833b1b04022872702ca14ac30d86210d3e196c45582b3073a1cac4808710832b14ac0a9c1310eca054c098852b02fa2ba20a9c737096a054c25b418b8caa1a7c060415f8dce204412886a70d52196c2e2852b0536043c53882d5055a152c2d9844d08e504d60ff815e82630114098409b8d96062c04d843f0e4a04d4370418b947e079404d80d781ae201a098c16509aa04c426e84bf02f31b2c437813901821a9440783f1104d05962e3871882131cac45581090e4d04c638d84db0a5a1c62082c65502090496092813082bf15e426a818a82bb127c171878082b307f41b5415382be23b2068c0d1000d030e28580c2829314d43a8414794e602b20a2c46d0111050e26e879e81fb10fc1e5838709da253a04dc70d0d9203f436d4047808e002c04d413d9366168a07cc2350979010e1e5843f092e0fa2003c00701f20012003c04301f2001a09dc25f0d2504c61978148824b097417c40878796021a091c4d3104d017e20b805e82130acc3fc839c81fb03f43a2402d8826) (ReplayFast.packedGroup 6 0x46417085bc8003160c306824303da164c00083d3006a17bc4e68479094a05344e08136805300a41e980f08053090c01f80291162043c1df83bb009d00a60148052807f160c08680c508e60b5421183bb0a96153c2b783d10ece12ba014c5dd0bbe00a4324814900b20eec2088473059a0cea01cc6dd04860df405d80391126014c2f0806c806f027c15b813c804704a4012853704f204ca006c0550e2a164c43f801100561bb413582b9017a1c4c2c2800d0dba07b4408829b0486016c351869d01d218342f7862500d204642118421006e02fc054400d80aa0ae443f80bd00561bb438983670d6e1c542c9801103fe008c132803f05120a8c2d186a30d3a190c312842106ba003422280570d2a0a3c0128a2280af1cf448f808f1445003602a82b90e2a21fc05e8593002200fc14485a30d3a1894210835d0d4e196c352880f0d46190c2fc89a9054600ac376871306ce1adc132844708620bac173800d0e2e1cf448f8364801b02f4376871306ce1adc006808f09fa0e5c511852b076e0a3c0678934801b1bb41c7895d0e0e074420c828f0e320d4c365830b019e003412487e2807f015415c887f017a00ac376871306ce1adc132802303fe1c542c9803f043a111421882eb05ce0bb402b869d0c4a108c05082850502064c3b58849004e01f42d783b480af01542238715002221b42838aeb09fa009c29e8397078a0acc48f871680971a7c060402b80aa1c542c9804b058221fc03986a90b8a00ac1f180570dba01dc038892280af1b2c090829b0e2e0234491402b80aa21fc03986a30c8600ac160804b0d961c542c982b9017a034c02e805702ce288c49d802f0dba048438b40738e2a164c00888110b4601c436e4057817a1c4c02a82b910fe1c542c9804b0d3a1a9c35486250cb61714211895d01421c1c3ce813b00e500ae02586cb00aa0814160887f00ae02f402a82b90e361c542c980110a16026c352869d101e18940e784230e320284015808303a9015e38d804b0d96015438a859300220064285809b0d4a203c02b81cf0e0e022c38c408380aa0f3a039c28912450186365870701061ada025c04b0e2e144c02a87150b26004443f859f0d461a9c33286430cda196c02a887f00961c5c289825d0022081416084ad0e3211e426089f905e201842c0871310aa096c383839d0d6d018612e8205058208e403084ad0e3227740a5827d00aa1c5425784b10a560c3452b844d107203ac1d88713074a139c0d689828097015438a859304ba004410282ef0096101c43f85a30d46190c1608073095a08e4389871900c216044c1404b85120a6c02586dc8117136c0c4404f9322090c16a81c9052e173a01cc039009d01f61c781e080f703243a6400b89ae011403d807d011627b407f82c5013a0294397813f1286008c17f8a550af2002c11081bd08d60aa2052c4d700f6022c4f680ff013a0b1415687b903660aec02286ed0e2a1c4c2c280a5061a06ac0a582310c1e18ec0d086b6814b2a4c1dc409d849a0c9439b84048117135c25a831f011629541e6408b8bb6291c3dc82c5008a0ab4045407d89ae14dc03e8a83096a0b140aa8370812b1a8c34e86110c4a108c21080a5014e00441b183610bde120c081408582a20ad411540778dba0254389404f806a08b2023c019105602c2010c273009e0c140cd845509fe07640b4400580420a8400281908063137420983250e6a0ff42d5837a800f011431b8031008e1704088882d013a01dc39b800700920e32023c08f09fe0dbc0cd804715d100ee0958839007620dc2a080f2807709640fe80b90f2e24ec042803a81e720dc174832d0e6e03e4202407384ba01cc41140b98172032c09240a9806e0314054402f808a00ba078c0370845039e2c184c10cd619f43d0814f01c616e431540dd8b06130423c864b0b7e21a42f8892f0cd619f433b81c305ae18f40a780e303c6007a068c1fd008a1f5c10f80dd1562202c15489a50a7a06bc4ef850280e30a2414681590df60b043ce80d10f2d002609f84dd0f2601c424f834f0011024626e825d03f6056c0c080410a76006c04881430b5a08f205ec7130127113c026c0450e2900ce00780bd0c5e00ca01ec12d11960b6200fc5970a5a22a40ee85150aa6007c16c400989c60024131813f04aa01bc00d8093009a27641118a5504ee127c0de8301007a149a046c9eb082e0bbc02f406f827e138c131817b02fe072c03881b50fae063a019c10f04a600cc037808c81cb06140c1821681c315f435740df8032073206bc6810fa90356386857f0db5033e26786968183004443640bf85c217b205dc29905a102d64398718816321bc2cf4099828210c203ec4df0239013613289d309aa17cc038880d128604fc0ff809315420e4c516815d04c2149a024c7550336202a021c1f5062d009602184dd0a6e12dc0aa80490049010e02184dd0a6e099c0248143096e055404c804510fe004425a8693009a17541d08a1f011e141c0ae81290162137402285370286012425b81550132010c43f82670d2627bc02685d5096a287c04785070e260aec008830d0b26167c35186a70c86196c227895d077a0fa2026c04510fe1c4c0088537096a0c34022804d0e2a1c1c38b844f0bc901362c286ec8087010c26e8537028612d418684b7029601240aa8099008a02d405f871d0562)))) (q (q (ReplayFast.packedGroup 6 0x138c00e800900061c54008801910de041c383400f803a006c022871500122a5c00c801f0272000437d802708a2114c015871708821c64383871b098614240ab869b001d00ae004801d003e006c00c87190e0e0fc438d86b70e2e09bc261850901ad009e00f801b003a01141c5871510de21fc02581048037009c131801f0036138c292806e804f007c00e80090002051200fc027003e1c52013c0090005007e00f8259083a008a00fc41d003a04e40048001003e098c3cc88550d6e101c15c88c901dd007e44b841d003d0076004801d0006009c014c501003d009e01480010df6002400187150b36004400e802710fe18e435b870707e21a9c32d826e804f00a40fe8009000600741e68026805309640048003003a008e00880010df621fc14687950d52171401188551245008e00880010df61e54353865b0d6e043c54980bd08e10076022871504ca0024000801d123e0a3c38c887f0e2e144c03280750252034440c401d89d60072010c71911920ec200ec01100021bec02287150b36002443f87190e0e0a343ca86a30d4a1a7435386650c86203c308865b0d1e1c4c2a38417000a12fc12a83f10e2e02d44b88865126a144c262851d0a5614cc3e982f5003a11cc22684530b661cec4c882ad0bfa028c08b81f8803b043431a400f89e60394278400980121c4c007802109ba007401180f50075008e01084dd09aa00040228715087e1c5c28980748043000437d85470042004435b8af50a02011445f87148043151c01d401f80021bec57a8096801f074401687130013000437d83e30022011438a887f051a1e5435186a70d52183432d85c512ba1c1c0e889230012047a006c1f30b360a34285843f012a1692004c0910b56050a003c04500be009a002c3e300021bec00886cb00061c1c43f84cb0f2a1a8c35386a90bd2183440f865b0b8a1e14376805f0d6e0e2c129800f062203b40194001800e001438c80010e36015438a82b900220034418848500562a4409c86ed10de006426088c910fe0024010804b070e037426280470d4a1a7430d867d06c20d8c0fa8229044e054433b8625053a007a010c339001a1214011400d800a1c6438b8007008a232438980010e360ae40088715027200ac376887f001a0ec41b380cd0d95001e02a8715002200840038717000a1c64000871b00aa1c5400883e3027200ac376801910de008c260833908261e6436e81ed01ba0f441e980e70c3219d44fc81c1007a2442011c00110de006438b80050e32015438a80110e0e130c08340098022026a003c0230012001a013c38b10fe018438c4023801201540088005000204e401582730e361c6436e8707053621fc42085a28013002402a871500220014000813900561bb433c8241004609cc38d8719154a1b7435b858303da0a6c43f80d901d2016c08780190d4e014409e858d0a16196c15b82b5034a107c46088b08047015438a801100430014000813900561bb438d87190d96003604d880110ad0026004841700260014000847f0e361c6436580c30db9002e38c8aa50d9607343834009882e004c003c6cb0e0e001438c84cb00022a9401580df0dd90016000871b00aa1c54008813900561bb4002887f0032142c04d81070d4a1c1c40787df0d9600c415c8713017a0d9c055400580561bb400386dd03da001436584bf00021c6c02a8715015a1a8c34e86a70c06196c4f3887f0252002438b849d093e11ac0dc8393004e06c4005870712ba0e7438982bf0d6d002e00582ff03190026000871b00aa004409c802b0dda11ec266870700620ae438985850ba5001e00286cb00021c6c02a8715002204e401586ed125600242038717099a026c38386a30062074432182b90e2602f4444400580aa1c5401586ed000a1b7426984cf0e0e1c5c23f86b7005a21fc0438712800b05b4000871b027200ac3768211000a144413c89e70c061a8c3a24005853600ac37681ed049212fc000805502721c5c43f881101d21a943548129025e05bc40785c5093a1f0416a82cf0a0e043415a801911821552000c055001a000400387190862009429b890f01321cdc00e89cf0ef6001409a8a44800f001c144800103fe003402a87150056128c010871700ca04a410d8a9b04ca0662003c00103fe003402a87150b2621fc008802b0dda168c352880f000e008438c87170a261304032812900460904124850104361b2c28d82a30e0e1f5429580490609008e000802b001a001c01087170e321bb42c180550e2a164c43f80110b461a9440786a30cda144c071866513f2019426080af004607d40fb8029056e08a42ec849105ae010a014c5a30d52171409e81a7021604340ed873a800f015438a859310fe00442d186a90b8a0004006802b004a14dc48789230eca026400e841704ca16bc09a80068047015438a859310fe00442d186a70cb61a9440786a30cda1834000800d07c600ac37684a30b06021401080370e2e11e428984c10bde038c1e883d30bb21d9c2f1862d092208bc18c839d00d9000600683e300aa1c542c9887f002200ac376826b0dba07b4408829b0486016c35186a50d3a1a9c35480e90c1a19b440786250cb6171401187190b06021401b8039055a00a422684510b66176439d852b0bea18b42f580a9000200d42b783d111c61d9c0a784b3098e0b7a01ac5ef084a) (ReplayFast.packedGroup 4 0x1c542cd83e30012001c39c86ed00622c0c21f878d0d461aa4301860d0b8a2bd438c86dd0b06090c10a80370071001e005800900021bec00386dd0e3207bc14580cb0172022c35b838b0102248c365870707e2187430f85f90c06207c40781730225001e00486dd001e0f04005833900120054003801b008a000437d86b710fe01ac32a826e8037097403c841702d62382003c00f0672128c003800a801f128c00587070826120436584c900121b74365824f0002022401780c68017002400086fb001e000c38a82b90b36002c38987191192160400d870713d60a3c100401b8e32000c38a887f081d002e00780030032002c12e801b05de008c20d401b8e26000437d801905162a4c00780030e2a166c15c81ef0022024c38c86b7016a1c5c2c0810f04a2018c2ba85bf0bde130430385c50b8619bc32b8215038a02cc03d400b8d6e002c365400f8e26024c00d83f113de003c00c401b809a107443f813b1526107426d801900021bec46486b70516043c238865f00820bf200cc0090db9003e00086fb008a245438a400b80021bec145868300d6186a004c009001e099400584190b1e12fc147801d00020222005c009000621fc0048003001e002c2a380208017002400d84bf003a0064007801f00be002c376401f8012000c010401b897e)) (q (ReplayFast.packedGroup 3 0x2c3068585118e052c02287150796024c32186030516003c26e800d04ce00444178129097205ec186801700fd0036007802500021bec00386ed055e0064005860d0b0a011438a83cb048e024c00686c08017000437d80450e2a006414586a30afa1e32001c0030e25001600088808007001400d80150946000c00384e30a3200a2002c0150946002c002401b80021bec00a84a300061c542cd80070dda160c1f1800910fe2c0c06d8af50dba1a8c354824300b618342e288e70071005638c800f000e011415f80288017002c007c0450e2a001c37680010df60abc2cd8009087e1b7405b86ca8017004400086fb008a) (q (ReplayFast.packedGroup 2 0x91c1e5822d00ce003400886bf01c210fc32287a30b6a17ba008c00d00021bec00386ed055e0064121800b0c1a161446380450e2a0f2c0048739000a004c00885ef09521c62009c0070dda16140498643001e00240008739000a0fa42038409002602d42f7828f01a9003600086fb000e1bb415780190486) (ReplayFast.packedGroup 1 0x3000e1bb400c824300021bec005860d0012011438a82af001e05b439c80050b0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821655 : (runProg 6 (evenMask 217) (s1821655,get4 s1821655 0) p1821655).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h42 h60 h63 h106 h113 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u127 := (R (R (R Z4122 u42 42) u63 63) u106 106)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u32 := (R (R (R Z4091 u42 42) u96 96) u106 106)
  have u48 := (R (R (R Z4115 u42 42) u106 106) u112 112)
  have u56 := (R (R (R Z4119 u42 42) u106 106) u120 120)
  have u62 := (R (R (R Z4121 u42 42) u106 106) u126 126)
  have good : Claims4 f s1821655 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1251 121),(R Z2220 u123 123),Z3564⟩,⟨(R Z521 u67 67),(R Z1477 u125 125),(R u57 Z2503 57),Z3829⟩,⟨(R u71 Z730 71),Z1725,(R Z2750 u125 125),Z4083⟩,⟨Z1004,Z1926,(R u57 Z3013 57),Z1004⟩⟩,⟨⟨(R u70 Z277 70),(R Z1320 u122 122),Z2297,Z3618⟩,⟨Z580,Z1512,(R (R Z2592 u113 113) u122 122),Z3875⟩,⟨(R u65 Z830 65),Z1777,Z2786,Z4126⟩,⟨(R Z1056 u69 69),(R u7 Z1978 7),(R (R u62 Z3180 62) u64 64),(R Z1056 u69 69)⟩⟩,⟨⟨(R u65 Z403 65),Z1375,(R u48 Z2333 48),Z3718⟩,⟨(R Z632 u69 69),(R u127 Z1573 127),(R u56 Z2648 56),Z4027⟩,⟨Z889,Z1827,(R u127 Z2849 127),Z889⟩,⟨(R u7 Z1113 7),(R u56 (R u48 Z2028 48) 56),Z3333,(R u7 Z1113 7)⟩⟩,⟨⟨Z474,Z1415,(R u127 Z2424 127),Z3775⟩,⟨(R u70 Z679 70),(R u1 Z1659 1),(R u124 Z2687 124),Z4054⟩,⟨Z939,Z1866,(R u57 Z2917 57),Z939⟩,⟨(R u56 (R u32 Z1172 32) 56),(R Z2112 u106 106),Z3424,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1258 121),(R u48 Z2228 48),Z3572⟩,⟨Z527,Z1481,Z2562,Z3833⟩,⟨(R u48 Z746 48),(R (R Z1744 u66 66) u106 106),(R u56 Z2754 56),Z4103⟩,⟨(R Z1025 u5 5),(R u70 Z1941 70),(R u128 (R u124 Z3096 124) 128),(R Z1025 u5 5)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1333,Z2304,Z3641⟩,⟨(R Z601 u5 5),(R (R Z1531 u96 96) u126 126),Z2610,Z3879⟩,⟨Z845,Z1784,(R (R Z2805 u120 120) u126 126),Z4147⟩,⟨(R u6 Z1074 6),(R u71 Z1997 71),(R (R u62 Z3184 62) u64 64),(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z411 65),(R u32 Z1380 32),(R (R (R Z2378 u106 106) u112 112) u126 126),Z3726⟩,⟨(R u6 Z651 6),(R u127 Z1579 127),(R u56 Z2654 56),Z4036⟩,⟨(R Z896 u66 66),Z1834,(R u56 Z2865 56),(R Z896 u66 66)⟩,⟨(R u7 Z1130 7),Z2064,Z3351,(R u7 Z1130 7)⟩⟩,⟨⟨Z493,(R Z1422 u96 96),(R u48 Z2437 48),Z3784⟩,⟨(R u7 Z691 7),(R u65 Z1679 65),(R Z2696 u120 120),Z4063⟩,⟨(R Z949 u67 67),Z1884,(R u57 Z2923 57),(R Z949 u67 67)⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),Z2191,Z3434,(R (R (R Z1214 u72 72) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1269,(R (R Z2247 u42 42) u60 60),Z3589⟩,⟨Z562,(R u62 Z1488 62),Z2567,Z3840⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1752,(R u62 Z2758 62),Z4108⟩,⟨Z1035,(R u70 Z1949 70),(R u62 (R u57 Z3110 57) 62),Z1035⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1347,Z2317,Z3652⟩,⟨Z612,(R u32 Z1536 32),Z2618,Z4017⟩,⟨Z858,(R Z1795 u67 67),(R u56 Z2810 56),Z858⟩,⟨(R u70 Z1093 70),(R u71 Z2003 71),(R u127 Z3257 127),(R u70 Z1093 70)⟩⟩,⟨⟨Z433,(R u32 Z1387 32),(R u48 Z2384 48),Z3756⟩,⟨(R u70 Z664 70),(R (R u32 Z1610 32) u64 64),Z2663,Z4041⟩,⟨Z916,Z1846,(R (R u56 Z2880 56) u64 64),Z916⟩,⟨(R u71 Z1148 71),(R u57 Z2081 57),Z3378,(R u71 Z1148 71)⟩⟩,⟨⟨Z503,Z1452,(R (R u48 Z2458 48) u64 64),Z3791⟩,⟨Z709,Z1693,Z2721,Z4068⟩,⟨Z976,Z1892,(R u57 Z2927 57),Z976⟩,⟨(R u57 Z1226 57),Z2195,Z3462,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1306,(R u124 Z2269 124),Z3614⟩,⟨Z575,(R u32 Z1493 32),Z2586,Z3866⟩,⟨(R u1 Z802 1),(R Z1768 u3 3),(R u62 (R u56 Z2767 56) 62),(R (R Z4117 u42 42) u106 106)⟩,⟨Z1045,(R u7 Z1965 7),(R u57 Z3123 57),Z1045⟩⟩,⟨⟨(R u1 Z376 1),(R Z1371 u123 123),(R Z2327 u125 125),Z3661⟩,⟨Z622,Z1545,(R (R Z2644 u113 113) u123 123),Z4022⟩,⟨Z872,Z1799,Z2844,Z872⟩,⟨(R u70 Z1100 70),(R u48 Z2016 48),Z3319,(R u70 Z1100 70)⟩⟩,⟨⟨Z459,(R u124 Z1405 124),Z2395,Z3761⟩,⟨(R u70 Z673 70),(R u1 Z1647 1),Z2677,Z4049⟩,⟨Z931,Z1850,(R (R u56 Z2885 56) u64 64),Z931⟩,⟨(R u71 Z1155 71),(R u121 Z2104 121),Z3385,(R u71 Z1155 71)⟩⟩,⟨⟨Z510,Z1462,(R u57 Z2490 57),Z3823⟩,⟨(R u71 Z723 71),Z1705,Z2730,Z4078⟩,⟨Z1000,(R Z1904 u69 69),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z1000⟩,⟨(R u57 Z1234 57),Z2209,Z3510,(R u57 Z1234 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z1252 121),(R Z2221 u123 123),Z3566⟩,⟨(R Z522 u67 67),(R Z1478 u125 125),(R u57 Z2506 57),Z3830⟩,⟨(R u71 Z732 71),Z1731,(R (R Z2751 u113 113) u125 125),Z4084⟩,⟨Z1013,(R u70 Z1935 70),(R u57 Z3014 57),Z1013⟩⟩,⟨⟨(R u70 Z278 70),(R Z1321 u122 122),Z2299,Z3619⟩,⟨Z590,Z1513,Z2594,Z3876⟩,⟨(R u65 Z832 65),Z1778,(R (R Z2800 u120 120) u126 126),Z4127⟩,⟨(R u6 Z1060 6),(R u71 Z1988 71),(R (R u62 Z3181 62) u64 64),(R u6 Z1060 6)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1376 32),(R u62 (R u48 Z2343 48) 62),Z3719⟩,⟨Z633,(R u127 Z1575 127),Z2650,Z4032⟩,⟨(R Z892 u66 66),Z1828,(R u127 Z2850 127),(R Z892 u66 66)⟩,⟨(R u7 Z1116 7),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3335,(R u7 Z1116 7)⟩⟩,⟨⟨Z481,(R u124 Z1416 124),(R u127 Z2425 127),Z3776⟩,⟨Z682,(R u65 Z1670 65),(R u124 Z2688 124),Z4056⟩,⟨Z942,Z1869,(R u57 Z2918 57),Z942⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2170,Z3425,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z1260 121),(R u48 Z2230 48),Z3574⟩,⟨Z552,(R u32 Z1482 32),Z2563,Z3835⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z1745 u66 66) u106 106),(R u62 (R u56 Z2755 56) 62),Z4104⟩,⟨(R Z1027 u5 5),(R u70 Z1944 70),(R u128 (R u124 Z3097 124) 128),(R Z1027 u5 5)⟩⟩,⟨⟨(R u71 Z311 71),Z1344,Z2306,Z3644⟩,⟨(R Z606 u5 5),(R (R Z1533 u96 96) u126 126),Z2613,Z3881⟩,⟨Z849,Z1786,Z2806,Z4148⟩,⟨(R u70 Z1086 70),(R u71 Z1999 71),(R u128 (R u127 Z3245 127) 128),(R u70 Z1086 70)⟩⟩,⟨⟨Z417,(R u32 Z1381 32),(R (R (R Z2381 u106 106) u112 112) u126 126),Z3733⟩,⟨(R u6 Z653 6),(R Z1581 u96 96),Z2657,(R (R Z4037 u42 42) u106 106)⟩,⟨Z898,Z1836,(R u56 Z2869 56),Z898⟩,⟨(R u71 Z1142 71),(R u57 Z2076 57),Z3352,(R u71 Z1142 71)⟩⟩,⟨⟨(R Z495 u3 3),Z1428,(R u48 Z2439 48),Z3786⟩,⟨(R u7 Z694 7),(R u65 Z1681 65),Z2700,Z4065⟩,⟨(R Z950 u67 67),Z1886,(R u57 Z2924 57),(R Z950 u67 67)⟩,⟨Z1216,Z2192,Z3443,Z1216⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1291,(R u124 Z2257 124),Z3591⟩,⟨Z568,(R u62 Z1490 62),Z2579,Z3841⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1754,(R u62 (R u56 Z2764 56) 62),(R (R Z4113 u42 42) u106 106)⟩,⟨Z1039,(R u70 Z1950 70),(R u62 (R u57 Z3111 57) 62),Z1039⟩⟩,⟨⟨Z368,Z1351,(R Z2323 u125 125),Z3653⟩,⟨Z613,(R u32 Z1537 32),Z2620,Z4018⟩,⟨Z860,(R Z1796 u67 67),(R u56 Z2812 56),Z860⟩,⟨(R u70 Z1095 70),(R u71 Z2004 71),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u70 Z1095 70)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u32 Z1392 32),(R u48 Z2386 48),Z3758⟩,⟨(R u70 Z667 70),(R (R u32 Z1612 32) u64 64),(R u56 Z2666 56),Z4042⟩,⟨Z926,Z1847,(R (R u56 Z2881 56) u64 64),Z926⟩,⟨(R u71 Z1150 71),(R u57 Z2083 57),Z3380,(R u71 Z1150 71)⟩⟩,⟨⟨Z504,Z1454,(R (R u48 Z2459 48) u64 64),Z3801⟩,⟨(R u71 Z714 71),Z1694,Z2722,Z4070⟩,⟨Z977,Z1895,(R u57 Z2928 57),Z977⟩,⟨(R u57 Z1229 57),Z2198,Z3488,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z1317 u122 122),(R (R Z2271 u106 106) u112 112),Z3615⟩,⟨Z577,(R u62 (R u32 Z1494 32) 62),(R (R Z2588 u113 113) u122 122),Z3868⟩,⟨(R u65 Z821 65),(R Z1769 u3 3),(R u62 (R u56 Z2768 56) 62),(R (R Z4118 u42 42) u106 106)⟩,⟨Z1048,(R u7 Z1971 7),(R u57 Z3124 57),Z1048⟩⟩,⟨⟨(R u65 Z396 65),(R Z1372 u123 123),(R Z2328 u125 125),Z3675⟩,⟨Z625,Z1546,(R Z2645 u123 123),Z4023⟩,⟨Z875,Z1820,Z2845,Z875⟩,⟨(R u70 Z1102 70),(R u56 (R u48 Z2019 48) 56),Z3320,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1409,Z2419,Z3762⟩,⟨(R u70 Z674 70),(R u1 Z1649 1),(R u124 Z2681 124),Z4051⟩,⟨Z933,Z1851,(R u57 Z2914 57),Z933⟩,⟨(R u71 Z1156 71),(R u121 Z2106 121),Z3386,(R u71 Z1156 71)⟩⟩,⟨⟨Z512,Z1466,(R u57 Z2493 57),Z3826⟩,⟨(R u71 Z726 71),(R (R Z1715 u2 2) u42 42),Z2736,(R (R Z4079 u42 42) u106 106)⟩,⟨Z1001,(R u6 Z1912 6),(R u62 (R u57 Z2951 57) 62),Z1001⟩,⟨(R u57 Z1235 57),Z2214,Z3517,(R u57 Z1235 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1255 121),(R Z2222 u123 123),Z3568⟩,⟨(R Z524 u67 67),(R Z1479 u125 125),Z2541,Z3831⟩,⟨Z735,(R (R Z1741 u66 66) u106 106),(R (R Z2752 u113 113) u125 125),Z4085⟩,⟨Z1019,(R u70 Z1938 70),(R u57 Z3015 57),Z1019⟩⟩,⟨⟨(R u70 Z279 70),Z1322,Z2301,Z3620⟩,⟨Z596,(R (R Z1529 u96 96) u126 126),Z2598,Z3877⟩,⟨(R u65 Z835 65),Z1780,(R (R Z2801 u120 120) u126 126),Z4133⟩,⟨(R u6 Z1063 6),(R u71 Z1993 71),(R (R u62 Z3182 62) u64 64),(R u6 Z1063 6)⟩⟩,⟨⟨(R u65 Z408 65),Z1377,(R u62 (R u48 Z2345 48) 62),Z3721⟩,⟨(R u6 Z638 6),(R u127 Z1576 127),Z2651,Z4033⟩,⟨(R Z894 u66 66),Z1829,(R Z2855 u120 120),(R Z894 u66 66)⟩,⟨(R u7 Z1127 7),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3339,(R u7 Z1127 7)⟩⟩,⟨⟨Z484,(R u124 Z1417 124),(R u127 Z2427 127),Z3778⟩,⟨Z686,(R u65 Z1673 65),Z2689,Z4057⟩,⟨(R Z945 u67 67),(R Z1874 u5 5),(R u57 Z2919 57),(R Z945 u67 67)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z2181,Z3427,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩,⟨⟨⟨Z141,(R u121 Z1261 121),Z2232,Z3575⟩,⟨Z553,(R u62 (R u32 Z1485 32) 62),Z2564,Z3837⟩,⟨(R u48 (R u32 Z755 32) 48),Z1746,(R u56 Z2756 56),Z4106⟩,⟨Z1032,(R u70 Z1946 70),(R u124 Z3098 124),Z1032⟩⟩,⟨⟨(R u71 Z312 71),Z1345,Z2307,Z3645⟩,⟨Z609,Z1534,Z2615,Z4015⟩,⟨Z854,Z1789,(R u56 Z2807 56),Z4153⟩,⟨(R u70 Z1089 70),(R u71 Z2000 71),(R u128 (R u127 Z3246 127) 128),(R u70 Z1089 70)⟩⟩,⟨⟨Z421,Z1383,Z2382,Z3735⟩,⟨Z656,(R u32 Z1595 32),(R u56 Z2659 56),Z4038⟩,⟨Z907,Z1839,(R u56 Z2871 56),Z907⟩,⟨(R u71 Z1144 71),(R u57 Z2078 57),Z3372,(R u71 Z1144 71)⟩⟩,⟨⟨(R Z496 u3 3),Z1450,(R u48 Z2450 48),Z3787⟩,⟨(R u7 Z704 7),(R u65 Z1684 65),Z2712,(R (R Z4066 u42 42) u106 106)⟩,⟨Z951,Z1889,(R u57 Z2925 57),Z951⟩,⟨(R u57 Z1220 57),Z2193,Z3445,(R u57 Z1220 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1292,Z2258,Z3596⟩,⟨Z571,(R u62 Z1491 62),Z2580,Z3854⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1760,(R u56 Z2765 56),(R (R Z4114 u42 42) u106 106)⟩,⟨Z1041,(R u70 Z1951 70),(R u62 (R u57 Z3112 57) 62),Z1041⟩⟩,⟨⟨(R u1 Z370 1),Z1365,(R Z2325 u125 125),Z3654⟩,⟨Z616,(R u32 Z1539 32),(R (R Z2641 u113 113) u123 123),Z4020⟩,⟨Z863,(R Z1797 u67 67),(R u56 Z2813 56),Z863⟩,⟨(R u70 Z1097 70),Z2005,Z3317,(R u70 Z1097 70)⟩⟩,⟨⟨Z450,Z1403,(R u48 Z2387 48),Z3759⟩,⟨(R u70 Z668 70),(R (R u32 Z1613 32) u64 64),(R u124 Z2675 124),Z4043⟩,⟨Z928,Z1848,(R (R u56 Z2883 56) u64 64),Z928⟩,⟨(R u71 Z1152 71),(R Z2086 u42 42),Z3382,(R u71 Z1152 71)⟩⟩,⟨⟨Z506,Z1457,(R (R u48 Z2460 48) u64 64),Z3803⟩,⟨(R u71 Z720 71),Z1696,Z2725,Z4071⟩,⟨Z979,(R Z1900 u69 69),(R u57 Z2929 57),Z979⟩,⟨(R u57 Z1231 57),Z2200,Z3491,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1318 u122 122),Z2276,Z3616⟩,⟨Z578,(R u62 (R u32 Z1496 32) 62),(R (R Z2589 u113 113) u122 122),Z3873⟩,⟨(R u65 Z824 65),Z1774,(R u62 Z2770 62),Z4123⟩,⟨(R Z1051 u69 69),(R u7 Z1974 7),(R u62 Z3176 62),(R Z1051 u69 69)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1373 u123 123),Z2329,Z3706⟩,⟨(R Z627 u69 69),Z1571,(R (R Z2646 u113 113) u123 123),Z4025⟩,⟨Z880,Z1824,(R u127 Z2846 127),Z880⟩,⟨(R u70 Z1103 70),(R u56 Z2023 56),Z3321,(R u70 Z1103 70)⟩⟩,⟨⟨(R (R Z471 u66 66) u106 106),(R u124 Z1410 124),(R u127 Z2420 127),Z3763⟩,⟨(R u70 Z676 70),(R u1 Z1653 1),(R u124 Z2682 124),(R (R Z4052 u42 42) u106 106)⟩,⟨Z935,Z1852,(R u57 Z2915 57),Z935⟩,⟨Z1163,(R u121 Z2107 121),Z3412,Z1163⟩⟩,⟨⟨Z516,Z1468,(R u57 Z2499 57),Z3827⟩,⟨(R u71 Z727 71),Z1720,(R (R Z2747 u113 113) u125 125),Z4080⟩,⟨Z1002,(R u6 Z1918 6),(R u62 (R u57 Z2953 57) 62),Z1002⟩,⟨(R u121 Z1246 121),(R Z2217 u123 123),Z3519,(R u121 Z1246 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z1257 121),Z2223,Z3570⟩,⟨(R Z526 u67 67),(R Z1480 u125 125),Z2560,Z3832⟩,⟨(R u32 Z745 32),(R (R Z1743 u66 66) u106 106),Z2753,(R (R Z4102 u42 42) u106 106)⟩,⟨Z1022,(R u70 Z1940 70),(R u128 (R u124 Z3095 124) 128),Z1022⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1324,Z2303,Z3632⟩,⟨Z599,(R (R Z1530 u96 96) u126 126),Z2604,Z3878⟩,⟨(R Z840 u113 113),Z1783,(R (R Z2803 u120 120) u126 126),Z4135⟩,⟨(R u6 Z1069 6),(R u71 Z1994 71),(R u62 Z3183 62),(R u6 Z1069 6)⟩⟩,⟨⟨(R u65 Z409 65),Z1378,(R (R (R Z2376 u106 106) u112 112) u126 126),Z3722⟩,⟨(R u6 Z648 6),(R u127 Z1578 127),(R u56 Z2653 56),Z4034⟩,⟨(R Z895 u66 66),Z1833,(R u56 Z2863 56),(R Z895 u66 66)⟩,⟨(R u7 Z1129 7),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3341,(R u7 Z1129 7)⟩⟩,⟨⟨Z490,(R u124 Z1421 124),(R Z2430 u112 112),Z3780⟩,⟨(R u7 Z688 7),(R u65 Z1675 65),(R u124 Z2693 124),Z4058⟩,⟨(R Z947 u67 67),Z1880,(R u57 Z2922 57),(R Z947 u67 67)⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),Z2183,Z3433,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z161,Z1263,(R u48 Z2241 48),Z3578⟩,⟨Z557,Z1487,Z2565,Z3839⟩,⟨(R u48 (R u32 Z758 32) 48),Z1748,(R u56 Z2757 56),Z4107⟩,⟨Z1034,(R u70 Z1947 70),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1034⟩⟩,⟨⟨(R u71 Z313 71),Z1346,Z2315,Z3651⟩,⟨Z610,(R u32 Z1535 32),Z2616,Z4016⟩,⟨Z856,(R Z1794 u67 67),(R u56 Z2809 56),Z856⟩,⟨(R u70 Z1091 70),(R u71 Z2002 71),(R u128 (R u127 Z3247 127) 128),(R u70 Z1091 70)⟩⟩,⟨⟨Z424,(R u32 Z1386 32),(R u48 Z2383 48),Z3739⟩,⟨(R u70 Z661 70),(R (R u32 Z1609 32) u64 64),(R u56 Z2660 56),Z4039⟩,⟨Z913,Z1840,(R u56 Z2878 56),Z913⟩,⟨(R u71 Z1146 71),(R u57 Z2080 57),Z3373,(R u71 Z1146 71)⟩⟩,⟨⟨(R Z500 u3 3),Z1451,(R (R u48 Z2456 48) u64 64),Z3789⟩,⟨(R u7 Z706 7),(R Z1687 u113 113),Z2716,Z4067⟩,⟨Z964,Z1890,(R u57 Z2926 57),Z964⟩,⟨(R u57 Z1223 57),Z2194,Z3458,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨Z187,Z1294,(R u124 Z2259 124),Z3613⟩,⟨Z574,(R u32 Z1492 32),Z2583,Z3861⟩,⟨(R u1 Z798 1),Z1763,(R u56 Z2766 56),(R (R Z4116 u42 42) u106 106)⟩,⟨Z1043,Z1952,(R u57 Z3122 57),Z1043⟩⟩,⟨⟨(R u1 Z373 1),(R Z1370 u123 123),(R Z2326 u125 125),Z3656⟩,⟨Z619,(R u32 Z1540 32),(R (R Z2642 u113 113) u123 123),(R (R Z4021 u42 42) u106 106)⟩,⟨(R Z868 u2 2),(R Z1798 u67 67),(R u127 Z2843 127),(R Z868 u2 2)⟩,⟨(R u70 Z1099 70),Z2011,Z3318,(R u70 Z1099 70)⟩⟩,⟨⟨Z453,Z1404,(R u48 Z2389 48),Z3760⟩,⟨(R u70 Z670 70),(R u1 Z1644 1),Z2676,Z4048⟩,⟨Z929,Z1849,(R (R u56 Z2884 56) u64 64),Z929⟩,⟨(R u71 Z1153 71),(R u121 Z2102 121),Z3384,(R u71 Z1153 71)⟩⟩,⟨⟨Z507,Z1460,(R (R u48 Z2461 48) u64 64),Z3806⟩,⟨(R u71 Z721 71),Z1699,Z2729,Z4072⟩,⟨Z998,(R Z1901 u69 69),(R u121 Z2944 121),Z998⟩,⟨(R u57 Z1232 57),Z2207,Z3495,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1319 u122 122),Z2287,Z3617⟩,⟨Z579,(R u62 Z1500 62),(R (R Z2591 u113 113) u122 122),Z3874⟩,⟨(R u65 Z826 65),Z1775,Z2785,Z4125⟩,⟨(R Z1053 u69 69),(R u7 Z1976 7),(R (R u62 Z3179 62) u64 64),(R Z1053 u69 69)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1374 u123 123),(R u62 (R u48 Z2332 48) 62),Z3716⟩,⟨(R Z628 u69 69),Z1572,Z2647,Z4026⟩,⟨Z886,Z1825,(R u127 Z2847 127),Z886⟩,⟨Z1105,(R u56 (R u48 Z2025 48) 56),Z3327,Z1105⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),(R u124 Z1411 124),(R u127 Z2422 127),Z3764⟩,⟨(R u70 Z677 70),(R u1 Z1655 1),Z2683,Z4053⟩,⟨Z937,Z1860,(R u57 Z2916 57),Z937⟩,⟨(R u32 Z1168 32),(R u121 Z2109 121),Z3413,(R u32 Z1168 32)⟩⟩,⟨⟨Z519,(R Z1476 u125 125),(R u57 Z2502 57),Z3828⟩,⟨(R u71 Z729 71),Z1722,(R (R Z2748 u113 113) u125 125),Z4081⟩,⟨Z1003,(R u6 Z1923 6),(R u57 Z2955 57),Z1003⟩,⟨(R u121 Z1249 121),(R Z2219 u123 123),Z3563,(R u121 Z1249 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821655 ok1821655)
