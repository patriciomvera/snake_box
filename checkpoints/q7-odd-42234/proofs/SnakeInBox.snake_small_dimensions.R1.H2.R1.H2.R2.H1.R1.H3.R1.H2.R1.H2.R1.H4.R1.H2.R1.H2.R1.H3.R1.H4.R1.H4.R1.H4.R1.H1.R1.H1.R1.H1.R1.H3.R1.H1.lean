import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2477945 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 139104127525053) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128104447402149) (lf 131956697071716) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421881) (lf 1135028616763637916)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 127007083520195) (lf 15503777959)) (node (node (lf 7969822190145161576596) (lf 14362001425) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819292327) (lf 5436465223) (lf 68727060930605)) (node (node (lf 106113677910169) (lf 17047142454) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 14564384919) (lf 132507057660081))) (node (node (node (lf 73735) (lf 1153061708313116862) (lf 73735) (lf 73735)) (node (lf 58827831861283) (lf 16913465468) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 1144036915530088606)) (node (node (lf 117108525670547) (lf 1187973) (lf 117108525670547) (lf 117108525670547)) (lf 106114751766697) (lf 119311039013063) (lf 136904835916005)) (node (node (lf 120409073885339) (lf 10201333784) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974313) (lf 1712209) (lf 139104396091565)) (node (node (lf 55528894275619) (lf 126456722931776) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 136903762043081) (lf 1007699))) (node (node (node (lf 7379454313395251101828) (lf 3195139) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064422562) (lf 46734412161093) (lf 6913024067)) (node (node (lf 47832446984211) (lf 2031749) (lf 47832446984211) (lf 47832446984211)) (lf 33538930286629) (lf 8560262142083443753096) (lf 136905372803241)) (node (node (lf 14832345243) (lf 131952670539816) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433594024) (lf 6107603027) (lf 140203907735787)) (node (node (lf 8412490009117514285188) (lf 14227865684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732412989545260630046) (lf 122610379350219) (lf 2089191))) (node (node (node (lf 1695903) (lf 3293455) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 3246879176145877778440) (lf 14630469639) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 846777897163456660) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 12819112095) (lf 16644472884) (lf 12819112095) (lf 12819112095)) (lf 104466155389082) (lf 121510330671253) (lf 9372026984762097385646)) (node (node (lf 100617059377319) (lf 17047404630) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 68725987057749) (lf 1153058409375531192)))) (node (node (node (node (lf 1335443) (lf 139104060407996) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 128658296356966) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389105) (lf 53332690034767)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 8486466154191170060422) (lf 57731273498697)) (node (node (lf 1269787) (lf 2031761) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 7449862223) (lf 139104396091627)) (node (node (lf 864779649745617040) (lf 119859250413626) (lf 864779649745617040) (lf 864779649745617040)) (lf 106115557187741) (lf 53332287348821) (lf 141303419117745))) (node (node (node (lf 1122439) (lf 141304358904001) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 9445602263833815416992) (lf 53332689952801)) (node (node (lf 117110136316053) (lf 12214902838) (lf 117110136316053) (lf 117110136316053)) (lf 7084346957107568115856) (lf 119311039013061) (lf 132506789404873)) (node (node (lf 120409073868947) (lf 16644243480) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719513) (lf 62128917192781) (lf 9298240007368016167084)) (node (node (lf 55528894341157) (lf 17047224384) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401697948) (lf 119311307448473) (lf 679987))) (node (node (node (lf 1417373) (lf 3178761) (lf 1417373) (lf 1417373)) (lf 4094009381) (lf 97926090784102505085681668) (lf 1876069)) (node (node (lf 87421443301523) (lf 1187975) (lf 87421443301523) (lf 87421443301523)) (lf 2213861519564692815892) (lf 58829979607107) (lf 9150666052579048063144)) (node (node (lf 12684861589) (lf 100067638165556) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 5839151171) (lf 132507192058063)) (node (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 122060556427466) (lf 1892535))) (node (node (node (lf 270353) (lf 3211543) (lf 270353) (lf 270353)) (lf 4228243499) (lf 8412670172895966150788) (lf 57731273252903)) (node (node (lf 101715631349911) (lf 15436144742) (lf 101715631349911) (lf 101715631349911)) (lf 31339772698647) (lf 14027432139) (lf 62129722712165)) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (lf 35738222026781) (lf 118761551593620) (lf 62129856946225)) (node (node (lf 127005875298467) (lf 16644784218) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751483038) (lf 68725718556749) (lf 8255266907)))) (node (node (node (node (lf 73733) (lf 17249067199) (lf 73733) (lf 73733)) (node (lf 8560118009301034123428) (lf 17047535718) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197744801) (lf 52232909938767)) (node (node (lf 46732801155093) (lf 3211601) (lf 46732801155093) (lf 46732801155093)) (lf 91880723694654925561987088) (lf 57729259987013) (lf 57731273269289)) (node (node (lf 50031738707987) (lf 98966247473176) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558569) (lf 16040730831) (lf 130307900350669)) (node (node (lf 11208532131) (lf 128655343566906) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 53332287348761) (lf 9445818464107209818288))) (node (node (node (lf 1122313) (lf 141303956250817) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 3615931174303144902723) (lf 436900847076180000)) (node (node (lf 7822230220957683957892) (lf 14228168788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421747) (lf 119310502109321) (lf 128108608430249)) (node (node (lf 981886983818403986) (lf 100066832859176) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184565) (lf 132505178595533) (lf 9298240007367613317292)) (node (node (lf 99517413499043) (lf 125357748158536) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 977398781112287384) (lf 8389566517))) (node (node (node (lf 385055) (lf 3195149) (lf 385055) (lf 385055)) (lf 12684992683) (lf 117111478853827) (lf 4280113054993776934948)) (node (node (lf 118208171532435) (lf 12080701492) (lf 118208171532435) (lf 118208171532435)) (lf 4279914871868140847124) (lf 120410282221763) (lf 9150666052578913616040)) (node (node (lf 1302559) (lf 116560312827956) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 4280059004650550607940) (lf 131407411994799)) (node (node (lf 56628540153895) (lf 119861129461846) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 120960977551514) (lf 17249018073))) (node (node (node (lf 1319057) (lf 3277083) (lf 1319057) (lf 1319057)) (lf 11879702699) (lf 56630151028807) (lf 468430992672604198)) (node (node (lf 119309428007063) (lf 2031751) (lf 119309428007063) (lf 119309428007063)) (lf 252231819058266134) (lf 14027432133) (lf 68726792478821)) (node (node (lf 8191210140627843104918) (lf 119858981978166) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 47834326425623) (lf 508966138500743216)) (node (node (lf 8486322024707295297670) (lf 15435874400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356260913) (lf 121510733455517) (lf 563017031416119388)))) (node (node (node (node (lf 1122437) (lf 17114718431) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034107016) (lf 17047568490) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 140202699612367)) (node (node (lf 86321931657363) (lf 3285391) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 3837319128084159954952) (lf 62129453998121)) (node (node (lf 87421711769747) (lf 109961363914776) (lf 87421711769747) (lf 87421711769747)) (lf 35737953542169) (lf 14966972615) (lf 139104396091621)) (node (node (lf 1351717) (lf 17047175226) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 53332287234073) (lf 958563))) (node (node (node (lf 79791760605864921497911300) (lf 1157564758855909568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 837765199746654370) (lf 111063963566275) (lf 7181475939)) (node (node (lf 47830433718291) (lf 15436128358) (lf 47830433718291) (lf 47830433718291)) (lf 3959873587) (lf 7969930299079227113608) (lf 136904835899593)) (node (node (lf 6241624093) (lf 11275075624) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 1080978823360118928) (lf 62129856897103)) (node (node (lf 125905692598437) (lf 138551887888456) (lf 125905692598437) (lf 125905692598437)) (lf 35738356211759) (lf 52233044189259) (lf 2089209))) (node (node (node (lf 1302663) (lf 3326221) (lf 1302663) (lf 1302663)) (lf 15906250925) (lf 125908377182403) (lf 128108474179749)) (node (node (lf 1253401) (lf 13422878792) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 129207314768067) (lf 130307900137643)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 4280059004650550493204) (lf 140203773452463)) (node (node (lf 88858040197222780681601030) (lf 128657222615126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 68725987057755) (lf 16711884985))) (node (node (node (lf 1543675923) (lf 3211569) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 98530627489893313900199942) (lf 15638257831)) (node (node (lf 119309428007061) (lf 10200743953) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091735) (lf 15906480325) (lf 68727060930661)) (node (node (lf 53328528777241) (lf 128655075131446) (lf 53328528777241) (lf 53328528777241)) (lf 35738221977629) (lf 396364601467912214) (lf 141303419363537)) (node (node (lf 3837174995301750325256) (lf 16912449632) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533936) (lf 139103053717661) (lf 563013732344234044))))) (node (node (node (node (node (lf 1204359) (lf 140754468831452) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 16644866148) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421873) (lf 1135028616360984732)) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 118211393167559) (lf 1071984270166769830)) (node (node (lf 7969822186296669536392) (lf 14630469649) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12819292311) (lf 5302214727) (lf 68726792429645)) (node (node (lf 106113677893785) (lf 105565599039546) (lf 106113677893785) (lf 106113677893785)) (lf 95507501207548606221221916) (lf 14430036119) (lf 141303419314385))) (node (node (node (lf 188423) (lf 141304359002361) (lf 188423) (lf 188423)) (node (lf 10994736874783114616866) (lf 2081016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 1144036915261587614)) (node (node (lf 117110136283283) (lf 10201636888) (lf 117110136283283) (lf 117110136283283)) (lf 132503030833321) (lf 128107132035271) (lf 128108608659657)) (node (node (lf 102815008776339) (lf 125354526933016) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974297) (lf 53331750412361) (lf 139104127590605)) (node (node (lf 29140078370853) (lf 128655746220096) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 119311441666201) (lf 1007667))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (lf 1417261) (lf 55530505183301) (lf 6913024035)) (node (node (lf 47832447049751) (lf 16912523388) (lf 47832447049751) (lf 47832447049751)) (lf 33538930286613) (lf 1663051) (lf 132506789159081)) (node (node (lf 10805813397) (lf 16644374568) (lf 10805813397) (lf 10805813397)) (lf 9150449853405433594008) (lf 5704933443) (lf 132507192090831)) (node (node (lf 8412526037914533249156) (lf 125358553464916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405495) (lf 122610379350171) (lf 2089175))) (node (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 7822338331541218279556) (lf 129757741613220)) (node (node (lf 3246879176145877762056) (lf 786439) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 1499191) (lf 6241787981) (lf 129758144315562)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 120960776315076) (lf 9372022478413690945710)) (node (node (lf 127005338443943) (lf 14630518874) (lf 127005338443943) (lf 127005338443943)) (lf 7084410014100092207262) (lf 53332555767837) (lf 8389615723)))) (node (node (node (node (lf 1597587) (lf 1153060608667254972) (lf 1597587) (lf 1597587)) (node (lf 128104984289417) (lf 131956831289446) (lf 128104984289417) (lf 128104984289417)) (lf 141300197744825) (lf 53332690034719)) (node (node (lf 29138736029715) (lf 3211591) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446959) (lf 8486466157489772093574) (lf 57731273498665)) (node (node (lf 50029725442067) (lf 2080785) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558581) (lf 14027448523) (lf 132507057873101)) (node (node (lf 864779649611399312) (lf 12483035194) (lf 864779649611399312) (lf 864779649611399312)) (lf 139101174472891) (lf 48934106603593) (lf 9445818464107210014928))) (node (node (node (lf 1237127) (lf 141304224751857) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 1597507) (lf 53332555735073)) (node (node (lf 117110136348821) (lf 12483338298) (lf 117110136348821) (lf 117110136348821)) (lf 8855234388183685070992) (lf 128107132035269) (lf 132506789404841)) (node (node (lf 837756402579759250) (lf 138548666662936) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184567) (lf 62128917192777) (lf 8855504637150434525356)) (node (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 136903762026649) (lf 549502932790951986))) (node (node (node (lf 1679517) (lf 3211529) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 97926681079912863791333380) (lf 4280131071041755430980)) (node (node (lf 100615582834835) (lf 10200743943) (lf 100615582834835) (lf 100615582834835)) (lf 4279914871868140961828) (lf 12175328519692063703115) (lf 8855486620552901755048)) (node (node (lf 14832345237) (lf 102266661453876) (lf 14832345237) (lf 14832345237)) (lf 4501284810151336230954) (lf 5839151123) (lf 140203907735759)) (node (node (lf 30239321546787) (lf 16644735060) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 999920078253801626) (lf 1761463))) (node (node (node (lf 401425) (lf 3227927) (lf 401425) (lf 401425)) (lf 4228243495) (lf 8412670172896167501956) (lf 56631493189671)) (node (node (lf 119307817394327) (lf 15704580202) (lf 119307817394327) (lf 119307817394327)) (lf 30239992635415) (lf 13758980293) (lf 68727060930667)) (node (node (lf 12819095703) (lf 109963377180726) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 120960574849172) (lf 508967238281003088)) (node (node (lf 127005875364007) (lf 138553095848026) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 68725718556701) (lf 8255266875)))) (node (node (node (node (lf 172037) (lf 141304358887647) (lf 172037) (lf 172037)) (node (lf 8560081976655523119240) (lf 131957099724906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171377) (lf 52232909938719)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 40136939708425) (lf 62129454227529)) (node (node (lf 10404224882845128286226) (lf 100065759117336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953558553) (lf 13893198023) (lf 130307900350637)) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 48934106505241) (lf 9445818464106941382832))) (node (node (node (lf 40134926082057) (lf 1157564759124410608) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 13356277955) (lf 436900846807679008)) (node (node (lf 1237015) (lf 14362386518) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 128106595131529) (lf 136905372803301)) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 132505178595529) (lf 1957999)) (node (node (lf 125905692565667) (lf 126457259802696) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244535) (lf 1117012018962530456) (lf 7852564565))) (node (node (node (lf 9961593105864873607174) (lf 3244301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218155) (lf 125907571876035) (lf 4280131071041755185188)) (node (node (lf 7896026202252887867526) (lf 12214919222) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916265447589) (lf 129207314784459) (lf 1925227)) (node (node (lf 6375612447) (lf 117659824472116) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 3394597273064513765396) (lf 140203773485263)) (node (node (lf 56628003266595) (lf 14362083414) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117023) (lf 122060489179290) (lf 17249018041))) (node (node (node (lf 1450129) (lf 3211559) (lf 1450129) (lf 1450129)) (lf 11879702695) (lf 56630687899719) (lf 495453140528185382)) (node (node (lf 101715631349909) (lf 16912539772) (lf 101715631349909) (lf 101715631349909)) (lf 279253966913847318) (lf 14832771277) (lf 59930565189677)) (node (node (lf 1318945) (lf 12214599734) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 52232641372183) (lf 132507192107241)) (node (node (lf 1384489) (lf 15704342624) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 139103053766861) (lf 563017031416119356)))) (node (node (node (node (lf 1220741) (lf 17114718399) (lf 1220741) (lf 1220741)) (node (lf 1400875) (lf 16644964464) (lf 1400875) (lf 1400875)) (lf 141300197728417) (lf 140202699612319)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 119310502125765) (lf 13282128667113555558440)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 16040714439) (lf 132507057823949)) (node (node (lf 29139809902627) (lf 117660629778496) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 119311441764553) (lf 958547))) (node (node (node (lf 110512261243017) (lf 1157563659344281792) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 1613893) (lf 6778806339)) (node (node (lf 47830836387863) (lf 15704563818) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 8560226109437932765320) (lf 136904835899561)) (node (node (lf 10805813403) (lf 125355600674856) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 1080978823360086160) (lf 62129856897071)) (node (node (lf 125906229469349) (lf 17047289928) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 4501428942933745877066) (lf 2040039))) (node (node (node (lf 1433735) (lf 3162383) (lf 1433735) (lf 1433735)) (lf 12684992677) (lf 117111747322053) (lf 130307497435301)) (node (node (lf 18143619751945) (lf 14228185172) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524820) (lf 981897982156300482) (lf 131407411765419)) (node (node (lf 3468267126628559306774) (lf 126455917625396) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 104466222637210) (lf 121510599237829) (lf 9372026984762366017742)) (node (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 53332555816989) (lf 141303956185305))) (node (node (node (lf 1812111379) (lf 3309873) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 98531217785703672605851654) (lf 128108608413863)) (node (node (lf 119309428072601) (lf 12080783412) (lf 119309428072601) (lf 119309428072601)) (lf 12819308727) (lf 15906611405) (lf 62129722662989)) (node (node (lf 53330676293661) (lf 131953610063926) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311925) (lf 423386749323493398) (lf 132507191877809)) (node (node (lf 3837174995301750308872) (lf 2080864) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666533920) (lf 1135028616763703500) (lf 141304224653533))))) (node (node (node (node (node (lf 1335431) (lf 140754468831420) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 138553766936676) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 1826911)) (node (node (lf 10403111059) (lf 3195205) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715651750) (lf 127007486189767) (lf 1908841)) (node (node (lf 7969822190145161576584) (lf 1187936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12282290327) (lf 6375989323) (lf 110016824868412175078228012)) (node (node (lf 725166411895472272) (lf 116560715481146) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187765) (lf 999917878962077846) (lf 141303419314353))) (node (node (node (lf 319495) (lf 141304359002353) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 17047715964) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595480224) (lf 53332690051161)) (node (node (lf 99516339658901) (lf 11275378728) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 128107668906183) (lf 128108608659625)) (node (node (lf 120407194820755) (lf 128653061865496) (lf 120407194820755) (lf 120407194820755)) (lf 136901614297269) (lf 62128917192783) (lf 139104127590573)) (node (node (lf 55528357437477) (lf 131954281152576) (lf 55528357437477) (lf 55528357437477)) (lf 7084401006900703232156) (lf 136903762043033) (lf 811091))) (node (node (node (lf 9887797121271134814212) (lf 3227907) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703013) (lf 55531042054213) (lf 7181459523)) (node (node (lf 84022336846697872777953286) (lf 2080773) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339638464533) (lf 58829979623499) (lf 136904835670185)) (node (node (lf 12684894365) (lf 138549740404776) (lf 12684894365) (lf 12684894365)) (lf 9150418326558640242840) (lf 5704933395) (lf 132507192090799)) (node (node (lf 8412526040113556504708) (lf 126458065109076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 121510733373595) (lf 2089143))) (node (node (node (lf 927837191354318982) (lf 3277077) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 8412634141899923931268) (lf 1062977070777794724)) (node (node (lf 88520954929301) (lf 1106016) (lf 88520954929301) (lf 88520954929301)) (lf 31339772796951) (lf 6241755205) (lf 130857655943338)) (node (node (lf 10671579287) (lf 17047126068) (lf 10671579287) (lf 10671579287)) (lf 35738222026805) (lf 990910679573102740) (lf 1974385)) (node (node (lf 100617059360931) (lf 126458467762266) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751548590) (lf 68725987057741) (lf 8389615707)))) (node (node (node (node (lf 1597603) (lf 17249067247) (lf 1597603) (lf 1597603)) (node (lf 128105521160329) (lf 16644882534) (lf 128105521160329) (lf 128105521160329)) (lf 106115691323553) (lf 53332690001999)) (node (node (lf 46732801122323) (lf 3342663) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446957) (lf 8486466157489704943750) (lf 62129454243913)) (node (node (lf 50031738724379) (lf 2080913) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 14027448519) (lf 132507057873069)) (node (node (lf 1335331) (lf 125356808634426) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 48934106603545) (lf 9445818464107210014896))) (node (node (node (lf 1368199) (lf 141304224751809) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 4765294659) (lf 53332287299617)) (node (node (lf 6641530511650192507012) (lf 12885991488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497320592) (lf 114912455598217) (lf 136904835915977)) (node (node (lf 981871590655615122) (lf 17046896664) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288703145) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 99517145063587) (lf 117661166649416) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 136903761928345) (lf 8389566565))) (node (node (node (lf 1679533) (lf 3326217) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 97926681115943859833552900) (lf 4280131071041755430948)) (node (node (lf 100615985504407) (lf 10201653272) (lf 100615985504407) (lf 100615985504407)) (lf 4279914871868140961812) (lf 113813212455107) (lf 9150634525732254580904)) (node (node (lf 14832607389) (lf 105565196386356) (lf 14832607389) (lf 14832607389)) (lf 4501284810151336230938) (lf 1744981) (lf 140203907735727)) (node (node (lf 56627600613411) (lf 138552693194836) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372703) (lf 122060556427418) (lf 1144050660230742198))) (node (node (node (lf 663569) (lf 3162395) (lf 663569) (lf 663569)) (lf 7449468967) (lf 1630279) (lf 495453140528414790)) (node (node (lf 101715094462601) (lf 16107233392) (lf 101715094462601) (lf 101715094462601)) (lf 279253966913945638) (lf 14832738507) (lf 62129722712141)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 990910679573102740) (lf 508967238281003056)) (node (node (lf 8486322021408760414342) (lf 17047437402) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371806279240076607646) (lf 121510733455565) (lf 8255135803)))) (node (node (node (node (lf 303109) (lf 141304358887615) (lf 303109) (lf 303109)) (node (lf 8560118005452542083208) (lf 16644915306) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 122610245099727)) (node (node (lf 83417800140907063963435012) (lf 3211625) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 3837319128084159971396) (lf 62129454227497)) (node (node (lf 10404368998033204142098) (lf 102264782405656) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 14966972619) (lf 139104127639757)) (node (node (lf 11476983971) (lf 16644522042) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 53332287332425) (lf 9445818463007429755056))) (node (node (node (lf 79790579942186610048679940) (lf 1157564759124410560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167055019) (lf 13624713411) (lf 436899747296051232)) (node (node (lf 17044108140563) (lf 1089632) (lf 17044108140563) (lf 17044108140563)) (lf 3557187619) (lf 128107668971721) (lf 132506789388489)) (node (node (lf 1946378261) (lf 109962437656616) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 132505178579145) (lf 62129856929895)) (node (node (lf 125906229436579) (lf 128656283091016) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244527) (lf 1117012018962432152) (lf 7852564533))) (node (node (node (lf 1302673) (lf 3260685) (lf 1302673) (lf 1302673)) (lf 11879686309) (lf 117111747289283) (lf 130307766132933)) (node (node (lf 7896026205551489900678) (lf 12483354682) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 103916265447573) (lf 120410416439491) (lf 59930565173291)) (node (node (lf 4228112411) (lf 119858847760436) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 4280059004650550607892) (lf 140203773485231)) (node (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 1810525) (lf 16712016089))) (node (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 56630687883331) (lf 495452590436827174)) (node (node (lf 119307817394325) (lf 2080775) (lf 119307817394325) (lf 119307817394325)) (lf 279253416822489110) (lf 15906513101) (lf 68726792478797)) (node (node (lf 53330676293663) (lf 125356540198966) (lf 53330676293663) (lf 53330676293663)) (lf 68723570860061) (lf 423386749323591750) (lf 141303419363561)) (node (node (lf 3837174995301750325284) (lf 16107044960) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738356228145) (lf 139103053766813) (lf 563017031415988284)))) (node (node (node (node (lf 1351813) (lf 17114587327) (lf 1351813) (lf 1351813)) (node (lf 58827831877675) (lf 138554572243056) (lf 58827831877675) (lf 58827831877675)) (lf 141300197630113) (lf 1144036915530088654)) (node (node (lf 117108257235091) (lf 3187075) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 128106595147973) (lf 13282160193960214593576)) (node (node (lf 102814874558611) (lf 117657945423896) (lf 102814874558611) (lf 102814874558611)) (lf 35737953443865) (lf 16040845519) (lf 132507057823917)) (node (node (lf 55528088969251) (lf 12885688384) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 136903762043093) (lf 958515))) (node (node (node (lf 6198790635083801870468) (lf 3162371) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053944579064430763) (lf 46734143692867) (lf 6778806307)) (node (node (lf 47832447000599) (lf 16107217008) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 8560262138234951729288) (lf 128108474212521)) (node (node (lf 10537361557) (lf 126455112319016) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 1080978823225868432) (lf 61030076833871)) (node (node (lf 125906229502117) (lf 117661971955796) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 4501428942933745877018) (lf 2040023))) (node (node (node (lf 1695879) (lf 3211535) (lf 1695879) (lf 1695879)) (lf 15906218149) (lf 125907840344261) (lf 129757943210180)) (node (node (lf 3246879176145877778452) (lf 14362001415) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 101167217803412) (lf 1053955576194228418) (lf 130857723322570)) (node (node (lf 10805829787) (lf 128654940913716) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 121510599237781) (lf 9372026984762366017710)) (node (node (lf 100616656707747) (lf 16644751446) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 68725718605909) (lf 141303956185273))) (node (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 113812943986883) (lf 16040911015)) (node (node (lf 6789122479188201341064) (lf 12214255633) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416639127) (lf 8707854109071898132676) (lf 62129722662957)) (node (node (lf 53330676293657) (lf 16644489270) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311917) (lf 423386199232135190) (lf 141303419347177)) (node (node (lf 97318121824421) (lf 126459138850916) (lf 97318121824421) (lf 97318121824421)) (lf 292768064398032928) (lf 995415378645057692) (lf 141304224653501))))) (node (node (node (node (node (lf 1597575) (lf 140754468700348) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 17047519332) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744829) (lf 53332690034775)) (node (node (lf 84672462880915) (lf 3227973) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 8486430125394151096454) (lf 62129454243941)) (node (node (lf 7969822190145161560200) (lf 2031633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 6375989319) (lf 132507057873125)) (node (node (lf 864779649745649808) (lf 117660227125306) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187757) (lf 1777753) (lf 132506789224625))) (node (node (node (lf 581639) (lf 141304359002305) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 9445602264933327044768) (lf 53332690051153)) (node (node (lf 117108525703317) (lf 12080685108) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607913) (lf 119310502125705) (lf 136905372803303)) (node (node (lf 120409073901723) (lf 131951596797976) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719529) (lf 53331750395977) (lf 9298240007368016167116)) (node (node (lf 55528894308389) (lf 16644571200) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697964) (lf 136903762026697) (lf 811059))) (node (node (node (lf 1417361) (lf 3326211) (lf 1417361) (lf 1417361)) (lf 4094042157) (lf 55531042086981) (lf 7181459491)) (node (node (lf 84023517438318590189256710) (lf 2080901) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661720085) (lf 58829979639883) (lf 9150666052579048063176)) (node (node (lf 14832378013) (lf 17047027752) (lf 14832378013) (lf 14832378013)) (lf 9150449853405433495704) (lf 6107619411) (lf 140203907735783)) (node (node (lf 8412526040113757855876) (lf 128657088397396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 122610245001371) (lf 1892567))) (node (node (node (lf 139273) (lf 3162391) (lf 139273) (lf 139273)) (lf 4228259887) (lf 8412670170696942895236) (lf 1892455)) (node (node (lf 119307280507029) (lf 15301927012) (lf 119307280507029) (lf 119307280507029)) (lf 34638441930775) (lf 7315497029) (lf 1941613)) (node (node (lf 12819095707) (lf 102266795671606) (lf 12819095707) (lf 12819095707)) (lf 35738222026797) (lf 120960776315028) (lf 62129856946257)) (node (node (lf 127005338427555) (lf 128657491050586) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548574) (lf 68725987057693) (lf 8389615675)))) (node (node (node (node (lf 873787397950718084) (lf 17249067231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 138553901154406) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 53332690001951)) (node (node (lf 29139004497941) (lf 3162443) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 1646665) (lf 62129454243881)) (node (node (lf 50031738740763) (lf 92369177608216) (lf 50031738740763) (lf 50031738740763)) (lf 31339772813337) (lf 14966989007) (lf 139104127639781)) (node (node (lf 2617548835) (lf 126456320278586) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 53332287348809) (lf 8892402629997261095088))) (node (node (node (lf 1630343) (lf 141304224686273) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 6644342851) (lf 436900847076180048)) (node (node (lf 7822122132367603810436) (lf 13422862408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497287824) (lf 128107668906181) (lf 136904835915945)) (node (node (lf 981886983952629915) (lf 98967321215016) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703129) (lf 114912858317001) (lf 9298226494919463764140)) (node (node (lf 125905424130211) (lf 13422559304) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 1117012018962530504) (lf 8389566549))) (node (node (node (lf 918828892453732484) (lf 3178765) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 112713432342723) (lf 3984965149814424109092)) (node (node (lf 118208171548823) (lf 11275395112) (lf 118208171548823) (lf 118208171548823)) (lf 4279896855820162596884) (lf 120410416455883) (lf 9150666052579047833768)) (node (node (lf 8117414157133615939732) (lf 109963242962996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4501275802401721630746) (lf 51132995510293) (lf 131407411994831)) (node (node (lf 30239724216359) (lf 17047388244) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117047) (lf 999920078253801626) (lf 17249018089))) (node (node (node (lf 1187977) (lf 3244315) (lf 1187977) (lf 1187977)) (lf 7449600047) (lf 47833655337027) (lf 495453140528414758)) (node (node (lf 119307280507017) (lf 2031623) (lf 119307280507017) (lf 119307280507017)) (lf 279253966913945622) (lf 15906480331) (lf 62129722712109)) (node (node (lf 14966841503) (lf 117659958689846) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 1761367) (lf 508967238012370992)) (node (node (lf 8486322024707362447494) (lf 15301640288) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1581121) (lf 139103053766869) (lf 2072701)))) (node (node (node (node (lf 565253) (lf 141304358756543) (lf 565253) (lf 565253)) (node (lf 8560118009301034123400) (lf 138554169589866) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 140202699612375)) (node (node (lf 83418980732527781374738436) (lf 3309933) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751783085) (lf 3837319128084159971336) (lf 57731139051561)) (node (node (lf 10404369013426501156891) (lf 105563317338136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953542185) (lf 16040714443) (lf 139104127639725)) (node (node (lf 93469629776035) (lf 138550948364346) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138605) (lf 53332287332377) (lf 1007733))) (node (node (node (lf 79791760533807327459983364) (lf 1157564759124345024) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 13624729795) (lf 6913040483)) (node (node (lf 30238247673875) (lf 15301910628) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 8560262142083443769540) (lf 132506789388457)) (node (node (lf 4093878293) (lf 116559507521576) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 941365585509941392) (lf 62129856929839)) (node (node (lf 99517413531813) (lf 16644636744) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 1794139) (lf 7852433461))) (node (node (node (lf 1695889) (lf 3293453) (lf 1695889) (lf 1695889)) (lf 12685025453) (lf 125907840311491) (lf 130307766132901)) (node (node (lf 7896026205551422750854) (lf 12886007872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103915996881045) (lf 129207314800843) (lf 59930564976683)) (node (node (lf 6375596059) (lf 12080382004) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 4280040988602572242964) (lf 140203773452495)) (node (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 53332555817045) (lf 16712016057))) (node (node (node (lf 1204243) (lf 3178801) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 56630687948871) (lf 16040927463)) (node (node (lf 101715094446217) (lf 2080903) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 14832738501) (lf 68726792478765)) (node (node (lf 35736342732825) (lf 126456051843126) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977645) (lf 423386749323591702) (lf 132507192074417)) (node (node (lf 3837174991453258285064) (lf 2031712) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738222010417) (lf 139103053717709) (lf 563017030879117372)))) (node (node (node (node (lf 1613957) (lf 140203773386943) (lf 1613957) (lf 1613957)) (node (lf 58827831894059) (lf 17047617648) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 1004422578034032798)) (node (node (lf 99516339626131) (lf 3219847) (lf 99516339626131) (lf 99516339626131)) (lf 132504104607919) (lf 110514274869385) (lf 132506789404901)) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719541) (lf 8781650092566125297862) (lf 139104396091597)) (node (node (lf 29140078338083) (lf 125357211287616) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472861) (lf 119311441764505) (lf 1007715))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944578930204834) (lf 55531042021443) (lf 7181492323)) (node (node (lf 47830836371475) (lf 2031621) (lf 47830836371475) (lf 47830836371475)) (lf 1482805) (lf 8560262142083443769480) (lf 136905372803273)) (node (node (lf 12684861595) (lf 128654135607336) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 5839167571) (lf 61030076833839)) (node (node (lf 6641602578041397330052) (lf 119860995244116) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11732417495893667069982) (lf 4501419935184131276826) (lf 2039991))) (node (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 125908377215173) (lf 129757943210148)) (node (node (lf 3246879172297385738248) (lf 14362402902) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103366241058964) (lf 6241755211) (lf 130857723322538)) (node (node (lf 10805829783) (lf 131953475846196) (lf 10805829783) (lf 10805829783)) (lf 103366643761306) (lf 119311307415701) (lf 8855513644349823500462)) (node (node (lf 127004935774371) (lf 138552827412566) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 53332555767885) (lf 141303956054201))) (node (node (node (lf 3025491222364862709779) (lf 3309887) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226791) (lf 118210990497987) (lf 131407143297191)) (node (node (lf 7969714099905612644488) (lf 12215001142) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015642742935) (lf 1695823) (lf 68727060930637)) (node (node (lf 106113677910173) (lf 138550679928886) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311901) (lf 14967054551) (lf 141303419347153)) (node (node (lf 101716168335525) (lf 128658162139236) (lf 101716168335525) (lf 101716168335525)) (lf 292766964886405152) (lf 1135028616763703452) (lf 141304224522429))))))
set_option maxRecDepth 524288 in
private def p2477945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1caa60ec5ef100e306e2e685c904be04fc540804e87cf1e6c60c43e587ce017c1f24c19817a164c2bc4c1784fa08ea60ac5f90bee013a609c04b009a0e92608c52b0e6a1a34607c6eb0ed530362c48b5098170b7416c8149015d302631f87aa980f26441b589a2980b13d429b4b138c6e2c4a601c63f0cdd300615c83b305d92ffe0d7865e97fb0ae45344acb805a2b2a5fdc7ed0f552fe614e874d0f252fde2ca854116a92fd615982b112cd2fce3db87b513852fc62ce856697df23c40324bed8f722fae3e189dc97d3151c3d54a098c6e18e45044be7827e17425f2c1a70c99216e44e885a97c70acc3d54be1886a13725efc01b02922b3a5eec47317b7181c2ba4bd98036007c2b54bd785660b2a5eac2b114d52f4e3f18bc697a30a3c3b84bcf8876192a5e6c6870c952efe2398bbe97971ebc3f84bc982fa0fea5e3c6f10fe12f1631b868b16f52f0e19c841e978324243dc890c96e3163c5b84bbf8d1a19b25dec58f177711cc5dcc52b09292ede3e78804976b06ec352866097671ecc5aa4bb18c7219325d7c6a50cb92eb61778a7b05d9217e42f8052975711cc2bc4ba98d3e19725d3c719167d2e962a385769747151c30385769743002c0948b40973f0dec3d887f8962b1f8c58a4b9d8fc61fd25cdc54714cd2e6637c87f8972f1f943f8405580aa1ee44844b958fce2c725bcc8190db92abe3f38aae80af0744178405596f2015c02a862283ef00cc0fb4b938df21fc25c8c7610db92e3e0548106971b0dec3d887f497171cd45c4c63f0cd92e1e1b18b8585620b2a5c1c1d103e92e0605182de96ff0d04054834696fb1ed40d38a9096f7069c3284b798f7a24225bbc59716eb05f43184b738b2a2dc6295862e96df0ac43d54b6d8f662dae0d382ca96d3069c3274b678c6e1eaa078c0f901e2021a5b2c53f16312d8e0e88b61851e07e258dc7b70b122c6a5afc53f0aed2d762c68b5896b702245a44b598f6e2c6a5abc28f0ed92d56222855096a70d8c1654b518a7e15425a7c6390dd219325a6c5e10fe12d2e3d687f0969314fc2aa4b4785722d1629f87aa968717542aa4b4189ba174a59fc82510092cf6412880296671eb45994b3b8a7e17842aa4b398a561dc2599c7e31665110e221864a966f152441e4b3587660bba599c6f10fe52cc60e88670965f20ac4014b2d82ee023c06e4841913e210242ec85d00a50926124824507fd2cae05e82f0965314ac3b54b2785620bba592c17507760ff2591c08f05992c861b283fa909f213c0224b1f86c61fd258ec3710fe92c6e29f883f8122155241ec83f10792c662398574962f02441664b158dd61fc2589c4450c952c4631c8b0f8de2192a447c89d111d0ea621a84eb08d10e9e1d48049074d2aa64178b0d15421c7c5544b0d900e20142fc8ace95430e7c5504b0b89ea13c432e4b099502136a583c4f708c52c1627b846896032bf4391872516012c0e57e87210e3e2c0652f804f15ff0e7c4034afd900620141ce8a5e95f70c6c01980e2927b27842ce89ce8d2f2bec4d9869712792bee344868b1269297e2fa8a5e95f3145c285879295ef1d2c299879295eb0e6c16d4ac7828e13ec5634af384ba013a578c1db04292bbe12d804e95d72bac45f4aed88e619c2575c7b911892ba612d82dc95cf1c841d0880495cb11cc3364abb865a2aea553c32d154d2b8e1c282d895c30cb4153841e95bf0dc41a64add8a5618ca56dc5470c0e16f254bc7b1152d2b661c8880895af1c6c0274ad58736201a168c017002a0b42569c45f0cb92b4638f8794959f1c7c56346538c6e19c2327c64f0f32194a566c3d906b52b2e13f8064959317643184ac78e42013a562c45f0cc12b0e22d856295830ae4176486d913a21b22acc16f07d5154e2a9879b0ab12afe1c5835a957b133421c4abb854e109a55cc39106b52ade16b86629563005c0098ab0956b06ec35e865e956711840274ab18a7e155a557c36b0fe92ab622a856295571c940274aa98bee200a51fc3c9147d2a9e1538428954b13642e94aa386760a9c10b4aa1873a013a54fc01500260b3a168c6370ca10b26164879d05a12a76413880295371c3c402450988ee15d4284866c8c23151c30884770ae92a66413839b10092a5e159837105952a5627b804e95271ecc2228650952318dc3264a8f872e013a540c4ed15012a36330865f09f21c740274a8b846e1b92544c6f1147b1ec451e4a8789de094c0274a8589de1742541c1d10cdd2a06277880294ff089c1ae4a7d8dd2192a53dc0c3018229e60ea81d7147328e40004a7786ae174a53ac0890aa929ce04482ce94e30d6c537c16f0b9929b609485cc94d702f41774a6983a20bb2533c0bd0aed299627d86dc94c720344024a618cc6197435d81be949700040d48a4a94bf17cc0274a5d87b60d8252dc395148929661ca8393009d295e36f86e504be13bc0274a558eaa1b7a42ec85d10a30114421c84310a1294e39a866e94a320fc046883d907a0002527c4d90dc529360008a4b808a20f444e884e9493094c1ac4a4793f61ee44fb4a458e2e1c540274a4389ae290630c85c8947f0e141ad4a3d86f61fca51dc47d09aa10e251cc0531082227c42e4a3790ba014a51ac2b90f5528ce21a86dc946311b43384a2f815215a2516c45f145706ec3304a29940628343438a1a944f272c4ee858913ed) (ReplayFast.packedGroup 6 0x1132660c54117c511362268001111932fe2ef84470aa132f651189cb140627a44ca89610fda150415987c116ce2832467c365119d32ee4fd89e10c0e27b265cc2290dc132de4fb85d913d132d62878519097d32ce1d9836b07f132c611b8ad6995f14a4292885c995b12a4257878e995702ac1cc82da995302f42bd4ca793f617644f64ca582c60612651c729009e11843314ca184fa0a040cb4c9f94062ccc50a4c9d98c61b7264dc0630a2a1b9445e823899331f9c3f18990992f146428a8438992b05b406a4c938a1e14ea647c5190919316e6228c4f94321bc45034c4d82d204aa622ca1916d6281a587ca09161d309644d886716d718e432548e991d2284c3788a009663281c4a38a11130218dc5984ac78a3a1d84310c05f0c45187631080610c392afe02e80590c4529ee3ba877d0db9243e3f3899891ef1e842bb48f393ee24a42cc89b691e3116c25c48ed82da035a037c695140500fe037803e83970ae40e582f091d723ac4988313121d23ae18e8311122523a637586f913fd011e00482790472011c00148d58ad2052c2b1405580aa17b446a48e78fca1f9c4c448e58556096412686de91a7002446948df93ee27742c8892891b7012c09545718ae20bc246cc6631177064c45d48d7834e2a5a46ac5c10be222f402748d38146234616e82db04b60702467c2b3062e2daa466c3b306220fe2464c4591187136421c48bd8dba094c37248bb849e06fa45bc2b907660c4453448b58b22299a459c7b3158d22c62c48a7a915f162c5b2400f917a003a456c8b311b522ae45888d8915322b446b48a79152234a452c8c311a9228e45a88d091432304467489d918e233244dc8bb11912266457889c9127229c44d488191462262435c8b91125219e45b888090c7229443540739156219a032c3c3157d00a6450886280330064014401d803a3092020c27100e500fe00c8040807b006401e4039803200fa008c067002100d603380348043019c01c40118042004201ac021006900e60108038800f001c0324005800a0192001c00300c9003e476800e91b7237c00748d991b6003a46bc8d7001d234e469800e91ab23cc00748d191ca003a467c8f1001d233647b800e919323ac007489d91b2003a44dc8d1001d2266466800e912723a4007488191ce003a435c8cf001d219e46a800e90c72324007405b80b6003a02cc059001d00be017800e805b00b400740298052003a02ec05d001d00ae015800e808b2204022400191020002426c8811099014e4498052908f2264423484591362112430c89b10d5216644d886290ab2274433405390c2014a022c8590089214e4298044908f21540224001908e0002422c84500012d2e27d804e96271be45a54ac78d122c4a53dc7af167529e60118a7a804b009453c407180e22b1a581c82f16052a263f18a8898771ec462d426f8f6209ba596c31916592e5619f8c4c96fb0cfc61d447b8f622e52149c68b16f9031e01180c6812f01ac14940138026025a148c06b0521031601180c483b300940ec4479804e11e2226c02708f5112e00b844a8893005c2244037802e1132008c011006d00d600880348a5b01b42964039802200e204ac013012930961278c44980b20b46274b0786622b8a039c073191d2c161968c2480eb01d4602401f803e2c1a29ec01f160914ee03a853a891b00bc2464489805e1222245c02f0915121e017848688cf007c23340418052010229cc0750a7914de03a8536815b01d429c401b803602b2057c01b015d02c600d80b0855701cc15542a980e60aa2157c073055d06260388188807b00a401e418b80e2062a01fc029007d0616038818481ab00ac06a40d38056034a0f7c02d03dd035e01580d688c7007c23142ad80e60ab20e3c01d038d061e038818683db00b40f641f1805a07c2234c01f08d1119600f846488d7007c23541c5803a07120e0c01d0381070e00e81c2837f00740df4c2b80e230aa623c01b188d2f862758be08753007c1d44c91835a06dc11d4c8f849a0ab2646c7110cbd322e0be831907f532260a68603190f01341d74c7f905e31fa642c03b0209320e26b85c89903135c3714c7f87162b1c2144c7d89ae1b7263dc183085131e628e850f0f2531de3c685110f2931d626b874f0db931ce533891a98e3135c28f4c6f8076041a636c6d90ba131ae0dc865e98d304ec2114c678e221b74275865c98cb05a41ad4ac7900a2b1c4034c638e161c340274c61845e0d6242dc85b00a5317e129823a971311cc5c44c5d8a4218ca137c5e707021fd2136c26f04da0bb262dc08f07020b3242bc0451126215a62cc5470ae9315e3f18c558dd61fca629c5d9137d31463c684f50f2530f621d8494913f058c2134879856202f461e484190820002421c291008a210c43c48879136221a133c26704ca0bb2442c89f1109313e1c58804989b1b14625c5ad0fc1312662089ca988f020c09e80b0988b064c0e24c43807603f2620c7b9139d30fe23684be987b0c3c1784c3b807616b40824c398fca17643f84c3783320b2a61ac2f1033207241084c33849e0d62618c1d50c8619ba617c23706b130b63de89bc9857057409d8184984f309c3364c298a8e26fa613c7a50af130960dd8ae29847117432e4ad786c20d6409f8a568e531c7456b47278e4e01343944c218d2a2d5a60fc04b0092)) (q (ReplayFast.packedGroup 6 0x29f2695c317134d345e048855680a301444b24d0d86e60dd442785e50dfe1fc21bac5e706ea1fd21b9c3730e021fca18ec31d02fa0ff20e6c643039a19ba61dcd0d0dbd293621a862589d611921b7c8fb0ad501460288d47128e288c1b78499861a2ec21b7c94706de235c503436f93f60dbc68389ce86df27ec5268625149a251c511854d121623d446289fb093226a461d85ab127a24b4307860d06de179423d436f86de28dc1da8d0898770dc41598d2c8933288c1b882b3059a02244fd8831143e345c2d5892d08f60acc54b819906e20b340448d4913761a642ea84990ad529361b882b3059a02246a5894714462a5c0cc837105660b346a489bb0a9a242c47a88c513f634ac2d5893d125a30ec045847b0bca34fc5264d4b8b0e345a6a4c6b91589351e0288a251446251c41689a91056287c1478365128e23345d841538c5e054c31a4d458a52139c3b54d439466118a6a0c5410aa134fe2378d2e9a7b117c69dc59b0ac5126621d845f093226ea539c19914e534e62cf85669a6f17bc2b34d3589d61742699c65f0cc61ae42314d3188be15a2697c5490ae934b61668d2b8112345a694c7bd197532be0368cae91bb1ef446e4d018dba1fec2e4436f86360dbc6808850893314ac24c4d278b4e343a591cb230b913496383865c8c4b189423d4d238cc6348645d86e29a1b22ec32f4c538bc6024c5a44bf18a5218ba5e4ca150c72280a591c1690ba123ee09e8083003521d638788088daf0d941a646d58e1e198a1b7c2b306de2c8a028c05112c91136050814e869f16a4687426f86d62f22134c8fb0006001c002889280a311340288ca708f5088e2f08c5282ab051c0834051928e01441868981022b1efc51140519a1a251c4fd85b7089a05544e78a2306e20acc16680890692243c137890b11ea231423d87f30baa17945f8856713c216ac496808b149a1524680885710ea2f5c0cd82b3069a0d2c08a80510daa1eaa0aacd0d13f611344e78947144616dc1b88349121e11ec13787f30bca05520acc1590c1a28da0aac5d5121623d446282b317ae3404166819b10ae022443a8bf10ace15ac4f085ab0b4e10ec49689bb011629342a4846f04460d3c0aa8114844709a411186d50dae10c268fc00510c5347600288a09a371be45484d198a4618ca68bc5670baa11ea47ec7bf11f91b5636a82229a2b134c29b4d1388be1992688c5671395343e22f8562949b2f5c680819b149901f62a5807d0aed04561598d01059a211c03d8871022934362268d0713f5342e2a2808d0aa9341e2f0847a889b11344b24ceb8bde200c4038ceb1835331640388050e4a297a5b6c6b50f1911362268a248a8733a441f85430a8a21020cac195047122e60598576889b331422688b90fd628644a3890d118e288c60e89a9062e231c4868c1d13520d94159834916da341c5f1ca9b0e1e1ae4401865f04b6297a5b6c8c7121a30742a68b6d140e2a6c3878c131006297c128825b149e118c33148b9928e288c5f18317117226a2684c36519152f8e4a38a23117226a41b287bd13c214fc3df8bd703322f8c68389811a12197c3878a190c7e338a684c6a1116e2842683c8cf140d341629f89e09a0726a41d9898097631efc4c048b9928e24344638b011a062bf450386e7148a069c45c8bb1143127663de89d89a0717d457f4d0186da068c5eb48b98d2a1a2c6808b030f7622e2680c7bb141533fe11686de99fb0d940ba83fa99f70acc1b78cf981260b32662ccc5144533de0b1842499eb001c001802c99e71c4c331449980661262678c69f0cbd33be37d85290ed533ae1cf8aa1150213e42e88ceb0ad533162268a25069224345ec89ce9837201c60d8802983b24c42f985f519892f9e522880497b317bc403880304be2f6460e8be70e1e1c8c027813f029217442b58ced8a2a2f825f3c5ef100e200c12f8bd9183a2f9c0a4804f15021744675c08318992f9e12f85ef17b2159c2b585a709f21194027843517cd26764ce88b712e51136672844c99d3178c2ef885099cf175c2a0883f8b2e20fa672c7bd14453366585853696131c3c5848c15100533564c088b713512c26392880504b6094433186df0dc6116428b8b08889b113466a8a25144632ec66089fb13c2273c4b285890a7e0acc66c8ce114323024671c7bb142133863878803100a197427b814d0bf9337e29f857499bb33744e0858b135d33762c4858f135533562268a23144a32ec66088c713f624344f089ed12ca33742c3858f19aa26ea66ec2b30a8e24344638cd90f76284466d8c091431336e387865f1006201412d8c1499b31a8435c8a11163226ea66bc6b30cbd335622f86b915e7198432e88d50e462bca669c33d0fc129a61868a6899a3116421c4ccf8dde2142664c7c914191136503834919921132666c2b317d124264608909198e2852664c9e113da33244b24ccb82222932664c9471982289415985470f5618e4463890d1432331c46789a8998f24c42fc85f7198b2914550880499871ee44ca4cbd8f7227a2000c44b00022222226ccbd0f722664660844d12c933063f689ec889b11344e749319006201c1cf8a44889b281c22689ec8c771efc498444d889a27842c489fa889b32ec4f0844d13f514063df8972889b15042eb85750c5e2bac2808541198218f431d8637004e15445a48445011a) (ReplayFast.packedGroup 6 0x6a41644dc581b60ff2467c7b5119d370e0be80dc9b8317846064bdb8a8e2f6a6dfc51b104136f62f08b509b7717246dcc51d0db936de1b887f29b6b0a3c347876c9b670c8416e4db18fb20b726d7c53f121936b61c882de9b5715042ee85549b530ddc0d182ca9b4f0f6c1ac4da5811a01fa6d1c59f0ad12cd6158830b166936863f487aa9b3f17845c64d9d85060faa52ec23514b933e6158830b0776030c17743798f6e0de467c4b2186160ecc5904d9b82be035a68cc60d1a3121e60e888789b3320c435f87e09b2f1ec43f948c78bde15aa460c8c1118d339e3db8ce688030b7420082de90fb030c2bb4383908e21f41c14d958c3617225a7c695169d364e1e4838b06b123063dc88c09b230e141ac4cfd84ee0aaa271c3b719f904e627084e316a104de09c81371691363e41388049b1b181c5b84d8b83c20f2c1834d89846a1b7a6c3c28f0639233614788cc9b0b1edc1664d8388e62e2a6c0c53f1aff16345334d7d820e040c0af81869af71c2436e4d7982fa18d26b8c6890c6e2b926b4c7af1acb17845574d5d8b12350e29f8a669a2f14542e84ce1862629aa66dc163030d2d2e16d82d9100a201c052825d169532363898711009d311619b8be381520b6a579c04b00921cba54ac6bf098124362398c1887e711d423b8a3883370e841d1804e82b3201440183a107462a52047c7bb14221efc4c087bd13c21f5c3e9890d118e0fcc21d808f033624b419f894703a205644e787b715e6281c62289bb08ba2f8c5778719143e1a3c6ae4aef900a200c32f814d15dd2f8e5f18ce0988b123c23986910ce219cc31f87331432319c3878d4282b328444c0894703a210ec48688c702b22bcc5038cdb08be28644dd8b878c7e29620acc1d10f3205644dd8a5988e607e634886708337023c1f987bb14221efc4c087bd13c21f4c184819b135207e40ac89bb07cf11cc1f341f9817a10ec15881f914b22d4c4e74a59940e10ec48688c7166a266452c8805100e2c343738c15143e1c5c3438c4494b30e4c1ca8c15009e13e44014a5397b217bc403880307260e5427c804e83f302f421d890d118e2d4c4e7845f08c226ec23985930af2151c4f68bd914b233120cdc7bd13c21efc4c080bd05621eec508830914a505663da87b71a2e281a047c7bf13020ac43dd8a110f7a27843eb8309144a023c50381590dce197c0fc892d017a066c529c33b00ae251a0cdc1990f6226041588309033507e60478a070fae0564373865f033228943d887bf13020ac4184833d0337294c4d44159811e281c51287bf13020ac43dd8a110f7a27843eb87d90612243448588f5118e23145c38a1f02b20cfc19e894713520744347837b051e0bc41768d5d116e07d43b681f907fe02cc06080c307620ee44cc819903361ccc39c803102e62b5c32f8c8d196228dc07f82531082013c2158099113905660478a07144a1ec41f9843b0f7e26043dd8a110f7a2784184892d02b22d4c4dd8d1788be273a61dc1210ba12e1e0478a070f7e260415f87bb14221ef44f087d706122e1c4dd847302b20cfc4a381d10d2219cc33887330c7e28643838c3a82b311cc158890b11ea231449680bd0b260bc413582ef0af211bc65481d50a9621040ac89fa970f1efc4c082b10f7628443de89e106122e1c4d4833d067624b44a38bc5817a015a5c3c7bd13c20fcc0478a0708be273c29f8a250f621efc4c082b10f7628443eb830906f630dc32f870714321f8c6044b538a7e163468b408f944a1ec41f9843b0f7e260415887bb14221ef44f087d906122bcc19d833f135224b41bd8b53011e0b32282c4330919023e0d481a106f61ec415880890122023c04589cf0ace02f448588f5118a14142ea87f88a0b18dc3818853109e21142a484750afa10c42828d6496a728944d4837b0f620ac418482ca95e728445e2894687e71efc4c082b10fae0c241f98a251ae21ec419f833d128e26a46b48a5386f60b2a1f9c7bf13021eec50887d70fa61f641848af307e6251c0e88d6916a61b9c5c38a531ae935de05e892c94a72a6c38c8a19143e18fc3478a5296a7251c6b4898105622d4a6b7c46d08e635ba5a9cb5310090fce3df89810f7a27843eb87d906120cec19f83f3135135d61498a069adb05041af4d698332069c6ba43f395e60ac415f890d118e24b405e8d691aee266417783b11ada273c2c680dd07e60b32579c90d118e1ed43db8a0715e6273a6bbc2b1166935d63308a069ae31f644968d691ae228926b9c35b06c209441d74d718f621efc4c082b10fae0c2416782cd03320dec33089a9140e0cec0d389469adf12f44dd4d6d8ad2158c47d8c151ad70d6c12883609ad302240488569139d317e1ad835f04f6317a6b3c1bb0cbd354e6a9864a969f1ed45a7417786fe05dc1ff4d6585de09ac1dd885a9ac70f641ac4d6183761c4c38882d905ba05240274905920a001400188a2949706845254ae3865e2b8a135c2ef04d60bc2237c54908de15e2559c5670ad205345594a8f99562a3a6afc6bd007612f26aeca191422356e31f8a529ab3195c32c84fc9aaf116c69d4d55800a001c0154d538876158a6a8c2a50849353e2a085bc9a9b0a943c84d4b85160fe258bc319162d352624e843308c92d3e0d38b4e80d701b4035876e95571c8c5554d47804e008c2bc4d2d888e1bec5b44a7d8c72))) (q (q (ReplayFast.packedGroup 6 0x2f042f985f503362f9a47fcbc111fe200a76dcbc1105a307276ccbc108be343c32e866111aa13ec12e804e83f307440fc4dcb867620c46e54ed78a2610dc26d4e9f82ca3a7a76ac16f1da7059c2e64ed182420d7a767c6c31ced3b3601d85b29d970a643c84ec996d62572763c16b010d3b1619f8c6e9d8709341544ec18b2a154275fc5d517a53af60ef82149d7717845e94eb984b60d6275bc4330a793ad63f187f09d672c544ae4eb192960ae44a44eaf89da1372756c5890c0e18ba755c5e117253aa64c681a712653a9e0b583e29d4b174c2e4814102553a8e02486029d43264c37c898c9d3f0214095426f86260ecc1374d559782000c6aa49e38c6e2f32111c223138217744f14e9d9d36174c2e4814109e6180a74dc50b09d202b274cc5891d2f1a1c74ac473088a2ee2749c3a90ba617240a084f70c053a4621f8bac9b87024418c8dc29d1f061c0c481430076040a746ca6712553a2e3f68b669d1318dc5a24e878b122d92742c7eb0f552f561858bd49d070c3c5354e81978200140038003114939fe2468e7d897a12fc27884689cf710ec25e4e798076086273bc03b042d39d61408cf5978233d2739c2230fe1385637c82929a1b1f9c6864b0f8da62c3a68dc30f17a91d763438d1a8eb72f0409e804e8bff1d6c031875c8bf717ec02585fe9b571be43b64bcb8fc62f2a525c7ad1c49005600a8a4a87e7009c1f944cd899a38525a9c7b716a534662c78d189a371eb468d4da9862e36a21bac7e706e934b634a8d2c86e71f9c1b9483f8f6e20fa64dc51d19352f4e3d68bd29b171ebc6d54d0b8f6e342a67dc7b719f50c9e1938d8a811f1ee4047419584f206526ecc1931bb139c65e080050006001c4354e6f8df238ca565cbc1159533d60028cf49cdb0e2c4034e6b88be15aa734c17d1b992b060e48ac09ccf00240da8c0a9ccb1ec41bd8b8586162e12731c82d10052e1e0e88b869cc320bc4024e5f8bb218ba72ec6f510b9396e3f387f09b6f1f9c6db4e5988b215aa72bc0a91cab0ccc16e4db78f6236da729c32d05b115c62b88a6699a720c46694e5183260702727c5a90acd393605482de9c970ccc2d480a918dd39264138ad49c8f02f431ec2b105e1063e31e818f0c9939161978be29c87212c0084e418c6e19ba71fc7b500a138f637e884e9c7718dc3458a82984f1c2440145eb83e2083a2f4c473184d0dfe3d7837f0bd61fd2220c7af0bd211042a848c18516230271cc7af16a138de3df83ea9c6b10ec32e4e338fce0dac3f94e31815e0b7a717c4d90b9138b6094835e9c5702742da4bcb8dd62f2a714c5dd0fe1389e3d78b4c9c4b1be43254b0f8f5a2c3a711c1290ba138862f08b149c3f07c41094e1d820e041404080d69c3702a42b34e19897e14142604e17891a10dc36e4e158e22115c36e851b0871384e18f82da9c230a9c3c64e0f873e2912706c39106b115c63d485708c4b28cc3124e0b846e1b8a701c2dd05b205247014e0985b2381e1c6838f009d381616e82d90cbe19840a484f91c07097c0274a55846a2952700c35b06c20534128804e9bff0cd419b803c9bfb16742b14dfb89f605340274df9872620126fbc80710060e5456748ff948a0e8c40347038ad6196c16f44438f5a1c0c221417f906223fc211817f009d23fe41882a50841229e47f80050006001c4534df5905e0a9c3ca4df3814602ac0964d179a2e17326f8c5891b9d2d9e15887b516cd37be158830b05d9373e0bd85e30c61371e0a4801a925f24bc4ad8949129a22dc4a54d2f895e007a460c28d10b910b62168d2e82b323040ac4a539182294a547c8c1151d066e460819a9aab23046aa4aab91822aaa646c8c119192f9e4608be6998f23046634d6191823582577c8c115dd2ace4608ab29837230460d4cc59182331260ec8c118392bf64608afc99eb230467a4ceb918233aa651c8c1194524c64608930961323045844cb1918232c202dc8c100b52afe4608abe993b230464e40559182015202cc8c100b100ae460802a80bb230402e402d918200b2017c8c1005d01c6460807098ff230463f4c1591823052394c8c10e512b5e4608ad698c723046314c0b9182302a586c8c116192b3e4608ace955323045544b0191822c02550c8c115412c0e4608b0294bf230452f4a8791822a1a546c8c1151929864608a60809f23040274a579182295a522c8c11489296e4608a5a8a8702440be8dcf1b8e038c2a1884b004137b627c846497bb151c5ee4deb8d1a360a6f4c5a90035379e2d480fe9bcb13ac26d42ad84ae0ab26efc13f025537661278238805300a441688a09697093c16f4029918237641cd805b1bbe00a419682ab04b22012014cddf07362b54460802905b20b6c12a814b182a2d2c0574ddf8736201c460839b1bbe00a46f28be71bb2201455584fb0e56097416c4de58736378c6ef84289bc70e6c0a388069bc3050c2124dd99bb2377e19888a09bbb051c0c24ddb828204b26ecc82f0736376415382a5100a1c640e082d89bb32304417839b00e210a26ebc8a1118200a452283a30e1e1c5c44e8823100e37560a58dd385b60b7c19a81c09ba3052c16d4a4b888e10fc525424b8af2141c2bb41378a7e155c0d38dcf087e0b3c16487a7056e04dc32688450496214a6e7c1a1056a0b3a6e6c0bd01b9372e36087e09b931d446c44dc786ee) (ReplayFast.packedGroup 6 0x3f027e2c9df142e37ac5074fc39376273c5b28a109f8317441ab8fb18f7e07bc0cb4ee99f563e64006843b08d20ea4233804d09e2127435686c51dd23ec2504ca0913fe18fc4fe4ee98c2a17441ab8fc1038e2b647748fa31f693f060318fba9f7f287450b8a05139a1ba47c24fbd93f6273c2c489e09f77065c18081ee9f6b3ed44f04fb98fc628627dbcfa91f6728847d98a1a9f6b27ec6e089ce9f6728544e58bcb13ed3ec670585ff0a3d3ebe32c8063001a1f2c2e485cd0f8e133c1ab8463032e1af40f74fad9e16316a7d5cf9914453ea64048803071620e27d3c2d905be0ccc0574fa58bc227da7cfc679032d3e6630c8f9f0f723e627d1c7ad0f5e270a7d0cfa11f46246c2c889c09f4716242c689209f43274c4de859712392f2e2f08bca9f3f3e7c2678f1c9f3f173c1a988089f333e6432c8f9f1a2e117c230835706a604843e086cf032e013c10182609f3f3e6432c861907b2018c3e08f9f0d7a07bc0cb83570b993e7e006846309d617227ceca0d136e285450d8f9b9b0627724bcc96b12f625e44bb8c1112e519ee32c800d08c613ac27885cf0a3e0d5c244867b032d3e667cc83531a2d3e6630c87c10d921b1c7498d1708b60d5c090804f0356098410181969f2f25f44948d1b13b936ae39a8daa9f2b04840a4835e9f2700941764f918006347264ec04f09a632727c7c6df0e16318c7c6ce071da102160b2808501ad3e2e025804d07593e264b287b100a13e1e35a8ad29eb306ec19682e0873b00147ac4329854e1aac10b406594be0e742fa80650786049c2108425065206127c2c7b30c953e0e68b8be10ba13e062f78cc510061c3c555813f02923dfe68b85d117c215aa7bec7910f1609c412686b705513dee22784bb09d210e27bcc04f1e7e3d0a75ec1ad1d793dde2cf8e1a9eeb167c6d180a90ace13dc60a819b1ee706dc1704f71909600d2018c4970062083a1dfc05310fe0efa7b7c6f91871368e0548da2999704346654f6d875212ea7b5c8251e713da63738a3c986f30dc32f4f67953a201c1cf8aaa9ecb15a446a801a9ec70a6c1074f6189b21b727adc6eb1b6d3d5e7ab8f5a9ebf32942124f5d84ea1e427adc16f0a3a0a0c7acc003000e22727abc51d02de0a0c0024f558e8e20a44104f5389b21e827a8c08901b93d3e16e82db11a2356479f4f4d837a380c3314f4b890616127a4c03f0b5e040a7a3c7451e8b0a743c74f418676108421182a1028e013a400c8011e813d0e05282da9e830b6c0528ace8b7f17742df47858f0a1df41304f3f87320e5c0274f3d8b9a172409084d3009d3cee1c98c6093131fac3f489889e732c347948f37900a200c2fb819a9d5b175c7564f3584a208f256ac39b05b2201456a825d09f61caa592cb25195d3cce0d786609e6320b46634f2f8f5a1fca796c1ad05b13cae40388031e531c7c0cd4f278e960012792c03d097108ce11980049e4707a40ee86ce9e430d7c0b3812c9e3f0e241c3804e9e3b202478dc3951e330e4c0274f17900e200c1ca8aaa90bb131442e4f159e222c34789c39318293c464128df69e1f0dec62a4f0d84560d62785c7ad0f622562784c09d1c9d383e4fb85d713d12f065e08e0e82ff2f040bf4dfb978237ea6ffcbc11bfd38065e08e009c072f047014e09978238226fbcbc11bed38165e08e0482b32f040ac4a539782294a547cbc1151d066e5e0819a95572f045554c8d978232325f3cbc117cd331e5e08cc69ac32f046b04aef97822bba559cbc11565306e5e08c1a998b2f046624bd997822f6260ecbc118392bf65e08afc99d72f046754ca39782328a498cbc112612c265e08b0899632f046584c9d97823272002cbc10009000e5e08002800f2f040034c7f978231fa60acbc118291ca65e0872895af2f0456b4c639782318a5efcbc117bd2c365e08b0c959f2f045674aa997822aa2580cbc116012a865e08aa096072f045814a5f9782297a543cbc1150d2a365e08a8c807b2f0401e4039978200e2027cbc1009d295e5e08a56948b2f045224a5b9782296a6edc35f06b2059c6ed4f07978217c42f6804e9e0b05145f14f039782066c4028f0184ba0b7a68ecbc1000e34725f7cbc10c32186c5f74eff8c0e2fb277ec84110a20ad46d44d67978206ec6b3866109f2380a703cbc11c0d3bee12f825d05c13be60528ef7865e0b6a77ac5e10fe93bce5e08a450dbd3bc65e0839507260d4c0278a5f09a6173a68fcbc1000e347a632c1411d3d148e0b78c6488e311c429184969ddf1a2c31b8b7b8f6a2dea776c00b001211a402681c49dd706640fa4ee98c322892773c58f16313b962f685d0997b28943f289ec82632f0447f81310e1e200452287170282052c65e835f05be08dc0cc8dd314461c2438786e71dca1f045144ee58f3e1e5c3268a02997b32f4661ccc3133104c65e088ff100a0e840cd839109da04c43d0c6e30dba09f411c413197823b9465e8805072223fc76e8999033613b40a6839b001204c437186dd04fa1d4c77187a103161f0c3e2881901a605c23d0cbc1197a20141c888ff0742262c4cc819b09da1b74371827d1bb230544c28ee70baa1e843cb8ee914ea0b72774c33713293b9e2c48bec9dcb2f0465e8805072223fc4cc819b09da3b82771cbc1000a000c00380729dc3206c36e4edf84f608e265ec7ed11fe3b7465e8cc09dbb)) (q (ReplayFast.packedGroup 6 0x19ee33d843b20431a147fb501b80a23c2e785901a9d533aa44a5501f863e234280ec6f11b6d406e50287b512c540661f4900b00c6405e5f085c8a02b38cc4d350059ff63f8233dc81d0cf5400e740889b10ce1bc43d68b6a9fe70ccc16d4fe589563f3627885368cf70cac7c18167047a172427584351f990cae19583a91fca19ea7ecca0d139626dc5b289dc9e9f1f2c55f4a178b2a274a33dc1e9142e19ec7d183a9081a10ec3428a41000e000c7408c259136219c3788c249cc707446ad4a1786560ea41ed85d106a6202433d48db92fa0c2c4d3467b88763e8c3428c5a86570ea420681e920060cac33d83e91cc6288a33dc3a9081a290446d90050b950cae1d4840d1fce10ec342901507da0fa433d8ff3047a288c19586bf0d8a285c7a78fd8a02b0ea45208fbf8ba2236e003800311b611a250bca05142e18e47df5013935e40464f8900d915e274a801d003201a2bf42038808a01f377c404500d80be0ea480185c9200a402e1f28063200140263d98a02a00f26643f58a18a00b205c40150038752172421d86851f46207462d423d810608f2800c7cb0c453ff664c89970fd6285a474c9cf1376284445789e08fe723a43f94ff388ce11ac00588da9fcf12ac278846a8407012c02683aa83d307a476a80051fe63f9c7ee82029fcf19647f842039fe607a41018ed5000a0f6c7c183531012048413a827b050610ec7f38ffd1fff1a147d64ffd8f7600343e78ffd1e5a1b2c22d804f036209827fec6bf0f2213c42324fe79fe607a476a8fe69fe707a476a800504f62b2c7f98659032d3fee5108ff98f6225827e7cfcf14353fde5038a250f5a316a7fac7b50ca13fae4748feb14093fce7ee805f040600340048f83025608f40258fcd9f161192101c1e9001a080c7e686591fd23fc4002812702de172c5f084d3046e118c36f86a30d6a1d827f8c27f1fdf08c40cb4fe987b60f740024fcd840607a4006843b0d0a11a41d48467009a382c2e4816f000a2b2c11883db1fd21b147e64fed9f46316a7f5ca170dd228727f4c16f1fcf00141ed8a229fcb20241a985d09f9b065c0e3819915b23e8c5038a190c72194262dcc5b14493ee67dc8a24840707a47e6865904062f847ee800502de3f7476980049fc301444ca492f925e03fc7cb4fdd850609ec36f420384063f840b78fdc9fc71ebc4e54fe18b96046c7eec005159609ec0cb4fcd801a11a41d4804b040536ae4a38a25140e284450c89a9143e0a3c6d54fa39f4628143d989cc8407080c206c16f02ce172a101c0091f9907a620681e9040612bc03080091a2e08f42b34e3f9fb2265c5028e3f12c53f667858fdc847b04f4095420380c21034031820307da0fa40f480091fb219642308fd51fae1f247f086150a2a147436e8fdf1a2e0c04095804904793f7e3598fde9fc3320c030806307da1f240048d1702561efc3e58049047a0c027efc6bb1f8a25743d88fdd80a226624aec95d12bd3f6e4db89dd0b1e27da7ecc061081a00340048465009604ac68b4aed93c2284457689ba840707a4206806300c2002430c8a430b92345c267812b009204f409f813b047a080c7c5c4af0acd2b7e1598ade8407003423286591f161f043dc82030d9d3f3e50689b7142a37ac4ee495d92b6254c4ae8deb129d080e0cb87c510220814101842907c53e2e35b869f05ef065c3e281ee83d310340318061001a3f3c32c81e9099e135c6998463095e12cc35a82f71fb20fa217bc00907623ecc404819b153a0f8c79a819705fe0bdc7c58fd1820604140a180b09f1726544d389f7125234244b049c7938e18fc4e241e99f9e1964206806300c200340048a4107da0fa40f48fd11a660cac025804d0256173c30286150a3a1b7411e819705fe398c02586b90d7600fc0048f8b05b202c47ee8fdb02053f767d08fc29f173e2c7edc5871f873f0c4f04fd99f663f5e55088089fab3cfc18f82d89fa7261c29f898483d31964031800d18ea1a8c0f48463032e013411e4fd19482288a7c5cf8b080a04147334fcf881a01841d48009001a11a40258fcd825617427e5c809080e200a7ddc6190b9d19ee1d485d0881b018c2068d1706ae19ec32c86b70d3e3eea33dcd1706a62024206800d08761a1433d86bf0d4e11942758e0b14823f0650c8a25161e281a7d6cfad14493eae20584090f2119ee206867b1f56288a7d7c65114053eae68b812100c2003452084cf08ca12bc25986c30f860f6402783c9030e159c5bf8e1d11f606c4704467b881a003433d86bf0d66119a33dc40d1f56288c35a86190e963ebc33d4fab881a003423483a908ce013427886a90d8617442e483530c2a186428e806310123e641e187cc9f330aa441a87908603065c18087cc881b018c7d58d1706ae1eec20686591dd31aec7d8440d9f563ba43dd8d1706a6202409083571f32002421d8fc10c2a14547058fcb095e12cc362845b0ace10340274fcb8d0a3f1e7e38fc49e5b0cd47964fc593723f1450e4fc9866a0b627e3ca070f5a316a7e0cfab1dd21eec68b8353101204841ab8f99001a002421d85c9099e119402787bd095e12cc3628567081b10340d889451ddf385450f4945940a283c4a28eef12c538564a38a07142238544b2440d80c6018413082af081210341e18b071c3a006a774cfab00c6003477486b90cb21a8435d846309d6) (q (ReplayFast.packedGroup 6 0x418e40d9062a0cb28844ca87e70fea25361b8836b1299418e67f8ee11fba17141f18ea720b141866388cff1ce33a040018e71001e219c82fc63714950f860398bc70c4a12ac27b8d490e8228cc23485611e0e31c467f83e120bb20a46a643e18f720f847ee83e31d4e416e0b39059810e016282bcbfd20ab23ac4d35053931a2abc4cf4bfd932a250c5068bfd12f90f861f083df1f213d5e3e18bc700e63d5c0b785c1072a1f2c1f64f57978e01cc27b8d491eae12bc3e5858502d641367ee83ec9eaf13dc2358a4d0be2156c8214bc79eae2f1c0b7904d1c4a1ef4826504ba07e3fac3f88a209ebb40fc62d483587d220d4641c2831eb92f1e7ab8073190617bc2b084f70baa413482586c5178e413c19890519e7e0b6a827c7bf07c92f1e7858ffd00a226444c68bc7132d41367ab8a22a09701cc312c4f7149a18942325049a0861f2c2c28be102d6411e03183eca087161474f85d29eaf20747ab50419d0230960038005000630927abc0731eae4096005843506553d5e6418fcb00e63c1c2f784f7087611942558f57204a1ee4342904120863b4c822c7c11411410e414874b1a9941063e283e2a07f280c3d68a20a05b280c4ca8a1514421bc480a50259f962f84001832a9f9701840b38fbf97c2174a7abc073190612ac2f7843b050609d434288110f821ee43c88f4f94123b4e5018a211496286a641c073075214f400581e90ba605bc40e8c830f7a389631180630f7e0fb2641c81d14452b7e29e83a90c4b002c195c5d303d305040b3812a80e707a419580730c4a19647ee8adf08b23b546418e2520722272712cc831fba29b479e85cd00ba08bc1a986df04c21ddc68fc6770ec1320e40e8f3d045e206c36f4adf865618947ee807303d2320c56f816f2072347c229889c9a3f2b7c1958c8320623d5c36e4adf865618947ee865900e607a47178a6d0b923b4c56f4c83903a01cc1ee832b0c4a3f7432c81e91c5e29b42e48adf80ba134c6998d1c902f381c16f4625902e189476a80731906347c81c832b03d22b7c228889c95bf29342e883570dc5205e76a80731906347c81c832b03d210ec40b881f0c3228cc36e8a4d0f8239c440188670c6e1a1474087ad11421afc56f4c8380e60cac0f48e2f14da219c44e81e9065601cc5368e2f00b6017476a85cd06a620247408f3d045e1a14717805b1daa01743e08e710c6e1eb421d86df0e822b7e712800e8c4b0cac1d485c90dba207c7ab42698d7e1ab43b040738c4a320c22c81e908be3b541958fdd087619642308073193609a4001889c84d3320c76a832b0c4a3f740f4843b0cb2116422f846100e6326c00188990d0a205c40f86170f821b7c4568fe5120a39c411c84730b1e09343c88bb9001d01ce7ee83b10d0a17342e488a7021208f409584d700e6159c024813f0b0e3b7c40486df114a1f9c7a783e907da2a3c56f82689e9f229c44c85c909ae1f0c3e08741115a39c4007847317722412641c32b0c4a3f740f48c8302de326c003867b0d7205bc001800717de2272641c32b0c4a3f740f48e2f0cf61ae476988a1114f320c001467ba06219ec23146259a3e07a419588a71daa34d47a780031a2e147411e8f8b0c493d3e68f81e90656229c76a8fbf07da3f2c2288f4e9f9729342e8812b00921e827dfc1e90656229c76a881d1a69189631286dc9a6b17242e68a4d047a3e2a68fcfdd0655229e1d4840d072a229c64d85c8914f0ea47df467b809a1e821cac2830db90cae33d832b10120d4c1c983951a6a013a195c1e9065619ec45384591f06408c094881d1139229e0f4832b0cb219ec81690250d0a3f2c35986a10d761ae4818903d1c460f6452088a7000e39c468f889b1cc6003a7e5c1e91f9619ea816c06304f609d45f08e230ba2016c1a9812108ae40b27e5cfcb144540e600185151c4540de71188a0a04729b480585c89f970f6c5f783db204a29b48058a411a3919ee33d8fcb20453d6e4ca8a151eb62882819cf3f17012a3e18f8a8f05b1408e811867b204a0cac32c903307da018c5f090390d66174411e8401206d40f650c8a251376287c5088c1113f540ee81d89cd0f6e258a81dc7b10f5e254281cd023144540de4cc8a2512ca409c6db502b942a40ac5105035942a26dc506894312fa2e1c4ee40ef81de083a819d023022940c6275843508c53d6e50d8f5b12c1408e33d832b03d2408c22f84611f061f0440d87c30f72207440885c917c2142c805811f009e35347e750238f7220742e484eb086a408c23149f393ea27c44f989731cc624e280ccf3f05bd38e62c485e11c7119ee812867b203140be4ca896105660d32816c261009d40ae4db89f7141a304450d5029813e021a813ca190dd6287a33dc81d0cf540960308be10819408e35a8fb28daf0acc36b50038f6e014233dc7c50b9a17240b38be100c60f8a195c1e906563b5433d8f8302520d4c09088092016172480183c50792408c5118fc788761a143118abf0a3a143c2288455009e1eec3e78d4d1f8d408e30a839ca0070cac33d81e91f0604a480585c906a6202476a843b2046400c1f58d9d00c609d402d8451204a188a52cc1d114b140963e38fe50f7a20d43c886c6a0071a141ed8a41000e400a811c3d90229402e5f0843500b919ee1958ed50cf620247c18803047a101c69b84af149a172440b900b07d1) (ReplayFast.packedGroup 6 0x180a3abc11505f60c046388433086a01cc27b85d51f2e40042f784510a721b1c3ab8966860310d43718fdd14660d5c2e9816f060140067cb843b0d0a29f64e590091406285453e8a1a8eaf0f6c00386190eae147a769ca03142a18e47694faf87b618640034f9785f610d408a807320023c1c8028073200217bc21d811505f610d42198f0718e2288c81f868507b63e5c00387870a1e1f042e98a0906ae0d4c13081991f5d401611786e2a00304547f382fb086610d47cb8a229fab1e141308c830eee3f2e28f80069f2f0f6c1ee80070c321d2c28f4ef18d6e1b0c2324ea787d631c60b78fca92cf3ee4825440b80c63f9464142fb85f6288a1ecc12911410bee03982fb1e0e17bc2b0811509ee17541ed83dd0816196422f881707b21a9435b85390f86122449983cb18e124ce7fd8a151436121e58a8a2087b304541ec8073090e0bec1ee840b08be00fc1e485f1030e158427b8659102e0d0408387c307623e5c4b0440b80e60bec08a83c90be20f740c383d907b63c1c2f7856109ee175421d86851a92119425984ab0f8624cc12d824f0816259c35881ab1e9e31c653b906888171b0c20582db06be0d1c0428de69267205c4994a778c321d4c638440b8d521b0c4a2840b045e0f2c3a090350dc124ce1ee83c907b61a1449989670d623d3c11783cb0dbe1d4c83449678f821b22499c6a90d862514205822f103f1d0436f440b942a269c181c9610fc62e3217dc073090e0454342853d003e196424e86a30d7a1ad417d830287cb3f7411786df0dc60f8e26b8760860714f427b83e507c63f7469783030816135c53b86e288173f743e68585072b05ac6aa430387860abc18183950c063224090814b06be021c11b88a087c70f8c50a8943141a286c200ce6312f90f9627b8a8f1c12180c0ac840b10710f8e1e188391f660cae52f839319890bee039853d003e1ad435e8659022a13dc17d83db07920abc40f832b072b297c778822f04c10cae1ee83db0c06048475342fb8a7a3ecc52f83931022331208ac07309ee045432c83951fba0f8c195848705f61a8435d86b91a6600fc2b085ef0f7e0f941f6816b02c21ef420080ff10f3101c02889650f622892203c9671266252c4c7898710f22452195c00d0656326c0b7800685f701cc1f183951fba101c17d816f00aa0fb428e9000880f01cc1f18395022a3f7400f86a30d6a101c697c5c10dba14743b044878ab634ba17dc3e3072a04547ee865900e60ec421d840708be15842ad85ef1e0e0bec1f28fab07da05ac0b08401200a1a9435b82a1090e1d8441985850dbe2594128842906723e5a17dc68505f6401435286b70f9638967ed89b7141a286c4ee8bbb13ed101e32c84f7003e34bc24e86a30d7a1ad420383ed02d616143e64407880e3f5454788391c490f8e1ca8073103e1ee41f1481f8b82207c36e5025932a3efe23d896087c701cc1ca832b1fba17541f185ef1e0e3efc81283d307963b8481ac4d720d140967fd90649f7f01cc1ca832b07c63c1c2b0811508be13dc3e287c11f7e1b3c64090629f7f04541ca86590e821b7c7cec25105bd0f8e1ca81150cb201cc27b801f1a5e12cc35186bd1f3a3f7427b87c507c60f4c1f4860302823a9e2e984d71f210f8e1d8834107c63a9c0b0810520ad3e764088a8f1c4b3b74301432b801613641954395872a3e747df87bd02de3892580c82d1601400e4cc89cf2006259280fc9fb139e25947f0c83f12593efe5118f9d903a0e52759c05b17dd0e5603990250729257e759895e9eaf0b7c16c8323015d3b8e4e589dd136e162c68fc9cb16a227725e3c9cb125225840488552951f052c0a682de872b045432c807309ee17541ca845f0be215842ad85ef178e3b8c68f86a1151e0f947d58401090e41247ef4a8f8cb22a3c512899908f62592547ca8f209d347e2f7856108be196427b8f570d9e3e7468f83e49f5701848234f9d9b663d6a7abc5ef0ac2196435287c907ca10048024ee3978e04543598a2285f70bec16e4bc7872a2f1c3e187b90f82045422f86851f39347e7ad8c819e7e3d625e3c115072a1f1422f86b70d3e1acc56fc7c320690e5608a865900e613dc00f8d2f1a6612cc35186bd0d6a0e5451144079396101c7f0492f8296180a1f0c19700b50e5627b8d330f860e5452f85f50f8a0fa41f08fcb07c608f40318fbe880f1edc4b043e9904e2c021f0cfcb0762061c1f1806304f609d45f082610ba6066c74f892e872b13dc6998fb285f30ae4604411580e62f1c08a816f0b820e5417c8a330603147400342f9978e01cc08a85c1072a05bc1808f07079617bc2b085c31eae13dc23284b307c2188c1f683e9157e147437080871bb2093417c82ff2066083c71f43e1903e0152180c53d001a326c00341159eae2f1c03984f71a9218942558adf0ac211441f08301022a3c1c203904c906b280c50686371da5101e030805f20b6347c67f43cb845a320400243019e0e17bc35f86a90d861f3481f83cb0e8a1d0c18083cd1dc6001480f8050860340fc41a905b045a0c040d88fe0879731c467f905b106a0f2c6a68fab1dc6101c16d8050a0b705ac82d43e180e62f1c3128adf08a23c1c2f78561095613dc6a4843b0d0a0f8483383d307a241ac35690610ea60014738506ba0d61d4c0029068a0d731c467f906980062282833c7c51e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x16439986db0f86065c17b81c90d7a26dc50689dd08e619ca5bcc61b00c2405a56fc61b00c236542e684eb17c21d0477840f18006047c077cea9009d011e0b48dbd08be118432c807315be290c83e87c10f862de436780f120de000c3aa8ea91d860a6c36f804f0ace011c08f80eea0df01cc0b486591b7a117c56f907d0f8a1f0c5bc87c10d9e03c452180d720de173440c9055114141be11e812b0ace04fc09d90850b6903c6521883b20de000c3aa8ea91d861b7c41081950ace01042e380ef8b6a03c40778086a0df41bc68e507d9b7a2b7c5218fe502d219643a090550dbe41f42e6880f0f223df4152829f047141f63a086df20aa41f483f8ca295bf05a46de845f0cb23e0c11e856715be1f043e186cf0b6a39547ad4c69827e31a2842c33901fa082c20f4adf82d22b7c6de5083868203f256fc45f0d6e1a7c3e28ade92ef25ac58c8976a10327144de89c11dce26aa771c9f7139617847714dbd9fc610ec3e18a21144e27dc4ee8dbd139537860a48de0a0ff3aa47d7507d8092047c02d82389fc73f8c510506993a617844de4b7996f21722827c421084a0ce46154bfd932a250c50689a7134722dc4be43cb857225f20b4c1691fda0f2c4d1806116462f8426988091542200c41c81691fda268c59183a9149a12bc69b880300c22f84269861b101a413a4d1c9a302d23fb41e590690d8e2ff422d88031a6a3f5c4078838810302040154bfd9fda2ff283dc9f713ba272c4be8d5d125141a64d181691fda31d48348d3520f31f1c3e08622934705a47f689a3144641de4078802a0eb1f0451145cf8bc227c228ec12b046614742e74ec384fa134c82a86df04523b0a13ec6dd04fa1b8a838c22920e2016a839c755197141c60ed8196a0df1d5482a805aa0d706ac0cb4ee59bce040c19c81869da7017c3b08ef09697172426b85671a6a413c02f876082d30f2c7698b4b02d210ec34288349d431fe43fa87e71d413aa63aa82290dbd1d46092805882d31ac463a9069149a11947ff86dd1dca012c3a881691f5d2d2e76983cb08761b24834906b0ac23c1c3e086c90d0a3aa433b86df04a22d2a835ced307961b4436484af20d21f1c22d843b0d0a41ac3e08ea90ace028c0558677157e41b667f804e9d5340fc5128051131a3aa4750864ea0d73b4c1e586d10d9212bc834845b0ace19dc827506998ea14f423483a9009a1b8c59182330f41419e0db82d8a0cb236c4b04ed3879610ec3428ed2a0c7145c5f05061874a41761288ef2a0b7280c3da8960a0af093c36f505584661b7a829c0630c4541360b68086a09308b43714ef182360494826804e87970f2c5114ec3809e08e4050805a9b07172482485d097fb11a41d4804b009a17242e88c4d00121e821e5cd830e820f2c27b853d1e0e1194255905d1b060f2c3a0853d0f8a01546c184f71a9211942558a7700e61f043a0853d1e0e33fc7788561104229ec36f85c504523e4402c8087019241545fe899512fa0ecc4d343cb9b061d040398a43079612ac7618829104235343c8861b053e1b7c00282389d870f2c36184ab095e360c3a086dd0dbe134c1d48567209e203c3c882711d85413e2e68d350eb6020c826ccff00b13ac611e82de97eb2fd47584d839b06288a825cf831a6e41260b4823ca08311d42ba5035940628545878a20a03b27dc49485971395366e08388d31b36040a800ca03142a2c4451049a38b92268c1d44fff949a119427b85c89b07360c59e8fed8bde14f27eac29f0f213f1e30c861b207e41027d7c003025539c679f8e45185610926c1c7c1180f1a14205ca210876102a5dbd03f1ffa04524d1c5c91a6a01845f04815961e2852205ca15161e280a1e5c7c1149a119423386cd009613c427b8ee5148236542e4812b00061d3414e82fb901e1e420e1d01d12c1045682987f517a6301a039c07309ee045417d83cb060231c40e1865908a6116435986a10f7e1ee42058049102a0fac6028602902b175481a83631c0e0e4c81d8fb90f7a1fd47e2440b94be40f20e1c11507960c0417d807309ee175421d88150ac217bc783845103861ee47dc8feb0f761b2c20581b71e161fc43de8fc48817205c7ff41c3822a0bec1e58073102a1efc7838561060231c400686c10f72102c1f583871346070c19882da934701cc40a8f07022a0bec1e587bf060231c421a84330f72102c1f587bd0bde17c4006800b1f8e3f52205c7cf0815205608a83cb06020bec03984f708761a143dc88150092180c4afc393176d205652f8fec87970bec08a807309ee1d5c40a83cb0cb21a846998f070f720f921e5c81500e613dc17d8757022a10ec3428d4908d211942f78f0709561ab41f283db07ba29dc1e58e70902b01cc27b82fb0eae1a1440a86a10d721ee43de8a111376287c4f08d831431205603984f705f61d5c08a85d5087611a423285610bde1b143568feb1f5e3c2c40a83c9128a1fc44af87e3173e268a7d7ce070fae0b6a40acfeb1e163ee43f889448eaf1acc35f846485f7045403984f705f610d4219830118e21d5c32c84532002297c1c98cc5206a001c824853914463ebc40a851ea0930454039900114be0e4c823cb3f1445400617d875708b204541808c71086a01cc27b9000a06b09ec13a8260a003180c09085d31f5e288a7eac5d306ae0d4c13087871fa93e5e2e989678282) (ReplayFast.packedGroup 6 0x4a4090804f0cf22d2c4cf4b57872620225a5c22b032d267e02e899e94ef011c34f87c11f6d267e33c8e31114125de50889bb13c22604486892c92770ac4604420184020a12435c97712dd157e11b836088cf011c03984670abe13dc2b08f070da3381c61988168abf157c3ea84670ace028c023855f0da201cc4358fff0f721ef455f855f0876011c2338ad90da201cc2b3886b149a1ee47059020913316642398ca890d7028c05587b908b6381c0278f0d11391b4632c84610fae38222afc04715b2119c21d886b095e157c44c8a4d08ca3ffc711804d09e2267c4508b2315b224ec3e085b50cee188c0318a010da206b472a46d19f321b42500c3851c89267e366908b133e06b4450499f8d9a1a1472a85b50c2e3d7244cc65908c2205a435c4670ace02ac039804715b221ac44c86850146267c7ff8a4d164610ec500805d20f128063428e0b0f823d724cfd03f0876116c703804f06b20d6c115822f044e049c452805d18492266055865908c21a7c35287c90f823824703804f16fe20cc1ac835b049a39c2435c4670ace028c450804708ce1a1421d807315b2386c2b380ab0146280444c84eb08b600e43668b2310d6267c7058a411eb92806435865908c2328c7038dbd06b121ae43586c708b622664508e071e1a013a435c68508be1184703804f06b208bc1158899114a228c435800f113614ac39a8c0e933f06b4002823103b60a741ac82d5041d119e023807308ce13dc29e801f1c0e196435c835906b60b7c0948f8888cf011c0398b4b08ce12bc49d87d50b5d24ee2bf85c8915b0b7c07c82d888cf011c0398b4b1c462b6421d868514ee11a4233804b18161afc36286ad127622743e188ac9277382c4cf838514123fac7d1864b1275267e1ac819302d124ee7f589fd140224ec4cf8b5713fd22b67d188ab114a228c6e088ac981729dc233804700e62d2c7118ad918161aa44508e0b1f6534ce0028e31194209cc3c84c0b94ee01cc0238b4b0d0a10ec56c8e231142382c81a4a77808e01cc5a58e230cb229dc35d86b91a662c1c01f804b0f7e172459187bd0fae336c70e8c0a99e328943d789ce96af1cd45ab4a778cb2011c0398b4b15b229dc6788ed31f6538c67f7800494ef196402380731696388c53b86b508c6012c7188eb31445422e70588a09c630e145718e309d672b7c35a846309e219640238e230b92206430c880f1d661e447be800504e6065a7efc741193929de0238ad900e62d2c7118fdf14ee40ac844ce0b00ba417e36e827d0ec129de02380731696388c56c8fdf08c613c43e18489205629dc13e8e0b00b234727efc65908ba381c40b835906b63e263ad8dbd845622825a5c4eb0752381c32c835906b6205c094875b045e08ac8054047808e00cc5a58fed04052d2e02387bb008e36f40198f891695188603186209f131afc5268f890ead2d2e0238dbd00662d2c52684651f1313dc3ea8e3f9b06159a5a5c0470d8a42240198e3f008e36f45a585611e0e21e63eb887904b60b6a5a5c4af1b7a159c8488dbd08b6011c25785670156013c051803321122d2c3de8abf158e33fa6dec0470066119c35686bf21121a1421d8a07144a284482f8a1e8067011c0198dbd0f9e3e026dec033008e1ae400f82038f9e200a019c0470d76196484482030066158466ac0df10f31f5c16e40338406118402386b90d761a843599089211633540198fdf2122159a06fc0df144900ce3df80330b56167443c40338f7e159c3de803281bf3e244cc403387c236f42e68089007e188c0b1816d00660cf4082403393c2251c4dd8965130224b4019830d017a164c06f50919b063e0c5f0908f80c208f27efc6b90d4216747ef508d8f7e1472845c20308c2011c32c8cd506623cfc16c4b9184fa0f845c84cd5808e422435087bf0d7614764cc8a1119aa251a101c0470d721a843598659211234cc00f851d1ffa1ae4818801f0d421964101908d0d7240c432c83311b060b72101cffd0d42080c845908da0761ef43df82f8a117360c16f50898f72011a4a0c941134a22dc4bd4935936a398c49a4cdd8fce260a50bccdd135a285c4de50698b9e27125dcd06913bd26764ce89388b9f173c507416985be0b6419b80ae808f288c0b48047177217bc00f86bd0d460fa4843c995141a250c842c9a720ff22dc83ec7c512f92ee651187c11772288a837c90f0fe9253648787f5129a26625dcc073008e05a4837845f0f863f6c783843b0d0a26544db8a0d13ba11cc5dc86b712861f144be81d1116e269c83e87330ce52ee650689b708e627dc3428bb9143541f64148d4d1042143c7f249838fea25344a58b8d13052eee50789df143a27e45dd89b8a0df175421d8fe30f86405e4e589f7181a27727eccaaf134d3b4e33b86dc85f3266450c8a111302341417c4ec39fb63f62729cf3f1ca539d622f8fb29a07340c4cc4997932e262c2f089849a0b34144e74e259efa1b7a6ddc0a70acd0f8626b8dba852f0a5c130423384660f826dcc4d71b7136f6769823c9b2b0c8416c467b84ae0eb2023c0471445147681884630cf61b74371827d0096002428e80610ec10f8636f8e7507c21d82023c169008e0fa459e87c50f861f0421d86851c4a1af45fe4b798b9a174430c8be08db7046c0274047808e186c0b48b790f82017c32c86851b2a173427581251de2)) (q (ReplayFast.packedGroup 6 0x288458fcb1f06b12bf678386e312b317146b543d988b23c1c27b822b07b2380233bc6b30d7e11aa103c2070f7a19da34fca11128e286473189808cef081c3dc8207038e170c27b80730cee297c2f7869f08d61b146b590030f9e056243ccbf312a21ecc4ac46ad905a2bf234fc1c70cee17bc10386050d421ae447446778cee081c0e384f710f2188434f846b0d5a34bc630469f840e1eec34f4cd58f5a281a53ec4250fba107a34fc1c71e0e1a7c22888790cee17545638a7d1f8a28645e98a068d3f071c2e180730d3d29f60e385c114661b84117804690f319dc10381c70b821a8456386dd18c2071c2e1807308b23c1c34fcd6b008d19de10387b9038e081c35984f70d7e11ac2f78f070ac210ec342867710f23eb233bc1c7040e1acc27b86bf08d617bc78385610d821d5c527822f049e3352103cd11038e081c34f86770c0a175421d868514fa114c4fb89cb14362dcc4db4a7f872629fa34fca23038e1a7c52f82070c32186c4128fe5000e1d3476548159a66405a34fc6771a223ecc34f861714451a7e0e384f70cee3444103860508761a14510869f08d6280c35488148d3f114c34f8ec28cef34440e385ef040e116433b4dc1944228545e98a029a23081c0e385c11b7209f468880069b2734cc51385d50876347a699d0091395344630d8a2299432884619c999165f2abc4d44207838e170c27b80731c02011a101c22b06c1071e1038203040e1ee40e38435165e09a41038c3318c131d64b985e112d9318621d86850f7633c481e86b918b530ce0e3843504d230ca612c385066230925b4cb691d9130ce21d868508b23fda5b4cb6b16d224fa612c35904e2108214bcf1f052e013a5bdc29f08492cbe1038b2f038e10d410387b904d22dea103c1c7086a081c2e44c0f9bbe3ac217dcc9f144108fe4ca81c3944228540e18a02840f071c21a800b05f6081c2e88b23201d081e0e3843504d2288c10387c1047e1b1c2288fb2847f11647d94207944618640e384351646001c30b800d04d20bec00585d1189a012411f813b0096360c039843b0d0a303c10386a92069081e3a6846b0a9a309414e8285040a081c0f0808501fa16d46884c258f821b32607c43b08a611647f18ee314412dfe4d38d6513ed0bee0e384350ba2048417d8b7f164601cc5118619000e1f0478886c70d92113c0278393052a202c40982009817202422a8f1896ff115c78c880885f7071c21a85d1024209a45118b230c32001c7f287c1180e116422b804f1f661d3417d4b11844e0d6214bc227052d19de342903f08764002100c22704020982134cb2307c209f40034233853619da0e3c1c7008e08cc1348b110b9217348118a7717c20d543dd825b00c63ba47ff86c51f612c460e38203038e1ee402381c704d208cc67685d116220d54591843b0d0a3fdc32c86a10d763ec43de905296f710ec34286b30d4e3f02588c7b9162109a611981c708ce20243dc843b0d0a09a43dd8ff70d7240f2588cced10c509a621d86850d663eb2119c1c7008e2c445bd8a6d0b92173479e812706aa096c3dc84eb0eae135c023826903ce08ca134c4eb0eae135c02d82690dbd2dee0e382031622011c56f8b7b00e6011c23384eb0b8e0ea45268f1f095e159c0a48d7296f701cc02381c708ce1ae456f903109d6171c1b08f1f045e1f546b9814915652c4602380731622318479e42698ec209a43508a4c9623071c3dc8073008e30bc58888639c4622720e3c1c7008e01cc4318b7f038e011c0398c2f10c6011c0398b7a96ff2b7c2758adf0b8e157c1b0822f046a013c0a488a1209a40e25bdd0371623171c1ad4adf8ba20d543714a898c3604a452e903890c7071c0238f3d045e173409385c909ae01cc1ac8a6d04b622846588ca1000919e615487908cef076c142461592c2285451089a71512280a0e3ca230cee1854023807316f2049c33c81c70d86293452080050e9a08c40ed829d0509071e33c80470cee18540e3846700e61a1436684ab10c62cf45bc812108763f1c3a6823106b2219c1d782fb85320bea433c74d10523f52431c04700e629dc1158eb910c519e60238b790242049c33b80090c2a071c23380730d0a1b1c25784b30f8619e43028619000a08c41ac840b0726364c027818708b602c43e2808501fe41ea33cca7704560d641b183931e1619e230ac1c70cb219dc30a86b71446218e0238adf10c618644078fe51a65218e2e48a7717c208ac03182f68c2b011c33b81c708ce01cc4318fa90cb2219c35e889314ee181467685d1164604840278461162238c430a8ec296233c8c0ed87cd0c2a33d253bc5c90b9a13ac4cfc121009d224e7fd822b06b20d8c33c4863808e19dc32c81c708ce01cc5bc812710c6172430c880f1c62001440181db10cf39d4367486396f20484275804f04560d641b183931ff619e650a8a1b18ae288233bc047204633b481b41c7838e011c03986790cee32c233cc1c7008e37243e08c7500e619e481b84eb0b8e0d6c1b08251009e05241ce816d20b119e60238a6d1141071e02384670d0a19e44cf86a90d5629342328f831c4601340e3886310ce20241aa8f9e90cf19e43428467087628547858a211622280a431c43b1126219c44d88630c722dea4cfc679008e10ec34287c11f523d720f3ce3103ce001233cc0470cb229dc7c18461024e) (q (ReplayFast.packedGroup 6 0x1d2c2858790903706441b08121024e08045bd80050c32206a5bdc74d053e0a12298cc330a6119e635b88bb1446096c0d98e2d05a60d64231c3db07ba3472169c4631481082e35a86b71446071c331867916f606f40da8f0718b60b5c169820b10220d843e287c3010a3d2450689b712fa272c5f68daf1251082e1aa880f0415316e10381290b8a1f0c40883590476018c02d848b08712dee41486b711762dec7838c89186720441ac4b7b8d6e096c4088b7a8cf3071c33185d50d6e288c5108a15186606f40da8f070cf23f8c1b18b9c90371d2c4104679840e04842e1804f09e6316c1ed83c9103619e262dc35910421d3411d4c338d6e288c45d8c33037e3c1c298814d1912013c1e484f306c2219c2e181271e4e2082298c35f06b204841ed83c91fd2013c154874b0a621e42619c6b71176288c12a825b03660a5c7168b7b07b60f7445080070e9613543c8850d19a1305e12d83e518c221d2603c6b70eea2f5645d86de86570cac4014bc786c20a14093800497772b640de8a5e96f722ec1ac4b1f89b210e436e851b20bd2bf67058237032e135c36f82810ec129f6783856a94f717342e4812109a2013a531c5d50fe128ee0948a6d1ad60d6c2e98f07029a13b43014a338ad637a42b14967947601724afc1c70cc525761978f7892b32e344d348158e8a36223c2c4d70e861b723abc3c516f519de2b1856b015216d22ffc009025229b4051820b0bda06f440b45af837a198a29ccd6b1e0d12ae12d8f0688c7135402e42af89aa001a14bc04d1d45090660b8f7c8417174c2768e07040f0d6c1af827b0475080612d83ae838f003c3dd9075001d01ce00381270ba500ce31a89f6801f01cc3dc820b00e61ab4103800f038e13dc019846b08d21b1433b83a90ba617d452f800d001610ec34282010256018402f905f055e0904801819b04c2066450382970f66273a14bca0714121942100c1c700e6082c4af8a5e80e7003c01981c70baa10ec03987c3102901ce00780330752071c27b8207041617d40398d4908d612bc8218d9280e7003c01983a9038e13dc23482070416174c52f8fe71a9201cc1c99005024e0a5c36485ff0a3e001c14a8200852f003c01983a9038e13dc23482070416174c0938a5f07263f9c6a48073100a1dd44ac420b801e00cc1038e9281ff269c1bd8960806703fc3dc81c708c6003c14b8033040e03fc2fa84350ba613dc33b86ad0d76002c095805f055e00340308a5f0cb2417c12082610336400a07fca23038e118c52f8297006603fc5198a4f04a2298a07fca230f8a0a5c019845300e6071c2ea8207001e118c2fa84350ba63a7c005812b02ba1f0c1f484ab0d9e16bc02f806114be003432c82410ebe20843ff8fa704c202c410580ff17da26544d3897d125225841d98bd48957289c22985af001610ec35b8825007e056405880ff178d127601f9082891335440274463852e00cc21a800f040e071c27b8f9688673f644ca4297852e1ee40e380730eae297c79d8073038e1d5c52f8d6b0b8a0a5c2198757095612740e38a5f0726081c27b807314c60d6428f82270f0910ce3ab81c714be0a5c244800f040e13dc039903108c614e421985d3024e0e4c531895998b60d6214bc00f040e071c27b82970d7240c42e98141009e259c1c987cf1989226e7038168852f122432c800f040e071c27b80730eae297c2fa8393198a20e414b8959093a12ac63085ff11361e162298ba10f09256681884630a72401421985ff0ba6147c09380068eaf071c27b80730eae013c0908e009137256428f47859a3a049c10180588eaf003c0e384f71d45122632c800f040e071c27b86b52062118c21985d30282049c0278489072633143c1877518b61e12244c00f038e13dc35a9031040e3e5a023cc030ce611cc4da400f801e1ee40234467836e0b72023c207038e119c3ab85ef0be210ec3428489008e002c21a85d30256018482f8ff68913071c23385ef00e610ec3428afd1fed119e00781c70eae17bc783820709ee175403986b908b214e4023846718c23ee46b585c5024e1ef47e2895d09121ec41138b1e891317fc244851f07391d5e00781c70d6617bc21d86851f82003c35986bf149a081c2e981c709ee1d5c2f78f070baa01cc5198a4f04fa40143a1877704a2001c0ae8a7d144a3354619400f838e17bc27b807308761a1444d800f0d8e11440238a7b1e9d003e00781c7113617bc5dd8c070e8228ca5ddc073038e13dc44d85ef1e0e10ec34280471c021714802903494f73c1c53d90049137071c2f7845908ce3fec03980471e0e13dc2ea8e010252171480288a104560d641b18a21173a28521ecc63f0ce1003e0e385ef00e610ec34283d9001e1b1c228804715fa3d3a449c1db20d5003e1ec81c70bde3c1c2ad82070baa01cc21d868508be116402384671ff631844498d6b0252003c44d8bf31fb62c545dd4c6192b2401262dc2271f952fce017802b0b0929ee2e28e0087b3071c2f783d9207e3c1c2ea843b0d0a29ec5f98c5b086a40fc8028ca097e7071c2f783d900e610ec3428047206a2bf6783822f15f929ee0e385ef07b240fc783820700e610ec3428bf3086a11442e986cd18b60a945278a7b04a2413a5f9c1c71e0e13dc03980471e3e0d6c1ac81291b790f660e385ef0baa01cc22c804708ce3fec1ec8afd1f72) (ReplayFast.packedGroup 6 0x71c4fb8ec9142a2e2468fcebb13952e2650a89f7134e25f45108a031d7e18542b5867718c228bc04486c3125223ac734420594460754510903f14060f6c1ee8f910e9608144e58353142a1bc43f18a7d9f4a1fc21a9c4d7213229f4521420594460f6c1ee8f910f22285451183db07ba3e445108a031d7e29b42e685c905a604841a98357099e013c30a81b105ee2d2c10282d8950f1bc4518c7e312c203fc6cb479189ae3f123bbcebb14291b36149894283ab288c0ea88250f8627747bf89cb0a7e34cc4ca8a0d140618dc3e2897d05720bec7428a148ca7289c312ca0d0c6e27744e5853f132a0ae448388ef117e347c2848e9085f71c2482741d5932a28345018637144640fc51087e70f8627740ea87c512fa0ae45a289ca83ab265451181d5141a280c51088290f862774312821b17de1f144be829f0c0a18dc34286cd142a1bc432986c312860744149867112c20bec1b184211c8a0c2449488df0ae1194e4ee89b71fb60ae45068a030c6e40fc51087e708e61eac2a48a15120e22fc5c486530e7a29e42bd46cd944620a43a6829f00aa420c6318ea91fbd086e31b821a8c4b18945108a0303aa288c1e983d11f222fbc8359099142a1bc41e7897d141a18dc342894303a20a4c4b08a311f221b342998a23105242643a58bef0a3e1ddc15784cf0f221cbc543825d05ee40cc02e46259442280c0ea8a2307a60f447c88bef20d6426450a86f1132a1f9c81f86c30c4a298c82946258c4a34d284ccc630f09425e51a897c9ee3059c82941d593ee265451089a706d61f9c81f81d51dea272a238c7e71de907564ca8a21134e0dac5018b3303a9086e34288210e661f14572866f12fa26dc0e886c3128507564fb89a7132a280c506890711de22fc5118685142a42643e189dd043618143e2897d116e250c36189b71fb611cc58c8d3f0ca615ec654854b03aa29e44208f7108e14056373901484371d044ca8a21134e0dac3f3882120d60ec43e28c630dbe25f410d9096a133288c50a877d132a28844d3836b0fce207c10d87c512fa0ecc84bc2b9069542562ea9024a1271f0c51149fd944620a41e8829f210610842128ca501e615aa4d8c9fd136114e62e1853893fb27f44e18b6513a92d067d780071681422e3e18a26a107288c3e18de10ad6159c25785b50d9a060c83dc339084d41ae2f8906aa0f30f6c658805aa0d7173408d90599a6a414e2e6823d0ad5345668a86190a6d3b86025804d1fbd34563a088211dc21e1468a504fa09e297c59e426989b209a2827c0490e823bcc1288b3e9277012449d4ea39d46013a826c3d30c362082727c5b309711d9e0538e4e82a71cec3b38153146d410e527889ca073023400a50378bde201c4018391033613e427790359b0615aa80bc637202d408652285f514b6201a80bca91002a192a804c5672012158a426c84d1111403e47d8566a01323ec7c145119d3602b428886dca00b08bc71650018be63c6c4024ff78b52158a7f7c5f310053f9e41c88069fcb1c5c02082951de61b8c28b876098db04846368ee29fb3133c268848c9fab20247f980a514893f2e1d88e0c9f8f02b425c4edd9dba23fa7e2c8bd1d613d8e0ed8f629f8308dc0cb41458286051416d4fbb8b52386a7dbc293128d3eb63858f269f5307040c98f189f3f0a4c5064f998242174428a8eb299ef05bc67b4eb39d660d6a7c6cb4513b93e2e13d835a8eef1ddc14f82a51f22013c267851e9eff17bc5868c2710062b3c5ef813f1efd2a4e0cc8a92920b001c4824c3b98c61d1465c420f865a06dc10749018bde158a036ccb11d9222843868c6309b23c1c61d406780da019c4808473092d3e266db89949da71c347694f61871a419a7aec7851eba00127a9c00d1ea53d763a290549e9f06ac11682609e9b136445e4f49931e268655789a09e4f134c7054f238296013a763ca3b1d8e000a78ccee309a61b8a786c4d90f0a20540394ee98242174a771cf8d009d3b4e1c682a3045e06dc1304ecb9f22049c6b583549d9332c47b088a09d73382c61784d31e3d3ace1e283c71f213ac67838f3c9d473c1c49d80ab1f153a7e7038de89ceb1c2c269853508b617b427e4e718b8a0d7a718c19b101137a61ad8359024208bc0274dc994be3cf26dec4d309f936be1278e509b2715ac2d488fa9b1301347a64d6189a63f5a6acc0a30ad535266a481bd14be21d26a8c3f30cd9352612d870f036a066c26987a09a23297c4044c89865a322266ac4d9163e38bc650c5d302823232517c5a9145d32260dd8d610cc531862c38a27145e237a62dc6570e22380a619c0a505c12dee320866c94fb05042e948a9862a0bc2440c8a91ef2220249dc0ab14f9195632a800e90372e244ee4787927625f2298c38714910d5678385cc848304841d7420b8416288c0e386630a6206d412083db07ba0d5433cd03914d90d561698d1c8483071c3318531036a06f410586b5144619e4703838504821e0c27e8355101e17321aace07099e06d4094812706aa1e1a120ca2310360d8412084e90ba1206e094812706aa0b4c3c3c7c50d6e07b468e874d00b60a1426887871ab119e610383590252048411d82d3009e016c26884390f86122a298c1c70cc6082c35b8a23117619e40df8531103620a4100812110220d8240dc1bf001222ec40d83db07920d4c23182a91f76)))) (q (q (ReplayFast.packedGroup 6 0x1fac50686370bde297c69989cb1d0a1a140078a1b132a269c00a8a550bde34cc2ea8a231406194c4b04015858a08345118c7d0029054671787510b9900561068a23058a424c506800f143627744ca89a712c20d941598a030eaa1d4c7c881510e6618dc48388bf0d0a005471785cd024a22840c687c512fa236c1d986c71a96354200ac9dd132a269c4b083650566280c48388ef0baa17bc4e58a270f8a25f446d83b30d8e00521fbc3b31a110b164d38a03001e265450d8a21207e39ba106ca0d1406003c3648a1b14461a141068a150dd20fdc24388270f8a33ac3e18821211625f469989cb13ba0ec460d8e250baa25843128a91058a2d22243ca0d05c340fc5108a03143628543748735132a1fac3b68287090e17542e6875d1eb631540cc832d06c60b8411e83d302ba107a243ca1b142a40fc2434a7d812640e21fbca23001e26543428a1b041a269c5b289f7140628543748a0d0e6a1fac48388ef117e29f42e681090ed61db429287c30f8a27744be8b8b057211d41a683f7175929f6511800f14362654364820d134e29545018a15141a1fac31b85ef14be29f469989cb1d0b0e840db8d951cd325f43e18d0185723e325b2c9a716a30ecc83e4a7d940625843da8a230d0a003c50d8995041a269c52a85d50bde194e3e2897d11b60ecc3e1865294ab280c50a86e9144240fc719420d944607e45bf820c8d8f0304177420d944608342e484d303f217345218e2f001e1b2460d84b5148a1ff408f88a10d8e04f40d682de8d8f288c0fc86e7134e26543e2897d14aa272c5068a03120e23bc342896111b61f0c4ee8a2706ca0ae469986370d8e29f47c246c79a662d2404686c6896b3bc425a8f908d8f34cc3634a7d8a9e0b3200acd33002908360fc8a5f0e2e33fc2ea89a7144629544e58d3314062654007890711de2d9468084d911421f143e1807712fa08344ee8a2712c20d9400acb49012629f400a8b8494fb34cc5a846c79692024c80b420d9446295436386c90f8608320fcca03001e286c51086f9132a1f9c81f86c70d92288c0fc85cd0b92134c71989a71cd225847428a7d13953a1679f832d20b23a8c1e9815d008d39a6501800f1436288437c8f8883f3280c0078a1b14421be44ca87e703f1396e39281b30cc516be52f87fb0b5d2ade2b5893b15562adc4044e4f837636ca722c5ef20a53896413832d15a91356030800b09aa04ac2e94e178f8a288a6c9c8750b9a096c09f804e9a3f134c2e44ca19b26158a63ec80d1db92dfe4138c1c841b3b745118a5f0be617d43fd87ff036e071c67f8b7f00c202b470b88c300b20b7c16c809b041a393a5bfc1b71d520f640018fa696cb306c52f85f520ba2f9a532c1b71b2929562f785cd20b238bc2e4811b09a6291477849fd80c2017c3af48c98ea631f22d9c5b31e491df6717829709b238bc6508f528eeb1dcc78383550ad61724269875a8ee706e467944638e3a118c82944b5a0aa03c402d44638e3a343c2e684b5094a118a38ec5f11e0e323482b8cf288c7046c64688c91b7a3bc21ecc4d711790eae52b8251075504160b0816b02090d4e196905086571be472d420b89a629920fcd03f14c5011e150841e801f288c00786b5141a26dc02381f90c0a185c10589dd1fb60f620fcca23001e011c195871d03f2118c19587410e0e1dca0fcc00f0d6a26dc5068a230f86277423987c512fa1adc4a18353142a18fc0fc471d94460cac3be87750e3a38943b9ca551e1a1b7c7c882371a991c763be8a2306561e147124047801e1ad44db8a0d1446011c30b89dd08e6186c30c86b71286203c11c8a150c7e1f143b943d996ca272a023c995001e1adc4a18a0d1446011c1f49084808f265400786b5136e1adc4a18a0d0caa288c342871d0f86277423983d90f8a25f40e889a3134e23647c8904d0e661d0402343d98e9620843e289fd12fa28540e883d88e3b1c747f18a2113962654511882916fd268e4d18a0c980f20947bf48d98e9a0f44410471d941a288c00786550e3a285431f86b5136e1adc4a187c313ba1f14239877383f225f238ec6b50e821c1c4fe866310421f0c68f8c068417288c30b832b0d6a1adc32a88d904161c743948f0711aa15ac05385b486571c64195446384161c6c3b98ba108c62082712c77d041535361ee8a3b00b10cae412832a9a2b1c74394812106a908e63a087071dc2345436f90551c4a3534433823891b3185c3a087070dbe015433b88d89a6b057409d8fae9a3f06f47838676971313b42e949fd8e821c1c4fe4a018b9a15ac0b3823c93fb3f740eac6df1bb2198a007ca2303aa003c10dc8251e22081652f87211bf1003e0ea8a03144628841028bef07b6086c50a800f10520a7c68f8539210627f41c28a011ebd27f6511820517de003c14f8829140628840ea821b142a0f6c68f8539210625844fe85310e5e13e4277856b0ac6388c00d80f501f2109a4feca2303aa08145f783db001e280c510821b142a347c29c86f10fc6071c4fe83631b2d003e51181d5040a2fbc10d8a1507b6185c4ee8a211406185468f87c51712003c27c872f1c0e2c4268fcd1f13ed2a2651e896084372054631812114b901b65f7874d07b601b429c8a88840b07545018a0d1446081441483c90f86086c4ee4205944607543e28a21141a280c10287c317da28ec10d877d0eea) (ReplayFast.packedGroup 6 0x20c44cc85d5165d2d5653a82da81bf175406f8cd49257350c4954a0f940e34144d0cb551375263e4c789a1141d33564cc8b2f9f462cbc5124c7d9aca26a225ac39518fa180a1cac4fb0729037e3de80df0f7e12d206fc01501be0a9c19d894b18fb05340a384289297318c301839589e61e5206fc7bd002a037c2ea8395188e0cf44a54c478fc216b44a5c4071382245663e8956880f100480d8fd3129620fc48a4401a03626121cac0df002a1efc01f8395067a406c20343958f7e0a5c3f085b1072a180c84c8c9d09da1d142e984011a6a311c07e4395830605340a58423085203f47d5829f0729037e00a87bf052e0cc43de87e11d26037c2d6803d08e2318c30190991ea614d4329c48d097511c61cc8dd081bf161c3de8331052e175401f85b11ef2012c38584ed21321e8413e86e30ba610040048d351ca205a407e8363011228447d189cf01be27bc4d786370ca5037e5a4898708e2277a00ac01501be16cc5ec85ef0fb6159c2e68563027a071c522909098fb274c5ae89208b6700543dc85b298cb17cc52f819b04ba20122d9c0df002a16cc62dc6bb20061f3c56a45af8b5e2b5666283f5033516ce00a87bd002a1a142d986c50d82284462a8a1e8b6716cc8014625937634145d945b3802a1a1456a85b30d8a189462a8a1095ab005456a80de98ab281c50b89e11376273c74a89fa95ab121c50f47759b7a38c22d9c01501be16cc3ba851d13e7121c416833115a916ce00a80df1db64232243c82b15ce297c79541459e52201a06fc0150f72284400a87b9002a121c35d814501bd121e2438a25028a16cc4cc8a07143e1be44bccdb712c924d650386f91f6d17ae13f81f0803b007411480410bd51f5627d87308d972594233c9cf13c207565ae892c828b00543dc801503aa16cc35c87bd028a1a143ba86bb143e289450c89f312f2304449a43e3837a3bec33141d5802a1ee400a86cb0d8a07542d9868507c61ef45048a1f137627845d68ae487c7005419a86c50b660f8c5268fff038e172422a87310ac23bea1f1c0150d8a1ef419a85b312763154233889d035a3cb43ea85630bda3c1c79f8e0320e241241f183aa88cf356405184671e0d315646184d509151b2e00a87b90d952dfe017805d1f8d1b2e0ea80150b661b2c2d3868516fe1c9c0e3893b145e158c2f68f071b560cc479f87cf05b20954210842902c206125d6c73514312dfe2d986cb002a2dfc0e3845b0e6209743eb8e0296ff16cc31280150d96169c51785630ad200f42f68f0701461f5c5bf82d91c0609442888b1f0dc612e426b848c96ff09740d88b1f11391dd63df801483ab121c0ea80150eea1ae42d9903c83ab00543de87750b66051600a87bf0d761ae401f86550fae1f5466a8d8918b6198c0da87a109ae134c0ea804f00be016c0a2809f023e3874549c0d5010d07563b081d4888b11144dd47758eea005452ac7b914491dce7d18773140d1dd600a877511d71ee44cc4775802a1dd440dc7b9140d1dd600a85b31f461ee43b9c7e7143e273c75589fa8b6700543dc8a11002a1ee435f86c10d661a142d9475f91d629aa3a8c0a9066e16ac6cd471d97ea1eaa36bca9305b11b1e0c8802c8ca724e44e98a5912e518963de80148b671ef44f089bb0f7e11cc59844b59ffa3e8c17c44878f720052231c2b91d1110ce2f78c1a831b14fc0c643f58e463fba122c30d12c106363e29096802b003c00a818d048a0fd435e902a8803172463285d287eb250c007818d14461a1450a8a0d14361f14200431b817a22a2170cf9b14190916007818d1436005412286bd136e283450a87350d0a424c40d42459286005451183e9134e08364ca87c5134507e615987b71f19063600a8655132a2834511818d07d2269c0fc907f128507e638786630ee606bc52f87a109a6364a0c6c0150caa288c0fc8e2f148617342e484d3031a1d547c88125023608320c6c00f031a1b3c51181f90b92134c2e68a431c5e288400a8655096a195c64684630236047c4e589f7181e1784162418d944607e42e484d30b9a290c717818d002a195412287551f22046c3b9804e848b134c25a8c8d0db2046c08f8f9111420f4411941f9831a005432a800f144609140fc86cf0f86265451087530eaa3e441e9894305c2175474e82970efa33f424685b303024094197880d084d0b867838cf30332096c12a81bd12c22a5c184831b083e06044944245831a005432a800f04161c740fc86cf2126091438e820b0baa3a74301877d029a052c24685b31dee0b168128a20848b135c7cb41f9802a19542ea818d14423224812418d802a195451181f90ea61d547c8818d1c5e17342e481250236134c106c8a1009e06cc67941f9934e288400a8655132a288c0fc87751fc606347178a430b9a17242698e330dce12d20c6c0150caa07e43ba8fe3031a28820fcd087144506362ea8432802b28340078a230d0a1b2400a818d05c2280c0c68a15132a1fac00a8a0d0c6e288c41387c519d61f0c4be8d331a02272a0c6c01514462dfc0fc40159446003c00a86851436265436489a713ee280c50a86e90fd608344fe8733141a18dc47788bf031a17342e49059021208f428b8d3313961d7c1318a910eda1dac0cc8245058a25846d98e68858b1b5c1db83f519f632ba0c6ca23001e005450d89950d92269c52a8a03142a)) (q (ReplayFast.packedGroup 6 0x2f762c78bdc882310446f1498b87de262a46cc82911b1350e21a8de499bb097c6fd4c538c1e2d7c51180c320f9261619c8e7892c7351422546298c520ff2447c70f0cbd132e4b1898501be289c00a8a0d139627dc4ee8961134e288c3db82b306ca33746a18c53111e18dc2658a0298a71edc6294d4392c2347e3e288da965f05d43148b2e986f183c5ebc1750c61074e0e9866e911f1b4c1b282b313961edc2db843109971c3c61b443194360d9415989cb0f6e2774506890711de22fc5148a0308620234166443186ca0acc3db853f059a2f5c0d481a1207210c437d90168863213c447883d08ea10c428484ca930b037c4ca80df139627dc4c2896092c7037c4b18d1f05f6288a68fc0df19ba2652601c73f03ae300a66eccdd01be25843db8a0d142a18fc3f582b31f19337606f89ca92c7037c4ca80df1fc6272c4b189f6962f1c1c3c24963930a258c2f08cdc930b341c51040df8f7a037a17ccd1f033503b6387865d1a86197a06fc7b905f203b406f80151f7a26146328941002a037c17c898518ca3b7407687b9162e0cdc6238a5f0ffe1fec16d82d90136093c0d8904298cb1c3c6a4865e962f1ee449680df05f2278476d87bf13522c5c4cc49858f72037c17c8edb01da00548018985003a31943878d6498cb1ee4076801501be0be476d9003130a00747de8940803b0074387865d0cbe11740dc8a5f1b25007619f85ad0f7e00ec5ca8edb188e17cc2fa8a5f0ffe1fec7f28f4f0a22007426083a90dc50be63de87bf05f117165088a19143e37ac4dd42f98f72319406f82f9105a03b400a85c51c09311e2d685c91d36311a2e2ca11133226a450f89811ade171234fca110d3e1a3c4a34d6f866e22dc6b389468b8b284450c863f139e278450385c50f661a1c374864b18aa2e2c21d85ad007635ba702c7b917ea401c4f089cf142228644b2863f18e71edc5a24c658f7a1efc06f82f90f7220b44f08b37933224b44d48b17930626024cec7b31691261e0de865e88c71ecc2314985939e26644b287b712a324b44b2899d13510be63df80df1836037c00a85f30bea0be45558aee9283287c4e78a0713c228444fd8e9713750be606f85f301da1ee417c8c6503363f244f98a11133225042e2ca070d0e1a7a17cc7b90f7a21e407bd00705f103b63dc80df002a20ac4a8894d0f7e1c244158805184e297c1288a4f18e61ef412b8c77091a1e343a2825b1fda26145ca85ad03de1f8425e80ed01ee1b8c0cb85c5010e00624c2c82b184e121c3de85d50d9525463df80df090e20ac3dc801512a22c5c639894d0f7a21e45048bf5200e2cdc4c28b45130d31ce2f985f514be2b3c402825714a92cde43c8b9500a125463de895094ab1e5463b853692a3037c2438bf50f722c0c41580151332340c4a68b03090e20ac58b85f514be2b3c402825704b629543c68c770ec60a04108830912a12c5e4158c1a94ab21e4028495190f225444b689691292244c1b28b1692a321e44a88b3714aa266c68d8916966f254c535891094ab282452a8365162e247252ace83124a1fac5a24951937a39444a8494d87ea1c6457740df8f7a037a487c4cf0376086410a829b03e1037e3dc8a250f7227843df80de915326f47d08c729103152c59b44cf836a381206fc01501be253452a83310f72243c26783ef1422266467889fb139e287c4c085e11b7a22a44968e850efa243c83787f106c61b9c16d82d90cba026c0de81b508ba2202742c2b9139e27ec2f08fbd121623d44628a111f8626ec306860f0d1a11cc03c48a9857202f46b3894703a222a2267c01501be253452a83310f72133c23887290c0639a627b865c881f103c10b4e519a36246a52aca550f7226643dc8e2593f6273c68389649ba316b47624dbd93f6409c5a64db39062372c15384a90f2934862d68cd295f312d42e485cd20622be432e8cd90e521e4c63482830ec5335641882a7067612d42e485cd15f230ac5f084290cba04fc3944c7d8e0e197432f90311a41262e4c58313122125364a68a54933b0d9466a494d929a271483487af1e9125363dc8999002a25343df80df18fa26746d5c3351acd31f63dc8c7d139d366e383865d0cbe40c40de81b50f41362604d82da929b1ee44e789fb207625326b2c65d0cbe40c40dc81af0f4135460dd8e5480f314fc3d58b490af21904321807914f22104339873b146d350e8188d0984fa37643714c7d8f5e31f24a6c5e1129924864908d65122d33863f387aa99ab0acc58b4c47875212dc21b851309192436486898093070ecc4c1498b86160c3c48b49838572338206fc7b901bd255e18c82cc91af24b42f0883e81bf289406f87731331101e3448b0e81bf037c4fd44018bc2260a1d6c25b009d037e5128d0119aa037c26783ad06120cec19e840113f227bc4c5895711ae24e2200c7bd080228942f08406875b0eb45234b1d8dce1e2a1d6c7bd002a037c26785cd0b920eb4507cd0114490eb641887e10b0e283c62385ad054e30ac57c8429084e04fc0b383ad1596096c1084a0f9f46283c58e89509a0317844e74b1d9f4627344c2890f1639133e418801506621ef43f085cd0b92340467d8f3f09a613bc27484ce9a0316c467e82db1e7e134c2778535099f133c3c5879504ee1d8a67ec083027a02ba67dc2db01ea08f40b38422965f0fcc2ba40df81be) (q (ReplayFast.packedGroup 6 0x9ce29f8a67115e24a44db832f0d6a0f8c32e871b12b905fe83e8a0d1406272c0bf8827183a28543f5846282ff280c31b8d331396132c510414581be051451141638376133c0c6414581be01444b08a0d028a18dc31f8a03142a058c3878d4918ca19543314163934e27dc4ca89cb055a28820a2c0df134e01444b08163144205140bf87c514362654506897d04e61a1400a8655116e250c35e89b7192616bc1708a150e1e1dd2139c99512fa27746328a151346250c0fc8a0d03760ccc267818d007626dc34682e0831b086410a827303e105fe06f805112c226540b18a2113ba06343f58a1502620be430287c5134e26540bf87739346250a0bfc9a7132a25f40bf833303f3260c494417f92fa269c4ca817f130624a40528a4503f2297c3ff906685f31f1406f89cb13ba01444b08995144e058c51089f7141a3a1c4db818d0fd628540988d33134e14fc4be8a671252268c4a182f90c32186c5f788130ee6239404d80a5148a415413488a091cb0ccc7ea83a30336336c2698c43010a17423b9c5c114be1fec83942f9939614fc5338929066614fc533892902fe02240528a45169217540fcc2f9101105fe76e82db0ffe05fa0c6c0df13962654699818d13b905fe17c82da828b20945738a5f028a2cf20b1c0df139626544d38d6913ed037e67481f900a2256c74a87b9144a01440fc895b080205fc3dc863f0c6e058c06f898c82c71ee474a863f0ee6037e06f860511d22b1c31083310d72133c50c8d6711ca326c63386231e7e05bc0b1841e82ff01440fc895b080205fc3dc86370f4a1e64503883106621acc3f0858713f61784495836316a905fe3dc86370662037c4e389c30e0e2c5c359865d0c46366c22e816f1e7e05fa4adc4010f7226643df87b913c2173c3dc8a2518821ebc3f3853f0f7228d44c0492b8f5e178483745cf96023b6c4f944cb8fce2d1a200c7b912c907e602881f909962714508895b0f3210042e7898e899723ac0fc863f0c6e01443dc89650996281c62d8c651431132e4e789a913f60ab4512440190463b7456a8a08855b1e643cf836b1de907e667488eb0f7e1ee44f081f90f7214720fcc051188207e43dc89650802132c19a80df0c42316c0dd84cf03e2084415682d88997014406f8c4103f21ee450f84cb18aa1a344dd44cb82da2cda200c7b901be181420084cb02da1472490c92314ce25d20fcc7b903f2121c4b241f98f7e28943d781f90f5e33845dc44cb944a1ebc74b8bb883f30ae40fc44019f4210044ef892b12fd10067d087af12422ee429f8a6703f325a463a8aae80a301444ca8a0d1396132c0fc86370c7e280c50a8401168a1884568870f160636e482f8d2f1ac12d1650189f7057e0fa451085e1204910c63aa8829053e1c1c5b682388803014450681f90c7e285431b8a031396132c5118bef168a27dc2008a2083f301444ca89cb03f2288c15989dd0862209c63987eb183a2852218c2b30f6e28843f38f8c83f301444fb89cb132a132c5118d0717de288421881f90fd628545a2c70f1d52297c83b41f980a207e44e5443180a2272c4fb89dd132a269c26585b71446341c5108b450c0a37c451381f90fd6347c21841f983f226525a2c2b30f6e2d143f582fb142931e6503870f1431254608f814e913f023c3f04051899632fc67487b900a23a544cc87b9057e389451240ed90620cec1538c790c4605bc44f40518f7226643dc82bf0f3201444e7863f0c6e3adc4a8816d140e1aec0768a189d6f273c4fd840114493a565808edb141110063cc879f057e100203ac79300ea1e3265fccbf19d31ee45084cbf9d2a1ee44f087b91332310429f87b70f720acc6748edb197d33a66748a249d570cf42d68d9899c314fc6704ea3925a299c4c04e918006001c7484e9591d6132c62087b70c0a0afc3dc80511d2a05b44f08e9793f63a1c4dd416d8b5a00ec3628cb50c4605b40b18b7c9d2b1edc4a8c2bf12a13a4600288aa929b20ac359894c9d0b13d40564bb98fde2ee4557899a99d31f9c15987b1168915262a487aa997f401c3d54a91897e3adc26044cb81be272c3db8995141a16cc15f8a910c6e18fc5018a1509962b443f783e90e1e223c74280510cba11740dc8a5f1fad2b464fb8a210bc20dc43cf87b70fe92a4606f8a271396265454884ca8bc714d456840938f6e024c2f18554952327dc4ee853f141a241c45f8d0714423a443b28a2307d228a45018a9118a71edc65f81a910a233a40498554952314fc477890718a6142474a8a3683531bf40d48a909d2b1cec511866f0f8a075c4be4e9193ee341c5108b031435132e06f8995057e132a742ca2101da280a2a1c7b70a8504de3db813699f700ec67d40f1824a03c255bc5af156d378e2f78de29d070e6477c4e638d1e398a73cc3331ee916fe2a085be8a8b0adc2a24b099f022c22597c2ef018603047c945438632150a09bcab1026d01a60348b2e9ca31eec7d84e058f6a405a1c4c3891f3108e658b823898db31b40274dfb82523b1a67dc5a91dc932661978cfa96ff1edc5a448c980322dfa078c8c901e1045664c8114994317bc6504de58fc63c3a6f1d04b1201370e0268f02984b0f146124cbf8f6632fa368c04d0da136962b090908b7f1f942df4d6f8b2e370a2a2c5451b491d9e2f887669877012461d4d658eaa41e2107c2a1041d) (ReplayFast.packedGroup 6 0x6dc13e889d0252132c78c83511b72188c82f852309a6381a265c7310faa2a121a8c1291e7a28ec2e9835109a63c8c16d427d89b209f439887d509f238bc59184c1992e188a13ec4d917222c7c13e8d2f1d2511061c88edd0882115e3e982d8888311040e0825d07ca3cea220c1b7087b297c56c871518d903863dc80e088630ec4179440d8e36308a1fac04b00921cb21f4c1b51f810386028801101c20fd435987bf085e0fa400681b5151a012c547838f02423b8c1ad823107d6018426e840c87d310bc1f483fc885f01240de8a8c87fb381c0278121040d0fa638d865d09d60fa21fac0e100221efc180c14505a3284450f8a191302398c4a340e180a2004407087bf05a21acc58b84630e0e205432f81b5037a0fd474f8e07009e0c041f5852300b2027c6fd43f589a60fa622b84f710c50b460088051028a07ec74f83b1051627ec4d48a1f125a361c4a3428b866e045a0fdc71109a609f482f8b911a5e13342e981292111051635d8daa822f381c70482db037a029402740e38d72312a070cad507220fa405c87bf01c21fec2f985f514be2eec0b48e09025238b43ee8ab9044e3a9c33240e187222b6455587230e4a04847718ab918be08c453783ea81731c3c5dd801d8cc6071c32f40118f72278467480110f7227ea008c2d10f723104028801d002202e481d80e101c605144b240e380a2007400880b9144903862c4853f0e761ce45128965118a23d4485837b0bc2024c71c8d0b08762ec45c28cf9033228dc33086b90d7626ec4a38441087a3bf205cc94d07d2287c1f4894d0e66192439a8bad18f202e436e86df206208bc11b8a6081731c3c1f486b9111e197422e8c171e363442033c3b905160ff2010c65d087638e2008c2d10f7225943dc89fb07ea004434787b9128e31041fa80110d1a1d943dc801d00422ec42c486850f6e14fc17189bb0b5a019c21d8c0d0aae1754044854e80cf00ec6af84c10a1a2c2c056402198820fd4008868d0d1e1ee45d8853f0b12351c48580e1125900463dc89fb034631043db83f50f72007402883490b6e16245588543002211cc45785e900ce19cc306855e80231924010853f0b12351c3db8ab10126068c05c863b01c623f418b828f039a177c08b801114a2155a0d1c47516f50046424884f0022068c0fd41178c9210bc22584cb11120adc6d4804481c718ec0e68508817314fc2c48d470f6e2ac40498649056233e405c85df022e155c0468947121610c205cc53f0b12351c3db8ab10aa2342c2178d450995008629f85891a8e1edc5588091063205f45ae8d6f16a6038c2ef80b9085e008457d8946804300840e680008a8731043db858915621ee42a18473115e2b942f480670ce61834320855f94f22ec22a1c7bf003a31041fa87b900a2150c1a489810a7e16246a387b71562024c32485b7056233e42af85d50bbe045c2ab80891376153e19f803b02da16b42e680850205045e618853f085e153c22580011106030403f886d022d157e61885098a7e16246a387b7156219242a88d0b085e14222a1c589125a024418c817d1b9a2ec2010c021109a112a070c17d0b1214fc4c580bd1afe15e412580e10c1e19a401082f310920ee442d4509907a220c4b144cb8c9200040e68c310c7510be23a842f0cd90fd63dc89650f7227ec62087b9003a05141fa8a24828b178471c843b028a287c231c6b31a4905163f78144886307340e88cf90ce637bc1dc83f287eb253450f43e990460f8e66283f51e3500763dc89650f72281c00e82d18f7226a20bcc1790c61081634381a8803b1ee400e89e0826f1b1401d85ad1522311a00ec7b91422291c1f18c410f720074102848f118a242c4a38317051e069c29f86870b12351c696813718a607ec0488e42803b31041f187b9003a081674c89ba82ff1efc4b5401d98820f8c0bf87b9040a123c0f9853f0d0e16246a3887905a20fa400e890b0a8624b21f4c6370a7e1a1c2c48d47175a19b4236868705a21b1424781f30c6e242c50c85430dd224b45e6803b0b5a39ea1f1c17f077b1ee450f401d8d8a05b400e431b85161db217ad00110050816200817f10f21ee41028a24855b0f74156427384e604a452e42ad824e157c02f861b1a9a136403942738eaa08d46b284d90dc908164fd89cf1352281c50f85e106f62e620bfc05102fe20ac1028df682ff1ee44b287b9144a1ee443c89a9140e05fc5d887a306f60c2c4e78fbd13f617844f08b7f121623d47da8a7d059505fe4e78d9f13f5054e26b8ee9213105167dc8b8c81bf3ee44e789fb144a313c5a640798c6e28d2028c0df1446051406f8a2700a225844ee907d132a05fc1f48a0d02a618fc50a82731436190c3d38a211fc6272c29f89f711de241c45f82ad0c0a183c2d982f912861a3c0e8831b125201e417a8579077a0cbc26743bd917e241c4ca83bd07e601dc3be88a080f3183c30685e10fce15cc03c431b83a20c6a17cc32d1acd0ab64778907117e190c320853f0aee030441e8d0c84e720a43a08b17209a10c47c84153a0fa272c4fb899502fe0fa451085e10fce3f8c29f8a0d11de241c45f85510876155404482731436389c3fa837306ea1b9c37f83630cba21447ac8685128614240a98a8284e726544e582b9141a09cc30285b30cc219740dd81bd0e36250c79f895d03a20b6c49483091655)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240236bc5ef206e201c5298dc70ad51ab65bc856a8037378400d44d58ba617240a084d48cf313cc056466f99ba1e3a336ca811c4518ee094863b14d919a633f878e8cab012c64340dfa076037a31dcb891741062e1d78dfa82e31eec03240d381a6062c0b846038b9a0484555865d1012117478d45f58d8a0cfc73b45cf8a2612da120cbc706b20d8412b82408b67381c524872c8b5f134427e455f97fe259c229805c8aaf0aa4126825706b1150e70085cc8a47023c4b244b393c2260425989648a1302f45d544c1939e27844c08d81125912d65368231044e29ec02d44b39a3624b2243c039043111ae231865d09de013a231c66104ba1972220ca11128e35d44b2443d83e2085a207c1e1042d0ebe7c5835e867b13cc13bc7950f1609dc15442f58bea2b3a13ec1c5031907ee394865c83ab12fc25e84f10159070635d833502c501963de806482db174c75785cc82a717d452f8aab18d504de12f83ae81db13e423540e3a0420bd2032c7b913c200463dc813700220cc4028838505b60224071806516063e8c07689c513e241a42c48b4881db273c4fd813700220cc4028838505b602240328831184a2c1c0718b031f461624076816d06be33f4755815282db32446d740ed8b120cc41c282db01122c0c7d180ed02a72cec5028153137103b6198838505b62c1c7558cfd06be03b46d741538c6e1a2436b41378f7204da076cb0310620a9c360833b01da12d40a98f3d0b9a0134024870d070e049c40a8795085233d429b8ecf030904de62489fb0a7e019407180111606162451285e1140e2594312883f1d5624b2032c7b901c6004403285cf139e27ec2c4833100a20e1416d80891f462cec00880650b9e2892032c7b901c604dc0328feb13f6273c5128fb91c4d01964fd89cf002201444168e6d0baa038c29f858912ca2504032833d1fc101964168e6d0d5a297c12c80650716094c716825d084210a41e383c501ae37741ce85ad172a1f847e88e510966259a09bc7b901c6004476d89fb139e28942f0858912ca3bbc4a081d502da3a7409b40e38f72273c0088b0100a2038c198838505b6289404488b113f5038e3dc801101c601440e081fb14222ec413e8eab12ca0ac44a3892d061a2f1213eca19128e2e1c4dd41fb802220c43598b01054e0cec0768cd51a422be20e0c6b316022c5c23187070876205432f81c118fa22ec20684531e3e38b413e840f1c723a440fd88aa881f24140fd88a284fb3a0445281fb878e3ae20e0c8310d660a9c6d98cd90f29038e3dc89cf00222c040718fb9207636f451240e38f72273c508801100a207ec78f8de901c61efc1d889651302251c1588a6881c7014400887bf160209f40fd8f1f1bd20f1c1e281f113f62604071839d0c0a070213ec237035e103c13e8afc8383135c0e0440f8e223c9a13ecc8d1e3e3b420e0c5c90ba6048430140e386761aec4748d5d125a038c01d840e81c30744347866e80231ee400889e080e706ec7e440118f72273c00881c1090e01cc070827c86a3313c51241c18f7201cc070835103820384039805100220e447968a07087a2b643738a111352287c4a38bad184110f600485f514be06c40b441c180e603840e08351939e09f64fd8a07144a3aec50c41c180a200441c88073038204a4716820718be093c22b880483830144008839100e6038413e89cf087a04840b481c104ba2b6440285d5140e1ecc4fd85890fa60d4221ec20706be01340248daf113509f602883911f9206dc52f83fd040e2b6427c84ef024e17242608abe80e70144008827d07ca1ee403943e5846e150c7c78743000a049c1af8fad1c0d0d465ad88d080e7004413e848701c201443df854306a201cc094855f07ca01842a78557013e11043e9843d0fae40141ad82a912963b52220c5430abe0184094854f0aae027c0448fa11f46382402684d3193a388c39985d5169216ba039c35100a2004413e85430f7e121c0708fa3113a13642208b2300c2175414b807303820aa42918a8f1c0e327427b87331186122c35f894b0fa6234404485090b5f27144e1896d1c7624da284cb490b1227c44f789731c7624e21a8c051002209f42a187bf090e03847d183351da61424094855f00c2153c1a88fa10aae3f2470480890e16134c56f85d51692273a2afc12907d6000c33c835b19ba1e121a8c12900c2153c2ab82d71c5a148c1a845578252021c64a8dfa8a9f026c06480868a130144008827d0a861efc44e8d050a11150e3a282351f1d142626c801104fa01442208061164601cc30285231c0e13dc461846d091605b47d085748883001c1f5909900963a7a13ec7b904f910f60948e0705aa134c0438c950ba50f966d781c104b638b21c7c391087a401479d805b00b238da13ec0e100a2004413e823707ca2bf40cb838f0f7e07bc13f828115ad0e3e0288fc9071a0e3c66e8a57158e3cf21f2c0510022038413e83e513f63e8c11b81ad03621efc7d48ee30dce1f542778a8b158e172c0938d9d185e0d8c5128d010ff10f9611b800907223834796835f024229140b483e51f5109f602880110f7e1104284854305b20b7c19b8cfd06be0d6c117823507d609f403080591daa1d8404f820b8416013a2a1ce07071a134c13e889d0252132c2e98db920bd14260288509038236bc12e825b07ca0d62284c051066a) (ReplayFast.packedGroup 6 0x35c21ecc013006a38bc3dc85cd024a22842e484d30236013c11687c100c21f0c33b805f0b6a34d40b38ef11042295c779825904ba20ec20f836f06720bda01bc013006e290c3a983d91e0d00de00980370f7226dc50d89f70a561f04506868d1f221f0c4ee8fdb08e617a42f88f070c83323475445e9806a16d43dc89b7187a414a01bc7c10f72280c50d85b5132a00d400a8013006e127451085d50fce1be481f87f08b6b00d4009854b8f723ac4139879106d609561568f90849b01842a485f11e0e17b46318cff0a6e1e3c126825704aa293c5c0805889ab33fc03184d709aa017437080a31bb23e722a4ce2f0b921734269811b18c63bc224ece2f1ffe414a23dc1bd19e50dbe1b785cc88df046c522880d1de10dae2f7871716ad0d762728494806f17bc7228e2f1ffe11846c9888e806b00d430c87c10f722fbc01b8a1b001e252a01bc7b9136e1f04506861713ba3f6c30281fb0f7226dc4fb852b0f822834346801317de09cc4ca861713ba11cc01a82391442241c45f8fdb0c0a153424a80370876258433b85d516e100de3f382b305de14ac23d85e70bca1a34239849506e636dc42986f9110e00da177c6410a9108e64138cc6806b1ee430b8fdb0c0a1f044db8a0d13ba00d40fdc79b163100d63dc80130c3200d43a087c1001e2fbc0368995180e28841ae86170c3607ec33b901504d20bbc407823885df293423286e109e20bba0fdc00f141a11bc4db89dd08e626544fb8fdb09160dac0fd446f936e1a44344894314060a743838cd90f1d0dae21d899512c2269c1b589b7001e4054812846f092907ee461901503f511be4d385210c561e3c7a38287128634ac1ff435d8be23c1c2f685c118c614dc181c6e1049a1e3a0fdcf5d03f6016a177c2710f1d07ee451856a806b1ee430b8fdb0f8218642458013136e2fbc4fb8a0d13ba286c139875508e61a342958995092e125421d81fb0f8a2ff40f9803500aa19da01ac97d0572269c1d98a21120e22fc4b08ffb08f6236c2f285e706e6214442582ef017a00d20fdc5ef118e24044618d830b6a134c04e80a700b6291483641c388e602f460c846f0bd21e943d4854b0e7219c453583bb0049004e3e187b9142a1f04506863f136e0d744ee8fcf001e004c41487c512fa02140e181fb1e0e17b41528a5504ba394c52c894283f717242e686771b4a13ac2b3892b0b69070e1ae87b90f8225cc7e78013010a28844b090950f720d743e089731f9e004c0428995105223640078a210b9219ec8318be10a162c746db40858f7220a446c83c910421d2c76540138f821ee44b98fcf001e0c0c00980851e0e10bc2ea813b976e2882042c35d0f7217242e68677116236942758a4d17c2418c2b380610a1623a42da40138f720c0c4b98a21212a1ee4181899512c20acc4b98ffb134e28841b587c11f9e003c4fb8907117e0d742a685c90b9a40942f285e7038607ec6d284eb17c2418c2b380610a1616d406c80850256013c394807704861e3c42982a310b2250c0098d2b059902163dc87c112e60c0c4ca835d0b9a28847fd81c31f9e003c0fd8da50ace16d42e489a7023e04ec80587c5010a38cc24e86e717fd0c0e3dc87c112e63f3c0078a21142a21e42ea8f0706062f4c2178a028607269c50a8303144121e63dc89a70f8225cc7e7800f142a28843f1835d0b921734090887903f619dc3788a8892e70d743e087b9086620943e18fce92c70a8c0db8218822b3c1c2ea842f0229256e1848be2929b00fc07e467b86ba17343dc867701f33dc44148c070b9a20843a58d3520a615ac2b1811b11f603e433d48e9885e249c02782a9023e1e3c32d8c0e90f329348118a770e521fde0d9865e8d5b2aac027880904b6197a2bdc8270865102e14c887886bb186420585ed0a6e3c1c2ea88e9180e1ee43e0861b001e3e4450a8a210e9a252c14c835d0fc6269c3c7899506d61b9c3fb435d8c321d341ed835c881715ec4748c070c36186430b87c10f72003c7c88a21132a252c4d3840b03f636947c184610a6e1ab437387290cb604fc71982df1ff5102e50689b714061854344840b0ced1ab63a6880f0f1515ee30b86050f821ee42bd87b911d21f0400786ac83f715ac2b185b5014e07ea2bdca150af6280a4a5c74d10520a7c03a457b936e283434489dd08e618fc48388bf1fb635c469f857b0ce21cf440cca7920f91ab640c880f11d2186466c878b0e361ca409086ad0c3204840a485d1075e213426e49418546086412e878e927300141188fe906b124ae79f8c98924f0ccc6b3467b884619ec2134905901e3e0247ec82719d523a63dc87c10c2e3f3a472c12502d9234650d8a0316262882130c693140507fe150841f03fe0982458c5c900c6017c5f090529157028c43148a587b614e2451ce2b0ac522765e98a20913706045e148839d6a288243cc5370f1d1bc650a8a030de22882337ca15146228821aecf070bda170c11382990a6e19bc1ae486d86ee211a431c817071a093c1af4743943a1d0c4d240d5801604a46a680d514da157404340d387ba049c06947858f0a3872282c50503a9213630c861b000d212639a8db48f2318643a987908fab000c00380188f0b061c0a181470acd1df631b8a588eeb1a54525476186aa3c1c8074745813a15a23a1c92712f627d413789928e5b0cd47b0470d94a6)) (q (ReplayFast.packedGroup 6 0x13a0a1c56b0ac616a45198dc700b6050c1b7834508462ff21b7c6bd1e6508ae40e87c5101e00d43aa86170f82091c2b58d8309ca3a6c26984d90026158c2d4822b0c3618643dc840b06de072c050829b194a013c212825f1d510dbe2b185a90ad623ec519805b0092132c82a4247806a1ee41398bee8457185c01a80130f7224042d48037047207e63e281cb932a269c4be81f913b900de40780e2806b004c3dc80370396286c01a843b08be116c3e08a03141228a41238a4b144100d63e287b9143628543e08a0d0e6a00dc01a80150026072c5178929132a27dc4be836f144208ac7f5903f145209bc6ad8e630eda269c0e48943050e2c5419685d504221734500856b05ae30ac20f436f8f72004c51789290bde15ec69d89a713062772123cda50bde0dca115c93b0f82005423584631e0e17220e5c0370f723d6c3dc8037132a28543f58961006a17bc2e6857b0212269c1b28b65205d06ce289843702d9063e19c8c84817f3fdc1b74037806a004c3dc822b006e117c2ff87c112761f1405f85c9142a072c50d40bf8026117c78385ed037a0e340f583750366205c49c80070aba232201bc22b006a1ee48228a1b140600dc21d80bf14421f045148a4a817f004c22d87b913ee17bc2bd8fbb14ee269c49487c50aca1f0c4be808913ba237c1c440378f7228545018a1b0dd227dc48388ef117e08ac15f8349006a004c1ec903f14421f045148a0d0e6a1db43b58cef162a17542f386270c56173469d810913ba00dc0d18d5b048e09944298caf0706063c42280bf07e2056a1ecc7b9002628bc49489f70bde15ec69d88c70f8a269c4ee8c61011219ea1bac3db16210a5625a8da6845700d400987b9052a117c1ba85d50bde24ca06ac0130b3616a400480d48367018c009845f12ce118c0d9822b0d7a0bda14ac03500261ee450a8a1b1406258431c86e90f6a0a5451087c114522c542ea85cd14da04845e78a3286eb1734536812114650a563dc8a0312c21ed450a8a1b0dd218e400985ef0b9a328421d87c10ced07ae1ee81271ad500de3f187f2806b004c3dc803508be285450d81eb006e0a5478387c508c625f435e86a31286398c50642958026117c49d87b9142a286c2b58d830f821f140e5c46b141a25f435e8e63128500de3dc81eb006a00dc2f78f5a806f1ee4009845f0c3215ac6c181cb0016137401b8f5a8397004c30c8905039507ae3dc861713ba27dc5f78013006a117c30d83db06ea3184517893b052a24a40c2856b01121f144be8389134e0e140f58358871305f424f43758f722fbc1ed85390f722fbc50d8a15002600d422f8d0f0ad616a447d83af06c624145108ffb18ad0a562e185ed1e0e004c43188ab071a0ebc2ae861b0c32213400288c883d709c440784248397117c2b58d0f0b5223ec2e88a3307b201241fa84dd15a6198c00686bd037d00de3918414806b004c3dc8a1517de286c5018639006a00dc21d81cb1e0e17bc51087271496071c3ba8a2912861d640f181b7052a07ac34141cb806e33b4009845b08a210ec01a87b9142a280c5f786170c0a3eec7c188df125219c44ca8da51c7e126c2578373144217a481f8a2113ba27dc50d890711de22fc3ac86830f8a078c4be8943017a0c5453381cb110234321b9ce310aca1caa01bc7b9140628541c48035002628bc3dc8617142a280c50d86e917de098c4fb8907117e15ac3e08a29141a1cd436489951b063a6c272840b03e633bc3b68037144240fc719837506e6210a364c7b9142a286c50687351452356449d8a030dd22fbc1ed80370e4e1dac29086c906c20d642e384fd1c0d1b261138231009e16bc450467b82fa25f424fc3131b9900d63dc8a151406286c37489610f6a00d42ea85ef110507ae24f8212806b00d421d87b9140625843da8a1514361ba431c81eb0cef28a432541eb8f72285401a843b0026114422d8ced1f0619c47ad87b917de1d6450a89950fd63e0c08489610026378c47e849b095e269c3418365205e07ac1d9897c8ce3280c30d86191c460484450804f12723c6c12d8a2103ce17a65148b0e806b1ee45018a15006a0e262ea85ef113900d63dc8a0312c21ed401a8f5b0f72265415980131bc6231c47e85a90112269c494836512ad00d63dc8a15006a1ee45018a210ce21ee45018bef07b617a41c480128ce31ee45438a2087130e2451945e982520d6c1b18b32806b004c40780348b6b381c49c40358bde40dc4018807006a097c39545659c62066c78044e5886e323a270c4e509c218ba24ec4810871105647e8c131011102e364803d09750f66025845b14650bee04e824d8b52159208dc4150836387201bc80f206d00d622d84ef19421742009c013006e1d043e080350b6a005408d8707162e336436f865f0f1e09c46ec411b8f72004c01a803705f628843a085b50f82005408d8549049a425208dc7b9002600d401b82fb14421d042da89950f82005408d85d50be23c1c2f68c6307b213547df43d988163e4208dc013006a16d424e40378f7216d44ca87c1006a0054009803707b2046c2f88f070bde3234510865f033206f40dc896112861f1454b830d12f9046e71785c90b9a134c08d8125009e32343fb88a087b31ee42da899507b217542f78a210fce23421ecc7c10f7228345018037136e00d40098e2f0f863ffc4ee83d90e66) (q (ReplayFast.packedGroup 6 0x6c46c87b90026072c60384630287258451086f1173e269a09dc01b0285015637880f080371ee400980150396186430d801b00061d340a88ced00aa028c0f28f0702760a6411488290f1904ee3dc8013002a006c30c861b000605443a68ced00aa04ec0f2c45b1f06388c71f811f009e0a641f88cac81d317546e0405582a2005430c861b0036000c3a687b90026072c02a85f11e0e170c2b0829903ca20a41e8878d19ba1094210808701d2329209dc8a50baa117c603813a83cf094c3c741e580aa0054603801b0c32186c00188a51ffa17543dc896112b228820e5c6a9001d015600a86190c36006c001801302a2116c7c1811f009e0a6402a8ced0e9a38fc25484af101e1e4a0a8c01b002a004c0a886b5039635640518f07045204920e5c7b90036054400a86190c36000c60381cb0baa229416241cb802a004c35a874d0016002402a856b0142360c39484dd0cca013429a8f45037d054600d8617002605446ac80a3145e170c04387c51929054600a86190c36006c001874d00261ee40a885f11e0e0a640e587c110520f44007878d19ba10941a28ca48397005430c861b0036000c0a888a50baa301c3dc813a82a3005430c861b0036000c3a6800b0f7201540a887c110520a7c0078c5109ba40d20a8c6190036186c00180550f72185c009801b05f607e202ac00b002a301c00981291c460f6c1ad84dd0a6a13bc433865480371ee45f7801300aa116c228845f0036186c30c8015180e1ee402d85b51b4a05442ea8f070362406409d41518c32186c009845b08a2016c2da8da519da117c00a8c070f723e0c7dd87c5189a377c71f8c0f15e60b6c25481ad10ce0d1a02ac05501a104960de866481a31ee45f74055803624ec00a801300aa1ca47c34055803624ec30d8013145e06143dc8015180e01542ea8f070532229409d882907a20e5c2124055803624ec30d8013145e061400a856b00aa20a414f83d1084e0b542124055803615ac0098a2f0c2e1ee463080890f8a00de4fb89dd134e25f401ac3891251006e3dc8bef0026006c228845f0f72005430b874d00b600dc2f88f070b86158414c822500aa034401a87c110520f44119800f0f1a1b9c078c96114063e7c4a1403599b600d40e540d187b6080a02ac3df03ca0a1201bc0150e9a006c676801308b6117c60387b9006e1f04414829f07a2003c3c9878d09521cbc2988e3e806f006c009845100b6005422f87b9180e3fec8168f830f7200543a6801308be10ec30d8619180e0f6c49c812104620d8c100824103ce076c64f8944806b16a447681011bce00ec1a0401b8f722fbc30c8015002600d435a8ed915a6198420684630b521b9c783856b11f6174426e800d037e0a7401b882907a2006a01bc0150f72301c3374035802a00d43dc85d5180e370201ac015180e004c3dc8563146615ac2d48dc7027a08fc1ed835a802b00d400987b900aa117c22d832b006e1f0411580a302a20f6400a822d01e20d540308125071a17342a780870baa156c0688505048e00f21aac003114e1d4c26a8f0681e3004c02a845f08b60cac1158035006e0544078822d87e21cc20a8c0090bde05441aa422b8f72004c02a845f006e1f04195845b08a200d411583f5207e0fdc20582ad00b20e343e2822d03620bdc7298e570e8626545018a211cde269a205c055065600dc1fb87b9006a08ac7c843f7806a004c228845b07ea08ac22f805f04e61d5402d90550e62097c12e8c0f05be15842e643f580261ee42f7857b1c62066c7dd8a451bae02ac3e2838385be0b6c0d68346806f0cac009805508b600d430b86190c3600dc05180030eaa1f141c18f09192a021c2e3811f009e32e41f8c25f04ba2e021c1cf070b8208a465c43558146004c2f782391c62066c784818912a22912195c7b900aa10ec009845f07060caa078c0f11d520d521ecc27306e50e0e1ec83830026015422d80350bde173408f8a4501e10f66009805508be10ec3dc83d906571f0419543d9806a18641c1861b000609cc00987b90bde08e478487c513ee25844ca892912fa0fdc4d3422b8f2208aa1c1c7b90026015422f87c108760e0c195ca1b1406288437c832a871b1b6c1aa43838026015401b845b08a200d42f784330b9a11bc01b85ef0af6173402a801308b600d43dc8383009204843b387610b3607e21c1c04f06d604aa01bc7b9006a015421d801308be11443e080370c3618645f7875500b64154373832ba07e286c50189e3141900de3dc8617006a015411c803703f217bc009803508a21f0430d86190c2e16a43b38a451006071c409850520aa0062123d03f036e2e041b18ea1144108a666e8f0080ab015411487c10bde3c1c2ea87b9048e0054231903f14362654501832b1441091e2f780350f7209cc12343738f220ab400143458b521d12123c79104a908ae03084d71d4908a602a803500261ee45218e2f0b92173426982291f7624ec6ac8d3b009e08ac123905300b21f040d8822d0f8a0bdc72981ca848f1ee40938f908457017c139812a845301540a1c0bf002501563dc8143006a2fbc3aa80548287091c30b803500261f040a18fbb127635642b58d8309b2134c74d84e5009e11ec01a80130f72102c5f7805b0452224a0a1c7b917de1f04123856b1b0600d426984d900261ee440787c5103a08ac0a180a10c82) (ReplayFast.packedGroup 6 0x22fc29f8a2914061ba407c860f0c1a33bc3b68093118103e65148a0d0036286a079c39101a903c613a878d05ea306a077ce9b1ed9035614a837514bd034635e81530c0502fe3a68825104100663dc8bef003209cc30b801300ab1f0402840378e1e257c44740198026015401b83d10c32185c00987c100a200647d9874d10520a7c0078c510f1a3c7c298899f1d65006641383d10716006440340378f72185c00987c100a203443e08037001e004c05f8a1513ee269c4e58a210fc6367c4b080d501d33aec50140d58c361864206842f0b6a0ff2069c013139503463e086170c0a004c76140bf87b60064788408593ee1ddc510406d94ce24a202ac7c100c900de3dc8617002600dc3e08a1b141a01441ed80550d0a28a4346868f136e250c40781bb0cbe19841f1845d0b6501563e086170026272c50689dd143628545138605003500de0098617144e1f0450a8a1b12c2269c4e587b7006e3794514861700260144510880f07c500de50d8a0d0026272c302861713ba006e29f857508ea11dc48388bf16be20646ad401994be170c53f401593e2270480689ae8027005400d874100261ee40e5806d0be23c1c6318019105202fa00cc06d1e0e005400d87410be2318c67f8f4d00aa301c01b8019010a01641d586df1bb22e02042c013002a006c3a087b9039601b478385f118c6021402a8f90803300dc009801500361d043dc81cb00da3c1c2f88c63010a33fc7a680551cea301c156837300321f5401785610aba12f201bc06d002a006c2ea80370f72301c2a582c4810b14cc26b830280db015401b87b9002a006c3a08a430a923e4202ac013002a006c73a80550be2021202ac037002a006c3a087c511b209cc02f80131cea1ee471785cd047a01547dd90530ace01b408f813f0706016a02ac0370b9a042400d80150f8a23641398c070f72265451089a712fa1f9c1d980d2806f1ee400980150396006c01b805517dd02fe152878c80ab005441480131cea1d0414f83d1017e1e4c2f88de10ad612a42b340378f722fbc00d801500aa006c13980370f72004c00a81cb1cea1d0440787c5017e02ac49d856709522fe43e08bfc80db318c0278299195900de00d801501a200dc02acf070b8230ea01bc01500261ee40e5801b1cea1d0440780bf0ece005400d8741002639d43dc81cb101e02fc3e28c07006e0e9c02a845108be186c0c4834300da1f0402d8f5d0dce03c45fc829d03b612b410b40bf98c6013c14c878c80ab1ee400a801b00aa3c1c2e08c3b17dd015601b86170f7201540fc408598c603ba036c11f089901567fb8012806f1ee400a806d003500ce21280f30841006e00a8c0700261ee40e5801b00aa00dc46c88290066117c228845b010a3cfc07c85c90ba617c478382a515ee035469a81e9084900ce00d8015006e20a446c80550f72004c0e5893b145e1f0c46f80bf0baa3c1c2f682a5072e2bdc0748b4107a61094210817302ba0cb42e9803d036612ec290803281d30e5c1e481eb1bba109205fc01b002a00dc414801300aa28bc3e1893b11b21ee40e585c90b9a30ac05f80fb14021d1c0748f3f091103a629a84ef1fb21e5425d82a7007902fe0098a2f002a20a446c83c9070a049c5708f5510421094157803d0e961dec329403780aa00dc2f88f070bda004c05f84510ac200643dc8015180e117c81f81cb022a288200cc0130f72381c3e2881710c607ac16d81b7036204a40c38347003200ac6f340bf806e3c1c2f880550f72004c00a81cb017e1ca409240bf8f72005460380e9006f015400d87b9002600540e585c90b9a3eec05f80371b4a159c25887c11b4a2f84030801308b6117c00a87b90f8a03fc1a382db11a6377a07fcbe100c6018407f811f201606b460740ff809e04ac0db82a30012387a01bc7b900aa004c7dd801b017e1f0c46f845b204629dc3e28e0703620b7c0448036817f1f1402a856b0112158c2c380131a763eec3dc803680ab006c3dc8013002a072c603805508be114422d80bf11b220a43e2808501f217242e985f11e0e0a9457b8faf1a6a03546388059084e3d5421283090f863cd412d82f7032e0ce40e4896113ba24a4723897c81f320a48318be10a662bdc3c582a50e5d02160428014817f004c02a845f0f720054603861480ab006c3dc8013002a072c603815100aa02fc07c85d51e0e118c7fe8ffb14421bc43f840f9802a03e42e640fb802a20a4009904d20a617c478385ed054a2bdc5a040bf8f72004c00a81cb02763c1c23180be81ab23945a040bf80aa005460387b9017d034e07f902e817f3fec816405582a2006c3dc8013002a072c069805510521f141e480d510421d2c05f85f11e0e0a941c381eb084a24e421080070faa061401780fb0979034e3dc80150026072c68a8ad280ab054400d87b9002600540e58143027617c43e287c301aa01543a580d31a3901563dc8013002a072c00d813b0f8a03540a185ed02a2301c101805481ab0054603801301aa079202ac3431e0e17c40e58d1d0a66015409b8f6480ab00f425d848500a904de29982a312821e3c253813704a639c428f41e58c7604a40f285d28287006c00a80130f72072c0a885a90402175460381428407049c1ee8e00840317242e68a6d024e0abc0f2800509ba00bc3ea853511e1079629985ce82a3005409d8f070baa)))) (q (q (ReplayFast.packedGroup 6 0x13a0f1c1e30536085a119c485045b14bc25d40eb990211745da40e781d61ac4073801a81d70ce407380eb05b508964148aa681d7089401d833901ce08ac07585a90b5a0e6c1168199046608f4153882915ee3b3c55d83d3159508f65068a1b14421d745014233801e1b0c118ca1b139627a45108a0313ee1be43f28e26845b039c19c82dc8457393c35e890e84530ce457a42258b5a288a10ac2230bae27aa105c1dd042e107c17f81f083bb018c02f829b042e2b2c20f40cb867200ec63784bf097a060c27880359e7e3dcc027402b8056035c0d681dd0429006e19c803b05b6359c57a82dd06a60e140d6801b042e0a9c14d8419082e2e5472580fd18de168c10580351aaa08943e680cb005611f47bd422580760ce416d801b042e105c07e829b1ace2bd41a9838505ba06b4153840308322e547258c6f041600d46aa85a30f8a035c0058229191e36fa01ac5a3019a1f340078a21207e239c111803484170ce416d803b0036085c20b80fd1c9610645ca829b054e0b740d6835315ea08946aa80c9041600aa112c4850d0607863a78fb280370ce416e81ad05b60e141a98af51ace00ec0fe801b1ba203f4637830503c21f040f1867d0d023dec112821b07da33d4213852f106612ec27c8cac83c30ce416e81ad0455006e19c82dd03fa06b416d835300760604202841b172a08b408185a3003608c403181e105021f34007861f104108c670b81f0803700ec19c835305ba06b40fe818105b6106c11681030b460e6467d8d67172a1f040f1867d0d0233d4628801b0a5e147c07f861c845b00ec075822d03c61a0467a852f097d08b618281f100c60a0462881d50b06123400580d684570ce416d8397070a06541cc8af50076374472580fd060a07c41408a570027004c4e542298672086c16d8397070a2bd46b3803b054e0a6c20c841700062e5472580fd18de14bc2c084bb003613e43d08fb2844b0ce401d802b0d8e310c20b8216843703240c08c42841712047bd420385120ed418e4201947a26a20fcc6a30cb907ae4dd8deb142107a650f8a230f761efc34f41e5943e2dc44dd41db866232aa0e5c6b90387169c76c410781560cdc2d58f05020d06ce4dd8981128e1eec3de8a1112ee27840d1c7a514b1065e154827104ea0d620c4c82b02b105b60cc816d14221a1435c86b31376287c1478189139e06443e5898106222e0a0c8c9e119763a1a0c4c6b9137606f40b689ed142230546fe818797ba27820b6cab700c905a6044855282bb15044f64153873620b44024151939e16544fd414382e20cd419f89ed13f625944968ce7139d004651189a902fa260405e856f062600442d38f511a6d04ee34681c282730b6c70480ab04ba013a09bccbb14cd04ae6468663037a06d43d084ed009d04963e38a2881ff003c51140f18d4a249a071c9cf088a281a06ac3131251021612c825f084901560c0907a801f1ee40074051951e05a2007c7c3001d00d650d8b931405004e0428a02801f004c007805480331cec078400f806a003c00c801300a209543a984d71482174c14b8121041501460718dc910223cea01ac01300aa014401a800f0032004c1e48fb3105220843a580d51f2103e64c280e9832207c206ac1270a8605b426885d281a7214c427884501d203041354051a0fa004c51387c1139600d44fb89dd134e283406a8a151442241c47788bf1fc6034c324863f0fc617843fa87f106fe3884028837d0dea0ee460181d70e7e214433a8891112a11cc296869d0c5e0c442b982f281e70c846b340518fc62e743f88c3706fa397201ac0130f8200d4028882707920e2c402853114be39b201ac7c5006901ae127823a806b1f040098051006a086c50d40358f82004c028897d134e003c00c80f3006a0c2446d831306222584494894307223fcc04d82d9036e06b452f82d2806b006400787c1002601443b280f309fe27744e5853f141a25f44d38a1513ee241c47788bf144e02fc731894300d625841c8803507221cd45c58c031862068c07c83f3026601dc15e8fa7165e32447e5406b942a28346f589b71cc6250c4fb80131396006400780f3134e241c47788bf00d503e639a80fb180632bc51b876b0dda2142035c4ff0eca006403580f9145101ae29f809305621edc39a806b01fd00d651481bb1b5a0b640448333006904560dd833305b103fe39a81a3165d03ce0798f9081ab11dc06a40fb851a1bbc3b6406b80d62ac429f80bf077228dc07d86ed199d03ee0358ab10eda1dac09c88c081f31af40a98a6d0b9a157c0908aaa81e7049c1ee85430be61732078c1d71c8103a642d883d0182092a06ac60d19bd034650d806f80de250a010ca1b04c226da007c7b9001e2fb200dc3a91d3603bc76684b6801f0064009856f00361f044fb80511396288413983db1f66003c06980d10041034e51080e914290346394871b0242150a05fc60f10f9006e009856f0f82014400c87c1017e006c4d3838b01a902fe3a6800f104a03c405f401b8ade1f04009805101a61f04009856f144e006413989f7141a286c50a80f312c203e400d868d0d1e26dc0688942803703cc4b08a0d04e6285439a890711de0d241f7856f04c6006c307860d00a621fc07d8943051e34ac731876f078218a207dca1501a20b844db401b84e6006c50a40f9941a286c39a890711de) (ReplayFast.packedGroup 6 0x2c605e85911745023e51182b1140e28943d6848f011e03343dd830b06f6284416682cb0c6e1a240448199034e251c3de86c113c22bb405881c90422159c1518f06819b0b8c02385ab140e123c4d480cd143e1eec6e58a110d2e2cc43de847313c1033651280470b56281c3da86f9019a158c21d89e319c503365128a070df21a4c15880470b561ed448588c5019a1eec5088637052606a44f18019088610ec4fd852b0ad20224166838110861dc206fc5ab0e8903362ea8a25140e1be43da87bb14221d7416087f8816327b465e8be8808f011c51140998df638f2023c48f01c6273c50387b502a227ec04c85510bae011a04cc9cf0a82011e0b889ec806b164c09d403397ba27b2016c54d0b5635dc49e402b8bb605e2014ce0f1395006e11189eb13f2175c4e6401399ba3cda003c04f1556308a002c03b0672078c00182a70652261467a8181000a012412e824f04b606e40ff8429020a05ac1e9882f0b5203f40588eed000e19fc2508940800f12ec3bc86df01bd001601d8003054e0ce4194898503be00140c0804f038a001c363848108a612ec0098055085205ac0a480fc80271dfc0fc40078672026410d40058096013429a81c508ba1ca433484ba80070ce401d8013019a001c35881e31d7a006c0278003054e0ca44c2800519ea060407e809b005a120436340058a6a08cc3a484f90f1d000e00285a90b5a00a4066801b009e004c003803b06721ac40f1802b0136086c00180eb1886121411980ef09f200cc10b8035070a065402386e11f65011e01d80070d620ce40f1802b0136086c00180050b5a00a42d481e0806b0ce46c4802a8067105c16d402b819a006c0278007067200ec3588ebd000a16b4019802b09022282019c44f114100ae003833900761ac475e80050b5a2284002803b000e1ac42d48bb501de1272014c0cd0036013c003833900761ac475e80f10452026c0148481089e12ea00dc0070d620852003c0cd000a168c2d485ad067200ec00d839b00661af425784a5000e00d4027809b01ea06dc107802b008e36542f5400786722bd41cd833901ea001c14d841f07a2288a003c09b005600a407a8d3301fe0e6c19c800701f2046c51140f9813600ac07a804d0736161c19c812d115a082420f808907360ce41048429104e0fb4624820701022d0c7ea40079eae082420f83cd157a001a019c01b0736033400285a30b5216b40098339007600cc150829b009e08a404d80f5005600a407c88ad03fa046c3e683cd060d046e41383d3084500ce00d833915ea03344c281b7009e06b419c803b042e006c1cd8005013603d436381dd006603e2078c39b09e613d4404401b867203c4044803b045600142d485ad00361b0c07f823081f3113c003847d0459006e0788089003503c600285a30b5216b42c389dd1fc6272c5108b3b13ed00ce0fe803303e1033e35e8926819b004c19c80a50306310a019c3cd113500be19c803b01f2085a016c3390076258c027833900760a9c29a8ecf0976113c016400580260ce401d8103019e063c04480a901360604019820b0236001411e802f01e208fc06640f1805e046c009818f030200ec19c810301521ac407881e3000e39f2066c0cd1c3212f40ea84f112c6013a017c01300760ce4081809b0416063c0c0811b000a08f401980a9011200bc240823f0482033636280cc8483004c0c7803b0672040c04d80a90066082c08d8181000a08f40178481047e05cc0448e190a4203343dc8cbb13c227ec4e785890c6508f62c2847f17e5046e10580131e9608f408d823d002600ec19c8103015208fe03280fe847b033c01d86b1090a12fc297804f042b06dc15089848237018c009818f03020ce401d82150d8a1efc5ca811b083a3cb421e42158066004c01d8339020602a404480cd93ee289c7f180cc841700cc01d820b196a146428786850d7a1b0c35886c5097210ec41a420b8026063c0c0820a800b06b47b180048417039c0b2c7c319c9039e30f800f0c4500ce073801300760ce4081809b0152033c0158029031e060423e8007064e0a6c23f848100660f4456585f50f9900ce009818f00760ce4081809b0152033c0158029030211f40038327053611fc240839b0066209c41687cc81cf00ec19c80130206026c05480cf005600a41cd80e7009e06dc7d340e7889e12f425c86c30a5e3a14279880881cb201427d85fc819f0ce4052818318dd032650d8a0d1ab62852009c0c900261b1484940c981ce032405485691f7613dc1a940c980261b1407f80b30191033606589ca8193289c06489f68197020410a8554819327a45d189dc8103150429f89d0805706b41cd8fa6802703240738339007600ac03080cf019a06044878e4b0026003473f401381ce0ce4015818118de02940448e4b019e0324066803b121e018470c816502d60204065818d097a06dc16b8437009e13cc27a835b1a1220245048ffd1f46004c3dc8981139e27ec4f085890a7e2d2451a89968057006c06480e7067200ec054809b014a03940158081019612f423e847f1aaa035c14d840e805700340d684cf15e2001401584831cf9032e040844f1e7e013c150820a8193039c19c803b0d62078c0648d55090a032c04d87c90f8e035a064c6b1067200ec75e80e7019205ac0c0805918de120405284bf097a13c4023cf3f008e)) (q (ReplayFast.packedGroup 6 0x7c11880bf13a2254c673891c817f05c42fd801f017e24440588954817f05c42fd801f13163e8404085d506921edc1588d5d153e247c47c88cb08ce227c2d88289124a082c4918d0b017e1fa43db8551088e15540498d4f14fa044c165886d10e10a263848741100a1e2c29a8f1a8463266c4b48d5d122d08b60b882710f7a02045ca87bb142e1ee44dd89e11632284210ac17104e21ef404087bf12da22a45ca87bb210105fe4b88949042a244a07ec7bd045a140411680fd02e217ec00f85d504621eec0bf4231972a1efc4898949163625ba0bfc0fd02e205fc4f28a0b13ae08c44d9417f942e05c4040822d01fa09c42ea817f16320a4a116c0fd04e205c43dd822d172a1ef480982890f7226ea149cb7313b50a263dc8191142108b63de80fd04e205c42fd801f0baa02047d08915045a24443dc8466850b4104597422d94ce08b213dc9ed0a82407a13cc3dd07b607f207ec17104e203f44e485d50f7a26ac4df89c11b1a26f207ecb950f7e1ef448d8fa112da03f44de427581021eaa138c7b904e109ce673892c84e305c469440e382e217ec1c58c05105a13ec7a083c913da05c42fd882d180a13ec1c58f41079227ec62480e302e217ec00f882d180a13ec1c58f410792339c4b240e382e217ec4168c0509f60e2c7a083c9125a31240b885fb105a1eec60284fb07163d041e483c314222e543de8a171976150400f817110d609c4071894f115e254a071c541180a0ac43db87ab0fd2038c63c4271905a18dc31f89b1153627645ee89b484c717c4032426186b614c40a0804e8143028402c425f9c5e29b402c40cb8102285c00a80cb2101097611b835e84ab117c1b7424b8cbe19740de8461009d08fe1e38358819b3b7c13d83c703f9016e3dd907480b3016402d405d865a32ac79f80cc80b7017402d81fc846702ac2b540e98d8216ac3df803901d2085a071c64913da175c2a0854d1376038c760422d907e254a028c32500a106c67838fba82db3c1c81a412f8d7a2b4a091c70f015b200c32e84f715dd014649089d480831ee40288667008202ac091804d188a02b409782d920ce097401e88050f9e3862097c667008202ac091804d015a37fc3eb8e1880a3199c02080ab0246028c028822d1e5a06c416c812f0fa62012097c6670e2e0b42091cc15009e095440440518cce01040558c4508a211f42b18c1500a20b64833825d007a20143e784bc80a3114433383351bfe12f43ee8be705a10106622801f05b60b7c69b85670ad237fc60a85f908a2370c0d887dd045a1414030812f1525007e1c88233105a208c41580410012002c12f8667003e092c02880a30f7a0b6c6e983251bfe1f743ef804d0ad222ac23281230a0a01ce03183ea80a308cc1278823105a05b43df87bd00a2098a00fc25f0cce093c020800b001208cc4158823105a05b41c8807304c200f43de823f075e0d6c13888750e1e1efc3e787d107d619740308505003d08fe11983910082020c11f427187220d7c1038049009a094c2fe8ad884c727444e98cbb1f4226f42eb80f484c30104119839101462e0416d81bd0fbe30542b3425f8466208c671424f8082002c0048233104620b40b8824114da388c6ac838f19d9092e020800907222ae404186d11ba50106119882302da010409cc7bf015f05c43de89e100a332ec0408fa11d4501060288ad904660e440208aab0e4602ac09c8dad0fbe196c2b64041815e014456c824b008208cc56c882b049e1cac12ac4f90ac5093e52280ab0acd0106119882b105a01040b683910fbe1f6c2d382d9027200e40c98daf0e2a08ec13c8216849708cc0288ad9072238341af81670fa60b6c09c8df309f2091e3e88900815f014456c8233072201343e9813880a308cc0b683910ff609046ed8051182a093c22b405180a2064c12780af029608fe3e982da815f02bc02782db1ba613dc3ee865c84670e44403823f046609062f78170847f0e44402880709f608ac004823d17ce013c62f80831b8508f60248dd484670e44402880709f608ac6ed8253182a013c028814b0326374a0b6c391066e2f8c16c82db02e2029404d81e9049e013c0b6880509f6201a116c05d00b601640fc416d8f7a05b20f4c391045905b641189fb066e0e445f1817113da273c2eb82db011227847de816d00e62674503416d905a208c4d489fb10560e4419b82db013602945f1817105b207a44a38a4515b2376c2fe84f71b5e1974350816c846314ac756422d9e423832115c391100a201c54d8aab0e4a050454781b5040d08a64d68919135635fc4b542238f5a3dba10dc70f1a4508562a0883e842317bc1b58f3c841f181c533420b8e321edc71a855084131b0455141ff8c0e22ba0fecf9103f31ee41ce41f1834e07d20f1c719167907862d5803b172a0cfc3c2806100be38643c48ecf01d303a410c41df834a19320eec0ab0e0507161cd87191cc106a627b82df151e15842fe4195811202a42aa89ce830f27b40c389fa82f316640bc418f9206003c48541798a5635e20a8c4f70c01046e4c089990572046a09dcb751259046e68189a9130227843af892c8233329c51241059a0a003c04040f986be0d640b38d9c810303e404089bc81fb299c07cc081185103d648e89d316ea266a078c119205103be78d835a81d726a44b28981166a2662066d067009d) (q (ReplayFast.packedGroup 6 0x123425e41a98f721eec22041898052005480382710e3903b63dc8cdd01da14f4254800d0fc208f429141538f7a1ee44158803100a17540ac8189009a0e542f985f709e602040d4815304ee0cd43f085870052004450389a1139d06a641587bd0f7232ec3df85d502b206a420987e10b0e281c4e784c11d5618920e2c94d0b6106a60a68277002a0e920c4c82b100620140a6804f0336095c41587b914aa05a42fe85a70a461f820b4c7bb10563dfc03241598e321acc41580ac82570e446d6835f010604f40f440a589f6337413040378e1e1b5401b81a8805331243db81c512c204ac7f18d3300522aac54780a4805307147f18c490f6e2584014839b1b1e0a6a052c1c518921edc4b08fe30052392451140298256071462487b712c23f8c699818900520e8c5558158805331243db81c512c202940c487651a663f8c14c8029134e04ac4fb88ef117e365416f82d912860c24191828f1252407467e817d02d226546c383ff04060edc1b38369195e18d20b4c22b159a20e2052c1890eca07146998fe318921edc4b08299025602945558169041f06a43314169989207144be89a70f6e25847f18391132a066c1b181891a6604ac3b282990052029455589f70cc610ec22e89b702f224a40b488cd128505a662481c513ee16540c487651a663f8c3db8961053200a409581691ca905663b2829913d227dc33181a902b2066c41c845d17da1f044db86071d0e2832052c1c5189225f40c487651a663f8c3db8961053227a409589f70f360e8c052829d1252407410789dd0f862a3c7f3429d866630ca14cc00f10722b52052c1c51892269c0c48943051e1edc4b0812b1fc6012c4be89f7014a24a41a38e09132a0ecc18e40a58746029416f412b85361f0414d87c5189207143db89611a6606ec4a18189141a1a3c0958799150625f2095c1c5053606240958a150e6a1f04506412b838a3f8c14d8c49053226543db89611a6606ec4a1812b104e269c3e287c113450a6e0e28a228533071451181c518923f8c69982990e1e28543db89610376250c0c487990f821f14506897d0e6a038214cc1c518921e643db89611a6606ec0de8fe30456062414c87651072250c14d8ad90282013c27684f70cba1a1414e8a150f821f14506897d0e6a2a0a14ec80d0db90a6e0e281890eca3f8c62487b712c234cc11582991072204455c4299989207146998fe30f6e25841158827144507160e28c490f66206a072c0e5100d08c6416839b126208c45f342978f3229620e2c1c518921edc20041c5838a1ef414b4155814a0552003c6b90526001c1d1827a852f1eec0c4876518921efc14b812b0f720c0214bc065003e20b441189fb142206444dd80110a3906260c48295877a286a0c4c18918921ecc106c81b140506260c48c490f5e28840e2c7b919e106260c48c490f6e2584359882b0e32200c40281c51cd22a820e2c7191056201440186b3038a0e4c78d80150679071638c882b0d66304c57741898e32071435981890cb9071638c8295038a2ea450641c58cce0a5c0dd8943038a269c51188250456083214ac719038a0a5c0de8659052a288a14bc719052e06240ac882514450a5e38c8662852b2cfc59e8825033613dc2798665037609da0d4c1a9101104ae115870f11fe2a6c0ac814d02550a4e3928986851305e40be85b90c6509ee19b8f4284e71c1c66b4271866a0b6a118c33108e108b611681711e36136c43a8517002a2f52116c6e31a1222ec78d801510e9085651289fb187227b2105c65d0cbe342445d8d430a2e1b7a047c1c90c79001e35c800680e701840394047811e011a0f2c01b0fe105fe36f85170dc5059e053814d0acd04ee147869503e9040e78d882b0bee37da077c5ab066e02a408140eb935205f42cb8cbb0c6101064fd80111376284402089cf00ca064203cc5d713d901064f080111376284450f868d13f614ac2d58041142211cc2c78c3c808327ec4f0890100650046362804112ca01e44e787bd0f7e169c44f882b105a03ac3dd801100761e1403080e30a0a158a008c079139e169c36287bb0082259444f882d0f7e26043de89e113f624b42c88011027503ae020896500f2273c3df89810d8a169c44f882d0f7a278419f892d017a03ac09d89011a6e116c47d8d1b076203ba09dc9fb13c204de05889ec80f315340a1854d02e215343de8105008225944fd89ed1976175c0b389a9105a2e5423340418d8a0cd43de89e100821eec5ca87bf0fc224b44c085870b4e0414032813680831ef44158079139e1eec3df85a7142201043ff8ac3033501e63de854d00f205c465d40798f7a27844fd85890a9a20b44d4801f13321eec03289ed0bae04ec2a6806519821ef450889e10a7e00ec3df81c1130201e450341678a9a0fbc3dd80650f7a27840bf8167172a20ac45c85ad00761b147e88b7d00163a3c030848d03a905fe4f689fb0bae153413d41678f7a3ef203cc7b300f100563de8014817f09cc4f6401582e217ec00a8823003e175404080bf203d03f61af835902ce0faa071c6791c3102fe0b885fb002a208c4e781710baa00542fd882b104602044fd8cbb13c216242bb8631016605cc5be81e4802b05c42fd801f0baa09c43de8215017e24545ca87bb002902fe10a81710baa17ec00f80e304e203f43de86c10f7e08b40bf81710bf6) (ReplayFast.packedGroup 6 0x3fc407e409f82de1c441458e070e1e051c3898c8d03b60cc458380291cce0b6c32d8089013e1d6c02c835f06b61b6406687bd087232ec23e80ca82df32343df8145031633740a5816f05b5062e0a38713191a1c4438786e70316380c32d8233028a1efc3de8cbd00520204846895d1976006c7d087f112fe3a344ef418b828a1efc0b7c3310a39051e646814701fe05bc0328263127602ac32d8db10acd05be3dd80fe82bf283c4fd4147801e1c3c5128147001e1b9c4bc8998823f047c02c414781fe05c40a38c8d02421c4c78385d11a2e1b641b0835f1f2a05bc559857f01cd051e6468121028e09740a685cc828f32340908aa50e261c3c12f814700b233740a5818a828f097c26b85d3028204a402784cd00b1041e2d48ed881df13ec2118421028e096402740df815239241978f371df6305206bc0a70be2159a01fc0a9066e00fc08380d70f7a1d442308be3075a0b7206bc0ef066e16ac5c7815f01be368c06b42198a8e2d9a101c1e90726296c60a880283d3201c2fc8be6838f0f2421141b39e0e158c2b38f8308b61d6a0adc00f142201944dd87bd13c2056c01f81b3020e16ac0cbc0a91af9056e0078145140e27ec6b88667001e0194399818d0d8201d40cb859d0b56169c4f08039125a26a40e3833512c62ec40be800f14321cf439f804103d60d4451288f5118a16dc0c78a07017a2f4c5998e330bca179c1b1837d133221447968207146e042430783bb02b5065e020800f0cce0194399818d00ea03dc0f48335032e28920f4c041001e28940e3866700ca003c5038a1917a62ccc2ea83630ac6159c7c18f2d20ce028c0f4875a838f199c0328733031a01d40078041144a03dc0cb40758d820cec6e58831054e169c074806300e9071619a85ab0152386c7f984ab05b906363dd81710082003c393818d0d8a071c0e281eb940e1eb451241c5801e01047f580f7035217144f08a631bf9063602087bb001e063419a8965067605c43de8837038a169c44f418d82e21eec020818d1e1606a400787bd1fd603dc0e285a70fc220dc53185630ace116c7c184510eb6020c47d8059054200ec0d58218838b003c2e289e0831b01043dd81710f7a071479681eb0fc21efc2d585a7031907ae0e2800f008205c40f58836831b00e4393818d036e3c1c1018d590ad624ec02c804f09a216bc649853b14f6423c2e54203801e260449689fb149a1724302800f13c2003c5088899137507ae79687d105b6017405185ed155a01620f4c45500b107160d48041001e0d8c7f580f71e5e281a0d4c041001e28920cbc9a912ca0d4451e4189885210840b08ddc808301040b841598096307c718404180822f640ac824682d3052412d82d7074905660208bd91b4a1f4469b40418082003c50c4041801e003450f824f0bde003c4b281590ac634dc7c1812111f605a45038041169e251a020c00d008105663e8815881ef03dc0078fb9001a05c42a681890b4e1eec50c8a1f03d624f20c4c0f7001e3ee48038241003e05c400685631a6e10ec7c1812111f605a40c480418f7a1eec020418992ca1e7c3cb8189142627fc49f81a70d2a19420c4c797128e287c50386e90d2a2da20b4c46115563c720acc24102e21c3440385ab1e3619b436b40f78f7203da0a9cf17182a1c946fc40f794321fa44f640ed84fe07ba03cc079139d021e263885c801b1efc0a98169001a1b040ac86bf007e03dc3de875101da1ee4043416982d206220a9c18902a6003435f86c102b21ef455489c3135624dc4b6877d1379062600686a719d105a60a9800d0d7e1b040ac89c3135624dc4b6863714b230b20a9c7b9001a1afc4dd816913da06240b4800d0d4e1ef465d90110a9a00a40a9418982b2281a0a9c5d717ed040e4f0854713d903de00686c10d7e1ee40d940ed9056040c586408792ca281c4cc89a9119e251a00ac7bd0b6100360068153105600544038bdf1e5637dc38481590f721efc04385670b4e16ac0d940878f7e2fd43dd8a090f72401c3de8086801b054c4158015100e2f7c7958df70e421c240ac87bf17ea1ee43dd87bd200e282400680878052019413a400d8f76159c2d3856b0fb216ac01c8ded001a09f2028c08700b100563dc8153159e052c3908c1514be1c2466e87bd00a21efc00a8189010200a40ac87bb04e2282438e405182b2054c384872114be1ef465d8c15010203b43c08acf0296051c0a08cdd0dce20ac3dd87bf01ee0b6c6ff83310fb20aa40318e1900a103de2ea8197141202044f68a190fd203da0cbcbf5032e0ebc1ad835f08120f1c11d87e10012035c0e285ad0d9502fe4fd80bf139d06264c489910fda279a0aec15d139d03de01487aa81db054c567814b0e42305452f815919ba1c7c37387b90f761efc3de8cbb010203b407b823d04f60b6c1388051001a00f43ec8469152903de41580ed0f26054c3908c150e122b3c0a3814119ba1c7c3de87bb0f7e1ee401481a90ec60ebc07b40ed82a61c8460a8a5f0f7a02040ac87090f7232ec3dd87bf159e052c0a3814119ba1c7c373882b01da062429b805103531ef43dd87bf0f7200a40d4842900e6380407b41a98f72148a028ca1704f60b6c4e78051142222cc114418982a61c8460a8a5f0f7a02040ac87090f721eec50487bf159e052c66e86e70a6606240d4823d04f60b6c006803d0fb2))))) (q (q (q (ReplayFast.packedGroup 6 0x352449680790f7a03aa081c0af007e01cc35c804101ee03d432f865d08a611740e5822d02e2082a07bc073007e1ae4057804101ea197c32e845308ba072c07b88bb02e2097a07bc03f00e61ae407a865d08ba197c0e581bd02e203dc3df87bb0516257428e40f7807e01cc0e589cf13f624b42cb86b901ea19740af843b005209d207ac03f00e602bc02081cb13f61b9c3878147144a32f407a40af807e01cc0e587bf01ee25943dd806502ba00340af8029007e27ec05785ad066e04063de8fbd1976040207bc00d007e03dc4d481051d561ef42c385a7125a27844e7815f16b103de0068a2500e600fc07b815f03222e3207bc00d144a1ae422f8d2501ee0632039c07312ca040c4d4811b001a28943df82608237251c503807312ca1eec50881031352287c18b81a7027607445d84103807e040c2d3807312ca0414020811b1e62289208dc03f00e6259408185a7020a287c3dd89351421041635f8831113d040e4a3807312ca12644a38a0700e625943dd803f020628940068a1f0f7e284431b868b034e26040e8812d03ea1da4541410393f601944f68223143e273c4fd806500f21fbc0c88b8d1352057475588d680e71eec3de81051352251c3df8981062228440e8803f00e6046c081801f180223aa081c10319760cdc2d689a9062227ec51281eb194e0804475816b1f7a04064e789e116be18c40598173032a04020b5c0a917c615a422d8e0682370cdc03281b101522ba45f1407393c204144d489470f7e26041888a1103a2281c01f89fb118a23d401e892d017a068c03285a703e2289408d816b143e01cc29a85331c0e10c46f4835906b606cc113812703f901ce35f80650b4e2a5470c84bf08b6018c03981e10a36381c2ab80fd03ce3c1a0b5c3110d160a3c37c875d1842069439d816a83e31efc082801f0a39068e4f089fb1976040c12e41058f7a04120bbc4f309710416503803f13f604147558a1f008208c451281eb0df228444f18c39087627b45178064820b0cc45038a11128e00fc49687bf13020c540e881050b4e366450f8041046228940f581770df21d744f1819908760b642b185ed1e7d05de0d489fa820b278405e89fb0b2204140328579197615c2040c47319c500fe4a389bb0f7a00fc49687bb0f7e068c508403f93761efc4c0827b0b5600fc4b28081001a05dc324804682ef1efc4c0827b007e25944a3830d0102003451282b1140e1acc0bb89a906f607c407b8f6902532894094865e83e309ec0408a070d6605dc4d487bf130200fc4b2800d144a09cc0cc8e6481031efc4c0827b007e25944a3830d0f7a27ec4dd89e10b1e287c02086990a5609f44d4828f0f7628440e8847303e2281c0408299187a198a14cc94713520a3c34c8eea84ff2914605427d80821efc4c0827b007e25944a3830d0f7a3cc451287b113f626ec50f852b0d320ac42d589e10b1e1eec5088e15003611cc61e856914e6198a13dc7bd137627ec13bc7bb006727845088065006507c60e8830d03e109861f787ef04c2260213ac15d0aa109c64fd8add143d068e4c089e1034624344f04261935228944a38a07034e399212fc6df0dc6145c26d424786b20f5c1ea81fc832305c465e418d971a175469340418322273c02081cb0f7a27843dd85c48083286450f81910082289437589fb139e091c50381eb04462f4c4f685d5031a251c34a825f1376169c2b1843b16d5097e34a86eb165106a611189ec808327ec02087bb142206a44a380110f7a26ec4f0810319763b9a0d4ca19143e28443df8e631301064650c81a904be064400887bb0f7e0b420c8c7bb142227ec4dd87bd0321097e4fd8a1f179628920d4c9fb1432287c5e581a884bb24b42c88ea2823b278465d811c849f305466e82590311091e3dd83bd0f722eb4508424184820ebc2e685d10a2a07f2120c12714e108f616e81bd15660b6a11dc4730b2632a2119ce9f07ca134c38585ed0ba209a4066420f982a0e84107422981560e8c381420f982a06f416f8c15037a17e455585610cc507760a981dd182a17bc3fd81bd041d077656c81dd155508060e88c0083d31fbc0f2c6f10f720d4205dc5470c2602ec2bb41978666065a0f0c5190a2617220edc58f18b1075602e892f06a5070e279853682530664094418b8d322f420bbc5ab19a5004e0f4801311fd05be3d3866b05e105ae5e881771649053e646824a828b3aac0f0412d8f6a2f9201ac313006904a63d882ca823b164431940f98cce101a07ac0291ce5028e2c8838880331a1c00c405981460162078c11d00b1027604e80588137026c02c40cd82520162041c08300b101de03b80588017002c0964009801204b2065c5d717ad027e35d81c280371ee400d89650e1e28943d881470dce0852040c70f028e1ee465e801b0dce25941008a2480371ee43df871102de1c3c7038a25028e32f464686e700360d6c0a081dd0052079200dc16f013e1c441458e0701961ef43838145007a051c64680731d0a033411a86d906ae0fac0b5816101e2016400d88171c1202ac3ec87d7010238644bb401b8e1e051c65d8c8d0cb6195c21c848b038600a42fd801b1f42053c07a8b5b139d033604f80730e2205bc1458e070f7a1c1c0a2803d028e1c4c646835f01f205043ad86e503ba205c16d8ed70102195c3ec81d512ed032e11b81b5185e) (ReplayFast.packedGroup 6 0x33600e8846817f007442b4045803a011205cc01d10a5029600e8850814700744274025803a009204fc3911ada039204ec3cb13290026414800f065e0e1451f83c9013a31a40c0800b0012026e04d82da813b0e140e340978e4a3054403402391de008c46e40279a2606e460a4023812e23842a38023004e15f430388e2812f003c47a408f8d0a1974514406180be018412380fc801b1c244178805001a288c550882f0e121d04040ca810db901d63618e10803b0074483407195422012032c20f0ad611840cd82de808f0a9c02340538d7a28b2023c3391d9d01061c58e6d006b029440240338d7a3b62016ca811e35007e414839b00e2089200ec7b91215006e0f487f0802b223c00a82930e1e1974684801f09d640c460a8e30802b02e46a440119446001e3dd8033005a010450f89fb000e28443de89e10022281c35d801b013e19744dd843b0d1a2ef2008c7bd142200cc0168041002a001c3248035002226ec0c3801d120229342e485d11c7e2b1c0908a8b04fe033201ac02d143e27ec51281a9005a287c51286f90c9207ac50886870c6e00cc00a801d1aa500ce3de87bb000e04e44fd801502e227b44e7802d0082287c4f08fbd197600d401989bb0076004451280470446281a023c01b0cba11745ed8511187d00d64fd80070d8a1abc4dd8e87142100b60168171006a00b400a800702e20574006815f028600a44fd804702022592023c02d002a001c006815f0322372c4d48b8d144900b600380151b9626a40068a250d8200b47dc8a19008e1eec3de8a1113c21efc4c08145137611cc029896506f60c2c1588065003a158c21d80f91b2e281c373812880cb27844fd89ed1976076a029c33f01522f8c70d81c50ad2059c0a84047805a001c00a8dcb1352003451289fb125a011c3dd83350f7e00d44c0815b04de06cc7b08998808f00540168035003a4022016c02d006a00b44f680070d8227ec3dd87bd13c232ec3df8145137602040ed40358f7a1efc0d1402d800e00546e589a913f600742b3802d133238fc26984d9006a24b40be805312ca02ac023804e80a71efc5908980808f1eec19a87bf011e040a01acdcb001a071406b809d074e318c02782a31e9d00b600a801d0ace00b449680d718c609a41f08815013a07e411b81271daa0d82016c01d0f7e260400a85670112001c6e589a913f61ef405189e0802b1eec00a85a70b5600e40038035067600b4153820900ea0a04074402d806a00542a6893d0b4e26ec50885ab007224b40038a1f00823cc451287bf130200b44b281c103d6281c37c8215003a011c302823a808f1724269805c806b00542d5803512ca1efc0164035802a00d400680410fa2004a01ac0150b5624b44d48a110b4e26ec2a6893d118a242c0238a1f0f7e00d44c04047944a1efc00386c1002a169c2d58039066a258c4fd854d127a26ec49689a914222f744f6801d0b3a26040ad826f13323cf411986210ab1005600a85ad0b4224b44f089fb0f761efc0328137130100564dd89fb002a169413b402d942224b44c0858713f615342ce85a7005a24f44dd8047017e26a40be8e65164228944cc800d008209c430282111975011e2398981125a0c3c4fd82bf000e07cc46288f51216066402389a902fa028c59682491a320b1c25983ff07720eec0298a3710f6214404b85270d1a0d740bc404788e624b418782b113f60afc0038047143e010406d852b0d1a3cc424a8a2508761ec4166836306e22664082801d0ad623ec120410593f627b408c8d8c817f260405f854d0b4e24f44dd81050f6228940068f31008102fe03280be820b15bc508892d061e001c19d82b10b0e123c23985b1059e0b2c1b180db10620a9c03a81050841036e04489fb143e14ac3468495092e10ec06d811d003a15aa082c28301d103d647788bf1471038e35b8e10808f372c360833b054e16ac2d3848680631aac708401d801e007450385d5000e1efc0238a1f02e217bc7838a2513f61be407a81c50b560cfc3dd8965142218dc343875d03322e7c4d482a10f7a27840718aed13760724295858f08e600c2071c6c5007600bc03180e281eb003c0238a1f003a281c0b885ef144a1be44fd8f07048617b400387bf130207cc2ea88f50b6e063c49687bb142218dc34380f507de0cec15087bd13c202f408289bb0d8a07544b282b1061e30d43ae4105977e1cec39c8b710c1e216c43b8291167103d65038a1f125a27ec512898113521be4003826f13321cb45cf8964808f05c43dd85f1008e1efc783808f801e003400385a71b9626a44fd8a250d8226043de89e1028a24b405e831304de26643968965164e0ec46b988fb0ad2114406681ab011e2d2a023c00f003a281c50886370f7e001c78382a3001a1b044c089bb0f7a1a2407a810312ca04142d58046820b00e410b81c915d9040e36081c50072258a07ac007066a148a00ec00f003a051c51180410e521eec131401d801e03d400e81b91e0e05c451140f78ac2156c11e40f5800e288a075c5250c1218ba065ce0b037d00f62cd8da31a7615a446a803d00b2013c23f8176815f182c065407988f2140c28385ba80e7096c0a4804e807f047c0508f83118d007e447870f1a1219746a1845d08a6018c6ec825e800f27ec01f80730d7202bc02081cb139e03d432f80f7024620b40818007003e)) (q (ReplayFast.packedGroup 6 0x15c81f80ff13d2016c5068029005602a41998e791df6277460a80399f762f744db402b934e27dc02c8057207e03fc4f4805b141a22fc0108029125205f405a848f005617e460a8cdd148a090c0db8a6504a628544be812b0992131c2628313016226541d980b906d20fea015c9a7016a288c02c8057207e03fc4f4805b005200e422d819b0f8600aa05cc0a5111611e45c5402b9252269c4fb89dd025a237c0c3897d064200ac16d40399252269c4fb80291a76277409688df0ad600ae3738029015629145068a150e6a13140108143117e00ac05d8038816b24a44fb80ff13d226dc47980ad8a560a22053c0df049d016670b8057207e00a40b3802900ae40fc02c8c1500b628344a184c31446392405387330e6a285400986dd0ffa291405680ab0169029e4be805b141a00843cc8a8280b3250c02b903f12fa00a45118f6b00b628340e8802109861e6454180c90e6622f202bce1712fa015c01480a7036a02e44db845f1a7601642b540b99c2e25f405381bb1286016c506805703a202b44948315033200840fb40ad80521e6c7dd8e1b136e161c2cf89dd025a2c62053ce1712fa015c02d8a0d005202b422f8461136e02e40549019102e269c4ca80a71a72277205cc029015a117c4db8e1712fa016c506879b125223cc849850913b902b607f84c3027628844fb8e1712fa015c4f4805b141a00a42b580a9015624a43318729191a286c50a80ad182226da056c0291a7602c44ee40579c2e015c07f89e900b600a44be80ad136e02e407881bd036a00f44fb89dd00b215a42d4817880b3277426180290f3602a402c892911be334405e846d0af103c650680b912860744010802901e202ac3318c8d0e520322078c1370cc502e635e8a2a815b25f402d8a0d00521e6c0568473052e250c0b88c19125102d61a382da80af00a422f84610ac226dc02b88172032265402d8a0d016a385c4be40b5934e029c056cbed1445029e01483e7116e24a40b8894280af00a407b830908b21584230805b141a1e740de81bb036a013c4a1814100a202cc17e805712f901fe1998f72807f1fec6dd8a44807304743b64021800e008401c80ad0e32286c01f816300521a3434789b704aa250a01fc039015a04fc3fe8021155600a42fc80070e1e1c9401f8995014e081a01fc007027e00e40088827134e2d44003812512c204fc01c8011104e269c1b2879d0f2e0d2c0038021007202b43878a150022003c4f484c500522aac01f821d00fd029e014813d1cb203c201fca150bf210ac264803f13d101fe0108039015a2aac0998007117e02e43878a150442087c1a480290bf21c94261879d0f3604e407e816d0ad627a404480a70046041403f80b5125104fe01080ad007200a40038719143604fc22f89b70d1a058a09fc021007200a40568aab0bf204fc0a48806827f00840568039155600a42fc856a815b00e43428021015a001c0148039027e1ffc60a80210d0a2b4c32f89b70372250c34c9047143504fe01080390d0a00a409f88091e36118432e413f804200e434284c3027e3424447413f805200e40038a1510120d8c010868515a6197c32e89b708c21ab4550825b027e3e0c4f484c50992001c4d380210052265445f80390f3a1e5c511882514361a3434c8a0d128606bc3e4897d07660d2c09cc21d044205a2092c021027200e2010c02100df001c82d4021807200a4003812513ba288c0078f6b13d2286c0108a2900de05dc3e4897d1f76061e4ee8929016227da0bbc0290bee066c4fb87c902ee25f40bcc0b1125105de014817381523fca092c039000e00a4092816794363dac5114125800e1d940924039807203ce003903e807305ac34280071ff200e407980070072250c0b389b70d2233220b3c007128600e40b58ff90d0a00a40b380ab15a61ca450d868f1991059e003802902d61a140b385a91252166c096858708be00e42b5865d0baa27dc7fc8cdd1c262dd44d3413799ba0b7a01cc16b000e3fe43428029007205c409b85a902cd05c60548d50826f001c4db8171128500e6003897d125200e44a18137136e05c63488163a0ea283209bc68500521e6c0b3859b0b0e27740968a66807305ac0038ff90d0a00a40dd8ac50072016c00389b702d61a14506868d1ff2058c19689a7005206ec50d813702e2205c4ca897d07660c2465982871582084a0b8c02901562a3209bc461026d05ae0038a2082d3118422c804f00ee04cc07a41679db200a20afcd090cc504e601484c3027105760b48662827700a409cc20f027200a4107813a82b71ad468941518052051e4138a9d100a17dc550414588be04bc10d41438f36140c2ba413b955608a40144139805238c42308029041e15ac055824b0cc606f40da82d7009e016440584fd19a21e0c251850d0a7504de38d8664821722344458205034201140858100825b27dc4ee8a230c0e003c4f44129928609144be4127836a2b8a020c82707920102003c7b9000d04862fb8c1515421c9440240f581f2028a043c0d70145007600e80f48047007401180868133007404c411f803a0a12069c023003a034a000c02300010476011801d1181046e00e80231c09046600e8023077d0416011801d1995040e00e83f28203008c42040fd8046211207cc023107903a6011801d146d036e011801d10bd035e00e802310b5) (q (ReplayFast.packedGroup 6 0x58e003890882ab001c4a14153800e269a0a8c007107105360038a148293001c4db4145800e27720a1c007144d05060038960827f001c494413d800e1f3209dc0070d9d04e60038a28826f003c0084003800e237c0018fda810305ec318407d8a8e01f42de4077800e2832016c00717f9003e0038077005a40fc092800f144202043738007196e1fc2040c02d0f861d0402b84c30db900b63a088250e122cfc0168081154100b64128c27026e00b43a0814d20c104de38488250e822014040819a81ab001c4be80d5134d01b6003897d00da2772095c007025504d600389dd12c20864501412b936e272c4598a0280ef1d0438386dd09861f0c03b812b00ad01de3a087070dba04cc35a800f09d2142c03b84da82671f0c098c007136e27dc00780e513ba04b42a387c11dce2832095c12b0e0e1d04412800d1ef9015e003800f01ca27742a3812d024a015a095c707103d0496003812501ca1f945104125801e0042090c74d03f904761c881dc8237062440541198bb23632089c63f1b41044600780e4821f175c5bb406b832601aa05ac79b0169043608e830b07fe019c1bb808681eb132426280f482071cdc18d40658ad60194230865b1c6103fe2d48d30813f209404f40fb89c2112207bc8251e2903c64048359045e3052016c741104a1c2401640ef904e1c3c54d8aa1150211740af40ed904e0484073c8271ecd039600389e880770a9c19684208007000c2d4803b1f750386060810281bf0eec07440bf8f821a8c76c85a7144502f61b282c88177001c4be40b5804216ea031cc1504b6094412b85f91e7202d460987c500c61d047794063942a018c4ca89a70f8202ec05e905b02b6295435b8772817b283431f8961132a0acc0078bfb13d102ee00789e90173151c5f640b59e263c42016cb3f005a35ea04fcf2b001e08ac1c88b3f01ca200404f8a8f066636ba056c1d707720bb2050c2b104d5025e19c8c7a810b07b40f780ed050232c203dc07b026a044a03bc4350cb901561e9805480c717e4567403b80760ccc0aa819680bb018c02f80e680b31f043e18827100e201402c805d07920f3c04e8a15141a18fc00789e90fd227742a38077016a1eaa03bc827100e201402c805d142a283431f83c9001e27a44ee854700ee0f3c04e87e9183e039406f905b0f5501de4138807100a016402e83cf12fa003c4f489290f8604b44ee88df1735017641380ef142a286c50687350c7e01744b0831f065a25f4070894280bb209c077800f13d228543f484fb00ba280c05a8aab0bf2272c2a087c50f0e283202eca0d0dce192460f872b04b2021402e818506721b3202ec9fd19ee208202cc827100e175440286e7198e2a6c5f38a03026601644b087c1145228344e587c3144e342c08d4059904e201c5f3814b1c26050451f809d02622a6c5018cc7139600a43e08bed1d12283202bca21196e16ea024cc8908c20172010c007004100e605f88970e0900ae2c781fa804b209c05a4021944600ac82d8ffb01fe27a402d8a0d117e008426180290f32015c4ca8049004a17e460a8aab048600e402c402580ae265407f89e9009204440878a230056258482d8ffb00b6283445f80210f3a1e5c03b8a150992131c01c821d06da078c50d80c90e6a1bbc01280fb0eda0d2c132811880af288c015905b1ff603fc4f4805b141a00a40a98825143601dc50a80570f8627746f589b70f8a343c4be85a9030d015e0158ffb0052416c0a987fb0ffe016c5068a23104a286c0108077142a1cd43cc87c313ba37ac4db845f004e198c4a188bb1506358c4be4049944603fc4f480490baa015a02cc0971429015e3cd879700ae16f2024ca2300563fec02c88251436416c07f89e900b62834014879b0f2e012403b8a150b7a04b40788d3d136d01de015905b1ff61c3c05640498056288c7fd8059104e209450d89f720b6016c5068021098600a4024880910ea1b9c5558a150e6a2e2c2368cd1017a269c82d802908be02ec050836f0171012607f89e9144600ac7fd89f70bb6137c4128a1b104e416c02d8a0d117e008426180290ffa02b450a84c90e6a2e2c024846d074a3344121825b014603dc4db845f1a26396c35e80771286073407c40f78056016c5068a231ff6209450d87fd015a2854078cdeb17d902b6511802b20b63fec02d8a0d0042130c0148799012f051436e89b70e662b945f540498292269c01080291716012405d89b680930524024847313ba2acc2c3859f015a24a202cc02b20b63fec07f89e900b6283401080290f361e5c5848a15012e01642de85d510061b9c55587190292286c39a89f7017602f659489b6817739ac01440b99092250a04bc029012e201205ac02902a22aac2fc8afe80b3288c02bc9f701fe3bfc4f44039898a13240108799021e041408680230e7e074a013c6bd0bf22aac013402b8052015c81f816700b2015c81f80ff13d200a451189f700563cdc01c8929016a30543ff8a6512fa02c45f540b580ae40fc511802b02a2269c4fb8039125205f426180291c6202d44db845b1aae13f409688df18b902d60158057207e00e44948a2302a2269c4fb80ff13d2166405640398052015c81f802b1e6e27dc02c80ff13d2016c5068e7913ba00e4053c0a9182a1ffc03f402b9446016402b903f005200ac1968e49104e029a015c9f700b2) (ReplayFast.packedGroup 6 0x10147d583ed1016070c641403380221f0c0708011006604440b58c490bba05b40928141028603946c5403380ea00ac09485a90066004408880e102d6291c040829481cb0b0c3fa40e1830e011c0708aa11012061c02380e5028e0042072c0e1030e04a401580750612004408880e50306052c6378c430b0e168c0598145025a2e92070c1870356016c07a85f7189203842a0818700ea02ec0a08077020e042c66187ed002203bc5b3820c8217061c0208010820f01dc2fb8c4901c2150401480bb02820ac4089814c81eb011c4014075802201d40c387c100ee01040888cc30fda01d40238187028e312452385d7029216542a08827032602ec0a082b117660834073805915422a0427b815f018330240a6407580ea004204bcc11148d01d6088816b02920a5452385d91b1a2fb2031c00500e9011e0c381290056018c044804700de1b9c0b58a47002230e40884089854e2b3c4178096805702ec015814080c7018c008401d8186030400e406380c604443e1808902d6052414a8a47025a05a42958e5e811304443e181450a8e011c05d8141056201bc0c38827011208e40b181851b41022602380630dce1f04095807680f3088c14a40638282011c106806f0dce02ec0c3848f002204445238089029a1c9c0c280f50ade1f0409c80791892018c550805880f30a5403b87350fd22bac2a085d70c962e2c223843f00f20324618864d11160ba40858545020103d60088111011205343f48047030a02ec0a082b100de0362044c309030e011c008811101760504158820d00de022411c8827148a2f0462487c10306108c03b83c90f86330c0a287ed1d1102260238011148e044414a820d044605aa023c6e7030e022400880bd02d6061c0c98047022102f6555839f00b1025e1cf809681131c64008816d0dce04440b580479872291a017c829054e384463b8120800b011c36182a7050200bc3a480048103088c1064073905e0a9c6fa871f159e2a8404b40538d1e0552013c45f0d7a02040478053004e059c7358089025e28ac330872311f606640398107028204fc0a2812d01ea054c08781110a8e02f46618acd14ce02ea087c151100d041e0478053004e1af422f8a2b028204fc18c815301eb039c008405380a6004405f8081028205b40888125029a01dc0a2863f0a8e1f1405ccb6f0175023e35e81068103166c019405f80de1eaa011c0230b7500ae187813e804305e40aa4001829a1b9c0bd820d0022016c03b863f00420a5439a8081000205243e280bb08be01dc097808f15060552000c01100b600040a680770c7e04443f487c3148e0514096802b01b100860088021029a000402d805f0221005e03b863f002d017e3e18c49005201dc31f87e902ed015e63b8cd88043017c0bd8011041a03b405c80210f86015a06ccbe902890336058813e8173004408880b9002204440a6805b00ee18fc3f480010f55017e0a6805b00ee004408887e902f6083452386e702a60204003816b0bb205940a2812d0a8e03345578b9d17ba16f466183630292042402f815a819b04b405a4007904a078c0038ba68103053402d80770c7e004408887e90002005e3e18c49005205da000c0110f860444000813f002e054c0bd820d148e04b4040810f189102065238153027e04b40b380810352047404a8140810304440be8ac902d500060d980011892005c0a9817b041a053437380bb013a0ac415d82bd028204740b581970dee3e1c008816b148e2bac08887c3025a05a404080f500ad00062a68001013705940a140018002004204ac2b100fb1f1405d40018f86005c0a987a90f3a1e8c0bd820d148e0514096809502d607040a080110222175c2a885750aee01f4273842d0f8a02ec04e82bb05ca0bac1c88001022a2e9c248849302aa2d8414a4095825a051400b81530f3a1e8c523814d15d61bdc37a8081019a219404a837b1de902562f0879d010203640d980bb057a02545a44017802e06cc04e4017837e05ec10686e7036602ec158814115c60e141978127022e026c02581c50082202400b81a300bd07160d980bb056205040df816b032e002400841c1856206cc05d41bf836a06cc05d813f148e06e600887c3016205120dbce6300ed06d6088801083671f1400841ab904e004202fc35f075e01aa00bc05f00d6005a0d1c00b01c100c6417803082f7068c00841758b522b0a043c17b02ea021a0d1c649034607943738825035631245548b0d000e2cf20d8c7c3028506ae324814d03ca06ac0d141af813a1eaa0d5cbed022215043f487c10f8a01dc05d81ab16ce05020d5c1110a8e209431c86e71ed62014014839119862fec0d4c7c50139069e23a8cde8347053414a86e90419065e0a686eb0529065632e86630d7a22ea01acbf5071600d20c9c16d004a01ba0c8c0bb06220552040c5e70101063e0268564831b16dc30040e58b6e17f2005c5b7001503862f980e480d318b4034406581860382030c20f00c9005e11f8060800b1ac40024001802e00020c4c7b50409000e0018142816b1e5c05a40638bee355a003c00700c5061e00390648253001c09440d1800e0342096c007025901660038058813b001c04e401d800e0072047c007011d06160038bc88193001c0644179800e268a0bbc0071f1905c6003902482db001c7fd4169800e3f6a0b3c00711bd)))) (q (q (ReplayFast.packedGroup 6 0x330c5d7815f0fda030403b40138366083402d80770c6e05940a280bb0026053400881110a8e1fa400a81410562017a00ac00307360162009c0bb041a016c03b863702ca05140018011022208e40208547005201f2003c003105e1c6402b40058006209c5fa83c90069000e0108011002a05040888003000a003c0d9814d01761fa415887c1002d001600887c50026004400a81410222000c62480bb0562054c0158a470bae0de414a8aeb0052001c6c2808d015e03ac0028043051a04341fc83b90f86044405d854115d6051475687c100ee01a40cf8b84800f004c5238015005602ec14a8153002204440018c490bae00540a083771a1600160a980110222000c62480070da600540a082b106f219243f787c30bae03ac057854115d6051409688b517463634756803f00a20014294826704da02b417680a500721db40e788950d35004e0088015028204440018c4901760ac40a9802b148e175c14a8aeb0032330c1b283b31b0a322c04684e300260fe407580db01ae0a34430803f0c0e031c59a4019802200540a081110006312405d81530056291c14a8029069205343f482b10bae2bac00c8d850122023401186450c8e03f4080886f015e03ac03d801d0ade175c56d814480470ac42a08da1029900662eb8aeb06ee00c43228647006e15bc05780eb0032342c011403785620de45758145015e0ac42a080d30a523ab2018c7e90a822dba011c101003b21a407480c7014100660be803100ce03f408080db003a149431940078022000c0d8820d00063124008801502820444014805b000e003c0a681b30fd201dc2a086370171001e0018011022200540a08153041a291c02d82950f8a01dc62485d715d600a405d802b056200641bc80af01d606240034015802a0086001809a802b00443e18014803b1824023401580221f140a280110222000c624854102a602ec523812d116a04fc00e802100461f0403b81ff002a0522011c011022200740108cc30fda02740018029029a016c03b863f01b1008652380110222000c6248541017605140a9812d116a04fc1c88061022a0a5402a8155051e008401b87c1033201dc0e8805303e9008652380110222000c62485410176051409688b5027e0e4408a815500c20a540a6805b036d00760a28a47002204440018c490176054c0968aeb0052083403981550046003c14a80d100b601dc31b81a7009e01dc2eb8aeb0032007437e8050803b01dc00c8145034e18dc6108739004223dc00e819d0c99013e15e82bb00fe03e437e803e80470044088800318921504014814d030a1fa40d78011022205343f4800100e605540a2820d148e000c62485d70a8202ec0a9812d116a04fc575802900c20a540688ba50186373c081804f004501fe15e82bb01f219340d2803e80e708340a28a47002204440018c490a8202ec09688b5027e00a402d80770c6e01cc03eccc30fda28d2039c0110222000c6248a470bae1504014839114ea3fca030c0110006027a027c6390de6077a01fcdcf0146177c5f8402180ee18dc0bb40159986005406786a30041001e07480d7014a026422389e2800b215406b83b90189000e001800502a60044003803308be00fc3878b09032a203436f403f817e01dc14a8001029a009c4248154806704cc0084031811602dc06e400580b6000c0088141000a0834088806f17da01dc66186370fda3332009c3b51a95001600887c3002203dc001814100de013c0a98145000a00cc2c3816700b600c4101803f00261ffc60a822f01e205fc13c4033825a004407b8145148e08340a9804f0006050408887c100ee04e404a807d0a8e15d423a8611174a18dc575848f0a9a047c05680650066068444280fb1fe900c610680770c6e04e40888547052a053401887e908ea1eac0a68295169e000457582b1056a0adc08088730192040c0ec40518c6218bc0758529010d013e0988010800b04443e280048027080c0ba803f1e39000e00887c500fe0a54027801300c202ec0a9800302a201cc02887ff014e0554068828f1c9a1f040cc8b8300ed01460548a471a720514040819b00a2052408887c117ba01da040cfbb1012291c14a81490a560524373829502e6062c0aa407380fe013c009807302a101fe7b58010809f00447b5800100c208340a98a47009e30541d08081015201fc06880d50b5239342b481990876193a06ac29502aa0a3c0688b390291013e0088f6b00c205340ac808101520354028818f009d03567bb81451ed60a540a48deb01671f0403b4081802201ce5238111017606e409f4061841e018408e80ab155638c4404846102b9014622d824c800706cc008805101aa015473c8145000604b45d2811080a3035402a80a900fe30542b5808103361154059830905ba06b4028810906c601cc05d809d19860b9c00881110fda0d32040c95b01a901fe1d0807e80e70e445f140558322054a023c60b01d100ce1dc80de806305345c58076805706d4002c165030e04a40158047006601540b5800d029a00143f480bb02820ac4018807701b204d401280108063061c0948047006601540b580310e8e0042002c16b105e003415381850c7e1adc0718077175201cc63b80051f9901560b28129030e00cc05d81410562011c01587b10fca0044017c2a7001e20a402a802f0d6e061406c4075905e) (ReplayFast.packedGroup 5 0x8605d8029028a151c03b863f0042330a00ec01102ca0074414800f029a01dc3e2802f013a002403283c9009a01a2017c00d025a044452385d9016a00ba012c029189200562a08014803b00440888165025a05142a3801d00ee003c0a6863f036602ec012800900bb04fc0b38a66804b044404e802480b3017446c404d9856011c2128757054a01ac027805119450116026804500b101c61e2823500d100ee00b803b16c5000e515800280df049c001406d88f6000a034cd91000500f601e800280cf045c00140098012000a032ca3f0005018e0a7800280c30fa4001405f902e000a02cce090005015e582800280a302ac001404f85be000a024c2db0005011e1c28002808b06f400140438376000a020c32f000500fe00186bd05f100ee0528e4280732ad40014037800602a407f40318092000a00ccc31006d000e01586490022044401882950282003400c8a470bb2000c0b281451b1a050c0968145189215040068a470bb22bac71c8093172e1bfc3808045111210b42254003802204440068a470bb200c400c8003032e001a001c02b00220444523803902ca051401d80110062291c0b28295022200342ec81451b1a052401f85a908be0d3c46a8003191a013427680cb0cc500fe0a28111011e00ee09f87c5016202ea01cc0110222003452385d902e100de0328672806b30e400385dd138100c60088141003205943e08111001e053404a8077005f18fc012401382ae004a015c0110222291c106800d00f2006e523800d002204442ec801d001e006a002c0051c51009600280d88047001456d40038006063200dc005003500860028a34803f0014177401d800603ca00cc00302d9005e002837e802b00143d54013800a16ea006c00302d5001e3f88005824a000e00280070022000c5548014800f312400281b300060044088801515321f0c2a08acf025a050c741806c800b0014001815502820034008882701da2aa40038162801b001400180130022209c00b8019029a00343e0812301de04ea00ccc49002204442a08029028206cc05d82b10fd2302405940178082000a009cc49028206cc05d8003041a004408885410f82010403b8e8b1985001e1068b4f05290016001800500261c6435b8df5105e0a9c00385e300e1004e00281650366004c00b81448027000c00f8012802f01bc00281b3036a04dc2a3816500060044096814d028202ec55487e90562050c0368089005d004e00182a7105e0e6c1968aa70076104463f8161159e01d400182a7105e1b0c2f180631542046a002c1650006051400980110222039c05e8015004a01642a387c5000a2a841c584ed09ee)) (q (ReplayFast.packedGroup 4 0x19cc00c816e802b00340158003189200a401c86e7000b004400281108007003c000800d00ee000c0a6802b0036055401380148037003c0a681b3036e02ea001c001001e00ac0d980bb0016054c03b800302aa00b40298055051e074400d813b00c6012c0288eeb00bd006e0d9800b000600b4015808500c202ec01b845f027e01b401e8145027a04440588a46800700ac01986bd08be000a009c00d0bba150400985be8017003400780770022002c0a6802b0366005400780bb029a1cd431f81110036000402b8027013a009200dc15500a62a0a00ac0970291002e008811100ee06cc00d802b02ca05140058149001a003c08c8a468017044405d801d028a291c06680010222010400a804700ca0f24038806f00ce011402480830556012c20f8181001500560068a470052330c04e803515d6003c0068029003e31242ee87010dfe00543218105004500760a28547006e04b402e401b802200ac01f81490062010c088800d1892291c2ca8029006a00342ee86e70cc610ec6a0400f80020a52004c1450b163502000c05b001a00240a98011001e00040888077148e176400d8165028a2f740a48021006e0072010c12d148e04fc0b38b74803b00a401a40098022003c0a6811102ca016400e81b3004200240238065079201a467e806b009d) (q (ReplayFast.packedGroup 3 0x1a3401581b30176002c0a986e70012055402a813b051e0744775865e8013003401586e7000e05240018c490052010c331843b002204442ee87c30011001e000800d000631240148007032e0012003c00d091e000c6248029002a004408885dd000e2bac006800f0366002c00887c3028a000c088815302aa0a3c02a807700a6312405d86e70e021bfc00d858d002e028c00980191b1637145b14013801e000c62480770e661ce439d86dd0986004c06b4017801a002c0a98003002e312200dc00d001e2bac0aa807700a606cc00580550dfe1c040018c49017600ec0a9401995d601dc0d980bb03a2002c0a983b91506) (ReplayFast.packedGroup 0 0x110f8200340008003189200a400240018002003c03b80070292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477945 : (runProg 6 (evenMask 217) (s2477945,get4 s2477945 0) p2477945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h60 h63 h64 h112 h122 h123 h181
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477945 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3204,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,Z4149,Z981,Z981⟩,Z1614,(R Z2379 u112 112)⟩,⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),Z1775,(R u123 Z2640 123)⟩,⟨⟨Z576,Z3995,Z576,Z576⟩,(R u123 Z1366 123),(R u7 Z1965 7),Z2768⟩,⟨⟨Z771,(R Z4076 u63 63),Z771,Z771⟩,Z1500,(R u123 Z2206 123),Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3261 u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1022,(R Z4165 u60 60),Z1022,Z1022⟩,Z1635,(R Z2431 u112 112)⟩,⟨⟨Z454,Z3902,Z454,Z454⟩,Z1200,Z1830,Z2675⟩,⟨⟨Z616,(R Z4024 u112 112),Z616,Z616⟩,Z1403,Z2011,Z2794⟩,⟨⟨Z854,Z4096,Z854,Z854⟩,Z1525,Z2257,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z190,Z3319,Z190,Z190⟩,(R Z1056 u69 69),Z1704,(R u57 Z2502 57)⟩,⟨⟨Z490,(R Z3934 u60 60),Z490,Z490⟩,Z1280,Z1851,Z2691⟩,⟨⟨(R u70 Z668 70),Z4044,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1423,(R u57 Z2070 57),Z2834⟩,⟨⟨Z894,(R Z4115 u112 112),Z894,Z894⟩,(R Z1560 u63 63),Z2304,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3388,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z1736,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z552 u140 140),Z3961,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1321 u122 122),(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z720 71),(R Z4060 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1480 u89 89) u125 125),Z2161,Z2857⟩,⟨⟨Z929,(R Z4131 u63 63),Z929,Z929⟩,Z1579,Z2341,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3209 u122 122) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z4153,Z990,Z990⟩,Z1618,Z2384⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,Z1168,Z1796,Z2650⟩,⟨⟨Z580,(R Z4010 u60 60),Z580,Z580⟩,Z1375,(R u7 Z1978 7),Z2781⟩,⟨⟨(R Z790 u112 112),Z4081,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1510,Z2224,Z2905⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3299,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,Z1639,Z2444⟩,⟨⟨Z463,Z3910,Z463,Z463⟩,Z1210,Z1836,Z2679⟩,⟨⟨Z625,(R Z4029 u60 60),Z625,Z625⟩,Z1407,Z2025,Z2801⟩,⟨⟨Z863,(R Z4101 u63 63),Z863,Z863⟩,Z1530,Z2264,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3351,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1074 6),Z1715,Z2541⟩,⟨⟨Z501,Z3942,Z501,Z501⟩,(R Z1290 u154 154),Z1869,Z2695⟩,⟨⟨(R u70 Z676 70),Z4048,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R u57 Z2078 57),Z2838⟩,⟨⟨Z898,Z4119,Z898,Z898⟩,Z1564,(R (R Z2323 u105 105) u125 125),(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3424,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1124 7),Z1744,Z2604⟩,⟨⟨Z559,Z3968,Z559,Z559⟩,Z1330,(R u70 Z1935 70),Z2754⟩,⟨⟨(R u71 Z727 71),Z4064,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1484,(R (R Z2167 u105 105) u122 122),Z2863⟩,⟨⟨Z939,(R Z4137 u60 60),Z939,Z939⟩,Z1584,Z2346,(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 Z3244 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z999,(R Z4157 u63 63),Z999,Z999⟩,Z1623,Z2393⟩,⟨⟨Z437,Z3690,Z437,Z437⟩,Z1184,Z1802,Z2657⟩,⟨⟨Z599,Z4016,Z599,Z599⟩,Z1380,(R u71 Z1994 71),Z2785⟩,⟨⟨(R u65 Z821 65),Z4085,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,Z2230,Z2909⟩⟩,⟨⟨⟨Z141,Z3308,Z141,Z141⟩,Z1041,(R Z1661 u161 161),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z472,Z3918,Z472,Z472⟩,(R u57 Z1220 57),Z1840,Z2683⟩,⟨⟨(R Z631 u69 69),Z4033,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1414,Z2040,Z2805⟩,⟨⟨Z876,Z4106,Z876,Z876⟩,Z1534,(R Z2271 u112 112),(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3373,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1091 70),Z1721,(R Z2565 u178 178)⟩,⟨⟨Z513,Z3948,Z513,Z513⟩,(R Z1295 u154 154),Z1883,Z2699⟩,⟨⟨Z686,Z4052,Z686,Z686⟩,Z1456,(R Z2138 u170 170),Z2845⟩,⟨⟨Z907,Z4123,Z907,Z907⟩,Z1569,(R (R Z2327 u105 105) u125 125),(R u123 Z3084 123)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3446,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1139 71),Z1752,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z563,(R Z3974 u60 60),Z563,Z563⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1944 70),Z2758⟩,⟨⟨Z735,Z4068,Z735,Z735⟩,Z1488,Z2185,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z950,(R Z4141 u112 112),Z950,Z950⟩,Z1589,Z2362,(R (R Z3179 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3254 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1003,(R Z4161 u63 63),Z1003,Z1003⟩,Z1628,Z2422⟩,⟨⟨Z448,Z3823,Z448,Z448⟩,Z1193,(R Z1825 u164 164),Z2666⟩,⟨⟨Z607,Z4020,Z607,Z607⟩,Z1387,(R u71 Z2002 71),Z2790⟩,⟨⟨Z845,(R Z4089 u63 63),Z845,Z845⟩,Z1519,Z2241,(R u57 Z2916 57)⟩⟩,⟨⟨⟨Z164,(R Z3315 u112 112),Z164,Z164⟩,(R Z1051 u69 69),(R (R Z1687 u105 105) u113 113),(R u57 Z2493 57)⟩,⟨⟨Z478,Z3928,Z478,Z478⟩,(R u57 Z1229 57),Z1847,Z2687⟩,⟨⟨(R u6 Z653 6),(R Z4040 u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R Z2061 u112 112),Z2812⟩,⟨⟨Z884,Z4111,Z884,Z884⟩,Z1539,Z2278,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3380,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1099 70),Z1727,Z2583⟩,⟨⟨Z527,Z3956,Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),Z1895,Z2736⟩,⟨⟨(R u7 Z706 7),Z4056,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2143 u170 170),Z2850⟩,⟨⟨Z919,Z4127,Z919,Z919⟩,Z1573,Z2332,(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3546,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),Z1768,(R u123 Z2629 123)⟩,⟨⟨Z569,Z3979,Z569,Z569⟩,Z1354,(R u70 Z1950 70),Z2764⟩,⟨⟨Z752,Z4072,Z752,Z752⟩,Z1493,(R (R Z2194 u59 59) u171 171),Z2893⟩,⟨⟨(R Z976 u148 148),(R Z4145 u112 112),(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2374,(R (R Z3184 u64 64) u190 190)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3205 u122 122) u125 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,(R Z4150 u60 60),Z984,Z984⟩,Z1615,(R Z2381 u112 112)⟩,⟨⟨(R u65 Z399 65),Z3632,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),Z1777,(R Z2643 u113 113)⟩,⟨⟨Z577,Z3997,Z577,Z577⟩,(R u123 Z1367 123),(R u7 Z1971 7),Z2770⟩,⟨⟨Z777,Z4077,Z777,Z777⟩,Z1502,(R u123 Z2216 123),Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3291,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1027 u5 5),(R (R Z4166 u60 60) u63 63),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,(R Z2433 u112 112)⟩,⟨⟨Z457,Z3904,Z457,Z457⟩,Z1202,Z1831,Z2676⟩,⟨⟨Z618,Z4025,Z618,Z618⟩,Z1404,Z2016,Z2796⟩,⟨⟨Z856,Z4097,Z856,Z856⟩,Z1526,Z2258,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3320,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,Z1705,(R u57 Z2503 57)⟩,⟨⟨Z493,Z3936,Z493,Z493⟩,Z1281,Z1852,Z2692⟩,⟨⟨(R u70 Z670 70),(R Z4045 u60 60),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1424,(R u57 Z2072 57),Z2835⟩,⟨⟨Z895,Z4116,Z895,Z895⟩,Z1561,Z2306,(R u123 (R u121 Z3037 121) 123)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z1741,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z553 u140 140),(R Z3963 u112 112),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1322,(R u6 Z1920 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4061,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R (R Z2164 u105 105) u122 122),Z2858⟩,⟨⟨Z931,(R Z4132 u112 112),Z931,Z931⟩,Z1581,Z2342,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3210 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z996,Z4154,Z996,Z996⟩,Z1620,Z2386⟩,⟨⟨Z424,Z3644,Z424,Z424⟩,Z1172,Z1797,Z2651⟩,⟨⟨Z587,(R Z4013 u63 63),Z587,Z587⟩,Z1376,(R u71 Z1988 71),Z2782⟩,⟨⟨(R Z791 u112 112),(R Z4082 u112 112),(R Z791 u112 112),(R Z791 u112 112)⟩,Z1511,Z2225,Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3301,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,Z1640,Z2450⟩,⟨⟨Z466,Z3912,Z466,Z466⟩,Z1212,Z1837,Z2680⟩,⟨⟨(R Z627 u69 69),Z4030,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1408,Z2028,Z2802⟩,⟨⟨Z872,Z4102,Z872,Z872⟩,Z1531,Z2265,(R (R (R u57 Z2929 57) u59 59) u185 185)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3352,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1716,(R Z2562 u178 178)⟩,⟨⟨Z503,Z3943,Z503,Z503⟩,(R Z1291 u154 154),(R Z1876 u5 5),Z2696⟩,⟨⟨(R u70 Z677 70),Z4049,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u157 157),(R u57 Z2080 57),Z2840⟩,⟨⟨Z900,(R Z4120 u60 60),Z900,Z900⟩,Z1565,(R Z2324 u105 105),(R u123 (R u121 Z3041 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3425,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1127 7),Z1745,Z2610⟩,⟨⟨Z560,Z3970,Z560,Z560⟩,Z1336,(R u70 Z1938 70),Z2755⟩,⟨⟨(R u71 Z729 71),Z4065,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,(R (R Z2168 u105 105) u122 122),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z942,Z4138,Z942,Z942⟩,Z1585,Z2348,(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3245,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1000,Z4158,Z1000,Z1000⟩,Z1624,Z2395⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,Z1186,Z1803,Z2659⟩,⟨⟨(R Z601 u5 5),Z4017,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1381,(R u71 Z1997 71),Z2786⟩,⟨⟨(R u65 Z824 65),Z4086,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2232,Z2910⟩⟩,⟨⟨⟨Z161,(R Z3311 u112 112),Z161,Z161⟩,Z1043,(R u65 Z1670 65),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z474,Z3920,Z474,Z474⟩,(R u57 Z1223 57),Z1841,Z2684⟩,⟨⟨Z633,Z4034,Z633,Z633⟩,Z1415,Z2043,Z2806⟩,⟨⟨Z878,Z4107,Z878,Z878⟩,Z1535,(R Z2272 u112 112),(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3375,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1093 70),Z1722,(R Z2567 u178 178)⟩,⟨⟨Z524,Z3950,Z524,Z524⟩,Z1306,Z1886,Z2700⟩,⟨⟨(R u7 Z695 7),Z4053,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,(R Z2139 u170 170),Z2846⟩,⟨⟨Z911,(R Z4124 u112 112),Z911,Z911⟩,Z1570,(R (R Z2328 u105 105) u125 125),(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3500,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1142 71),Z1754,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z565,Z3976,Z565,Z565⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1946 70),Z2760⟩,⟨⟨Z739,(R Z4069 u112 112),Z739,Z739⟩,Z1490,Z2188,Z2886⟩,⟨⟨Z951,(R Z4142 u112 112),Z951,Z951⟩,Z1590,Z2363,(R (R Z3180 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u123 Z3255 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1004,(R Z4162 u60 60),Z1004,Z1004⟩,Z1629,Z2424⟩,⟨⟨Z450,Z3854,Z450,Z450⟩,Z1194,Z1827,(R Z2671 u60 60)⟩,⟨⟨Z610,Z4021,Z610,Z610⟩,Z1389,(R u71 Z2003 71),Z2791⟩,⟨⟨Z847,Z4092,Z847,Z847⟩,Z1520,Z2251,(R u57 Z2917 57)⟩⟩,⟨⟨⟨Z187,(R Z3316 u112 112),Z187,Z187⟩,(R Z1053 u69 69),Z1693,(R u57 Z2496 57)⟩,⟨⟨Z481,Z3930,Z481,Z481⟩,(R u57 Z1231 57),Z1848,Z2688⟩,⟨⟨(R u70 Z661 70),Z4041,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R Z2062 u112 112),Z2813⟩,⟨⟨Z886,(R Z4112 u63 63),Z886,Z886⟩,Z1540,(R Z2297 u173 173),(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3382,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1100 70),Z1730,Z2586⟩,⟨⟨Z538,Z3958,Z538,Z538⟩,(R (R Z1318 u89 89) u122 122),(R Z1900 u69 69),Z2742⟩,⟨⟨(R Z709 u143 143),Z4057,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1477 u89 89) u125 125),Z2154,Z2853⟩,⟨⟨Z925,Z4128,Z925,Z925⟩,Z1575,Z2333,Z3095⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3550,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),Z1769,Z2630⟩,⟨⟨Z572,Z3984,Z572,Z572⟩,(R u123 Z1355 123),(R u70 Z1951 70),Z2765⟩,⟨⟨Z755,Z4073,Z755,Z755⟩,Z1494,(R (R Z2195 u59 59) u171 171),Z2895⟩,⟨⟨(R Z977 u148 148),(R (R Z4146 u63 63) u112 112),(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R Z2376 u112 112),Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3206 u122 122) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z4151,Z986,Z986⟩,Z1616,Z2382⟩,⟨⟨(R u65 Z405 65),Z3633,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1158,Z1778,Z2647⟩,⟨⟨Z578,(R Z4000 u112 112),Z578,Z578⟩,(R u123 Z1368 123),(R u7 Z1973 7),Z2778⟩,⟨⟨(R Z787 u112 112),Z4079,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1508,(R Z2218 u105 105),Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3292,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1031,(R Z4167 u63 63),Z1031,Z1031⟩,Z1637,Z2436⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,Z1204,Z1833,Z2677⟩,⟨⟨Z619,Z4027,Z619,Z619⟩,Z1405,Z2019,Z2797⟩,⟨⟨Z858,Z4098,Z858,Z858⟩,Z1528,Z2259,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3321,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1069 6),Z1707,(R u57 Z2505 57)⟩,⟨⟨Z495,(R Z3937 u63 63),Z495,Z495⟩,Z1283,Z1860,Z2693⟩,⟨⟨(R u70 Z673 70),Z4046,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1425,(R u57 Z2074 57),Z2836⟩,⟨⟨Z896,Z4117,Z896,Z896⟩,Z1562,Z2311,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3417,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1116 7),Z1742,(R Z2593 u122 122)⟩,⟨⟨Z554,(R Z3964 u112 112),Z554,Z554⟩,Z1325,(R u6 Z1923 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z723 71),(R Z4062 u63 63),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1482,(R Z2165 u105 105),Z2859⟩,⟨⟨Z935,Z4134,Z935,Z935⟩,Z1582,Z2343,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 Z3242 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z997,(R Z4155 u60 60),Z997,Z997⟩,Z1621,Z2387⟩,⟨⟨Z431,Z3651,Z431,Z431⟩,Z1178,Z1798,Z2653⟩,⟨⟨Z590,(R Z4014 u63 63),Z590,Z590⟩,Z1377,(R u71 Z1991 71),Z2783⟩,⟨⟨Z792,Z4083,Z792,Z792⟩,Z1512,Z2227,Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3303,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,(R u1 Z1644 1),Z2453⟩,⟨⟨Z468,Z3914,Z468,Z468⟩,Z1213,Z1838,Z2681⟩,⟨⟨(R Z628 u69 69),(R Z4031 u63 63),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1412,Z2034,Z2803⟩,⟨⟨Z873,Z4103,Z873,Z873⟩,Z1532,Z2269,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3359,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1718,(R Z2563 u178 178)⟩,⟨⟨Z506,Z3944,Z506,Z506⟩,(R Z1292 u154 154),Z1879,Z2697⟩,⟨⟨(R u70 Z679 70),Z4050,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u157 157),Z2117,Z2841⟩,⟨⟨Z902,Z4121,Z902,Z902⟩,Z1566,(R (R Z2325 u105 105) u125 125),(R u123 Z3050 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3441,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1129 7),Z1746,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z561,Z3972,Z561,Z561⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1940 70),Z2756⟩,⟨⟨(R u71 Z730 71),Z4066,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R Z2169 u122 122),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z948,(R Z4139 u63 63),Z948,Z948⟩,Z1586,Z2360,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3246,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1001,(R Z4159 u60 60),Z1001,Z1001⟩,Z1626,Z2419⟩,⟨⟨Z442,Z3794,Z442,Z442⟩,Z1190,(R Z1820 u164 164),Z2660⟩,⟨⟨(R Z602 u5 5),Z4018,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1383,(R u71 Z1999 71),Z2787⟩,⟨⟨(R u65 Z830 65),(R Z4087 u60 60),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2234,Z2911⟩⟩,⟨⟨⟨Z162,(R Z3313 u112 112),Z162,Z162⟩,Z1045,(R u65 Z1673 65),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z475,(R Z3924 u112 112),Z475,Z475⟩,(R u57 Z1225 57),Z1842,Z2685⟩,⟨⟨(R u6 Z638 6),Z4036,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,Z2049,Z2807⟩,⟨⟨Z880,Z4108,Z880,Z880⟩,Z1536,(R Z2274 u112 112),(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3376,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1095 70),Z1724,Z2579⟩,⟨⟨Z525,Z3952,Z525,Z525⟩,Z1307,Z1889,Z2707⟩,⟨⟨(R u7 Z700 7),Z4054,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R Z2140 u170 170),Z2847⟩,⟨⟨Z913,Z4125,Z913,Z913⟩,Z1571,Z2329,(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),Z1760,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z566,(R Z3977 u63 63),Z566,Z566⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1947 70),Z2761⟩,⟨⟨Z749,Z4070,Z749,Z749⟩,Z1491,(R (R Z2191 u59 59) u171 171),Z2890⟩,⟨⟨(R Z973 u148 148),(R Z4143 u112 112),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1592,Z2365,(R (R Z3181 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 Z3256 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1013,Z4163,Z1013,Z1013⟩,Z1633,(R Z2429 u112 112)⟩,⟨⟨Z451,Z3866,Z451,Z451⟩,Z1196,Z1828,(R Z2673 u60 60)⟩,⟨⟨Z612,Z4022,Z612,Z612⟩,Z1392,(R u71 Z2004 71),Z2792⟩,⟨⟨Z849,(R Z4094 u112 112),Z849,Z849⟩,Z1522,Z2252,(R u57 Z2918 57)⟩⟩,⟨⟨⟨Z188,Z3317,Z188,Z188⟩,(R Z1054 u69 69),Z1695,(R u57 Z2497 57)⟩,⟨⟨Z484,Z3932,Z484,Z484⟩,(R u57 Z1232 57),Z1849,Z2689⟩,⟨⟨(R u70 Z664 70),Z4042,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R Z2063 u112 112),Z2818⟩,⟨⟨Z889,Z4113,Z889,Z889⟩,Z1545,(R Z2299 u173 173),(R u123 (R u121 Z3028 121) 123)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3384,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1102 70),Z1731,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z550 u140 140),Z3959,(R Z550 u140 140),(R Z550 u140 140)⟩,(R (R Z1319 u89 89) u122 122),(R Z1901 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4058,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2156,Z2854⟩,⟨⟨Z926,(R Z4129 u60 60),Z926,Z926⟩,Z1576,Z2335,Z3096⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3602,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),Z1773,(R u123 Z2638 123)⟩,⟨⟨Z574,Z3985,Z574,Z574⟩,(R u123 Z1358 123),Z1952,Z2766⟩,⟨⟨Z758,(R Z4074 u60 60),Z758,Z758⟩,Z1496,(R (R Z2196 u59 59) u171 171),Z2896⟩,⟨⟨Z978,Z4147,Z978,Z978⟩,(R (R Z1612 u64 64) u160 160),(R Z2377 u112 112),Z3199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3207 u122 122) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z987,(R Z4152 u63 63),Z987,Z987⟩,Z1617,Z2383⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3635,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1163,Z1795,Z2648⟩,⟨⟨Z579,(R Z4009 u60 60),Z579,Z579⟩,(R Z1369 u89 89),(R u7 Z1976 7),Z2780⟩,⟨⟨(R Z789 u112 112),Z4080,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1509,Z2223,Z2904⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3294,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,Z1638,Z2437⟩,⟨⟨Z460,Z3908,Z460,Z460⟩,Z1207,Z1834,Z2678⟩,⟨⟨Z622,Z4028,Z622,Z622⟩,Z1406,Z2022,Z2800⟩,⟨⟨Z860,(R Z4099 u60 60),Z860,Z860⟩,Z1529,Z2263,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3327,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1071 6),Z1710,(R u57 Z2506 57)⟩,⟨⟨Z496,(R Z3938 u63 63),Z496,Z496⟩,Z1286,Z1866,Z2694⟩,⟨⟨(R u70 Z674 70),(R Z4047 u63 63),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1426,(R u57 Z2076 57),Z2837⟩,⟨⟨Z897,Z4118,Z897,Z897⟩,Z1563,Z2317,(R u123 (R u121 Z3039 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3422,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1118 7),Z1743,Z2594⟩,⟨⟨Z557,Z3966,Z557,Z557⟩,Z1328,(R u6 Z1924 6),Z2753⟩,⟨⟨(R u71 Z726 71),Z4063,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1483,(R (R Z2166 u105 105) u122 122),Z2862⟩,⟨⟨Z937,Z4135,Z937,Z937⟩,Z1583,Z2345,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 Z3243 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4156,Z998,Z998⟩,Z1622,Z2389⟩,⟨⟨Z433,Z3661,Z433,Z433⟩,Z1181,Z1799,Z2654⟩,⟨⟨Z596,Z4015,Z596,Z596⟩,Z1378,(R u71 Z1993 71),Z2784⟩,⟨⟨(R u1 Z795 1),Z4084,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2228,Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3305,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,(R u1 Z1650 1),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z469,Z3916,Z469,Z469⟩,Z1214,Z1839,Z2682⟩,⟨⟨(R Z630 u69 69),Z4032,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1413,Z2038,Z2804⟩,⟨⟨Z875,(R Z4105 u112 112),Z875,Z875⟩,Z1533,(R Z2270 u112 112),(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3372,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),Z1720,(R Z2564 u178 178)⟩,⟨⟨Z507,Z3946,Z507,Z507⟩,(R Z1293 u154 154),Z1880,Z2698⟩,⟨⟨Z682,Z4051,Z682,Z682⟩,(R Z1453 u157 157),Z2135,Z2844⟩,⟨⟨Z903,(R Z4122 u63 63),Z903,Z903⟩,Z1567,(R Z2326 u125 125),(R u123 Z3083 123)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3445,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1130 7),Z1748,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z562,(R Z3973 u60 60),Z562,Z562⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1941 70),Z2757⟩,⟨⟨(R u71 Z732 71),Z4067,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2170,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z949,(R Z4140 u112 112),Z949,Z949⟩,Z1587,Z2361,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3247,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1002,Z4160,Z1002,Z1002⟩,Z1627,Z2420⟩,⟨⟨Z443,Z3816,Z443,Z443⟩,Z1191,(R Z1824 u164 164),Z2663⟩,⟨⟨(R Z604 u5 5),Z4019,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1386,(R u71 Z2000 71),Z2788⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4088,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1518,Z2236,(R u57 Z2915 57)⟩⟩,⟨⟨⟨Z163,(R Z3314 u112 112),Z163,Z163⟩,Z1048,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨Z477,Z3926,Z477,Z477⟩,(R u57 Z1226 57),Z1846,Z2686⟩,⟨⟨(R u6 Z650 6),Z4037,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R Z2059 u112 112),Z2810⟩,⟨⟨Z882,(R Z4110 u60 60),Z882,Z882⟩,Z1537,Z2276,(R u57 Z2956 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3378,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1097 70),Z1725,Z2580⟩,⟨⟨Z526,Z3954,Z526,Z526⟩,Z1312,Z1892,Z2710⟩,⟨⟨(R u7 Z701 7),(R Z4055 u112 112),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1468,(R Z2141 u170 170),Z2849⟩,⟨⟨Z916,Z4126,Z916,Z916⟩,Z1572,Z2330,(R u123 Z3087 123)⟩⟩,⟨⟨⟨Z368,Z3545,Z368,Z368⟩,(R u71 Z1146 71),Z1763,(R u123 Z2625 123)⟩,⟨⟨Z567,(R Z3978 u63 63),Z567,Z567⟩,Z1353,(R u70 Z1949 70),Z2762⟩,⟨⟨Z751,Z4071,Z751,Z751⟩,Z1492,(R (R Z2193 u59 59) u171 171),Z2892⟩,⟨⟨(R Z975 u148 148),(R (R Z4144 u60 60) u112 112),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1598,Z2372,(R (R Z3182 u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3257,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1019,(R Z4164 u63 63),Z1019,Z1019⟩,Z1634,(R Z2430 u112 112)⟩,⟨⟨Z453,Z3868,Z453,Z453⟩,Z1198,Z1829,Z2674⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,Z1402,Z2005,Z2793⟩,⟨⟨Z850,Z4095,Z850,Z850⟩,Z1523,Z2253,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z189,Z3318,Z189,Z189⟩,(R Z1055 u69 69),Z1701,(R u57 Z2499 57)⟩,⟨⟨Z487,(R Z3933 u60 60),Z487,Z487⟩,Z1269,Z1850,Z2690⟩,⟨⟨(R u70 Z667 70),Z4043,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R u57 Z2067 57),Z2819⟩,⟨⟨Z892,Z4114,Z892,Z892⟩,(R Z1559 u63 63),(R Z2301 u173 173),(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),Z1733,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z551 u140 140),Z3960,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1914 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4059,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1479 u89 89) u125 125),Z2158,Z2855⟩,⟨⟨Z928,Z4130,Z928,Z928⟩,Z1578,Z2340,Z3097⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3611,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1153 71),Z1774,Z2639⟩,⟨⟨Z575,Z3986,Z575,Z575⟩,Z1365,Z1958,Z2767⟩,⟨⟨Z768,Z4075,Z768,Z768⟩,Z1497,(R u123 Z2202 123),Z2899⟩,⟨⟨Z979,Z4148,Z979,Z979⟩,(R (R Z1613 u64 64) u160 160),(R Z2378 u112 112),Z3200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477945 ok2477945)
