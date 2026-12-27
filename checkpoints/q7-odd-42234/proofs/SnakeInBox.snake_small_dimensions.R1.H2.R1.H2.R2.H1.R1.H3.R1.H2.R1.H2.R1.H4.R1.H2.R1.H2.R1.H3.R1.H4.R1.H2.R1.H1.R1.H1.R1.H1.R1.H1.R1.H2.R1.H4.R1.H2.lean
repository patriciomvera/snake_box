import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2476403 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 16980484317) (lf 548869) (lf 548869)) (node (lf 11342766243) (lf 15436128358) (lf 11342766243) (lf 11342766243)) (lf 140200686117051) (lf 69825364451359)) (node (node (lf 1302663) (lf 3178761) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 105563317338136) (lf 7315365933) (lf 7315365933)) (lf 1630403) (lf 59930162520101)) (node (node (lf 101715094462601) (lf 3326257) (lf 101715094462601) (lf 101715094462601)) (node (lf 11289668610479358230546) (lf 139653278580836) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 8707854109071898132676) (lf 16712016041)) (node (node (lf 8191210140627843104918) (lf 3506533) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576050203) (lf 8120967257) (lf 1144046262788341966))) (node (node (node (lf 1089541) (lf 140203773386943) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 12483354682) (lf 31339370061861) (lf 31339370061861)) (lf 35738222010417) (lf 17114587343)) (node (node (lf 1543675923) (lf 3490067) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 131952670539816) (lf 7449485359) (lf 7449485359)) (lf 15638143175) (lf 15369543845)) (node (node (lf 10404369013426501148690) (lf 3277117) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12819308711) (lf 13893198023) (lf 7584194605)) (node (node (lf 123708011454621) (lf 3441009) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 52233044189259) (lf 141303419363561))) (node (node (node (lf 1630343) (lf 141304358772929) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 16912539772) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728433) (lf 12986944728738332016672)) (node (node (lf 29139004497941) (lf 3490077) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 123157785346106) (lf 16040583343) (lf 16040583343)) (lf 6107537483) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (lf 35737953443865) (lf 15101206733) (lf 132507057823917)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 6510321755) (lf 203416228479026))) (node (node (node (lf 1417349) (lf 9482761497348356702400) (lf 1417349) (lf 1417349)) (node (lf 10994520702001000833058) (lf 15033573472) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624713411) (lf 9445746397716005191840)) (node (node (lf 10671562903) (lf 3227943) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 125358956118106) (lf 106114751783081) (lf 106114751783081)) (lf 5436448837) (lf 15638257893)) (node (node (lf 4228128799) (lf 3178841) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 6241853461) (lf 69826572574799)) (node (node (lf 125905424130211) (lf 10201636888) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 139103322218715) (lf 17249018041)))) (node (node (node (node (lf 548899) (lf 1153060608667254972) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 16644087928) (lf 15503532199) (lf 15503532199)) (lf 140200686117039) (lf 140202833862875)) (node (node (lf 1695903) (lf 3178765) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 126454038577176) (lf 12684992683) (lf 12684992683)) (lf 1892551) (lf 13134568226422340206660)) (node (node (lf 7969714099905612644488) (lf 3391797) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834789) (lf 139653412798566) (lf 33538661834789) (lf 33538661834789)) (lf 6376005711) (lf 7449976875)) (node (node (lf 53330676293663) (lf 3424615) (lf 53330676293663) (lf 53330676293663)) (lf 11584834533905444192282) (lf 1549304248956297240) (lf 1144045712428351662))) (node (node (node (lf 565253) (lf 1153061708313116862) (lf 565253) (lf 565253)) (node (lf 57728185999397) (lf 14630838362) (lf 57728185999397) (lf 57728185999397)) (lf 11806208975238511067168) (lf 53332690051161)) (node (node (lf 3422773267) (lf 3375385) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 102266661453876) (lf 4228243495) (lf 4228243495)) (lf 15638077637) (lf 13208364209916567371846)) (node (node (lf 102815008776339) (lf 3375425) (lf 102815008776339) (lf 102815008776339)) (lf 12752191654) (lf 16040714439) (lf 8389501005)) (node (node (lf 8265006124671624773776) (lf 3391859) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860085) (lf 50033349713947) (lf 132507057660081))) (node (node (node (lf 6198790635083801870468) (lf 141304224686305) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 10201735192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 141302345490653)) (node (node (lf 83417800140907063963435012) (lf 3277089) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 136351925076026) (lf 35737416622121) (lf 35737416622121)) (lf 12175256455500821782594) (lf 62129454243941)) (node (node (lf 10805813403) (lf 3244363) (lf 10805813403) (lf 10805813403)) (lf 11511308769138242387992) (lf 8855446076609906966672) (lf 1135039063399366828)) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 103916399665309) (lf 8389369947) (lf 2072805))) (node (node (node (lf 1679533) (lf 3219847) (lf 1679533) (lf 1679533)) (node (lf 95669055742114) (lf 15436226662) (lf 95669055742114) (lf 95669055742114)) (lf 5167947843) (lf 6913040483)) (node (node (lf 1237139) (lf 3424553) (lf 1237139) (lf 1237139)) (node (lf 132503030833321) (lf 138553095848026) (lf 132503030833321) (lf 132503030833321)) (lf 7315497029) (lf 132506789404841)) (node (node (lf 6375596055) (lf 3490139) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 1531274456747098132) (lf 7449927727)) (node (node (lf 6641602578041397330052) (lf 12080685108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564735) (lf 139103322218701) (lf 141303956185273)))) (node (node (node (node (lf 1597573) (lf 210015244632126) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 17046741118) (lf 15503581351) (lf 15503581351)) (lf 17114325179) (lf 15101321375)) (node (node (lf 270353) (lf 3293453) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 139648178307096) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 13134568226422339960868)) (node (node (lf 7969822190145161560200) (lf 3522869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 138555109113976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449731147) (lf 7449894955)) (node (node (lf 53330676293657) (lf 3391851) (lf 53330676293657) (lf 53330676293657)) (lf 855787295844155546) (lf 2040025) (lf 13577312605488510992464))) (node (node (node (lf 1613957) (lf 141304359002353) (lf 1613957) (lf 1613957)) (node (lf 89464347826474012186542088) (lf 15301927012) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744829) (lf 53332690018337)) (node (node (lf 10403094675) (lf 3490073) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 125356405981236) (lf 11879702695) (lf 11879702695)) (lf 1044953874766020804) (lf 13208364209916567142438)) (node (node (lf 837756402579759250) (lf 3522881) (lf 837756402579759250) (lf 837756402579759250)) (lf 12752044182) (lf 62128917192783) (lf 62129722662957)) (node (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 122610379350171) (lf 9445818464107210014896))) (node (node (node (lf 368669) (lf 141303956250817) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 141302345490593)) (node (node (lf 810733704834072708) (lf 3457315) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (lf 113263389532354) (lf 62129454243881)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 6107586627) (lf 1957999)) (node (node (lf 29140078370853) (lf 3473791) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 6510321741) (lf 2039929))) (node (node (node (lf 647185) (lf 3326211) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 16644186232) (lf 3288703019) (lf 3288703019)) (lf 13758931139) (lf 843875)) (node (node (lf 48930482233365) (lf 3195179) (lf 48930482233365) (lf 48930482233365)) (node (lf 8855234388183685070992) (lf 131956428636256) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738507) (lf 16175145189)) (node (node (lf 12819112095) (lf 3408225) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 14967054487) (lf 69826438291503)) (node (node (lf 8412526040113757855876) (lf 12885991488) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956063) (lf 1135030266232406172) (lf 208915598770268)))) (node (node (node (node (lf 1335443) (lf 1720444884026638398) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 11275395112) (lf 31338833174565) (lf 31338833174565)) (lf 17114325151) (lf 17114587355)) (node (node (lf 1319057) (lf 3244303) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 119858042454056) (lf 1433647) (lf 1433647)) (lf 13356277897) (lf 128108474179749)) (node (node (lf 50031738740763) (lf 3359035) (lf 50031738740763) (lf 50031738740763)) (lf 103916265447589) (lf 14027448523) (lf 1941613)) (node (node (lf 106113677910169) (lf 3342701) (lf 106113677910169) (lf 106113677910169)) (lf 103366643761306) (lf 15101272217) (lf 13577312604388730732592))) (node (node (node (lf 581639) (lf 141304358969569) (lf 581639) (lf 581639)) (node (lf 101716705222823) (lf 16107233392) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 12986944728738600517712)) (node (node (lf 29138736029715) (lf 3244315) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 138550545711156) (lf 12819226795) (lf 12819226795)) (lf 1044953874766020744) (lf 128108608413863)) (node (node (lf 6241361947) (lf 3227973) (lf 6241361947) (lf 6241361947)) (lf 66524816023605) (lf 14027448525) (lf 68726792429613)) (node (node (lf 3422871587) (lf 3219847) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 122060556427418) (lf 9445818463007429755056))) (node (node (node (lf 1286289) (lf 9482770506747171700928) (lf 1286289) (lf 1286289)) (node (lf 32438613270563) (lf 12886089792) (lf 32438613270563) (lf 32438613270563)) (lf 5033746499) (lf 141302345474257)) (node (node (lf 1252017190627065862) (lf 3227941) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 91882494649641645491191824) (lf 136352327729216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5436448843) (lf 66527500738601)) (node (node (lf 14832345237) (lf 3424597) (lf 14832345237) (lf 14832345237)) (lf 16711688377) (lf 6241804357) (lf 7584210991)) (node (node (lf 88253503491431971867082756) (lf 1106053) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472861) (lf 68725987057693) (lf 66527433523256))) (node (node (node (lf 9961593105864873607174) (lf 3482023) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 17046839422) (lf 3288703013) (lf 3288703013)) (lf 1026932878448541828) (lf 811043)) (node (node (lf 84628054252200188107210760) (lf 3522861) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3557187619) (lf 126459138850916) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 15638241449)) (node (node (lf 14966579355) (lf 3375461) (lf 14966579355) (lf 14966579355)) (lf 33539064487979) (lf 14497136790) (lf 140203907735759)) (node (node (lf 56628003266595) (lf 15033475168) (lf 56628003266595) (lf 56628003266595)) (lf 11732696719070832476190) (lf 53332690034719) (lf 1711436585126035516))))) (node (node (node (node (node (lf 286727) (lf 16980484285) (lf 286727) (lf 286727)) (node (lf 127004935774371) (lf 16107044869) (lf 127004935774371) (lf 127004935774371)) (lf 12953575599) (lf 12913153249393756454942)) (node (node (lf 1433735) (lf 3211529) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 119856968712216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15503777987) (lf 59930430971973)) (node (node (lf 119309428007061) (lf 3227955) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (lf 1695823) (lf 9150666052579048063144)) (node (node (lf 1318945) (lf 3539301) (lf 1318945) (lf 1318945)) (lf 11584834534455804051498) (lf 6510288921) (lf 1144046262788341934))) (node (node (node (lf 73733) (lf 140754603065566) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 12885426183) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238779568176) (lf 17114587295)) (node (node (lf 1812111379) (lf 3277077) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 136350717116456) (lf 3154468903) (lf 3154468903)) (lf 14564253833) (lf 1062977070777794724)) (node (node (lf 102815008792731) (lf 3277119) (lf 102815008792731) (lf 102815008792731)) (lf 12819308695) (lf 14966972619) (lf 8389501029)) (node (node (lf 123708011454617) (lf 3457393) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 51133398278171) (lf 141303419363505))) (node (node (node (lf 9739988966106397196292) (lf 141304224751857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128105521160357) (lf 17046683655) (lf 128105521160357) (lf 128105521160357)) (lf 106115288670369) (lf 12986944727638820388896)) (node (node (lf 1946361877) (lf 3522845) (lf 1946361877) (lf 1946361877)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5302214723) (lf 127558852591782)) (node (node (lf 6241361941) (lf 3342663) (lf 6241361941) (lf 6241361941)) (lf 66524816023593) (lf 16174948557) (lf 139104396091597)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 68725987057755) (lf 2072825))) (node (node (node (lf 1679493) (lf 3162371) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 15301640209) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 9445746397716005126304)) (node (node (lf 1253527) (lf 3309863) (lf 1253527) (lf 1253527)) (node (lf 132503030849705) (lf 126458467762266) (lf 132503030849705) (lf 132503030849705)) (lf 6241787981) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3359067) (lf 6375612447) (lf 6375612447)) (lf 106115288703129) (lf 5973254165) (lf 69826572574767)) (node (node (lf 125905692565667) (lf 11274616837) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401632412) (lf 123709890977949) (lf 16712016089)))) (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745419427) (lf 16912449541) (lf 11745419427) (lf 11745419427)) (lf 140200686117023) (lf 123710025195679)) (node (node (lf 1695919) (lf 3195149) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 131951596797976) (lf 15906218155) (lf 15906218155)) (lf 13893165251) (lf 13134568226422340206628)) (node (node (lf 7969822190145161576596) (lf 3424565) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 136355548954736) (lf 33538661834773) (lf 33538661834773)) (lf 7449747535) (lf 7315677259)) (node (node (lf 35736342732825) (lf 3457383) (lf 35736342732825) (lf 35736342732825)) (lf 105016045559963) (lf 1843417) (lf 1974385))) (node (node (node (lf 1122437) (lf 1153061708313116862) (lf 1122437) (lf 1122437)) (node (lf 57728186064937) (lf 15033171975) (lf 57728186064937) (lf 57728186064937)) (lf 11806208974138999439392) (lf 53332690051153)) (node (node (lf 5570256915) (lf 3408153) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (lf 15638143173) (lf 13208364209916567371814)) (node (node (lf 120407194820755) (lf 3408193) (lf 120407194820755) (lf 120407194820755)) (lf 12752191638) (lf 16040845519) (lf 8389500973)) (node (node (lf 8265006124671624741008) (lf 3424627) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860077) (lf 12765570287955625001034) (lf 141303419314353))) (node (node (node (lf 237585) (lf 141304224686273) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 11274616849) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 123710025212065)) (node (node (lf 86321931657363) (lf 3293473) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 138550948364346) (lf 62125695688745) (lf 62125695688745)) (lf 120410416455883) (lf 66527500755045)) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (lf 11511308769138242289688) (lf 745555) (lf 1080994217999302828)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 6241869853) (lf 2072757))) (node (node (node (lf 918828892453732484) (lf 3227907) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102266259734699) (lf 16107044881) (lf 102266259734699) (lf 102266259734699)) (lf 6778560579) (lf 827491)) (node (node (lf 1302679) (lf 3457321) (lf 1302679) (lf 1302679)) (node (lf 132504104607917) (lf 139652607492186) (lf 132504104607917) (lf 132504104607917)) (lf 7315628109) (lf 16712016103)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (lf 136902151184553) (lf 1531272257321074708) (lf 8523735119)) (node (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356244511) (lf 139103322218653) (lf 1153058409375531192)))) (node (node (node (node (lf 1204359) (lf 210015244501054) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 10200743943) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866543) (lf 140202833862863)) (node (node (lf 401425) (lf 3326221) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 98967321215016) (lf 12684992677) (lf 12684992677)) (lf 14027382981) (lf 15906709733)) (node (node (lf 1269787) (lf 3178809) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 139654620758136) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989319) (lf 1630363545496207434)) (node (node (lf 87045020344130017658339344) (lf 3441003) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637226) (lf 1777817) (lf 13577312605488510992432))) (node (node (node (lf 73735) (lf 141304359002337) (lf 73735) (lf 73735)) (node (lf 89464347826477860678565896) (lf 15435874311) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691323553) (lf 53332689952801)) (node (node (lf 10403111059) (lf 3522841) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 126455917625396) (lf 12819243183) (lf 12819243183)) (lf 972891882010476680) (lf 13208364209366475784230)) (node (node (lf 981871590655615122) (lf 3547567) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 62128917192781) (lf 68727060930637)) (node (node (lf 3422855203) (lf 3252619) (lf 3422855203) (lf 3422855203)) (lf 68723839311925) (lf 122610245001371) (lf 8892402629997261095088))) (node (node (node (lf 630813) (lf 141303956119745) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 12482723857) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 123709890961617)) (node (node (lf 810733705035423876) (lf 3522851) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 62126769446953) (lf 125357211287616) (lf 62126769446953) (lf 62126769446953)) (lf 119860593524939) (lf 66527500754985)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 6107586579) (lf 7584211047)) (node (node (lf 55528357437477) (lf 3506559) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 8389402717) (lf 8121024600))) (node (node (node (lf 253959) (lf 3350935) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 16912449553) (lf 3020251173) (lf 3020251173)) (lf 15369543875) (lf 6913024067)) (node (node (lf 84628054144109948558278664) (lf 3244331) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8855301943827497320592) (lf 136354475212896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15906480331) (lf 132506789388457)) (node (node (lf 14966595743) (lf 3440993) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 14966907031) (lf 140203907735783)) (node (node (lf 1368103) (lf 14630469637) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 1826911) (lf 208915598770236)))) (node (node (node (node (lf 1597587) (lf 141304358887647) (lf 1597587) (lf 1597587)) (node (lf 31339370061863) (lf 12080021511) (lf 31339370061863) (lf 31339370061863)) (lf 9371810785588751483038) (lf 14967070879)) (node (node (lf 1450129) (lf 3260687) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 123156577386536) (lf 3288719403) (lf 3288719403)) (lf 14564335815) (lf 15906676933)) (node (node (lf 50031738707987) (lf 3391803) (lf 50031738707987) (lf 50031738707987)) (lf 12685090997) (lf 14027448519) (lf 7584194661)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 136904298930329) (lf 141303419363565))) (node (node (node (lf 1122439) (lf 141304358969537) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 16643981319) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171361) (lf 106389051217826615441096736)) (node (node (lf 1677893651) (lf 3277083) (lf 1677893651) (lf 1677893651)) (node (lf 16040452267) (lf 139650057355316) (lf 16040452267) (lf 16040452267)) (lf 1044953874766004360) (lf 131407143297191)) (node (node (lf 2214830101) (lf 3342661) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 15101206735) (lf 110016824881924623227781164)) (node (node (lf 3422904355) (lf 3375485) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 120960977551514) (lf 811091))) (node (node (node (lf 1417361) (lf 9482770506747171569856) (lf 1417361) (lf 1417361)) (node (lf 3959791659) (lf 14630469649) (lf 3959791659) (lf 3959791659)) (lf 5570617411) (lf 123709890896033)) (node (node (lf 10268893331) (lf 3309861) (lf 10268893331) (lf 10268893331)) (node (lf 91882494649641645356941328) (lf 138551351017536) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 5167996997) (lf 66528037642281)) (node (node (lf 14832607389) (lf 3473749) (lf 14832607389) (lf 14832607389)) (lf 12416524441) (lf 6241804309) (lf 69826572574823)) (node (node (lf 88255274378863047984037892) (lf 1089553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 8389369933) (lf 66527433523256))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 92369177608216) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 1876069)) (node (node (lf 84628054252200188107194376) (lf 3178801) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 16712081641)) (node (node (lf 12819095703) (lf 3391845) (lf 12819095703) (lf 12819095703)) (lf 33539064487963) (lf 122060287819926) (lf 140203907735727)) (node (node (lf 10846892702916925472774) (lf 15301640197) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12953575611) (lf 69825498701903) (lf 17249050845))))) (node (node (node (node (node (lf 286739) (lf 16980353213) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 16107217008) (lf 11745435815) (lf 11745435815)) (lf 12953575583) (lf 15101321435)) (node (node (lf 1695879) (lf 3227913) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 123155503644696) (lf 11879686315) (lf 11879686315)) (lf 1695943) (lf 57731139018789)) (node (node (lf 101715631349897) (lf 3277107) (lf 101715631349897) (lf 101715631349897)) (node (lf 33538930286643) (lf 136354877866086) (lf 33538930286643) (lf 33538930286643)) (lf 5436465227) (lf 7449976931)) (node (node (lf 35736342749209) (lf 3359079) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051482) (lf 8120901657) (lf 1080995317645164718))) (node (node (node (lf 172037) (lf 140754603065534) (lf 172037) (lf 172037)) (node (lf 57727649128485) (lf 12886007872) (lf 57727649128485) (lf 57727649128485)) (lf 11806208975238779568160) (lf 9371954918371161129118)) (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 138549740404776) (lf 4228243499) (lf 4228243499)) (lf 15637995657) (lf 1892455)) (node (node (lf 120407194837147) (lf 3309887) (lf 120407194837147) (lf 120407194837147)) (lf 12416508055) (lf 16040714443) (lf 7315693645)) (node (node (lf 7084274890716363292816) (lf 3482023) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 52232909905995) (lf 132507191877809))) (node (node (node (lf 9740061023700435124228) (lf 141304224751841) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222793) (lf 17046757502) (lf 101716705222793) (lf 101716705222793)) (lf 7121298999747529801888) (lf 123710025212121)) (node (node (lf 3556974613) (lf 3178785) (lf 3556974613) (lf 3556974613)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (lf 6107553867) (lf 130857387475110)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (lf 66524816023577) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 139101174472891) (lf 53332555816989) (lf 2040037))) (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 15302008932) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 9445746397715736690848)) (node (node (lf 10671546515) (lf 3375401) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607919) (lf 131956025983066) (lf 132504104607919) (lf 132504104607919)) (lf 7315529805) (lf 136905372803303)) (node (node (lf 4228112411) (lf 3391835) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 6241689621) (lf 8523735143)) (node (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 139103053766861) (lf 16712016057)))) (node (node (node (node (lf 1204357) (lf 69826438225983) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 16912523388) (lf 127005338427555) (lf 127005338427555)) (lf 12819325103) (lf 15101321423)) (node (node (lf 927837191354318982) (lf 3244301) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 136349643374616) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 13134550210374361710628)) (node (node (lf 7969822186296669536392) (lf 3473717) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 138554572243056) (lf 29140480991253) (lf 29140480991253)) (lf 5302214727) (lf 7315677227)) (node (node (lf 53328528777241) (lf 3539303) (lf 53328528777241) (lf 53328528777241)) (lf 103916399583387) (lf 16711950553) (lf 62129856913489))) (node (node (node (lf 1220741) (lf 140203706269886) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582308) (lf 15033491552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691421873) (lf 53332690051105)) (node (node (lf 82814444134824463330082835) (lf 3424537) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 15637979273) (lf 108202919607636519910162470)) (node (node (lf 120409073901723) (lf 3440961) (lf 120409073901723) (lf 120409073901723)) (lf 12349390998) (lf 8781650092566125297862) (lf 68727060930661)) (node (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 12765570287955625000986) (lf 132506789224625))) (node (node (node (lf 368657) (lf 141304224555201) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 141302345490641)) (node (node (lf 99516071190675) (lf 3359011) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 139650460008506) (lf 62126769446959) (lf 62126769446959)) (lf 120410282221763) (lf 57731273498665)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (lf 12953526453) (lf 680003) (lf 1135039063399170220)) (node (node (lf 55528088969251) (lf 3408255) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 68725718605901) (lf 1876149))) (node (node (node (lf 253969) (lf 3260675) (lf 253969) (lf 253969)) (node (lf 102266125508770) (lf 16107315312) (lf 102266125508770) (lf 102266125508770)) (lf 6778626117) (lf 6778806339)) (node (node (lf 1253401) (lf 3522857) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 125359358771296) (lf 132504104607913) (lf 132504104607913)) (lf 14027432139) (lf 136904835915945)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 1531274456344330260) (lf 8523735087)) (node (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956091) (lf 1008927827197264028) (lf 2072701)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 10201653272) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 140202833862815)) (node (node (lf 663569) (lf 3162383) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 102265856147496) (lf 15906349229) (lf 15906349229)) (lf 14564253893) (lf 15638241477)) (node (node (lf 32437673631771) (lf 3211577) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464594523139899412) (lf 139654889193596) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731143) (lf 1630363545496207402)) (node (node (lf 87046200935750735069642768) (lf 3457387) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637210) (lf 16711884953) (lf 13577312605488510795824))) (node (node (node (lf 188423) (lf 141304359002305) (lf 188423) (lf 188423)) (node (lf 97318121824421) (lf 15436144742) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744817) (lf 53332555800657)) (node (node (lf 84672462880915) (lf 3162395) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 1044949476048404616) (lf 131407277777095)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (lf 35737953542185) (lf 12396644407632502292496) (lf 68727060930605)) (node (node (lf 6644080675) (lf 3449251) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 122060556427466) (lf 9445818464107209818288))) (node (node (node (lf 630829) (lf 141303419248833) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 12483436602) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 141302345474265)) (node (node (lf 1237015) (lf 3178789) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 126456722931776) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119860593516738) (lf 66528037642341)) (node (node (lf 14832378013) (lf 3375445) (lf 14832378013) (lf 14832378013)) (lf 12953526441) (lf 5973368901) (lf 8523751535)) (node (node (lf 55528894308389) (lf 3539327) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 6510321693) (lf 8121024568))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 16912621692) (lf 4094009387) (lf 4094009387)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 84628054252200188107210772) (lf 3309867) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855301943827363070096) (lf 138553498501216) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14027432133) (lf 16712016101)) (node (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (lf 34638710399019) (lf 14899937478) (lf 132507192058063)) (node (node (lf 56627600613411) (lf 14630821978) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705567) (lf 53332690034767) (lf 208915598639164)))) (node (node (node (node (lf 1597603) (lf 141304358887615) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 12080701492) (lf 26940786663433) (lf 26940786663433)) (lf 1581121) (lf 140202699612367)) (node (node (lf 1712273) (lf 3293455) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 125355600674856) (lf 3288719399) (lf 3288719399)) (lf 15638077639) (lf 15906676901)) (node (node (lf 10404224882845128286226) (lf 3440955) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685058213) (lf 14966989007) (lf 8389533805)) (node (node (lf 123708011454623) (lf 3375473) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 16711884953) (lf 132507192107217))) (node (node (node (lf 1237127) (lf 141304358904033) (lf 1237127) (lf 1237127)) (node (lf 101716168335497) (lf 16644104312) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728441) (lf 12986944728738600517664)) (node (node (lf 1946329107) (lf 3391773) (lf 1946329107) (lf 1946329107)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (lf 1663051) (lf 130857454854342)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 16174948559) (lf 139104396091621)) (node (node (lf 6644129827) (lf 3391869) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 122060489179290) (lf 811059))) (node (node (node (lf 1679505) (lf 9482770506746634698944) (lf 1679505) (lf 1679505)) (node (lf 3959808043) (lf 14630920282) (lf 3959808043) (lf 3959808043)) (lf 6644392003) (lf 9445746397716005191888)) (node (node (lf 10268893331) (lf 3326245) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783085) (lf 139650862661696) (lf 106114751783085) (lf 106114751783085)) (lf 6241755211) (lf 132506789404901)) (node (node (lf 1302559) (lf 3490133) (lf 1302559) (lf 1302559)) (lf 16711622825) (lf 5570600981) (lf 62129856897103)) (node (node (lf 95119098552483) (lf 1187973) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 8389369885) (lf 17249018089))) (node (node (node (lf 1433745) (lf 3547567) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 98966247473176) (lf 4094009381) (lf 4094009381)) (lf 1468216364241534982) (lf 57731139264581)) (node (node (lf 101715631349911) (lf 3211569) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840803) (lf 136354743648356) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 136905372803241)) (node (node (lf 14966579351) (lf 3424613) (lf 14966579351) (lf 14966579351)) (lf 34638576115755) (lf 14899789974) (lf 140203773452495)) (node (node (lf 10847144907794593103878) (lf 15301910628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 106115691405487) (lf 69825498701855) (lf 17249050813))))) (node (node (node (node (node (lf 548883) (lf 139104127525053) (lf 548883) (lf 548883)) (node (lf 127005338443943) (lf 16643981317) (lf 127005338443943) (lf 127005338443943)) (lf 17114341567) (lf 123710025195727)) (node (node (lf 1433759) (lf 3326217) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 125354526933016) (lf 11611234469) (lf 11611234469)) (lf 15503843527) (lf 59930162274341)) (node (node (lf 6789122479188201341064) (lf 3375413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638579221) (lf 138553901154406) (lf 31339638579221) (lf 31339638579221)) (lf 5436465223) (lf 7449976907)) (node (node (lf 53328528793625) (lf 3408231) (lf 53328528793625) (lf 53328528793625)) (lf 11584825526706189451290) (lf 66526963769369) (lf 1144046262788145326))) (node (node (node (lf 303109) (lf 140754602934462) (lf 303109) (lf 303109)) (node (lf 31338833158153) (lf 14630469639) (lf 31338833158153) (lf 31338833158153)) (lf 11806208975238779502624) (lf 1843297)) (node (node (lf 1812127763) (lf 3277079) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 139649252048936) (lf 7449468971) (lf 7449468971)) (lf 14564335813) (lf 61029942616163)) (node (node (lf 120409073885339) (lf 3350935) (lf 120409073885339) (lf 120409073885339)) (lf 12819161239) (lf 14966972615) (lf 7315693613)) (node (node (lf 8264866511433774596240) (lf 3359091) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504349) (lf 52232909840411) (lf 132507057856689))) (node (node (node (lf 11342651529) (lf 141304224751809) (lf 11342651529) (lf 11342651529)) (node (lf 128105521225897) (lf 10200743953) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545776) (lf 123710025212113)) (node (node (lf 3557007381) (lf 3211553) (lf 3557007381) (lf 3557007381)) (node (lf 26941189365801) (lf 131953878499386) (lf 26941189365801) (lf 26941189365801)) (lf 6107521091) (lf 1908841)) (node (node (lf 85837127663781805736280084) (lf 3195211) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 16175079633) (lf 1135039063399366860)) (node (node (lf 93469629776035) (lf 3539325) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665325) (lf 6241869901) (lf 2039989))) (node (node (node (lf 1679517) (lf 3195139) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 15435874321) (lf 102816082649251) (lf 102816082649251)) (lf 1613893) (lf 9445746396616225063072)) (node (node (lf 10671546515) (lf 3408169) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766697) (lf 136354072559706) (lf 106114751766697) (lf 106114751766697)) (lf 6241755205) (lf 16175145191)) (node (node (lf 6375596059) (lf 3440987) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 1531274456747098180) (lf 7449927759)) (node (node (lf 125905692598437) (lf 12080021509) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 139103053766813) (lf 16711884985)))) (node (node (node (node (lf 1335429) (lf 210015244632158) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 17046683653) (lf 15503515811) (lf 15503515811)) (lf 12819325087) (lf 17114603743)) (node (node (lf 139273) (lf 3260685) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 138548666662936) (lf 12685025453) (lf 12685025453)) (lf 15503777987) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576584) (lf 3506485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782372) (lf 139654083887216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6375989323) (lf 7449894987)) (node (node (lf 53330676293661) (lf 3359083) (lf 53330676293661) (lf 53330676293661)) (lf 105015911211163) (lf 15101272217) (lf 62129856716849))) (node (node (node (lf 1351813) (lf 141304359002361) (lf 1351813) (lf 1351813)) (node (lf 89464347790445215167578120) (lf 15301640199) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691421857) (lf 53332690018385)) (node (node (lf 10134659219) (lf 3473689) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (lf 15638143185) (lf 13208337187768711561254)) (node (node (lf 120409073868947) (lf 3473729) (lf 120409073868947) (lf 120409073868947)) (lf 104465954029718) (lf 1712209) (lf 62129722662989)) (node (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 12765561280206010400794) (lf 9445818464107210014928))) (node (node (node (lf 630801) (lf 141303956250849) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 123710025113761)) (node (node (lf 702645114753925252) (lf 3424547) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62125695672361) (lf 119859653066816) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 679955) (lf 1135037413527748780)) (node (node (lf 55528894275619) (lf 3441023) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 68725718605853) (lf 138555109966004))) (node (node (node (lf 385041) (lf 3293443) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 16643981329) (lf 1417261) (lf 1417261)) (lf 11953940561512599404548) (lf 6778806307)) (node (node (lf 31338296188949) (lf 3162411) (lf 31338296188949) (lf 31338296188949)) (node (lf 7084346957107568115856) (lf 126458870415456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13758980293) (lf 15638257833)) (node (node (lf 10805829783) (lf 3375457) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 1531274456746983444) (lf 69826438291535)) (node (node (lf 8412526040113556504708) (lf 12885426181) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 1135028616763637916) (lf 68726792364093)))) (node (node (node (node (lf 1597575) (lf 1720444884026638398) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 11274616839) (lf 26940786663461) (lf 26940786663461)) (lf 17114325167) (lf 14967070927)) (node (node (lf 1187977) (lf 3211535) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 105564391079976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15637995717) (lf 15638241445)) (node (node (lf 50031738724379) (lf 3277113) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608667668) (lf 7449862223) (lf 1630363544824922154)) (node (node (lf 123705863954589) (lf 3539307) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844155546) (lf 16711950553) (lf 13577312605488242360368))) (node (node (node (lf 319495) (lf 141304358969585) (lf 319495) (lf 319495)) (node (lf 101716168335525) (lf 16107044871) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744801) (lf 53332287299617)) (node (node (lf 1220629) (lf 3195163) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (lf 1044953874094915720) (lf 131407277777063)) (node (node (lf 1946378261) (lf 3195205) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 12396716465226540220432) (lf 68726792429645)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 999920078253801626) (lf 9445818464106941382832))) (node (node (node (lf 9887797121271134814212) (lf 9482770506747171700960) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3154485291) (lf 12885426193) (lf 3154485291) (lf 3154485291)) (lf 6644342851) (lf 123709890961569)) (node (node (lf 10256524826167014998022) (lf 3195173) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 91882494582086001678942224) (lf 131954281152576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1679437) (lf 62129454227497)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (lf 12953526425) (lf 5973368853) (lf 7584211023)) (node (node (lf 55528894341157) (lf 1089543) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 68725987057741) (lf 8120893496))) (node (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 17046683665) (lf 7315234859) (lf 7315234859)) (lf 15369609413) (lf 811075)) (node (node (lf 84628054252196339615170568) (lf 3457325) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (lf 34638710399003) (lf 14899937430) (lf 132507192058031)) (node (node (lf 56628003282983) (lf 15033171973) (lf 56628003282983) (lf 56628003282983)) (lf 11732417495893935505438) (lf 69825498701915) (lf 1711436585126035516)))) (node (node (node (node (lf 873787397950718084) (lf 141304358756543) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833174537) (lf 12482723847) (lf 31338833174537) (lf 31338833174537)) (lf 35738356228145) (lf 140202699612319)) (node (node (lf 1204243) (lf 3326223) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 126455112319016) (lf 4228259887) (lf 4228259887)) (lf 14027382921) (lf 130307497435301)) (node (node (lf 10404368998033204142098) (lf 3522875) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 16040730831) (lf 7584194637)) (node (node (lf 123705863938201) (lf 3408241) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026805) (lf 1794139) (lf 132507192107185))) (node (node (node (lf 1368199) (lf 141304358904001) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 16912449543) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 12986944728738600452128)) (node (node (lf 3556941843) (lf 3440925) (lf 3556941843) (lf 3556941843)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (lf 5167996995) (lf 130857454854310)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 132506252353743) (lf 132507057823949)) (node (node (lf 87650737709102135901454371) (lf 3416479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187765) (lf 1810525) (lf 679987))) (node (node (node (lf 1286277) (lf 9482770504547611443392) (lf 1286277) (lf 1286277)) (node (lf 3959775267) (lf 15033171985) (lf 3959775267) (lf 3959775267)) (lf 13356277955) (lf 8302034753247350751392)) (node (node (lf 10671562903) (lf 3211559) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (lf 7315497035) (lf 136904835916005)) (node (node (lf 2214846491) (lf 3539285) (lf 2214846491) (lf 2214846491)) (lf 16711622809) (lf 6241853509) (lf 62129856897071)) (node (node (lf 99517145063587) (lf 10200743941) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 123709890977997) (lf 17249018073))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 13893165251) (lf 59930162520133)) (node (node (lf 119307817394327) (lf 3309873) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840787) (lf 138553766936676) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 16175145129)) (node (node (lf 14966841503) (lf 3457381) (lf 14966841503) (lf 14966841503)) (lf 34638576115739) (lf 1777753) (lf 140203773452463)) (node (node (lf 96218610196643) (lf 15435874309) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 69825364451407) (lf 141304224653533))))))
set_option maxRecDepth 524288 in
private def p2476403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c5c38a84df099133163918b3699871c6465ec6ff0f71327e060831090cb15fc4328c9f197a2962660c6cb0fb132fe19c82f7073e0c3a65ec7cb14a21f0c63c8a70970f027404d8831170d222644480569977101c4124cab813a026c36386d51955327e432857f0f9229943e18a710136025c3e986c70db21b2c5268c9f14d132a63aa8a6c90cb32a43e28a710f9a29442bf859310c932d619987d6995332a42c88a70996703142b44ca994ea2994391805d00b61d3c6598a610ba6027404d8099012e1f443e787f1137621fc4e48cb10d8e32a436c86cb0daa29345348a6d0f661d443b98a7910b620441b083e904a60c7444f4cb399761f345288cb50fbe32cc5384cbb997632d43ef8a710afe299436a8a6d0b3221545248c2914b132ee65a87df196229c265cc2fb10c532de1f48392996b32d42cb8a7097532ea43444cb5996232a43e68a51196715fc2cc8865989e2922431c86510c532c62bf87d2995f26f4656c7230fe132ae3dc8a6c99531b1c04d8a6519121b545364ca787661fd2652c0c50621328e12d825f0b5a16ac08b811b098e13045a2481587da20524a2c9b712890f8623084ef08f10f7e1f0806507bd3286189831506660e742274c2d8a8a30b264fc355193b08241284bab87b22eaa64dc777041a1afa64cc3550651325e0d085eb0cc1325636884891609324e27f806b0bd61d3a648c48f0d7a15f43bb877501d60232647c4fb08f132363bb87b69917026404e8a610b1a1992644c05b00ba02743a787b8990f17dc5734b518b7a16d42be80b30bce04c224dc577093615f24c7c5e716a116963fb89bb10fe263c4d387130b4a1f02415c4090ef620aa642c407104d320e1b481a3021d32062cc866498ff121c35e4c7d8c1a197263dc2ed088d31e619c87d698ef1ee415a87ae98eb21d44b8863c98e707fc1274c71890a15e2637c201065931b63068c6b890a15ea634c4870eea1af2328c10f0ca215da633c047021d319639189fa98c7011c0864c6183e61afa62fc9790eb6317643f89c91031316e0f9832c98b31fc462bcb9f137531565a9880e98a72dfc4bc492380f20fdc44d899b1245314638e87f2989f0cfc3eb4bf78a122fda626c36117b1312e24484b8989312242be4c4785c211125e8c029004a2f4244fc36105da1112439c07910e6227a622c3a90709310e619880e98831d544074c3f92ae26fc4b84c3d92160e1443b891c98770e741ca4c398fc20caa61bc12f07351cfe39f806a91db21f44764c358ede203a474c9b511d130ce5cf89789863309c3fa4b998052009c5cc4c2f8e861ee2616c73f0f712fce3a18bf29857101c5dd4c29868a1f5a613cb2912153096594895898471d6c610c6690d51307e33486ae983b1cb43484c1b8ce21aaa60cc6690eb61b243554c1787f60caa60ac8970eda01e2609c2090d7d30462088394981f25ec4734c0d8c42302e3be88229813122435e4c0784122572602c80f18072e7c4b74c01804e009401180fb062e2ffe48488aa97fb07cc1984bfb857a02325a9cb5313912fe6484892a97ef142c4074909937e24225fac6050aed25ee4df897a97e71d1403548b192ee22c25f8cb8f10212fbe3ad881097db1d943594beb91f622d64db88b497d312242bc4be78ed620425f2c079023e225c45bc9b9116d2f8e39686c916f92f6e5ed890697c310f41ca4bdf8eca203a5eec3c507292f6e43f89c910252f66176844c97af14fc3da4bd58db61f62475c3a30fe921e643c88ea97a71f0448389cb134d2f462e9856e979f241c43f89c9101d2f363808bae97971dcc4124bc9891e15f25e3c52109a12f164df89bc9787170c43a89bd0fe92f06104832c977f12242bd4bbd8bee204a5ddc34d06552ee62a38664976f162c2bb4bb58da61f625d9c39f07052ec61ae832c922321f44884baf8b221faa5d6c2ed04a12eae1eb806a92bb0d3c196487b90f625725d4c56b12ff25fc4d2895a974f0c4c5d2c95d12ee243a5d1c9bf12ad2e865ab890c973f272c4e44b9d8c3215f25cdc5c30fe92e66334868c972f14fc33148e1936623825cac7c513f52e4e1c1891990fe24625c8c027004a0c4a5c7c9b5139d2e3624486c2928326cc4a04b8b8eca20425c2c34d17092e2623d86a8970f1dcc3db4b8587aa113a5c1c6eb0d852e0617b83a9061d2dfe4e5898496fb19a43454b7b853609825bcc45509b613242378945136e24d25b5c52916d52dde3bf852901192dd6335871b0e292dce33587230e252dc63358723166e1c4c5b7c9bb16db272c4c74b6b858202325b4c83710452d9e335871696cb1d4c5774b6384c60e5a5b0c77916bf20c44114b5d950a0314557498b934a262a597cb2f00152d6e20a862310592d6609785b896af21e44bf4b5590ce002a5a9c87f12a92d0e00581d716852d462f2806a969f225c5a6c057169721a44454b498ea61aaa5a3c865017e218e431800a968b002c5a1c05710c626dc4444b418daa1a2a59fc0790a6a2cf644a89b7129d2cee1df839496731cb459bc3b30fe52cd62448574966711fc598c4cf08c92cbe03c88671372225a596c89700f12cae3f88b2990ee2702593c35b021d2c96071857896471b3c3ea4b2189122c7e10486c2963b1b543ea4b1b8d9e1f4a58ccab30d9e2ad258bcb1715fa2c143648b0a962f2c5c57c86cf15f52c5e36586d51605) (ReplayFast.packedGroup 6 0x380e0ad85f11c0301a41f34dff89221b126fecd3b102137ee295851d0f6d37e63d8851f0f7137de02384b8932b26944ca4de78b1615d26f1c0470221242e4da890a932326fc4c8489782921122445cde70ed601e444b89b91116378c395872900ad37d623984649be705e41ca4df18a8a198a6f7c0b901e9225644a807885170a2c1344ded8c2620a26f5c60f104d37a62f9852f0c81379e2ec8de587761fd26f1c7f30fe20eec1dc85d700ad37862fe88129bbf050c188489180ae25ac4484ddd8f761a226edc1590cbd36a66d487909bb30684225486790ce002a6ebc5c31a5d2d2e02b8b4b11f924e64d98938926f26e449b4dd58e02374e2ce87ea9ba302c40a580d09b9f070c0f74dcd830611126e5c28704d137260e283929b8f170c3f84dc58e3a310462b87f29b871d444164dc18bee2f7a59ec537167a01e26dfc5470f7136f61ce84469b7718644164db982da05240d34db7830619026dac149072936ce233852f096534e63968daa930b34e44c24db190a636be38087ea9b5b21542a387b69b571e4c6d4c7f31b4f2f144cf4da5939e203a3a4c079112a220239fc7410e7d1d1e3a380690e9124f64db893c9b4708241944da18dae33d26cfc20f06611d2e03380650e952fc624386c2827b27044b985d90fea04f431e498997e226226ceca9b15e22bdc56082d307da108a6cdc5290f6536662078b6a9b2f0aec1344d958bd217ac0354431887a10c419443dd80ce01a41ee4d9382fe106a6c8c6cb0fa9363e20280df065526a64d487c097f700fc5fd4d8d8ef6104c4124d8b85c61dec3db4d898832209a6c3c1d51b0233ca6c2ca3d0119360e6078230912b26dc44a4d8197420c3a6bfc46109a1314e3548c530d1135f616887989af70bdc1874d7988220cc26bbc82f104535c6169879896571a244becb2b12f9348e364868899fb1fc4612856692b326d44ac4c8b936a25f22f6c5ed14e21f0c64548ad936a22b2645ca750bda29c432285bf1ae2189c2c68c8b1a52214c5248a590fba1f1c52883b3018a0cdc65389c1136a242c18b8cfd039233245264d1b8cd21b346914cab8e5a308c69e87f08bdb016402e85ed0be2191404e80991ae6346c53686450caa21542bb8a5901c6342452445ed8c8a17b443285768bdb038c52485ed0bc229842c087fb0f9220045c28a6519561f626bacd2114c135ce2c586649ae3016402e85f09adf0d542274d1b90ca191468d857701c629246b6c5850fa5359e3e48a649abf006c0598cea8bdb191404e8099012e016402e88651ace29942f685ef0cca21246af884d14da29c452c86d51a121f54524833319fe340c0884d6b8cd21d6c5c7c7c1101e2e3c4d54d699a0a203a657c9bf195d359e02c805d0f9217ba6b2c3e9065127264e589c91ac71d544084d1b813a025c36386cf1a3612e26b0c9d10f2e268e4d289a29abf21143324d5d949a0d9c5284d5b88ce159a6acc3ed1021355e38d8d529aab1bc43dc4d538cd61a2a44cc89900f12e161a2833f14b22e145284d51980618f2678c34719e229326a7c835190925d64bb897490ef21dc05b890b062135365b787149a9700641344d49890611926a3c01b025e33aa6a2c71d0f2526f61d487f490eb21d44de8ca69a8710444124d418df61eda69fc1c504d134f65bf89ba9a77272469cc9cb133934de62b87f49a6b1fc4699cc57101d34c636d87d490ff272443f89bb1a5f1c743f84d2d8c7a1fd4695cbc512e134a604c809701c6349e1af810e9a4b1d4c33886a89a0311ec5924c298b0e30a2679c1d516f9191602e80590c8a183c30c85ec8c8b34043228cf314c1348e0ea868c9a4316043e94cf399ee026c04b85810fa61f5c36383330f9233cc5324d1f8d8e302268ec7190d11346e2448a689a2f027404b84890dd6164425c4d0d8b022c6a67cc58319f1341e06283128c8b34043228cf69a0b273c654c9b51311191653c86451a0e29446548a591a1a345c6824d198b0a1f5a68bc099012e34560718357021d344e2c287d89a1b026404b8333067e3432687c70f101d32a63028a5d0a9619243228d010be616fc04e809b0672343c43f8963139216b4407881302261d441f483ed14aa0e5440387b51951341e32486451a0e3402688c0e31491343e6828955013a026404b87d50d8e12e425d857308ce042405b856c9a0f026404b8b8514b2341c6848d0d9492342e071810e9a1316146144d0786660d44682c7d70b0a2922681c05913ba038c07480ce970b026c04c8b849a03017402c85f10c0a17ba63ac39f0709269e43f89a70f81255e63a895699ff026404b8333068a043c5244cfd8f861f1453a8a650766075418b4cfb8f8e294267cc1910c7933de3e18a7099eb0b4c3c94c438cd61c6c3aa8c430d1533ce36c86cb149a32745344cf18136025c1998c9c99df083c3624ced841e1b0a675c4d10b7924c64ea842510fb21f44984ce98eca1aa2673cc250fed33965948ccc99c7085c3c94ce18fee2ca6594897c9993026c04b8cc899bf1b2c3e94cdd8d8e1f4a66dc7650d5533661a6844e99af1b643e94cd5841e071a669c5d30fe133462a6854f1689333e335872508da1a22666c7230fe52d56335871b0daa1a22433c9b910cd21a6434846b16a92d3e5a78078970f027404d805d00b61dcc5c3874f0f65332e13e8279085533261ae8252998f)) (q (ReplayFast.packedGroup 6 0x392e19d8ba7818a2e9c65942c785ee273c3e487c315fa2b9c2a58e4a8507046c08c845d139a24144ea8ca30cf21304262870b10ce218c4448b2d074a074416382829d1315342a7886287b30bdc5528a990a9617042fb87c315463a24407875107b22a745c78c41153e2a8436e8c0887b317dc40983ed152e0fa42c0854b196a0f62744c581139e274c4ac89750ad21f5c627863d016e0ccc53d81830b26038c0854cb38b0632ca743c0c514f53a162a9886a9d070d0c3ea4e8194ce28cc5a74e7f81c615da73ec6770aa2246a73dc1930c8539e60fb81f5165d39de65f8225084539765518e5d161539d616984229ce70cf43ea4e7186ae39be071832a9cdb0e94735c1d1061d39a616989be9ccf25144444e65901e3104731c765160539866208af09cbf21f44ea4e5d85a60cd42114b8f8ce21d945c74e5b8ea21eba72cc3f507e62d3a72bc11b168939566208aa09ca70254048864094bb297400b8013002a249a728c67115f1393e237800b1275393617b891a9c9719ac4674e4991f22db465187149c8f1f0c5524e458f862bd2721c1931c8321c44644e3f8016250a71ec7c315d138ee17b8ba31212246c1898d7b0cda19bc06380bf074a218c4448e398ba238de23685669c6b19c448d4e33867a1f5a712c66d1c4938c646281929c5f25644b34e2d920e38ae33589a697b70fb45ed89ca9c53389c561467d916e2cb21ecc5c113ca293440787510fa61b1c36a8aa107b225cc4ac88cf0cfa159a1ecc6390c7a14bc0c187af08920f645f94e278db23482712c66f165d388e711834306722a4a711ca97067a2aaa4e5c39f1395388657985c315cd387e3108623002d387628e85270971386e5038af3147629bc5858a8d0c7a18e40c681871c3314cc2988b4e894f129c25587b29c2f05e40994e1595ee170c5754e1382e6069a708c2bb057e071a707c20d0d8938366668afc9c171b9c35e4e09808200f42bc4cdb8ce2336a5eecbdd1b9f1c8c5804d878ea61c4a611c17902612f7651c8b00948b19ac391868894832c0456e83a3199928f64b18a398cd61a2251ac71d0e462bea518c6d70db62bf2514caed0b0e2a1a512ca2114521cb457685c315c126de4db8a250fe128b6074832a94532884512c7f307522abc2e18aac944326f43f8872d156128761d4872d13ba286661387f2942b019c09849f5808200fc36249b9838626e24eec1d5170127663648a9e936f26dc3f849cb85ee0cd40ea830e937f06441a0842a93730a1c0f449b79582170c55f49b583a62df24d9c6cd1b0d26c63648c22803f281400f49ab93e226aa4d4ca0d135126964fc89a4933728244cd4977942225da4b5c9e912d525a64f0896892cb28044b2496393fa258a4a5c9e51295251e4f68946924f27d449349af87f62f72046c9dd011900ee015803a935b00bc6e7404980560122021c08f008501160478044808700cc021404580660112046c9d90119005e00b808c802b005404640138026023200fca39003d26ae512801e9353290400f49a5945a007a4cdca3d003d25de522801e92d7287400f4969942a007a4b2ca35003d258e518801e9297286400f49479442007a493ca29003d020e041801e8103020400f40418082007a01fc03f003d00ee01d801e810b021400f403d807a007a02bc92700ad002e493800a9203249c48048dd924e2372443c927110d01e64b5807890df25ac437493392d6252a465c96b1195223e4cd888e90e3266c438486d933621b2461c9b3118521ae4d9886a91b326cc46c48a593662292442c9b31109247e4dc894691e326e447848d79372235a477c9b711dd233e4da88ce917f26d445f491b937e26a20a3c9bf028d24164df8964920726fc48d48a19396228247cc9cb12c50a0e4998282917b24cc45e489d9266227247bc933123d22ce49988b2913725dc44d40ad92ee02b2469c97712d123064d288c0837f26940df47c193621f02468c9af0f81233e4d587c0919b26b43e04301920a0c02461c90306010a0e47c8282918323dc14141bf91a206fa45fc8cf037d22f646981be914323340df4147917a051a44ec8c3028d226e4608146912722fc0a340ad914202b203cc89d00f1223e44d807880af224c02b488d911a015a438c88f00ad002e438800a90df21bc005486d90da002a435c86b001532ae3648caa98a719a46294c91802e3242689c33f1a25322604d8c8897db19c45f64dd586de37526ccc0411b31363e1ab8d8e99e71b34679482b907e20aa64ac6db1929325e4268c9696ef01045bb42d981260b6216bc09305ad0b6e04982da832702440c941958122065216ac09305a9076601381d883b7009c0ed40d9806a036206bc03501ad07ee01b81fa83fb00dc0fe447d807211f2237c02908dd2de60148b788a6b025429a40438046010a29bc0950a6d01160118044819300940644dcf850e373a647c5951a512dee0188c8e8a9302742a440cf805a033a068c02d01a10bc604d82f085df026c17742f581360bd20d2c099034906ae04c81aa809300ec024427184e22dea0d3c099034d2dae0208b6a81a700b406942f381360bca0f8c02f03e106a604c81a8842700fc1094479806211e20f7c02f03dd07ae01781ea83db00bc0f641e9805e07a26dcc0991b7137460168dd09aff13bc6bf43e180620f82703c58d0ae938160c883370849) (q (ReplayFast.packedGroup 6 0x11a4722c5fb1dad11a644a8469165906fe0df8e449e071b9c6044ef58ed6203a778c0c3017611a6444846910cd21a650689a70d1a0bf44344a0d8cde19b443341bf837e283457a496d873e0fb417b890712322e7c1c283831022204c0b382a70a2e180e439896d0c05283654d87c30f922bb47568af2858f1d5457841bf85ee0b1c0df8aa5162a3bc4547833b141a2b6c1f68bf8941b3bcc5888ef514193bfe7528cb31b6f15342a78866941b031417b833b0b3e3bcc5888db70622243c4588907173e246448688790b0629cc51f8a0d070a0e0c409881102ce0a9c2f985fb165a22dc77f80f501aa3c062c885769dff059c0c6862d023e153c72540a7814e0362506c33b14ea28341b983e906b21f14194832b15fe07cc06a80f50306112422682c5051e0ac411683e50d9a056c0a68b070b7616e4107817d0a463ae26dbcef5074a0e9c1ce80c50676160c5058a73147e0bdc1898907121e2e7c43d89750f8a2bfc6db8813102217f42fd87510c621dc43b18b07161a1b946044db7941629cc51f83e907ea0fcc31883590bf62fdc6db84489de7160c6274ef1954a3bcc19e8b11066a3bc456d4ef3954a3a745888ef315b63bf61f68efd13963a3a77ec907173e3bee4098ef98be63bde2ca8e7e9deb07547474eef86da3bba779ce9d16223bc61b68a751ddf1654753c7eb0d73363c07185770af20cac19686170d72100c00a8212837f0b1c0df8ea697f30e7c5fc4ea79d4e2a9a71dc9a712f21a2a0dfc7c3037e38ec5518581067e1f2453d8a9d19be2a7c776c0e317d13bae19f8ee99dce29ea71dc1bf06661f0c19e833506762b6471d8a8d1dce204c4e78a711412038c7378ee9080610141968ed51d1a083c2be86171d713ba66548edb01c6164c5f48579160a11ec3668c2097d3164c5f44ee78be63b7a76ac76516093a3610784911d7138ee546878f87d239ba24dc755161506fe3e1849b1daa3a740df42ab811e024c11941bf837e0fa41fa83f30556160c74642ab9dd238ec773880f0ed63ba471d8ee7101e1f2476d859f05562434483890f10f221ec4588975123229bc51d8b2d116e22544628899140e0bdc775878f00a20e94715854d0a9e047c4358ceb84b20e1a3c7c895129e22045968ea50c6233ac31c8053008614dc518878f04653bae20e80c7018a064c31e855b1c553b9e76d8a6f147629c45048a0705ee17cc2fd82ab120e243c48c887b11623b7c5468ceb04de0e944c785b90226096c1c34ceb818a22644528b2d1d4a18c4725818d0a9e036407a42ab85ee0c4c0628e8c837f3b6c77482f7037e15fc2c18a8d0556204c60ac5f31cfd0aae2bf89cf139a242c1898557123619a45828489164906fe7748e3b102620442f985fb0bfa29c450482f7182a3bac4838919037e09bc1d2898f070a044c2dc41bf9dd62434487887b120e246476d8a6f1476281c17b859f1dce15a43dd854d0a9e06fc1d38383054e226412f886a837f18c415382ab037e33aa775c2f706263b9e0628ec39dbe2a3260aca6f1476281c17b85bf0baa17442dc8113182a241c48c838507120e941538b4e982b29bc51d8a071cda305271dcedb14de28ec5388a09140e0bdc4e789cd1916242c71d83130f761574062868d151a1b1c36b86cd16163b0c5824c159d4a3052675c86d10d622ec44c811f19d53b6e3e48afc9d87164c2448e0b0d8615d463487770c36005475c4ceb854e0e22318c895165a2224752846d0add126e3e1849b1d8511a62a684690acd126e3e18ed51db617cc17b83ed073e2fe424d87191dce3aac4e589b3151a241c4848b0501c62464495857d070a3974247849102261d0c675449b85ee0fb41cf8bf90b3e1f0c76a88b910221d4476d85f31dd635ec484892b084a108c31882c505a61f5c5858a8d0f6a038c24d4eeb8f863b54774c1d51dcf1f2474e8afc9dcb15fc2c08ee39cfe2a32770c6f10f613b7e0718edd8b2615da76dc59f1172204c76cc3ed1d853b5e5fb8638917322e4761ce9d15b122e64e7890b1d7e0bdc5c889d510fa273448183ed073e3b0c2118385070635ec1888225036202fc690811f14763b3445c4ed59d3a2a8a647cc8f14913b4e3ad8ad49da31d5456b4ecf8f2208943ca4ecd9d8e21aa765c59109753b263c9879105963862763c54d0cee233a5fcc0c51c0a2fe41884ec58a42118c2684ec3873e06242124ec18f922a7275fc2f7074e3af606383109d7705cc2254eb9802e004c01f44df8e2a137c38b4eb78e5e14cc3c84eb5832618fa759cc4116151a460ea869097cb0a9c5f24c438dae310a758c5231afd0b1e1638e4595262abc55c87c3156e389c3e48ab0858f0b1c57a8e451d5f2bcc54d8ead0f922bb2756c33d1d571b643ea4e45858e3912754c8f713a90b1e1638aa7162a3a9e3e18ea19d3e2c4a71dc1d51c750f6633c8862858f0f6475082c69d4b17542e88b4c9d470cf4736c2f71cd93a861ec8e9f867a3a762c087d69d370c4c745c7bb0aba1a32163c2c715d22c442fb8e9b10260fa41f68e8b15b62a3c1ac8e6e9d37152c17b89cf119e19ac747c7c515fd0b1e1638e8f0bee3a4a74cc45708dd3a5e459898c9d2b072c0e88cd09d1f3a3c749c7c315cd3a461898ba50add3a3e40983ed07d21f0c56c8e8b1d1b39c45464e8b8b82152c17b833b018a32cc4aa895f11f224442d683770621) (ReplayFast.packedGroup 6 0x152c65985ab1e1214442c0889512260d2a785cd7b10d206fc19e833b1e163d1c56f8af3150a3be440985c91e4d3d1e7a58ae715063be47a1c5d31e913c9e62b89bc9e1735ec19d833d10d20bdc0df83f507e63c2c51589f714be2b7c5798a851df217242a589bd138226ec46788f9173e16ac2d6880f0a22046c5968a0d1e393c2e6bd833b066621a40df83e90ba626f44e089bb11f22e7c78585f7101e17dc17b8f0f8a963d1a785ce6f1505343e17b8ae71c42152c2fb89bd138226ec46788f9173e343c2d54d7b90d20bdc0df83a91e162a6c52589e3142e2a642e185f71e9626f41fa83f3138226ec48588f9173e35ec188880f0a9602fc46785ab036a3d0a785c869037e3c2c56f8f0f0b9226f479389c09e1f2b7c57982f7075217244de89c112160c443ea80c51e1d3c2e4348f0b037d38c67298e450c7a225409d8e309e170bdc1d48f0b1e9627cc5138a5b0ba626f44dd8919173e0e0c408881317ce0a9c2fe8b929e97170c2fb8f49937a315c4094c878ba626f44dd8b9f1d3a321c4094f0b9e160bdc2e989bd138226ec48588f9173e27747a285f70a96203c7a3c5ab0e1e233a7a2c7c515c13c2e1f983f505ee0ea42e98f0b137a16044e089bb15ce281c51d8a6f121623e45cf85f70a9635ec188880f0b56233c0e580bf1e87144422e8b2e9e8319a4366868c9e7f00544a54f3d911a236479dcccd03b53ce6737861b0c2e100c6c24f37802a266a721c1d1062937be3b58894897f0fcc1fa85fb101a2264596886b169a12fc39486770e2530062fd8e4517ee175c72186408c5b0fcc1fa82f70bf618b44478b2d180222ec4538b4d04ee0e1c08f80a71bdd3cd6071810c9e6735ec7368f3183962d12791c1fd04593c7e17b8e6d062221c405188bb023d21a60df886915ee29e45538c1d067a0cd419d8b1315ba3bbc5484c1d8ba626f44e0890b1d3a277458988b58f8a2c02434c1bf183a21a45308a9b1e4622d478f8f3110263c9c4e74f3185ee0ea40b38385123a3c9e48589dd1e3922d67918a9b14c2167c7938f1f14be27dc17b83a90eda22d44084f279e462a6c5308a5f13ee28ac2cf8f271e3f0cd419d8f1f15a13cbe17b89c11376233c48c871107053cb605f83149e4f0bdc1d48b9317ce22d64e789cd12162f144818ebf1cda26f41c285db1e4e22d44444b9385ee0ea4447889511763cb44de87f30bb617744448e6d04ee2e4c4834f2d85ee27044dd890b12323c9c1c24f2395362bcc786c33d1e193c461c1870910213c365798f11153521a62cf82f70752174c4de89c11376242c48c8b9f070a0e0c4088813054e17cc2fe85fb1dd63c342bf858310d2292c50b888f117615d4793848906662a7c3f5875b0df62a82434c57f054e27044858c8b13760bdc1d48f2306663bdc5238a1313be3c5c59681d50fd60c5436380bf0aae21a2791c90b05ee0c442ab8711119d3c362e989bd13762e7c40985fb0bfa20441d482f712320e0c1538385138a25d44e0890b12b2167c5e88f1b1e1a292c50b888f165a22ec08f80c7062a15a40d88db69e1b256478d88130bf617f42f98811054e242c2cf82f71e1a0cec77b8a4714263c8a795c0c706293c8e4478b2d11763c8a786c9591e36204c2fe85f310220a9c48582f71af63afc73683110396031477b8f0c9dd717ec2fe85f31e4a2a8c7758e9c9e4b167c7928f298afe16042c18ee29e4f0bdc75f8311017e047a792c5d3137a2704485895905ee0ea45e88f0b067a28ec5378b2d116e3c6c791c11f018e0c542b48f21839636da78dc54f017e15a2785c5d3137a27044ac8bd1138a25d44dd8b9f12160bdc1d48e9d1af63afc7368311147629bc0e580bf1dad30760df83ed1e1630745308a9b15a23c6c19d8f1f9dde2a1278dcf1b15353c763e28aec9e372b441ac87c515da28745788f158b223a9e37d87ea983b0fb41f983f50752174c4de89c1137627144ac890b173e25d460e8a4d152e3a9c78985831dde29ea789ca1713c6292c3e882f71c8a225459689130696031465983151b6e073c3e28a9c9d4f0fb454b82f7062203147898a7a983b174c4de89c512ea26ec5cf89c112160fb41f983f505ee0ea478a8333067630745408f1903aa0c5405f8ea70aae15fc4d387eb0cd21bac56a4ea793de288c52b8c8b1c8a3c6a60ecf1506760ccc2e989bd1382242c64582f707523c742bf8ea71e2e07543f583150d8e1bec2b18c1d15153a9e2bf8ea69e3b3c5419d83330ba626f44e2897513762e7c4e0890b12b2322c1f983f505ee0ea45e88e451e26291c5098b2d0f8a2a1c0ea8315017e28344678e8b0d8e2eba78dcb2d0b3a28343f588cf0d8e3a2a78ac5d3137a27144ba89bb173e2704485895907da0fcc1fa82f7075227745c88d7b1d7e39b418881cb017e031478a857f1e2e3a9c78cc7c515a53c5e3e28a869d4f0d646478ea69e2b3c5452b8a231dad3c567868f13991e3bba786ca4714263b5a785c3ed07e60fd41f487ed06e63c3454d8a4b142e2a8c54b85d30b0226f44dd89c5173e25d43eb8c4f06663c2c53d4f0d9e1a2bcc19e8f118fae1f542c28f0f8da62a147768aee9e1b0fa47838333067a0cec7378a8c9e173b9c784c63d101e18e40c1850b0892113444a828f118a0f9409a81929e0f174c4de89c112160fb41f482f707520c440628e9d1e0b2a347388ad89daf)))) (q (q (ReplayFast.packedGroup 6 0x18a471948b185ee0c441c28383017e059c5f246298afe39fa053c1bf014e18a407bc5f715323a7c57340a7837e029c07b862990260fb431489b7154918b61d38dde8c53204c1f68e9f136903de31480f715463b9c6278a7a81ef18b407b486989d62d32316c62911820cec2fd85fd0be616fc2cf82f71de62c445038a3b0b72044c3168811043a2b644258b0b0ec62cb475283a5187a39b2316cef31476281c2e885d5067618a431585fb101a0f6476c8ea510960e947368b0b121a241c48782cf13462464458862d0f2903de2f98ec30c5238ca053c59f037e21a40538a250676204c1f683f307ea203c17b8583018a03dc7798b11140e28ec56c884b16161d841ec88b716a20e940e88e6d1c96241c2a78db7123209641c38051023d2d4651d8a070676160c06280f701da386c4b9895912163bfc0e58312814f029c512cef31545088e17b83a7193d029e19d8583018a03dc05388111de62c4410e8ad91096126a10ec2f717f103de04a8091011e190c07d88ad12e5029e1f680c5067617ec17b8ef31622281c51d8ad907b2212c58580a712b2242c6598f210625029e2fd85fd07e63bcc51d8899114a03142c1833b01ee0e9c0c68ebf1126243c05388b101e903de2f985fd0bf60fcc7798a07141229c451d83d9123a08744d08973101a03142c1833b05ee0dcc51288ab130e03da10ec2f704de0e940e8898f1c9616e46db811319d503de51d8a07018a160c19d8b4d1c32385406a80eb01ee08745a88c950f2e3b2411184e91d2132565388a090d8e1b4458286bd19da1b0c15f85251d71087623d8c9509121e5c582821d0d61385651d8a070afa325438f8ec8944b0bdc5d189091e3639b418981cb1dad21a60df8869154a3ba440983ed136f2a5c4258e5490d306fc434881307da0fa4385881307da38cc4dacb1115b2212c75948c19c6629ba434cee71d3e2a32385c5811e0911767198ee71519087e70c8e7a837f06fc22e821f157518c61d587f304ee0e0a1ecc3f507e62cb21bdc63d0c72064c2728e4086ef1ce44da434988063d42113c81307e60fd43fa87f10c7239141d584e5169d087e5578a9306e6174c10f8aad0bee152c1138ab70692273c4e68bc5120a26dc3fa85ad0b560dec38588ce86932ab42a58aaf0bee174c5278a1b13ce0dcc409880f07d20fd41f983ed15561f1455883d9136e1fd41a482811e4e0eb41bb8a7d169a16b42c18b2d11f225bc72243d9938226ec47c85ad0b56046c1bf85111c4a233a1a4c359149e286c4f38373136e1fd451282811e4e0e741d68ab50892111c5a682e503322cb42818f50844f152c2fb85d31436279c2c08349044e273c4e689d3178a24144ba87f511d616b42d583ad023604641bd83d9119d0d261a38e9c844f17dc40983ed1c2a2aaa10fcf23156e087c4e68bc51de9087e7918ab7152621a41a48aaf0b060ccc2e98a4f1436279c77d89c1138627144e38c8b12b225d4722821f1022204c3e285f30bfa1db45588f49165a2254318894f00a6030c0c685690c861eec6db81cd0a6e1b5c396868a843f174c2c18e4512b2322c1a08aab0666293c50d89e707d20fd41f98b2d043e3bc43e2863d07562ac40c180ef03a61ce42268569058a36dc12c88c0843f286c1fa8a4f07e622644528b2d115a256464583411556160c2e989e70be63d347a383ad018606342b4889d0f761efc6db8381014e03cc113821f117d3bee7918f1486933c8c4348aaf14fa2adc2e98a4f13ce3c2477d89cd178a1fd43f888eb07560eb41a48f27169a2452791c869155e2a4c2c0834714fa1f4c3698eed156538561f48e7114f921a65578d7b156e385479189c11376271c6458959115a2e7c43e881110262f9c2f98ef714fa3d545558aaf0b0617f42f985d3149e286c54983590eda226445287c515623d247a78631955e17f42e98a9310d218c27aac3a31ea706442124631949e286c4f3876d0c613d465288013002e00544b54f239af63c5677a8ab690d32abc2fd85fd149e286c4f388689deb2abc2e988eb15560d643e28a211e2a2ad270ac5d3149e286c54983e907ea0fcc1f68aab06b23bd44e089c3137627144e38c8b12b222b44748b9f12ea38542c18e4511322254470894f1ea218f4407863903061124226839d058a3bc4785805503a61ce4460853704b21b5c3ad8f229de3174c2c1863d031a286c5278e451de22cb27a8ca1b07e60fd45278899114a160c1f68aab0ba617cc7a68f471e9f0eb4061818d113a029c07a4f4d86b23c2c7a4c1d30e7216442ba87eb09121b1c5be8ab29e8f286c5278b2d0ba63bc64f38b4d1e4e18c67858b2d169a22542c1863108da02ec7788a0d039a1a3a77ac3ed15560d641f983f507d2174c5278a1b13ce1fd43f8839d07560eb422481831e12160c7938b4d165a17ec31e896f173e3bd2793c7371e171f145584f0987da38565558a511dde29f26bdce9d155d21a63b68868983b1c8c5584869965a1ca45a6445d837e0ea417b88691af62a9c70a89bd1376246422e83831c2a26f44dd88f915d629dc5218a0f15ee30742a5833d06762c4c5488ef91945117655383e915ee3074199833b1cde2a421ecc45d0c7a064c1ec88c49af721a41b981bf0fda35ec7858a9b1496285c54c85c31e9626f41f483f507e60fb44e089bb138a2a5c4ac88f9173e25d42fb880f0666) (q (ReplayFast.packedGroup 6 0x223206bc051154e3a8457b40a78cee21aa050c0a101ad014617b81bf014e014451589f714be2a6c12c8af507520e944288ad107da0cd43c6881317ce20443b68761108627044dd89c71216246443e8ebf070a10940b38b510329210e52f8a2b137a17244b689cb1e391e3619a83a905ee273c4e689d512162f14481887d1d7e26f41c284250b92176c0af8f1e8ec30ea417b833b0326241c4888919138e0e144de81670b922e4a25fc90b06210e960df80a700a209645788af515360e9425f8ef91509142e1fa83f3112a253c2ed85dd1cb21cd416785350f2912fe19d8a1d1e390e9602880a7037e09641d2445783aa3cb450643a595ea0a0e1d48dc484b32a6c1b9884710862b4457883ed073e0cd44e48d9c80a3029c0df8283075201442e989bd138226ec4e2895912162e7c4ba8259102620442f98755154221446218a9684b30bdc1fa83f307da2a5c4288aa1188217cc77b8a7b018a160c7898310837b358c1d481bc843f0ea45508e55037b27345e28c5080a30a0c05381bf00a23d2c1d48e411e8617cc2fe85fb0ba626f44dd8b9f1022087c0de82f7137624641c182a7070a27044858e1b111e2cb445d8f2f0a9e36dc08f81cb1e5508a661389bc80a30ea417b83e907da01442e989bd1382242c0c98a8106be39ba0c9c33b1949014642880510be639042e981bd0326087e77b8a12837b3bdc52341938be617dc1d282f7075226f44e0890b1c3626ec48c89c3132a268c4ac880d0bf60fcc1fa83d9113222dc0c98229017e031c08f8387037a1cd416782590f2a36dc435862f119e115c2b341bd85ee26f44dd891907520fd406385fb07b222dc2fb80bf023e0e1c1f9888f119227044858e1b138a25d44e1899507da12fc10f81bd0aae233a1d2cef7151508a670d8315045208840e581d51b6e15a431787971c85064e17b83a91c362e041888e6d1d7e072c05f84be80ab309c18840519c820d6471880510b8626ec5cf880f05ee270447c8f0e80a30fa40288e6f1425014671889c512ea38644dd8b9f101e24644e0890b11d20fb41f983f507520bdc0c9805100aa07441d285d3017e142c1ec887311322f9445b8953110a238431f811f008614dc1c3875b059e1e3412c81fd045d142e3b0876f15163bb458141939c6227144ba8e1913762e7c40782f7075227044858e1b0ba6064c02980c7062a072c0ea850b1c960f62285c959126e36dc4678e990ad9064e40782f70752242c70d83ed07e60fd46008bc703aa0c5405f8557119e283446383d90326142c31f4c0198022f9431e4bc79c962f1c7214e7b8f8a28ba70cc5d31c3139de1ec8ec710cd392e3b08e438f8a2bea720c3a905ee0cec71889c112163292718c5d31379389616787350f25386e01280270629386604a80910c7d349e4de8d2b0c71343e1d48c50990f025470c4c43843a3bdc53d421d866e0872141c0a71c8e029c0df87c305062b6c1f68335043a3bf4547428390a22c3414189cf1952310c2f98851161a16442ba847b09122c1c4d88e8e98871f1457f81d518850a0e1418c871df22a3a64ac6eb1811321e062833b0be6214458682f70f8a164457f857503aa11ec62dc48906262c1c486898b136130f61f6839f066a0b4c21189c9939224a25fcc0e30b2a349a5e3cb2d111e3a944648bf8918b164459a470b91f225ba2e8c3ed1025146e28d8548874b0bdc1d28e4288bb019c5e3428390a2310458640f7987a16d2053c1bf014e1fb442d841d01ee2a8c57982830676343c57985d3137a27144ba89bb173e24644e0890b12b20ea417b845d102620441c2838317ce17cc2fe82a71e4911765468a6f1476281c57982f707d20fd41f98ee70e1638c472283150ad23c841ec428395e60ea417b8f07190e174c4de89bb12322e7c1c2838310220a0c40940f781ee3c3454d40f7837e029c3f688570f16216c20e8e9d067a0cfc5258a1714f6174c2c089bd137627145cf89751dce03da141c2a71dd503de40983f307ea391431c863d112a23144a7819300a614da053c0a71d5e2bd2053c0a7037e32545518b1101ee0ccc19a833b15b22a344258ee7050611722acc54b171d11765468ad916162c143ad89cf19521742141ca6f1476281c55189cd120a0bdc22e8ae70a96170448d85c5050511765468ad914e23ce462d40f7837e029c64a8a6f1476281c55189cd120a273c48582f71d7e117407b8ae70a96170448d82838b560a0c2d6445d814e06fc64a8aa316220bdc2ac85f31c2a3b940df80a7192a0bdc5518b110ab2385422e4c5b81c60d5c5388a091cde15f46c7832d08063a3245cc48f13351566551859f1172212c58589cf12163afc65482f71c362c143ad8559151a17461ab8b0b15462c1436880e30ce2316c355455994de28ec50389d312ea273c4858959018a160c18985d1171e3a542ac85330c71386e55182f71c2a3bb45464e15939e242c062831303aa3b6a2e8c56f0ad6174474a4c95992a3a7c5524c959d3e34842c087d71c46212c55086d51d8117162e28c949c0b19ac57e4ddf873e3812675c39f1ced327e33b891a992b045c2d64c3d82f216ea5fcce191d692f960c98b51911e2322512c2110d8926de10583288c5b0bdc31648c18eaa2b92053c1bf014e2bd457988c110260fb4568884b1cc1230654d88c10b0a38ca4dac6e11811230654285f31536) (ReplayFast.packedGroup 6 0xc441c1838510222f9c0e580bf02ce0a9c76688988c630ea44de87f30bb6177417b863112163b1c18880bf1e6518c648e89cf1e2115862cb85608507165c1418630969719cc46747958f8a298a318c3a905ee28dc5018a6b14da158440989cf139a2f1448189bd0fe618c41c28795066a0cec56b8a8b10a617247778ae48f2b04e4275888d12160ea417b8b810622072c0518ecc8ac329ac50183e907e60fb456b835910a61fac3e286c706522bec0f9856106762a2c0d1844d08920ac414782f08ac307541d489dd121a244443c89c7045a26f43f9827b188617742ed8b4a86f703c40df85610b160dea115c79104561e524e4c72d0f210dee4e483a906f624444e38c5086f70dec2f983a905ee064c77149c9961627245aac57f1c652726585833d0be61f543698b35160515864e480f105060ea417b8b0b067a2d5440989cf139a242c5e283111c6615844de4b5587d238cc2c28e7115152d1e4dd88f90b55157647b89c681e303c42ae8e4691d321ec46848cb866e32922aec0f1037e157446587c3161a30f456d48cb8be60bdc3e18b0d0b2e1f1457f81d50aea11ec35c8a8f0676031462d46b990a6068c1b68665093a1faa336c6d711d11576078855d0f862c3456d83351ac1157607881bf0f86165c11787c515fe1b5c42982f71882273c4e68c8b1216385433681d514ea246c346854b0aba2ba4189833306761fac35c8a8e8cdb07545058a73147e19a4336866f160e2d1c37583330fd508be3e18b0c81e306fc313822f15462a845aa8a971c460fb46b1839f05ee273c4e689d51216240c43e8cbf06222c743eb8383070a10940d88273026e057c07881db032a232c46d4b55845e2a940df884d15422a8c50b8a4b05ee189c1b98b550be6162c1678a990bfe18043e48a9d0daa152c3aa866b0e36246c4d3899f139a25e43c88ca1199e2cfa720c94f0a692d5655082f70f922a7436a8c410cd6273c4e6891b19162d542aa87d29c7718443068eb89c332d546e2cc331881355e5ab88cc99c700cc01b8a2f03aa08c265ac09501261e5a650c3f3192f1d8c4084bc7855607545314a4183460d5c22446459482026404e86450ccd1e8e0d1858f1a2908be1178bc70f45272667589c91616358456c49c999d634c46758ad707da3a0c40989cf13aa242c4e4422f996a0bdc0df8373045e17cc671837b1622162c3e48afd146207541678ae70a9619ac38d8e3a859f325c2f082cf0b72067409880b317e902b62a582f7017e046c0564a418132027433248e983aa355a3ccc23304620a7416c422f996a338c3d182f7037e37141bd8a8d0346166462089cf13a2322c474890b13460b3c573854b119e08bc5c78b05136a122437086c3057e1e1c306853b0cc90b3e2f086050cc108be54681a314de28ec5388a09140e0bdc3138afd1462075433686690cde38545a38333074e0b3c5a688891106237c4a88863008602fc6508315058a0e74117844903fa0fa403b853514810b3e13782cf0e6236543cc852f0ccd0e9e17b83a71e552d1e17b8e6d1d7e0c4c5a388889c2b11b439786909b8b371419d82f70eaa38544074dcd8e361a226e2c33b1a61338e5858ce3161936762e385669ac30fb46b08d7b9cbe204a65ac1bf196a21645e3cbc719d70cf419a8ad8978f33ac6bd87551022275443e8d31178d35ee1f6837b15b135861cf8e7499d72c2c671c33d1d561f2457d49c990fa272265ac84d0f4530062c58b34978f2b641cf8e5c93932c2c6758ad68f472c44586837b867a34c20dfc1bf01ae2aec55789c906f61e8c60085f310a22aac1f68bc70b2220442ba84890f1930064288aab07da2abc4098bc790a22aac4e68bc50ba623aa506c4250442109a3d1c37b13921fb406b8abb037e217455a87a30be62832520c763059629025c9c5d9075a1fd2506c5910aea15dc23d8489090a1204559875b141a0fa41ac80eb01d23d444db896a8f47272406b8ab506f62aec3d18aae944330643968ce316f91e8e3aa880f139a2f142e987c514410dee4e487ed01ae2aec0df885b10ae0dec2f98ab718022e4a1bdc7a3102627344e98bc512ea0dec5c9cab707573484557437b883a2adc52789e7155e2a4c3698ab317261ddc3ba8f5102ba174c2c08e9d0fea1fc41a383ab075a0dea3d1cab715260fa43d185f318022f1a630c27f0fe5310e16c827b07561fca600ca5115261b1c3698ab309123244676857d01d225aa3d1c3e915261e8c5e3cab70faa0ccc1a38e6f14f91e8e1f48ab7155e2e4c3a887a3101e27344e98bc512ea174c2c08e9d0fea18f4199839d1b992e4e5498ab70da6347c5594b51996a0caa4e4c0d715721f0c4e44a419ac22042506c811139e32a44d88f0a869310141a449c981ae2adc5578ab9152606fc4e48e2310962ad436d8d209393035c6bd8ab6926f19d40fa86aa90871c843c9478d8eca2aca3b0c3ed1ea5115e2fb8aac81af06fc17b8051141e290c53b8aa701ae0ea43b08b1310860cd419d8add10a22c3c3c68b0103aa1b5c39687f31382270c64588e91216268c67986910d160c54584866d0cde11b422b80c7017e220c43586eb0086223471282cf0ea2318411748c79a5618fa421caa70ec22c4c3c68b01143a2774587891110a2271c520478d954e1d843e28b128ec33a7c57b40d780a22c543e180d6874b07cc6b24259910a))) (q (ReplayFast.packedGroup 6 0xc401585470b1612ea793c5370c851a1646887c110f624442b583130d0a1f62792c5f7102616b41f48113072931ee4258c7a9c2b0db4016802b1c293c8e22a84c89c87152c72149218daa1f4a1dec87112420ef2790c5d31a5d390e0628e429d9f021c7674f1f8b0a25a278ac3c507253c4e15a82f09e231bbc6094f0f87ea3782786c83310453c2e17082c29e1318244134f078efe0232782c20508060cba77ec7731e053bee5e28efb0fe1155e36c85569df72e8c48d867f0acd2f2e2038bca8aaf0cf40ea866b0d1625e44c189a712220c4c2ab87d89ddf00ac0178eee9df3151c25d4ef58c262d82778c61501193bbe17682529dd71dec3bc808c9dd30184015802f049e094c15882f29dcb1b1c008800f001a214c41c884f13e2284400f88db0e5a2cdc50089c10dda3b8e73b894a9db71d6c6d54ed9805a00ac79a451b8a36007a50cca1906213b5e3758a008a37236c4b24063806200ac03184b70a3612ea767c0890f093b3641d89aa9d931004761c83b104d3b060638b4588da11ac5a24eb5934e26ea759c02d0056066406f81069d5f05cc0d44d5383ae354a750c06700ca1d3a74fc6fb09753a662a585c119653a564e087f29d23151c25c4e8f872a0a241cd4e7b854606dc1304e7787660cd40ea8e5c9ceb36844bd899e9cdb0edc0c5842a9cbb322c485868b1a771ef41874815902a34ec6d04e5b82e60692725c4110725355e6ab8688995716e42de815b09e201aa5a1c1cf1685314e60c83a510212e661dc87390fe5261633782f91235236e39686690d921d6c46d880f130a1aa46298cab130e32a401484e712f62f144d08b7d0fe632d43c8814504fa015c5fb862b12a614d24c2c75b11b620444c2880f0d9219a439680390a26392c4d0899f191632a45e28b7d0d122e6460c87f10fe6114c273814504fa391c72d893f08f9396e0f981af07d2219c2a7855f0fa6233c5378309149e39561a983289c8f00e47234e4b8eb6236c4078513007220444c2816b0d9219a43968cb50f222254439894f1286392c3448b5713861fc4271862b0a69392e2898a2188a611f246dc75b0d9219a439689cf139a27446458ca9178a268c5be86891732306451087f10fe632d43c9827d035e139c14e8145169a224447e88db05aa2cdc0ec4e47969a386a4c2c75b0d921cb4154829f183226143c94e43875217245d2c311174a15a2716c6210efa20b2712c8411bd5386e2898e0d82d62cb26b0c20906ba093a05cc0b905f60c425a4c6711691087e0df858b043d290600a80170079087e70d80f1037e0dcc10f87ed14820f7c42a83e91c1a35847124e0d9c36383410f4e1b81e206fc1b9821f0fda29041ef885507d238b470d8d611519386e716821f14820cf407881bf06e61fb41ef88550c8a151c3788e4313762e7c3ea86d31c36068c333866502b617cc1f2880f0e82396a70dc04918962a2270ac1a3022130f62ff8c34948306fc2c5821f07da0fa407881bf1482383461e8ead1c2930f65698855187938361d482f70a16064c48889c71c1929061f683e901e206fc7168a411c2b2b6442a8e1494830fb45208a81067a1f543698eed15a9290610f83e901e206fc42a8a4110aa191470d4e43837e03c442a86450a8e26f42df86670346386e4f08e1a9c5b087c1f680f1037e03b42858a0914e2386c56c4e25951a3ab45434e1b8092215432285470de212ec34d84770f5e1ee43a882eb00d6068433386650b7e17cc69989bc9c2b29045464c7d8a7e31f210fc0f1037e385410f4c438b2e213c6214e158f86213c1f68adb0b2e310e1ac8ea6979f2e847a0421f837e162c10f437b8bfe203a10fc3ed07d203c417b81bf06f628245388b1115b2212410f839d175617a42a287430cba199c2f9843f03461ed45468751179e064a10fc84914122904546833b018a1f2410f8afd0bc2075457383130a9638b21bdc3ed07d20dcc1bd850b18862b6c54788551ac3068c1ab844d051e0f940ad8ca58a8e199a621c33d0a163aac1f687c91092191456989fd150e0f5c62181a31b2a316e2a2866698872eac015802d13c2068c1ab811086f70cf41f683e91d56142c1bd88490f9230f65698a41150d087e424864510122fcc0d0821e972b0bac22546b98a9616b21bdcadb151e215452042cf85d61ed210fc44b0f52199a0dec605059d03c60df80f104562a840de83a907d20fb454b821f0b2e214c1ac8aa10fd61f141948a9d03e61cb43f989c1195230643758a9e843f2a8c10f86b906f625862bf87d6923b1b5454e46b98be639fc2b0ca7b0a171614627437b867e166453d4283836a076a115c0f1037e0dec2b081bd050620342b083a905ee189c35c8d0f1382270c4dd8c8b1216268c5cf8e1b0a16075436b872d074e32d470a8e2504562d345fb89510a69142e68789c113762e7c4e189a30d721f443138e7b0f2a1c742854589822e226a285c2f70752242c70d8959067620341f983f504562fdc2858895129e258448e854b0a6a13842c48566923b0fd41f986028d7320341d482f7143a2e5473d87951a1e27044e189bb1216268c5cf8b810622072c05f86b90e3a3b3a35ccbf71ced18c638e8daa8ac30a0c51b8a0314d6158435c859b15160cec31846b994d6280c51b85f30c620cd419d8ad715161ae42ba463187520bdc31889c11376242c48c8b9f1702) (q (ReplayFast.packedGroup 6 0x44007800d1296018c017832113fa0c0c0ea8f7906be25a40628c3b062d3dfe19089fd13b60084274846b1ef73e644444f799de21a940078f7904260adc1cd4f2f801e021c0758f7a9de30044007800d00c60d644cd832113fa0d544a5802f1d553ace0758330908f1c8c4d4451b818a0c5a031ceb30022003c00680631422101c28d8847001e101c194883b1de21bac10982bf10493bc641d8bae8a37018c5088f9114121c047bf8bcc80c73e7c759802f0022003c006806302c60c844fe8011001e00346b08f2f0a3503fe46d801e80c73e7c19089fd1d6600bc0308011001e00344a58ef1003e236c5008f9d14121f1c7a4896b143a251c1fd8c170652084417880ff10a616440314f9d8022003c006894b064227f4778801f0dae3e727d1c19d08993bc67598ef114123e862c88f429f3f00bc008800f001a26a43e181629f3b00bc3ed4f9b889211143d5885681ff017c3f5844d02de03fa7ccc9d700420bec17c88629f2f1b543ed4847908e266a046c40f081a02327cac53f0f5d3e16008800f001a03540718f8512d13e0e0c880f49d670044007800d1d663cae4cd8ef1805e1f5a772c59909653ace008800f001a3bbc75989f9001e003400887c712d627c4017832113fa3bc45088f2b109e3b9400f8ee91dc61b5c4a54f2b805e3acc4fc8ef114220c844fe85971e921faa771c32113fa0044007800d11b61cb459c8a01138235847714ef1801e003400887c712d60c844fe88391dae27b42cb87eb0df6007c50e870113c93b5e20888250652209c15f8ef09c2b174c70a4eb3801e00340088eef001e003400887c712d627c401785d3194e27044ac810712d238567a987bf196533161f88b4e98a720c44134847805e0c844fe87db19be1b645008da313c9035e19089fd0022003c0068847107626a446d8a10805f33144dd8b9f1f2a28246298ec3005e385419987c7005e101c06b4c53801e00340088333198a27047ca8a090f8e25ac4dd8b9f19520c844fe896906760cdc4f289ab1ac23cbc7598965003e28443ad8c52820f165476c40d787f627b4007800d002225ac79580d6805f003c006801106661f1c4b5805f005a00ac4f8833513ca041c0174ec3866639ba017c061005600bc124824f0dfa3e4a759c407001e003400887c712d625a419d8ec313c93316007800d00220ccc7ca8a090f8e25ac6628a111dae26ac203883b06563acc4b4833b13ca3e5c0be88269d670ccc0078011001a3b5c4d58407065220ec7598f97104a3c1e0078f071f053e5e199800f0022003476b89ab080e0ca441d8205104e2094295808c9daf003c006801106661f1c4b58335066e27944f087011efe3752662c00f001a00441998f9514121f1c4b5805f005a00ac0178cc51dae27c419a833713ca2784380824f020f0c9c083810d02e2166c0d44ed7998a003c00680111f2a28243e3896b064227f41fd89ed0f8626a41d48ccc998b003c00680111f2a28243e3896b198a252c19a833b1356278477783211dae27f2662cf9514120ccc19089fd0022003c0068da30e022594662801f11b63bbe3e189a8998b003c006801106661f1c4b5832113fa3bbc4f887c3198a26a27bfc8371efd3b0e1998329040a0cac007800d00221f1c4b580e301d625a404683370c423b0c4d54d61805600bc3768d609f2b0ccc7c8c32113fa00ac0178cdf14023e444f2820919ba093a7c8c32119ae27f2795c011001e00341f4840714222044071832d04121d944b243218022003c00687cd0f8a25ac4cd83211e560ccc19f832b01c62782795c011001e00343e2899b1e56007c7ca858513c23bb47c84f958022003c00687c502c71f5c4cd416182c2058c4094f91964625925f7c52509a10c86008800f001a1f144cd8f2b003e1f344b58f9117de27c419c83211a62252a190c0611f2600ac0178ee9064209327c9c2b305e52fbe01780311f221a8c38c83e90022003c00687c913523cac00f87cd12d600ac20383fb142227b41d480f10fe60d544dd824f173e08245f74f918022003c0068f2b0f9a25ac7c889ab080e0fec50889ed0df203c27c8c6c70022003c00687c513361f344b58f8f86721f527bac82d0f42209a795cf2b0022003c00687c513361f344b58339067a26ac7ba89e49e570044007800d0f8a266c79587d69f1b0d5c7c5c0e3182d3e26071858f17e93cae008800f001a1f14795899a979720fc5e54f87857a084a7c2c191018a03d207fc0ff0b1a069a7c1c2bf04253e0616983b31b553dfe41d8ee89efb2f144954f2b8b0227e43788f2a9ef7084c1984f7986520cc407183709eef05ac4914f7586aa1bcc7774f738ea61e4a7b7c2a91edd3dc60dc81af061d3dbe14e84229edb190c28485369ed7213c5dc4ef18c263bc27b4c5c90fe93d9e2a585c90ad139ae1d78e6a9ecb104c1c94f63875e0c3c13c84229ec3174c6534f5f8a261aa27aec59302113c1e3be8f0690eb21d44954bef97de25927adc3b308453d6613483989e6307447984ebd87623af277cc03100561bfc77c4f5790262f9c3014e1b90ce386a7a9c3b3018a174c188890b1e9f27046534f4d940a1bec7954f498022003c00686fb1e8f1bac28d4e158b36385276bc36d0022003c006859d1c2a3d0c00f806311b63b5a7a1c8511d4d3ce64298f338b2e1faa797c6fd1ddd3cb6051811c9e57) (ReplayFast.packedGroup 6 0x7547a84f1f8daa344643287d519ff33fc1a28d109e0f061c31e4ef9866208fc1954ef1830a1092777c12f07313bae391868a9dd3254429b4ee381de18f2595c72d165533f638e8cfc9db317243f84ed799521aa275ccf7d08493abe09785ba9d1b16343224e8587f60e4a436ca4d0136025c104835b04a10c0643683009c7712e425d845f08f108d61fd823502962cea11ac7cd00ca0fec1a6831f06520e4c1ca81c5029207ac11a84449c2f0bb43d843cb87960e4a706c71b0e2538261968f8706550f1e1e383c900d5325e14f8c969bd3012425a48d391a6274a6e1c14d1c2d36c627f815b00d5365e2a88e849b2b322c4858d3b0d19358637482070d7d32ae3118c938816209a61dc83517fb1dfc5f9c40910492f5e4088be702c20a845964bab8a8e21543334ba1890601025a1c18f0baa18f2520c2d1169d00360068caa943b003471d4a11801a2902504c00d1d1928160068eb8810700340414081801a020201ec00d007902160068084807f003401f4a01801a3822020c00d008127d600689f48e7f003439f49fd801a36524fcc00d192527c60068bf293db00345d5498f801a263a035c00d00d527a6062819100be023407d8eff13cb220c02249e182b6053c1cb42f3851e0bca4edc14d026125a63968b7c8ff305540d347db8a123832190c333065d08a61d987f8820f11b42358b4281af0aa470d406386aa0fec6d1405f839e0be4189403186aa0cba016c5971e8500ae075832a80430d74008c6fd0fd5003e2038e24801b0044007800d004200c44f4802b06a60d4478f899a805700c44f480210afe00b40158011001e00343e3899b0b0a018a018c0210062035c50483330afe0044007800d020e25a402f833b066e27e44f28db11355035e199857f005a00ac19f80639e6a2782018c32113fa0044007800d0062266c010858513c215fc76c835b1d56252a018c0210afe0044007800d00be27e401889e51ac20d744b28ef90e02007c77480d70fd5017e2c189e106be041a018c32113fa00842bf8011001e003401887c31352017c3f586fb1e92007c5088a1d1dae251a02fc32113fa0044007800d10a620e442789f11422007c36b8ee280630044007800d06be0d644b489f1018a00c402f8964805f08a45c04021864227f4008800f001a00bc031802113c20d7c1ad87da82c720c44124021805e0044007800d00c600840b149d78e720ed43f9496d8f3a198a497c6d71ced249e3748c1280430c844fe8063005e0044007800d004226ac1ac83550fb7266c4a587618db21f6a010c02114021d8420e8063060603b410a837100631bac018802b0912164425b476193ca0044007800d00c60d74795402180c60c844fe8011001e0034010835d174102361d781d7062d018606a833080bf0c844fe81d5006200ac008800f001a1f0c3f389a907660c5c4868b5719e61cb450285471d3d008619089fd0022003c0068063005e3bc401080611422017c4fc86051f1230ec008800d001e25a44a589f1064227f44b583710b1a15d4062847b124e261c4d88f4c80bf01845088011001e00344a58ef113e2018c01780310056017c3ad8a051ef225ac0468a0906be25a40c880c5124e22ac4b88f850b2215dc6f48e9e811b0c8466f89fc80bf018c19089fd0022003c0068c3b0ec200844b68617011a017c3138ef11d5e00bc016802b125e038c7ae496d8ec2018c4b6808d064612142be496d864227f4008800f001a3bc4031802f1dbe30ec497c00f001a00444b5832113fa252c36689f10cd225a406289271156261c7c28bfd0d55249e19089fd03aa25ec4848cf31e820c5c189828107623dfa030c0210ec20c844fe8011001e00344a586cd1de227c4352802f00c2104430c8f2f104e20b43a88eeb1e0e007c19880e312d225b44fc892f124e0e744dfcd971c9524be017832113fa0044007800d125e268c3ed8da114121cb441789a892db0c844fe8011001e003441c8ba08ec3008419089fd0022003c006894b00c61d8461d89e8924f0044007800d129606444df842505a60fa45028f2f1dd620b23b0c9ed005e0c844fe86cd1de227c44e589090fb62824008800d001e249c2c8806306be25a4495890d1316167c4ed89d717ae28443b0896c97af0c844fe86690c3215d42bb847b0646370c3544927873e2f5c4f440218022003c006894b124e00844f68ef113e20c844fe86691dde3de44f44eef864227f44e582f7120e152c4d34bd78022003c00683a30f9626a24d9c39f108f0bdc4d94021801a00440078927064227f44a586cd1de227c40178061108e0fa4208808d081a28441778f7912d607540108b7d1d562d5c50489c3166e3bba010c00f001a00444b5894b1de227c4031802f0e323e441af8969018a00844e68813102217dc3a8875b13f228144278bd68043152c19089fd03aa19a44ed802112f62e8c484891b1e8215a418b84e908d6172c1d78f7a9f23003c006801106422e844fe4f7980c60c844fe8011001e003461dc3531743337c4cd4847801a004400786a500c600bc02f8f2f0266211c5d0816393d20d4c0b14ba18022003c006894b064227f461d8ba119e5211e006805f0d4a3cbc0998011001e249c19089fd12961b34031802f108e25ac61d890f10f61f6c504835f12d203147b38eee908f0034008800f064227f43e588469877))))) (q (q (q (ReplayFast.packedGroup 6 0x3744412877b1b85390e1ae839b038a084a6e8c7c315ea0fa43e18419080e105c2088dfd15b637445654e0d82fa352a6e1c7c3104e354c3118dfc91a31f143e18aff160e2c346b38af50cd21f1c55c8e43104a209c295878505760afc413861915d2234417b8acb0662392c1cd80e91b8523462a585c1119a23445ab887b1c1a32cc5474e438f8a1f0c57f8b0d160e359c57a87c71c862ae273bc2c10f0939ae3108d749c870fa438d840708222b6c56589b3043a2a946ea8a8e9c771c042584e0d8cda383270acbd3139538366ea8aa49bfb016400a8017002626a26eec4b7097213d423c4d679072359c6f54dd18c421f1c3e18ab91bba39fc6e84ddd8f8e1f0c55c85951ba308745474d75890a15d26b3c0590b1a183c2bb88230aea35860bd8b6a9abb016420c8417149a005400b8013140228443f3832c9aa71884413882d0fbe14a42ba4253808e094a6a5c2bf140935060758576940b01645024d2980b2188c70f8015002600fc01e8330843f0c0c10f422b842a08aa078c80b01e1014618180508f071c9c6a947818f02022c3c1421f842a087a115c80b0455041e013810681e30c0c07840519016014268bc0371cf1344617b8e4297cb02445f249ff93fe3a02681c66b1c1926ce19a89b299ff0cdc7a94cfb866a39aa674c67119d10dde366837697f71ddc6b047db812a1f6a53cc3551e0929d602c80150026005c4b24a718a4e29c2534c059082e10643be8a69002629343f28a11065929c637586bc9357016400a8013002e26aa536cc7f14c929a602c877d16ee29343614a6580b2004c00b801513e929860be833094b32a8c1048b04949b01645fd4a05802a2812459c8b312bd292619c8e9c94330d342038328925f19c4357407f8ee626d203ec411065101ee07183510659016e00d813080b3016c53287c50f9a01ec02c8a6100b629943e28e9d14e101ee199807f00fa01ec7a88a71067e29242c98f5c90cb0ea450c46458bf630d2114c3a90fe5016e53487c700b501765ab89c31959016e02d8a7914d221944178a7500b229842e9883714da33ec41d8a590c8a0174524807d00f601fc7a88f5d04520dbc4e0892f149921965348d0310ca340c53a8a6d14d233ec03f807d00f633fc7a8864500ba292402c8a611eba174c199836d06de296452683b30452075436b8e5d1381340e3e18a6899ff1f1c534464594d21c8c3224cfb80ba29242ce8a689713070c0f54b21971212ca534cb2114d133de0718c2a96432c845384a6994d229c2678c3b31cee3a52657cba312f633c2644c20106512e1600c80d094d301646ba405d995e29d4391805914c201744b4cb571386334a04ec42508560a7c16b40978802209202ec05914c2160c04b8a6d00b629e404e883100ba29a43e18a71170a330204ec09714da016c53c809d106e219637d867b1911027602c8a610b0601745348cdf14e1025e432805914c232bc53a805d14d21b2439686690d12160c2338969013a025c25d8cf7124229c267bc07d00f601fc38087c71e562932657ccf700b2298402e8a6903df161c66f405d80b2298402e8a71195e1bbc3738a4d14da0d1c0f74cf19bba159a657c05d14e2016c53c805914c233c4604877319fd017602e8cfa970f007423c405d80b629e433d805914c20174538833f195e29343778b8719ff07bc536405d8cf6027404b805d0dd6219471d4caf8676016453085830ec106be33781af0d1529762038c9883df161c7cb409b8ee220441548c8e813332bc4e6405b80b2298404c8a710b02016c3e940998132345c53440998c8a29740f78a5900b2298446d85d314da21441ac809b0132113422783e9073a332669b881094bb07bc52c809d01361d443ad8a6d10a23502322c7c314e907be52e805b8d8e19ec02d8cff164229c46818a690d9a29341ae8cc90c8a07ba681cb211a2e29c2590c6c70db21b2c5268b2114d133fe363809b012e1f1c53886d90d962934534834f1939297652e8d1114e1323e33486aa94bb0164530807d00f601fc3e187c714ba29d47a889c112b2323c625c3371c29297602c8a6100fa01ec03f87c30f8e29d47b08f5094ab0d0c7554a518eaa37f46d046458136025c12981c104a1016602c8a5914a2025c3d1405994a2166402c45ed876e0e462ee87f480b3191453c8d67083a294404e8099012e01f402d80590bda197c2f98d0314ba204c1f483ed01c60d4452a810907ce37440688d4b072129766b38a7514a234a453885ed00f601f403f8f2f14ba17246818cff139a2f1462587d5194e29a43698d5c9a07026404b81111a06043a694ca510b3634a27aec099012e0164088810f015e0342625ca51013a025c2c78cff0faa1b1c6254a418b32197a436c2cd148119167ae8645107229c441e8a6d14a21f4c36386cf0db621b45344f5d8afe027404c85ed0c1e197a77dcefb08dd3d360e2839a9e931c747c04e8d86aa368a528cd6714ea027404c807d00f601fc2f68a5114e21634746865f1072213c2f9860514f229b452e85c91a2e29a43ad887f101d2946524858514a2299468c87d319be1b1c6788a6894a329245288d189e6b0e8c3f94a5194920cfc3e68a508a13142428b87909acf19144228a711092359a78fc1c916f92c7e3718b1e8c8b21943224d679e3e359a797c09d0132181432f4f1f94da213478f8a589e57) (q (ReplayFast.packedGroup 6 0x1514291819d085e10fc21d87b90f6a3eb432e83291a9614947e54fad8a56352c194452380b227b42a28803100a1f24558809f156e3f1c55986cb0cc6199c2bf85230f6a14ac7d6844d1f620b047a8452380b227b42a288050cce198c40182e5087234cc7a8852b0a463ea47e5c4ab0a013f1e02c8f030eee1dd47a8819d1f8e0bac3cf87a513fa202433184391a653f1e78187770eea3d440ce86e70a8e1ee44018801089605fc3314fb180b20674227844d100a27b40bf8df0859f016440082cf13f93eb619987d89f5301643d887af05d615144fe89ed1011039e07380809ed704ac6cf80809e170d64699c17d02fe0caa22bc205193109ce12a8714813f1f1c1398457013e2ad441b86210c463d443bd8d5d1049115e3e3809f156a3ec4139cd3304e61f1c04f8ab50b2215dc2ba84851ea205bc22b8f6b155d115e13985910aee1f1c6998575090a3d440ba8abb166a2acc3b287c315721f1455885d3042e3c2c22b4f999ab2315c79a4f0b8b7a16e425e85bf16e62dbc6564d339f321f1c04f8ab51e062acc2c887c715763e643e18ab90f8a2ac43918d33155e174c3f889bb173e270c4ca89c11952021c139876517162dcc10b83e9097a17dc2ba8577155a12042da85bd029e02cc2f88dd1008201a47854f998f8e1f0c55c87c515621c8c55d8d33155e174c3f889bb173e270c4ca89c119520a64139809f156a19ac5278a1b0ea21ddc38a8ab31716085c0b585fb0b2222642ba88e108f633a45f686cd036e07ea699cd330ea20ad415d82c100b21f1c04f8ab5109e09cc55d87c315721f1455886fb0a8e165c7da865d0f722aac2df89f9052a32b41c989bb15522e7c6ac4d338f8e027c55a884f04e61f142c685470cba1bec02c87b70f5e0b7c4fc42738f8e2aec3e382730eca2acc699809f1e062ad271dc6110c1a3d42139c2730be61f1c3e18ab90f8a085c5584d3384e617cc3e387c315721f145588751042d29a648d8633939a2062139c7c70f862ae42e98fca842f34cc656409f8f16027c10b852b04e61e043c386eb057e2e32139c09f042e14ac3e38d67155e3e643bf86231ea1085e04f87510f161f1c3e18ab90f8a2ac4391866b04e618cc41c88271f5232b44e089c3191632a44d1859714d214a428f877d15661b245f18c8f16561e4c10b84671c762a4a534ca691ced3ea616087c70f862ae42df85c91f8e2ab429285b902ee3d42319c09f0f161e041398597166909ce04f878b04e623143c042738f16046e2c88fac817b174c65689c3132a2dd45b989bb11f2268c4e08c8b138a1c8c3358b2b199e1a2c3c8879308d606c413985310536321c59688f1123e36dc43382710992046c05e85c5075a18cc44d4f998f8e1f0c55c87c51562027c3a885d3195a270c4d189c11952322c335872315663e643648be308f6323c59587910f2607240f984670a5e0b1410b8a930e02092c3f384b0813f32543e387c315721f145588ab311b62aec364878b1f061c8c33589e71436359c5578fa90ba632b45958fa71382270c233846b191632a44d1899517c6323c354879316e62dd40e481b304e607cc23d8217097a09540e3846503b225ac46a809f10c53f2e55785c90c0a2ab27e4c17f0d7e1af42938a4c9f8f1f1c3e18ab90b7e17242da8aac9f7f2ad43aa8aba9e17099c3e287c715621f0c416839315760f9c78581c71f7207cc0ff8ab31f7e336a785c1c11e1607c27e2c29307253f0e10886be9f83105c7a84fbf8d9a2a4a7decc570ba13eee1ac83289f7308340e34fb786ba1faa7dac0590df6151c2cb8f430cba0db41b580491d3f3a7c25c845f16f53ece37d859709613ec63e3883716d2209c7d7c77b0ef210647a84fad966a13527ccc7c50f8e2ac47cc8ab29f570af420c8a049f531f1c2a58aad0b22186426a4fa79d6a1fc27cfcac303aa2a526e8c5bd0b6a053c09844d58aea15dc7bd84d51ba214847cf8d5d10593e9603285f09f3f1f0c2ba85771ef613546e884630a4220ec3e3881d1f3e021c3c24f9f9f0a0aec268806700d213c41f385b907263e7605981309ef701644138d611045135646885750f8a135451a8f7a89ab15d4290846309a93e1602c801314213dee468883b1ba23de43f889c112b23e1473f8f7a9f0b23446e88f790fe2270423d8e7f19522564468883b0f8e3e147c88f998d9234927cbc6691a453e465598aef15aa312c5444f85956a2bc456b8c4b15153e0e55a875315653dee3e287c715da2ac45698c4b150d3de62e985c915bd3d7606e80d1022139e624c849f0a01374602c85770fba20ec3e287c30f8e3c1479785bd0b6a05d4059814f1c0604c425d848509023de450848d18f86359c46888371cf22bd43ee87df10762b6c6e88ae91e5e1f1478287c7096212ec7bd852108c615dc7bf85b902ea02cc6fe803b09a2019c034813107ce3d727bfc4f109a13dee2de85b51c06053c7358577090205d40598dfd02623de601d8f5d88263d4e13383929e5f3cac2de85b5029e13dc2f84f2b8a3213b42a44f0587c216f42da814f1d0313ec2f84dd18f861f1c55c854b0b8215dc73f80d51ba139e63e1883b15b61f8457a87c71572207c30c8ae91cf20caa4abc5830322255c6594e798a96170406a8e6f1ba32a3c2c18cb31166318a6e1c2050651318e06283371f0506ae0d481ab02a2318a468cd6711a2) (ReplayFast.packedGroup 6 0x1dd43bb8f8485231edc3d7829105dd412e46c888ca093188c07586bb0af9411e1398392a08b0d3c6d15043891e124400980409bff083c00a877d1bfd41060a981a49bdb0844502877d1bd940fe1088a090af940f6142826887a70f4c0d34bc387463d545e1892aa0770d3c6e15039978a371a81bc6bf042229b281ac6ef0d8140ce1088417065140c63be877f1f0940be4308822a05b387c2be502b95761f345805029882220b2602cc050c7d409e15882f09bdf1db46f7502586ae305a811cd8d104a1de47c250218b3240825ebc7d50fa63484199857f15da2f5c54e834315a6408603d80e31cde363c6368a4c97af011c685807b01c6066c1028c6d14091e8e02387a290d30f4c1e8806a827f0ecc49689c1139e3d6c2128b37194e09ec5eb813f10d1407e1af835d009140764198dea9cb7199c72d865ca037082452e5019882e38ea80bc19b0832037c0c04d698eca35a466d4bd3939619a45e9501582fa05fc6cf5013882e0052808c6ef1ac1403e3bf8824a01b103400a500b87860f04035500982ea0cc2803c6e114d940161e783cd00d5400e2608b4ea00319ac66687231a993ffe1fd83289ffb09941c94ffb904a209c15d852b00253fe67fc8a9d0da62be27fcc6cb0db22a7a6d8caff0db22a9202cc0591b6137a602c8de8801b01640064a1d80b22872508c0591421282602c8a08802b016400a401380b2004a00bc059002d387e02c8e1e8e7f016439f4d9980b236624fec05913f9324602c8c9093f301644fc49f180b227c24f6c05913d9263e02c898e96ef01645bb404980b201225b5c05916d501ae02c806a877b0a041de4ff79fea2bfc3e18afc9feb1f243e28b109fe7027c55b87cd15f93fc637387751fdf121c3604fed80b228140098017002a01043604d0b86b6342a7f5c33916453bae3358eea9fd30d6c73740b9866e02e27f3c83d1bd53cde02c80171e6d361602c861d0c3e36127f2c8251a960cc21e3c059078d0f8e0ad83e29fc7174c6564fe180b21bac25a84b10b3a01227efc3e910593f7602c806b131e13342da496d8f3625b279fc059002e3cfa6b0c059065a1b0c6b086be9fb715fc58d878b0fa22b543eb83390fa62c643e68b169fb3369c3c84fd78a4a3f562de8b9d0b6a3f4e0a78c7e9fa3104c1c982bb105937ce0bf8df29b07360c7a0494780b200540098017128d00461b5885100213f0600e8268971b1bbc5c64faf81d20cc27cec1e11c2138ee3bf882c98ff05d47ce487f864e1b1234dc71d15690d2636e86be833f027c55b819f0692161453e434990fe027c55b819f06921f54363857f18fe2acc58c86d30d962a4c55880470b022abc2a384bb0d3638ec16082b30f6538ee7a88e3b02f615da63fc05918122cd45f482c102fe3f0243fc19f0afe35d404f8ab7033e0d243ea86c70afe14ac70e8fc9008e2acc3698a928693027c55b834910fe29f42bf8c7181c631c243fc57f0b0e2abc1bcc60d1ae90d2604f8ab706920ccc2bf809f156e0de40bd8171021e011c6c78e2286f30ccc52680e30659067e04f8ab71f5e2aec1f487d318fe2abc0cf875106f22ad436a8ab10f922ae440885d310fd3f0606e8a1086f301640cf82c10ea231fc557809f156e3ebc55d87d30d8e1f5c1f48a4f13ce3f045b58f510a5631a4292857d0aea2acc66f8b8b1562273c4e687c90b262f144c88ab914fa174c1a283791556152c1fd80e91ba22ab27e0c09f156e05fc0bd85771f82164c53e4fc1868a1014555419f98fe2abc04f8ab70fa61b1c3eb8fc115662c643698fd11526067c29e8fd3069329f41a2834915553f4e1998593008e3f4c73f80e302fe06ac0874fd39c2e0bb421b8251021e05ec5264fc1813e2adc68f87d298ff027c55b87d30d8e1f5c7ea8fc118fe2aca7e0c09f156e1f4c3eb8fd51f822ad43638cdf0da62ac454985470b16067c34d84bb008e29f41a28fd315553f5602c82c11c76162c2ba8d610aed3f06363809f156e1e2c58c8c090b160b0471d8b3486f332a44ac87f10ad2159c3fa84e905020504444888d11de24e423786771d8e114c22a87170d660de473d4c7f98fe3f027e9c2ed1b5931fe36386bf080a31fc5264fd18e323ebc55d83e9013e2adc66f8ab10f922ae42e98c5917153f066098e22833f016404f8ab71f5e1f5c19987d30d8e1ebc3d984351556388c1a282e914fa304c5598cdf15621f24023885b0b3212ec23b86a100d6093c0cf8327021d3ebe7d786211f813f3e2bf85749f8310647e04fcd8daa34827d7c419080e105c7a88faf0efa31fc04f8ab70faa3c447114faf880e2aac7d78ab5013e2adc5598b1916461f4c1a2857f1cfe29f27e5cd2f15693f1e0d186649f5f3ebc7e34bb98afe2ee27e3c419082e3d447e386c7104620fc555809f156e31fc55986d3152614f46848a7d008e12142c984b898ff1b1c63f4fc7904620f4557809f1a422ada796c5af0b56059c7964fb18ef2208a7d6c0470965192e16f87b48a47192c22542cf80b2148c3e48ab1013e2adc7e38ab30d960b3c2f98fad10121c644f881a10eca113c22482ed0f520fa45498667103215fc4e78c8b19522df464782190fb13eb602c89fd0c962006175844e859f148c167805913e220040d086630f52113a167c0590a4620244fe82eb089e3ec422386570cb60b3c5b585748a470164402880313da))) (q (ReplayFast.packedGroup 6 0x1f5286bcd0519d1435638e8ac698eb0bdc63a50c395762a442858b12a16335fc23080849f3f3e7c55450af8c2e335600b801314011eae2ba8f8501d2122c020438f946a2b1c57d8ad721ca3baa02dc3e100b642bc85887dd00b60f84857838f07f616d4858881f21ad0e3e02d83e1215e42c43e58cd50f56430c2dd838f0716049c23886ff00d607b414b50c387c212ac2dd812f140142c686a8808a15f42bc02d8cd521614306009801ea163430c85883e1218243b4877c617002d43b61f086eb0e0243ae2dd812f0fca00f47044f47935225dc7a38962a18710441f090c107d2119c1fd90c30b6a17cc30b905b002e004c79b89631c32007a866c03d133600fc4b1801f065a0ccc58e50c388ce1b1c85885f30c2e004c4d58f370dfe42941a18f3ea1630f842da50af881a016a852d0c30faa42ba02dc05b07c2430485890a5142b005c0098a1508f1016e201805a8d23212c3da405b8d221f0c04383e119aa16ec34885b500b612ac15982c10952125c23390cd0c0a217c2bc8809029a31fa866d0bd07d21b1c3da86e70dfe21247288579064631fc032814d03d60c7c0cf81bf15862b247cf90c480b7021c204881f10121f2c1ee814d00b611e2348c3e10b6a43ac34850bd816242f2348c3e10b6a105c2f982b3057a0b041f484670d8e433437587011ca2432440989cf139a322c5e28dcd0d22027a866c4ad0956125c1f484670d8a1c0c86687cea1d70acc16084a90f6a1bec201881f0c0a216a6e6caff1b9a2c32874ca350fe5439e58a8add1b9e437c872cb291e69438e46d8b0aa19b1b1c6198e51069e257412481c90aea433c86290a90c0a4332870cd2115e9437e5ee8b14a1bb2c0455d8b0f15ba2f745948b38a1b30b4c56950c988064322866c0e3145142ce51a90d915fd335666a90b3219a1a6486e8015025a05fc6bf85b6a1bb0af486dc267038d43368598cd507c243340bf900ca1b31c6c58650d78c0a16ec42f838b101143561c585baa1a7432c58050cf96022c4c33590c4a19b16dc096900ca1972a9c52a8adca167335486586991afe42cc867817f219943461158ab6a19f16dc09290cd802a293415c81c6a197007423c83e100ce42ca864caa7162a2c045848acd15ba2c3c1698753074634e2863c8550f6943162f9868d0fa625e45cf8813210d30ce6198b12a18725e45cf88130faa2c4a859d0b3218305fc0bb85b6a167006485950138832404a85fd0bb037e2b345618ac511b62b1a85ec14b026142ee0df8acaa17306fc5644c4585ee3112348ca3504522a543488ac299ab1a5466a4151821a043c0a880d0a16f2b1c56b8ab515e20874545502f880e40ba85ac4ab092e15d266accd501120f8400c801d08f2019c859c1310b7542c61f085baa15f2bf45228b1098672bf45828b11171630cc52250ada1562042854ce5121521f4c76a50ab8eca2be266accd50de20f8485250a99022273c645868d0fa62bf2853c61d0b69429630b85b4a1471f4c589509f96262a9c5808ead1575335666a86f5213d42865878d691605427e66a8411003a11e41f084f5092e1bac30b9098a13b35a457c4e518cd6394284dcb151ad22c1a66ac69519a942663c0852ca12f2a8457d8b0b1d5a2ad2849c9d113461d543c94cd588220f8424b85b50b76181c295838f07163354849880907f6217a849c7032126077c3e750958ba62bb2849c201038d335666a81c10d8942465868b151622386457f508f966e1fc42e98ad0a11b0ccc19640ff81fe258a845c17b02ea0e6a844c06700d20f92118c1d5066a08c27e3c8551f8d421e2c0860515ed415e0fb87690d550d8e42a81a306c6415c22782e519024216308860d20b5415e1b1858f0346215443483d10a8a316c33280590c22183482d82e5089a415c3da505b802a416a62dc85518b5420e170908188061132834c98f07ae179c2f089af07f604b4223844b06ae069a821c7b50f5e0abc14286f305dd32062a38c80a06b151c331502d85fe269a73ac20320d107960f2831e87f324941fc4e578dc61afa6ffc1171cad37ce24490349a53188c3108a0497ab106430a882c904319b438d8e74851305e41cd8df3051209a240dcbd50c42208440f881b1a523036108833120ca15cc707482197aa18843118821104a105c532482197aa18843bf88211a512f566ff8c0d10461dcc5ea4dff803241546ff84170832410a6ffd055105a1aec7d74c0d981a20b48368d9f174215f2606c417083220746ff904314ca021443f902c97ab30346428827104641dc7118417083241b45b58dff002615ec4a5801f0afe2f522aec3a9045215741c2507f81c6163c2bd8deb104610645b5507d81c60d5c197507b91f21c1c2d541638ef6058a83cc205066141de20b8419002d41d6102832ea0e70b84124506ba0aa188c835502d802e122c81640e5883203941984fef8efa3fba838c209171941be06f832ea0db03ac818506ba0aa188400950659d660cc47d7903120ca00f2759c4191d6541762488d99081a103c5325057a0ae4172834c6e30d85419e07584050661413e24884050806413a832c48f0d89418e1fd8394a0c308241aa86e91ac23a3282fc2b30f6941760bf852b0582416e009801712ed416638d8e750d15415e295817f0582005282ac0e90af9414e2028a4d069a100c828cf850659413e00a9042a09b) (q (ReplayFast.packedGroup 6 0x25943c2894b0ea620947c08ecc9b4b3ac407b86fb22ee2dc67588eaf1e8e1b7c37b90ea92ef1b9437e90ea864345d437f917922262dc475880f712ee441c1908695063a016c3638da5072637244dc861721b536962f98467073a0f1485190e5156e2a8c57e8da51609428e5899087214545ee5808ce5162945e634a831d0f9d2dc68ba8977220e444c1908695063a016c36385b509de1bfc25e826507260f341e0909f21ca2adc5888ad915fa2c143b28b70a2eb25dc34a8703220e444c190831d00b61b1c8ba8eb101ee45e48bd8809072637244d690db0c0e326442f517ba226016c4bb8695064245d475885bb071a1c0c121c2010652090c0e351798be6119c8488bdd21d20e748bbc39304ce185c00a4bdd938226ec6458b9f1cca2f728bac4ef04ca1c0c10081dca2e72c446728afc8643444c02d86c721623ac4757899b06421f52277c5b50b7213bc093806a864300f401f8320a12704b41cd49778dce25da4fad093188125de3709113063a119c23c83e1092e01a43778eaf01ee16d40f885f313ea25dc866852b19dd433686d820d002925de4cd8963003e38644bb49f58c3a433486d86b713e945c613281c69a9b1c746a68c50a2df209c412861d1c221e126d2c1d519d61d946ca8da4a217442c552516b8106021404090f4a2b3264438a51578766314262fc72315a50c7688084ab0f8e0c7235ace5121661ad43448b5712f6270c4cf8ccd154a2c1c586915915b51ad672890b315f22bfc57d8a9d15a642543a982d318be455a18ec695092e444c02d91691d5e45ac373916f0d6a45c48b985750c2e0c728b9c089010e04b43c3839b038a1b128b8c99b12c6007c7e689a48d6b45ac02d86b4863b0054106826721b60c741c9516b8d2a444c3e5805b22d23abc23386c722de45ac37f91710b6a03dc30b801504ce0e4c1ce83bf22e633945888aa51d062b6a8b9cafd153a3a0c5695171933634844d2516b8d2a444c3e5849722d23abc381917103be440c2da80f70c2e45aa8b8c03d173a459a8b7d169229945b600a820b21b5434e8698b12a2d7436c0ff80fe9a7b34f462850dba1b600528b4c69507c1459e0418085010203fa8b2c8db1585458e0788ab0a2bf457c8b0c211065126ce5538abb13662b728afc7e922bb0d7c72d515b95f22a7c56a89cb15652f3e0ea8bcf139545663a98da093671cb44d95157933e1e4a8aacb0d0ba62bc282dd05b160d3c2641c8f08a2271a5488946b5a2061ad46dd4fbd9f7a23aa8a9c8eb18ae35628a8c7f521522aa46538abca1b342a486c8aa8a29f037c7c25125837e44928a6c6050b693b4e2e88ed3101d45268a48812a29728147c2832ea2931d9489d514786660c7a8a2c6052169450e56380f115694506059803ca27f06fc560513d9596174c560513b958a0fb456a42479f36091c22542dd85ba0a5a018c03d007e00c289ccabb06722b72769ced315ad44de14783e4a26b059408f427b8f2e09ec3c850d987662af244bc14d112d383e105833094cb436454e49f594ca383c4fa40af815e00f282dc5d315dd03fe0098dfd14ea005407f905a83bb07740e351338e5a08a2898cb29045144be3ea8c32a25b236c56b512b84522aba894c19d1755449e0df8ac9224b2a547398aa8a2470ea41c351219a0a356288ec5b5223a16ea88fc32b065200f41058f84a23b05e485e511b83462eaa88cc7d506660c7c711511786661f5288ac2110661444e255849716f611e41f085bb00ce31fc2bc4ce599ca291286fcaf30b062a3202ecb01162a017486f511195863e7c335868ca21f31fc77c510d95960fb456d4c3395922b641f68c32a217075455c51099f0a0cc2883c4ab092e440a852ccad2149398e3aa8e629eb3181c29644ad881a3d620d4cafd0cd612b202dc1a90956016c22f840d081e15d430b90af802a42ba882c61922062dac41151038c3215d202dc05b22031a545bd50ffa19e2c4286ac17b1f09433e5518b0516162b6455b871d0ea63e02864cac9137a2ada862c5e300d53f2e7e590d50fe13f2e4de8fcaa16f0b0441141a98d2a06a27a4caa316162adc7a48ad8a15b05ec0bb80b5010142a61d483a31555429656188eb15a5417e160905e98bf42cc88044ad95fa2c445958b0a8353016c23383e1092e12a45bd801b095612b487f8c5f0b7a1f0c881817f035243ba348c2eb0d2106a62f385e10d8e0b0415e82b30d8a429438185f305820af40bf86c51ca20acc1f48403035215e4685832304921f2c0e490b7219e310485489cf19161a345148afca14b1fec3da4c5f80b62dec254849707c2119c882910902fe43bc2f985bf07d21b1c85286fb0e021bac8648e51220e2c346e68c5f160d42962f983e90d8e42b457f8b151622424433586e70dfe2c1c5528d69214a086486250ad85660af416085bf07d21b1c30286c5215a28d43da840310b5442602d83e116f6006c87f85bca20f42cc1f490ad9ca21fc44e089bb19162e7c86f86892159441600d90ff0b7a440e30e9076a20325ec5e287f11b9943fe0a78177026143f625f89cea1c72bf45898b1121c62c1202dc69500b543ee23b806aa1f334145c550b196b242c42da50f795922c445858d0f156d43b656690ed162943d63c38a64a1a32b2458990d1154543ce562875b158d43c65658b15154a08ac55c50ed961e343c55d50e59c46) (ReplayFast.packedGroup 6 0x1bc437c91431d5e03c40df8ab315263e243498b229d5f450c5628a9515520cf45914e8387520bdc1c14693867a0d1c53e45398d2614e2121c243133539862688eae9c3318747d84e138ef21ed26e6c77910513716207900c8a731f2429c8dbd962636f43e68aba9b7b1b1c3ea833d0df22a9a62ccc59102114e63e685389b4b32a44b145398df214e269ec5b90b6a049c266806a9a3716fc611c4bd0b691bde19983288cc304bc5ac8e8f072a16f45b8815b09e217c229cc6c70de214e42f98e65139a26445e286611cc61bdc5828b0b162219c4628871d073a411a37bce65139e32a43ea8333065207cc85086f7067a2d2454f45398d8e1bc4330853917bb04b4006ce8f001919865ee83fb21fd14e634b86f1003e1b1c3308b0516162c4486783fb184630cc006812700d614e486d81f31b922d241ce8d3c98670f046e491709847308c006812f024e30cc4cd4c2380d201947478a15025e2ccc5ca4661803e1b1c5ee8661001a049c0358c2322da14e629c84cb090a4262611cbdd001a346c611400d801a0e5268dc12f024e020c619c06b099a12042324c23984609a461b46618d8e007c03480651866285487244af8cc612bc3304c3397ba3a3c0978c2304ca0e4c1e090e49847084c8848b33966602125eec3fb21c92e560098f3696e3177c8624b638b1e3f1a0f4cfc503d11b7e1fe86de9143072c17c81f5114128f62678016934b01a47d2496b85260f9a4b1cce916091ad600b812d0b791a665828aa315fa346c55b44ab95b20ecc55b401f803e42d2136c26d0425125e5ca806a88c32104642423f9bd61954881405d8cb6112a02dc041007a15ea00fc05d003e16c427d805b047e181430c86170c3612ac24b86f50e021bac2bc8f8508c21f0c4b144618d3211844c746998be2056c1ca4695a0160e5a11fc6fb00b903de57a8ac11f7a2b4202ec619003e017407b823f0bc2119c36384730c9717cc32589a51625192e2f987d31a42421c5768e1915e112a615d82b70d8909b615b8a3c847f09b402d801f0b6201744c780f70d32118416f85e10bce117c2f984fb08ce1b1c11f84ab0dce1bfc254864b16261f2c34a464b8f964392254c84b13da112c2238e1301fa15e2230c3cd16c509b600f805d131e03dc30e861f106212a400b877b0c95017607b801f0be616fc23386c70c0a09b430c8473216606a4848805d0fe226ec5cf8d211cc109b600f84fb0c0a17c40ad815502b2019407b801d0b6216fc02d84670d8e186430d823f00ba1b9c37f81eb072a36948939147225d08fe23980f7a202007e00f8461047e1f0c2da861901ee09b400f823f0d6a11cc38086eb12c71f1c85f46b588c2006c25484ab0b76308c0a487dd0ccd1a6630b861b002d07b6295878681ef1a6407b801f08c216ec093826d047e016c0f684730e02119c36384710dd601ac35a8263073a0e4a0f6c701003a1f940f64699803e08fc02d86990fba1f944b582dc8d331c0400e835903db0ca4375821281ef007c23080f70c0e005c02d823f1e1216ec093826d03da118407b8607002e3c242dd81270be6119c363847309521f8c3e3869912c6457c7324963a1ba2c5234cd0b3139e27346458bc514722bfc57d8ab122ae2b4a0f6c5f308ce1b1c429869903da1bb41b582e11b7a258a0f6c6990be600743e381ec85bb0e4c157844683db07b4375869908ce1b1c4b18471073a0b7234cc69908ea285680582dd85ba01aa36fc2e508951a564d481bf139e322c888426d8df608fe00f8461047e16d2123c2ed1b8908fe00f8461003a006c02d86df048e16ec07b8c2313b601940a4880904da1a543e5861908ce03dc2dd8b710be61b1c302885f047e1bbc8519125134908fe3c08703047e185c50a4b718d8e20c442588490dfe439485c42478c32007c23085bb0dbe006c611814901ee17cc02d84670d8e11cc61990b32122091c42c84ab0952199c30b801716e21bbc5ee908f19a640ec5574b71a1a626945b8858115363a0c56842478036308c0a4806513b6117c1238703228a215c2258f13204e1b12123cdcd10ae091a6e6c607002e0b846e2c355088930ce02d801f0dbe118423985bb0036308c0a4806501ee276c88e801d08ce1b1c6d286e70dfe37140f59119186537168738acc9b4b1b1c6d28f9b0dfe0d348934da590aa181c22582e5002d08fe1708445047e0b0a4d4d149101d1b7e00f8471003e11842dd8127135203dc02d806b079a1b7c1c94b718fa6269657e8b0b0e36269251ec2b1052d26a600f84610b76049c07b847108e6185c00b805b00d6098c3e783c70725269657e8b0b1b8a28e24bbc3c105bb098c16e496b88e2402a36fc26321dd13be2e98d3486430a141c9431d8a3a14ac3da401f803e45a42da401f86421f0c88984ef1d6203dc1ce8321063a016c00f86df0c3a00544b286950dd61f748b782930e0207c24b2c8371b191b7e19084ef073a1bac2f984670d8e1b7c37a89639ca245ec731880f139e27346458bc521d2373237bcabb1ad22aca36fc6fb0641007e7588eaf08ce1b1c4b5808513521bdc37d801f0dbe43a438e8b2914791bde758897716e113be1909113063a016c3e186f721623ff427746f788ce3ac475780f71b4a3c2430e86f71ea6005237bc6c712d626a44d286fb003e1b7c4b1866b0ba62caa36fc01f0e3a020c36386df0dee)))) (q (q (ReplayFast.packedGroup 6 0x348456850ef8d8e0eaa590cad71f1e2ad2273c9cf13a2322c65489a30f2214bc36386690eb6139c59050eb95aa0ce455950e78f962f5a611cc231a0543761a287d4a14339fc03d8e6f0c2e186c5264bd797ae428457b853921b942865eb81010a72438c36387d521ce2aec19f90a0a1cf040429c90e317ae1b1c3e990e70b0a2a42873c1010a72438c5eb86c721ce1f541999020a1cf1b1c3ea8add068a42867c48a9097af2f5c85050dd82023ddc87150d395ea161c54750cf9eee2bc2858c8db15e12f5e85885390202438c3638bd715623e246898a8697af1b1c5eb87d32173161454350b1820214e487190b1217143162978790a1731b1c3e98585216b3e2454450b1820242c429c90e30d8e1f4c2c28f89151d41ce0ff9072a163040446d853921c61b1c3e985851f122a2a850c1010a72438c85090a396062be47e68aeea143428457d8d0d15d9428636390e111b6427e6908af0a1332acc7c78ad4a1230ce453e449d8cba12742ba50698bbe150432e502d8d8e1f527bbc6c71a413cfe19e87d886c73a24816886282030d8c08085390dfe427a1b1cf3f02022c4c36387d30b0a2a441b18d2115ed3c9e4448b4d112a25440c48f269e7f14e40808b0116261bfc8654ebb82fe3aea74dcbdb130d399e15c83949c370bdc4d34cd184c60e4a65ccb6d12f12f6e4bd89091d36246a5ccc019019d040637f810092d30fa41f6896915b100c61aa8c89145a00c25a1cac105ee2aba4b4c9ed06aa31ea457c30d0ad522a63c18b2917311a662b78567018e33422b2cf7103f50e9604284d084fb2b044de8aae833f056418f41018a72067c5828afd1546040438c827d0eca0e9440789cf191633cc0fb43a584fa04043a2898f13e2067c29c85f3074a06f609385b88203067c29c827d02020e945518ac915fa159456c884b0f9606fc2c581bc8acb2f6c0fb43a58be62b245518afd074a2b6442587cb037e17847d243a5960a1d946ac89cf1216272c0fbc7cb156d04060cf8b050eca09f400f8aa30a721b1c4548d69101e07dc0fa89cf13a6322c4858ca912ea258c457847b15fa333c5518b0514de28ec503878b15b2040457987cb156e1a640ea8ceb0f0611ac1d2857f0b062c9454643a596860e94444856519710e965a18639169a141c4a88e668203151c3e583a50c16181c79f8100915309f445488af90960f14404898f05d641a2454c5f30a72067c582827d15fa19a45518a6f1476281c3638ad90f962adc0ea8ceb074a2bcc79484a101aa038c54680c518c622ac45788a912f624244c58b9f0d32341c02f896320ae2e2c23582fb1c350e962f088490a8e198c404865d02a616642dc812d034909f60cf853915fa1b1c2cf8b11074a2c143b28a6f140e09f44078d0512c50e9629c8afd16221c8c5518b050d8e25a456c8f7715920e9455b913119e50e962f98b050eca0d3468d8987139a336c1d28b8a9eef17cc5828aa30eca19a41b98d1b160a29bc51d8987139a258c82b8b8b0a263dda4b4cb050a722bf43b28b1113ae17cc3348a6f140e1b1c8488d1b09422bcc4558987139a035407189691e52258c82b8b8b151a391c0c88341018603d2848cb050eca162c68d8575130e11ec4b144df87de137a7a3c40f1e7f10345ca4e67965a14dc0c4863e92d31cdc4b4821893af0ddc59489d69acb3e3455444298122024c2144d1d80263cfa666c5070d5133164a785369713160452f49e39dbe2a12492c34d090a12048298a2d223d1abe0fb8771191d157e01c80370d5d0e461dd839089cf1b1c2338d1d003d0a1e1438b8889bf17b4662421988da1cdc344419f833e14e43638219153e2be426f89250abe139a492c6c7139a1f544098333068e0fa47378a888abf25ec5e28a45195a157c3e944df8d8e137a273c7cb160d137e2f987d30faa15fc1a38e7f151108660cf85390d8e167c3b290910432278c52584df101e273c6548ce904fa1f2c552427d901e27344c88bc5139e322c10b8eeb148a33345b984e704fa05142868e671e45137e3e585f30eca359455242198faa1f2c3b282190be6137c6b28a7284330d0c3b2880f1ad2273c10c8c8b1dd63d1c56d44df86861d94728859f213224944c389cd19d22e2c850897916ae2db426f4925868642644bd8bc50fa63d1c522855f1959137e28983f7054a2d9c26f845908fa132448f893e87ef144c01c816b00f22264492894107ee116c23e88cd08b20df438b50a199b608647758f46a13317cc3b28adb1acb346c6b2445b8a26116c23e50918a722a740cf86c70faa0d1c5eb8a86a10f21540d18c80a08f0f144044cb999720c4a806c3b10849067e29c819f153e2acc7568af89ffb05b40a4c14903493e962a38f9b8b1619720cfc6c70eca3e6c549819f1f4a262c4e887d30faa203c2bf8c150d253e9666d81f3222e0ca27cdc7651ce63e6c4c589d10fa6142c407857f182a29ea7cdccdb03e61f54199833f065a038c53d4d65930e273466d87d5171607cc1998d649dcb07547754d1b93222f146568d1b16e5040666d8ce903e611ec194833106e204047724f5381d212040204f47869a2a94870834720422a3a79bd05306553abe1a1834514f536f64ca89d08a7336f437c86f11d5e14e456480f11d9b19ec7f94eb181b600f2757c7cd1d5d14262848513134232a467444a18afa12842bb4eaf8a72) (q (ReplayFast.packedGroup 6 0x2a3a124c01f0e961b1c3e986c7017206bc38188410faa0ccc2bf8e51103e201c41687510f0a0ad415f91030d8e11ec25286a90492261c0e4897b178a0e3c5f190e915860e8c56948078afe02e420b8806903f2b5468490b4900f15dc24ec0eb1f09007e36390e1035e1d1c00f8e510e061b1c24e90a30ea242cc7978807132627043f885bf22aa308c84a480799521aa43e9810108f615fc7d647ff8b7205d4250445388a61aa224ec0b9093a20b23d0c2e708891d2e3a584851bcd1d2e0d787030172127441685250b7a429c0a7910e8e9340bc416449d903a40ba0d7c6f1035d0dde27885bc835f02e430c80b9093a06ba16bced7138106be16b80b9035e0ddc7ba81631b090dde16b80b9035e20c43a541af85ae02e40d783771eea1d246c24377835e101c05c41af85ae02e40d78609107a1d2c7ba41af85ae2c1457e80b9035e1e846dd86c7162219a45648ad907462bcc2e987f51382322c10c89c710fa27144ba8ca914de28ec503878b07d2207c37f8aa306ee106420b8f29172a140c82b8eeb1e4e063c50647db8ef620923a5c419082e38645ca4749907e192e3bd8bf28a7310448118fe4835f18640d7449d88223dd20d7c1af094238647ba877b21a90b5e16b80b90d8e12743e944e78ef612be20b8824893b15fc88186191ef615da1fbc4191bf90eae30c817b09410b5e05c861905ae02e21c5d0a5227a42543918f351fc62b4216bc83d0d8e1f4c31481008487068433141bd823e2fac16b41af8c32208a080d1090fa502e605c86c702022bdc6908b1282d3262c4d1875f191e0a743c941018a7202e40808b1317ae1c0c3638169095e1f2c5488d13157505a605c8b0902022c3c5898bd715ba1f2c7f58aba81732f5c29c81010e061b1c05c8afd02d206bc51487d2835f1b1c29c80b915f2164c87789cf19523404674416995f22bec3638169150e1f2c6898ab082d312bc56987cb01af3fac55840b997ae14e40808703042a1b1c87384e707562c145858ab7151a02e40de80d702d210740d741698d8e14e4080870317ae0eac58590e7156e139c54680b9037a035c582821515b22bcc0c883370e3629bc51d8a07018a160c1c58bdf13ea273c4e682d1115a140407d8ea513c9035e579871b160a1d6c51d8a07042a16fc4c7816904de2b640628583048617ec06b854d0a9e0fdc4e78c8b19522df44b181cf1c7e11f21fbc80710220fa41aa87fe879f3c8c49988fe837b2f5c0de884d0bc2162c24e41bd89ce0eac5eb85e1020214e405c874b16162c143ad86c70379088e4988b8a837b2b648a690c5097a2b246818dbd1ab102e608083ab1616139c54690e7156e2c145eb85390e060854363801f037a2bcc05c841d044606be579871b14de28ec503838b1ad22f7c4fa89cf053a322c4ac8783035e0b5477f88fc87172bcc38d875b14de28ec50385f30b6a12f46818993132a26446458959195227444cf8b7d0f0630644088791039e0aa477f87da844710745828a3b140e08542df85e5131e27b413782e7018a160c11182438e3635a45ef89f5139e0a7416a8c8b12b223ec0d78e891965088e38d8b050eb619a453785fb01ae088c345897916ae2e7c5bf8b6d1022258c60c82a907ed088e2a68b050eb628ec50381c9039e0a5c6db8255127e2dd423e8da51325035e38d8b050eb619a45378a3b140e2ea42b4846b12aa2e7c5bf89a71022258c60c82f905f6035a05cc3ab0d8e14e40808703042a2f5c2738b0b21ce2adc00f81bd15e61c6c582875b0cd22a345378a3b10be2b6419b816910120e741c585b5097a340c4c982431916242c72e8ac90d1202e4111438b866e17cc3258bdf139e27344858e5d0a0202e42ea810684870f3c1e685b916b23f741c6838b048505a60c883370eb629bc51d85bf018a160c28088ab12e2261c4cf89cd18c603ec31e8c190f2639140b48045053a1d22280c583066e25ec5d18909195e2df46598f1b020e1efc75e41bd8e362c143ad86691476281c2f081bd109a20244f683c50a82140456484bd05ee340c4c989951322322c4678ec713a2267c5be854f1942203c4088791039e219c3ed41bd951a0314582875b15b20cdc0de8ac905ee0e7c87e8d58837b1784582875b0c0a06f4862c71b229a18142c584bd0b72340c0968991034a267c862865ea22719a45be81070d11088e11181068757139c87386c722321b1c27383ab222d221e443893a87571b1c0808bd721ce139c1d59113220e337c3ea8feb0afe0cfc540884d093b181424e51199566344c544511799be44262c29108a22735b453e43ab8bc20eaa888cab30a162a221d5c3ab0a1644266908a84a20f142c54551018b0a2a02867cab521332a2c7798af09eef2abc2c38a7c9e3f2aa419f8a7e89cf14e408087030d8e011c84c836909ce2c145858ee71e3d1ffe4c787ff05ce111a78fc71b1cca35a44fa89cf03e60b146458f1f0491278e68289b089cf14e4080870317ae426427384af1eee2bba273c1010a721c0c5eb9099219e12bc02380ed0b263ddc3ad871b09ce2f7c2f989e2a1ff04bc04250cf820214e43818bd72132433c257c369008e178442681a30b32320c25786070c16420c7c250998b26040484c8b0b0e362c1473185390e06011c27390ef982a2f7a273c6c709cd426687386c7213204047c486c721ce2c8436390ef1fd6) (ReplayFast.packedGroup 6 0xd448104c638b06318a08dcd670235340630c8fd499ff21547d4486585ee2192657c35121411a5e30a8696914319d445046918e8a1a42643c2f72245320630a901698e30d548414c4b8c1e41fa611c59318e12fd62a38fb2941308445044bf38c1e42125f7c4db1e45016614a805897af0bdc2e98eb51379094e1b4825281270244049842a8ebf062431e41f98ebe07e43554baf8a162a12458c3ed1ab23aa463a47df8b2215dc7a98574819f1f0c06743658622386c48340cf8f8a033a13ec25f198d077656e8abb162a2b3457b827d152105262cd810586de1faa07bc3ed01ed033e00f80cf0292163415c81dd1c0e11ec2c6857715fe2c1c565801f020a2b6c58a8b0d133a44844d84105909e151c08287ea8293033c00f858d02920ae64298bd68293033c0ee87df1c0e16342bb82b902922be45d78ad283bb16342bb81dd1c0d0ae656283eb03bb20e47bd4149819e1f7c00f814916062b543968f351382242c0ee88391612398c7cc41dd8b1a22c20a4c0cf1c0e1204242858d0aee1f7c00f8bef10723bdc1b280e901d6016c07f911f0f8e082c15982b9136609440ee849f16e2197c0a485b897df033c2c687df003e1fac6b3836497d7214c2cd836d0fd52f5e1ac87ea975f2c044cb8a351f3103de1d182f701ed22c63f587c706ba456a3efc0cf109e3ed43ef80cf109e007c2c685770a8e041608286650cba05540b781a4820b213c2a38c810cba041474f47df819e213c00f8f328deb241c683445da03e12ea067c45d0236033a25fcac515de2b54559827d151111760678b690ef620dc70c88270832004c00b8dd117de019c27881310b710d961a9835d1365052e57a8aed15de42c457b413f86ca0dac85f40f7866e031425f813e819f03dc2c885770aea16e42da8c7f08c61172058c0b10296033a07bc0f70fbe15d42bb8d7509023dfc0d445178d9a3baa13ec2f719fd03de37a809f0f8e164400f87eb066616fc2cf8577035213c42f88135175e2bd45158a5f15822bdc568827d01ee42a41f69153138226ec28b890b123222c25d7cbaf15962af48a889c112b2312c77b8a7e975f0d740df4ba9984a312a37ac01f06b22eba270c4ff09ee1ee2250c71b1561107e0748e08875706fc562427991d2159a00fc01f0f86007c37a8279003e107c41c83aa883f12842708ab304f22c1c562801f20b626f44e0890b0e02107c8ad42798942138455984a1161212845628279003e1c0407844a1803e1bd425048f7837e2aa2250c4a111ed284617b8e148943007c250859101d203ac2ba848509023dec7c2805b0fd2105c4db48f7803e1c0400f827911ee165c27089b306b2379c6ba8bf5090203a40758a110806447a4f2c9bb0fed26ce50690f107d627944d98b00941b450c58749e591b6458a4cecb0d0eb62c524cbcafb0eb62c024b1cacb162a2bd45478adb1572443410e48f789c209e485f455d802a4302280cfd90fe10fae1f58acc89c31f1c00f441f907632121f5d165158d09e637d801e8493070401f41afa0a6447a08ad0ab160102ce411882710be39da00fc1af003e2c2c08a8b110e3a02cc58284a1035212f41fb899513861f3487b41a98b6a3f4c2de41158f9202ce00f8b05035e02e43638703022a02cc08a8d4f0171045600f80b9035e167c3638b0b15921c0c10a8ad9022a09245798afd0e3606a43a88b051476281c27085b90b6a044c25e852507ee1e144c9899713220a64645890b11ee267c5be87930f2209e40fb8c7507d6107c75f8c8689c306bc2cf86c7003e2c2c5648703042a2b6408a87cb0b3e1b1c00f81af16162b24381821515b2045405c8249156e06bc58585bf15e62bf438d8b051e5229bc51d86c7094203540718a8d0a0222ac63141a9803e06bc38180b90d8e15746a78b0501672c4420e8afd16161c6c3a98ac9042a167c68d899f0f260b1405985bf0b7216d425e8b731326265464589c317c643dc62881c906c20e7418f90bd081605b422240b396161d4c57e871b0f261e4458881a91a5e13844e089c3191626545f183f716ea09e4059455d817206bc00f8ac90b3e1b1c5858703042a2b6408a8fdf15fa1c6c582855d0b7216d408984bd07ee265c47b8c7503ed157600f859f0d8e06bc5858ac90e06085456c811501721fec41143cf8f262db44ce411595fa1c6c58287530cd229bc51d8a0716223cd41d18d391382270c8b98d4d079e0b4464589a3132a097c5f1879107ee138422a85051e46253446e805710e6002c0ec83eb022a0bec2ae49318812102c5ca43cf859a1d7c69c42499e1a178441985b50a4a39dc41340b38a0a09741e782d4803f02cc05c801f0b6a14942da85b90d8e128463f80671262134200fc0b3003e02e43fd8248816702e400f88230ff624cc36380b3196239aa499c4171059207e20c882c8fff022400d84cf026216f2059c4a10ffe3e1200fc01f0166207c05c86c70f9a118487248078a52149423280848d2f210464940b3803e06bc05c88070d2e217c3c28e110d8e1284059803d12631204658910290bf14a47eb40b38166357c2de84f10b71207e37c801e900f06bc3a480b88e97121488143f78ce2361a1d5c2491045007e05c801f049202e400f882284930924413438f904e0b041fb424985820eac2508b6b1fae3e1200fc0b90d8e007c420824915b61f4c684857f1cfe))) (q (ReplayFast.packedGroup 6 0x12442ba835906521f143f1820f1e0a201c35e400d80c227843e387c51efe003409690f5219a099c106839307822e340f84f7f80c21f0c3308f7e9c331bac5f84b3180c245ac782848d16613776292852119dd278603087c51c321f0c3308f051bba12442ba89e10fc633b24f0c9a522d62e8423284f10be22784254826889df005c00a84ee9c332d642da8f91092238642928cef09dd3e465ac85b90f8e1f0c093812d21ea32b41c9896b219a3dfe5d085750fc61f7a733c96b219938660458089147a16d26eec0610f861f1c3308e190dd63774701839321ea1f7c1338ba09bbb0184375800d024e1f0c3e38e190cc243d43ef8cad090601041c9896b1f711f7e36186bd057e1e1a163c2c715ed163635f820d038a424c7f640ff8d86352c35e40cf8a4a148435e406181fe018430480cf097f104478440ff80c203fc30280ce81ff1f143e387c300c218142c685770fbe12fc4298d751b4a41a47c283fd01fd12fe030858d0c0a35d425f85768fbf04b40bd800c897f1f1c3e187df097e03ac6e2916d137237741c940ffa01600343308393025a049c3c0874701fd2ec64bb8f851761052642786fd029125de1ae8dc281ff26b40358c3312ee459c73380fe9eb327ec5474f238ce21c52780c6d119e9399e29d847f147a3d62691c66912fe348a3a6c74d1fbd37764dc8d3d9f5225aa682cdd90e7d33961778285051e0e4a5b8cb711a7932b65ac826704c634f40414bb186ba2ec4526832a93f72a2454588db150d24c64988ad483bb0584212406180c218640678ec90f861f1c0ee813f106e1644882882689ab100441341dd8c32164426a413f81123862030c06103ba033c30b861b13f61f143e1813f01fe16441c5840306560ca42b982050562012425287dd1fa927ee428835907161fbc502905092c7031418a47ef85ca100c7ea469593f628bc5318b4e89df010401e857c896f0224043812d01021ad413484f10d29077603083fb06b2305c0758a2d0652077430b85732296447c15b83930736402c2d9847108c9077603083fb06b2305c07585910fbe35d44db801480c31f0c3e3809f00c2033c30d861703ba42ec1c584ef227e13d40df8a7e8717038c1af8fd91cdd07763e187c50f8e0184067861b0c2e17cc1ae84b7040a0cb407181dd12c63c041c544b78836452a069c2e3040a0942030c7c30f8a1f1c04f80610df6164425f8fdd009234142f9902f081a034c6ee8481096e12e4233852f0fde2c2456e8aa7162a2c041d98ce48fdf399c780885d211e0ecc3f78cad15a53c064e089bb12b22e7c5ef8f909ccf2c1c57a8adb151e160c82d4ddd9bba28042b98e0e9a0b1f143e387c30b221f7c6ba8e191b8a45b44d68fc503e133963668ce4995f399c1cc4c038f721ebc15a82ee9753341466d44f58ba6152225fc59106ba12fc27a8dc3136735d424e485d8fea1fcc39190948a932ea465344f59e0212fe1ae8dc3205e0d746e19056894b12e425b84f50a91107e5608ad1150a2abc1cf88ca82a337543e1885c80c301843e1885d083e1f1c85d8151097e1f144d941518b22038c1af81510af212943f5441f8f86217483f4151995e038c1af841f02a113be0df8abc80c3164403042f58b7a3dfc2dc42c38b063c8a030c7c310ba1e043e387c5029641fc7ee82c30be6185c80b806116122b745808b0f154e300c55d4061a166398c03084ef15722b6c586882115490b0e2ba85770fbe12140758dc5002a099c105839305ea0b0a83fc35d1799416e0c88640a0af185c30d8571140a2ec24f4c58313d1018657c8ad315da2bec5588a9d150e2f7c36889cf213a22b40f9806118c50bd614782f4a05f185c30d90ae9b8710346e15023a1f233a2810c71b1b41300e3a988208943128455a46418c82300c5ef40d3825e3f74074840d016a0e540ab80d297ff2ffc6315017881a103c07f4fe3852607c27efc29507cd31be0718c6e9fbb3bdc071835f1cde185c6e28e089fb329341964fd7807a00fc1964fd5889a111c7e9c153034d015602a87f49f8323a46594fbb88b62fb27dac1f307f63eea7d9ca5115351d3603380650e9935e65028f851af13eb674782689ec33d8458a4e69876639a2443c045110e11ba7d4c12707353d4e30f8415104d3c9e2ea818d0c793c8e4ac88ad121627a2786cb7907ed390e1958e4306613866043812d0b7216f42788e03134a0e647e084d09b0b1e5c3978534926344b456947db907e3c3470c8d8512621f6a786c83f104e38644984eff86b641d26d7c36b1b5d3b5e3868e82820b1bf40824ca58b2e329263bc84f0df6151c63b4ea995a6232c5434e53882e394a74fc36d0b3a3d0a735c4091ca720dc3ed49cb873e0bdc46589cb14f538fe78d91129c2b0b9c0f382529bef27346ac4c2f8b32151c6fb41db9112223443188d9017e0c4418a833503b5150e2a18c2e9c23031c2ea85689bfb031c2b447318e62075c5be488b8eda222a528c71b14a130367c28dfc859f2134167441f8032107a1e4c41718190a260bf8288846b0f2411a42279ca6089a4f4c33713d137f6502908c9b071b346c142cf8f960b3a10fc80b043d06be1a681ae82d31b240b442dd87fa0b7207fc01701fd30363bf8c0c8513021c1444da590a23ed226acd6709a9026e365809a84570c0c11541f98cea07e2357c6cd0d5d361e33890569abf) (q (ReplayFast.packedGroup 6 0x2c2c7b28afa8d8b28c448e8aa288c7118c80b806088c7021c04586190d8a2bcc2318b110ffa10243ed8e3b104e20b45858b051a960aec790871d138626541fb84bd1b7a3ebc6e847fd88c6186420b8827105a1dec43044638c32118c2048eee88c71b143fe8ac90c322d7c579808701162b6449984170efe352c00f8faf1ba240cc7958d7f08c62e7406a80e3151a12d4024903b156e0bdc1cf8bff1195263e2c08ac08d8b18647d686190116263c36280871a7a34dc00f8ddd1cee352c83e8faf1ba235fc80c9033811606a47078082a0333cbc80a84b514ba0122362c61916be263c04586190d8a02cc41a902f20662bc456b87d31d3a2c5c19c9018a067022c30c898f205e1b1405988350fa62c6c3eb8b170f9a43aa817c57f220615dc24081a88d8b263c043808b0c3238ec3bf82bd0d8a06a42448b9c931f104c30c87fd010e022c6dd88270ef6352c15d8dbd10c11ff62098619104e1ff44c750198f9a2ad2777c835104d2d7e3bd8b5e931f32b4777898ea02f186480c46c580361b1480ac4631ba125767a8895d1a39403e5638d0d15893fee19990751c45054e223844d201621a414a815307c93fbe2e991509fc72af470d8aaa9fbf2c5c3e94bdd8dde2f727eec7f908953f667fc87d49efb1f5c8758fc519be2ac26efcaf3156e2b245888ad9151a43247be8dde9fab08247f74f0b9e1616f27e2ccdf189e2a1a7dcc2691c953eb63bd89329f53124c3d94f91808e0932707c4171c1d034e1ad804701a53d9636c8aa085af1cb433482d70fe134de69b882c9ea7105c83c4f0b8a42118c17a4f099d9e05dc4164c6786d2319a266c067099a02040984eef88263342656ccad1ec93b2638e89c3132a0fda73cc9911e45399e55a86d5156139863818de89cab2bec3a98af89c3344d41c34e07855e1eca700c3510655377643080b28f3736ec3cd88269b7b10c47254d79889244dc2264b318c32022c2489055166134f63bf8e3b1a6f208c2048860993744ac5604c3795fa1c8c58841a98352134417a806718fd2f7610386c096d3063c2124b598ee62da2598cdd1147a37741d247ff99162f8a3f4c6d71655187630e8c0a897f08241ae84ad9ac2368a251c5bd0b6a053c3ff41f1801a07c430f8415025a3d4c7648f09105e0d4c1ca839b1b7a071472a4353825a083620a874683e300340308b59041a104425f84a3003604bc2568c37072a18747fd8d79105e40cc1a981f0897f10446cf820f206201f435f87e91049128e251800d00c212fc30e8b311af12d66006806110761004764900f0c3a35e2598c77f010629c624186bc895b018400687df003204bc5ac80130b7a1df42658d7709591f7e2098e3a897f00340308f7f097e2f7471d8016897f1df424686bc841b12fc00641f19a8e380c730400d83e20834785800c8e8f021c5fa45b399360052106c061041a1b94006858d091203fa1bbcd37101d0836006820d02fe01843ef808701121e1c1bb420d8f8601843758061001a16345ee90f50d6a278407f81f10f8e29c4866820d07360e4c3e285b10b66402c3a38fe306d639e41284a7180c200342c68b3083e3003403081f10dca16345388c9b202a0052538c061001a07c414486e50b1a2f745388f7f00261ad461b4a718dca163400d8a708b1b149c29586bc83e31f0c0f843778dd616320f8c1f1001a01843e387df0dd60ddc043817f0f0e16321bbcbdd002a43341338d3d06ed1f7e03086eb0fbd29c65d080fe8fbf07c403087df1c02021c35a8bdd14e1380603081f1001a43d4096817f17eb3eb41cd4b3197ba03fc87a86b514e330dc5d049e1856a0ac435f46b5856e0aec35f41f180c200342958a70801b0184375800d00c207c41078bf089ef2fac4298597097236bc024400d801a128e3758060801b003403081f1019e16f409784f683e301840f886e50946007464d8015025a0bd2251c00d00c207c4372813f1efe2dc425189e10d6a35fc2318bf493c31b94043826317ba0e4a251c06103e21b94006813f13c23dfc5b8884f051e01646df43778382070c35f8807072507c61bb800d00c21bac00e82f5025a00541068267219a1f143e387c30fbe2f742c682b507262cc4149885303e20dac12884a30fd52cc600e8d4709a216d42de85e3025a399a27bcba11c0d0dde03086eb00c21f7c5d0813f825e0ddc5ac400d80c204fc3728b311936003404484f69b7b380c2dc4d4780ce3802598c061027e1b940068775019e1af42de848d21fd003609f800d00c21b942078bdc895b26942f8826902b63bba09fc4ad00c204fc1078e18895b00341fd800d027e1f0c3e387c5166204bc5ac89a51c0612b21bbc3771a8d04fe0068061027e0ffc1fe90f4827f018437587c3001a01845ee87c7027d2f7607f8a4d16d61afa403c2c10f0d13fe3aa871b0cd612de3898dbd1021003600680610dca31a425b44f78eea29b225bc0610dca13dc25b8c9b17ba005225bc7c30cc201843728f7f13c2269425b848301fd13de3e180610dca13dc64d8015025a3a3c1ca839b038a13fc0ad85b889ff39541f344f78f86198403086e51efe278440384630d6a16f43bb81270d7e17c415884ff09ee1eca7bfc03f00821b0a4f0c5b50b7204b407f84630081201e3e189a500c21b9436186bd0eee352c134812d0f8e380c1cb400d80c227843e18661001a) (ReplayFast.packedGroup 6 0x39723cdc90b12b20cdc46580c505ee0c5c566800d15d63a6457b879b154e075445a479b8b2e25dc5f989b30aed1d3e7bc8ae90b822bd23a5ce7f065a0cac308860d14991d26484891b130a0c5c17d861f90c60ec444444d185f219e448d44bf8dda12fa067c0cf09a103366098b1f080a2daa02dc59301c60da4023810d18ce03340cc861f0e961d242bd848100b51d2e30f80e318d5187e3e580e3008e320c30f8e1d0d8e1be437f86ef0e0218848718d2102951d0646d8ae48c3f011c1b480e318ce06643a4861f0e811d260ef907300291d0602383690cc3038c086803f819a00fc03d461f94f2005a30ec6210ae918665858b49160902e600f80b8807b007401e46098116021c1708251149a11120f2c86903ca01aa01ec03d0abb077c100824e8a33368c1048d6089df147c295866489af152c57544cd897e0182231c0610c0a3002213c3b305a621d421142d7957e08a455640e59592219455b40b38362141429a81d911ba254a00fc0b3003e182441c80610c3a0b5c0f880e48827005c2ae43e39f0a28144ae435396de3c8a124c2551e45071e2978d708257270c4d186c719ea1bbc55140b3803e182409582490166217c41140b3816604ac12480e5803e182441380e520ee404c0e342498256007c3048176847f1ca4395888c82ef1044413412b816608fc124801f107a18240958f0906a6162c3a5412b8492007c30487fb06a605dc0ba812b173a367c5d0423f8492007c0598609025a08fc1a943a5952e0d1c540423f803e182420890290a4a14a411f914c83b70e7c75f81da8167007c30480b3082e209a17ad0b71bd50b5e3bf882283ef14d409fc2d51202254a059c087003e182441e8841106607dc5888b0b15b21c740598ac91e6a270c4ca8417126638ec15f8b051f5e0fdc25e8dd08167092400f883303ee2c4441e8b0b0e3a210456c860908261f7c09f81271b762c144e089c31f121d443388959121632a44d18995151a3f447808713073a2a8c25e903b229a1d344b58ab70b7e08fc46580c508f61efc2b68d25016609ae23386c70d45092600f86090b723c2c32a857483ef007c420883d010e18247c48417126638ec15f8faf03ee40cc80a85750afe09245458fdf0f9a32c2124c01f0c123f6c2ba41f7803e3e24420883d03ee090656b8d09151507de00f883d0c12105c71d8933057e01f41998faf0fae15fc881848116461f546988041162e3e7454f41a988f6379a09fc01f0c1234bc62885bf073a32b2072c61f1b11007e00f87c5027e18646c481f7103a039400f8837027e07c403086191e0a3cbc044824103523dac17a42418dd6120c25f8fe083ef04fc30c881e827f04fc00f81f100c2118c30c8c0b002e00540e3413f827e007c0308463103a1bac53641c780260bd46e88013099a134209fc01f00c2118c30c882d0efa004c00b80150dd63dfa072c619003e20bc413841901ca007c0308619105e302c2318a051705039600f8619105e209c0308d7708322dda059cb0b160a2bf458b82d6803f02cc57980e51622174c09f8ac908c618640e3885f1b760fa40fb8b9d1a0212f42678241160a007c1248b0b0fb62b6447583a320d6038c1918327138e266c5468ddf10fa06447aa842706820b1455181df049509267648f2084833b740e341f7890a071e059813f15e6118c30c8b9502ee36ec3a88f2901d62e742bb8489003e1e143c587db0f362b640e38afd0902125417a86a30256092475941c781ca02cc5798b110ba604fc56488eb138a25d44e18995074605745378a3b0c3240045b9825d097a2d442da85bd151a2694092819100d6190c26b850516790396059813f15922bcc30c80e510be36ec41183e9106a2b642428b9d01c62a3410e81f681cb02cc2318619172a05dc6dd8c530f0a03ac8248b9d1b3e039445c413f81662bcc23186190b3e10448148f29104e1d440e38b110ba604fc28187790efa14a45858861160a2e74790871d0ce2038c4e089c3151a256465489950e2a09547258dbd077e07cc55b80c50ade38043648c1a838f104441390291e5640a45ca8d370263412475940b388c6186427780b30cc2217c6dd87490ff6007c0988485173a340483580e3064e132c28c84cf074a09040e3826b050a1d043d942418d4207846f441318cc21864277885f1b76101c05987490ff6007c04484631e0a12145ce85751a0241ac07183230afe132c28c84b5009204c42dc89a507c617c43a78159048104c602490bd13b604c475082418f66090418f8f7c8ff702242488b3109963402330c0b309de186420890290cc238b43bc85250a5216d42de8b9d0aea049c071857f0be213ec7ef87cd16661fec5458cb18a162ad23fdc4110fae2c6c199869319122a7a35ec1f314b9148636e86bc81671f24277861916c23bbc58b8f6501661fec2908cb10ae93d9630c84ef082240a44138f2b8a4a1fee3fd85b49e1b11f449f891f198d3bbe2778edd9c5a12443be887f173939de2c2858115092d460708edc89df1864231835301d605dc09f902f16a105de0bd81771e162e721a9c01309dd04fe2318619027e13bc0968353003a0bd272bc11f03620e1a700c71d1e19377620c907700263f5a69ecaef19be2bb269bd0290822314c3c24b5f875e108a421c2d1108525fe71c897f199d28c61048e56923b037c70047fd8d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3772754c54b15c53a562a58ae09d23152c54c4e778112021c3c441639dea058c2738b769ccb2a5417b8a929cbf2b3c1f68abe816b02d4040416382c6374c6294cf5829e0e52462cacd05ee2aea410cb53196520562c886eb091223140e9c52b1029073641d8096801b29544108ab7155207340068aac839b208452883ef07e2286c52786d70e3633d44cf899116ea340c2628b2d11e2397c0e981cd04c10036405800c9cbf19ac82c4e5d904e102c06e4e3f8346215422747ef810e1fba5b8c4e70c25036e06d8a93067e29ec711833316e22a540df8e33880e39ba5b8ca93067e29ec71183331f1518c65e289050fea16b41ce8113072d11063d984410f5d0c863918a9c81b72a4c7118333067e18c44268aa510aa2a844208aa701e22a547198a7b03460c841ce83c10786363c812832901b607cc71f813318a227044dd8ca9173e31042f98b710102083c54f86cf169138fe1cd81c5088b0adc5fa4321888a0c845b1d027065118c653d81a315262d8c719844d08920b14719828f05e23c4c3188825154d18c61ce8e33154203c454a83c522c22a9454f86cf0eb618c2719c40707f62a9c705c0f115292d8e53d81a310020f5c0718b629a671de481443d787ae27f25b1ca7b0346321469980dd0a7e20042df8a93154a382c22483e9080e0fec5538a95137a26ec5cf88130be62d8a705caa514f6068c6428d3301ba14fc40085bf073a016470583e9080e10b455390c70ea23322705c15b14f6068c705844c9a6729ec40081a3080a037c6998449089a056c705c28f204a0f92400c59922350f5e1eb88009a67068c2028c6b0bd215146998662990b0b948404613990a1a5c3094e018b32199a30fc05f011a187c18b43d587aa37ae42688088c27184c06e48d391a616b26efc28d05dd374e3098dd28c8317dc3204dd38c2a03726e8c52702fa0372256c2090dd212b26e7c2090dd20d3c6b090448e930d6c837468d811a0c4c02f831705f60ec45a244e9866a0754366866912f62424679868d011a0c4c274846b0f7e1d22666c17102de0cc23aec6c90eba33343c84dcb82fe037228dc3b30a3536f61aa8c1688370224045841a9b7717045754cb58cd211ac0148ca90a9630643ad88cf0abe203c0dc89cd13a224144c889a30d7232d4054886b11e61c6c4fa8b75194609c264ac751192936ce4bd8ba31c7d36be31180dc9a6b17dc69a4d89909e39923fdc7fb160d35de76c8d71984a3d9a69bc77107e620425a3c5c3168e371a121c85504850f8e205840907c510be21790409a3b2c445898ad922a62b22512c48f134b15d430688158af226942ba44a982de197a1e5c585151504ae68584890afe15e42ba85f302fa3404302860d0c1e03742c684a920e2289436386e70ea2201c8b08333069a1f545858afd16262b9c5518ad90e3620540958ac91db20f2c5884d0b9cee437a680c6e10b1b163407f4085810a2b82673cb0115da17dc5704bf19ece172467343ff87fe03723c3c6bf17e21e1a042c6d515c9020e829904481030204042808301b9335680583ff089532c60d1859918cd32b61b68dd2993f17245734c9b8eee1dd406e4c8d943a15f2641c209208a0d3c80842d7a1663f2c16b85c3193531ae42689ed0891304e2438e0a97fb2c441bb8b1297f311242268897226d2fce57086d715312f6657f86d715492f4e4208bfc977f0a141784bad86a239ba5d3c83d0c1e20a2598c599008e2cc25cec54b1f4d00f6240803c972b105c20c8fd501b906ae0238e7f01c6342c0b981aa82f728c44518209163e2dac0bd832c855b203c156881297070da45ec4b77883203724e5c39f13963aa25b9cc3f0ad1070e0e18dca96df38742524b518e5a371a17ac60f05e92cf636c8ee487c7004c00a8b9507c6347436987d2940b1ef417c82fb10d6345c44c87710d5526ae1fd8330882700545ca83e31a3a1b4c00987d907c6347400a8b951f0a28141a18413135523ee3a98f0088270ccc20943e3802a2e5401d89ab042a004c63c83e2813b23ec0c5809c81bb00545ca801301b900ee00a8b95002600ec00a8b9500261f5a599c5c10a962e9a598c5470dfe12e253ac2ed0dfe36b2500c8111cbe3d6a4f0c2f717a5276e2808db3165500562c880149297256474c4413880e0cba00ac01519a9005e2cb86fb1d21004e00a8013002e15fc50041af8a8e12ca06ec7d7007603744d5403b8fa61b1c1998017002a004c01d8a05035e29d458d86d308262eb44a541af8666005c00a80131f0a06bc5e0894a835f005c0098e33035e3d4206ec7d706860ce41f140418b162efa01ec04706ce037401e80409367174c58a49a58ae605f407f499b8b22257624486eb0aea163407f817d0af124ee061856892670e747b448eb97d23c0c070904c91472c7c24782090dc62fc45188faf1efe367c7ce849c8ecf161c2a585c10fae3b8c2b441a58cba19940aa81a4850314a425c4141898a1d9c38940c990a6165c6d740a594b6007c53b4007978a2e8c2a58f690fe2159c140814109d222244388057114624ec00380c90616327c4754007800e029477d48eb97463c6c268886291bb397474a48b9962a17dc57448b39b9e2c5243acae10e462ba2432c5c915b5217e4f08c8c903f22cc07d481d8c1e19723fdcb15133a203a3efc20514b910de5fc84371cdd1f6e0ea86d70e5a) (ReplayFast.packedGroup 6 0x1dcc04b4b3b846a0d341fd8c17167635de6bb8175003135de8a081750265354e1748cbc986b30d43b78f5e994b358419444a389461b1c0168ac90faa1f4c199857f0b0a329453f46138c020fc4409451b90821f7c30944a38a36128a626c1a310aa2e0a28dc58b0a362b140168ac9189a0ccc6528a7f1e3e1f3456186cb1ad9313628d8ac5005a2b246268d91158531362c5851b158a1f34554802d15921f5428586d314fe2a5459fc35b0e952cd61d98f6893d70d14591451b8a32128a0e9cc090912074c59a451989123eb21f5c54710aa217c64d8a6c82e7082474683551ac100b64cd87c509463134562802d02e6354c0308abf14fe1f0c56587c70b92454455489c1018a3c2a0b9cd5314fe31345628583158200b43e38172805b0d643e1802d07d505ce6a98a7f155203142c18ac100c231345668ac5157e2b0c4f58a53143e2af428c8a951f3e1b342748987133e27343578c3d02e62b1c769875b05a6368430087970e5e2cfa0b9caa9157a0cdc3e181731596146c61391508a3341fc42785189abb25542b44d538b2a0d7c652c74b094531366b384a2930b165c7db47bb839e1eec4c24c0d83460d5c22641639066058a51ec6ff1b1527e61048330928f01ec793820514390fae1f58aca902b2d444e189a311f50f4e176883f080e30ac3f38c4d02de0f4a3f3c40706aa111a3f1c2ed0a8e1bfc53a87b90e7a1d144f889f904860684295803b9d76112c160803a8ec7326c78140418c220384020459b8ec60fbc40841738f862b2c2e48abf00c212fc2df84a3109e1b940b9848786be166c3f541738dca213c02480170b2e151c65284870cba217c0b989468a331f0c56587c51586027c56383eb0fb62b1425f8a9489473cfc28c8ac90946273c4ac87ed227a2b043e387e30c4a3b744cd806089473cfc3f68519159244f456084a30fc7007c04f87c70fc6101c6ae8abd0c42329c4e089591dee3b723f1c7c515861f1c6a987e306561f9c3f085770c463f923f1c01f157e038c0758edd128e256472989c116a22b1a251cf3f0a322b243e28ac3013e2b04566862514fe160c06284f5157a0d643f1832b0652128c55f87231aed128e07580610422083c4a380e90c2e28f425147e387d2204c2f985f7157e018440a904f0fc615d2312c35f071616540718e6f00c215e473f852702fe189234ec5fd1e0d146679f8ac10b0238a428c8c0d158a1a743e68c8399be2b0a34ec5810d39303628c858119061a766278aa88a33146453f87d10fda0c0c34e87ce8d431b8c066469d8b021f5c3e983390d8e2af46c780cd201e0bb412980d3008e1a743508c0d0a7a366c25a40cd819a3a3228cca7f06b6160455487cd15861f4c66f86c70a322b12714cac1152a3f5419e8aa90f9a38a2003cba3000e3d9a79fcac115961f243e187cb15862b2455485811f623f5c54a86d91e7d3f5e5638acb15821f0c56485810f962aa43e48ac31fae0ce455e906119be2b127ebcacb0f862b247eace9d15813f461ad8fcb8b2606aa7d8cacb15821f0c56487c91f9a2b0a5edc2fb017e0c4a3ddc7bb0f7e2f6a7d7c90b11953eb62c589a49f170fdc2d087f09e4f163c73f481f903e15a20edc2f703b5272e20e89ca8ebb19a43ae4427866a109a784c1791e11107e5a1841e92d31f0c4b44747866e146a0a0c67102811cc60408746825f160c79341298d921cc2040c129010103a607480808197032c04040d1825e020200dc01b01a104ce00d8132803300640994f8595063da4547486590ca2b3a694cbad01c601ec20c8417149a34a47bfc4850b2615ea7bec1e10df2092a7b5c1830cbd3d9659187d50da62a827b0c53b090a12c27adc60f10c11d7e2e0875e964f011c59347fb91721fea7acc337005d3b4e4078ed321e520e641c8a8a9eab152c5674e1f9c3e15d24d9c9b315ed3d462e98cb29de72bbc7798a88945b28b464480809483068c5204c6d8b1631b2760c7bf0b0215a269acc8904d130c619482b10c251d2e071874a9267170c69a4839907230c4499809e98630db441d84070652209c4128d8f0a56352a499c7c5071624cc181859d186220e26c4c6311399046608c8b4e98630db43e180e3182e1d2c85f493390723754064883b02a3054457848398b3a0e2c56b822f12660dbc6ea809f00c20ecc5728f511ed22bc44dd8839173e2c3c60a8d8892672a8411787c50f8e2ad457d81d515ae0cd41d9838b16061b3449943179d820c5a5d0c0f1013d24ce51a88dc886f12fc8a1430f98620c3a1c5c35f0b2a39fc592838b145a10da1c5c595164a124473f817f0715205682784050d861634193903e886f2e842b98d9e82a30544380881482a3189c1b78151179a011c21b48158c4e1f0c8aa8b0d15162c3c3e28afb102a2c0c030866915ca3a642a5895512b22f5c5cf88f913820fac4998f249ea3189c0d54815902a302279ac59100213cbe25f80609e57113c22381710ff13ca610486c0882b105406e4f138c1e208a3edc33516720ecc3ed89c09ae335c46534f0b92b23d9a612ca9115ba3d846128cb2926324c456d4edb9eb22a4239ac735076a3b6a782c5c9005d3bee3108fb09deb2a3c6598af49ddf2b446598a809dc7048c1cd420384062e3276ecabf14fe3a6455441ed9a5207b2764cadb1fde2b42262c4c5200538be71785aa9d6717a44f64ddda026)) (q (ReplayFast.packedGroup 6 0xf223fc8db0fb62a7a20acb1515ba2c0458787db154d0f466378946865f173c4464321873a0ea41c9802c85e30b0486a42b59f8620a2140c19d089211341e882f0848b1de401ec415104d00563f68b59007a30dc00a8e8d0e46305200ac7ed007a30dc00a82451166160c6b38ed2848b202c00a857f146a1fb401e8c370df62d6438c85831da6213c2a38c770fd61ebc80f87890a52005a11dc2810f1100563f6803d186e2d6403088750b92005462f823b018a35c211dc7ed007a0c8461b403d96b21fb401e8f94800f1724003403d84763b4c2c0823b1da6005462f8a3518f230741228e8d056a0cbc15a801518be1fb401e88b304763b4c63c8c1d048a3a341b38047146a1bfc0698ddd0a7a121425c432f86ce011c37f80d30aba247406e832b0a7a3ac423f84b8856b08ec76982450b263a32122c0151852317a11dc01518be08ec2cc8d091d1908ee3f6803d116628d437f883d0a8e362c6e987190f5e1de406e8d53197a00543328197033605c40b7806b01e612ec11d8245065d077e1f88de0807b2d6451a87ed1f2a1bfc00a8c5f1a123a341ad8a350a6e160476985470afe005462f8d091d1a011c38c8b5910160ad4328801518be34240718e8c8027120424280470afe00f4086810f007e066c0ef8c73002514de00a8c5f1a123a345ac8a350fa61f5c3638ff906660ce460e8fcb07c7011c2ae85470b3230bc25d845f0cc10ad62bf87af0f7212e473b8529056a004a0eec6111a81061e1f881dc820b3ae43fa40f380ce151427d8e5a802b1fb40798c370f8e1fb40798c37020a22cc51a8851002904560bc8e42820b30743f680f3186e28d437d8cc30fda03cc61b8b5900c221d40828a3510a239443b2854b0b92203c1bb89cf12b2233c18583591ece15fc3f54105946a1fb40798c3716b217cc08288b300c221d42fb8114820b17cc51a87ed01e630dc42884d5005a061c0828ed286431f1c60e41878fda03cc7538c36822b36947694105820a027a079cb591bca3fe43638cc3146a0d5470987d71cd63f1460e80f31e163cdc81d849c81e730747468cc31bca1b2c3958a63146a2d647fc82ed0da61b1c1f187ed116632ac7698c650e521e2c38c80890116140c29e87b30a56149484a8641022a0634061818712b222b47b38ec10ade21d47638887064203540794187998628d44e089cf10ba2e2c1ce83e9113d04566558cc31bca1b2c84a872b14c628bc1f187ed11663b4c20e8c650e5208fc4448939022a03bc0c388950a6e27044e787f88a6f2564760856f1d8e11ba08ac729146a1e2c6328cc31bca1b2c3958a63169a254429b8889195642541f18b59022a28bc3f688b31da6107460286430bfa25c44b78895178a2e7c3fcc85d1a6e0ef2320c1831b721fe40d385b7026a21d45a68ee90c8139ae2c9804701a634540cc8e7f1c3a0372709ccab0b023b4a6f2ccab1a423b4a1f1ca35107e379477d8a35107e330c1f188269bcb28d441f8b590e3236bc172877b0f621bfc7cf4daf8c4236ba6d8c85516e1349e42a82ed197932ae5ac87ed19563e5265ec547197932ae51a8547195534462e78de499872d647d84cab946a0bb442a8cc2939714fc4e540159cd63bec655801499df1a1c2b64a71907a36346e988228f4b067442a87a50a8a3352360ccef14e203a43604c8d8dd23ca2360c6c104223232609c77518252d6651a86e7091233b45ac80eb1efd2d663f69071091236c42bc858b0b223b4c74e8c36939720fc7094321803e1e2429486170af9076e3d88df90f1104160ed8c5f0fda04146d88d27003e344443a41db8fda04146d8832107520bdc3138a351f6e21d42e18b9b061e27044dd802704fe07540e5890b11f228bc531872913963a540ed84c70b5617cc5ac8ce693970bdc60a89ca9f6f04141818627003e06fa7d8c72315f1349e08283030c4e06fa082c7ed1a4e317c0828f2f10e9349e3f68fb1116628d437e871905da214400887b90afe14bc79785d310ea17dc6934fb18fda007c43a8a35106e1bf438c8fb118be385c3b98e510a962f5a7d8c7ed003e21d4082c1051f620cdc7464105946a16540824fb1946a170c1d482f70b22015406281051d19344651a8e9f1d1a160c6884f9f8fda3e566d88fd89d2b3e5474a4ea7988628d260ac59d0fa21fb403088750b923a9c7cf8ad3182a3eb61d98ff29f3f3a7c51a4ea786be3a9a60ac7ed1166045460a8376820b052408288370c493a9e51a88370b3a3a9a7cac01f0f8e07c479781bf00593cfe42a8c9b1f2a3cfa7bfcc9b14e203a27afc8550c1a184479fcc9b01ba0b943d84ef786b63bda2c6c5790aea03842c64ef781c62f02769c72315d93aee60980dc9b6336c47698ebb1847308c77b4edd9ff21f4a6d8cdb11d763b4c85983211dba30726d8ced31d7642cc5528db115723b7619e8e9f186d36c67698ebb21663a7c61b8db11dba21548704edd9d763b4c76e8ef69e17100c20280dc9def414c5d64edd9dba42cc75d8ed31d3e30dc6d887191dee01ec7bf81f30be614ac6cd909a9def038c75d4edd9d7633dc769cedd154a2b6c1a183351da53b76190872315a60d0c19a8ff29d773aec746832106760d1c769c09f186d3aee5528a8f068e30dc19d87c715713a363918a869c5321544348449088e0684175806a9053374c4144d9b8dce14f43d74097907e) (q (ReplayFast.packedGroup 6 0xea43fa801f06da327c33c8865178a0ea43fa822909d61bb441e894b1206242417b8339197e246c5c883110c5a16bc0da888d1c6a19dc386801507060e1c1f480a310d628cc3b986dd056919e64328bc507521fd411484eb003e252c17b89ef14462b3c48d838b8cf21cac1c54865978a0ea43fa801f0fda21945e283a90fea007c1b6890905ee327c19c885d8ab60c420a9c4472112054a41cca3b140e2cba204c825104610246e9411986da281c51d894b12063a0c622825d022e0462376c01f178a28021c5c9031cfa1c341c546e58b46365c0d88c86871737fc1c3428384fe412c141436d87160db45e283a90dca3da457546e587162f143f68d6713b50e2e1b6801f1e5e03ca1b6cbc506da0e2c7188f1c87172f1433d836d075221721b6c38b10a626240308909178a0ea417b836d12fa44cc79986e50dda20e40c98aa092fb0e2c4c4806112120db43e283031e721b94376916286db0ea417b833306d60db4188899d018a3c5a1c5c98900c225f44848bc507521fb417b830306e63b2478c913315ae1b9442785970fd60ccc18880c507162a024c4c97d178a1fb44c48865137926265e28989140126761d482f7062227747434989931226744848bc5141e2fac3e286e515c244cc5724a0f87520bdc5418193097e2a624c4c989133a3d12500c7ed13b71d3c4de499d978a0ea47b44989978a0ea44c48f6915c526264be83a905ee236c334891b1eaa152c57289891e6a3a424c4c90912f607543668e8b062925f65e28b370f8a00524a8cbc51a1d252e5e289bd1212172452d894b14de01844a880c50716291a4a8c07100de01b4027804b009a0ea417b83150f8a1a540ea8f2f1495252e2e4850b148e296c2e98f8914bd1a0653186a114cd0a0e340828292730b9442a81a31c7e113402c905e918301ec7c38e6e916b03cc553833d162502e636e80b88beb1ba405c45318a6217d431c40cd961e22d458088b3161e2bdc5898d211a1a1b1c36d8b09019a2a9a459cadd1166230458987d7067240aa460cb0f116b22cc4908b1291672c4c2c08af6913f356c351475f8bf21d7a337c66f110f0bf44d347ff9f9a2c023edc871111a22ec43584551e591e6e8b0914f06551ce62c781dc8e6f2a64556822b157d1c8e357877107de2622380c73712fa0862375c18b076e041227bc14b19ce13dc2fb88b90a93236c57144f795ca17dc578448798ae3b6223bc54108ee12ea079c7c5133603cc5808aa70f8e2aec2a48af700c236ec5758b090d9a075453b8a0f14860c5c56e8487161e0d6427b4487890e2d4227bca43141e29dc58486cd15ee01846dd83171f422b7218bc1d5066a0ecc6538cf1061e270439c82fb05f2242c18b8d94890f1ffc4e044838752015220ac19d19a903ce20a80f30df61942079c597057203ca20ac84f0ca10fae3758597002e151c74f87c509ee01241f5848309762dec89440f381e614bc2cb80171ace121c0e984148cfb2ba45678a990e5a3e0220ac7c3013e1f143e880611db6031420a89310cfa2c345058a3f14e62a943208b071fee2f64169879709d2267a33ec3b30cfa2a8457d8ae503aa3da461387468cfb0ecc23f8af9153a2994570875b0da23da46d3879688bf0e4c207840d01b903ce07985970fd6407c22ec597097612e422f867c81e7165c3f5845d00ce165c3f584fb22b9005e2cb86fb109e1fac1af8547109e1bec2cb8049002e12ec22f80f30cfb1f1423c46518f861f6c3e38abb0cfa27046458b0f0ca203243918aa68ca31f1c55d86510cfa27043e38abb15ba2c541d9879b15221f6c2cb8b0f0e3a32a40e88701099a011c57585c90f8a2c0433584bf16121b24692847b13b51fe61ae874a8fb71f6c5538af70f8e2aec33e89c112b23cbc5758e990c4a2a423edc7c715762c3c33e89c119161c8e33688b48cfb1524587871d0fda1fc42e48aeb03e21f1c87646518f8a10522cecb95208915263e18b1486df20947e4882283a332540e885490cfa23442a481d10cfa1d442ce87f906dd16763a9854886df221c2a481d10cfa359c5b2801f0ca21d4404f872306de3aa42ce87c5008e39445eb8ac5082225dc814832b1ba22dba391ca9f0a921c8c3ed87c51ca9221e2a487531512074433e801f15c6359c5b287c70ca21d444438c091f05221e2a485c31a5e252c4e0463f8be618fa2a4c1d10ea220e4587801f1ace2b9457887c3161a170c3e38ab50ff2152456b47f9907632ea21bc6711f4d08be2a58e3483a31d5411787550f8e398c21b81d106b2398c60b83fb065245841078e630ca21d445fa817514d907463aa883910161f1c7df80c50eda29ac5018a371cc63b4407b83b3066e2b1c0f888c10a9617247b4805513821ef417d890b0e8e074425f8aa08e472b5c3a98ad48cfb1d4c58446518dd6398c32887510fba19862578daf1045194658787530dd62c22320c99d160d17363aa8d028b5f0ee46308d3a8abb1bbc64e437b981a11241478b6285930cd416483ef0eda28020e8c1cb03a20cd41b98a6b140628dc2ae85cd0b9e3cc444484c711de09841bd89cd13aa264443e87171bde0fc4778437b8c2622546f7837a8abb29ac5018a3703aa2bec0e8833506e6329c4dd89c7173e23e443e86130aba39b411287d50f8a2c2a2aec4c50b5e16ac08e85ff0cf914de5f4859301c234042ba403d9ba6) (ReplayFast.packedGroup 6 0x292c2c287a3148d01060478a6f00da01bc02680710096013c02089ff0da61f4c0478a6f02720d1c523834314ae0cf40a18a4e8273023c537806d00de0134038804b009e01044ff80938da61f52047c153011e29ac036806f009a01c4025804f008227fc0498d670271024e0478a6b00da01bc02680710096013c02089ff012604e653b80a591b61e52049ca5f101602942e1808f14d601b4037804d00e2012c027804113fe1b4404a87c50d2a1cb428081d1011f010404780910126295c04f806114b6152c2e48e9f148e0cec062881f0afe0d647a14093813e0ecc19a809312562f1420e87ed00820854653801700c21d3a020c139149e266c537819314e608a4531833d1a6201045354229867a075436c8b3d181e0aaa020ce9d14be142c5238041043f326c4da41b590be29b20c9c139149e266c537833d036a1b1c3e481930dce29aa0dac33d009a01c4027806f009601b43e486950ec215fc0e9419380e201bc036804f0096013434a8bc7181e19b20a9c7c314e504e609c87c714dd04e609c804d00e2013c037804b00da1f3466b8694827304e41a1834714ae291c0a1c5811abe297a09cc7d50db204663e68a6281e7225c6bb40b9992e0b52055c93703ea307c28a847c814f3db431e407385ce01aa010c0730b2e194403980f3109e0082039c6510b222bdc07987c300221bf426689b309ae1894612809e800b24240da8073000a22d475f836d036a01cc589800512120ea417b88b50622050c55381cb1d46290c4a58bc50fea02fc0534005836a0db40398b130606085405c8005023244e41974005817208540da80730286009c4a58903178a0ea417b8af7173608a43fa827f09d621c445d8153015600140d88e18823306d44a88073161e0bb41b68b1310aa0464199833f1522313478586ff062904660da895100e62c3c0a181c912120ea417b831105da1bfc12980c5152102e60da895100e62c3c1b68b13120624245e283a905ee0c0c3fa8b93027218b457b8385067e44e41f48c4d152101ce5e28073042a0e4408c407381722f141d480730fea24241818e23056a134208ccbc500e608a41d487f509d6050c13f80271296240c17b88711176054c1fa83ed1446046405580051cad054e0a189031d0606c405540b9978a0db4039822907521fd4275814304fe009c4a5890305ee28ec56c83ed1d0631140d8813911121c340c9407386da000c51d80b90286240c5e283a904521fd403981531d0606c43868143004e2f1411483a90fea13ac13f894b11120bdc0c9ce891235054e0a18027178a08a41d487f509d609fc4a580b9000601cc438891706da03b420e890905ee087c141834b0622156c48d407386da2544585890312120ea43f682f706060dcc09a85d9027218b45798385066621540d183e91af1000e05c814303920db44818909178a0ea417b83030fea054c00185d90b9e04e431682b5070a036c1f482ed08162b7c2fa825280072f1411483a90fea13ac0a1827f004e252c48182f710e2223445d88d900e6014410a8003023202ac00281b107060e1c1fa811e8157050c5e2822904fe0ea43fa84eb1296009c79e400380063cea039c143004e2f1411483a90fea13ac13f894b10e222ec44481530172240c17b830310aa068c15a8283065e246c06d8b8307d23a0c62281b10156168c08f80731d11054e05c8951146e08ac08c8ae502a63e24578415392a21fb45e283a90fea189c8aa40b992a20db405c9107161502e605c8153178a0ea43fa85d3175d054e5e2836d017238c457940b986da0f9454680b90752242417b819281730db41f280b90fda0c0c1b98aa310aa0d540a943e5817224245e283a90fda0dcc3fa82b507ca1346316832e87cb2154181833302a6036a197c2f71296050c0138bc507521fd411484eb0506246c484885c856b2f141d487f512120bdc19e83110ab616ba08cc143178a08a413f83a90fea13ac013894b056a0cba05cc3e509a20db451d85030286009c4a58bc5075208a43fa84eb04fe02e457385cf1cb20462268c36d178a08a405c8bc507521fb42858f84817302e400a43e58a7e21540a181c9178a0ea411487f50e3216fc6fc87af05d614ac00a824321f61a8a053c0250bb6156c053888c82171664085431583460c5471f415385da3c2c0a98d26862b14fc6fc87b71bf601644b6414392120bdc1d48315004a252c4818bc504521fd4275814307ca134443888bb12361c341c1838702ca028c7b4811e8b5f2f14114836d12060bdc48d821f1dad13465e2872b0451102e42a8c0c87cb242417b83a9062a2f142ad87f4871703a405a42b5978a0ea43fa85cf045213ac4a5890305ee1b9415a41b5978a0ea400f81b518a23da457242b58506246a11fc6ed108206d45e283a90fda0c0c1b98c51047e0ccc19e833f15422a2c20381a3181a2fe42248c7105ce32041f28dd301ba20a40ad851f0cc508fe00f81b507522f146288ae5146e280c4848b8112962f141d482290fea173c1c5823e836b1bb400f894b12122f141d482f704521fd438c81b5002a0ad42058b91062218b411f84d10b5e3da451345af85ee156c05f80a7814e246a268c55b09a1102e41e830306660cf406d82ed0de6272c3d8877b01ba102c7d1438b89d6252c48183a905ee0e2c372891a856b2f141d487f5003e0db464f41b5978a)))) (q (q (ReplayFast.packedGroup 6 0x28ca052c611193500de1188a13006e28ec2c280a50db228bc08c87d68463029401b8a3b0db628dc01988eb146506ae6c78151993640da08cc03714760cf408c40a5806e28ec0198a33014a0d1c7768a12814b00dc3ea8a3a812b1d447814091891226d4370877d0d86412407f40398c1e300201bc033133628ca01ac751136900ce01a80390066024451786cd20fe285a019c671006a00e401b80330abe261c4c6897b11da024451780a502a2285c04a8ce304620cec5118cad1425054601a803920fd02960a8803481231f1401aca3b0122290c01a8a13014a043e1ab8e32814b00d45098a3b0122290c01c8a23014a0ccc1a18a1718963f2a052ca3b014a3a7451540a5806a284c51d8091148600e46254035947602940488a430072043c0d58035145506ae2c387d6806b28ec0488a43014a3f9c51d8035144600e40488a43014a043c076801f144e0fa420c8411082e287c6d780dd16c228fc5e18a2b0a7e25840d240358122290c052803500722dc201ac0390122290c052810f1456161c5da8035142d03e63108dcc806b024452184071456161c01c80a5021e03b4019803507a60d541768a1b0fde11346d781831a9e135407c8a3f143e08fc455410f81da0cfc1a283471436288c50b8b7107a502960488a43146e029450989eb14462c6c2c3800f145502960488a43014a285c7b2833d0686286c67b8a22814b28dc36785930122290c01c87d50666038c6258577035629e46d7409184b20244071859304fe31b40528bb5142e2c9c0cd80dd1e4e043c01b85f31ad10a0e1ad8c6e84ff02442c98b25090a09fc50b835b1fd23c2c0d5427f84b202445da8333068639bc7858a2284b309642c08a2a84b302442bf80e318da09640ee80dc84b302442bf80a50faa043e36386cf0da628dc0698a16814b0ccc071803918da02940cd8611021e199424f857a814b038c01c80dd014a2eb47fd907d05623032052cf0b149a288c03d80a48123284c048850b143502462c28cdf050500e60488a1b050609fc01c8a3b04b23434515425984fe09644268841147e236c521427f8556096401c8a3b146e215413f42ab8122286c01c8a3b0d960a0e3e68a2e84b3288c0488a1b007228ec12c86cb1b220ccc1a283431426285c1e8827f9a4228aa12cca2f0232024601c8a3b0122290c12c86cf146e20f441f8a2b1492288a12cc039147609647c78a2284b30244521883f146e210451580391a1a28ea048c039147602443ea87d306660ce419f857f1446284c7378e7f04fe2c92048c80b007228ec36386cf0da61b2c51b8a17145e1f2428580911426064e2c58b3e812328ec2858a131cd6216a01cc19314861f145178091146e213c51587650f8628fc334803700721acc4c3898b13a2203c2f985f71a36289a048c19314861f140488a2e83271f145178669006e00e400f882f1ace20dc5138a3f145628dc3648b51138232a40e886ac82a31f1c50d41198f9a286a052c3391435024646d8090812b1bec51b8a2f142e33cc39680918f8628fa038c6e710bd01be3b2902308b212da036c6ff1c2d013e4de83a91382242c4b1404d82a2027a025c5db1c6d008e001802304b20112020c003004600cc5a740038082292c0018a6f06ba000c537828300c2296c0258a5f0b82064c0528a57012202543e1809f14e60ecc6538119138a29dc4ba88370c7e046a025c193000629bc036806f009a01c4025804f050627fc6b38845109e29dc5398a6b0f8a236c34a4193800629bc0208bcd149502960018a6f0082292c1b580a514ee20ec5e640a5832629cc0208a4b000629bc0528f3514d502960018a6f00da01bc02680710096013c14180a513fd0a0e0208a4b000612fc537419380061f0c537417b8ee60dba0a9c4890a6d050e4b08666807b20f45388d8d0ef200f2041cd270fc61d0c4f6400381061f5c0a181930006295c04180411496038c39c8f270be6183c3068a7701ba3bfc1f48d7b085104e624a857c811f068c1aa85990df232c40238de31c2a037c23b806b02ae056430480dd0a7638745204003800604e452f400380da01bc02680710096013c0a9804114960d540bd89ff050629cc001804114963224195832901d203ac1028a1d01ba122c6f34003811e293c1f483fb080e294c53b8003139a2e2a141c7c902a70134027806d00de01c402586950106054c6c889fe82a7020c0208a4b20c229ac0a987d48273020c09c87d684ff149c785408f811e020c3eb419394be020c74e408f811e050e2c28a46811f0104525834f07a22e22041c08314ae0d14523808f066601047e58a4a82730104525857f0b0e291c0238d1501c639fc592819914f2149c06e4083810629ac0478a5f02a63482041c083149e0cfc523804114961bfc0208e6b1495046604880950bee170c46387f481070104525811914ce08247f880828233023c52f858119be0462047c08f0272291c19f8345149e295c0c98041149601c4037806d009e012c02681430fa608ac4ff86cb023108ae3ba808284531bcc6164143808229d45254139811e0ccc09c8a4f0672295c0a1819394d61f4c0a9c04114961b54367868082870ccc0478139149e0ce452b804114960bb442a8c4d1e16337418a41398fa6010452586c707c629ac36a8118811f0ccc0208a4b011e295c1a28339148e0f44527408f8082) (q (ReplayFast.packedGroup 6 0x2a3c06283370e820bdc565837917611d0636486691236269c4c389cd120e30d460c859b0c26017c4354641933613743e38ab90f8a2bfc5868bd9154a118c1658627162a2c1c32080f10e8225ec8598cf28e8319a44c3899f139a30d4357880f1022180438684e31b420b4c4a78d848ac73d042b184e88e6f02041ca467d939a24144e789590b9615a409b85ac832b19f40ca46fd97ee138c662467d89aa2322317ce7f164a17cc23d89e3101d1526293832d0a7305fc52644dd93362342264cb1116162c1433887531a991056478851687c71c744c989c11f150c860a68d76817f02fc063882885af086c413429196022c745874251914a1452127c62f08f90916127828d04a104563e68aac812f1bfc1f140718dce1dcc0388290809b38f404f809703a22b943e28ae10596359c3f68415009a2a64181866d0cfa25e45ab8b6d13862dd416b8c5104aa10041904097882a013454c87c515c21f0c57487c7155a025c567887519e1025e3e38aad009a2a6474f8a8306761f1457081d50f862ba41658837082a3b944c18911170200b41228097022910563e2804d17e62b941658a9915c220dc36386cd02f62b8a165c14915be01341658ae5002e0b2c572814918862b7a165c78b0596008402687c70e6d0fae863853f0a8a105406e40f386b2305c1fd80f320c50b2e04f85390f8a21d4574814915be013454c8ae105962b942648ee516ae270c1f58b37159d0fae3e28ae10a722ba40268a9902922b7c1658ae509923b944bc8b7f00420fac5718fb519b50fae02683ea8993013454c87c515c21b341f58ae285971f14570853915d20dcc010804d153227cc5f987550cda22a44bc8b5712f62db44e1899f16ea17346978c511a8a272426e83bb059614141f288ef128a098400484c88a731f4474941498c4e00843e28ae10f862ba43a786251506160c04f853906b216447a18ae512ba1522026c7d11d261d04026874f1ace008457487c515c2236c572884f0dfa2612026c04d150637544118ae510a205240268fd11505208e3e18ae90292013454187c515c212fc57188db004220ec7e841498f860134541814915ca359c01087c515c22ba446d8741897e2b8a026c09f0f8a2b84026858315be359c3e1802115d241fc25f884f0e822b8a026c7c315d214e43e28ae1097e2b8c83f80c91076214401088db009914e60628acf066e0ecc7a78959121615a43df831083d326e40f44245805a25941228822822b1044412852b1ca614e40be811490d7145447081fa907327b46f546d78e86202231ac25d04b61312317c9410a2914260748e08884310344db43258e362b4a16ac3e920450a7614e86d713b10a7655086cd160509d619280b4847f3ac4084421b882e2dda0fbc1890d590006367800100df19c43ad8509101e273c4e68ca913221aa428683f680031b3c3ad806f05aa310400089951322270c4cf87d30fe21e44317823e80031b3c14e81f702d6145447084d7129a145c3ad83f71e4600044e089c31952268c66d87d50f2606dc10d81fa80031fcc3f8814504ea13742d084290002132216ac6cf139a27445e2899113461f4c3f883f70f22137431a853480df07dc367829d0eb6253c4a9806f09c6240440787d51ad227d41f889cd04362f144c882d50fe609d479141f78d9e0a74338875b102231648118b23096e273c4e689d109ba14346548bc51322268c66d87d30fe63c8c3c987910c6a09d4210821b03ed01be338893d09c605ac811806f08f90a76338875b053a27446b18c97054a20e46a2429d8eb6268c4c58793053a336a24dc1d10935219e04583551e16311a431c86301b921960438863881e2fd242fc0150fe12176395872907c921162e284c4907345644cf482f8d5a2d7a415c3b116d120a629b83e48fdf261c4c58bc513a217b430987e389c60f923edca9f11b62a72001c003107100ce01980030fb5001e0198003000d1e5601980031ead0c5e0018033062d1316001803309891c36019800312451bb601980031b65187e00180330c3d13a6019800309d11a3600180330d191b96001803314091b16019800316891b0e0198e4e858700cc00182c28d5b00cc001886c81ef00cc00180f686c700cc1b14699800600cc88946958066000c4f44603800600cc30144df8066000c26f4681800600cc34c46798066000c6ff46778066000c6f740bd800600cc05e43bd80060ef2328c0330006392231fc0331b2d041e0198003020d18b60018e468beb00cc6db45cf80663a222d7c0031d490f66019800307b1168e0198be488d300cc0018468844f00cc113457b806621ba005c0330015157e01988668ab700cc43545378066218a28bc03300062cb228ac03300062262271c0030066225226bc033000621ca26ac0330006223a03cc033000601e2268c00310e11336001889080af000c02b449f80062232214c00316990f960018888870f000c68b4385800600cc445436f8066000c651436d953e2a7446d8aa086d7052474f8016860300cc180432f8ef62e9a18ac5991bd10b9e5518afd162230dc5828ce10a2d0ad637f84b08463068c2c9823117550aae36d86d3160500de41f8efb006d07ae5c381ea84ff0abc5df42598fa21f643628aa10ec22bea11fc4e30a6908c62a38fc712720466306861101b900de41580dc806700dc50b803320e2) (ReplayFast.packedGroup 6 0x357c541435987a20c9c150804d15ce13f41a38a990a222b9442a82ed06b2161c36386cb0f6e08ac5714587809a1f4c5734511809a248457344fd809a2b9c27e8cd7153113f654183d100b60a821e8c327054201345738acf068a0f44541432789fa2b84193804d15ce2a647138ade89fb1f34150432785420c9c264c7cd15c10c9e1508333009a2b9c26486c70d962b8c8228327180d13260268ae71a422b7a257cdb9048d0a86556804d15ce0cfc541833d15320ce456780e314f20a84153c1191e4d0a860268ae715be160469086c71dee2b8c58d8e6b15c90a6e3508ae2844b374c43041bd809a1614573416786420e4a0afc15f009a2b9c19c8feb1a622b8c54c850b1dee2a0a0afc04d15ce13245758373083a397c09d8d59073e0ce42e88be702be108c150842502c212bc3ca415f873e0bdc496892b1216240c188838318ea0a9c0b380a3026e16a209dc39f05ee0ce44e789cd13aa242c481887d197e0c443ea838318ea10947b18423044a04ec14d815f014606f2272c6d315c51326572804d15ce0ce42858e9d15062b7c25fc83d189512be0268a4915cd12a66298b6104350b361668226894b1b2c57043d1809a2b9c199834307a22a6223fcae1003e2c02193c3271ac10fe625584c8877b05f4254422780f20fe209ec9731382273c09e86390fe21fd411384e507790e9675783a488c7162c24486e713491176512842781d215e21e4caef0b0e3f44544436b80f223fa1afc4c10b8e16aa1acc34d0a8a14fc7858e28862f151c5d583138d2227f2168c967120a25644b887668597215437982ed1a0a385a14ecbdf153d07c6156870c830b06141f8822281e7184c61e84e281930b4439a409f81ba18340d2401b80363ac2030c313120e243c4d3887b0cfe15b200bc7c500c2165c00b884f0df61fac16586fb0a8e0dac0648da50092183430881f11d95005e00b802d00c2359c010809f01922e8204fc0611ace005c0168021013e03c400b802d013e0bdc0308463009a1fb46b385970f8e43640108f691382242c25f893111961fe44fd4017802e03ca0f8c45d01ba13f463b401780c2165c37d884f0fd641fc1ac801681e701842cb80f306f207745d840f380c2165c4ae809f03e201342e487ed00c2359c010862701e624c41af8a0315f62a8414e831681e7018442981f106b20fec079832b06520f041e18d7707360adc69f435f994e26ec5cf89c313461f6c169847f084e2be44cb83f107de1b447808c3d09c61e5c3998e40864723e435c4301879236ba0e6c301039a20b2180c77d0efe074609880dc839b086c08dc49110fe15f204ec6790601018604e859100c207340e885751ef620dc08d41d183a201840e680eb0c4236bc2b9821b1ca60ca41028d4b009212bc3ee84a483a301840e687e10fca407c19188270c4236bc2b98e53094907362bb86210c46086c61c8fe4813b01841af859501c639fc737832d0c423eaa030c1cd00c200842e987c7013e027401681f1009a152c2fb86c903a218945cf88f91026190440741d18bee152c2e987ed194e0ecc4e089bb06ee25645cf88f910260ab430985ab0b5a3c941f485110226351c27185171d1e24d445b806b03a204d42b6811d08aa136c17d8e2b08dd18964aa86251ddd1b962fb8b9f11f2204c15686450b5a059438646c9805a07c4026854b083a2144079839d1ed20ddc4dd8b9f11f2204c320c2ad0b5616b40b285110e19027604f80611c6226ec04e809f05ee1f143e381bf134e12fc728409d8f8e02720e6c0610f8e07340168641013b152c04e81be8c8301842e9809f0c8227044ac8cb3039a00b401087c70f8a06fc25f862513f5073603080210f8a174c0f8804d0bee0732320c7c503a507460518137023907360e881cc8b53047c20fc8b70a2d074e2e9885e800f031400341cd901e05264e68107978a217a04ecf2f02910236382880e80c31f140468aed0fda266c0308aef02963de43e3808d15e21cb4557810713822ce43fb8ad107520272083caaf1916242c6798a9b20fe046c41d8fd11b5e25dc20f409d839a00b2046c7c70df616440e98061009a152c2d48b5d150a3de43e28aed013e1e2c4fb864110a22b441d98337194e01544e089c705f20bec4ac890b10fa15b43a3808d08d6075408385370139190637d859103a601847bc8aef0f8a2bb404f89f720fe1fac54d83590d9a0c5c56845a98df616441af8625106e1faa0e6c1cd10760d640bb8fff182e14ac70644f785ee356445889cf139a233c4c885a90b99137617f837d0abe2064300851686bb131c260825b105100463e180108573156c4794011933613dc37d80110b2e0ae400884f7109e165c37d87eb05970d7400b401180c2137457a88b90e9e0b2c2a584f70b22027c320801115b6255c3128a8e8c832a9403084dd15ea22e4165854b160e2c545c787c515fe027c0ea8b070d9a018426e8af511721d3c165854b162a282c320895512b62e7c5bf88f916ae191440985ad1e82059423586e48c8313743128ef489ef1f1457f84dd162a2c342c8864115ea257458380610ff613dc3e886c905961d3c4e78aa50f8e442c6458cb51e811f463e38ab909ba190457a8f2f097e0b2c3a787fb0c4a152c5a98ef48c83164458684dd0f8a2bfc58a84630596152c320821501921f1c56d8ab9097e0d74583874b03ba))) (q (ReplayFast.packedGroup 6 0x2c345918b06849b05b4208801f040e07141268330840f0e4c103839a849b05b48188b07057603743bc801116222c3400f8411002e01f41998b22841b0bec13a416d8822007c044808702da05f40ba82cb01be40a41c78863072a070c00b807d08620a5476782f3041a39d43719045049a1d3424c86a2841b004410642958022104c106c7cd06e105b6208833102da40a414481791e9905b6008841106560ccc1988b1102da1cc41008d9f154a024c583416d802210441958331010e022400e81bd041a0e3c091816d0b2a1dcc35d86b7163e11cc2cb828b0726016414a843d00d6218427c83150cbd165e35187cd03d11656044801d037a0e3c208832b0662021c3c28213107e0d6c209459180222c4419583331b2108e6008832b0662084c6de8ef904721ecc43040b5819602d2112c011104a08944164587868a2a42209c01116222a3c56d841318522bd2209c83d0a222c1c2a385871e2628f43bc84128b0f20f420c8615104d03e65d380f90ef603720aac0470dfe007c2a385991ba6199432e84bb02aa13ec2f7409f8b16027a288c773124d027605484c709820272193cabd155231e40164321864e0c8208fc407104e198419482bf1b5d01d603a811e89fb007c01d41f7831e07da272c7150c6a1c4a0e6c3010399105620a826089932fd46bb8065029a3ee2222c4450735005e0e282b31b91004600b8010896306241f88424805b00b4564402180422c4a13ac4c7098220a2081c4291dd102060718e7f0afa123c82e8e6f0662367c08182750102282206acc6301aa3122224c5750883121406e443385f6156a1acc0eb18910c9e61d8dae864320d461d8c0b1cb90a6e35586b10ce611f2026c2a90e1900ee0268ae7064e00ec74e8ade806f20fc01b864b1b5d00de41f8c93006d081e0a68018837b05e4106403b809a00ec57383590b0a3c9c541415f8a8e162c0d2411586b612b2038c547107a01c2052cf7110d500ee08c803b15ca0c9c0268ae70faa34c45918207053502163d8864d0f6500ee193804d15ce00ec5678115010a2afc0af8aad175a06f2042c44102320454042804d15ce41e41988a9904221392042c4410d8e183408c8115010a013457385730ae20b2c05286c104ce2b8457180e90da62a642a3847305690b2e22f82b386420e6a08ac119057a021401d8acf056610cc57082cb157e057c08a4433809a2b9c36c86cb153237cc57142cb881a0462159c03b159e013457382bd081a2afc0af8aad00f6437454140a5809a2b9c36c86cb1532323457140858a560acc0268ae7010a2bac6e9877b0efe2b9457186cf086502160428a9900762b3c0268ae706861f5436d86d315ca02945714085809a2b9c405852b064e1f5436387d70afe02141658ae30f121b2c57090791f3a151c2b980e908e612c2165c20914c2326a042c04d15ce1e04451808485670b046e5429b95ca013457386db0d9e2a645c68ae284570d5c3cd403b80762b940268ae708821b6c367808505362a6202ec79d0f3e21543a189f113da17ac0d0844b0cc60b040bf852b01b900ee193805d04561e743cf8855009a2b9c3ea87d70afe0acc33384ef0cca016401d42b3845601740268ae70342067439f8c9b0b0d08ae42a805d04562ab40268ae71a4e2a6419e82b30da62b8c64d819d05962ee43eb42cb809a2b9c6938a9905661b4c57186c71ebd0ace0268ae704562ab46938e7315310a8642a8df1107108a617682288287151c37887ae80bb0a841598ae500ba050c1658a99009a2b9c22086d31e062b8a220c04d15ce10ce19387d482872b841598ae514ea10cc54c405d85662b942a3839d064e0acc5728855009a2b9c220871900b20174570873f0342050a02ec2b315ca017453a8a9880bb01745748327009a2b9c1158aad0db2075446e444185662b941938855009a2b9c81687ae80bb0acc572805d15c21cf43788cfe80bb0a841598ae5094a2154220844900ba193c3d4844a889311041598ae510aa0a840268ae7062620244f881a10892112c333833305da15fc3b08a9888830acc5728855009a2b9c1158aad13da17a42a2874308821ed436382ed087e2a64333833d0869129642a84a513da17a42a287430cc610fc3da44a590aa0ffc02e89f10f52376202ec54510aa33fc41c87ad00b90ffe42a83131012090c4f842b3809a2b9c19384a4840f2b8c1038a9880e721344f68c6b088e068403942a184560a8415983ff009a2b9c252c78b09490ace27e804d15ce0acc26444fd809a2b9c42a84c995ca12965918ae3009a2b9c3ea89b501090ace0268ae7056640b43db44358afe1f621ffc54715c90ff61fe83fe8567013457382b30a8e2b942528b2315c628c421a44a58566151c02684c915cd0ace0268ae705661294264c085009a1f5457344a585662b9421a804d15ce2c8c5188ae2886b01345738ae51a622a62219c04d15ce08ac7568aac856710cc159811888670bb454c8433086a0134573822b155a2d54332422b864e013457387d5009a2b9c1158a990db21322115c4fd15ca013457382ed0a2208ac57187cd0949161e57086cb15c5144636384fd1b5a2b9227ec04d15ce0c9c3ea878b009a2b9c3e68084881321045e9869708121df406e41bd8fae06f454143d185fa0d8a1acc04d15ce1f5c193c32705420f4427e8359099113f60268ae70b0a) (q (ReplayFast.packedGroup 6 0x18862c58f6083db0afc0f64083909a020a0f2c36103c9163e2c7874a81a71bfc069461da1a6081a1bcc58b06f10f2e1e5824c8c33399c0f4460d931e00b22e3d0eb02ed16f678f802c8b6f3ddc0f445a9a27200822cbcb1903d110be0b8842e81b7036c14445959c460814555833f09922a022c8cc9b124d091602386ef048914e67f485390991149e2db803a8a3b149c19c833f0a3a2a022aec5bd00750916104855d048a3e4c6d1457395560d1453e8e230326149e555834514fa14767e88e2282ab1bfc069883d02a913e655a869b0001134e55c820706722b6a264c0e306b60cb2255c24d02ee0a243688412894f038c77f40b59d6202d2008c0111da9126600887fc88c3004445940cd80220332001c011000511160088e04887b004468e443580222ff2095c011025510c60088d0a8827004430c40e5802203921fcc0111fbd0f260088e60871f004484b438d802230da1b8c0111e8d0d4e00884aa8637004487143198022430a173c01121910b2e00890d0856f004452c42b3802233aa14ac01106e10a2e008885885130044551427380222bca136c011140d099e0088ad8849b0044585423d8022215a11bc01110b5089600887ce840f004458841e980222ada0e0c011151905de0088b0482db004457e416780221c0a09cc011162d04c653c8403177606fa084cab90b862aba083c7d719be0ce4558407d80223f44685403d9ff2439200fc0b70211005e00881310f9e004400f8411020e04e40b3801700fa00f459d831b044a30440ba8daf01ba05dc294861d0b16218209cc011003e041c208808b05960adc03e8333057640a413381c1026200f4832860f10c229747ec8138807b004408381310822007c01d803d02da081c59d874f046e022c3bd82cb20520adc2f9807d01c607a45888c3715e62b64546903912e233e211bc411003e059c00b807d063630440ba8daf1a660372103c01102621f3a0decc8b19e505b63b983012051041e208833102da367c10881070ee640a41448eba820f00440b684110662041c104832b066604c43fe87d4820f0044208833102da08245518131186e2bf45888211003e06f45858207205205dc3a8813910822b646d0899f193e041a09cc011161604c43fe801f007604e459d8860840f05b42088331042236ba0dec7731b5e40a20b6c01108220cac19983310262007c0b681c51b9208041cd8207073a0c6c784803d037a3f6457e8e2115462adc0ea82e682db004411b81311ca210441958333066207cc5fa82131b7a05b48598f09044a2c5c3a882950472264c4e090e9073a09cc7254239802232a43ea8618846f0044098841106560cc415b839306361f3a0f4c333069e3f620e0c0870116104400f8d431fca0aec165416797ea09340b3416d9b5e00446de803d08220cac1ad834f06620824199813106e640a43a8877901ba05740de81c1095605b20e0c7d70faa28a436583c8837b2bfc2c88b0682db004400f803b10162c4457e8c37160a2b645798e21151a1fcc8008191138604144ca82a50282089a09cc01116222bf45518af3156e375c5948ee4826304c4725841104720cc415b81c31b920a2c09c83531df20aca09cc0110f9a04c4725841104720cc46e482b704d2070c145825518220cac199816d02723c2413680dd1df236f411e822507f214a428f8961097104e6098841104720cc472582b7027238b406e4139882208e419881311c96372415b826900d2007c0448737037a134c81486bb1be904c62088239066204c40e282b7071a2fd2098c13908220e6c11c833102623d4c1048dbd1e12089406e852b0a5215f2098c139047210441cd8331003e04c410381c1011638b410941319e1204c45ad41c18022104419583311a963f94814843d1eb504e6208839b029a08e4198873f046e07a41a98daf03823dd409c86a283d308e411b814d0e7e104419583311c1e0afc15881e90de21ecc35184a7092615e20f4c31903d10d4e10987730a421b74814852705123fb211bc14d0e7e104419583311ea63be411b82b38d4636bc09cc1390aed08e6208801f04720acc1c942398472104400f824d01160aec15b90291a860d4c1ca843101d21f342b98d4709a637d21a9c01f082208e412682bb2052022c8a08d7700ce134c2b98df4862b00447a4424d97ea09a40328d768473104400f824d04ce08e2126d08b040d08e63e68255047200f46e984612052007c208801700fa0ccc0b6906d00221e141fc85291f9e1f5a11cc01f0822005c03e833302da36bc81481770ea208e407580e301ba1de412682f38022342c3eb424d802238845828b0b1a5e1c741a9423980221dcc818886102ea2f820b6c411003e05b412690290472081c1338dae847310441798331088a0bcc1269029022608e4307801116223d4c55284110662084458386d303e617cc1c7847b125e0c544c3438f802210441958333162210d42bc4315920a007c01d874f0d7108e620882f3065609346a1902902da03746e985270a3a0c541c9814d087a0894290873f04710c5612690291ba605b406e851d08220bcc6a1828b200e08e2179c411003e132412690290822007c04582cb056e01f419980111622183c74e8af4849b05b4208824d052a0bcc5fa82bb07350bce00f8d7700ca05344df429580222c4420883310656352c19987790efa) (ReplayFast.packedGroup 6 0x15342a7866b0d8a008401d806702ee0044051872704da2e2c4e789cd12b2242c6548991023a0a243668937191e30842ad88f3129239ec5b3850d198d04761338fd10cf60e34393872504da070421883810db10026362802100ce05dc33d838d00761b0c393866b0e32233c4e78b8b004209cc016817700222e3c2fd85fd0cd6246c4c388cf1326028c08e826707de145c28a88f1128204dc13081b7001211f45f641378a2e247c3358b67198e002422c8ce917da1b34435411d84e61f2c1ba81e90b7e3f047c681c0814709cc2fb855880cf00ec362806700ea09cc2a5866b11d217042a580210bee1c9c392866b04da15a446789670d7204dc26888bb0a96233c4b389cf0b561ae438380a3023a059440c40678cf60e3401d802d0d861c9c3928eed00cd020604080e3222a0632033c7190f9607a403a826d03820e241338211031a019c455863b974624241c0421197f6103410882950651171613381e904da20445f384c90ea21db40c483e50d924032264c1df0cee20421c4c84b078a3c0c3128c9b07fa0e0e09683948703031419b8ebd1a0e017c1f286870b9e15aa1bac84b208d0d6604080d5831a1ddc7e140759dda10c2033c27301aa070201dc67b0d8a0084361838d0e4e1c9413987190df600ec2fb87cb05b207a413980210bf617f43358177002201d44258359139e2e2c03381be86b319ac010801100ea05dc4858ca9119e3b1c2a7835905321abc14482ed0dfe076a1acc26d0a2e000c21481cf074d01d61338d5907da0e7c4e789cd119e3b1c481854f0706097412f8002807719ec1c686c30d8a1bec01d80750db10636305836701b902562a585c116e633e203ac095031a008439387250cd609b41ac83750702153c2a684c91032073c4e789cd1216240c4c883a70712015c268894d117601d46634381804219ac534437584e63bb40e08e9918ba25521acc72704e609b41f983f505b2152c2e08eed03820d6474c84c51c5d0d662e0854b0c76259c2e242d98dce0544305835883fb0ccc19d8e6f03810636010825d04be1c241ba838107da099c1f480670512075473887270e4a09cc13681c103fa03144b185cf12160f942ea818d112507f61f682670d4a1c9c38d827304da070421880c512c62434487870510f221ec2d7856b00ce237c47e8683051207f416c833b04591c2612f870900421c9c392866b09911c16487887b19661a0677681c08c77031c4ac890b0ada1a1c1d344c984e609b453488190b9e273c1f28959121617541d3868703aa1a041448ef7086100ee33d838d04da09cc33587270d8a008436186fb00221c140bb87cb03d21cd426487c11c362334534891112f2262c1f4803b00ce0a2436681d51e82323c1d381f30c9e41f45ed858386760702264c41d04da09cc33587270e0a1c942a6803b017e17d42e78915127e0f942ea84c90512019c40c89cf12b2242c1d38ebf0d0e0d2c2c1856e899317542a686cd03aa0e9c4868907121e2d5c4c58b9f12ea3d046478c21103215540f9847d07d2141c83e863b031a070201dc66b04be073c01d82890d9a07d449b88bd131900ee12f884b05da019c40c89cf139a22fc481899103e61c5c25e803a80cf0d54176884b07d225a422680671fd20cac07581a680770d541c4838302260e7401d84c91e551cd60f482730042099c0df83ed043a1c767e881c08e0b152c2e088cf14d2259c1f983f5108a16aa381c5d512751bee17b86d98f9607a20c4c18f03121f8a364c1e90566249c14446c58cf60e3425486c28cf3241433c84c70b5519e6482891b0d720bf433c43258176193a180c32515ad046e10d877d0602046a361c24d0e3605b2288cc3f19f107461808e2d105a38ec0e844e78e3a0932038c69b09ce2abc3618ab50d2e144403846c38d861a6c34b8aab03d2342477b8a7c8d8707a454986971c4634c2360d0711525139e34b81e90c4e147474e81e883f311f449f89430abe07e426b44a9906212a42738dae8d372acc34b81e90d361b0436185730d2e07a455587d50da62a4c684815514f91b0e0b186c183d21a5c55786b18a3a3a7234dc697156a07a4559857316451a5e0078697006e2ad234bc4070f1607a434d86190fa61a5c3ea469b83d2101c3c580911566165c3e98b230d2f3b0c2db468d9b5e03ac3d5461b8a963ad47b4436585ee0d9230bc20f194917be1bc80dc857b01ec15e8bac81a7034c153459588f62cc216dcaab067e2a0428e8595054d02e605c82da81571b3405545bb869a30c2000c71d0001167e2cf85ee8033167c00c41338b3e04ca01dc5bb007516d62da803a8b7316e401d40d181a200ea267c4cf0075179e2f3803a824b049401d45b18b6200ea093c127007504b6096803a8bcb179401d460b8c3600ea303c60b00751816303803a8bc7181401d45e18bc600ea2efc5e10075132e2ef803a86cf185c01d4033899600ea012c025006502ae00480aa80270d9c0094281810e0a02014c0290d1900363aa800c8cfb152c33e404f85ee013a0d5c6e70355056e0ad8cf486bf152c1af40bf804a02fa348c3511181025e1a880968cff1bfc73546739de605da1e9cdb107a50f5e42683d68c9f00a4362464d80521b0a325d0e1040d1906865802088af100c22b422b9e1608aa2cec6ef0b3905ce37781728c6b0d3479b46258eea366a311c283128d))))) (q (q (q (ReplayFast.packedGroup 6 0x62425389750862190a060c273101600440b687c9040e09d437985d3046e076c174826904e20e7466483e91fd2070421887cd018109d61338ff309ea0a0c0e0427183fa32dc66441fd9f5a099a0fac6f303b61ec416082bb0725028e004816d0f92009400580a303960fec1aa832b1b86322407580e9031a2fd406e84cf024e122c2da8e8108c9072e016800902da009405181770ce2004413987c9040e174c3e681e905ce2f5c1d489c30a9e15341bb8cc9132a17f42fd83f309ae000c4a6827c8147028c0bb400b804a00241398289001606b60b687cd1fee3fcc1a9872b0e52174c3fa82b3061e270402a81cb1d8e02fa005c41d04e200b414481770ce20044012800902da09cc1fd8f8d038210c413a854b0a9a002c5ef89cf139a274c654899112ea04bc0fa8bed03fa01dc0d68f0c83eb09b40fa85cf10ba3fda0fec17717be274c4ba89cd1322273c6548671002209b438c84ab17da07f428386390b7e174c1ba820683fb11f449f8943123e135c663869d04ee16ba005c54d0a9e1074016827304da17f42fd838700161c3428a8b8b1282273c6548fba8017153c13682730bf615342fe83871f1a07041fd8299001606b612a82a51e2a0e4c103839d0ba63322005c5f30a9615342a7867104da07f45f6898713221c5c66384bd129a1574005812d035a037406884851be907f62a6854f04da116c49f87cd0abe07a445081fd03961bd213ac671171e233c2f985f70bfa17ec4c989cf17161c341528717097a2de42da85bf04f109c6405800902da1f340df422d854a1052060c267032209b40f48353066e34b408280550bfa17ec1f780c10fc504de00487cd02d904762888566804b00940e0811d04ce00240b68273026e13d476641d189be2e2a09bc0091fed03d62f380f4804b0474004816d004a054c138827301c63f440e8828902ee099c17b8137056600b4103841109520cc412681f30da20b4c3a984ab0472263449689a111da1e5c1168637061210aa138c00902da00941398153023a008400887cd1fee174c1a983770be618a2012c009004a3fda128c0d10735019e37d802c804b0094010811d04ce1efc004827304da1fb4273872b0e52174c12883731fe60be417d8ca7138226ec4e28959173e25d470881df00ce39141f7846884a300840b6843d0ea226d4008402584e6009409b81d19a5207a209bc7ed0f7e1ef45eb8121802e00b2012c27309fa17043df82071a5207a417b82f905f600b420880e31fd212a40e88e6f06620a241268177066607cc390871f0da212ac11c898712ce2e8c7088569004a159a02bc05713321cea08ec009023a00b417b8ff2823b3e34004816d0f9a047410382730862174c09b811d03d20bdc016801700420fec10381c1083a1efc139812119660bdc01687bd04e609b44aa8ba312b22e7c5b6897113821a743fa8385073a203c1c985f304aa07c638b8147897a16d209bc11d03d20bdc016801700420fec10384e703821efc004816d04e609b438c85bf08623d444aa895b174625645cf887912e22704722869d0fea0e441c2839d060a0c2442e881120c60e4c271814f1b720a64154829f0be2091c0e184fb05121a8c363822c8243008417d82f905ee081c39587bf04da17dc09082750b5624144b889cd0d3a39140f888128243081c3df8d11077626ec83d8434823b00243e4816c80771efc2fb88d3101d00a61918954801309cc38c867b071a1b0c3628021007600b400487bf0052212c3e583c506ea07a42df89af07f6044c0a7839300820d5c0e08db91966112c4aa828511f201ac2f285f70d7101061fd83931ffe0b742238dc9207900a600487bf007600b436280210cf61b0c1c687270e4a19ac139826d04ce010408e82f905f6019c4e789cd13aa25644858ca9132221f4014830b061a0c1c06380c5017e12c42118425099a0f9432781c10cee23d46ca82710d8e1c5c26384c308b20d640c481771ede2fb2014c26704e609b401485d50c9e15ac21880751fa205dc27482888053099c1398cb30ada070434380291fa20acc14440678606099c1368b8b1022077c5f388130992019c0bb876d031217dc1f288b70b5e171406383b10242051c495411d8cf61b641c6406790221db403340f58bca01aa033c1df17ce145a020c02100821b6413383f107de0fa43df827304da0be417d80e31fd239bc1988289066607cc0ea80f50ed617ec40789cf139a2564485899100ce175406380290ad903d60ea80ed09c6000c440846b00863bb46c1817680cf13341f288f50a6e09842618b668083099c1f883ef0f7e09cc13681c108621f2c0f480c505f20bec02085af0baa145c327876b0bf631542b5404187e20fbc4ab80410bee17ec20f81208083031419b819107e20fbc4ab8cb3103e17ec4af804107622272004c67b071a00ec01686c500421b0c39387250cd609cc136871900ce05dc00880a30012153c08e83e9026e099c1f783f10702070421886d9032218ec19b80c51156273407a864504a203621c0c0e31fd22eb47378331051207a419981f30d9a075474d8c8e826f212c3e583c506ea3c541ca85e70bca26b409685b100d6285461982eb01ba0344223844b0916069c07e857c823b1c6433d838d0d8a008401d802d00ce05dc05186c3023a212c1e283751f1a26bc1fd85e70bca36e424b411d8012) (q (ReplayFast.packedGroup 6 0x1c9c392803304ce09b41b883cd0f963a3c1c981e90226099413182fb05f21ae406e89670e6205d44ac890b08a20cac05f833319de187a08dc8cf12ce16b42d581130e0e29a41f483ed1d1e00b2030c033001201841c682131e4e21240af406180121c64030811b08c621240b187890285046e00480330b16021c79388490a8e0692030c5bf0066099c0048719040e071413c811b01ba087c14c806102ee0084008843d06e204d407181c1029e0aec15781970aea11ec37881810cb21ec20cbc6550ca6410a0a7c26d0352053a0c0c29904da1c64378814f0576381a0a7d1530ce2152c394872b029e2fb40ae8d89101d057639585ff0c0201e427188f510ba39ec1db85ed0186062c4e189c5113626542d38716829f152c4c387ef0bfe18c209ac331057e0ac42bb86550ca61ed208dc009006616fc075811b026a20f416b413582ee081c0108011087a0dc419881f3026a1fd44e08ca917da11ec2be41358cf607f208dc0eb02ba021c00487190066081c2df826704da08dc09a8197029e21740c083e906e2046c0168021074619dc66442378dba071413c82070cf616fc133859f09f61a8c3e68ff30392070c4b58f2708be07047ac802c838b16fc313806900ca167c79381c1038a084e2c581dc838b13f40108069040e099c06e8299043e05dc0088671087a0dc41318393073a0a4c1e3837719921fd40f483f11382031419b860312b2242c65483110f7e144c354826b0ad9018610d832e80670714004885500c240d40198719001221540308809071a07140ce82710475018601981c50012215438c85bf04a2177c4fe85eb0a960bac13b8237033a068c32b865b03820ffc64d827d088e0ccc1aa834d051207a406286f102da075403082f7005a26bc78a80190266098c1099141135509f60ce8b6b0ae908de004825113fa0bac2ef854b0b7e00cc0e288550896336422783fb1e1607a41ab802d0a7e08dc0e0866502ee03142bf86711c36357213bc8550f7237e432d827684a30024231825084f3132c2f0806a84a30e340e280090e3208ee37888550a8e1ee41728d27210e01240a18db10b1608ea019c1c50012215438c80331d660e342a386f10b161ee421f866480670024231827d0012215438c8db104a2349c0194251880610b40ed403384fa002442a871900661ebc3d8853f05ca10e4121c02b01b900ce38c80091b6209f442a8e7704a209e40e280090e3203747388033048509f63788278848700b40e081770ce20a241ce88550a7e090c331842f087610fc19590c718fe1494293854b1d9a031419d836484f307140048855071a27b42a28f9a846f002429f88550e321dd418987af0dba0e320e2c0090e3207141c68445046d09de785844a846f21542f181190a96100c17282370a46202211bc7cb03d2100c172840b0382031442a839d078a27b4016854504f21bdc1b241c58de21c640048855046e3d7c0e280dd04a30b946df42378a7e14ac3d741c590aa185473b81428067002442a871907f608dc0e2838320c60e4c093803300d60bac13183eb01ba14ac29285b480670fec0e28393070621542a2825101ba181401985b4838b0fec42a900b0a8a07141cd812d0bc609dc2da827900660372114c855045108de38c8009046e402c2a2885504ee09e408c8f9a84f30b9415f87b484ef402c2a283fb10aa3ffc198843b18b615c433142718dba3cfa0e2d00b0a8a21540e2825185ca0aec3da41c5878209a408c81c50cc610ec7ff423780121c641ba838d07f621548318393046e0bac17282691b920104198844302ea037408c8b96846f0fec42a844b0342067400c83fb10aa112c0ce81a1046e3b840458d4b05760cc41cb8133228108de42a80dd0de237e2104c53f0c0a198a0f6ccbd0511072e42683c5101227f41758cff0f7237e43d2865b0dbe03720a6c5471aa9002e2f185b9029a31fc5db40098012002c104417b906a353c203866103da41f202bc27319f2099a012c5c10a963f02005c00b00420024012805702f506b62d5870b0c7904de0058021026e12a41034137804a002c0108057035a04dc0f441ad89fa099c0bb86710766186a0bdc1770ce213f40b687cd1fee00dc07fc3530c35015e005802109fa0094004816d04e61c643e68ff71fe6015c27385c30a961b743b9817b107e099c1a986c9194e0c3c4e081c912b2227a005c00900163fca06ac0ff01d618d202bc1530861002e0048209001600240b686dd004a072c1448237005a31a413980570a9602340d683fd01a204b430580cf8aba16e427880ce81a303742d986b504a1023606a8c9080af05b436e828918d20c0c13980570be617dc6488ff7035a174c1fe808d12b227043fa839d072a0e4c068812d13724332046cf5104e1015e1448273011a2554483827709d6175402b427782da09cc13accb304e3054c0e040578f1609b438c85bf0ba6081c02b837519f6099a046cb9f011a269a11bc051039700240e5820989ce3fda0fac2090f0d072e004816d00161a840e541798e622fd4247817502f215f20e5c00b0012249c0b687cd03d21dd41338273039600b41b888a283970fb4060c21d01473bdc0e0400b90160094004816d04e609b438c80110016072c05182670f92081c11b84e70e561ca42e986f301820a6417187b90f6207d429782c1073a0ddc3fa85fb138a) (ReplayFast.packedGroup 6 0x1740d0858b062d01de041828910920f5440483750f9201dc0f4839d005a211c0b6413382ee05c404180490512151c424876510160024338826d0bbe27f475983130bd60bac3a28e770a961ee43e486c702da05d432b81330f120a6416082bb052e07245be8979173e2dfc5b689a719d224dc3898f230282116426e8f15005904ce0b6854b0eca0024338826d0a0614a4259846716f628e46ab8451026625e45cf8b7f16da1abc49b8f2309ba26bc01641758a8e112c82f80dd0b1613ba0b8c80103460d5c1eb416f87f63c520b1c009004205dc0088bdf0ce2306c6748c350e263c8c2fe82a308b2093a0aec6ff0495055e2e48b9c828706640a1411b8b26011c7ae811a822318fc5a5855a81fb21342ef8808803703f42c980470236050c08880dd0036055c304414381c2046e2c98c6681fb011c37c853b0b32378c70e8dda817317f42fd880d0f2e09ec64b836b0171006e5c2801a81f307e44d840bf8da21b3c144409d86060cf406d408b8fa6165c6278a89067e2c6c545400980121b0c2738ff480f3177c2da407786820cec13383d503d101868b082428017086c80e400980120184005858b107a077440e80f90a7e086a005c00b0042004438c80090066018404587c9040e1cac04e8f2703821ca40bb826701fa01dc654811b00f206a45f6407984da050c4ca80bf00f1050e4e189d109be204203cc5b5097a19c413681430e2e23d447982a3036e1334470807903f60edc1a08184823700cc1338061001605dc045871900121f24103872b013a3c9c0e08021002203f403b8ca9121619c4136811b139a2f144c885ed10ba23bc0d48bed017e050e73d81f08237140c33d8671186a1b1c2da8d7f0d4607243a38ff280ef1ca4395867104da264c4e089cf023617b46ac8811101e140c03b850f10ba00b4316871711de095473d826108be2fb40dd839d130e24244658ecc81fb3c9c0e080fd0b16077422440fd840e008413385c922a61ca4395867104da0a6407e86010bfe057408d87ef09c62fb44ac885d08f6030c2ba857f1ecd03f610385c90cf6099c7d68434813b1f24103817704ce09b42f9860f0232178c010801117be273c4e68ca9178a2414117854b0b922cd421e86b90b56103404e863103720abc15d8c1b0d8e021205fc67b1ab227340028ff28117018401980090e320e344248809017e022c0a1852b01f9050e29f80891092198c32e8599208102fe0058719001200cc1c6884900c2202405f81630f1203f62a387b50f5e0a3c37f82ee817f00241c6871900c200cc034c8490a8e417c05f8cbd0f6a0afc03440bf9092151c82f82e3056201a62a388490f960cc4194829501fa3802005c03300160e340a1817503ce0a2436e87cd03d20acc14680690e3200240b78087038602240e480bf040e01840be8ec502e2117c0bc85b482e31b74103826702e202120bec00b071a050c36e8719001200cc0b78087038602fc103826702e214820bccf05005905d638c800b071a00240198267040e02fc36e814302de021c0e1817502e31dcc0108751011219ec7f9845f02e105d636e816f010e249c17785470f6505be64d89271f86037429f8ddf0f65050e005838d043e002c1c68719040e00cc3e6835303d21b743518267001205bc5ea83490a421b24010820f0926050c3d9802d058a0fb4002892b084505be005838d0f9a07a405f82070066099c3a8877302ea1aec0b7802d081e40241ca416f82de00820bac00b00661dcc0108751071a1b743e681e9040e099c676814302e300b40b7c0051bed050e043840f02f102fe005838d0dba018401980090e3202fc3e686a307be087c043840f028605bc676817882df124c35d8331092a0ef20a1c6dd124e14846728fa8817f002c1c6821f0066002c1c68293010e070c3e6808907be0f9c1b88ee28017018438c80091092202401980bf0a96178c2dc8f271ffa198c2a29005001502fe0308719001221244048033017e0f341ed828f005a1f240f4816d088a07b45088266817f00242a3871900c2002442480bf0f6a1ee464d86b7199a198c0bf8a60817f1c6400480331092018440480bf02860b8c06e816f02fe05f44fc416f8cc605bc0b889f882871c64004803310921b9c60140bf811614fc3ba87b50f5e0a3c37482ee80c3002438c806102ea2124312800902ea21240308033017e050a0c0c54b07da20644e6890506be19e205fc1770ce202fc0108011001205d42ef89fd04de212403085bf0066099c38c85f3063a0a1414787c902da1c940c089cd10320fa41f68393005906062a5826d120a19e435c802d02260e620bac061182605dc33880bf0042004410387290e5600cc1c6800900c2140c2df82670c4e09b408d81750f9a0d4c21a8cc907e20fbc30141758b7e140c2a588cf0f9a081c010826722a607a41a98ca705f60be421a8cc9138618041f78995045a000c26387168287022463680e302bd046e4e089cf03a102fe00480610e3220f40b1877902860e32030c00900c2191c32485f30b7e00cc133826d0e32178c30781190c22152c010817513fa09bc16f87b50f721d4464d81770ce2046c378816d0e4a02fa0bac71920be0084019838d040e087c0bb801117be10f44e686310576410a05fc0bf005a0fb433c8632829f221c1b14135938226ec1e888ce80cb01a4032859e817f))) (q (ReplayFast.packedGroup 6 0x4c5768d0914aa2a1408a8a9a82772bb45778ad119be295409d41b195a62b542c08cde81f73124075876281671f2c3584069866612b2022c51d0fa900363e480b300d205dc338801308c2126c004824d04e6099c136816d027201bc00689cf139a27444e98c8b195226444d18a39199e1a2c6928b491e460fdc8108793108606c451081f7127e235c478891f085216bc0ec8e7b17de031c1d88588801b004c23080b304ce01a41268273093605b40bb8009027201bc1368d590b36077c27187cb110207a4006824b008a3f440e0843103220b0c19b80c5132603ec74b816280d31f240344179a0e20a22034c0b3002609cc230826700d200b41f68eed0382087436c40b38f9202cc00981390fa605e42c08ad082f304e43ea87d30686348409dc07d153502ce3e480b30026118409d8ad115ae3f34569413b827605e42c0843103722bb477b8fb282f304ec3e98d0909321b5477b8a8682773424099ceed151502ce3e4806980261f2c1b9846120e2093a033c51d0fad004e00980210166019c1338849047200b409d8177002201a409985f31f4904ce2a5867107da0024136813314d220642e582fd05fe27344c8817880d305dc338801100121f2c0f482f7073e01e42f184bd1e4e1c4c0e08faf132500f64bd8ba3123622bc34740138f9200f456e80b3160204ec584823b0afe01a456687cb0b522aec0098aa7179e15544f0423b807a2c0409d8b090f9616a4660403d8f9200f2110c343012500f6059878b027639441108239007a27bc5698ad5157a152c36587cb15560b6c7f18e4d12f223944838987199e1e0c75f87d919d210a42c2888311fa2a040218595152e07543cc403d827602cc3e5803d1ff2041c2c281930d96034c543419381a62a2201ec03d03261f5211cc0b30b1601a60ee88490a8e0de406e840d0472199c03489f1100636d211cc9fd100a334211bc54b0b9637f2110c0b31092177c11041078fae041c2e3413b88c602ca06fc33303a2388c5e080df0b21035e09d85df13e2200c0938caf01ae16e2009c0b310922c04660857f0b0a151c37f8a911662011c2408013097611e45bd83dd0dad08862f18fa48277177c09686070b7104360c981f5027604345918b088353178c793410d8326162c0d4810c8327064c0e841a9964604ea086ce6315aa2b1455985c71ab207f41cf82f7139e038c1ad804710ee043209dcb0f15ae06a409d8ab48437011c11f413b9cc620444e68ad7158e2c0c338813b0a9639320fec7d70b0a0f2c5918a8883f73fa420682a681671f2405941978bfe14342d5416b82d6013209fc5e30ae903c60ea856281af181406e40b381ae03c41338021049a126c0b68445005a02cc0f483ed09fe13dc0fe40b381ae03c40108267005a0fb4222816d0936093400486270606294405982890272411409f841b100d02ce1f68d5909fe29444e789cd13a2322c4c889a3199e02cc34540f181e208dc56e8197052104fe24481fa81e304fc10d8afb15862ac40e180f10a162c8c5438ef715f1086e10d86190272126436a8ef7220d086e590858b21ca2c741308ef703a107ee5ee8119180104fe2c5813f15a6342454381fb0d8e04e4244858c83f71f541a18623153904fe2c5813f0d8e04e424c8a250912080c213413f8c4e07ec7688ad706022af410d89cf139a274464589911346333c1218b1d0b9a2dd43c887930a0a097412d8535044204fa10dcd6307d22eb43ea8333074a0cac81d80eb0bdd07ee31381fb06061d5438d821b139e27344e88c8b1322268c667824314aa1734059cb750f22210c059421b8eaa35646b183e9175a1f541a28a7e83f7342452a8a8b0c462a8206bc0d700422c3c58086d50f9616a43ea419783320d143118a9081af1f2c12280d7001212840e1800902721f5206bc7cb048a04e4728858b06e6093c12880d704ce05b40f4819706660cdc0e08dc3054d065e0bb826d042a08ec4e789cd13a2322c11c821b0f7605a434482fb03f611ac0cb423b82ee01bc133826d042a398c31388111882166c1f885f30c061454793854b038208ec06289870e82104c17c886a81af04e41308ad301ae2be2130ce630faa074431785c684a3093457d8ab51606070c6c8424586e60914127c499071e092e872826702da003414442458912162c10186ef08b9090e3358b40847725ec48d8a3908d6079a11bc5a9052108be30380dc845b152c2368d9c83eb1b8c51888a3058207d210dc991045e0fdc0fec4bd00f3178c03c41f983861f520f8c16b0c0507b647783e483cf0be421941898c7a18e42988533031106e60dc8ad083a30b6c1a29090838b0d6c12241c386720b6a0dccaf707da2b020dbc4990b3a04e20d4cb0f07da2b1a0cccadd06862a9a0cbc57b11c5060600480030302097c73c8986830309b428a8387128205fe23e86b282fb1efc1bf85ac82f30024136871306ba1c520bac54b001209b446688cf14d226544b383f50e2a13942e5836e82670fb440c8181139a096c73c406780ce118c0bb406793fa1d1413788490a8e354c144813300ce1f240b686cd0eca19c4004826d06e61f2c0f482f905f633cc4bc8b7f16da1abc67487131e46098422c82b8826727f43a288490a8e354c14486710bbe152c00489a712f21f243e5816d19e607a2041c2f7005901de0bb817103820024099807713e2) (q (ReplayFast.packedGroup 6 0xf141fd89af0082049c096835713e2069c1ba844b05d603d2039c7c9007609cc0218289001612640b6807309fa1f2c0f481d500121114345898110f605ec74c81c080e71f2c01d802102da010c144824d03d20b2c04a8255093619b465c8b7480db002c1e280d701f9019e30380b680871f2c3e4800b0102010c8388073095210c4033802115762c045488b09067e3302033c073095241c4021806d0e8a002c17686ff1096150c4f6806701ea0d5422b844f031a36e42dc406d80160bb437f884b0a8627b403681db101239dc1608fdc80cf01cc00582ed0dfe212c2a189ed008610c404190711ca2010c039800b05da212c2a5835500ce113c63d818307d203c42fb85c11aa22ef2078caed155e2d0c5428b5d067e1a12041d0711ca2010c0f48273038200940338082813f027c010404180160f14020407780ee002a06cc19d080a113205cc3fd089502de005819d0bbe16e4150812513e101ce3e580730087162c021409f801e002a039c0730f9200ec126816d004209cc10a800903d209b4005841d20e202040bb8139038210c4033802d05ee027c2a7854d016e25e44aa896f120e1a6406285d5074e04bc2b7869d039e17ec3438003194205a44e840b7973e2dfc3228f0f01f1027e334875b1ad6233c7e0862b1342273c05c881080771f2c3e4803b0016003c005803b013e01c40bd809d0862096204fc00b0076146c039c00b1a9e20d420388250a5601cc7678785094e0b846388fd30fcd01ce190800a80771f24039803b15ee1ffc58740738f9201ca029ce450c7218f437e80530b450186785806080e71f2c0398afb156a027c550809d1d55027e039809f00763bdc09c909e813f1f2c01d90cf00e71f2c039409582de002a039c03b001601cc04a809f1f1a2b0c0df8ef70272348204fc6d51a420256039803b15da0b1c5578ead15363bdc57785930c5d02060718081028629e422040818b262c92039c073150e142c5584073807601a6218892080cf002c1aa83c507f626bc6dc8f1510ce1e8469a403b8f92002c42680670076068c1ab80e318da3c2c1bd403b80ce00ec3e5805f03f900ee01d8067093204ac02f87d480cf00ec2bf804380ce002c1aa884d008619742f480731aea3c2a033c00b08ae0462021c00b06aa14ec2a0804280bf1a4c06d40439e1601ca01ec00b109a177c03c85e3027e19742768ec480771f241fc87d3004741c424c400d8bc63002005c7c9001a1f2c005803b004612a4218816d04ce09340e68177027200f44cf8fd105120b4c040403d82ee10c4133826d00e225ec7e880f10511008e00684a90076003400582670f9601c401182b3066e1c7406d4023801a13f43e580710076099c0b6800b04e6017c12681390b82152c405806711ce24ac4b8899f0ebe14c4011818f10560ec401e842b05ee0b32011c273049a13f42e0853104ce1d7c0bb809f04da01a435680950046127c0e0888500863f4414481d50465027e397846d1a4608b204ac12903ae0ebc6c040238b82152c0c880c51666207c66581d5004502060048f7280d313f4298826d10160bdc0168069205217cc6d78639053214cc113882f031101a613687511d6e1ab4004879280cf003427e87cb00e200ec0b6800b04e6017c09c81770b822e8c11b80090dd9017e0e6800c807b031c1d88ba48077002c00687cb0a3a00ec03e881b1fb100ee3e5800b00cd004e27e827302ee152c334824d04ce09b43a9897f0026063c1d0803b1a520702009c5c10a96004c4b8896f132219442fc84e4802717043af8531002500ee2e0854b022e1c0c06189591125004e27286ad079d002e0068833203a3c4c17a8c4b0016106428f809e801b1f24006801300d204dc0b6803d007610c40098273004217dc7e882891dda05dc366805f1b8207a40de89ce80bf2eb403d83e903e62ea4409403b802601a4139803d004205b4006813704ce1e2c02f803a80af09cc2e0854b04ce064404a8057023a06b405b897108ce12f44828d490dce122435c8ced02260e2a01dc5c10a9617dc1368177002237045c7803b139e27344e9867d015225644c889751c72159c0a08f230ebe18e423581030376095c001405f802609cc2e0854b004217dc13387cb03d2255c340403d80d200840b68013010205dc01e84310afe18a45928fd10be611ec1448bdf0d9a435a01ec069004202040bb816d001a004c09b827304ce00f42a6854f0f9607a402f81c11dbe17cc5ef89cf191633cc035cfd10511017e13680c500d603ec2fd85fd00bd01ae1f7872317160b0c4e7405f818a0cdc26a8003114e017c06c8bfe807b01a40108081002205dc0b68445001a004c09b827304ce1f2c0f4803d03823b7c2f9836717be273c645853919e60a2201ec26d018a01ac01e80fb97be273c4e68959115a242c274869480d7246c4d388ab12f225544838cf30d2900f62fe85fb0be60cdc0c882f9007a0fbc5c584b70446273c25e83b112b201ac2da403d85f20bec28a8003114a11ac06c803d1156318a035c5bf0bce17942b3856900d609bc192408180d2003400982670f96030401680fb06ce06341b88080818307a4010827307da03040df408181020842034c01300d2041c0d88ad0820f01a4009813b0b021f2c08340b397be2bba034c00d002602cc5688ad30b02335c3eb8069152d02ce00980b3001a) (ReplayFast.packedGroup 6 0x1cc888408d8b161b4c03980770ac1021e046808701ed023656287d50a161b4c53f8a9506d208c201dc01d007a151c019858b0086023455d811515522aac86c85c907da3ef401d8104811b00f400e80430b1600cc046831901ee0bdc06790d922221f543eb85c90b0a186c54086a722a503de53f8585064d023600e808d16121f54068c6d301a62a9a046c03d003a010c2c58033010e0234067c2f70a8e03f408b8129073e152c06084250306197c2f98b8e818324b449488cf173e1f543538d58811b0074019803d0086021c17b90d9000a27343ea8f270be617444078ad50d4e186a043cac50faa1b4c0698a948087162c2a38855175619740d081190e7e0b940a6403b8be63daa019c01d001a00ca01acbc513221fc438985bf028d00ce00e803d0066178c2c58edf03ba04fc01d804306f2120413c80e903c645b2019c01d006606a418c4033803a189c01e803503d205dc016803300bb047400289cd12560ea417b826d04ce017407b83ed1ab2061c2128be70ee2065201ac01d006a178c08a850b1e4e041a01ac01d0b16151c01a85e321b2021c5598aab15520fb43c69153044616fc7b54087806a436400e85e30c4e033c3ea808d000a030449589cd153e2b5489d82c9010d033e00e858b0bc6034c021813f0aee132c2f08ec518fe1572060c6d31e4e1582046cabd158a088454a4087830e1e5201ac01d007a00ce42a85e31f4a00cc2f0873e806721542f18fa5029a0bac13c401d807a0494046811d004209cc00e85c30bee00cc1a98035029500ce00e808d0a9609cc01085f7023a170c0f48033010e334c4999039168e0be417d89bb0ed61db44e684c7000623e440981650d71021e2a585f7023a00cc49981570e1e2d1a00ec08d024a00f40438267018200740164087811a00f409286dd019e06fc043802c819f047413985d30066018c17681e9023a00f436e802d01ca06b4017401d8dba087c305812d10ca0074067408d824a01d43eb408798d202341fe80d1010e182c07c415b8d4200f207ccc6907fa0374096855d0b72056c27880f8824b063c0df81b1023a07a4010827302ee00b42e981b504ce0d4c65380090022270c3388c5912660ddc4ca83e90be63c8c3898255097a0e4c09285b4836b09cc08e85d302ee10740da41b1831e024e74e8aef01262a6a0c7c18f023a07a401082730ba606c413384f5001200440e08c5907d23fa20d8c273023a174c0bb841d03620dcc0dac033002219c46698c59138626ec4ca8b9f0e2a19145ef82a50bfa1c320d8c2ed04e604742e981e9007a1bcc01682f7075200bc02a81ad8392031412981c0831f01e40c4c07d0fad020e03280830062402c267848b08ea1192041c3fb1f1a020a03cc0790fad05ae5c58bdf02d6336a0c0c3fb1f1a418c1c98db904fe112a032cdbd08ae1272005c00b00c90556005815482f7002c2cf41758016134a084c00b021105c6005861c82df002c76d4169801624c20a5c00b0869050e005909a8277002c0a541378016192a097c00b063504a6005910c824f002c75041258016380a091c00b05150486005823c823b002c103411780162b6a08ac00b1571041e0058a8e8207002c58640fd80162c1a07dc00b162903e600585f081eb002c57f40f180162a9206bc00b159502e65ef8d69139a39ec8ac409f8b861b9204ac2f7176500a60d08028802f002c00b4083895e418a03cc67f086101de1768a7510aa0d5406c815d040a352c08c8d7480db002c17b812080cf176c380405d8776177406380548087178c2c585471f4a197c2dc88551ff9010670d89e4807b002c112403b8bc615da014c3c30171006642a82ed06aa03642c8400b8f921f2c005803b02da07a400c8445013e00ec1268043051219b44bc8b6d0032126c2e68b75097a0954014854b00f100a602182890cda25e470d80950059002e00584a90042006423180768017002c00c884d008600a401e80670106010406d87d880830064014803d00da13f4021800b00ba11fc02088c5013a155c06b871901f9020e3638ff91936151c0da405d803200a4041803d00ba035e00c80670086002c40187d90d8e3fe464d8cfe80bb177c005884d01fa01744f881a104123c2c22584a505ca08ba041c04300160ccc04e82ce807b15fc01e404180e22aea014c02900820062039c357046101060b8800a80530064021800b00be00a454e8a9314f619ac2a58585018a1a1473289af012a330454f80410d8e072c35a8c1313e2048c06e40418086344c53d40298086017c0148eab150d00a600c804300be1614231808280331f2c3e48018804b05dc008867102e9006600580731096010c0128029078a0fec4d780951f1a01046dc89ad0862017c36f844b05d609a46e4906721b600640ad83750f4e31a4041402980e612a40218028816f15fc2188629164a038c1ab85491ce1020e7fc87d8805306fc251402580e607a40b68445004a12a4010402580e6002c13980830bee009401689af1f1a044c0e08e990b8200a2012c5f7001600cc021828905ee02dc0128680816f0bdc0bb801119e625e45cf8b7f16da269c40c86af0282154c2a883f50301020e039800b006609cc0218289008200b416c82f704da05dc00886cd19e625e45cf8b7f16da269c61089370d561c4c2a7854d0bea14341c383d90bfa2062020c00b1096)))) (q (q (ReplayFast.packedGroup 6 0x6c00e8b23011e444200dc00716062ad40288007156a0074019801b0fad01c601e808f0039006e0038b03156a006c028c09d1ec900ce19f8a8b003f023c01e401b803a00f400383cb06d2068c37c801b0235007600f801d000e03f408181711635007e00e80510d2e01c4779801f00be00ca00fc007003d01c60288071080e00740038031011615fc03f87df1c3d01c60288697003a3bcc59180071d3a2bc2028c007019a014427c8ab280a3001c0668051003a00043394051803a001c84c402587f601940128030806702fc3ea401d821e007200fcb0315421b4c739401d810206fc00e809d1ac900767c68007019a02048a18b230755006607e8b230205001e00e80070d4a00640ba801f03d2099c36482b3066e1d443b98c9b05120adc0e0800900421d242078f990059007e00e801901be001a00cc033000e007400c80db003e013e349858303d1007e0038033003e00f2019c007003a00cc28e826703d20cd419b80a3051100ce0038bcb00660074003817301b607a419d81c1066600f436e804f005a08ac81286170eea3ac42468520809f00cc003817303d201440104033803a001c0b981ab00bd001e00e800700e2013c01981c30566099c144833702aa0702027c01d000e01c4019851d0566099c14483370e3900ce00e8007107e0ccc08f4007803a001c027811d03d20084019826706a60cdc02c81a9038100ce0f4801d066608c40e0833b00660a22027c007003a0ccc014823100be00ce01e85470b16349c03f80770d3e0ad2014c1c30ae5001e00e800703d2008401e803303820cdc133804f016e00a2027c01d066607a40e0833b05120cdc13382ed010e09cc08e80830b7a174c02781c902ba08140c6807f0afa03ac07480dd004b133c0124033800e00cc00e405381da09cc08e841d1f1a00b40288f4b000a08541f983f5139a0d2c32284e3122500ce1398021023a0ccc2e9800900221e3c62c4007803a147420e803d0cf601cc019800713ce2aec08a8aaf156629f42db81090bee04f44ac82d10a963d9c2d5856701de02ec26d84550c9a18f4237867512de24d40a7809e800f00cc00e851d00e610743c5833f15222a1408389df0bee170c218800712e2273431e82ad00a500ce01e8073003a147402f808306660bb4043807f006603ac0748025099e115c06e408784023df2019c033031a15f2041c3fb0105021648f87650ce23b1c663825f0ab501fe24084851e1600c2039c01d0a3a3e34039867f11ed01ce00e851d0cfe0272029c16100a500ce28e8a7902620274554401d80663bf400e4033803a13f4038803300e601b40bb867101fe0472039c073006601fc00e883d0c1e1f5c2bf81dd02bd01fe00e84bf00e700f400e807f05e600cc7e88092806700dc00e4025890237d200fc85503460d5c642801f011208aa00fc6dd1936037435f85210a7e083c24687af1d621cfc065810a803b007c00e80250c223002012c21f0079007e019801f023a07a4010802504ce0d4c02cc17704da047400480110ce22cdc4e189bb132a2e7c79181410e26184c5ef8b8b054a131c2d0851503ce1692014c0c50051011e243880e805304747b3895516da152c0bb826d001200443388bf1134e1c4c1dc83bb05f2083200fc01d0426007a013c0eb081e0caa00fc01f1612007468c87d501a22a4200fc025003e2acc555802704422a4a013c01f004a2aac0138d0914f9009e069801c803f00742c5803d0de2151c012801f0066009c0218029052a012425c848509020374210850880872b54544858518f100a6014803b822e34240834029842a162c2e48d1915020ecc59a8765138226ec664890b19522e7c1f783f1187a2f7c28a85f311c215d423d856517d9009e00e858b007a1bc4012801f0066009c07e8ad50b92152c59a89bb11f2038c63680dd081a15e41988e7f09020afc10582b10be602142d6873f022602d2013c01d01a6162c00f802701e21b4c0718c6d01ba10341988e7f03e617cc0a14027803a00cc01280d30b161f543698a97166a26ec5cf8e7f0be60a72003cba3000e3d9a012c01d007a007c019802f0de221540218025005201241188027201610e427040298086162c378854710aa12e423b848502f603741728028804f215484381a30dbe0462012c0430b16215411482ed14ea05ec0d084ef0051007e00e8627003e07a40108177005a00ec02e401f804a00cc00e803b004e2c2407d8abb118a2b7486c87d7044215fc55383190b92066c0708047003e0152013c027022a009400e850b0e72041a01dc025003a00be0ce88550a8e18446b94025805e00b401981e9023a0ea417b8177004217240048011004a19c42d2402f806600bc58480fb15762b3446283a90ce2186a017c01d0b1600f4378803b0066009c08a80fd01ae0bdc2a5802f022e04a41cf80c1084a108c2858183058a041c3ea86d301e22cc40238485090211dc06e817b02b2086c0ff81e11f2100be2858073020d009e00e803b0b7e00cc0138ab3005e2aac3ea86d3152634240698a7c805f00f442a87d50da62a4c11482ed1a4e05ec02c81a11add009e04382f70fae00141d489bd005e01544e687d5138226ec4e281c9004e246404689a90c0216142ff80a115aa44ec30d91530e220252050c005139a34dc28a88a507520bdc05080ad0c3619d4088408d811a) (q (ReplayFast.packedGroup 6 0x13cc26781e5173202ba02eca8919be2a1a02ccc2300010156011860d19062b12027d01b009d014e0008ef70255014675580f0809f0004420834d080e28641408dec809b00041a6832d177615f42028a08807f00045d6807b041e293401f90ac808f0d9c76f40459b9e000200cc00100323bb409587d680871b9c244800118d20352020cd29000100f641e860f0067084c0af403198da2932014c585151100966af800080330064011c7cd00010066000801900461f547fc86231a322a1a011c0191b221f5409c8ff91a32064a00fc1391ff2007622b802f0bdd006e000858b03ba249409f40199fb206243ea80790271001e56a8ad315a207bc54040058606000600c80010042073400240018032001c000801d0d8e093413381e9023a0014011801f05123bb400d81c1125639a428c8272804700140038022803b00f400e801f800a001c40581f4803b006408e8001000e126c18a401b8036006600280070002006471181c503a1006600c8005000e2ad43ea86db0d81006600081c3007a001400f80190faa1b6c00e802501222a9a00ec01f0002070c3ea86db007a0014048801c8033007c00081c3007a001440580190db600740128eed1a3229ea012ca31163e3664451401f8002070c00280071a3204ca00ec01f003a2a9a00fd071000900760038e0a803300040fc400580320474000835304ce001434d84fd166a2704485801d0c1e3c9c0e0806d11950076003800100320474002869b04ce13f459a89c3134627044ac8177049a09cc74c84e7038223ec0354019800a1a6c00081c3003e0064021801d00a1006600f80050d363fac00c401f800a1a6c00081c3000e2c0c68c8a8b1eca00767e8860f1e4d0066002800700021a6c0e18ad716462b52002c01903d20004133801d066e0704010811d06a6001402c81a8803b0064010800702ee00040f480050c4e048c02e802d000e09343ad811d00020d4c13381e9003a27044dd89c712b2242c6548b9f10fa203c40881870be60fa400f80bf1fd2162c0e081dd0e8e06940e4853b01ba41e42ba848122da03a200fc007000209343ad880f04ce166c08e835303d209b4064801f0b92152c61e85170a2a00942148ebd018e1ef40f384530ad9009628a89410e663e04052829a803f189c0d48603038230d43de88ca803b04740008353000e139c3f9401b8002099c0f4811d000e2f142738b3680330004014801b00a2006c002800116462b5400c8d091511006e002800716061f5c1e58f65003300f4000800703f60432002c007019a001412681770eb609cc08e800106a6099c0f484f50ba60704773814a800b0014000851d05e50016002800700320aac00080448033001c54f8aa11a1a2a6a002cfd10003009400f800f0002006400d804f051205dc003824d00421d6c0028001003e07a408e8031010600b42e483a9003a052a00dc01f0002001c002808f0035001600c8001000e04bc019804f051204740f48017005a00144c3824d02ee04e435e8b488067000408e81e9003e001c0978017005a0ea412681770ea62104203816d0e5a04e460682c51b55007e00f8025803200048388eed009e0a2200fc019003e101c1998e6f000209cc08e84fd0b8607a40e08e9912b2005c4e082e6803f00040bb8007025e0004003824d00421d6c00c81e9003e09cc08e85d300a617dc2a581c11042203a00fc00104e604742e98007049a00843ad81e904da007c01682cb05ce0bdc00283a9010227044e18971139a33240e0843112b2265434e8ca10c8a0f6478d80850a29007e00c80011f1a013c01282888033006400f8409003e006427e8007000207a408e8273007a170c2738dc7138225642a58274803f00640008177003e13f4003800103d2047403b802d09ce0ea4338854b0b92010200fc00102ee006427e811d04e6170c2a581e9023a001c273806d086d006601e801f00321b8428c401f800e00041268177006602fc144801f06e600843ad8019023a107402685c909ce011c62c806f07c618043868ca91b0d01361b98007000209343ad811d083a178c273867100de00d44c389cd02d500ce00f8001000e04bc00c80318df201941fd862108e600c200fc001000e00640f4811d05961e8c0e080c509ce039200cc00700020064165812104e607a408e8f8d0382007c1ce8180803f03142e987f500aa27043df89591ea100660ad80070002006416581bf02ee07a400f81c108620314139811d0ba6093405f80210eb6048420e803303020e7402a40338ba61ef43df8f5112aa2e8c5cf8b7f12e2191440886ab0d3a013200fc0070002006400dcf8d059500660008177007a09cc01081e9023a10742e980810382031400c802d004a3a642a5809f12a9006617b84828003000400c840900350066000801f00323bb402f401f800200f4776801f1a321a846988a7a803f000401e86a1000e28347c68d191515006e00d81cd0001006e00c81bf003602746b2805e80370bcc00081530079006683880018002045400d8107067e001c00c401d8be6162c03f85748037001c0008103022a01c404e80508003000400e80331566027419f801f1511000600d800100e5020e2c5807f027d000600e8033000202743d1833f001e2a42000c001003501de2008e2480e71a6c0008aba8067006c01980519a622c8c54f4033807a) (ReplayFast.packedGroup 6 0x144c61a8bed0d9a07cc144801906510096003801302da09cc01285c3004e0082012c013000e00740e0800b04ce00a4144834102da00840bb872313ae1b34139801b06e6001c009801502ee05b433480210012004401283f1030a17f462c81450172175c0f64025800e004c0108011001205dc0b68669005e217c01289c1138617ec64589950a2e2914389891f17dd00be00980150bb2175c266842911ea145c2fd80b88053001c009827302da008401480070026006c0058267003a0704139819102ee05b433480210f1600646e1818d0862174c004801110be009462c8035138617f41f78971139a2654321871309b21bf200ec01b0062007200fc007002605dc2f1800900222e2c01a89cc803b004c003827302da174c77380248037001c0058267005a001c0098021001200447cc400b803a006c00f804f0015007600e801e8053170c013c5f7004b001c00980210022085a00dc01b003f001c009802104e6007c2e98149007e001c00981770012004442f8b8b13860fa44ca82490725007e003801302ee05b400f82890d9a09cc2e9885f1382270c4dd8ca9132a2e7c0b1401f800e00b4003801304e6174c0038013009e09cc0bb816d0cd2008422b80650a060024008885f042e31644e085fd07d20fcc6548a2d1932135c22881f3128605fa00ac00704d9004e08e80078046007c00a801300d2001c1d287d6800f007c003803f005d007e83880158046005400f803b0fad005600a80730d9600a200fc0151ff20094003803f0272004c02a83fb004e007c0d3824680770054009806b0d96017200ac023002a004c03487d2805f004c00390631d0a013c0588287008d005600a803b00de1f54009802f00d901be3e980790076004c218806f00ed01e601d87d3002610c47ec801b074901de01d8013074a1f52014c013005101ce00990b880df3f64199800a80771f4c00380191b86009c00985ef0861005600b8006802700ec7768023000e005c00a806e8003004c0004071836e0002034c12b0001017e492800080b740ec0004059a08a000202ac2350001001600288c280a330ac000404f869a0002023c31f000100fe1df8000804b0d840004019869e000200ac007002e008c00a801901ea009402d8050802b005401dc007006300041a8807b1cde038c0138030802b009400c80150c822c0200ac0250076000400380150dce00fa00ac5c900020d4400c8e6f07d2005462c8fd90eca01c201dc0250002001c01d86c71ff200fe0a8840f123900ee3e9800106a2001c03a8e6f0d22011c6e240258002025c7e880199f1a001e00087cd0002001401d8019004a00fc1d28215000e13f4035805504821b5439687d31db210c4880812b1382270c4dd8627068a01746458ca91346277c53f866904322f8c7cb875d0a9611ac3378135009d00ee01f8025007501560008007004a00fc01e801900d60e942ce8cdf00b900f601e8430809f23544a781d90a6a35f201fc041000d009600087cd0002001c0128019007e101c024833300aa21046d8804f050216ec24c8167088e21a43e985410afe249425c40558032009401f8055000e00dc0348058807f000467b8006804b00043e68001000e1f7c61580190666101c644868d0afe406c04083d307f1001e01180010032009402f8199074a001c199803f00b605a41a1836c80bf00043e6800100320094039800700be4114603841b05e23c4202fc05f02d20d140b74073804a001c0e280010f9a0004311800700df04e4690813a804b00043e6800100de001c00c8499004a01b4017812b0fa50166545834715410096012800700de126402c8100805f00bc4fd834706d901be0b980010f9a001c09c80811ada05ba003c00100de001c00c8333008a0e9401fce6f057a106c6c980e3179200fa037c043000d00be0788347020d001e01780190666001c037858f074901c654f834315a901be0008007005e00640378117068a025c083406f80021f340008019005e001c311805d00de000400c802f000e188c02f805d00e21f4c00c805f22020d1453f83ed074617243b28cc880e3000400c862300ba1f4c000857f03ba04fc2f7847b05aa40ea037c6cb00d72a1c1a28ad280bf161c56e405d95120d1456a405b822e0d0c0784007805e001c0008019074a0af45d68d931dbd001e017807d0032016c0118007068a017202dcfd1005f00bc00c805b020e0d1c07882ed066601ac42a805e80d7000401780fd00b61f3407a86cb02e21f4a02dc02f0002008c6af800100b63fe409b4055953a0d1c543402f80d6015400c83330036008c005c001004a01242c5802f124a06bc037800b09f621a40bd81eb033d01be000858b005e24940128049035e21547d28c7d02323c2c4db8e2908e21422036caa7068e2a42035c2ed00aa215400c833300bf036422b85ee80ab015405b80231db9015605b8055003200043e6808100be172402e8d3d1ca2005442f89bb173e23e40358bbd0bee05f40ab40658002127431a405f8002020403f86ff0f9a115c199818d0afa03ac06e85030a7a017402f87510a4a01944dd885f0b7e16d2032cb9f16fe01945778aed15ee02cc04d81f11021019672881d3138225640358bd100c901ae58481ef160101965b68b9f10220fa41ec8a2d123e1144663837d04be17d44d3405f80020bb43d9852d024e))) (q (ReplayFast.packedGroup 5 0x66003800500260054004816d0042126c144849905a640845288d39133e0fbc1f883b5076e26442628d02801b0004003800b04ce05e400280010012004c003816d0042126c810899f178a003479082728017001400880130012001c000844502da003c010849b00c6013c7ff8289182e083c00585c91db21fa44e18467132a340c25e8d4901d1003e011801100260014003802d0042126c0078007002a00040028011002600240168019088a05b4010849b009e0184281854b0b923b644e189bb132a194438a8d030c0217dc12e825b0982131426b9071075a254c24c85351b510066011801100260014003802d0042126c005800f9f32099a005c001000e001400a80090026013c0308367009a038c0e084910aea15fc0b68021093600348388273093202f479085d31a561a72000c023000a001c009800900020a240078167025e13f40bb816d0cd21cb409c800b04ce01042c580490b921fc459589c308ce268c0e384ba801f001400480070026002c133812f09fa05dc0b6872d102a09ca000c005000e04bc000800f003217bc20c802a801f105c02d4001802600240028007001605b43968139025e01042188017000200b2005c0230036002c028804101d6017c00780070012004c0028289027205b40bb87530ce2139c00584fd04e6170c28087e90a5e119c1e4401b80120014003813902da05dc3a986710016001c00280130012005427384fd002e014422b802d01d617bc2a585c904e63b6405e89bb0bf21942008c0050026001c273400b800a001c011812e80130014003824c800b008c003800b000a1b9c0048eed08c612240e0806919da015c2f98c49192203a2004c005001a004c0038273000a002c13385d310be27144ba8075002207040c886430a5e33e42f986e7091200240248c91096a0f845bd85b480233bb4002400b80860012004c045000b0014004883d0016183c62580328013008c0038005002e00b4020800700260054002800902ee05b4139800b09fa152c2e187f1138626540a089c512ea27044ac82670ce21e2c0e0803d03221c0c025875f014e13944a7876909c5002e01b80058046001c00d83730016099c0bb816d004200740e08011004a0a2400a80130cd21b342a585c90052019c1a0872313ae001401383e5013203ca002c0150026275c33483f109be145c28a89c1138e10a44a08ca9119e0edc0c580c3113a02a40558004805330f43b789cf139a32a448281970d510096012801f0035009e3758012803f162c00c81dd1b8617ba008c013000e0094313800b04ce05dc0b686690042178c00f800900220fa41f883ef006a261c4e68bdf0c06) (q (ReplayFast.packedGroup 3 0x4c0008009000605b424480110932003c10180530efa1dfc6d780dd0a9617242be885f19fa039c4e184671a92265425e8d028023002c00b8013001a00440058001002a001c0b685c910be000c22289bb0a9600b43288019007209ca00cc013002a002400685f90179000e002800b00e2000a007cd1f0001000e00680130016001c00880090b92217c4e08c8b02da3bac222815703662cac23589c512ea1d643ab80170026002c0038001001a172401682ff00723bb40018273038201a42fc8f06801b13f4005c023000a00440098001000e003c010849b0016099c006801900b20fa476c89bb173e205c2fb801f04e5) (ReplayFast.packedGroup 0 0x460014003800b001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476403 : (runProg 6 (evenMask 217) (s2476403,get4 s2476403 0) p2476403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h42 h53 h58 h59 h61 h64 h91 h100 h107 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476403 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R u122 Z3201 122),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z926 91),Z3928,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1564,Z2398⟩,⟨⟨(R u71 Z308 71),Z3351,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z4019,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 (R u100 Z1774 100) 107),Z2548⟩,⟨⟨Z561,Z3551,Z561,Z561⟩,⟨(R Z1237 u27 27),Z4152,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1952,(R u100 Z2693 100)⟩,⟨⟨Z735,Z3782,Z735,Z735⟩,Z1442,(R u42 Z2235 42),(R Z2853 u117 117)⟩⟩,⟨⟨⟨Z35,Z3257,Z35,Z35⟩,⟨Z962,Z3952,Z962,Z962⟩,Z1598,(R u107 Z2425 107)⟩,⟨⟨(R u1 Z370 1),Z3408,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4044,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1833 100),(R u122 Z2587 122)⟩,⟨⟨(R Z606 u5 5),Z3602,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 Z1353 91),(R u71 Z1997 71),(R u53 Z2757 53)⟩,⟨⟨Z781,Z3828,Z781,Z781⟩,Z1484,Z2278,Z2890⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3300,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z3976,Z989,Z989⟩,Z1628,(R Z2460 u64 64)⟩,⟨⟨Z433,Z3456,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4082,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u53 Z1860 53),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1392,(R u100 Z2048 100),Z2792⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,(R u42 Z2330 42),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3316,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1025 u5 5),Z4000,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1673 65),Z2484⟩,⟨⟨(R u107 Z507 107),Z3501,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1194,Z4133,Z1194,Z1194⟩,(R u6 Z1918 6),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z694 7),Z3725,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,(R u42 Z2130 42),Z2814⟩,⟨⟨Z875,Z3904,Z875,Z875⟩,Z1530,Z2358,(R u122 Z3091 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3208 u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z933 91),Z3934,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1569,Z2411⟩,⟨⟨(R u71 Z312 71),Z3372,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z4026,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u107 (R u100 Z1780 100) 107),(R Z2562 u58 58)⟩,⟨⟨Z575,Z3564,Z575,Z575⟩,⟨Z1274,Z4157,Z1274,Z1274⟩,(R u7 Z1967 7),(R u53 Z2704 53)⟩,⟨⟨Z749,Z3787,Z749,Z749⟩,(R Z1454 u61 61),(R (R Z2248 u36 36) u43 43),(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3261 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z966,Z3962,Z966,Z966⟩,(R Z1612 u64 64),Z2436⟩,⟨⟨(R u1 Z385 1),Z3432,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1127 7),Z4049,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1837 100),(R Z2615 u59 59)⟩,⟨⟨Z618,Z3614,Z618,Z618⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u71 Z2003 71),(R u53 Z2761 53)⟩,⟨⟨Z789,Z3835,Z789,Z789⟩,Z1488,Z2294,Z2901⟩⟩,⟨⟨⟨Z188,Z3304,Z188,Z188⟩,⟨Z998,Z3980,Z998,Z998⟩,Z1636,Z2464⟩,⟨⟨Z442,Z3472,Z442,Z442⟩,⟨Z1168,Z4087,Z1168,Z1168⟩,(R Z1874 u5 5),Z2648⟩,⟨⟨(R u70 Z661 70),Z3665,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1398 u27 27),Z2061,(R Z2801 u117 117)⟩,⟨⟨Z845,Z3880,Z845,Z845⟩,Z1513,(R u42 Z2335 42),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3320,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4004,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u42 Z1698 42),(R u57 Z2490 57)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3510,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1202,Z4138,Z1202,Z1202⟩,(R u6 Z1924 6),Z2680⟩,⟨⟨(R u7 Z704 7),Z3739,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,(R (R u42 Z2140 42) u58 58),(R u53 Z2819 53)⟩,⟨⟨Z892,Z3908,Z892,Z892⟩,Z1534,Z2369,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z942 91),Z3938,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u91 Z1573 91),(R u107 Z2415 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3378,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),Z4031,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u107 Z1789 107),(R Z2567 u58 58)⟩,⟨⟨Z579,Z3570,Z579,Z579⟩,⟨(R Z1292 u58 58),Z4165,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1974 7),(R u53 Z2713 53)⟩,⟨⟨Z758,Z3803,Z758,Z758⟩,(R Z1475 u89 89),(R u107 (R u100 Z2257 100) 107),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3292,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z975,Z3966,Z975,Z975⟩,Z1617,Z2442⟩,⟨⟨(R u65 Z399 65),Z3437,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4056,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1846 100),(R Z2619 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3619,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2019,Z2766⟩,⟨⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1493,Z2306,Z2907⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3308,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z3984,Z1002,Z1002⟩,Z1640,Z2471⟩,⟨⟨(R Z472 u106 106),Z3483,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1178,Z4094,Z1178,Z1178⟩,(R (R Z1901 u69 69) u117 117),Z2654⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1404 91),(R u57 Z2081 57),Z2806⟩,⟨⟨Z856,Z3884,Z856,Z856⟩,Z1518,(R u42 Z2340 42),Z3052⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3327,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z4010,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1720 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z540,Z3519,Z540,Z540⟩,⟨Z1212,Z4143,Z1212,Z1212⟩,(R u70 Z1940 70),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z720 71),Z3759,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1427,(R u107 Z2203 107),Z2824⟩,⟨⟨Z897,Z3914,Z897,Z897⟩,Z1544,(R Z2381 u106 106),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3237 u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,Z3946,Z953,Z953⟩,(R u91 Z1579 91),(R u107 Z2420 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3385,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z4039,Z1110,Z1110⟩,(R u100 Z1829 100),Z2583⟩,⟨⟨Z596,Z3589,Z596,Z596⟩,Z1306,(R u71 Z1988 71),Z2753⟩,⟨⟨Z771,Z3817,Z771,Z771⟩,(R (R Z1479 u89 89) u125 125),(R u100 Z2267 100),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3296,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z3972,Z982,Z982⟩,Z1624,(R Z2456 u64 64)⟩,⟨⟨Z424,Z3445,Z424,Z424⟩,⟨(R u71 Z1150 71),Z4061,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1850 100),Z2630⟩,⟨⟨(R u6 Z642 6),Z3635,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1388,(R u100 Z2038 100),Z2771⟩,⟨⟨(R u1 Z806 1),Z3868,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R (R Z2325 u105 105) u125 125),Z2911⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3312,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1009,Z3990,Z1009,Z1009⟩,(R u1 Z1653 1),Z2475⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3491,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,⟨Z1187,Z4099,Z1187,Z1187⟩,(R u6 Z1909 6),Z2662⟩,⟨⟨(R u70 Z677 70),Z3710,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1408 91),(R u42 Z2122 42),(R u53 Z2810 53)⟩,⟨⟨Z866,Z3898,Z866,Z866⟩,Z1523,Z2345,(R (R (R Z3076 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3335,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z4014,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1744 u106 106),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z552,Z3534,Z552,Z552⟩,⟨(R u57 Z1225 57),Z4147,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z727 71),Z3775,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1433,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2840⟩,⟨⟨Z911,Z3924,Z911,Z911⟩,(R Z1560 u27 27),Z2386,(R (R Z3184 u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u122 Z3202 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z928,Z3931,Z928,Z928⟩,(R u91 Z1565 91),(R Z2404 u43 43)⟩,⟨⟨(R u71 Z309 71),Z3352,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1079,Z4023,Z1079,Z1079⟩,(R u100 Z1775 100),Z2553⟩,⟨⟨Z569,Z3557,Z569,Z569⟩,⟨Z1269,Z4154,Z1269,Z1269⟩,Z1958,Z2695⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,(R Z1450 u61 61),(R u42 Z2236 42),(R Z2854 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z963,Z3953,Z963,Z963⟩,(R Z1609 u64 64),(R u107 Z2427 107)⟩,⟨⟨(R u1 Z373 1),Z3417,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4045,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1834 100),(R Z2590 u113 113)⟩,⟨⟨Z609,Z3610,Z609,Z609⟩,(R u91 Z1354 91),(R u71 Z1999 71),(R u53 Z2758 53)⟩,⟨⟨Z784,Z3829,Z784,Z784⟩,Z1485,Z2283,Z2894⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3301,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z992,Z3977,Z992,Z992⟩,Z1630,(R Z2461 u64 64)⟩,⟨⟨(R u42 Z434 42),Z3458,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,(R u53 Z1864 53),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3651,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1393,(R u100 Z2049 100),Z2793⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,Z2332,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3317,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z4001,Z1032,Z1032⟩,(R u65 Z1679 65),Z2485⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3505,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,⟨Z1196,Z4134,Z1196,Z1196⟩,(R u6 Z1920 6),Z2677⟩,⟨⟨(R u7 Z695 7),Z3733,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1413,(R u42 Z2132 42),Z2815⟩,⟨⟨Z878,Z3905,Z878,Z878⟩,Z1531,Z2359,(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z935 91),Z3935,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1570,Z2412⟩,⟨⟨(R u71 Z313 71),Z3373,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z4028,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 Z1783 107),(R Z2563 u58 58)⟩,⟨⟨Z576,Z3566,Z576,Z576⟩,⟨Z1275,Z4162,Z1275,Z1275⟩,(R u7 Z1968 7),(R u53 Z2706 53)⟩,⟨⟨Z751,Z3789,Z751,Z751⟩,Z1457,(R u107 (R u100 Z2254 100) 107),Z2859⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3262 u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z969,Z3963,Z969,Z969⟩,(R Z1613 u64 64),Z2437⟩,⟨⟨(R u1 Z386 1),Z3433,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4050,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1839 100),(R Z2616 u59 59)⟩,⟨⟨Z619,Z3615,Z619,Z619⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u71 Z2004 71),(R u53 Z2762 53)⟩,⟨⟨Z790,Z3837,Z790,Z790⟩,Z1490,(R Z2297 u61 61),Z2903⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3305,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z3981,Z999,Z999⟩,Z1637,Z2465⟩,⟨⟨Z448,Z3473,Z448,Z448⟩,⟨Z1170,Z4088,Z1170,Z1170⟩,Z1880,Z2649⟩,⟨⟨(R u70 Z664 70),Z3668,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1400 u27 27),(R u57 (R u42 Z2070 42) 57),(R Z2802 u117 117)⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1514,(R u42 Z2336 42),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3321,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4007,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u42 Z1701 42),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3512,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,⟨Z1204,Z4139,Z1204,Z1204⟩,(R u6 Z1925 6),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1419,(R (R u42 Z2141 42) u58 58),(R u53 Z2820 53)⟩,⟨⟨Z894,Z3911,Z894,Z894⟩,Z1537,Z2371,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z947,Z3943,Z947,Z947⟩,Z1575,Z2416⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3380,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4032,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1826 100),(R u122 Z2578 122)⟩,⟨⟨Z580,Z3581,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4166,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1976 7),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z760,Z3805,Z760,Z760⟩,(R (R Z1476 u89 89) u125 125),(R u107 (R u100 Z2258 100) 107),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3293,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z3967,Z977,Z977⟩,Z1621,Z2444⟩,⟨⟨(R u65 Z405 65),Z3439,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4057,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1847 100),(R Z2620 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3620,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,Z2025,Z2767⟩,⟨⟨(R u1 Z800 1),Z3854,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1494,Z2317,Z2908⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3309,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z3987,Z1003,Z1003⟩,(R u1 Z1644 1),Z2472⟩,⟨⟨(R Z473 u106 106),Z3486,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1181,Z4095,Z1181,Z1181⟩,(R (R Z1902 u69 69) u117 117),Z2656⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1405 91),(R u57 Z2083 57),(R u53 Z2807 53)⟩,⟨⟨Z858,Z3885,Z858,Z858⟩,Z1519,(R u42 Z2341 42),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3328,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z4011,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1722 100),(R u57 Z2502 57)⟩,⟨⟨Z549,Z3521,Z549,Z549⟩,⟨Z1213,Z4144,Z1213,Z1213⟩,(R u70 Z1941 70),Z2686⟩,⟨⟨(R u71 Z721 71),Z3760,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u107 Z2214 107),Z2837⟩,⟨⟨Z898,Z3921,Z898,Z898⟩,Z1549,Z2382,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3245,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z956,Z3947,Z956,Z956⟩,Z1584,(R u107 Z2421 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3386,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z4040,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1830 100),(R u122 Z2584 122)⟩,⟨⟨Z599,Z3591,Z599,Z599⟩,(R u122 Z1308 122),(R u71 Z1991 71),(R u53 Z2754 53)⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),Z2268,Z2887⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3297,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z3973,Z983,Z983⟩,Z1625,Z2457⟩,⟨⟨(R u42 Z425 42),Z3446,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u71 Z1152 71),Z4062,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1851 100),Z2639⟩,⟨⟨(R u6 Z644 6),Z3641,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u100 Z2042 100),Z2779⟩,⟨⟨(R u1 Z809 1),Z3873,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,(R (R Z2327 u105 105) u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3313,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u53 Z1013 53),Z3997,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1655 1),Z2476⟩,⟨⟨(R u91 Z503 91),Z3495,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1189,Z4100,Z1189,Z1189⟩,(R u6 Z1912 6),Z2665⟩,⟨⟨(R u70 Z679 70),Z3712,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1409 91),(R u42 Z2124 42),Z2811⟩,⟨⟨Z868,Z3901,Z868,Z868⟩,Z1525,(R u42 Z2346 42),(R (R (R Z3078 u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3337,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),Z4015,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2541⟩,⟨⟨Z553,Z3545,Z553,Z553⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z729 71),Z3776,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1434,(R (R u107 Z2221 107) u123 123),Z2841⟩,⟨⟨(R Z919 u27 27),Z3925,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1561 91),Z2390,(R u122 Z3196 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 Z3203 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z929 91),Z3932,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1566 91),(R u107 Z2409 107)⟩,⟨⟨(R u71 Z310 71),Z3353,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z4024,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 (R u100 Z1777 100) 107),Z2557⟩,⟨⟨Z570,Z3559,Z570,Z570⟩,⟨Z1270,Z4155,Z1270,Z1270⟩,(R u7 Z1962 7),(R u53 Z2701 53)⟩,⟨⟨Z745,Z3784,Z745,Z745⟩,(R Z1451 u61 61),(R u42 Z2239 42),(R Z2855 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z964,Z3954,Z964,Z964⟩,(R Z1610 u64 64),Z2432⟩,⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4046,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1835 100),Z2594⟩,⟨⟨Z610,Z3611,Z610,Z610⟩,(R u91 Z1356 91),(R u71 Z2000 71),(R u53 Z2759 53)⟩,⟨⟨Z786,Z3830,Z786,Z786⟩,Z1486,Z2287,Z2895⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3302,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z994,Z3978,Z994,Z994⟩,Z1634,Z2462⟩,⟨⟨(R u42 Z437 42),Z3469,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1163,Z4084,Z1163,Z1163⟩,(R u53 Z1866 53),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1394,Z2051,Z2794⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1511,Z2333,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3318,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4002,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),Z2486⟩,⟨⟨(R u91 Z512 91),Z3508,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1198,Z4136,Z1198,Z1198⟩,(R u6 Z1921 6),Z2678⟩,⟨⟨(R u7 Z700 7),Z3735,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,(R u42 Z2135 42),(R u53 Z2817 53)⟩,⟨⟨Z882,Z3906,Z882,Z882⟩,Z1532,Z2363,(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z3936,Z937,Z937⟩,(R u91 Z1571 91),(R u107 Z2413 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3375,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z4029,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,(R Z2565 u58 58)⟩,⟨⟨Z577,Z3568,Z577,Z577⟩,⟨Z1277,Z4163,Z1277,Z1277⟩,(R u7 Z1971 7),(R u53 Z2707 53)⟩,⟨⟨Z752,Z3792,Z752,Z752⟩,Z1462,(R u107 Z2255 107),Z2865⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z973,Z3964,Z973,Z973⟩,Z1615,Z2439⟩,⟨⟨Z391,Z3434,Z391,Z391⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1841 100),Z2617⟩,⟨⟨Z622,Z3616,Z622,Z622⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2005,Z2764⟩,⟨⟨Z792,Z3839,Z792,Z792⟩,Z1491,(R Z2299 u61 61),Z2904⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3306,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z3982,Z1000,Z1000⟩,Z1638,Z2469⟩,⟨⟨Z450,Z3477,Z450,Z450⟩,⟨Z1172,Z4089,Z1172,Z1172⟩,Z1883,Z2651⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1402 91),(R u57 (R u42 Z2072 42) 57),(R Z2803 u117 117)⟩,⟨⟨Z849,Z3882,Z849,Z849⟩,Z1516,Z2337,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3323,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4008,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u42 Z1710 42),(R u57 Z2496 57)⟩,⟨⟨Z527,Z3515,Z527,Z527⟩,⟨Z1207,Z4140,Z1207,Z1207⟩,(R u70 Z1935 70),Z2682⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,(R (R u42 Z2142 42) u58 58),(R u53 Z2821 53)⟩,⟨⟨Z895,Z3912,Z895,Z895⟩,Z1538,(R Z2377 u106 106),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3235 u61 61) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z951,Z3944,Z951,Z951⟩,Z1576,Z2418⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3382,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z4034,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1827 100),(R u122 Z2581 122)⟩,⟨⟨Z583,Z3582,Z583,Z583⟩,⟨(R Z1294 u58 58),Z4167,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1977 7),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z761,Z3806,Z761,Z761⟩,(R (R Z1477 u89 89) u125 125),(R u107 Z2259 107),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3294,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z978,Z3968,Z978,Z978⟩,Z1622,Z2446⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3441,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1848 100),Z2626⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,Z1386,(R Z2033 u36 36),Z2768⟩,⟨⟨(R u1 Z802 1),Z3861,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,(R (R Z2323 u105 105) u125 125),Z2909⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3310,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z3988,Z1004,Z1004⟩,(R u1 Z1647 1),Z2473⟩,⟨⟨Z474,Z3488,Z474,Z474⟩,⟨Z1184,Z4096,Z1184,Z1184⟩,(R (R Z1904 u69 69) u117 117),Z2658⟩,⟨⟨(R u70 Z674 70),Z3707,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1406 91),(R u42 Z2119 42),(R u53 Z2808 53)⟩,⟨⟨Z860,Z3886,Z860,Z860⟩,Z1520,(R u42 Z2342 42),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3331,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z4012,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨Z550,Z3524,Z550,Z550⟩,⟨Z1215,Z4145,Z1215,Z1215⟩,(R u70 Z1944 70),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z723 71),Z3762,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1430,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z2838⟩,⟨⟨Z902,Z3922,Z902,Z902⟩,Z1550,Z2384,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z957,Z3948,Z957,Z957⟩,Z1587,Z2422⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3388,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z4041,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1831 100),(R u122 Z2585 122)⟩,⟨⟨(R Z601 u5 5),Z3593,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u122 Z1313 122),(R u71 Z1993 71),(R u53 Z2755 53)⟩,⟨⟨Z775,Z3826,Z775,Z775⟩,Z1481,(R u100 Z2269 100),Z2888⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3298,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z985,Z3974,Z985,Z985⟩,Z1626,(R Z2458 u64 64)⟩,⟨⟨(R u42 Z428 42),Z3452,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u71 Z1153 71),Z4077,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1852,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,(R u100 Z2043 100),Z2790⟩,⟨⟨(R u1 Z811 1),Z3874,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,(R (R Z2328 u105 105) u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3314,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u53 Z1019 53),Z3998,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1659 1),Z2482⟩,⟨⟨(R u107 Z504 107),Z3496,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1191,Z4101,Z1191,Z1191⟩,(R u6 Z1914 6),Z2674⟩,⟨⟨Z686,Z3713,Z686,Z686⟩,(R u91 Z1410 91),(R u42 Z2126 42),Z2812⟩,⟨⟨Z872,Z3902,Z872,Z872⟩,Z1528,(R u42 Z2348 42),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3339,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),Z4016,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1768 u36 36) u43 43),Z2544⟩,⟨⟨Z559,Z3546,Z559,Z559⟩,⟨(R u57 Z1234 57),Z4150,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),Z2691⟩,⟨⟨(R u71 Z730 71),Z3778,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1439,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2849⟩,⟨⟨(R Z924 u27 27),Z3926,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1562,Z2392,(R u122 Z3197 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3204,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z931,Z3933,Z931,Z931⟩,(R u91 Z1567 91),Z2410⟩,⟨⟨(R u71 Z311 71),Z3359,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z4025,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1778 100),Z2560⟩,⟨⟨Z574,Z3563,Z574,Z574⟩,⟨Z1272,Z4156,Z1272,Z1272⟩,(R u7 Z1965 7),(R u53 Z2703 53)⟩,⟨⟨Z746,Z3786,Z746,Z746⟩,(R Z1453 u61 61),Z2242,(R Z2856 u117 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3260 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z965,Z3961,Z965,Z965⟩,(R Z1611 u64 64),Z2435⟩,⟨⟨(R u1 Z379 1),Z3427,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1126 7),Z4047,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1836 100),Z2595⟩,⟨⟨Z616,Z3613,Z616,Z616⟩,(R u91 Z1365 91),(R u71 Z2002 71),(R u53 Z2760 53)⟩,⟨⟨Z787,Z3833,Z787,Z787⟩,Z1487,Z2291,Z2898⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3303,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z995,Z3979,Z995,Z995⟩,Z1635,Z2463⟩,⟨⟨(R u42 Z440 42),Z3470,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1164,Z4086,Z1164,Z1164⟩,(R u53 Z1869 53),Z2647⟩,⟨⟨Z656,Z3663,Z656,Z656⟩,Z1395,(R u100 Z2054 100),(R Z2800 u117 117)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3879,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1512,(R u42 Z2334 42),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3319,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4003,Z1041,Z1041⟩,Z1693,Z2487⟩,⟨⟨(R u107 Z513 107),Z3509,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1200,Z4137,Z1200,Z1200⟩,(R u6 Z1923 6),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z701 7),Z3737,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R (R u42 Z2138 42) u58 58),(R u53 Z2818 53)⟩,⟨⟨Z884,Z3907,Z884,Z884⟩,Z1533,Z2365,(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z939 91),Z3937,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u91 Z1572 91),(R u107 Z2414 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3376,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),Z4030,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 Z1786 107),(R Z2566 u58 58)⟩,⟨⟨Z578,Z3569,Z578,Z578⟩,⟨(R Z1291 u58 58),Z4164,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1973 7),(R u53 Z2712 53)⟩,⟨⟨Z755,Z3801,Z755,Z755⟩,Z1468,(R u107 Z2256 107),Z2869⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3291,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z974,Z3965,Z974,Z974⟩,Z1616,Z2440⟩,⟨⟨(R u65 Z396 65),Z3436,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4055,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1842 100),(R Z2618 u59 59)⟩,⟨⟨Z625,Z3617,Z625,Z625⟩,(R (R u91 Z1373 91) u123 123),Z2011,Z2765⟩,⟨⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,(R Z2301 u61 61),Z2906⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3307,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z3983,Z1001,Z1001⟩,Z1639,Z2470⟩,⟨⟨(R Z469 u106 106),Z3481,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1176,Z4093,Z1176,Z1176⟩,Z1889,Z2652⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1403 91),(R u57 (R u42 Z2074 42) 57),(R Z2804 u117 117)⟩,⟨⟨Z854,Z3883,Z854,Z854⟩,Z1517,Z2339,(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3325,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4009,Z1057,Z1057⟩,(R Z1716 u36 36),(R u57 Z2497 57)⟩,⟨⟨Z539,Z3517,Z539,Z539⟩,⟨Z1210,Z4141,Z1210,Z1210⟩,(R u70 Z1938 70),(R u100 Z2683 100)⟩,⟨⟨(R u71 Z717 71),Z3758,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R (R u42 Z2143 42) u58 58),Z2823⟩,⟨⟨Z896,Z3913,Z896,Z896⟩,Z1543,(R Z2380 u106 106),Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3236 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,Z3945,Z952,Z952⟩,(R u91 Z1578 91),(R u107 Z2419 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3384,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z4035,Z1105,Z1105⟩,(R u100 Z1828 100),(R u122 Z2582 122)⟩,⟨⟨Z590,Z3585,Z590,Z590⟩,(R Z1295 u58 58),(R u7 Z1978 7),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z769,Z3809,Z769,Z769⟩,(R Z1478 u125 125),(R u100 Z2266 100),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3295,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z979,Z3971,Z979,Z979⟩,Z1623,Z2453⟩,⟨⟨Z421,Z3443,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4060,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1849 100),Z2627⟩,⟨⟨(R u6 Z638 6),Z3633,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R Z2034 u36 36),Z2770⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,(R Z2324 u105 105),Z2910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3311,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u53 Z1008 53),Z3989,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u1 Z1650 1),Z2474⟩,⟨⟨(R Z495 u27 27),Z3489,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1186,Z4098,Z1186,Z1186⟩,Z1905,Z2660⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1407 91),(R u42 Z2121 42),(R u53 Z2809 53)⟩,⟨⟨Z863,Z3897,Z863,Z863⟩,Z1522,Z2343,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3333,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z4013,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1731 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z551,Z3531,Z551,Z551⟩,⟨(R u57 Z1223 57),Z4146,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2688⟩,⟨⟨(R u71 Z726 71),Z3763,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1431,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2839⟩,⟨⟨Z905,Z3923,Z905,Z905⟩,(R Z1555 u27 27),Z2385,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3247,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z959,Z3951,Z959,Z959⟩,Z1592,Z2424⟩,⟨⟨Z368,Z3390,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4042,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1832 100),Z2586⟩,⟨⟨(R Z602 u5 5),Z3596,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1316 u89 89),(R u71 Z1994 71),(R u53 Z2756 53)⟩,⟨⟨Z778,Z3827,Z778,Z778⟩,Z1482,Z2276,Z2889⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3299,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z3975,Z986,Z986⟩,Z1627,(R Z2459 u64 64)⟩,⟨⟨(R u42 Z431 42),Z3454,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u71 Z1155 71),Z4081,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u53 Z1858 53),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,Z2045,Z2791⟩,⟨⟨Z814,Z3875,Z814,Z814⟩,Z1508,Z2329,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3315,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u53 Z1022 53),Z3999,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u65 Z1670 65),Z2483⟩,⟨⟨(R u91 Z506 91),Z3500,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1193,Z4132,Z1193,Z1193⟩,(R u6 Z1915 6),Z2675⟩,⟨⟨(R u7 Z688 7),Z3715,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1411 91),(R u42 Z2128 42),Z2813⟩,⟨⟨Z873,Z3903,Z873,Z873⟩,Z1529,Z2357,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3341,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1773 100),Z2547⟩,⟨⟨Z560,Z3550,Z560,Z560⟩,⟨(R u57 Z1235 57),Z4151,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z732 71),Z3780,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1440,Z2223,Z2850⟩,⟨⟨Z925,Z3927,Z925,Z925⟩,Z1563,Z2396,Z3198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476403 ok2476403)
