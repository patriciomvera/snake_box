import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2438034 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1711438235534458940) (lf 155655) (lf 155655)) (node (lf 810742502000967812) (lf 11274616839) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200686117023) (lf 122060556427466)) (node (node (lf 1695889) (lf 3227913) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 116558433779736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 954873085387358340) (lf 123710025162911)) (node (node (lf 118209782145171) (lf 3309887) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608782356) (lf 117661166649416) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 14832345237) (lf 3391851) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051498) (lf 6107603027) (lf 69826438324271))) (node (node (node (lf 73733) (lf 14093889002892771967038) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 14630469639) (lf 127005338427555) (lf 127005338427555)) (lf 35738356228129) (lf 53332555767837)) (node (node (lf 1204243) (lf 3277077) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 123156577386536) (lf 12684992677) (lf 12684992677)) (lf 127007486189767) (lf 1843297)) (node (node (lf 119307280507029) (lf 3195211) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835947542) (lf 126458199326806) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027432139) (lf 860263)) (node (node (lf 10671579287) (lf 3391869) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 14564368581) (lf 140203773485263))) (node (node (node (lf 1122313) (lf 70927023611969) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 12080021521) (lf 101716168335525) (lf 101716168335525)) (lf 106115557105825) (lf 139103322218709)) (node (node (lf 29139004497941) (lf 3293473) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 139650057355316) (lf 11745452199) (lf 11745452199)) (lf 12101532530700077023240) (lf 123709890961569)) (node (node (lf 10404224882845128286226) (lf 3408215) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655861) (lf 138554169589866) (lf 3825655861) (lf 3825655861)) (lf 5302214727) (lf 59930565173291)) (node (node (lf 123708011454623) (lf 1089553) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021037) (lf 122060287959190) (lf 15906709713))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 58827831861283) (lf 15033171985) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 1237015) (lf 3522869) (lf 1237015) (lf 1237015)) (node (lf 12953460905) (lf 119859250413626) (lf 12953460905) (lf 12953460905)) (lf 8560262142083443769540) (lf 7181459491)) (node (node (lf 2214830107) (lf 3440993) (lf 2214830107) (lf 2214830107)) (lf 106115288719529) (lf 16040845519) (lf 7315742797)) (node (node (lf 11476967587) (lf 14362386518) (lf 11476967587) (lf 11476967587)) (lf 69823350956087) (lf 977398781112287384) (lf 679987)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050813) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 12214255623) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 122060489179290)) (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 126454038577176) (lf 3288703013) (lf 3288703013)) (lf 47833655337027) (lf 140202699612375)) (node (node (lf 7896026205551489900678) (lf 3440961) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103915996881045) (lf 128656283091016) (lf 103915996881045) (lf 103915996881045)) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 2214846487) (lf 3482023) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 5839151171) (lf 16040943847))) (node (node (node (lf 1122437) (lf 140754603065566) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 15435874311) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96718788228421268288241696) (lf 105180088500219139439820828)) (node (node (lf 5570207763) (lf 3277079) (lf 5570207763) (lf 5570207763)) (node (lf 1433647) (lf 139649252048936) (lf 1433647) (lf 1433647)) (lf 127008023044291) (lf 12987084341976450695200)) (node (node (lf 119309428007063) (lf 3408207) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091751) (lf 123159932829786) (lf 105015777091751) (lf 105015777091751)) (lf 14027432133) (lf 7047274537)) (node (node (lf 14966579351) (lf 3506557) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 14832803989) (lf 9372022478413690945710))) (node (node (node (lf 110512261243017) (lf 8657838145) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 12482723857) (lf 97318121808009) (lf 97318121808009)) (lf 7121298999747529801888) (lf 139103053717661)) (node (node (lf 83417800140907063963435012) (lf 3211559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (lf 110514274869385) (lf 9445746397716005191840)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (lf 3825655833) (lf 7449731143) (lf 13355929156955920744490)) (node (node (lf 123708011454617) (lf 11275378728) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472885) (lf 123709622509781) (lf 15906513073))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 15704342545) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 47832446984211) (lf 3473719) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769480) (lf 7315677221)) (node (node (lf 6241394717) (lf 3391845) (lf 6241394717) (lf 6241394717)) (lf 106115288703129) (lf 12396644407632502292496) (lf 8389500973)) (node (node (lf 2751766563) (lf 15435874309) (lf 2751766563) (lf 2751766563)) (lf 69823216705567) (lf 51133398278219) (lf 1745077)))) (node (node (node (node (lf 1204359) (lf 16980353213) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 12885426183) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7084410014100092207262) (lf 53332555816989)) (node (node (lf 139273) (lf 3211535) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 98967321215016) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 140202699579599)) (node (node (lf 31337759301653) (lf 3490115) (lf 31337759301653) (lf 31337759301653)) (node (lf 846777897163456660) (lf 119860995244116) (lf 846777897163456660) (lf 846777897163456660)) (lf 5167996997) (lf 131407143297191)) (node (node (lf 4228112411) (lf 3473779) (lf 4228112411) (lf 4228112411)) (lf 855787295844155546) (lf 1744981) (lf 17114718439))) (node (node (node (lf 73735) (lf 1153061708313116862) (lf 73735) (lf 73735)) (node (lf 31338833174565) (lf 16912449543) (lf 31338833174565) (lf 31338833174565)) (lf 106115691389089) (lf 139103322218715)) (node (node (lf 5570256915) (lf 3490073) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 109963242962996) (lf 7449468971) (lf 7449468971)) (lf 8486466157489704943750) (lf 123710025212121)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104465954168982) (lf 139652607492186) (lf 104465954168982) (lf 104465954168982)) (lf 15906480325) (lf 7047028777)) (node (node (lf 53328528777241) (lf 3408255) (lf 53328528777241) (lf 53328528777241)) (lf 95509714830349899516968988) (lf 47834326425623) (lf 16040960177))) (node (node (node (lf 237585) (lf 17249067233) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 13422362641) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 9298167940976408625308)) (node (node (lf 99516339626131) (lf 3309867) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751783085) (lf 126456051843126) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147913) (lf 843875)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 14027448519) (lf 131407411765419)) (node (node (lf 8265006124671624741008) (lf 12214902838) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401697964) (lf 123709622509721) (lf 1153052362330144976))) (node (node (node (lf 385041) (lf 3350935) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 17046683665) (lf 102816082649251) (lf 102816082649251)) (lf 5167980613) (lf 69825364418591)) (node (node (lf 87421443301523) (lf 3359035) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840787) (lf 117660629778496) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 1603340847951921220)) (node (node (lf 10805813403) (lf 3539301) (lf 10805813403) (lf 10805813403)) (lf 864792845495992472) (lf 14027448521) (lf 16980484301)) (node (node (lf 3557138469) (lf 16912449541) (lf 3557138469) (lf 3557138469)) (lf 106115691405495) (lf 12765570287955625001034) (lf 8590786616)))) (node (node (node (node (lf 1597587) (lf 70927023726687) (lf 1597587) (lf 1597587)) (node (lf 100617059377319) (lf 14227767303) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 68725718605901)) (node (node (lf 1187977) (lf 3326223) (lf 1187977) (lf 1187977)) (node (lf 15906218155) (lf 109962437656616) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 9371954918371161194654)) (node (node (lf 10330428900450345582600) (lf 3408201) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339772698647) (lf 138552693194836) (lf 31339772698647) (lf 31339772698647)) (lf 7315529805) (lf 127558852591782)) (node (node (lf 10805829787) (lf 3449251) (lf 10805829787) (lf 10805829787)) (lf 35738222026805) (lf 1531270608053633044) (lf 17114718383))) (node (node (node (lf 1122439) (lf 70927023841377) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 10200743953) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744801) (lf 121510733455517)) (node (node (lf 84672462880915) (lf 3277083) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702699) (lf 123157382692916) (lf 11879702699) (lf 11879702699)) (lf 57729796874311) (lf 123710025113761)) (node (node (lf 1269787) (lf 3473749) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 139653010145376) (lf 1515577) (lf 1515577)) (lf 5436465227) (lf 15638012073)) (node (node (lf 88521357631641) (lf 3539327) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472891) (lf 1540282755446259734) (lf 17248936145))) (node (node (node (lf 9887797121271134814212) (lf 17249050817) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 14362001425) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 53332690034719)) (node (node (lf 117110136316053) (lf 3391797) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460911) (lf 105565599039546) (lf 12953460911) (lf 12953460911)) (lf 128107668906181) (lf 7181492323)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (lf 94298575369917379513745432) (lf 14966972619) (lf 129758144315562)) (node (node (lf 3422871587) (lf 13422862408) (lf 3422871587) (lf 3422871587)) (lf 9298023808193998979228) (lf 119311307448473) (lf 1153052362061512880))) (node (node (node (lf 385055) (lf 3547567) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 100065759117336) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111478853827) (lf 140202833862875)) (node (node (lf 118208171548823) (lf 3178813) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538661834773) (lf 128655746220096) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 1892455)) (node (node (lf 10805813397) (lf 3457383) (lf 10805813397) (lf 10805813397)) (lf 33539064487979) (lf 15101206733) (lf 69826438324327)) (node (node (lf 99517413499043) (lf 139271) (lf 99517413499043) (lf 99517413499043)) (lf 106115691372719) (lf 122610379350219) (lf 8590786616))))) (node (node (node (node (node (lf 286727) (lf 1711438235534327868) (lf 286727) (lf 286727)) (node (lf 810742502202318980) (lf 11275395112) (lf 810742502202318980) (lf 810742502202318980)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (lf 954875284410613892) (lf 140202833862863)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363446580124630417428) (lf 119860189937736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 14832607389) (lf 3457387) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051482) (lf 5704933443) (lf 69826438291535))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 14630838362) (lf 127005875298467) (lf 127005875298467)) (lf 35738222010401) (lf 68725987057741)) (node (node (lf 1543675923) (lf 3162391) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 126455112319016) (lf 15906218149) (lf 15906218149)) (lf 127008023060679) (lf 70925010329693)) (node (node (lf 88520954929289) (lf 3244363) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437233557518980268054) (lf 128657222615126) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 13758980293) (lf 7047274569)) (node (node (lf 12819095707) (lf 3416479) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 14564368533) (lf 140203773485231))) (node (node (node (lf 40134926082057) (lf 8658067553) (lf 40134926082057) (lf 40134926082057)) (node (lf 92919941079177) (lf 12080783412) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728433) (lf 123709890928797)) (node (node (lf 46731190542357) (lf 3178789) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (lf 12101532530700077006856) (lf 123709890896033)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953558553) (lf 139653681234026) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 58830516477995)) (node (node (lf 106113677893785) (lf 1187973) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 118761685827734) (lf 15906709681))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 15033573472) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 30238247673875) (lf 3359031) (lf 30238247673875) (lf 30238247673875)) (node (lf 7084346957107568115856) (lf 123157785346106) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7969930299079227113608) (lf 7315726435)) (node (node (lf 1946378261) (lf 3490145) (lf 1946378261) (lf 1946378261)) (lf 106115288719513) (lf 8781650092566125297862) (lf 7315742765)) (node (node (lf 11476983971) (lf 14630821978) (lf 11476983971) (lf 11476983971)) (lf 69823350956063) (lf 1008925627905540248) (lf 203416228479026)))) (node (node (node (node (lf 1204357) (lf 141304224653533) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 12214919222) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 1810525)) (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 128653061865496) (lf 4094042157) (lf 4094042157)) (lf 56629748359235) (lf 122610245099679)) (node (node (lf 7896026205551422750854) (lf 3522881) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058213) (lf 138551887888456) (lf 12685058213) (lf 12685058213)) (lf 981897982156300482) (lf 131407277777095)) (node (node (lf 4228128799) (lf 3359091) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 5839151123) (lf 17114718443))) (node (node (node (lf 1220741) (lf 140754603065534) (lf 1220741) (lf 1220741)) (node (lf 8486322024707362447494) (lf 15436144742) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 96718788228421268019740704) (lf 105181121531399715726917660)) (node (node (lf 1812127763) (lf 3293463) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 100067638165556) (lf 7449485359) (lf 7449485359)) (lf 127008023109831) (lf 106390194929471084095471648)) (node (node (lf 88520954912905) (lf 3178833) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 126458467762266) (lf 105015777091735) (lf 105015777091735)) (lf 14832771277) (lf 860233)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 14295802005) (lf 16040960233))) (node (node (node (lf 6198790635083801870468) (lf 17249067261) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 12483436602) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 8265136760400524181660)) (node (node (lf 83418980732527781374738436) (lf 3227943) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 117659958689846) (lf 16040583343) (lf 16040583343)) (lf 119311039013063) (lf 9445746397716005126304)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (lf 35737953542169) (lf 7449862223) (lf 13355938164155175485482)) (node (node (lf 7084274890716363292816) (lf 12080021509) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 119311441764553) (lf 17248886993))) (node (node (node (lf 1679533) (lf 3260675) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 15704662122) (lf 102815948431523) (lf 102815948431523)) (lf 4899512387) (lf 69825364451407)) (node (node (lf 47832447049751) (lf 3506487) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443753096) (lf 7315726405)) (node (node (lf 4093878293) (lf 3424613) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 114912858317001) (lf 16980484331)) (node (node (lf 3557072931) (lf 15436128358) (lf 3557072931) (lf 3557072931)) (lf 69823216672799) (lf 51133398278171) (lf 16913170612)))) (node (node (node (node (lf 1335431) (lf 139104127525053) (lf 1335431) (lf 1335431)) (node (lf 96218610196643) (lf 12886007872) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 51133398294605)) (node (node (lf 270353) (lf 3244303) (lf 270353) (lf 270353)) (node (lf 11879686315) (lf 100066832859176) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 140202699579551)) (node (node (lf 31338296188951) (lf 3227975) (lf 31338296188951) (lf 31338296188951)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 130857454854342)) (node (node (lf 4228112407) (lf 3506547) (lf 4228112407) (lf 4228112407)) (lf 103366643761306) (lf 51132995624981) (lf 16040911055))) (node (node (node (lf 188423) (lf 140203706269886) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 16912539772) (lf 57727112241189) (lf 57727112241189)) (lf 141300197744825) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3522841) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 141302345490653)) (node (node (lf 7969822186296669536392) (lf 3375445) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101167352037526) (lf 126458870415456) (lf 101167352037526) (lf 101167352037526)) (lf 15906611405) (lf 15638257865)) (node (node (lf 53330676293661) (lf 3441023) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187765) (lf 1540282755446358086) (lf 17248936169))) (node (node (node (lf 368657) (lf 17249067201) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 13422960712) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 1826911)) (node (node (lf 117108525670547) (lf 3178801) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 128655075131446) (lf 11879702701) (lf 11879702701)) (lf 119311039013061) (lf 876643)) (node (node (lf 120409073901723) (lf 3178845) (lf 120409073901723) (lf 120409073901723)) (lf 4362543145) (lf 14966989007) (lf 130857723322570)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 9298023808194401697948) (lf 119311441666201) (lf 1153052362330144944))) (node (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 17046839422) (lf 129204361715875) (lf 129204361715875)) (lf 5704851525) (lf 105784551419033653416149022)) (node (node (lf 100615582834835) (lf 3391803) (lf 100615582834835) (lf 100615582834835)) (node (lf 92484965266054652776169490) (lf 119859653066816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175256455500821782594) (lf 1603340847951921188)) (node (node (lf 10537361557) (lf 3359079) (lf 10537361557) (lf 10537361557)) (lf 833265998702641304) (lf 15101206735) (lf 16980484269)) (node (node (lf 88253503491431971867082756) (lf 16912523388) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405487) (lf 12765570287955625000986) (lf 1048632)))) (node (node (node (node (lf 1597603) (lf 1720445434923434078) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 14228185172) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260921) (lf 68725718605853)) (node (node (lf 1319057) (lf 3178773) (lf 1319057) (lf 1319057)) (node (lf 11879686309) (lf 116559507521576) (lf 11879686309) (lf 11879686309)) (lf 118210990497987) (lf 9371954918371161129118)) (node (node (lf 88520954929301) (lf 3457353) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307680279) (lf 139652204838996) (lf 34638307680279) (lf 34638307680279)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 10805829783) (lf 3187075) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 1531274456545656852) (lf 140203773485287))) (node (node (node (lf 1237127) (lf 70927023841345) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 10201735192) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171377) (lf 139103053766861)) (node (node (lf 1220629) (lf 3178785) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 126455917625396) (lf 11879702695) (lf 11879702695)) (lf 57729796874309) (lf 141302345490593)) (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558581) (lf 128658296356966) (lf 35737953558581) (lf 35737953558581)) (lf 5436465223) (lf 128108541313192)) (node (node (lf 106113677910173) (lf 1089543) (lf 106113677910173) (lf 106113677910173)) (lf 103916399665325) (lf 122610110881943) (lf 17248936113))) (node (node (node (lf 1286289) (lf 141304224555201) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 14362484822) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 53332690001999)) (node (node (lf 6641530511650192507012) (lf 3424565) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 109963645616186) (lf 106114751766697) (lf 106114751766697)) (lf 128106595131529) (lf 6913024067)) (node (node (lf 981886983952629915) (lf 3342687) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 16040714443) (lf 130857655943338)) (node (node (lf 3422904355) (lf 14227767301) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 123709622395033) (lf 1153051262549885104))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053937981860438178) (lf 102264782405656) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 123710025195679)) (node (node (lf 118209782161559) (lf 3277117) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538930286613) (lf 138551351017536) (lf 33538930286613) (lf 33538930286613)) (lf 129206509478091) (lf 57731273482311)) (node (node (lf 12684894365) (lf 3506535) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 15101206729) (lf 61030076833871)) (node (node (lf 99517413531813) (lf 1187975) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372703) (lf 122610379350171) (lf 2072701))))) (node (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 12080021511) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 122060556427418)) (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (node (lf 3020251173) (lf 119856968712216) (lf 3020251173) (lf 3020251173)) (lf 954875284611965060) (lf 140202833862815)) (node (node (lf 6715326495144419672198) (lf 3375425) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11363464594523139899412) (lf 123158724870216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584825526706189451290) (lf 5704933395) (lf 69826438291503))) (node (node (node (lf 303109) (lf 141304358756543) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 15033171975) (lf 127005875364007) (lf 127005875364007)) (lf 96716463925156082222497824) (lf 68725987057693)) (node (node (lf 1812111379) (lf 3211543) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 128654135607336) (lf 15906349229) (lf 15906349229)) (lf 118211393151171) (lf 70925010313297)) (node (node (lf 101715631349911) (lf 3260747) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437260579666835849238) (lf 138552827412566) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738507) (lf 7047274537)) (node (node (lf 14966579355) (lf 3441021) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 14832804037) (lf 140203773452495))) (node (node (node (lf 79790579942186610048679940) (lf 8658067521) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222823) (lf 12214255633) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728417) (lf 139103322218701)) (node (node (lf 46732801155093) (lf 3227941) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362543159) (lf 139654889193596) (lf 4362543159) (lf 4362543159)) (lf 7449731147) (lf 13355938164705535475786)) (node (node (lf 123705863938201) (lf 10201636888) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138605) (lf 999917878962077846) (lf 17248919761))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 96218878664867) (lf 15435874321) (lf 96218878664867) (lf 96218878664867)) (lf 111063963566275) (lf 52232909938767)) (node (node (lf 47830836387863) (lf 3408183) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 126456320278586) (lf 3691421747) (lf 3691421747)) (lf 8560226109437932765320) (lf 7047241765)) (node (node (lf 6241361947) (lf 3514795) (lf 6241361947) (lf 6241361947)) (lf 101717107875993) (lf 1712209) (lf 68726792478765)) (node (node (lf 93469629776035) (lf 15033171973) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705591) (lf 1008925627771322520) (lf 2072789)))) (node (node (node (node (lf 1335429) (lf 16980484317) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 12482723847) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 53332555817045)) (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 138548666662936) (lf 4094009381) (lf 4094009381)) (lf 47834058006599) (lf 140202699612367)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 12685058197) (lf 139651399532616) (lf 12685058197) (lf 12685058197)) (lf 1053955576194228418) (lf 131407277777063)) (node (node (lf 6375612447) (lf 3391859) (lf 6375612447) (lf 6375612447)) (lf 104466222637226) (lf 6107586627) (lf 16040943823))) (node (node (node (lf 1351813) (lf 140754602934462) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 15704342535) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421873) (lf 123709890978005)) (node (node (lf 3422740499) (lf 3326231) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 102266661453876) (lf 3154468903) (lf 3154468903)) (lf 7896134315035445444742) (lf 12987084341976450596896)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015642742935) (lf 128657491050586) (lf 105015642742935) (lf 105015642742935)) (lf 15906513101) (lf 860201)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (lf 95507501207548606221221916) (lf 990910679573102740) (lf 17248936173))) (node (node (node (lf 7379382255801213173892) (lf 141304359002337) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222793) (lf 12885426193) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545760) (lf 9298167940976811278492)) (node (node (lf 99516071190675) (lf 3522857) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 119858981978166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614601) (lf 9445746397715736690848)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (lf 4362543157) (lf 100949364644900102929465414) (lf 131407546245323)) (node (node (lf 8264866511433774596240) (lf 12080685108) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472861) (lf 119311441764505) (lf 17248886961))) (node (node (node (lf 918828892453732484) (lf 3293443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 16912449553) (lf 129204227498147) (lf 129204227498147)) (lf 5704818755) (lf 69825364451359)) (node (node (lf 84022336846697872777953286) (lf 3522871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 109964048269376) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 7315726373)) (node (node (lf 6241361941) (lf 3457381) (lf 6241361941) (lf 6241361941)) (lf 106115288604825) (lf 14027448525) (lf 15906726093)) (node (node (lf 3020234789) (lf 15704342533) (lf 3020234789) (lf 3020234789)) (lf 96111964126363120197550110) (lf 52232909905947) (lf 8657903673)))) (node (node (node (node (lf 1597575) (lf 1153060608667254972) (lf 1597575) (lf 1597575)) (node (lf 100616656707747) (lf 13422362631) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 68725718605909)) (node (node (lf 401425) (lf 3260687) (lf 401425) (lf 401425)) (node (lf 11611234469) (lf 102265856147496) (lf 11611234469) (lf 11611234469)) (lf 98530627489893313900199942) (lf 9371954918371161194702)) (node (node (lf 31338296188949) (lf 3342663) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772796951) (lf 126458065109076) (lf 31339772796951) (lf 31339772796951)) (lf 5436448837) (lf 130857454854310)) (node (node (lf 6375596055) (lf 3539315) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 1531274456545771588) (lf 16040911023))) (node (node (node (lf 319495) (lf 2105473) (lf 319495) (lf 319495)) (node (lf 31338833174537) (lf 17046683655) (lf 31338833174537) (lf 31338833174537)) (lf 106115691323553) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3195163) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 117659824472116) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 123710025212065)) (node (node (lf 7969822190145161576584) (lf 3391829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 855785096552431766) (lf 128657893703776) (lf 855785096552431766) (lf 855785096552431766)) (lf 8707854109071898132676) (lf 15638257833)) (node (node (lf 53330676293657) (lf 3473791) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187757) (lf 1540282755446358038) (lf 16040927441))) (node (node (node (lf 630801) (lf 141304358772929) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 14227767313) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 53332690034775)) (node (node (lf 99516339658901) (lf 3309875) (lf 99516339658901) (lf 99516339658901)) (node (lf 106114751783081) (lf 138550679928886) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 811075)) (node (node (lf 120409073868947) (lf 3277149) (lf 120409073868947) (lf 120409073868947)) (lf 4362543129) (lf 16040730831) (lf 130857723322538)) (node (node (lf 2617548835) (lf 12885426181) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401632412) (lf 123709622493385) (lf 1071986469257216176))) (node (node (node (lf 253959) (lf 3482023) (lf 253959) (lf 253959)) (node (lf 129205167055019) (lf 92369177608216) (lf 129205167055019) (lf 129205167055019)) (lf 5704884293) (lf 123710025195735)) (node (node (lf 118207768879251) (lf 3440955) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (lf 12175328513094859710530) (lf 1603338648525766692)) (node (node (lf 12684861595) (lf 3408231) (lf 12684861595) (lf 12684861595)) (lf 864792845361676440) (lf 123709085556937) (lf 1135037413930401964)) (node (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405471) (lf 12765561280206010400794) (lf 852024)))) (node (node (node (node (lf 873787397950718084) (lf 1720445434923434046) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 14362001415) (lf 127005875314855) (lf 127005875314855)) (lf 35738356260913) (lf 53332555767885)) (node (node (lf 1450129) (lf 3195157) (lf 1450129) (lf 1450129)) (node (lf 12685025453) (lf 117659019165736) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 9371954918370892693662)) (node (node (lf 84122774184073) (lf 3490121) (lf 84122774184073) (lf 84122774184073)) (node (lf 30239992635415) (lf 119861129461846) (lf 30239992635415) (lf 30239992635415)) (lf 7315497029) (lf 130857387475110)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 121510599237829) (lf 131407411994831))) (node (node (node (lf 1368199) (lf 8658083937) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 11274616849) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557171361) (lf 139103053766813)) (node (node (lf 29138736029715) (lf 3211553) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 12101532530700077023300) (lf 123709890961617)) (node (node (lf 50031738740763) (lf 3539285) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813353) (lf 138553901154406) (lf 31339772813353) (lf 31339772813353)) (lf 6376005711) (lf 1925227)) (node (node (lf 106113677910169) (lf 1106053) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 122609976533143) (lf 16040730801))) (node (node (node (lf 1417361) (lf 17248821441) (lf 1417361) (lf 1417361)) (node (lf 58827831877675) (lf 14630469649) (lf 58827831877675) (lf 58827831877675)) (lf 97322144410151951708749891) (lf 69825498701911)) (node (node (lf 7822122132367603810436) (lf 3473717) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879686313) (lf 116560715481146) (lf 11879686313) (lf 11879686313)) (lf 128107668971721) (lf 6913024035)) (node (node (lf 981886983818403986) (lf 3375457) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 14966972615) (lf 1941613)) (node (node (lf 6644129827) (lf 14228168788) (lf 6644129827) (lf 6644129827)) (lf 35738356244535) (lf 1008925627905638600) (lf 811091))) (node (node (node (lf 1302673) (lf 3178761) (lf 1302673) (lf 1302673)) (node (lf 1053944579064430763) (lf 105563317338136) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 117111747322053) (lf 123710025162959)) (node (node (lf 100615985488019) (lf 3162431) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339638464533) (lf 139650862661696) (lf 31339638464533) (lf 31339638464533)) (lf 120410282221763) (lf 61029942616135)) (node (node (lf 14832378013) (lf 3539303) (lf 14832378013) (lf 14832378013)) (lf 34638576115755) (lf 8265082710607389065360) (lf 61030076833839)) (node (node (lf 774711505958748292) (lf 10200743943) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117047) (lf 121510733373595) (lf 70926889492573))))) (node (node (node (node (node (lf 548883) (lf 17249050845) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 12080701492) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 120960977551514)) (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 123155503644696) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 122610245099727)) (node (node (lf 7895918115861830975622) (lf 3408193) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685090997) (lf 126457259802696) (lf 12685090997) (lf 12685090997)) (lf 129207314800843) (lf 13208364209916567142438)) (node (node (lf 1302559) (lf 3309935) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 6107619411) (lf 13503516619794991923246))) (node (node (node (lf 565253) (lf 140203773386943) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 15033491552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 96718788228421268288241712) (lf 68725718556701)) (node (node (lf 3422724115) (lf 3227927) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 138549740404776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486173379) (lf 12987084341976450695248)) (node (node (lf 119307817394327) (lf 3293515) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579116744491030) (lf 139652339056726) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480331) (lf 7047274569)) (node (node (lf 12819095703) (lf 3473789) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 121510330671253) (lf 140203773452463))) (node (node (node (lf 79791760605864921497911300) (lf 70926889394241) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 12215001142) (lf 97318121824393) (lf 97318121824393)) (lf 106115288670369) (lf 139103322218653)) (node (node (lf 46732801187861) (lf 3309861) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (lf 3825655849) (lf 6375989319) (lf 13355938164705535475754)) (node (node (lf 123708011454621) (lf 11274616837) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 122060220711062) (lf 17248919729))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 15436226662) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 69825364451415)) (node (node (lf 47832447000599) (lf 3424567) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 128655343566906) (lf 3959857203) (lf 3959857203)) (lf 8560262138234951729288) (lf 7315677253)) (node (node (lf 4093911069) (lf 3375461) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 12396576851988690042896) (lf 8389501005)) (node (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 1794139) (lf 2072757)))) (node (node (node (node (lf 1597573) (lf 16980484285) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 12483354682) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 68725987057755)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 139648178307096) (lf 7315234853) (lf 7315234853)) (lf 56630687899719) (lf 140202699612319)) (node (node (lf 18143619768341) (lf 3457347) (lf 18143619768341) (lf 18143619768341)) (node (lf 12148056213) (lf 117661971955796) (lf 12148056213) (lf 12148056213)) (lf 1679437) (lf 128108608413863)) (node (node (lf 2080595991) (lf 3424627) (lf 2080595991) (lf 2080595991)) (lf 104466222637210) (lf 6107586579) (lf 16040943791))) (node (node (node (lf 1613957) (lf 1153061708313116862) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 15704580202) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 123709890977997)) (node (node (lf 5570224147) (lf 3375385) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 105565196386356) (lf 4228243499) (lf 4228243499)) (lf 8486430125394151096454) (lf 12987084341976316379168)) (node (node (lf 7969714099905612644488) (lf 3244369) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104465954168998) (lf 138553095848026) (lf 104465954168998) (lf 104465954168998)) (lf 14832738501) (lf 7047028777)) (node (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (lf 95509714830349899919622172) (lf 1761367) (lf 16040960209))) (node (node (node (lf 7379454313395251101828) (lf 141304359002305) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 12886089792) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 9298154428528259072156)) (node (node (lf 117108257235091) (lf 3244331) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 123157516910646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 128107668906183) (lf 9445746396616225063072)) (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 14027448523) (lf 130307900137643)) (node (node (lf 8265006124671624773776) (lf 12214255621) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084401006900703232156) (lf 123709622509769) (lf 15638077617))) (node (node (node (lf 253969) (lf 3326211) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 16912621692) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 69825364418639)) (node (node (lf 84023517438318590189256710) (lf 3211577) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840803) (lf 116561118134336) (lf 3959840803) (lf 3959840803)) (lf 58829979623499) (lf 7046996005)) (node (node (lf 6241624093) (lf 3506533) (lf 6241624093) (lf 6241624093)) (lf 864792845495992488) (lf 123709085573321) (lf 15906726061)) (node (node (lf 3557105701) (lf 15704563818) (lf 3557105701) (lf 3557105701)) (lf 96114251527134608856825886) (lf 50033349713947) (lf 1048680)))) (node (node (node (node (lf 1335443) (lf 2089087) (lf 1335443) (lf 1335443)) (node (lf 127004935774371) (lf 13422878792) (lf 127004935774371) (lf 127004935774371)) (lf 9371806279240076607646) (lf 51133398294557)) (node (node (lf 663569) (lf 3293455) (lf 663569) (lf 663569)) (node (lf 12684992683) (lf 105564391079976) (lf 12684992683) (lf 12684992683)) (lf 98531217785703672605851654) (lf 8265145767599913156766)) (node (node (lf 10330428896601853558792) (lf 3375433) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638441930775) (lf 128657088397396) (lf 34638441930775) (lf 34638441930775)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 6375858207) (lf 3252619) (lf 6375858207) (lf 6375858207)) (lf 1548349) (lf 1531274456545771540) (lf 17114718415))) (node (node (node (lf 581639) (lf 8658083965) (lf 581639) (lf 581639)) (node (lf 31338833158153) (lf 17046757502) (lf 31338833158153) (lf 31338833158153)) (lf 141300197744817) (lf 139103053766869)) (node (node (lf 10403111059) (lf 3244315) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 57729259987013) (lf 123710025179297)) (node (node (lf 7969822190145161560200) (lf 3424597) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 104465886920854) (lf 138553498501216) (lf 104465886920854) (lf 104465886920854)) (lf 1695823) (lf 128108608430249)) (node (node (lf 87045020344130017658339344) (lf 3506559) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 1540278906820018198) (lf 16040927409))) (node (node (node (lf 630813) (lf 17249050849) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 14228267092) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 69825498701915)) (node (node (lf 117108525703317) (lf 3375413) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702697) (lf 139650191573046) (lf 11879702697) (lf 11879702697)) (lf 114912455598217) (lf 811043)) (node (node (lf 837756402579759250) (lf 3342685) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825541145) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 2885984291) (lf 12885991488) (lf 2885984291) (lf 2885984291)) (lf 9298010295745849426076) (lf 123709622493337) (lf 1153052362329948336))) (node (node (node (lf 385031) (lf 3514795) (lf 385031) (lf 385031)) (node (lf 129205167022243) (lf 98966247473176) (lf 129205167022243) (lf 129205167022243)) (lf 112713432342723) (lf 123710025195727)) (node (node (lf 100615985504407) (lf 3522875) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339638579237) (lf 126456722931776) (lf 31339638579237) (lf 31339638579237)) (lf 113813212455107) (lf 1603340847951675428)) (node (node (lf 14832345243) (lf 3424615) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 14027432137) (lf 1957999)) (node (node (lf 99517145063587) (lf 17046741118) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117051) (lf 12765570287405265141786) (lf 8590786616)))) (node (node (node (node (lf 1089541) (lf 1720445434923302974) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 14362402902) (lf 100617059360931) (lf 100617059360931)) (lf 70922862583869) (lf 68725987057749)) (node (node (lf 1712273) (lf 3227925) (lf 1712273) (lf 1712273)) (node (lf 15906250925) (lf 119858042454056) (lf 15906250925) (lf 15906250925)) (lf 118211393167559) (lf 9371950412022486253726)) (node (node (lf 101715094462613) (lf 3162443) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579666835947558) (lf 123159664394326) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315628109) (lf 1908841)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 14832836821) (lf 131407411994799))) (node (node (node (lf 1630343) (lf 8658083905) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 11275477032) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 123709890928845)) (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 138550545711156) (lf 16040468655) (lf 16040468655)) (lf 12101532526851584983048) (lf 141302345474265)) (node (node (lf 50031738707987) (lf 3359063) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813337) (lf 139653412798566) (lf 31339772813337) (lf 31339772813337)) (lf 7449747535) (lf 61030211084363)) (node (node (lf 123705863954585) (lf 139269) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 122060287959238) (lf 17248919785))) (node (node (node (lf 1679505) (lf 1157564759124213952) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 14630920282) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 7822230220957683957892) (lf 3506485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 117660227125306) (lf 12953460909) (lf 12953460909)) (lf 119311039013001) (lf 7181459523)) (node (node (lf 1286173) (lf 3408225) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 16040714439) (lf 8389501035)) (node (node (lf 11208532131) (lf 14362001413) (lf 11208532131) (lf 11208532131)) (lf 69823350956091) (lf 1008925627905638552) (lf 811059))) (node (node (node (lf 1433745) (lf 3211529) (lf 1433745) (lf 1433745)) (node (lf 1053944578930204834) (lf 109961363914776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 918844288368394372) (lf 140202833862871)) (node (node (lf 118208171532435) (lf 3277119) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608782372) (lf 116561655005256) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206375243971) (lf 57731273252903)) (node (node (lf 12684861589) (lf 3359083) (lf 12684861589) (lf 12684861589)) (lf 34638576115739) (lf 5839167571) (lf 69826438324303)) (node (node (lf 810740302977712260) (lf 10201653272) (lf 810740302977712260) (lf 810740302977712260)) (lf 140200686117039) (lf 122610245001371) (lf 1711438235534458972))))))
set_option maxRecDepth 524288 in
private def p2438034 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc2681cd151a05349e6438a3a9a4b16cc2cc84871a47119c2724d218e4e346e5e48a669a07340c52b87e90bae290c51d886386a21fd2430c86310c1340e68d809f01361b2c5358a6f1a06185452f867914e6347e41b87ee9a07343451d85db1a06294a68ec48f0b65346e537805f00b6182c2cf8a570ca21afc6878a530bb628ec68a8d0d813a026c3f787f5108a20dc19c83491a1934666858a469a2f0ce41cb8453149d345638f8d13813a3392687c72b1a1d344619c87f29a1f340c5354d0d949e291c5398d0b87fa1142684c09d0136342452787ff100a20dc1cb83a114e6113c1fb8a4a9a130e9c42288029a0f0d3c3fa4d05818a0c02681c09d01361b4c3af84730de225ac43989a50ffe20144228397149e34063fa833908a533fe23986f119fb25b42ca4cfb84ba09842f985f1027604fc27884ef16f1247e4cd891e87a71184291848287a30f4c03383d099f3200c4cf887b135a2d9a67bc36119eb087412b4c01879a3002679c79519e3088438a4cef86c20cba676c1c70c8e1b22651c4ab194533ae299806d0c8e1dd2674c52f0905339e3ca87d899cb017402f809f0eea1f6a671c6090c02171c05b863d02ad33862e084cb0b8d337e0cd81a7089d2e1631e8b8499bb156c2a787d899b70ffc418c799106133663cb85710fb1335e1fe882c99ab0db40e4813499a7176c3664cd189421c4a667c7310fe933362e685c299971cb43fa4cc986a61fca663c795176d331625185c299871ccc38a4cc18392302265fc0d90bae04c265ec72b0fdd32ee170844a9973212465a4cb78436095c15f8714996b0d343f94cb386821fd2658c8490fe532be0fb8cad84260952655c7310fdd32a641a87ee9237262448d4ca78e4e1fba652c67d093e1712651c7930e25328639a8714993f19543544c9d87ca318264dcbf10b35277e61689de993308141994c978ffe32565f6899e99270f8440f4c9198c22f5c2d94c8f9332250a646c9af127d322e5e0896697c72f8c4f448ff80f60fb444a898511fd32262478700990f0d443f94c859146266c45d4c8386aa2f82640c3550fe523e629e88f898ff0d9c60d4c7d86ce3022612c0270046309260ec3671839256e1a487f29133256c438c07b10e2226263dc3a1070525ce4b989af122d31e63c1881a98ef05541ca48cd90f2233263acbed12cd2f8e013802517c531ce3b887da96e31dc45b84c7187fa304a637cb59126d31b6368870098d7123c634c6d10e09319e1f8833098cb087438a4c63880e0e3a630c65d103d317e3488c5d8f4a20a262dc4a30e2531664f48c578e421fba62acbed12b9314e163808e98a320f433086ad11f314fc40d43af91f20eba46cc9a311b1313e2e785c0989b1c9c3fa4c4b8e561fd2624c6750b81311e48c8969934625a2458c9651161311647189af1209310e0d584149883207c2a5881c987f19fc41648b5933a22d261ec8430fe530ee41b87f2987316cc2a4881a986f199c61ac87b135a207a619c3c906b611321dfc3bf071d30b60138023185930c642287f2985f1a0c5d34c2d8afe1662615c39b100530a634385070c11309e1dc838e984b187c2cd4c23906a30863c8882a983f12a42e34c1d85c2112260dc2e108a126864d189a0983308741994c1787ee2da260ac83d0cae207a609c35b066130462e7857b0d99303e2e4867f0b81303641e87f298171ca43fa4c0985c2114a603c7210fe93016316860491c321e44704c038f2220a2600c3cb00d92ffe41a87f297fb0d741994bfb8b322fe643b893a97ef16644b6c96d131224e25fac30312762fce4b288de97e3268c49a4bef90ea23725f6c9af13592fae170825097d31a242e34be78c1e200a5f2c2e104ad2f8e36886f497c320fc3f948cb932e232a5efc87b11e12f763c8871a97b700940118302979b128c5e6491d90ee24725ecc4930b66152c3804bd7928626644d94bd589461c62489c99712252f4e36c87e297a3161c33284930b652f3e1ad8bc6979b172c2e14bcb8e662f263c887d8978f0f242294bc585ce0e8417f4bc3906e1fc25e0c9af12e52efe23986f4977b1b443794bbb8b021f8a5d7c55f175d2ee613b875a976f1e4c0474bb58f121d6a5d9c83710392ec6369875f0e8925fe4d7897e975f0b2c0474bad874e20ec4004bab8ab618025d4c84b10592e9e425820d8f2e20a2075c0eb01d208325d2ca87018a2ae2107c98912f10836106820f16bb2d740044ba38176165a5d0c145071d2e7e205869310652e7642588289737212c4154b9982aa18125cbc3f5071d2e5623686f090eb21d44b64b9381ce0c825c8c4730b292e3e105831e971b16d42cb8b87970e24fa5c5c76b0ea52e26425878b10552e1e43d893296ef00240f88b76970b18ec0364b8388120e525c0c7550eb60a94293806c96ff1e2c3aa489183ce0792442c89110cf0164433888490c321840044b7d8a121d625bdc0c716f300245bbc05910c2266c4414b75801224ac4cd886096e726bc4714b718ee601b25b7c91f133624aa5b6c50716d71a343004b6987660e3a5b3c3e510392d961d3880096c7128c2df4b6189322d7e281846496bb01ec432899d11212d6e448807a96b321cc4d24b5788c21d4a5aac36502692d4e07d85c296a3128c10e8718969f0d345624b4d958a2d2e1a98a9296932d1c562834d15552d1e1a08345155d) (q (ReplayFast.packedGroup 6 0x32544014d7b8ffe325440d4d439b1a36545378a73106e1ac42cf85a50fd2290c6a187f1013e026438f872b1af5365e4d0895e9b2b1ac4040807d0c6e190434d4d0b813a026c4278d0a9b271b643804d9187b620aa6b5c4871ad5363e04d809906720d141aa8a47147603ec2e681349b1b016c02f867f0d12193469ac7e50d612e3607d8ccc8d63017c02d8b8d0d6219fc344864a8d632e343588a631a6a20f4539480b813e02743ec880b0fa934d604e80990fde1fcc38f83390e561c843968a5314ce28fc25182571a6a027c04c87ef0fe61c7c1a484e90ba628ea6c5c1b50d51361e06283029aef082c38148e79332239a698c9b312ef26644bb49ad936e2fe42ca48778f121d4a358c60b14ae34c453986b3171a19d452f85811aee290c32986b11b0e293c4d68a4706820b9443b88df147535563b587a891bf027c04e809b0fea1c7c3ed881308a60db46aa4877818a1fd42cb86e5926624ec43d88771316237c3f186e5060526b6305809f013a026c6a18d8b147603143fa85970e3e24cc43d89ad0fb61f644098777089e0f6c4114d8b813602646c4c0fb06c604d26a1c09b01320ce41a88d429b0f20fc65a4d778fce34c25e3c09d01360ce41a28bc7149d350e51d8c3381f604d25e7c09d01362f3a1dfc09b1866293c41f881f07be0efc5254d31971a017c02d86510cea193a5c6c08100fa350c539869d0d3e1ac43188d31171a29bc52788371a1a1fca6a1c05f00b6350c32886790c9d350e6a18d770616201c6b84d859ae6299a6c1c94712ca23aa6bec941134626326b9c57f091e11cc2d98b870b29350e35886b31a622e345278d0d0fe620fc69d8a729a1b026c04c833906aa04d451d4b8d9aee35f452b8a5b1a62194c305809d0136017c02d8d731476343433c8d190c9e1fd46c18a43018a2e346b480e71276291c43b83fd11be113c1cb83b91a860c026c1c71f013e027404d83c9089e209c3ec4d0d810201f4539869f0c6229bc41b8d0d0fe6360638f8357147e34dc6bfcc5714cd35de6be8a5714b634c4329860b010201f402f805b14c61a743288d77149e35cc51d8d7f1a33027404d8339069234626bfc09f013a026c3fa871f0fb21f6c4138813089d35ce2bf809f0136026409a812f06da0ce405d8a3f1ad224cc43d893f0b661fd4243871f0e6235ca6bbc09b013221246bb4d7d9a62026c04c808100fa017c02d88350d661a74328884f149e35de6408a3b1a2204d2698ca570ca6182c6bb8a6314b603842bf809f013602645c685b5017624fc698887b148624cc0628595197228ec2338a4f026e0db419c8d7c9aef038452b8a5b0afe194c305809f013a026c04c86b31aee290c2da8b8d127e02ec062887b147624cc09b85950672119c3fa87f30e3e13ac52987310e4e28fc533836d0fb2293c3c8883f14e535de6bb8d3181c2296c2bf809f0136026403e89fb0b6a24fc43d89330b2a119c6988109026e0ce41b58d7c9a63119c6bc801901e628ec698847314a534c604f8099010227ec27584e30e3e12c469887f49afb1fd451f871f0e6235ee2758a529af3026c04c807d13f6041c085835f026d35de0708a5b01762e362bf8b8c9aeb039c2da4d7389d2294a692cd25060135c604f809d0f161dac3eb4d6f8eee1f526b6c57f0b2935ae3bb87009a4b323446b48738afe027c04c89ad136621ec4398933128634926b4c57f0b2d359e6448a669a6f027404c8339069234da6b2c2230e39358e11187189ac31cac5294d5f8a1a18026aec50d0c11242e04e80990e3e1cb412c8a3e90f321e44854d5b8ef21c026acc65d1035355e637880496b32d644b54d558e5a28fa6a9c7790e0535461ad845288e311c43784d4f88d6122425f4d4d8b1221826a5c0e707ba0c826a4c8451a8f1d7c40048e38da61d8423a86f0915f238c4d788ae9a4f0bb43f14865933a2192442c88500f51d2e3a587470a2613ca404c09d01360d341a08d19149d0306060830086170c2c3f38a431012293c1a68d27180e299a6a2c34d05ce0e6417f4d4385ce292a693c7e714860d34693871f1a822f845394d41813e02744258bc89a4f1f9c5218d03869a1fd2404c30b0fce290c04f809d010201fc6818809101e349c6a087f5069e28fc3ed87d70e6a1ea2441c88300b135066a083fd1a760d045234d41813a026c69fc4511a7b0ce43fa4d27813e027438f87da9a070c2c3f28a570fce290c04e809b1a06349c41a8453067234f443d89ad106a0f6c04f809d013634ec539883d0fea298c38f87db0fb220343bb86cb0ca6208a69ec339106a235c4998d3b14e620f43fa8a630e561cb45298a3f0b9e176c1b08a5b1476291c2bf80c505ca0c0c37785989a77027c04e87f51a371c7c3908d1a9a4f1f9c521809d01321fbc38f872d0e4228fc5338cf71a75340e04e809b10b2113a185ca6f1a06298c1858a5710861fa452187ef0e56294c2ec8d269a77291c69cc3410fe534de12b8d35843a291a699c57f1a2b03142cb430b94de29ac3af805f00ba1dd46818a630c3e164404f809d0136026442187eb0ffe267c43d89ad0fde1c7c68a872d0e4228fc53387d50eee1e44539885f17660d9c1ed825906163072698c73706ae28fa697c72b08e61bc2695c85114e5340e6958d03106a1cac52985db1a5b217451d8c81149d34ae6548d029a5321745274bf797ee) (ReplayFast.packedGroup 6 0x26426e7c40f0d2620b26bec6d10da62cea693cd271afa35d2447c99b111d3736230850c9b971c0464586f09b931f8c6be85b29b8b121c6e24dc780f603b444a8985115135c64258d710615342e17382fe92f3213c19c89791a16291a4b6c59512da1bd26e2c0e10b6d367620383369aff20f462b4d0f8ebe1ffa4b5c7890e2524de4cc893691db1e6c414470b933225aa02dca5b0d62027404c805b00be343c539870b14de20dc4768d7f0fde1c7c6ce86511b1e1c845278a6719ee28fc3988a531b87172c5b14d9d8e3e1ac404f809d013602646ce86cd0b9e17445298a3b0e4e1cc46408a67147e33dc5274d9d8d621afc42e85c1149e03ec6d24d7f9a1e29cc61d8a6e91db343c5398a6f106e1fcc4768a470d62027c04d805b00be36741a486511476174436648ed948e343c5398a6f106e23b43f94d77987629ca0b3c1670d51358636c87791aed23b602d805f1b3a0d1469486508e17296c6878a73077e18c4531883d0d621c2c2df88071ac235fa405c90d11d91c2e1df863114c6343c539883d0e16202a6b0c09f013a203418587890fad202e403887b10151c2e04f809d100e20343eb870b0fb5343e1df86b11a1e18c44258d1b14c635845278dc190921fba6b0c82d07fa291c4bc87f49a1f29bc6878a6310863582687c3bf0d62027c04d860b0c5a214452b86cd1052173c3c58d0f14a535866b087ee9b7f006405b8d5c9ac31c7c3908a670f221c4c2518d609b7728ec07d8a468e870db422443bf8d62027c04d805b00be0efc3a1864b17e6193a6dcc84b180536d641e87ee9b67123c6d7c5b30e02355610789448e871f943a1480b813e027403f8081101635543ed4d859a62206a3a1c3bf0d62027c04d805b00be19343668d8510ba293c1a68d8f0e8536166c2871f0d62027c1df809b00b6017c32686cd106a297c53780990c161cac3908a5314ce13a44288487094629cc52d86670b0e366c4a1c7ff134a26644a185b29b37027c04e875d0ebe1f543c48a6a9b0b1ac404f83bf0136016c02f864d0d9a20d43f84d678eee20726a0c8510d9934861d388028e871d0c5214bf390ae1b321dfc05b00be36cc35f83bf14b617242e785d10c9e294c51d8db7189524ee49d8bf3060124d63c4830a90e7360c19043bf94be36cc35f86b100b6017c30583bf0cce29cc43989350c9d2f3e36986f2926b24d44144bc7864203ac18f4979867220245e38a42926b295c2c3809b013234842ed8a531a82359c19c8791179e299c4ba8979091e268c4c48935128a35a46dc85b69acf294c6a087f49127224c03d4d219a4228ea69dcdb70fe934866db8d3a90e7297c1df866714e636cc35f809f013a17543208a5310e636d43fa8d098e3e34825e7c7770f22368c6b3487394a6027c04e88731a11237e24785b690e71e44409cca714cd0efe6d98a5f0b0e36bc53983bf0fe61afc41f8837149e29bc3208a5711be176c51d88f1013e027404d87db1016204c3bb844f07b6208c4d98873133203144a18a431aea2f3c52348df8b5e237c2f043bf9b5e29cc6d986bf14be027c04e809b0c160ce46cd864114ae36dc51d85db14a60efc41f8a4f08a6204c1e487db14860d3c51f87351b090efe19c8587013a026c6dd8999129e26cc2f9881f02720f6c2288a4f069a0d1452183bf148d36ee49b89430b2a16cc25bc4b70fdd36de1aa834906a2293c5238bcf1485366e19c8db30d7e016c02f860b14de193c41b85d71b3628ec1aa8a4e9b5f36cc35f805b00be36bc6db8dbb0c9e175c51d83551b7b34645274dbb8d7e0ce44048a43178e291c6858a4f06aa28ec2ed8a531a821fba6dcc0bb01c204b26dbc7f31b5f36cc6d787f50d7e346a6d7ca5f0b0e36cc35f86b1067220245218db5178e291c6858829149e0d5451d85db1b5e294a6dacdb30d7e016c02f8a6f0c9e21142eb8a4f1a3228ea6d9c05b00be167c3254db18ed60c2a6d7c7770f22368c5338dad891e16cc4a2898912f21c8c3804d1b813e027468d4dab8e621fe26d4c7770fad369e62a86a89a6f0d5c69b8a3e9a831c7c3938d4114cd36864278cd692c725944b14d8d803205546ae4d7981c216e269ac5871ae933961d088028e870d141aa8d0d148e28ec07980d91af11ac66c68ce510a6293c3a18c8114761ac404d80991a22167c2d4813699cb1d0c69a8d8d013a36843c5887b19c936963f983551475368604f809d1a11350e203882a9a1321ec3ec493f868a30c243dc71f0fdd1d0e69a8a6f1b1a350c52d86b10ca6182c04e809b00ba016c41a88451086293c531862d14be161c3a18d0910f624fc4a585f30272368452383fd089e16d40708da506b60f5a6d2c07f00ba20ac1ca878b066e078c13d4da18b0e36846d24d098672027c04e899f1b4e290c684875d11e21f6a6d3c33906ce332c51f4da59296262c2f987e302720b941768a43182e292a6d0cda11b471e443c58a670db229aa6d0c339013e02746cac7d911e31c7c3fa47438ca6027c04e809b08a2114c1ed882707ee0ff41cb87d71496291c3ae82ed100a267c43d88f11296262c1c085f10fc6096c3a184ed0eb629aa6c6cd430d62020403e869d0c5a1a7a6a1cd8d14e6365453788371a85367e38f87f09a871ac46a18a470fe6367604d809906720d041a48a431476173406c81369b37027404d845108a60f6c1cb881f1b33))) (q (ReplayFast.packedGroup 6 0x12e014804a809b00a4026404581220112023c091008d01160188044808f00c4023408f937a023a00ac015011d004e009808e80230044047401d943e00724cdca1b00392666509801c932f282c00e4995946600724c9ca270039264651b801c931f28bc00e498b942e00724c4ca07003926164ff801c92cb28ac00e4959940600724a8ca0f00392536511801c920727ec00e4085810a0072041c083003900fe01f801c807b00f400e403980720072043c087003900ee01d801c80b3240c02c400992060022456c903115901ee4ac807a90db2564436492792b2249a460c959118122ae4ac88aa91132614444486f930a21ba435c98510d524964c2892490d3265c43448c5932e2312453c997114d227e4cb889e9103265c4404921933a248244ec99d113923f64cd88fc9147266c45148d5933223524a5c9a31bc1251e4d1894c91e7268c4794897935e225a486c9af129523de48688f691672434459488d92ca2232494c96512a124464b2894688bb262422e47e3932a1f8a487c9930fc523564c787e2912f262c3f1489593221f8a2a6c9290a991176487845c911b244422e42f391aa0bca03dc89700f5222644a807a80b3223402c4887910e0162437c88900b10026437800890db21b4004486b90d60022434c869001139ae3698bba9b971b446e54cff8e4633fa075c03301d539a64248c809beb00fc6fa4deb86c637aa733c85319b533b642d8cec90130ce440440ef806603ba167c095059d06de04981b68197008c06541f3804a07ca076c03301d9084601a8210892b00dc24a4497806e125a022c021008915a604b85688acf025c2b340478042011a064c023019138ae14a8e2a9bcf027c6f34ce9805e33a2258c03f096112b601f84ac895f00fc2574481805e1202027c039009d15f604f857c81b700ac06d40dd8056037206fc02b01bd0b8e04e82e28397026c0e541d181360742025c0390095013601c804c839b026c0e64baf807e2eba082c03b0209041e01d8106821300ec084422b807a08aa113c03d044d042e01d810a840700b410141cf8136073a116c03d045908a601e8228890700bc241447f805e11fa242c02f09090806016820083fb00b40fe41ff805a07fa709c09b1c2537362918dcc87a700bc1e94e6583ee07ec13d41b5836a0d2c2144e6383061944710c06b07b1331e0248134976f141c3004b11976e286c52b83f307ea023c7108b1105c2331c39a8e550fb1398636586c503921782588cb1516222f4e19c8c06931b268c4c68bd29623380c1708b151c422edc1fb8b1b1436295c1f983f5011e277441e8b130ae639847318721106e2c641dc8b7108a61f6c3eb88150e722ebc2b086310d822bfc58885bf0da22c3c24786670b0e36ba731ca5713ba1ddc3bc87d71c962c5a730c3b7038e114a72fc1c308a539762b085530fb1395e3e985550fb538865db8e210e6a295c50d83f5198e20d41f9808f0e26128465e8afe9c93141c3ce87529c432c5470dc83518ad381602484e89bfb0cfc5c94bb785c239746fe88351c921c7c50d8a570e562bfc6108bb71635315662a86ac930726244c14dfd9bfa0ecc5598e051a722b226fecd111976386c2218e051bfa2b2270dc85d1a22295c50d8e5d1c42331c1708449037a386a71cc049026d38867248e5705c238841da8a5713ba0edc0368e391c921c7c2964e2185c238e4724871f1c4138e61708e491cae38145648dfd1c71236e4cc88da9c733974724871f1436295c4ee8715043638e272ece491cb71c8458a49819346260272cc1710899395e3958afe9cab15443894e2188960db452b8e091c4137f62228dfd0fe5394e13382cc9c731c543898e270942127471c4e5183320e3a727c587161d39362bc86ca9c971db43b7806c911f223c03d4e499a7a32a47028ac905c2112c1d98cb31565391e14c827a9c0f381c5404d93891e364a722c6250756200a721c2b7056a0c7a720c3eb0cc7198c40f4e3f82da0c0271cc08f1c720e3a445c05912b2222a71ec6671c77161c2d94e39829e007271bc60f162114b63e9852d0fb138d60cf8450976f20dc41e8b1916260ee4227857b1c1207046738bb69c67071c2274e318cea16fa717cdb51625219643280089c4338842274e2d90861fba715c1e1040138a6024812c9c4f078c1c64e258c1e1ffa711c1e7040a0942710ce13071d387e3bc881a9c3b09dc1c64e1b871e384c2244e1986821fc270bc3970895385634488329c2706640b881cc9c231a444164e07990e2aca702c361065e08646338a1b14ae381c58d8e05106a20ac41685610352023a707c853105938362c38b109c0f0d847038e049c17321c5404e0990ba15ec3ec4e07906a20dc58c82e10772112a702c361065e0874701cc57162938062b884e49bff0814070833497030e541c68175170137f619c834115660ecc2244dfb843a0cba6fcc2ed07ca0e0a6fbc3df1589059e4d289610c4a059c4014df5880a2eba6f9c2c504f537c6322864700d9196e32d86ad0a7616ca6f7c06900d60f3a6f6c1ab082537ae1fd80f7066137a6573839b15f1379e296857c99ff1b4467f4de585da378e1ee831e9bc326343f14c47988e12fa629c03d18a5377e3cc8ddd881220aa6edc2d71bb31e643ec4dd78b022e426eac47312d9374e207882c9ba30b9c1728ac2977711cc5dd86f110ea) (q (ReplayFast.packedGroup 6 0xe7e173839f1c7d0306173839f01813c7612d87549e230e8c400828707013c3e1f483e716b53c360cf869c9da71da44de4ec185da3b0225cc4b91d65034e06981849d57207c1f383e910061ffc3538661074614644424e378a4215f2521ca4300220054009898898a3187c71b44b989722aa41a784b91da62aa24aac6d10e4a1bd225cc4b91dbd23e6314886f12a912e678782e71e1a0e8425c8e8d153628f44e387f31146207c4d989b111b626844798ce51c8a20041c183810c460a1c452c887113e0d4445287ee917b004c4ac48a5917a032c45248bd814a2296376830491473a3c1a88f1f14e912e67878f0d1d1a12e229fc9a912c61aa225cc7f306720d4454d83e5152629d478f83df152e280451e83e707d20f6c3fd83770cb626944cf89a9191e2fb44b187ef103614fc31186251d8a2a74057c0af18a215240db85b90b6622ec2c588a301d902be1ef83e707ca0fa44448871117e24c40db86ad0ace12e42dc85b3015e3aaa32dca9b152629d478f8a01138e28f417383a119ca3914400862311f2206c4d989b711b6323c4b18ec5153a196c44e8867051e3c7232dc8a5117a2d6c0db865a91f339145498a751e3e28044e38a3d1d8a2a7478888a511f22d6c64785491e4316e42d980af01d93c7e329865d1d9a2a7278ec3050196028c2c585b48cb71ab432d853b0b1603b42dc4f1b85be1f6a78cc74104c502ae2c580ab0b693c463b4886691f326cc4b088bd16b623e40db86ac9e1f3c347878b3915520d3c7884f0f9e1a3c3c76f861f19ca267c5f6881f1def3a343f98ef71d1d16162c280bf0b2d3c3e7878f0c9e2f083c44a4c398cde30e278ac5490b653c4e0f58efe9e23187c67289a511b627ea787c3df07ce0f941f483db0ff60ddc7468aa1147a28045498a970c3e33944cf89a917da258c3f98c87067229d429f865d1de33b1454e453f8d52206c35381ad0a7e1134228888f053a22ec1eb815f036d19863308ef09e1b3aec7594f0b8da62af2784c473097d3c1e3998c5a9e0b1b5c36a88649e0719747714ebb9d763b7a780c77916693bfe2c1858510c93bce0f182789d570fa47554ebb9d763bcc76e4efd8afe2c9a77dcafd07ba2b5a77cc89712ce1bca779c2e70fe63a34747835114ea3bcc77b881f136626c464787ef18ae1c7c3958aa315323be454e857f0b66252c24386d30e261e245524ef981f6331277bc35114ea194c32e8a9d01f617042e98cbd15313bd617e8bbe9de70d4453a833905ce0f6c198832f01c203ec0798a9d0cba15fc2da89411222252c4db86d10fde206c551871f0e561ddc1118713153212744ac4cc58ba63312721c22309563b9a453c2ab056a08e2077c3211c86229c0774ef191f21a9a777c6d316453bb6239859a9dd709b43aa4ee38afe16d275dcee31d753ba60cf844e9dcf0054008803c9dcb010c2614ee38fca3a3454d4ee18ab2373276fce8d15413a8e3098ea29dbb3a345544edb926e16525fac0c517ea345276cc53909e93b5e2c1858510c12e462c0860d17213b5607d81308b1f163c4344ed38e5a1fc2768c34f0fe13b3e5328a2911093b362e68ecb81f6170236fc6df1d9316344a542078412081c5ae4ec7869a1fc2762c0fb066104f62c7858d027a2d72761c9630d4d33ee47a894f19f60e024dccbd7103521e643c89b89d830f941904ebf8abe12b275ec5510af93aee7468aa69d730fa41f38884821f043c3544eb781c20cc24c3c13f16f11e1e4c387869d6b025c04986ac94bf297c00a801100262532759ce9915213ac674c8a9c9d5f0b9c4a54ead9d322a7a2a0c6d10dae1502755c3e71b8d229e45388929d53287c753c94b136132160c4813b027e06dc64280ec8a8300dc2a0849700122452752c61d1d4711d42ca4ea18da2252a74fcab70caa2ad274ec5f30b2e24dc4a74e9b952a3a6639687ee9d2f161c2da4e958fe63a4e7498353069a2a42749ca97069e2aba748c7f31d1f3a3c1a3834f15553a3e548834115253a361a787f29d173a2c7468b290cce2c7a746c6570cba2c72745cb39164e19545984e8985da0c7a743c2690ead3a16348869300293a0e2a9855d09d13a0662b8b2089a7134c26c87d49cff266449f89969cfb39f4549835714f139f61a4834714e939ee3af8ad29cf31cb45544e77833e073273ac2c505920792739c2210e3939c672587529cdf02342ac875b13c609e2736c7330e2538ae2ae855908c937de01f803b0b8504260d481089bc315742584d538db2354a613cb350c1e2cb2513cc27144d35661ef83e51589309e40f8a1f1bed28be5178a378ebe2d0a519c1a502ad28be5118b42945735f43af86f0944f2b646498ac294471b4c3784a1f87ca207a34cc0890d391a5634c808b0d29286e3d987bf0ea5285e0d48106942711f42714a0f8352042a027c099009d27ce358863513e5282e0808330940f0a4c3aa4a0380d2055a4ffc03f007a1c722d8c5b1064527ee0f78bc493e717e431c806d13c71d4c14c875a937b07b45de49af9072356200ec9e10039266e4ee899a9333275c4cc499793a2265a4cac9f31329264e4f38992932327dc4c8498f93de263a4c5c9d9131526264e68988930b27144c2496593d625924acc9c912b125464e98950929b278c4a649a387e2309a047c9c3011d240e4e18902807300a401c499d805a38aa027c029009d) (ReplayFast.packedGroup 6 0x3f5c4f34fa7818a003c006800b102a1dac4f786d30dde15fc00e87f5005e00a4007800d00161c7c39587211f4e262a372c9dd018a003c006800b129a160437288150ed627bc7ddc6d30ddf243c3f18bf911c2166418186ef0fe91b964ee800b001e00344a68581018a0184032864b1f821b944314fb78cae207c2f983db02720e3a47dc86f11f53d6e1b689d3077200a4006802d05c23e3c65d824f0e6a0fcc1164cbb90b232ea4e9c9d1073a27dc007800d0016274c7dd89950fce26247db8341138a30344f38fd913920db47ad85db189627627ecc00b001a003c4ca87e713123f4e1a08cca9f6f003c006800b132a27dc1a4800d0016003c3f3898907ca0bb401780290fca27740628fd713ce3f4c18f88e517e2236418187f50e3e1cac39086ef131627ac2cc857b09ca128c7db4fd3805200b410287f50e3e1cb47e94fd7907a321a7ddcfbb13a20e744fb883718760ce41a489c51eb6176c65e89d89f970d0461d4f5b805600a47ad4fbb873a27dc4e8800f001a002c4f38fbb1312279c41c8d389f770e744fb8839005600b47dd8311067230f27ddc3070fde1c7c3968f8f13910e767dd8fcb073a3f5c41283f707fe100404786830aa6003473789e700160034007899500c60194421877510f61f427ebcfbb1fab214c4154fb588b213ca4f0c2d9089d0e764e8839d001e003400587e7068226221cec9d11f763f2c7c889e1109e194c4e089bb001e003400f800b0fce1f94415898913ba0f6c1fb83ff08020b947da89d3011e14dc34686831cde25344f389ef0c1a1b4c46a894b121e37244a78cfb11ca2fe479585f1073a0c7c3fa8d6d09e2144444386ff0e56244c24b487381ce21cc6ba4f91909e3e427e5cfbb1f8910c621886c89f8b214c4144fbb93a23e342008fc51f963eec42a8fce9f772734007800d001610044f38fd513c2214c416868f034a2da44e982ed0fce1fa44ca89dd18a2210c7dd88971266267c3f78d6d0dd61ffa7eac4011fa90eb643788fb07593f563498e0e9fa7272417082529fa31a3c3004fcb9f9627427e7c68510593f3666589589f970d04007800d00161fd43c8872112c93f167c68fc51f9310047074fc5801e0034005868f0d263f127dac00f001a002c2c0857f1f693f1e1dc838c9f8b25342c389e09f870ecc1c6466387d2198a7e0c00f001a002c3058631129a16042cb4fbf909a20a228bc5150a2e35b20b7c16f02d635a27dec5d30b813eee007800d00161b4c368898f0f3627aa7dcc36d1ced3ede2bf89e09f6b0074344894c9f67086c16a82cc9f6308641fc83349f5f09d43aa4fad93421b9c3ff4fab8e5a341a7d4c7891e0d1b9e5f8894b0dce16527d3c9eb1e0e128c3d784e49f4b0ff46104fa3839211427d0c7930e293e3e014802d1f1d3e7e2bd84ea9f3b00ac01481bf034e04b27cdc82b105a3e663cc87971f2f1a140474f8d8f323e327cac7130e321e541134f938daa1b5c4304c9b993625d27c8c82b0d261a441ff808e9f1f0b8412c4d258afe03146928d749f1b1e5c0474f8b818e3e2623a846d16f13e1e44b899e9f0b15643034f83833e073a5e7c1f1179d3e0603480670ee93dfe2db8f7d9aaa1c125aec49109262d727bdcf7706413de622f84b09eef252c4724f75872a0a5c1ec4f73871e0a5c1ca4f71871e0e4c1618e469edf1f7c17f4f6d880e0e3279dcf3b0de13dae53180130022264a7b4c6050c12060c292806c85d31b5c17488d496ef07ac5bb4f6787521da44004f658dae0ba44a54f638d221e9441942eb8342041205ec0bd05d60c027b0c04909cd3d7e32986c49ebb004c00a803a9eb7072409b466b8cd631e27acc7890e293d5e3988bc29eab15e43674f538e3e218a7a8c2df089d3d3e2c085f29e9b0b7c3eb4ced90ae19d46764f4b83ae0a141314ed583923b527a4c99f121a17c27a3c8f713553b561b18ed49e8b2fe44874f438da62352682c1c90d910d2e1a58d049e8315fc54d4f3f898e117c23f48999e7e2d6a339c8990ce53cfe78288969e7b02ec2cc4f3b90ea225202dc09b013e016c3654f3988de12f2358cf390136027c35886ce9e6f07242e88d8899db33b43188f370c0a07040ab80b718913ce604d809f0d993cde31886750d913cd62fb85f1027e04ec3098b789e67173c5b14edd8c4a0e944014eb39dba3aca798c3a310013cbe3b288009e5b34441984d9788c2148c23f46ab9b2e1aaa794cd970d5d3c6629f8ce49e23123c25e48819102221a76ec0571db907760ee8f189def16242d94edf9d9a296275dc133026a05e40e748a58afe16ca451c90d12b9196e1ef881e8973155c28640af9e52180202bcedf09723aec3fd885f08321fcc1a78351147a28040578a9b0c3e33944cf89a917da258c77b8056815f1fcc25c8ebb0ff6217c20c8591069e271c51e834106a20ce41d082e7015e26cc4d888db134223cc6728e451002188c32d8f11114a0e0a32dc59107b60fa41f3865a815f0d3c4518351140228f41a08e8f067202bc67289a912c6015e40f83e707d2198435387ef0d52223c45d892b036e015c3958566815f207c1f383e907b6206c2c88a75140228f431186251d8a2a7432d89a51352323c4b180af0fdd3cae3088f2a836b0e640da4f2b827617ca794c1a50c0d3c9e112871c9e4b1c4c5904f2382e602d406d4f1f90b22b1271fc7290fe1)))) (q (q (ReplayFast.packedGroup 6 0x279c0158029005e15ec27585db130a0d4470482e11f9900b64f58835003e003c006800b129a00b44f388491f4a26624a6c9d7005b272400f89eb106a003c006800b129a26646d083fd0059275e4e4801f073a16bc4f58835001e003400589e710923e344cc836306c236841fe8a1710560cdc3cc8228805727643958d3d005525364f589c9106a20fc42489f7129a279a015c9eb139220d47c689e70056275c41f89f7129b30bc4a68ba9005b3e64415402b801e00340058f8d0e5627243f389890056218c4c2402b801a002c00789c90fce26244f3802b00520724096802d1f1e2562016c9eb106a007c014802d05c2093c19684509f1f1cac6834f8d939227ac007800d0016212441e89991f2e27da4e4c9eb001e00340058995139221144eb49c980160034007899513d6272441b89f6939327244f3801f07fa27ac41a8f9a9393002c006800f132a210c4f5439d93d6003c006800b003a0e744f389c9108626524e4c00b001e003400e839d13ce27ac4e4884913ad2726005800f001a00741ce89e713d6007c41e89f71b421a4c7c68f90873b27ac00f8029001e00340058ff513323cdc4c28ff913920d847c7871f073a0ff44fb88371ffe26521cec00d001e002c7fa8999003e3fe44e483611ffa00a401682e1049e08644f59001132a20dc4fb8f8d07394006006800f00163fd44cc801f1ff227241b080291f1e1c7c79b89851fff1f9c43189889ffb007c1fd8ffb82060cc27fccff5001e002c0068029003e266479b89851fef0d5c6654ff593d6003c006800b1fea21144ca4ff593d63fd441f89f69feb27ac41a8c3f185e25327d7c79f1f5d3b963cd882a8087010c7728429097d3fce0d081069fe31ebc3654fef8e6a31927f6c5870caa16ca7f5c4af0b8d3fa607286691dc53f9e07d8ecb0b8e174c2574fe58cda207a7f1c7391f1d274e4e982289fc307042284f97803e0ff46d08f9703520cc27efc3db103d3e5e00f83fd1b42213c197882b05923e5a7eec1570c09274e16489d29fb7167c3024fd9889a1f342244fd787fa383a7e7c5871f9d3f4e3bc881c929b253400f4fcf8cce16d27e5c5730fa121f643e80449f7706b47144f9f8cce207a7cec5870caa16d24f5c9eb0fe53e5e2b0808e9ef7187c6b64d218a0e1e343a949eb8672007c014802d18ae27ac74c8d209abf03ec2e885c29a43272439a821d04a931062bf85b6975b18042b08752831b1e8434688328317062c0c6881e970720cc3d9882c93a30d8c4e6c0fb18cd271607d85d11891270620388329377214c7d2494d881a103c04748db858e08a238dc2c90451151e11483368a7b214c1fe882a885314ec2b444278fce26521f5c6af0a7a159a1cec85107d620ba00fc39d13ae2744007800d0016007c4e687e71f95107e0738ee287d71a0c7cb433b8c2a200a190c5810c2a165a155c21b0e3508ce3c8883282d304bc7c185c0803f0e744eb801f13ce212411989d081df0f747bd406384ea0e52030c5470e01007e03089c5001e00340058063003a007c4fb867f02d203bc41a8f8d105105a62e8802b005206fc07c812e81df27441ce823313ad007e1ce89d700160034007841f132a0e9c03089c500c600742e889d105ca0cec4e089bb005600a41f0883b003e0c84070812f035a10a4484890511b62fb4180881d18820fac05180ee803f20ec1d389c11376007c47288e71342236448489b3175a348417f84270852207c40e8c41051e147c0b482ab031a221220fc39d13ae27444a6841f13ed274e160875493870b2c20a494d80c22714005800f001a018c00e85d10cfe2134414882d059625344e1812501f2274c36649c38ba2270c0158029025e17140df8bae929b01844e28f9d1f19123613a8b82884f0e9c41d842680c727442d78061138a0e744eb833b00c6176c24689f70fea2764007871f0e4e27ac3c88713095a24ee34188af90a220a2246c9d1073a275c20fc33b17c10196337848d0b65018e17a839d00c227142d7806306de27444eb833b00ca1fd2119c33b0fe50196007800d00161cac4c5802f00521ce47cf4063805600a40058133026e066c0854061873a275c4e8833b05ca24ec4f382330c16321c17a89d700c60184007800d001620d441f884513ee265403283cf185e377c047840b1f9d0196007800d0016019440a894d0fca1dac4ee89ef018a16047dd4233801e003400589d105ea0e74086837105ca275c19d8029005a3f4c4ee80c5115e25342c088630fe6165c38f8933127a2dcc47083010606107c18f8205046609544e448af80160034007839d13ae274419d82e51fa627747eb89951276279c17a806300c218c47ec8835107e27dc33c8065072e0f3c457801d187e0e1c30240658cf218c40078065102a20a43b587971abd3f661ce8c8113ad3f5e4228c869fa70e744eb89d10016003c00687e51f9724fc4ca49d38aaa023a49dc39d13ae212464348af818a24ec69946e5822e22bc191439d93a60e744fb802b001e0034005802d0dca27343f383b3132a0c4419c836712b21cb45e14fc18f2a0b0438a4fa7844e1c72372c9d10dca3e9a3bfc77f111d3e9e007800d00163f4c4ac43eb87d60c840ca881e9eb7146c3ff46e58dca0e744fb8fcb13a11b964e8834105ca274c1ce89f7001e0034005899507723d6c4c288590fca27743728fa70c62) (q (ReplayFast.packedGroup 6 0x1b44381481384060792404c1df03f91ac61f086d10e4a082c80e87028a87323c7714099813a026412c81df04ad13ce12c825703be0802234c463095d0c2e523805b14c621040edc3450fe5016e1858d2b08d2076c02d8a5709e611a40ed805b14ae240c2eb8da489e7296c6c787f288df161c3338d1c88d334a4185c1db00b6295c35885d508d1076e02d8a57061629bc41a86b10bae175451d8a53106e21145398a4f1a321fd404f809d1a11016e1858a6f00b629cc41b8d1303b6176c234ccbd14a50efe40f81930b69076e0ed8a4f10ba1ac21bcc6271005076e68983790bb6294c02d8a73061629bc41d81db10250de61858a6f00b629cc41d890314b634343f941db80b629cc1858a6f1076344c3f987ef127e0d4c38f8a47202228fa02dc85100b5028e1a2832480bf17c43ff84ed0eba1d4a02dc30b14de027c04e805d00be028c38f805b14ce1e4439a87d70eea28fc77287ef108a293c3fa83fd068e291a02dc3bf1a261ac42ed8a5300b6076c1bc43bf861629bc04f809b0c1640843654379813a027c3eb875d05e715fc67f41db9a261ac42ed8a5300b6123c051871f0afe027c04d80990eee368c6d787010ca625d44bd86cb17e2244430585b70fea165c0708339017604b2051c05b1a261ac42ed8a530afe0c2c537809f013a026c3ed87d90eba1ddc3c8878b1b46299c535848f0e4e36bc380865312ea25ec3658bf1134226044c689110c160efc2ca87470e8a16dc3fa8597100a179c237846903b60de42a184f30146202418a892705e5344e51d8d17061629bc41b8a73106a21145278d1911e2345c1858a6f106e29cc41a8845149e16443588d710b5e178404e8e090f16344a68bcd1714e634b451d8c811b7a1fca68bcd671ae2027c04d8d2d1a2e1b2c32986b10afe26cc49b8c8f0b6a16cc243857f147616bc2c8809f013217843f987ef02221c7c69185989a2f0c2c5378d2d1476027404d860b1ace26c44d08c810fe6345c4014d678b2234b43588d710b5e178451d809d013632043f987ef149e0ce438f84511c120f6c6b34d8186c237ea2a5c54b1e2930e66468bed187135de63783209ae328ec1858a6f1ae20d545278d7714e620dc6c087ee9aef215402d4d7197fe0c2c537805b1aed0e6e1cd88008617215c1854d3b8a121802185c30b1b621ac2185cd71013a027c3ed871f0fae1ddc04f809b204e1b2c32986b10fca0c2c52b878914ce1b4469d867514b615fc6d98a530fea176c6db8a3a9a77027c04d90270d961ac403e80810d3e174469d8a3a9ae335c435850278c620efa6ddcc65147d34361a28d0d06aa36ea812c1550725408e3af86f2a04301fc03e80810c3e1854531867914bd407e0aa8606a03b34c440e501b991a347280bc9691281016e52d867f00b540564a588e51725404e7138226a023027404c821d06ca095a69bc7e914ad240e4818a532026299c80885af013a026c04c807d202a1fbc3f98731067234dc51f8a3b04ae04dc09a821d202d406609b8135202f02cc08550158e3e4052481d01314ce1ccc8098a67202216bc04f809900be13a4275845f09061fcc04e809b013201fc03e8081067234dc51d8135026e02cc08580d91206088c5218257069e28fa809c5af2026405680887eea0271be404f809901021c7c3938a531ef313a47bc84eaa02320d441e86b114c5403e1f8900f02e62da2807c06707e20d6c188832f071a0e3c0f1817103fa08fc224500d85c21f4a2d8c7e10b61402e19988db0661402600c80dca00f09dc3ac500587760ef403650038cba20f440d85b30a92125a782c533030601b22c7c58d0b1d22264a385f11e9e207c2a28191014a058c15b888911262d6c45c88691e0a0504177894aa00315ec2ea86c49fff1cd47fec21b0e2911c63b384709ff30e841d483ed11fa220a7fac40110593f8e4278fcd8f4e3e6e1ff882a9f33291c0098011002a265a7cbc8591f230b843ed4f8d9f0a2bec41f8b449f0b20dc4228afc9bc72bec5748de315a93dbe39a82269ed315ec42e86ce8def009c01286f69ebb1ba47b74ef79f0a1812492c4f5124a22e2773ca3b002600540088984836706cc31086a881b705fc06d4e7188e62fda22bc4571ded002e0058f689c97002c7ae4e438016390a6fbc00b1dcd021600580849be3002c73849f3801627ca041c00b010500ee005803a810f002c043403d801600f2675c00b1bed00fe005803e93ff002c4ff4c01801637c25c0c00b17012e160058e4a96ef002c6754b7180162dc24fbc00b180127be0058b8480db002c03649eb8cce206a4f3c5270a1927762ec812e93b3148c28549d782ea055a4e4c281054d253614a8278914f05f40e6439d8cba1a9a0f6c47508da2dda047c57b0e661392015cbbd137a00aa017c209114e1c0a016c1ed005707a45bc402986c20fc46fd401f801600f401d82e505ce265c6ce8950801f0ff4006c3610669002e005800d001e007c4f5802b005a27dc41f899900520d847f14029801a002c00789c90fce262401489650e42341c4ac4029803e0e7401689f7005627244f5802f0052003c006800b107e20f44cc89e70af61ccc3f384e509d6262425085d50bb627744c2857f06a203144a687950f121c4404789ef07f61b4c19b86ef03420b9c4d18950929b0034005800f139200b44fb89eb107e26643f38989107a) (ReplayFast.packedGroup 6 0x1f5c3bb906f0d8a41c4555832f040a39bc41d855b12ea14d4300896917e2119c26c8ab70de21bd42408581051e11544a585950b320bbc178816d16f141c6390906ca0df1584737832f155641b61a487f4a0cb016c4fb8579101e20442dd8abb0e421b2c83287d70ac234f422890690596290a832c05b13ee15e440886cf0d96203c55d872105b20b8421d906b20b2290c2b0855920c614d426c873a8b77016c2dd87950f26290c0e0906505be0b843d887bd18022a4440a86cb0e5a10ec82c906b9d1e1fd2832c5bb0f2a1e4c52181c120d2419455887330af61f6c407880d089e06ac365506980b607042298451102227dc0d58e4ca0cb1cac69e45bb80b6330c38f85bb101e2dc43e18f3d838e34022ddc05b0fca2acc6618733156211cc83290670e6a013c38f87d7102a0b641dc842d13ee110421d850f0d961b3c8348bf9122216ec8358ab50bc215fc79e812ca0d719f43408a428b77194c07085bb1dc62ad2834c653155a11cc5488a41140a25bc3fa8e8f06ae4164198832f044629dc52180e10b7603cc6db8ab5010e2af42bf85b508aa1b4c4a0890f177e2fc4178802d1ada05b42cc506780b620347a68c00a0cb016c38f87c10af21f3c4fb88150d863402661c05b0fca2acc389848720c61d744078b71101a071c3b58abd0da641942b2857b156211cc3958cc31a5d41963ec86cb05c2412c548844d0e5a34f2831c05b0fa61f4416f8579180227dc40a40ff81fe020a830c75d0aca1f4282fcc6f0ffd093602d824d009541763028ab69c6f153c71b432787ca0bb4193505b81e2020a82cc1a903560cc282bc05b0d72071c5c287d6a0ab086467750538afe160455a8689156d14fe29f8d0ea0a3085c12a504f81fe054405c4cc3998625ba826c94b1362208a825c1ab0e2a1c4c824c55d18a5411e6328aaaa083343c82050458ac21a143cc8a42a08711cc2bf86d11a3a25043fec96917e21bc43fe8594a0831e2455e503f955a0bb4555503d8a4a143281dc6550d4d40e62bf90379f0e1ffa81ac1a7082140ce304860102ee055a818c4e108c612c2817c0670ca140b605b81569c97016c4168ed31051314602d80111c952dee6288b130c2a2ca22c1c58303d62dea815c3d30c1218040bb852f0ca140a610c832ea04f073c0e88179009204ca5c0c05b04ea2e02810c17f07b12f1e2bf8dc90fc6124c248880b178d40762068ffea0231a44805c7a110513ffe3d1882a9ff31a447f9c49f0b7d3ec602d8013002a00444ca4f3589623c5627384e90a52120a779c2bd04ad3b4e0d38bae9d9f012412c4e858092095a737c2c9127937f608185c0927b016c49e4df780b61a4c742801300223e6401e803b066d36ee1d38dba80af0bd402b4d2585ca3492515c73d14552f3e3b18bce9b7b160479a4dbb87563fe2016c025005907b601281ec96bb00dc5ae4057902e015a103c035040d349619f8d24937b27a476745418e4a26f222dc45b0a8136de2b08e6e9ab71b646ad4db18e4a3b4a6d2c7951ffd368e3cd871c850f0d847d841dd850e07726cdc2c11de511a62ab8468929b07844a642eb816e0baa6c7c4e70aa213aa6b8c05b0026004400a89649acf016c0098011002a266269bccd11a5134b62508e6c9a5702dc7f94d2980b6004400a801313fd348e06780b898a7016c629493d802637da459c8b31279346e40f83db1825346617683229a2f0d6c689c3fd065d34361f28e889987247425e4a738cae183c3534a6f97e235b2533cdcd0c01298e203832e949f03ec1af8332948f00640ab4a3f908621ea51dc3a1100125e60f081fc813303ec638405d84ee1d5202dc05b12f220d404c8a3b00ba29cc38f87210e5a299c51f901110a6291c0ed8a4e92f301745398d1b00b725e4537805b1c5a298a5e5c215065d2f2600b80de94b70dac2ec80d91c71295e3f38d07148525e602e8a7300b6298c3fa87ef12f221245274a538bfe0e3a485c78b10a60fdc415409980ba29cc485884b0132299c6db8c06921729bc02d8a630132299c04fc84318ad02762bf8f7e8137006c24140999216294c02e8a73013e027452b80990136087451f872d0ff220d45e54a57948e01745398349013e02743fa87f30e3e20d45e44a4b85ca0c8a485c72b00ba29cc485883510a6293c1aa87f89217017453987910e56027c04e87d90e6a28fc481c3570fe90c2e1fe8cee85671cd412b409b86720d5c1aa8a3f149e0ff46fd409980ba29cc040c791198501fe1dc8d0c80fb1e145d982b310750176040807f00fa026c521805b14c620f46438a3b0fde026c1858a4f00ba1c7c3968a3f06da0264485409b9a6e1f9c537805b14c620f430f809b136226843f78c570ffe1c7c6cd8a668137016c531883d0fce29bc1858a4f013a026c48183b3149634442244a4b80b6298c41e83db17663184689490380b61f9c5378a63107a292c52389030eee26bc52d8a570fdd240e02d8a63107a1fbc62b890314cd292e02d8a63107a292c5b38c9d1a271ddc52d8cbd18ae294c7838a669a1b216440a4d0985ca37f25a8cd99103929ae30f87fe9287041c80549358cba15fc30f894287c70f8c40f49278eee3c1a481c71f0e5a36ea185c30b124e1c7c52b8a5b0e5a1c844818a3f14ce24d463240998132080252bc71f0e5a1c843958a3f14ce2d44529492780b6298c42087ee9077))) (q (ReplayFast.packedGroup 6 0x42852c7530eb20b143c6833ca1471c843968aa29e0b1cb4553405b80b63c12005c05b0015390e02d8e429be3016c6f8401380b6004a008c05b0021005602d80149beb016c6fa4c0180b630025c2c05b17092dde02d8b7696e3016c5b849f780b627da4f7c05b13dd012e02d804a809b016c0264baf80b62eba036c05b00d90eb614883aca143016c1c6838f04de0534036509f8e661e4c84ec4a10e2d426e02d893d00220054009803f0e2d42663c880810e26128462950978da21c843784c3386ca30ca84ac05b0c7218d403650238da6408a849c2a1040142461b28ec4a11f214461f508d905639bc19b500580b640127f8c18307a93b4e15282a3062129ae30f8d0e917b016c03689ef09fa180220ec7ad1fe10ebe41c8a6a867b016c00a88bc8607016c19987191da61c5217fc55b051718245f48601047305dc816419381660412017c33d04161c9436881ef0dea259c4b88bc116e62334470883b0e0a0c7c191802f04720bfc181854903260a2c20e816b111e0eba845c019002e120c03582008c87016c31f864300d9422631a8606a10f1d643a982c504f1254602d8013002200544a85085907e2be26aac83f15b116e66aa85b8a107155c231850aa103006c282827aa0fb016c280806d0c66051c3024bd58e6e2f5282ec7a7106540b60d0902ca08f1b4469750418c2a1ffa742c72b08e612f267dc14d0725330e16e825699231ce42744bf38e723a0a5e9c7791579208639c8e84873b2084165839d156a0a343f7871f0fe62fcc5218ca317a52fce0d581a70b822fcc53b85d30b752fce1aa8349155e0fec55548219042417455d4821873a2ad414687ef0e3e316c2ddc72b15610ec61a48aaa873b0a343f787f3073a41741d88ac107b61ddc55d8821157216ec55f8bb3136226841658793148606ac0ce8abf051a1cac82087eb1562182c2ea857b0d8d16ee16583b115821cac558879310ae15ec52185bb035606745578bf306aa176c53b48218eee1c7c1d88ac107b60a3432e88211366323c6488abf0fca2acc2bf8f030e5a16cc54884870f121c6455e821d0da62aac18a88d499230ec456083db051a1ddc32e88211362268416590410c16183c3c98ab7148630de0d581a30c090e7614687f30fde0e743ae8c9115722f4c2d783390e3e0ec456083db051a412c38a8713208e21746618abf19f62aac747834905c229dc3ec8e0903921544256845318a6118c1cb81a30c12200455b8c37133d33ee38f871507f633ec6295047968e411c7494c91873a1d7414683b115821fbc38f83db0cba417455d904b0e2a1c4c243907d157e1f94559857f192141f61d88ac107b60a3463089b113421ffc712872b0c162adc55886050942068c629505d851a315a1cec28d0fde1fcc38f907d21022ae45e9856520961c5438982c70aa2290c1ce83fb18ca3a4a1cec1a307622b0432e828d15563a3c5a3900d07ea21645568abf143e26dc4b1839d14e6182c82e50818e3e15ec55887270e622aec5488c6515562d1c83fc85d201941f614687f30fde1c7c3e887d5086e2d1c7498aab18ca2f4e62b8aba87632f4c413828d07621fba83ac2e11cb92f4e5e99073155641945a3907520f72aec390828d0fe12f4e5d38bd2a0eb36e45e95073881e103452148c783e621b4463506983921b325e9cabf17a60b2c3cb8a430802103c557893f15552f4e146882910a62f4c207906897a720a4429907317a6290a839c28d081a41a65559053968e1fca5e9cabf17a6414c414885315562d1c4288c3d1571414e67d90458e422aea67dc71f0e2631942508a910e622ac25e9c7ef051b20d45e98ac1051a2afc4228843155e2ae4822840107fe290c47dc68304190a365e98ac1106a41ec146882905961e445d38abb14861c84200907488eb0d143fa428da0f62f4c5608827051a0ec638f872120962aea146c05b17a62b0483d907d15561f9455990530356194c1ed87fb1482272c502907308320fdc1ff8aad14860bb4341868d15722adc834860d0eba1dac5b88abd02be1b4c44b88d51e76259c67d84750de60a3447d83b0a0e72f4c560907b20e641f60d583fd081a2abc52188490d062ae283dc7e515662f4c5608835105a20ac329856120a61ddc8228ab910922abc3cc878b0f22290c6be8abb0d26067c3908ab51b5a2ac483d8d3d20b141ee390907b05c241aa83dc05b0e42113c40789f70aee41ac83cc7390fb541de69e832ea0eb103c839caab168e1fd2837c2d30fad41165e98ac1106a20b4822882aa0d32f4c560883507fa10041ff8a430f2e2e9c2a987d70fa20b8438f906aa0cb10041ff8a4297a720d441b883d107e2afc55c8aaf0b7716ec55d8bd3040f016c83285bb15761c84103865320d220543ae876b16e22af40e3877908a6113417083db1522208c4d9870b12ee2ef441d82310fe941a602d8c010d6a3fa616f8452840f4194103805b16e220340e386cb0f92114a103c05b20ca16ec55d87210da21f945598a4113962054305863118022adc16f858108a641a422581c90d821b0c1ed8a7720ce1f6c3bb8baf059616fc5218ab50a6e199c6d688231b5e2ac44d984910e7224dc647897711aa2a442cb8fe91076029c103506580b616ec55d87210da21f945598a41139628141dc8811101e27dc556850f0af241940e481c1085e110421e8a770fb6) (q (ReplayFast.packedGroup 6 0x461e42287ee969f2d1c5a74a0387a646348db91bf2392471c2099187140618042b08859238210b440a51c787a646348e351c987a6463438f91c9230e280c8e18600a3930f4c8e3cb6b238b181c501c0150022280c24151c38cee46028e0c8590fad46fe15e82cb236e1c7c8bd51bd902a1f9c6f78175148e120a8d2c0b5234946ee5178b44a37312042428019140546de26a85290909469e29487d69def01a403583d49123469c44887e51dee30dc009840907e646ce38f91ac8fef0d143fb51a79dee30dc00991ab1122022416382c32366079400b915502ae019c3f491a6a36b071c03651b38112006c00b847f00d2055c8aa51b184e207928bfc4090816004a448d17f1dee006c233848307a6120429486010e6606ac00982bd08120fcc1388c53112146be85c87f0a3470e1c40a510d870e181a448c73907b6401c886889123452fde5a28b1b146e2fda8d6cf8d0fdd46ae16582c30ea945fe00d848307a601a48bf51a990ba1f5a8d3c7390405468e6be86530e3e1f5c41a86f512ce2fb440f919f9552332457e517fa2fe46360d581a30c0545fe00b81570c0d45f6207840d00253bde8be918d233e468c26c84c709aa022c04684170826005c38f8ef702ae46940b887e50fd20e748d386870cee45fa8d3c0170b7e1b1c8bfd17f2322469c10a83611c72041c19951a780ae3a3454a51a582e6055a8cad191232a2d128d1c08b22fa006c00b847f00d2055c77b51a1968a2d046c28b3ca33f1a34300855b1052467641a887aa3370b9c63d51998db21c0a0dacb3315ca2bdc55d81b51511465e56f857f15b946564218b38a31b45f404580170036120c0348157230f0f4c303517da2fa46348c386770fca464e38f9180a32320dc41e8b36a31b45f477b9187029a006c38f860109f2156c2a7847f0e7246328c7caa91d1a2b028c6c06d0fca1fa48c683f105be1f5c41a918aa31b3e348c2518b9d1e1fc28c3c71f0d1a1e5c8c3518990a21b128c3cca91051461674987f8a2fb006c38f848307a6120403585290e661ce404686070c020e2c33b868d0ac245f40f2820323071f9c8c0d17f1a3e36d459b517f967238b45a2517d84560fc4171917b99521f5a8bcc85f0fad00be5188a6d167a2a9c56a8abf05ca00ba8bbcb330cba2c8263ac81f18ea1bc28bac61f15e945ce3f28482a2e30ce41a083331f3145be03685011be145b63aa876d170a33ee8028cfaa2d7068405b810aa2d3123c2bf84bd123a243a8b3c06900d60f5a8b2c85d20d1458e1a88c4ca2c308243be8702a21f004c8874f5590ba3d528afc5290a5e1b3a8aec2d522b30fe422842b385c20aca2cdc81500d62c34239872b0fce2b04141860b146a27d453885650afa15542a985510a9e1d4c5a1859b123212f48ae87f522b22cfa8aec72b0fea3ce4247835115ae2c9c547915b81f6171a2cdc6d30b0711cc4b48bf111c62efc2c2859b0b0616528acc81506724574554915915fa0d348ad515d869e456e3f38ac0a2b314ac170873508a6395c361857ca2af27bc1e5863d0c62268c1f881530896113c1b181cca2ab3bdc6e68606a2a71e343c78c50a2a335b42ca85811639453e2908464a0a307dc8284cd38af6334a8a6c0490bb604da8a5c2f1112d45263cd8832a28f07ec18849878276261a8a2c6930d2224f28a1c32d0e393d1e1d08a3b1e8e0e0a8a0c0fb0ba2171461f8829081e2eba89fc0fb06c60cd289ec8750de92e6e3cc8b9aa277172c7f95139809a093a89bc219066d44d6206840f002944ce10c8334a2631cdc84e512f8d063efa896c2d5049d44968858693224942763d2909ca25708745ea512981ee0cd2650c7911941449e254803ea24b442c3488010a223443488851238e3a1e4c3ca8012a243040c1fd8336a20b12ac1fd83f92209447e254871ca23b0fc41c7511b843a0d8439a9116a23327dc40a51178606360288ac7350e31444e15e87d6a22306ac2b082cb221f004400a8990a21b15840d582cb0025442e08085c6a2131cd4181510787f6314c1ad83f918a20cca882c01321f1440e3c9879518a144063ec87d1053e0b8a87fc5650fb123164628886a1b71e4486d50fd90a6113287dc35d1bf543e625484ab002200fa87bc17b039543d600a801100260072879c35d183143c64248d66a1df2bc44248b1ea1db211459e50eb8f2e39ba874c4f70ac614a423250e7878e0732214c4bf0852130a872c35d2051438e4d08e24a1c31c541128d36a1bf0ff486d50dd8aa212b286dc853105d4366112840d065d435e02785dd026543560278134a1a73b4c3ea507d8cf641f2868c2d70fa93ce63908cb28f0315fc6e4477f8f021dfa28bc5171e71433e1b18c66a19b1cd47cb50cb880220aa864c83d00ad431e3bc86d91b59106e30f90c710061fcc32e841b0846369c63050c78c3e19744cf89a917da258c3f98c6108421aa2862c5db149e03ec7628deb194a314a2fac6150be9430e3e687bf054d43061e383c500d942fe3028601029a140403650bd93c6366a85dc84d187d42e685c8a7d068a29e285cc35506922b1285bc21d061509f614b827c9b0b1de46c28d529d7f1c5475f8718a16b012c271427384e6004a859c42f104e1b2a858c7a7105542be3e586c8a15b0edc1da806c87870f0c1e0806ca1570fc419750a9953a0d4c5784db38cce36ca853c78d0f1e) (ReplayFast.packedGroup 6 0x119c38f847f090201a429491ad243e1cd46be8de90fde20d47c682e10fae1ddc41b8b0b167a2c9490e8c891a6334c44114de99b96443c3bb8de8a43f19ec38f873b243e3e3421992238f2a0b648d45221868e1fd28d6c6771b9a19ec38f92210e76181c8169209050e46b2910c607205a48241128336a43f1fa48c5521d95d20f9456a5217a38a485c909919310ba478490c521b95ae41b4547521989b213543625217a42a4784300860524263734291854f07a6136439c808b011a400436387e902e20f440368157002e07fc14090c2989317246245215a38a464a909cd9708fe14bc30051c5886232a484487e517062e6c1e9868f0d1a4712844c63719d132a665484d909aa47f4218871f2112214c5c1920d0f32484616c87d6a41b1a3434791e2a41300440ab51fd8cf2214436291e18c5a33a28bdc93d18a20cda844d20310f53f4690187ee995310c4654871f1b2e11fc240873b00d214a4297908916d63f440ab80110f3237a616b917a99531c7c3c88ca9105533ae4018d0f1bd1250e33b856291230b0c15e82a6900f10243468014886322448fe8461100e10c48f089ef128609bc3ac4943a3c2201c21889ef078218f4318852f090a1ce439984db09b246dc8fe845f08c2006c423894307e6477400a87e70ac207fc304838b2419250e904871f242233ac20a801b003210140e787e701be31d41ba8942a42332a488951e1886214bc242880723fa118422f91b724121ce426c871f23c240ac8d683f122ca483e73e87f4a41b430c15391130f6e482e2b18014a3c3201c8fe846108be46dc90484310a5e121426d84d903561c7c8f052098812102c00a868d240f1e5c2b152058e7211fa423c1ab108d33ae6758415034e06ac2e24ceb880a16fc343801319d547fe34491ff175e20a2901d201166e212457d51fd886216948fe52019086211457a51ff8d1216fa8fecce9086147ee0d38c509c7f0d1c71f4b7f803214245bf51f98c6601b28fbcb190afe2c928facac123e7341c55451f1906e47be59f8a8f158247b68b18b0ca3cb022c8f251eb81ce29ea834c85520d147a60d381a30172020a889c2cb222547960468416a3c73ec4501c01523c5201e40388918b4a10c2423c08b03463734304480788620f4c8db8ce90032211c5018609112206ac4f78807002a104c2b091dd85be4702403c2cb057a201c3eb4a03886214bc24284db09b233a48db83d30e3e280c8ee81ab23c347848e18014a3c30af4165808d0356478434e86b30fad478615e82cb0e3e19d43289195030205f43f883390e721f5c09b885f07f239f28eec43119d20f4c00c8b7f908e1822501c019108e1824448c1ab104a209c34691130029211e0bb81a302ad10c650187e5108e30dc21891dd23d1211e5018c370862477434686790fca47847d84431940630dc2188847112234ec5cc87e516fe264404280871f62463638f8d1e96ff211c21890bf04de2dfa5dbcbb7002110c64238891231a1f948ee8891108e463461b91e50fd216841ce91eb082e104c300850718a625446288fb1221e0ccc41b83610862015a8f5d1dd186e47948f4c71f23b5479e6cb860702ae019c84351e5a3ba2244423918d186e2db46298c510fd20e748b888f0a3c738b47b551e1802a28fc7b551dda356211a8c6c3d3231a47748ef8db70c01477e1e991c4a3bb0b2c3a951db88661fba7e9cd311fa531ee5cc8c7b0c0147664c8899b003a263c4c591d512c935865a08ad5167a35845534f4785ce3d1a8ebc83716822c645928b3d161647562bf90c68867465433b910f106e3ec2218c433086112962e084a50b7d47467a28d6ca39f465c56f8d7514f547361738399070531d6097832b026d299e0468410908f22441ed871f140630dc533915502aa1f9463d8601108e0fcc1fb865308ce460433b910f002a31d2423ca0314ce22448aa815518f61f9461b84672366180438f840916d619e400a8fb11ace264c4c788470da61d7c3788875134e2d948bcc7e9148531ee6e68461010d299e50187e514cd2f4e5e98aba94cf30dc63d91cf082e0b2c53391cd057a45e442e87d709aa14a423f80190d721c7c8e851d395ae0d0456051d1986e105c15e915502ae05d468051cfa39a45e463d8c3711220f6c233871f07f2473c3298677221e00540088c759f62263c41b86d30ebe31d28e7ca0322f2473442e90011b2e18026e5cb45164e2c3451b8b3f091e372a8e6cc7b232533ae3438015002233aa252c101094a00fa8e4c4c72391472e3698ae6a2f3280c61b8c7b08260b2c15e8a67011a45e433a82c723961c7c7c687f10fd20e748c2834d0e722bb46538af6a3971ccc8e4871ca2f346fc8bc4a67811a299a8e4c45f0959471e05b8106a21b2d043bc8b3c98f7280c44883db08ce1c7c8aa8139034644343468827104a19e48df9113002a00444a88fb1131e1d7c36986f112ce2f7c3f4839d003e31ea8dfc4d50a5215f2886ca0322aa22443008dcd0a46156c230808d08fe021c140814b00da1fa441487cd0e72214c0ff83d1054d280e50183d3237e46748868814a37f280c8df91c707a646348e5871f2392470c887801500223ec47cc8481106e1fc439c83470679472e8e383d3231a0fc47c6871f2392470c00a80111ace120439c87f106a60cf28e4c3d30c01471e1e9918d0e3e0fdc5b58d671f62))))) (q (q (q (ReplayFast.packedGroup 6 0xed403685290fae1ddc7378813045e1ce46e5883713e228c459e8b2516162afc5a090c71b26123c2c5858912f6219448e887f097e458c0224d2590f620d401792130c024864291917323292dae10982cc94572a8c3bc8aa4930b0e341da918489ab0854197824b03c900be00e8547086249140a984d5130a00bc34688351bbe004a26ac7391b2e2dac009879904e2084c16b82cc805f151c9228153003a11fc22384310e3e1cec26c84d5130a1a340178b9b002500be8fe9245029a0ddc233920d0f3209c41c6839718f60f6416982cd043e00bc515923c98f71e644299210930b10c4844401d8a8e111c218871f18f63b8480f80af131202148e4801d13221fc441a8433107e20541dc8998803b151c2188c7b1dc2407c22389890c0e05340438085007200ec05786530e3e1a2433c801d241a212c40a87e5211a0e5c1dc84811336037c4cb8d25039e13644c251c9807600f419c8341066a265a8e1c6010a4645ca23fc73309021f942a387332426365c057871f088e1cd4240901f08624724912847f00d6080c8e1926aa47b2af470c8ad2a44b26240428959069e1fc43f28432a3931ccc6cb901f0e3e48f46108b6b0f221a2442591c9244a4832936c55d0ac21c72935d1b10442004a934cd25132d499e42e8e60930b04bc4c2526584ee0e52223c7e9088d498e3af8af8888f33a422384d9090148f633c8b82a307187c58b444789021ccc38f8447247a460a515ca2b16b2351a73ac013236239d415d87d6a47b10c42a383d30e3e1f9c80f844724c62dac91e801304e20e341d98fd0a4c726547168992888f120c03585470fce46dc240843107a6407c233871f0e72462493184471afa079c0fe81e1071a0e5c1d98f8d233e1bd44b3887517da269c3008653103649943bc8d471679499657c8cc91549111e38f854708620f4c3f3901f090612048db918924c601a49328f6910ba0ecc0e49219071a037433b8311088e46a416287a8a4cb46248d9519f9f1a467a931d007132a347c4c851b1a362004a8c4c679231145be3c5916ea4c33c0c5904699811a1a6292fc225065d49768de91551b9a022c8d2525b962a487e90f8b3ca4b303dc62852578cea1802760c0e71d8149562bf8f16823f0cbc08f8336a3b3004c00891d8a4a724f46288334a0372cfc58d8b0d164e3bf42cc901b1265494605b803a9df73bec575524f95d22b8c30f8adc9dfb3bf458d4bad8a0e2eb2134c269249b0b44153400d807600f4006524b95c6197456f524995820d3457e513986c2004410c828705aa03cc89c52478a0e19dc30052458c0a181c3468dcca48706440a152419666322458242af964235d45444263870a0e0c1578262a47f051c036523d8d1e10c45c1523b8022052c91cd1df00d948de3c5882e9cb305d472c5235958e34745684f11958e3c445685233843e0cda918c8431f6148be24786d9245b0bb46e4522b963e187c58752298896113c1b68e12918b23140f952279a52489673989fea39f473c56140b3816600ea90fc61f1665485e3a982c50eb148561a0835114f1479e19c8450a3c32774099836d039d477e3d182690ea9476e0a88082a2f745ec10c832f066e0d948e3508990661ac43004dd18afe3cea358c55b1b99151e35890890a8e1f9424183d300d2180430380af0ea6429c5194ca995b20f8456146b1a3761ac4654871f1ba202bc6cb84d9230247160e08f689ba332a42a3871f1ba21e3c3d990a70f1a004c8878fb112a2477c8f388370fd21ce475991db243137463588ca90a8e1c7c3a9850107a6365c90285a10fd213548e28dd1232a3aca8e2ca9515d22ab457591b5869e2f0a8a9c3a10709374642e8f691e9a46d243bc2730ea91ac68dd85470d62481439c806900d6148c90986071466005c84346b19952151c218887709aa1ccc35880af07a61fa47c6871f23091aee0a381511ba201b2358cf8d0d761ddc3c790a70f1a39bc8a9910f067a35c46b383370d623e6235dcf8d0ea61d54283850107a609cc3f485ab07a240fc04282b904d21f5c036885f0296181435d8184a37b180470b860690ef365c43b873aa3771694674503f80220cf46f4ce8d14853746775808296e7374481f45b186620cbc01d821f18a1151e218871f0b6242245b98de909b2135439c87e509060f4c0348607205a06942a388570d9e20548de87e7087a41ae198906a9def0f9456445478b6242245b98de909b21ccc8e28739098e10c438f85470fce41aa2a3d0890fca0f4c303848300d228cc00b81a5205a170c34e808d0a8d385e0d291a49bd316c43f2848096e718043f283d28b63471421884670e3e485c90a91e10cea37a426c84d50e661ce470b85b1243e1fba2d8cd7d15d62c9c5a291bb146e2cfc5548ad705da259c10583471e762f045b985b10e09385e33b867b23c2119c70b8ef7243f20d47c686cf039220dc553890392062a3277bd1e10cf619dc77b847d235a21747b481c700da3d3473787f106720cd48169154a35b1fc43f48e929def478433d86771b9a120c303806b00d228cc81691a52412005c0fe8ef710ba0b643eb8e6f235a0cd277bcef70fe20ce41888e92a35b0ce43fc4e179552443c70b88351f1a1b3c8c7c1c912062a3a70bd1bb10ea269c5a28b43231e467c6a3835b10ba0b6470b4de9a38a485c90a86750cee19ec8f086530862) (q (ReplayFast.packedGroup 6 0xeac1bc4979852a25e294ac7e716794a4e1ad832e886314c4218529190ba4a3e0e48cd2a51b176c945c19902e2072a944c57b0b9e1b12943c62d20014a161f8838ca50707bc8115281893600fa93fd107066149f61a9835514e949ee572877915cd49e62768744a4ef03cc01d52758b8e133c2e0527382ee1822938cab106822b1a937cab306822b228fac71f23e949ae8ca88371fd619d44ca814b0c0913064388931098149361d082e7070149161a7835714ed130625f84c10a2a15a23d9caa715d22cf43d98ad5243a25f41a3820b10163a226ffc3db1bfd48f654a8347158548966838abea4470ed414c838ca43342543025213829a0f62908caff0c3e2c12906c8450fed482e3cc82d905994816346820ca3fb2c2c2478b24a3f31e5c3eb51d5872a0b340a98012a37f325c40e4b5782aa2d5c5cc51b78c0a18040a684fd00d946be0aa8b991ee60e3c30490951fd6060c2928650a33b3dcc8ce51a79fd613728cec00b071d137636584dd0d912d865b08086a30734ec4ca502f8afe237a7f5c62f23f13ee62e891649ea346ac5c04f3f88d2171a5c0c78f17013cbe00a8c511fd527861f989e087530ea47974f0d8ef236ba6b0c50300293506035902e96af18242929005071e0e4c161827a92cb2c348b18a8e9063458c54647b3906e35822a3c5d109b7072440944d9932e259471f8958890b00540a98608803b00742d2801d0a5e10c439984848863151c2188b8323aa0f4c00e852f0906151c26c8609003218f43d98157033202240458631205a27bc00d843110622d5c5be87b7052e136a418d1b70e3e1ea48ee8dcb0fdd1ece8ea83d3003a14bc241854709b218240a989ef078218c424291b71e7e10c438f87390f661f9c1c682931a7a372c8c247b38f663c341c644d9a3aa007429784830032121426c91b707a6151c81586090c663d44418815703323502418c431003a14bc8ea84830a8e40ac79f8f5107a618240a98fb910a220c400a4f51803a14bc8ea84830a8e40ac31983d30c12006424284d9236e3d440ab8199233a1b327a8c01d0a5e47542a3902b0c6601b4218871f236642b416f885d1a7b34f422546b38d6608a26accd591df51afe31986c10d7e3d4403650a58d86113a4a1c573128541be3688c889f731e5c41787cb0ac53c36133920a9da300fc01d85c48b73364c24785b89cef27dc2278fb908951ace1608ed08a8f007435986310c7a27bc8ea854708be14bc218906f1e1a469c169887b1b9639dc26c84849cef21644fb844f089639dc09285c29e1b41bc00e86b30c6227bc297843110f620d46e589f705be113c2408f0ca0df0074359863113de151c346868f109646fc00a879920dd1ace35985470e3e464c34790a50fdd1ace33c801d0a5e18cc03686b50d66151c8c184310e3e0b4c3f78d3f1f19136e84380670e3e286c3c487e7089e121406f8dcb09b2136c39c812f04520cdc8d751d58b4a00722a3c01d0862151c2978483238717ec7b99094a37309ac1ca51a78d0e1a2c00a51838cee19ec00a5173a3062cd2857c1c9151d092e1c682b90895007600e84610496180273ac2e106c21122409d0af0d8d10ce1ba8330849700742308019049610cc30380af13ae20543f287e7237220d438f88590e724612219c87b0496007423080190862181c0578a3313ae42940b8919508663e32223c347159110ce42e8677089e0b6400a424b803a117c23084310c0e02bc0a683b704961f948db887b106a20541e083b900da11dc4098dcb08661cd422344339b9635f4219873a9b97372c41f883d15e9372e59c884915f910ce41a86530cee19d400a82d70fae1ddc2198dada10a20fc5768aef15e2475457b48138d1a2e6c00a444790ae204a219cb0d167e2c9c77e8dac8497007423083b70c0e0534057843110f620d485291951f1a10cc16c824b244614a435c90ad089d092e85291950cea10cc7c682d9106a194c233871f049646dc3eb8777088e11dc8eb8dca888f10cc41a8f8d05b2111c21890ad0719092e85284331f1a0b6441a843108f211ec39d806d215a39d4125844aa14b1a3433c8015240646fc63d4e759f1a10cc8568e7498df31bc7bd508981ce292a768c2bb054d39d6133924c9b2f0b0438e441f883e29f2692c2190599294e2bf8d1c9027204c3ca87d705761c724c8cb4d130b0d141a38a969027005417184818aa615843eb444784ce0b148d3806c876f02bc5d692170029080e16a8b6a803b080c00e854708620edc22390bf23860ed40178f8c888f10c42a3801d04060edc23f852307a61f948568f8d0cf2480a1dbc8351c3a20541db8b99132a20dc0178990876f3874529901f015e26540428843086619e44c942038a8e00742408203240a148c23f4203890210c42a3801d0406111c38f847f0a4611fc2ff839504de01b41db9184890300742a3844708621c7c70e8481240a148c80f898923921fc2240c01d0a8e111c218871f0902148c8504481a03e02bc8528ed1131111fe30383890eb1080e3008523240a111c00e8547217e09bc218871f130900be3c58832803b151c223801d10f620d46928ee1015e00bc40a83c107721f9424091b70e72080c73a808d0ac20b8c3eb402f8a8e34947708607029a02bc329887b106a11fc017801d03a6111c21884670e3e46547c686770cea004c13882d9071a) (ReplayFast.packedGroup 6 0x20548e3843d085e41aa1d5c773079620520e5c2670fce0a0c43d883f106a2bdc36881cb07561cec26a8813102a0f3c0ba800a90271f0495e8b7089ab1f9c5578b99254e2dc445e8605102a26641c4838709aa0f0679c8ac487571c7c134c7391d261fd20e5c7e7155e2bdc57788350e3e019c3b98815078218143008d55205a0b9c13490850ef2072c57684690b8e2bc42bf8f171b25072e2bd84dd0d8a06642ed81ca84d31dcc40a83c100ce181481682971a760eac6908755095e1ed43c785c70d961b1490481bf0bc1099e141887b106e20d48ca8f8d167a2c641338ae904d2204c4c98739161620c482391670af2499c3658547038210bc0268a8d1aa20d9c2bc82e10e3e007429a91a909f213f4737824f03ee2654505906d15a9411e23986d10e3e01b486081c7157e1b2c17391630aca45a45468547164920c639c8b0b05c22cf438f92b1151a20c40e3806d0af2499c73b8e8785c20d9c2258d011aa3149c92b4d018af2007429a91a9222613e43d4483185c23402409c26910f620dc7c69195050620d494c8d3b1aa201b439d81c7257a204c3e087b5106205d430248319f1a0b848ca8835256217843a9926b20fa4ae2134c87b106e099c5748b3d0da22c647c69195050620d438f806b04d2264c39c8b0b08e620c48608abf05ce458c5468547164a3984645c56522d120c65858b4105be2cf4958804d151a458c55f92ad25aa20c4102875d1aa6322c823483185be01ac95581fb25aa224420b82a7042a0a02134c06b167a1dbc6a8873b161609a455f8831052e3a1c0e092cd0d953a1e69d876f25722654853875490630b7c95888309aa3137494d81c10f1a1e3c7d8426790f620dc59e8f8d232a0a0c41a8b9913261ce41708b0b04ce35442bc92670d96495c0e091b70a4e13e44ca91a91f6209c4165838d0a8e0ecc73b8a8c9aa34a9c036426790f63e3441b919513261ce458582e105062e6459e86d1106a0ed49588d5116824434133875d0f82411c933896724ae25fc93c426797320b841da8d51151a099c73bd163157d35460338b8503ea460a4c9c87b106e3e348ca8283106a1c7c39d8aa709ba240e0e48902850721ec41e88350e3e0a0c4c9863b13de18f431887730fce372c55c82df090234fc39c8e770afa06ac8898c9a9a7f341c5504c9b802a3daa4c9c2830bf2194c305887b106e20d438f91951f1a2cf458c86750c6619dc33d862f1fd61ad416f8b251f6235cc58587390b061afc3d983f91a7d1afe5c2878f1d0d160e85683f3089d0a0e305887b107a20d438f92d10d7e1cec64d863b13de18c414182dd0fce372c5998b13160a27945308a25157227dc3689163150e0db42258453033a264c59a87790b0625d464487011e722c7c243915b159d264e31d89f713de0b743b98631258e07d45bf90a71325326e35f873b25a2182c43d8837106a1c7c8ca8f8d13e228c45368b3d16162c643178feb05c21b4423982831aa22d048868c9b21822afc8b18a8d0b0625d46448f39164a271456a4c9b96164ac40268a8d22c62afc1b381fb25aa0c4410280bb1936354a6a8cb0b05c23fac3198ae9167a182c5c28d51157e0b9c8b18a8d25620a5c9698b250afe4742969c5d122ca4b363da87549aa318cc5c282e11fd618bc95590c1256a2dfc0fa92b313291afe43d883d0e3e1ce4969873925a221ec41b88350e3e46547c6862f1fd60b7c35f87b3259a176c3608a8d10c62afc8608d508d7f18bc2bd8739106e20d438f929b0f1a1e3c7d881c119a61b34546920f07f61afc43190c105194b4643d883d106e20d4968873b25b227bc31882dd0fce372c5998ab922ae3ce456752d98e7620d48ca8f8d167a2c2c319862f1fd60b8485692b1009a2a348b18abf25560d9c0fd92d507e20fcc188822d25af005c06e52d586ce07ec12752d190f620f438f873925a24b4e31887e71542341c55c52d18e7221ec41b871f154e46547c692cd259f176c48152cd8af61ce4553871f22ca240a965ccbd160d4b263b5885725320f0c40a4f13960a2ae496284731e254b1e31889ef0c761dac9634f1392d2252c78986f4801b0d845e58a0b00194b1e8ee8d210af94b1657182e715714b0e580865d16094b0694c92aaa53b24b494e43c585ba0f12955c2e106ce2174860844aa53315e494c43c586ce0f1442e844a9e631dbc955492d8ed23cc243fd0c12561099e5cc806b077607ec153826b04ce4b02022c87f125a011421452c18c0a18040a98d61257f021c28652bd9fd64aee36581710c094ae669092b780261e3c43b52b590ba31f20fac1f504da0a9a134c1fb05ba019c035836710ba430495692b104d20c445db80dca567070436190a723514ac61b681c908a54abe28489e298572b946158af6a55b21740e08c7ca08f2cf458590471631401e280900699f733ec03652ab87760b7413792a983f60a9a953c14d0c094a964f782df22ad4a8e0a98f73243142fe84a90bea14342b485052a18eda14042bb847d0c6a14d294fc093012a10aa19ec01106794a7676e8eb8a5331db400e92988f0b0d6c24f849b220e282c2d8420984121e1441d529b8af621748d3876f1e99469e03681c7234d4a663b685010c5e14d27adc9a112d21d9c7ad9096a52f00dc01a870487571dac31888570af6205426e86c502f6176c3028601033214044fb81ca86f3))) (q (ReplayFast.packedGroup 6 0x2c6c2398b3f0da22c9c80d8a53128225a45df82fd0fe90a0e0e5828304d31c7c134918086e70fe47628a8e84d3072c1348739161a2d140fa8653167e1c7c33a86770cf62c9c8878373163646cc42e87f506721fa456091d31ea642bc8ae4373a0861fba134c1cb03ea2aa413491930e3e19dc33d885d221e0b643fa8357068e2a3c56b81c907f2479a134c1cb233d07d60e58b3f0da21c7c2dc81f50fca1f9c58d8ac104d22ce41b9873905c22c3423983c115d60b9c1e286010c0a11a48b18a8f06da13744fb83cd101e148481691c10b8e1ddc5938efd0fde1b0424786a31b5d137642c881508a6070c5b843c58fce2b0457582e7161a0b843f28b1b10b2182c4f78811101a458c2cd8a8f23ba0db465d8453222606f48878baf0ab6338c36043c18fce2b0442c83b90782455c3e04373839607d4141c7e723e909a60e581f50b721f9c5608859167e1c7c318837313ee15e43658d0703922aa4547873923d907d638f918103ea072c2dc862d0fd22b047a98283151d07d638f918103ea072c58d83c515d62d142dc8b3f0da21c7c26e8739161a11cc1348ac105ce204c2a38b271916499a409cac1151e47c46434269839616e41e281f509ba217438f87f504d243042bc86cb03920704217921b0c0233bc87284f9127909a62dc836705c21ce442e81cb255a4ad4958844b038e2a3c1a48ad707f2443c2b99267248e3a1c134806c89bb217426e41f583962c6c1e28aeb167e1b4438f860b03ea2b041738d0715521ce4586847322c62a3c3609181167e27143e0cf3915ad1b0658d8b271dfa47420fac71f03ea4602252ced7229621820fac1cb16360f142dc8b3f0da21c7c42e86330c5e3fac86082df0f821ce4956836718fa07ec9588b0d0d820c440268473017603740fa921b17ee005c89c84a51df91f062dc8feb05be18bc860885d0f810f160e585b910f6465441a8b3f0e3e0f1456088130e720b8458687f522c60ce48e98a8f07e23e8a1e2c1cb0b720f1443d9195106a1c7c1d988bd05c20d9c9588831089522f60e588350b72137638f873b1552463c26e43c590f6465441a81cb0b722cfc3178feb215a0b7c1e28ac110261ce4958896490271c7c8f943c5839616e443d91950c5e3fac16f90ad106a1c7c40983c5256220c61f8921a902716e43e0c1cb155223c419c8357215e114a3d9c76d200d16e60e5871f2366136e3f392490fe9135642b8372887b09ac0fc90c2887732f458644318aa614d21e7c1ab1dd10f0640a92a716e10dce31888150f820dcc5b843ab85860e3a1b9c63125750ab6173889684d318042ad91a91da646943024267817635a20facfeb05c218cc5c281f525824ad496a8b7f256600f20e5c1cb0fca072c43d8837106a1c7c8ca8f8d167a099c39d8b0b04d20ab432986750cee19ec5928fb106e62d048868d930b72083c07089b5050e1fd4411831715a90dce33d86771f622c2c170862d25321e3c8609057157e458c54685d706da1b3c22887c123550ab643d8f8d106e465441a81cb04ce2c2c3168b3d0fd22afc8b18a8d0507175c26d426990f620dc7c68835232a072c133873b05c24ac45468b0b167a1fa473b42678c5a1c7c39c857b0baa2a9c48186ce839721ec41e88350e3e0a0c0e5865304ce09a46e58b3316261f9c368828d052e2cd43bc8373072e0ee44078ae31a0e2a8439c82e1160a12048b18a8706da0ab41ed83e508a22b3c0cf8ec50d390ab658284730da24b146838ae3144a279441189b313621c2c4bb88f31e261bd441d8f39070223240f582ad04210dce14b8b35102a1d743e18fab15421ce45828d2f087a259c2768bed0c0e208c1ed9228852f1dac69083ab102a181c057847f242e0f34904426984ce072c329828310f620d438f87e70cea19dc33d8269051a0a5c1e089f7101e15e400e853509fa0dcc39d91d905c2444c3eb8e6f19de0f3c0e492150fe90f3e1708f5508a20db42f043738cea15e400e853509fa378433d86770ca61c7c39c83cf06e6341c54d43739eaa176c2bc801d0a6a13f438f84310fae34042288e6f20ee0dca218c39705b210b421d801100263b9c87a925324d10f3e35b81c921690f0643d88350506099c134871f102a1f0c79e8b7086e71ce42ed8372852f4a643b5911884d3072c33d86770cea099c3f38653050621ec41f871f15ee359c14b82691b590a5e3f3883f155e20d438f876b25921e3c40a91ab0eaa0a5c6cd90770781099e0e5865310f620dc41a871f232a3e3459e8b190cea19dc33d86d1164a3ec42bf82d904ce44348eb8daf0e7215ec2438aa709aa0f3c40987b3244a0d6c86084510d6e0724025843109c5204e1d9922489ab20dc1fc83f30f650f3e38f8d3c84cf21ec7c681cb232a19dc41b867b1f620b6458c8675164a15fc59e86d10ca60a0c41a92990f1e415c2c18ae904ce1cec585848f1b920b9c14690c12569099e41b871f0e723da49678aa683970a0c43d883d106a1c7c13381cb1b962ccc58987e70da20a34302860109da0eac59a8779079e2c14234843d0eba20541dc83cd258a40b42e38b1f24aa490221ecd2f0e8a25fc4b343cf8e3e1ce469f43ab8ed6140488c41cb84ce0a0c43d88350396181430083ab079e204c2348815077227dc1e6902d0af2171c93343cf875618143f3871f0e7215ec26e91a70d8a07240e087710b9e) (q (ReplayFast.packedGroup 6 0x81a49ac839126916c61ad85b084970fcc125506790ba419a6fbc6911bed01f6390807c887b1a3421e42098e4a08228aec63d254d456e2d3925c883720dc20d51578db24582862c35f218929ce41c8a72a077183481d428b8d120a2a831c85d20c5426639990988d7f019c35f429790b20a5a82bc68520ad454e16d92d4a2971dcc8ee514185ce454a718c5c91c612dfe5bf8d3a900f06ac403511186c2457276ac5d11da9420633f91409c8708947214d5986ee35627dac6791f7d2d3e17a8b4e93b3023484045118a223ed2413c8272221118623089d880b70a9402d513986da3b3a32fc65f035f06bc354512d8cba387a88cc40f12a141ce5d390731751430e0528262a16b35f44a542af855e2b42859c7db1cae15f26a6c58b1a99418612c825505ae08b26a5ca67106505ce2bf86d102e50d0e17683431a953f76243856509c13c5e3cc895082e73c5c0b94f878022005481990af00d214947ee41738afe1b4444a887508e61c8c83791690de21ddc83040dd8eee26ba05ac0b502e603727b5c6d108e63cba7a9c2ed1f0d3d06299852b0fb53cfe00c90af0c113cbe7a285949e233c0c54e4ef79e2e32226e8c083010e02144da4cdb88e62c325fbc2ed15892d66488890e93c7077c01e49999e822a722d8d1070b61231e46385c092af2d6451148c99dee2b72463c5bf08d208e243fcb090ef22c323d5cb170ef22c6a075c0eb10f620d440881ca89ab2b8c4248ad881d7072c43d883501d613543d588351e7e2fdc5d38ba91092103c89a8f6a8f57072c43d80eb10fe20d466d87ab174e2ea42008f9890ff03ac38f87e716921fd23d5c71f0fce32cc14644d589aa1eaa179cb2510862c7a134cad510862b3a075c1cb10f609a4075871f05e621fc4228843106a231c5509221159d231e4638ac5251e483a463d20f251e26143fa487f95aa488455342f3839621ec13480eb0e7509a641a8957108a2fda075c2691afa072c43d883511920bcc35287b501d62d044218b348f6b2ba44218ae28d4b2ccc4218b3c81d720d4179920305c2336c38f80eb15aa20a43cb8fb1200e1fd419c834908a206f454640eb8e7220d4179822f0e3e210c4f28a2514c22c7c5828acf0ebe0bb407585890b1620a43bb8c8912ea25a44c08bbd0e8e3ce412e8261118d0bce31682f313c620a43cc87b51e5d0bce3168cdb10521ed43cb8f2e84d335f439c81cb10f620d4464871f05e609a456f8ae515d2465c4cc8adb108a259c2478bf71782323444b8ac318d20c7446f42f39afa1ce441a88c90e3e2c5c59d8b4116462c242bf8845091e11cc5fb87fd15a625044ba88df18d20c643fa42699afa1ce40e5887b106a232438f85e705e62c9459e89f114da255c58c8ad51ea62c2c239857f05da259c49991690dea16542cc8f3b11c60a3c352816d04d10bce6be8739039621ec41a88c90e3e210c4228bf71ba20bcc58f8b05162621fc5674dd1962a2c84583887f15a12fde66b8f3f170648145ecc40f1acd0bce43d88451afa1ce40e5883511921c7c1798af1158a2bb4577887f8ebe11cc1768dd085e735f439c81cb10f620d4464871f10fe39ec5648acb158e34bc179847312de182c48e92670aca3c4243fc87b106a072c464873917b20b8438f82ed17ee1fd479c8349156a21fc5414bf790f620d40e588c90e722f64170871f216615fc4c6920512ea2fda859c7f5069249bc43f8a8097b315e43178e6081d7123c3af898d1e7625044ba846b11be2f640758c688473180411c8608a073187c81c50af8ab61432853c0cd010541de57c834515a5299e0458a66a0db0d5453b506b90aa335a82bc8551fe9411e36c82ac85ff157c17f4dbf816e36fc30485250c0921de43b923b0109410e0ce81a70269406e1b381f70621401e1ff84011f613e6e16d84489ea72ba458c8b2515aa15fc17688969ea314cc3004f3f881a2e0a79ec40b235e020a615cb15243e30aa797c6050d9606660cc817124113c4e29286089a4310245cd448d9ea22e140a6848c887b141c690927316d90dce283837287770eec21e4ee98ed646aa743c84b102134865c28d209cef1e6441544d58cf2214c26a863113ee3efc5c18579216536b61ff8b9a97ef214c38f8b83105210045fb4d5d8f3231426a8c3db105d34fe4298d3d8f323e6a671c34f13f523263448ce3119115063b185409a0300642864ceba2e62d023d5c6310f55338e3609275240a2e0c3cc91fa99172b9456f8adb232e34725fbc7770f3235c40098011002a43d4837898a93c7022c0468797082220ba4dad209002a35723d5d20510522e0c3d58799102a1f9c6f78601186e358428648c98d121b049028b830f3223247974957a40a255a4cccae715b62b743af8d2e93271e644b2c40d1055255e4148b830f32103c7d848c98d12069c0d188c90c11240e675924f22e61d7c1cd8aef14d62bd2464d2751e7d22f60e386ca90630db4228481390a63e6a408c78b10510ede28483b68f830ffc90546c18d1220a2351c0f5007518ae556835114f516e63f085968b372bdc1a68aba8a8f13e427e84b08783176c1b580d5038a38e21b9c9e3217d0a0e109912c84d301644ab862a83eb0d3453b41cb8e3e072c59f81f50ca609a41418739161a16e43f287e715820f04343868b221e1fd48b1833906e6474a1e2c3b907e648a41c743c1961a) (ReplayFast.packedGroup 6 0x478e3028e0f034620a43cb8f86a39b214c8f94e7f802639fa8d6c799081220ca8bfc7e50cf21a3c3468fdb14361f9433c8fdb2217480c41a8d3c9fb709b47394fa798ae35c2739cc572595377662b8b3c943748c464d46c196921fca2f1c2dd04b20a8c3ea4373802609c48bf838c84db09b42f18c5f087a21443448373106a1e6c3608639212a18d45c2857d0eaa0a4c43bc87b0fa91b0621e914916fe1e6c30086051ce614040d187bf10ee34a21b9c79b0d1249d41b98b9f1a51178e13686890f2238542f1808923861cd46ee45e384da178c3c88fa70c6a1b044298a1b17071a2404684ab1a96442c7894a1b9c2a314c344871d09524b3c2cf85c08bc709b43c8868924ea4a8c5cf8d290956171c2df85cd05d63f6a29ac151207909b65c1826d0c5a19e46028b6d1a7645240d184ad18a6368a136cb830f3614d42f1914910522dfc21e84ad1b461c4c62982c70e6a1efc0d1840f0eaa486413682268bc72e0c3cd85350d1a1a3c38789f31b2e36942f1879b143614242568da318a60b0477287bf0ea9286e94e8a1b05863b92729d0b90fe52e0e3c88b83105220d44298e530fd23a527fec8331a964952729cb831ca6470c29a8ffd2359470e04592cc9ffb20cc7fe840d043a426c2ab8716a35b2e0c4198e530a6a18240d18c651ffb1f342084fa79ca62e0c1198e738c02489473942a785b6112412082a69ce718140d192549ca71c7c5c187910e6a20a441a88532359377604581a3081e40f4304801b08c63e9a5c1c7e50f2219e4347868d1706426c3e692d11bb9178e959804f00324a9c3898715237a181c22f82250b5a055c8b587e906de178c0b8812c9bbb2d943f74d9790a63f325c1c7350fca1a3434786791706326c7d888430fd240fa5c1c6790fca21ec5b2c8351f9a480a403c01d22aa3e040ab47cd8f4e3ff23e5c9a111e61f2c5b28f4715b11f2e57491cd15f514d629a879b091a1c3c1b99149081634a2387c68d0d1e34a229ac7910a6a37745c1882907ee20d439a871f235918de92980148a6b377438f868d0d1e19e429a863723c610248e145358d1e1a3473987910a6a34a43f28ddf010a214c0aa901f075614343f48e208a6b37743c88807258230843e687bf0f9614d42ff84631b2e0e5229ac01d08ca181c29a870f029a394c0364ddd9bba4a8c3c88829106620d442987e925a70e745a787f28533021c0aa86090a9e155c38b822705ba1f541528298a54749d418989c1080e1e949518d9c8e8706f43a14ddd8d1a1a3c33c87911bba426c429884b104a1fa47e082bf072a0e340a691b31c4215f43ea52d18e561cb454c4e7f9cfe3ec2967c2390a1a40f4034902ca5671a3434792b29bbb377484d52cd9066068c81e860908c61c4a6a5c7a51a954b2620690b09e2740cc6b08f13257d4b1e2068832a5831a343478014a57b004400a8038a3d72b7c8f58ac29de7299c2088c531de54aee3ae9112a5731a3462e479f8f3e3ff2959c4ad24754ab61818dfaa54f4894231923a883f107c577529d8f3e1d6a939c40b24e54a6e3c8909a9ce7006c00984ad0f4e39ca94cc409216149e63d38085093a1c4a93ac40920b9398e3d284a70e2527be4f78e62a4e702248c9526b99e6004a6cccd99103549a6149827aa4cb2bec1f08ad4a4bb15742b08712a327464c1ca42bf857e0aec38a4cfb83f233ea699cb1b1a662c9a92bc26f0ede1d526c6c1551b1a2e62710c0691c413c4e2ad85571ac936367898d8ca4ab48ec6298baf0e2946760a9919ca4a7129c5af5247802a004c6c35241811a022c6b08600a4771c647378712a44b156c2ab871290ff21fc58352138aae13828ead1d5071a0e5414e921285330a648124ea785ca3a9a20fcaf1083e2b12910c81f192a200290dc2e305260a741c6520b854608028fac29923660e4a242c48502a646bc9328082890b02240458484a3e70fdc4164f4585b20fe47a251f185921d6a3d5c7ab162929a64f68a2d14d222126c3c03f0076171a5c0c3f317010cfe19f8d86a3db0b5c8f3c21904ad30ae6158b3ca3b32cf436891d887570eac1c951e18ebe2af28eec10318a133ae40188010ebe33aa8ecc723177d475e1009060a3a30b04163838ca07b182481e8604a053100c8144fd39fa6356a372c0c50dc9471e2df84690c0146ce15283d8a2db00ec01e83329e8b1144225817b039934567a28d149ccb39944bc47b384ee46cc8b6878d0026054c1c987b3200946ce3c7827522d9469e2bb84e4a33f48147d84d9d927a31446ce8f98a3273dcc13d518f8d1e102c41641b183621aa279ec40b02a64994044868f090a3cf28c1c4090816359a242c50909093aa61768ea8a2eb0e6c8ba87fe9dd33ba45cd434b95fa0d2c5474d099b0634228b8cae71ffe25426f3c7d91bce1f4a7ffc3ff1ffd34ce6998a8ea2d32a3c6ba8ad69d57004400a8eaaa2c303844a08ee29317004400a801313153aae009899a9c0b176c2bd8e0498e715dc63940c7818e165a444c8391d551c962c0888880571c9401550c9809245a2837cc5122c1081e42d82069eb720dc7ad500f8d42432275ac72320dd17d62c085f4877b0ef48074c5f8f361b047728c5f10521a4c629871d1a520b0c3ad91ab0a4e420a755ceb51d55222601188888def20e494e402b8dee00aa8b4c5d923c10f1616a83c4a2c324f48b842078fce)))) (q (q (ReplayFast.packedGroup 6 0x2dc136887b081e09364da87f31d2a06d40ffcc570b3506d610e909c82a309b42ec81090c6a18e410180db016e21ec0a88ecd036a26d42078833105a1e443dc89ff244d06d62b884eb09c20124250922682a309b42ec81090c6a18e410180db016e21ec0a887910f2e489c4da81ff009213ac3dc882d1c9606742d489dc82a309b410180db016e21ec0a891c3244e07fc0da81a304834afc30441b5816e20ca0a8c4111065042610187e507a2036c05b826d10f6180430281091e4616b42e58d2b059a06d43cb8f8702a2068c416833706621eb43dd8375042a09044e48b60836b0b3405b860504da21ec101860102123c8c2d685cb1a5604e43f280db10660f6c207839d2132358412692090ae213e42ab806d09ca012c16e87d50eba1f2c4838c570369093603480671f0214342b885570faa139412682e3048e0cca166c26d016e181443d82030c02394c084c5d90b5a042406b91a5205a068c2e0882d10661ee43c89030840702dc8e680b7059a425492982031ca50b3606d80b70fca18043028b9902a6358416b90af0ab601ac7108013059a09ec7b642d7816e080c4e08e52840702dc136887b01b61764101909524a61b02169c40b10650b3600a8e7e840718043028b9902a6358408480130a1a00fc95e8577142504262b8921281b702dc136808d01121e6473380db0c7204249638203003236fc81e91a504cb394c08fc1cf0bb2047a101c26d10f61e6406d8089016e0424819863902ae4afc38992c71cce489c72981ff8bb23d82084c0b72359036e05b8e670f320224046826d10f61f94300860510660af42068409213246942d685d906e2489c16b8ef302ae137c00c89e70fa902de3f480b70b4a042205bc68d0d1e036c008879910261a3434780db002209b408491550296080c05b8ee1237a1e647c185a104ca07fc729426593ba04c486484c906720dbc7938213a1461fc2084c7e90d1a1a3c06d80110f32204c346868f01b60044109909505a600642fd87990d1209b42cf85a901720994084840d059a21ec6f084e700960864688917a859b0894040426581b6084c2fd85a90172167c346868f00220064344826d01e6099443d8de125c109966d28e9084271a3434780db00221e64409868d01b61a3c008820304da3f6c3cc8019002e1a24109840d03fe34ac05986070b5a14342d1806b0aee21ec6f0827f09ca349402541ff881a07fa109c0db04da3f6c729420380321f941368155203e10241c7850d0aee149c63d8e2081b71fa4347868d0fca036c7d88a030e3e1c8494d8d7081b709b406d84790d121e6404282130c7242542d382d304ca087c1668d9707fe080c1ecd0a323150b367c183d91ca5087e206821f0599084e3cc881301b609b423c80850d12084c50b8e5308671034919421381b645541368479010a1e643f2868f0d12084c8ad8807146633c40b883d90d66489a1ecc5d9141e09c609889dd00920dba109c26d0bb21e64347868d0d121f942048373029a09c48d983d91f06475400e82d3043e084c3ea836f09ae406206dc68f0d1a09b406d92c100264af401f8a431d1a256439c84e70bb2321c77340db8f32204c13680db0bf221ec34486390d1e486491384330d66285c89b44338866394a359c365009247b2219c5d91f06283c2d4811fa1920dbc09840db8f32204c136822110f6036c7ba87e507a21e64344826d081a20ac08f8a1703ff44dc219411f8bb216b48de80d7023e4b6c10f803d043213840ff84fd0f8a1acc0364f7590f61a241368f751ca545ee128899d05990b5e16b80671f021f5426f91d70426095a7bac5d90b5a46f496d92e084430204399822124f1036e13680db0b5a1a242ec8a1708123dd41ca82c1066e394a7bac68904da036c2d685d9142e1024347868d1eea45ec2194f7584da036c2d685d91ca5036e7ba8f2301b60eaa7bac4090fca035c91f8f75075548fe13685ff243248fa970c4e70092489a91fc68908121a3c34686c122f6489e8519184a433119404082210109349616b8d2493ff01247bc49f3a47e4862387c68f0d1a004c3d189f2898f1a3c346879b244e1c3c4ff84c719e14b7e6368b3ca1132c945468abf15aa0d4484452d58116141c8195137881a44da1d8d215076229da2d1c5a325be02e40848f27044a4b5296fd22713fe133c67852bf8aae118c81e4cc786da331a5b0cb6125ba01b495f814700294b7603484fd0106055a96dc4631bc1146e28d85150d4d4b663698b40a5ab133c38a4465893a11928bfc04b09c93f6e06785d90b5909b68bf826d1fb620d44084c6b961631ac59246bb9a7618043028501028e2e1435d50bf8f16495c85f5243a4860e12965c2b90ea94ace3ab82930fa9462664d8d671972290a7e4c35f066109b68bf8fdb106a09b48c48e6723e63f228c4d17f04da18b43008c051fb620d48c450eda1da2bda136c7e922fe3f6c41a87e52406335c134826d0d4a4acc4218f3915714ace41a920319ae09a4953cf39157d4a2e41a87e523e6480a7e4d28b0f2e3f247c3528b90aa20a2682c5d71a0946268c485790ae6143441487991ac2068c416518990a2301431691890d96175c9455253880e494a951c2dd03f609626b7c5651add3cfe0aa8d8d1e7e18242a787d505260a748124d0f9a1e2cea929c31313823dcc3cc879702a63672918c04f0259) (q (ReplayFast.packedGroup 6 0x131c3f783d90f220424419840b0e3e426c2fd82990a6b2be449f8ad285330f643c881091066102c38f909b05322bd4562895b14d61cb43958a7d134a2a5c5768049126e12842b884e508ce3dea14cc3d90f220424419840b0e3e426c731893f196a1cb45558a930a6a021c14c8b568bf71c7c08480b715aa3c144ad872b151a2c2c02484a10ae240ac27245a587b204242d2884f0b5216ae414882d08022e9c7c345a9909e47ca2d2c5a507b204242d48ba9174e2f622d4c5a502122e9c08483d90b52326c2078ba88b531f9c65c90728b4f0d1465845a58fe61f9c5a445a395de076c56445a181ee3f222cfc0370066310450e459d843a44c229ac2171f41137e58a8aef09ae2b22263c0b705550f66263810907b21e6473392c705a513661768fac89af1c843fb424d849a2cf2263c0890212417493a87a707fe10343f7871f1ff912361a28b4a87b304243cc8b9c85271b4c6e441098d1e1a3408482931f4d0f465218bfd06790a4e084868f0d1a09963c88d28844b00cc6e341098212089413283ff0f46214c16c887b0a5a1f4c688817a84cb213c7ff4225844a0b34344822505260b4c2068265164232d43f78ab50e52439454e4265816e1a2411282930ca60424246887b07a20b4c2068c57166630ac92d89a51cd232d449b8c8f15122aec6b48ee30fe609941af90e50176038486b43d1816e0b4c2068b150fde1c9c3948aff15361acc8728e0686e32bc416ecacb127e2c92169c2c5059b315c57b42c598ae2b4449f8b3c85572bbc58c893f15910a4e774810884e70ce48998e9284e306246e34225821236943d187ef0fe61c7c4c28715044a2d32084cd3f021105ee2258451215a4304152817b07ad087e42783ff07720e34162882a8213042410f887b0fe6315c132426d9342240a132caf719020d141a98a8915a21acc551424da43e343a110cb330e4e2c1210fc1091ce505e6390872b160d042605b86890ca605e43f3810910f633cc93c821f04421e641268d1121b109360cc824d15e2076c565424d914a25044d089030fe62bec1a28ad484432bbc3f98339068a4364564421f8f3210240aa8c77071e0ae480285770faa016c293901e821304240e8420395de332454d41d1a5a21fba0ccc4871cd906165718ad919722ab20bcc1091d2905c60278689016e1774347868d2032073c0b8817900d205f486b86071a02283a092ccbd15b5042639a87cc81a71cdc15540b784da02dc33c8851250d02de05b878b01a620d409281091051049605b80d3106a1f9408fcfff2405034e05b878b10f6061431c9095170a034c429812481a71fa40c29095016e1e2c31c8b851dd64abc08f80d304da42fc0cc80831066067420790351ca617640678270833302dc136887b023e06143c590950c722e148c485710a0e4aca0c2c7e9016e2db408f80d30f161aec3f28fb10026181409c887b21362edc69d8a43030a214c29e882f07b60fdc26c8951201a1d747a34185816e2db408f80d30f161aec8c4411f8fd2034c05b878b258e399c36040d3816e1a34347811f01a5049616f87d2823f047c3c591790a7a34e47cc411f90a63ffa069c7e9016e047c06990950bf21afa08fc68f0d1a4622069c0b70f16034c80e92d31055034e3f2811f07a209b410184790d1e1a3405b92a10f1616ac110812503a2034c0c280850bfe09cc3ad4125816e09b4950822100ce1e2c0cc82030b5620943f2811f07a221ec10f80170296034c05c82010246049412c8e94843f09b423c868f0d1a1e2c263808504e62dac10f83d884071a3c346887b016e1e2c08f82030c72425438785f9170a1afc3ab893d257a25341498253207d080e347868d231209b405b92a1040608865c2923884071a3c05b820303a209b43f2811f07a2034c110815081a7052c069420384da17642d680d7170a477c8b741998f8e4b2a08fc68f0d1a02dc24690531b390426347868d0fca286a05bc7e5016e480c41a81090c7218d408f8e67251606643cb8370833302dc3f28fc5240504263f280b7240620d4084811f1cce478a08fc7e5016e1a34347811f0f32286a08fc68f0d1a1f94901883510560ffc50d4109816e4a2c3f280b7106a1a343478ddf1435036e453844e816f1fa405b826d10f61f9406d847d0212047c2d28600823f214c3588dcd0ae233643e882df0ee9042613680db08fa11e405b810922b6047c3c886b10f321e5c30086090472066431c9209244e0b344238dd10406394c10a8336840701244ee411f821209b406d847d016e21ec1018639023e394c9638833108e093208fc0db0406167431c810922b609b423e8479016e21ec4198847039e047c2068c75136a132426b80490ac6489c2fe909d1e260cb4691411f94ce4b3c08f420381b609b405b887b0c0237346688150821309b406d8479016e1f9408486b10f321e5c30086091b1a42540a992531cfd042613680db08fa02dc43d89c1021218e484a85a705a609944e087e504da080c2048c51227645ac08591f51e7d080e4e091af1c2a042a084c0b7138209b406d887b0c0237342ab92250ae2394c2ec84e900922d2410940db816e036c101810910a63f143cb82dd0c7218d41b8cff513690b763cb86051c1e068c7c342d78ae21f52166c5351369042605b810910661e440a8c1ff0fe50426101810902a2394c31a863901b6) (ReplayFast.packedGroup 6 0x4248c7919e8473002433c8c02821308e411980090cf20924617801500260422124c239001219e44168631049200548ae8b71234640f2124c0090cf218c45d58fb48473002433c882d0c6230da119c0090cf200bc3cc8828831b0ffc2254181987e0b2c414411f8f4e20a2017c8510013047c0178009106a06040c68810830300bc0048e870d1a1a3c0c0876b052e1e2c2fc8752823f002441a802f023e3ba4017c009106a00bc3448829105a0b2c2d29205053100be0178009106a08cc0a58993240a286a119c009005e0bcc1199203016e20d4124818d049a03ac3da82690d4a0bb41558239108605cc6038b0b06720d1c1a48aa70cbe2a32155c7b504d20bb4352883516262cdc59a857f0db2225c4b3872102e6301c8118b0506720d1c1a481e715422a1c1708ece851706f4418424d831a0024901883523e50636004868d03190926004802f221508e64218b1884670024901883516ca4ae4101818d8d1e286a017c009106a00bc0a5818d1b420ff43468dad18a242320c6c009106a052c90289930301052e3478dd2805f052c0048835005e063473385aa831b00bc004868d0d1e06343f3828d1b5a41bc10fcc071ae10636347868d1fc60992017c0090fce00bc6dc8b49030b05444248171980e2bda017c0090fce02dc0a586530d1a1a3c0c0802f17360f6c5a490ef16e635f40a8884915de28444ea8a4d15ee2f1c5624151980e2cca017c0090d1a1a3c0c087990ca62dcc05b883521620b1c0178aef15e22be42bf8b4905261fd4243871f0e2d00be004868d0d1e060441a90b1058e02dc84c8ca106de06140b8884921de2c4c2bf802e829705440a585a907721a34347821f06e64b046ce80111ae21f9c79c89888297002441a818d231e48140a5882c831b0024346868f1a4206068788c9a82a3002441a92b9231e05440abc3f71841054641a87911056052e20491831092326a094c46309590426008903d2066004496e850c805f2c7c5678b3515ea2a1c17683430da63dda005c9110b6d00260058109001200bc17f8e1502520ff41198485031a03ac05b808b07b240ac0a58be90516449407d832b09f2153c35f84e50096055c3028d411fe219443ba818102a1055e02591a513ae055c7c081518faa0924188815082970bfc70a83fd090a063404580b7093e155c35f90330c02182411c80171a823fc48d2814b0fd6073c527835f062204b412188da831b022c2558b8309f20a2a094c109001200bc00582ff1052214c126400b805e042400581058f2e2702005c02f0012002c3d08507185206345dc814d02aa0e2c0438b8516f9002e017800900160fdc3cb8e1480170024084800b0b7e2fa405b8233205600bc04583d90fd62d7c1558017020a04a409082d309f21804295920685a740141888e6519f5002e0058233005e00242af8e1507ee0b4a005c0b7001208cc084902b005e022c1ec8f6309561e9495c863707ee2fa42df82ab002e448c0ef81050e261fac094812107760c441c3800a85570f6408480b7010e2e646a0827b16ae27bc812424d85fe299c70a4233805e04245d3402f80120f64084829904660934207802e849b08cc08483d900120a64155824c8d7f02dc2f288c6849b0934004810907b20a64119802f1e7a2dfc35f81a717d212bc2fd8e528d7f08cc08483d900120a6412680b722921e6c0d3819d03463c1c5f485c10c1218142f285010ca2060482791270d62013c688812c8d63085c65045fd840a32822fdc0f91f7909360848e870467002408483d9053208cc08185a51e5908ce084800907b20a642d2824d105a08cc42982d28467002408483d9053208cc2d2c1a7034609045f442998022491a126c1091751002614c800902120934242c5070f424b54304814b1be110f60a181d707090aae2008370849b04241ec8009049a10f4017840f1f4d093612683d905560b4c24284011f4d1216004824d05560b4c084837190a648da155c0b7049a0a6400483d9021245243cd8d2910520f6c2008b7f206a067415583710afe12144b58715095a081436085fb15ea2bec5628ad90c3e0bb44ad8fad14fa239418f83390b4a26122fdc6c10fe6394c19c848d0b4b085c8538e28890b1e6c39987350f7e12b43aa8da303c6089a21ed1490f36103c694429980120f64084824d05320c4c203818d090a367214cc009087a0a64205824d07b23e642058fb107ee24fc8c14299821200bc004424d82123a1c004c00902123f5c14c8e81053217ec2d285fd0afe093232fc2e10bff208489c81df0459093662b8d7d15a22b947a9824c8bfb02dc70145fb80120fdc0848e0e85330024084820284db2b2c1a08ab484071e447e240098bfa3a042ff85fb0bfa080c14c85a507b21ac462b85370fde15fc18980b713d228a4599925b15ee30ac572826d190226944cf894112be24dc32f8d6d1afa225c395846d05e20bbc004886b122a22a424b80ed0b6d1aee2079135002245b2358c15118ae2bdc6b88c81081e1684544463998ae2cca136c0b704d917fe2fe85a51bb917f614c887b0f220424419840f0fde319484c92d084070a6405b8e03016e2bbc3c882030fe60d4c6328a9a84071cd410145fb85320c4c1ec81091382101c3cb919d1b39131e0ed8ad48533169416983d902120a646a58791106610443f7871f25990a662d283710b4a))) (q (ReplayFast.packedGroup 6 0x139a258c5770032143c0aa84d30ca640ac27284b10a8e157c7a887d489a71fbc3908a6514522c545998b21167e2b94269857f12be25744d08bed18721bdc63044d3a4b61aa459944ada32a377201ec73906da0a0c05d8049095a07dc01e8be4847f11dc2698014807b03c41b68283017638a40de85a50b56012401e8477047e314c269c49909a508fe01e80d90bb603c41b68283017638a40de84ad047e133c8ca81ad0b4a16ac2ec85d31826139c164869906e615dc3ea84630eba14cc3008e8b1bba2dec3ff89a912c61aa431c44cf81b2174c2ed80f118e2139c04682c9058e155441943d9850602ec256823f01e20db471485a50b5610bc2228c1307b2139a256c0f106da38a41888441227110e61708820850703642e985d90bb603c41418487099e132c170843918e2214c6ed84e68873465474091951c061fbc31c857f087225045f885970e42496a21cc8a518ae197459f4283850603342d2836d00921ce417082572272077c1b942838b4a14a4141808d01e20db402485ab1c521ce4170856b09ce1394609843909591696078836d01aa070c714452981e201241b681bd025a022439c82e12272139c18483fb0e85139e1b685fe85070db40248283019a00442d582d50e72095c73785770d190a0e39c804906da0a0c1b9c36d00924a8c036836d00920b842bb882109ca11dc01e40d981e20db4024813306e6331c06681bd0b4a16a414185f90cf2139c33c85a901e2331c0de804906da04cc06c87370f42005478a44e78e723de42738529254601b233cc73901e2331c024836d026603341b985a50b5206f414185f9007e127400a82871ef241840fd857700d917e62e2849b1da116a6078804906da04cc066873906da0124170857104ae44e427481df093200f22d2c04917e603c466381bd00920db409980cd19aa15541419281009203c466381bd19aa1692141c1f70506004a2d2c5c30aab1a5c004869c87a307ec16d873922710dce1b680d5045b070c71c41cba2a601b2078c73901e1048600481ca821716042bf8b1c81e303c409080490216022c07c81bd14b608b400d8f34845b04841b6810b037a38e407880f70092069c83083091839042e078812106da012408585f906e6314424f84990b4a005c079822d17c90dce09085f901e20db402482d52272095c0fb821907a203d424d85bd1b0d042e078812106da012406c80cd01aa046c2aa80b306e6139c24c849b18a2042c16a91e68aab006c0fb8cad0026169424f8f1486e702cc23b90c100da0b6c33c40f182420db402487370f4203c462884a10bf213a4066855518ca316c08540f18e6e0db40249051024203c40d381bd010638e424e80d509d2139c2948127a1823e6c036412186da01242d4873720a20484045812721820dcc387412180920db42d487370f4204842e985d918a212843d190c10f4a1afc18847a58e6e1e8462884a119ee042c00c84831c011e8e2d4873700920dcc34747a184360b5412b470f81e2020c24e91a6824f04842d4873706da012482881270622197c62880f1034e020c224849d0d7f08fc38c468f8942134e2b584e486e704842d4873706da012482884770a6200ec1b982e12206134a346c4e50d1314c43ea45a9824e0db402482e10e72208489c81df0cf243040fb8689007611dc02487390aee16a4272468986da012407987390aee16a40fb84e50a620b843ea8257059208b233cc65f04ae1124196822c8cbf023404482d504ae314c22445f986da012471c84e909ce070c29485aba182451c03645a986da01242d480f5093e126c07c803b195e31422d4c36d00920b8412b913903be0f446f580f30432314424c85a487a308b4046808907a1169601d810b0a6b07dc10a8254895b14c43ed43d9859214b21e8c4b107770064085438b834e105a1b9c0f1037a38a2169cdfb043a0c0a14cc5550ac21b32126c5c101f20a6211cc857200108ce1ed81c9106102de66d8b1a805f1dbc50387d28013002433c80b7005e20420a5cc51127a0f42084c14304c503ae3d192c6816f00bc902802f0466002433c80b7187e169414c40b7821200bc11980b7049a00240a590570a6902de119800906e60eec16980090cf208e40758233005e0dcc1ec8109016e1fec414882d07161ddc1ed857f095a16ac82b8951127a004c6b88f9905da4af44c688e50bf20ce41a385a88bf32e4c3fa8ee70e4e4a3c4c545ab87b643b46b38ad9158a1b640ce82ed129623944ba85f90fda42e46c985aa8bf32e4c3fa8a7d0e4e16ae6698aec895b20b42569057127a004c6b88f99257a1fcc71f83390b532f9419e44ad9ace2bdc0ce87f32172334c242c7ef0e4e2bb21ecc0090cf241ac0a58d66877743d482b8af087173aac82b8aee86e70424169802f0466002433c823906de052c7c3882886df24fc568832b908a315a11cc02f04710bfe85c8c0685a700bc902802f001219e41698233231e47cc6b342d384660424017918f240a24fc6ce42ab880e20b2126c0150022004c4c74249952e0d5c53e41098466002433c802f021230fc41485a505322ebc2ad91ff05fe2fa430485d1080e0baa084c02f240a00bc084824915d208cc05b8239001219e45a08b3d0db22c64592857f1f62052c56a82ed12962394126905715f509361a283430fea2a3439381bf19a62c2a124c233005e) (q (ReplayFast.packedGroup 6 0x249629c892496971b6459a4409881610240094a6f8d26004a41cc8390cae35ea19fc2e5067d29ae6bb904094bf09dc1c94a5b8c1e3d2471248bd90ba22f236dc6db1d91109e20083ff084d295e21790f69487127423c84e0946f12a4519c5bf0cfa286e2e1870f0b7d089e009822724d9285e92e923a8e9b149c841874c94272c1432b8b0c941f0c8430a8d56940f0fd400942db80da192c16d92b094072a3c1a48ad693df171c2e084a30bc907de10b81f7010f1cd45f54085a20e43ea041c083010e0214009474d8e9a1c4a4eec9c915ae27745018cbd0fe627bc5864a0393922b5c4ee81db15f927be1a491d3007a2a3a4f4c7890eda1f54290875293c71db42bc87d093bb1e2439a871513ba3e348ca88350f121cd48068b850ede0b8429687d90ae6086c00989e30e25279e85683f5089d278e4f18bb51b3642b41fa8ba093c741f484149dd906a1e2439a876b0eaa1d4c3e8802f201a14846e58c01102a0f0c6cd8f5893af07242ed8cc69393087439a8f589373042c5938d33170e45a23cac7951371270e36586c90af617824dac9c31bf60d945468d81136a2afc3c88f8d190d270e4da8abf13860fec2078afb1f1a32d24e1c2cb13731e4c00949b5843a2ff487d81a72205266e42d89f70899265e3c9885311da242c2ac926d217a2ed21a1cae515ee2b441a18a88932b21547e6498f8d221a4c251898b81a6004a4c4c01b00d614c4843498595be0bb4565495986be3b124abc7911e0d2536428867f105d1e9e2ed80490f4d241e0738b931b063f3a463c581206d22ce7cf8bd71f9d22a64888fce90e32bf40048af2836b103420781b50025211e0248ecb01f630cc0cf9026906300cc01a8a4b1411204e40d82b7103d20461b68c1a900f161c77b47f79ffe1f36009868320151f2e2c08db28f77199c78647a195ae27ac565433d881e004a132ca67030320ac2b0882c807f11cc53f401f8cae196a00ac67f0301004e008910f084e09946b84011807e0cf400980150022007c41b89950fce3eac521401f8f42007a3dcc72d25051e8601f833d0fce37a22d8c51b0b29109e01f833d0e52004400a8013084e295c4ca4427884e443c01f833d0e52347a213c03f067a1ca43fa821f807e0cf46288015002624f400883531ace0ce41a387a3132d052e0f5858f129500fe01c910f001e359c49e803f0296290c1a68ca1043d052e6b38015002600444228426807f003c6b3822f002a004c008803f132e32d40a5403f801e076c6b34039801e359c41f81db001e359c41f8c51002a004c49e8011132e3444199401f8f423ec2007c03f1936003c887883d0b6200fc64d800f181a443a007c03f1936004c00a8011007224f40048a5f001e1c7c170825704a60ce41b3836d03ce290c773801f0f72266c3f28fb114361e823dcc60d0b022fd2007cc51127a003c7cc803f0fea1fbc1a08a430fce286a3d3c57b192100fe3d3910f18a224f40078f9910aa0054009801100720b8401f87351ae21ee45218367049e1eec8388ee68f770d9c0e492b1061204b23dcc03f0e3e1e9c8878c51127a003c6598f98807f0b843d3910f127a21540098015002200fc01c825704a60d9c1b68a431dce1ee44c5916317ba35c23dcc57b24161f6a3d3c7a713161ee46b88727002a004c0088c570fea20dc19c906f040e26523dcc013002a004401f893d22291e9e0098015002200fc01c82e110ba15ec39c84e909ca1f6c2ea87a68f5b0b8439c8e088f4f14c424147a59f9e199c4dc47a387fa0cd23d0c7f30b621e8c6b345b18fde1c7c19c80150026004401c893d0b6235c43948be512b116c619c80150026004401c893d0f42005400980111d1a0d1c52185b1132d1e8e00a801300221fcc49f8353069a052c4cb47a185662562397cb1b0c3e2d12392cde315d20bb456a40f581f203d4935803a8e1f16f40d4923a8def16fc92e923b0352170a35fc72510351a666628f0701f2440a194c32911e623641ed8d4507320b9c0f383810602096c346c0bb03ca47a228ec55324810be652e800914e10a464d08bf10b020cec3ff8595052205ac28e888310de228434680c905f21a5e7c9894a8d1b029c7d646898cba195456b8009159919e676189b68c2329bc4a045ffa13e31422fccc93159516ce58f857f162516a633388a482173bf4004810a8b4b0e4c1c681a3138512c6397847312ad042e258810b161d151e77d8d59195114a673d8ad48a1b28dc5a244d3965e1d7c59644cf86421664265c473161512c60858e0c895b2bec30a8aee857f0afc6734119916604620dcc0f70372035409643d98cfe1b120d8c61103610f465bd8b2f166e183458c43739d960ccc19886810cfa314a153c34118950a56912850c8507366c8f8420183521552003c871122a15fc77185b31b8e001c24b40f184ae095416d820081b301241b687a1007a0b841599139127a06f406c806705460a5415082a708a6410c0d385d9025a037c84580f10e22132c2f140f189ca1ee473640d9809200f4170836d056644e410b8200807b0db402480f10b4a00f439b87a120a20f4403682e1056644e406c893d037a04b40668373093a278a06cc5770d1e1e4c344403d8fce03642e985a50bb2176c078836d00920a0c01180bb0b5638a40d681bd007a1ce4170882107b2133c8ca80b9095a12c40ad8c6723a2) (ReplayFast.packedGroup 6 0x29d419c8187239109ae160827503170cd45318aa501c22aa43bc87a4830f2a8c54f8ec5153a08a419a8a6301c203dc5548695194e004c54c857109321e943bb87790ac61414552401d820a2a441a88a751d263a3c19c80091d662a541f8801d01e703cc198401d820a00247478e9315223acc54a83f10672144c0c3911d071a05340a983a9096e0ed492f818b05be09ac0098795239218dc00e851d0fa90ed685187ee87530fc49118b8503160e2662b8aa28317497c197822304f5061e2898105154200245548e8f1d262a447598a9507e20ce41a88a751d8a2a7432e8397215a0ee45538187031620044cf89a917da258c3f789af0d5a1c7c3bb856504e2149c30080af21461554968855d1cd909c63ea84430fa1062e0c585010311062e3ae80090c02181c057869d0ac20e243ab81898ebe2a920c3ca9106a20d040828aa100122aa47478e931d662a541f8833914ea3b1454e839707722a9c13890ad0a1e0ed4289865d069a271c51e8a01031626cc4d88c8f13422004722875d0752220c43788bf036e061c0c485b51a9a074c8e484fd236e11ec218869c87530e5c400875d07522a94280847e831719744d78c611026062c1f689011156230403d81b70a92059c6478f2084e32a7432e8a3d14022a6c4cc861f100626944cf82711351144e0828aa100122aa47478e9315223acc54a83f106720d4453a8ec5153a19741a08a3d1402182c2898aa70a7e0e5c85688030c6a26944cf89a915362664138c937191e2fb461c89630b0a3b8c40982710d5114fe749810500123acc54a8e8f0a2614fc31a87ea8a7f3a4c7478105152200247598a9507e244740a68513154e182c5508aa906720d4453a8ec5153a197403690a105be2a9422481ad0a7d144e42c92a4896f38741db91c887af213c6d08deb053b0ca4415410595220d441a08e931d1e0ce44da885d14ea072447b84b7020a175c32182df08a6114402d83fb002615cc24086cc820b29d40e484b713362a9c30588f71536144c0098573053a038407d8a9d020a01ac03382df0c9e114c2288009072e016c1ed8aa90b523d32082c99b154e3fac54f88b3089a0e5c0c1833b07ae26946478fcf1dc62aa4329810491670f6c1fe88b31551266e5f28c00853b29d40e488f70a26004c2b984b70c162a44553829d089a114c1ed83fd07e20b7c5548a951fd6339454f899f17da3e7c40f8a9d0ca63ee214ecaa714ea072447b8513002615cc25b860b072e016c14e83db07fa10b455491a90b531ddc5a8429d830629d40e4829d08a1144e53a84b703920fec07b89ab089a11440c1829d853a16a225bc1c911ee2a444cd84b700260fec07b844d08a20a7428985db009e04b40bf85a9a19e0f5a289c1c91ed2435225bcaa70392271c51e85730dba1b3c3658a990ba2175c32986770d062a744cc8a9b153e2aa430a84b7129e26944d985f30be2200c3ff8f9f1026144c0c88dba896f24dc6478595096e16a24cdc1c911ee26ac00985730d9e1b2c2e885d70d0615844cc8aa917ba266c3b8887b20c52f7632983db07e22e8440f8a950ed626cc1738f43154926d6548835114ea3a4c0e48e8f067220d43f688f5155220dc55388f71356004c2b989b507e22a541738be518022f743654be587963fa25eec7e5153615cc33b8561153e452c60086dd15322e843ae876b1cd62a925d0c815085a12024dac3391d1e3a4c548835114ea23d455481c9106a23dc41b8aa71356004c2b9844d13360ee432287711eaa2a5436585d10bae194c2ac8561153a2a6c4cc8753154a1b4c7579161066126ae0e483fb133619142bc90590d9523de16c915891eb072441a83fd08a20b6432dccd720ae196a46ecaa1108620f45538aa91b42235e1fe88278a7a1e5c10083308dbb07242ed86ce83b31b744a581d90e0900fe01f8a808d1b0f2433cc85b1029196e34180128bdf19e432d45eda02240746e780128b1b2ad474f865d00122b022a6c1ab0aa90d2e3cb801281a3034404142418d060902194c5610aa909063428012827b15740d4801281e31cd44e4821d01e22edc5608bd906720d8409e833701c22bf438c8715090e1e545c38103034206a407e8ebf010609045758cb90fe62ce441a8f8d0af61b2c8dc8c0084832c9c5a186d305ce09045d0800b8016243a120cf8d0fe504f60788bb717b20d8457e836506722b044e48b430da6087439a83db0e321c547d092550eee37d441381a315d60b9c1cc83290d1a04f46a283010696079c05d8b1b23d2079412d838111ee26ac6a487e5136904f62438b430da629c451a89f511ba235c4c18bdf07060e04130825d04be04f41208b30827b04f42c685ed0bde15344c385190e891a361cc82e707b6235444b88f511ae0e046a2830104b6079c346432986720ca25ecc21d0e6a4ab25dbc21d0e6a2eda078c21d0e6a03c45dbc35d060643ea078c735043a1c543ca8719093a006c0788afd15821cd410e8719093a2c343958d0297570d9489440f1843a1cd4170836101e20fec043804d21261d0a5d0c7e502152e663c6878f00252e1e0ce819b066d2e0e7a487fe96ff182c45e4b7d85da3ddc7444b7b98ae2cfa5b6c7550ab61d62285c7550eb6149c2854b6b905220ac6ef8b658356004a5b0c36118cd018e201806296bf022c046841296af258449b8dd6969b0e4c1c681a30829)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x265642a8995195d13564298d970f22432c69b447f989a2ba463a84d51aaa11fc5754c7583b62b62626c93f15b12ede5db8ac3189a2ba463a8cd11bd6335263acbb710ae31d2630c47f176d313666d8ad915862edc6268c6099b72b0c5db8c4d190a3a6a66ac57b10ba0afc3ca8d36989b20d441b8c4d15d533465618c85152a3fdc53d4c85843a36041b08302971315642a64107834e041a23fc84d0fce2ab46428ad9069a11fc5c48ccb152a15ec656447f990a1f9456e87e7109a11fc1898c5a88ff2134120882d155a2b641a68ac308222dcc153819d15b6334c23f4cc583920d8c2284c85909a3212657c24118ba415c4a84cad8e72376a5c4cad9109a2ab41a68b89189a0994654cccb15293136964824118ba44644164b8995b6313457242fb89fa1e2c3b58b89235611ec208416b82d6108c17d83ac994b0b8442983fd18e2325c63f819b21cd326e01e8124992f0ff41b0844a99232b8c648800f85c215ec39c87ad0fb61dac3b98b7116ee22f40e38561079e113c165800e99232b8c6428aeb19132b6c0928835106e20f45748ae318962b0c1a0923d06922ab41708a7b07924ac2642c7e709fa2dcc5618aad00122b843f28add190a29ec6448ae70f1644bc23d9170991307242c083410da6332c37782a7152a02ec56d836d229932163f28add09fa2b0c3f38aad06822dcc086847f94f603142c884fd158611fc1ed8c850ca619fc56f8d09239d32160048ae10b0236e44148ae50f162b9c36c86ee98ef02ec05c4c7595b2316c5758d55158631863f9833906a6318454a4c6fa1f6087488448859eb601f44424c5b976e2b0c4c98241105a20a4207879712a130fe88d8a94976f30fc3fd87b51586316c6208c6f176e321c5564c6f94f60d94630c7ef18ae1c7c1698ae498b730fc3fd87b51d350a465f88291064130fe5618ae90fce2ab461f8fab152930fe5748ae30fce30fc575884b18b631846588ad898c3264c29e836107fa335c3cb83310352003a62dcaad0c560d3456c830b8a7a37ac875830a987f2ba457187e7155a20f461f834d15b2446c620cc5715c930fe6068ae298730d9461bc5d3108d1f363e6901d1867090441642659b721cd46108265136930be0e086ca9467173c5194bf38ba23b2a25ac4b50b291e8e36887a2823304642cb4be580462f92481c7fb17e521063fd8902855f16bc15745ef908217ba3ddc6d90f75007e420801e84e709cc5a4479b8f3634da11cc7891be10556320823882931e6c3a940838292020a0a7c14f010504060808082819f033c04140cd819a020a06fc1550105028605080828033006406f415d803205720acc01902b1005e00b8158820f005c0834c2b895a2bca614c8510d95306e24f85d30b8906be30681ae96fb0d9c5be40eb811a02242aa80ea96ab01245aa4c03a4ca2d125fecaf30b022bba5facafb15e231bc71242af855e48d42da8d1d01ce29fa3e6d01d081e1f325f9d24f073645d45774a0b94162f2c0414beb903e182c64b4be98afe30e2529c5cf19491f7e299844d089605f414f806c863b1f7c2478581128225d45298bd10b6e32243828669015a0c7415a8dc686e703ec1b948398c1e20e25f2c5f30be2058c22c8b7897bb0b940f78ef897370fdc2264a1b8952286a5bec3c7089126d60d5925493572ccc7808b3891f71e5438b4689959e1a2456548f58ae213a246ec0f71831229e229844b033a229a464c4a90e25047e4168c5d023e102e205801284570b1c11548c18cfe20a2106c691041922fe10b8bd491673b943cd88ed035615541328db70aba3592413c2e7121d1e96617833d08fd1e8e2478f7d1a391aee32289f68d3b0b648e04695a2fa1aea31bc3dd16f918d65958581162915265938587166114fe4648b1a8a3b21d45df4513811602243d444fd985e11fc4c9833c896f2a541738a90817302e4041447f973609045d4447b905606ac41444438802113a218c177071d03f657582e7158100ee07e803a875320b420080128723072442e8452866b02247a241878a660a8c5c28774820b0ce40828a751cfa49f41a48a97030e2a8446e8843107a2a9c5548da11b5a0ff46fb4187803a061c082927d152e39f441a826b9326196a082c01d020a2a5c42280f2820b00740828187955220dc0794105803a041455087ed106a0ce447a8a930392062c120826b0802004c2b987970d96061c3eb805b08a5061e216818684d707240c5824119a62a640048a9f089a11441b8882f21b60ecc55287770f7a2a8c54a86d920d20bb440385d11539062e16c83ff08a1061e0e4844d07fe100447d8012820b210c079c7e7154d007619c8a911d1e3a4c1a88a75020a2a8400e88dd108620f407d8aa715521e8c6d08dad228900760828a9106a229d41a0834d1d263a3c19c801d153e03cc54a8eb307fa3bc41fe8aa10b5e061c55388271b41061e2c386550c1e3c6467289a5133e323c4868f9d190a17ca079c01d153e04145508a9106a229d47498e8f06720fc47628a9d0caa161c0798fc7154e183c0c389411d6e3e720c3c9a1128e200c2f9839702720e42079ce8f1d260fc419c8a9106a229d4079818724be37ac19780130f2a088c8e484a710f61c4a0c3c3391d1e2a441a88a751d260fc40798ec5153a007454f8aa304d6061c13b81e30315061e7498e8f07e200740828a9106a2) (q (ReplayFast.packedGroup 6 0x319e1fe89591949318634586870025316e65e8234988f1f4c72b87a8987f1d7c59d4bb78e3e3e448514119818a046250bc85d0f2a3f2c4aa49958802436a4aac79500260b643e949439876143211bc365046d1e8e2e185bf01f2285a3c1c52b0af913de6d2801281eb12a425580f485af1e543ea423781f6306210fc837197907a60f48189068e14a43c184f7046e1e8c10f8deb0672497c009879518260cbc1119277094e1c4c8c689bb0a1908de3ae87a309ee087c3c181e903120d1c2948deb0f2a441c16b880f046a1cc411b42d78f4607a40c483470a520ff428684f7043e441c3c18deb0f2a1d7421b89430e660b5a4a1c837031232ac11a421f89ee07a40c483470a521e8c3c190a3043e256411bc3fd1285087e3c181e903120d1c29487a3067237ac4aa885307fa265447b8237043d2e8e4218b758ebe2cd24cac3fd10a607244b6cfd50652335a4aac1e92146250e68f850c9153176c7b443bf8ce20efa2a1c75f164513de0f48189069e478222ec75f162d08d63af8b0883d32a9c0f4834f157d07a655381e9068e14a20f4c1e9106a3c143f741e986721e0c3d18f05046a07a493f80f71f6223dc0e4918088530fe41fd801283d308d40f487830f463c143ae842908ba43145278c1b232a08143298561101e468222ec45d09ed10a60f482350f061e8c78280e101f610a227bcb250ae2143419c8b410eba203c3e88b3d0242134c333858719320ce46a98d8512ea46545f881c90dba176c65f860b02622e8c58c4429964a15c428683390eba117440787d108524434090820509a60cbc33383db10461fa44d98543163111762b0928f230110a62b88b410eba203c3e88121167a134c6a988a912f508d619c87830f461d741fe8c711bd60cbc4ac8235046f1e5c7ea42359cde3ec4417818b18f61ae410041e98f4608d40f48995168907a63c187a30672013c5858235187e2c946f5879516821d8496c875d03d2497c609832f002603841119277094e255440b8b0b0afe2edc96c87a3067215cc2fb84f71286158c26986531f9e250422e894a83d32c2c5928deb0f2a3c1419c8aa713e228c41f8910715d2311c35085731e9a46a421687e9163247dc26581e9177e25b44b7860b17f239842cc926d0176202418841e98672079c0f48237062202ec2cc89331272225c48d82f11a9e2dd42144c47902e2eda11acb0b009e1e0c3d18235187f256479b83fd176f465465e42359e0a2a9c11a89558fd22c6211acb3d16162c9424784cb12aa31ac1188235188e47624aac97512f625a448e8955046e12fa3d1c7a3154e0d4c57d47a383121d7c1a98af88f071e0c39f835703111e0e553835715191cfe3af8a8a8bef2174860844d0896071c16f806c89130904417445d9616179c7828aa710ba1f845a087630ec24b644f88a6d146225044a28c8f128e26cc3fa8339068e0d3c1ab8529157e2a340e488f70f462cf43c18deb15d2004c17782f10a6e2654286845d06620cbc111927708aa261c43285f71e1e1cfc411445d85de2c2c3f0876313e229b451883db10461fa439f8b19099636f4244845c8f471f8486387a3168a081468949958f22214c415875d07fa401c294899514f7214c3c887d10aa6080a4cac735154e25461a38cca901f1ccc2b887d082af214c0ab4783877a0d6c1f88c6716d219b633681a1002d19b692881a102b1110e0e0844280c331e43c1806088ff0c0c197412588fe2b6c39587ef132a11fc56d81250e561f9c2c8866d15d620f46aa8ae3101e16048cb8ae119da174431587f4901f19b4575899508fe2b6c09284730e561f9c556880f15862544499893910ea1fd45db8ae50da21bd417b889692a3203c561866d15d620f45718d55106a265423f8adb024a11cc39587e7155a16442ca85990c1602ec0628a7b1bd60d8c0e48ed511ee25442b992670ca630fc4a287f5176e0bf457286d1227930fe3368aeb1aaa20f45718ed515be07241b1847f132a16447718c8b01c2446c918480f8cda2bac6aa847f06263222336c47f15b6049439587e7155a32cc630412595d2049441a87b5108a20dc336880e86e717441b94bb78fde1fd46aa834f187d265656e87e515d231d45db899515ca2b743f48aad1e72316a5dbcadd08fe2b6c3f28cae932b11fc56d8add0e561f9457487e9176e2bac6548995195f1ed465e4ca9955a2b644228ec6976f2b743f28bb715d1326e3c48f59005e366a648c73505c240343ea885d1c6d31d65758bb7906e0492336c845106e2b644ca8aea824b049423fcbb710f611fa1f1c66d07c52ede5db87e7155a11fc39c8a95069e23c25dbc83508fe2ba43da8845106e1ccc407cad915d63244572447f88fe2b9463a8835101e2bac5db8ae90f6a211456c8c91a0ae32447ea88290d06109a648c7971e2d2ede4078aeb08fe2b946308bb7180d203e63a883508fe2b946aa8837107a2ba457187e7155a1c844078d071529203e2bd8f97001f203c0074c7588fe310262dc85118b531360e4885d10210dce1b18372976f0d1464d8ad89467128c519447f976e0c4c23f8c4d15d631d43508c9b195e20d441b8ae90af632a4648880f219932be5db847f0fe6326e1898341069248f4556803d14f516166b485950b0a3e2a63acc4d15d62edc23f8ae3107a3a643f98a9506820d245568c9b14f531365db84d508fd) (ReplayFast.packedGroup 6 0x6243b487670f1614f480687d704d21ce439a8e3706822ccc3ab8bc50db6096c0f586d5930e0e120a5c03911b226841d08a3b10063d9c5f381890a3e186c51289e50f16338c4438aa102962bd442986d4829723641d082e7069a052c6a246d58eba14f48068acf0e3e38620a5cf5d029518a641583db1e3a4932262d25d1369074e03c814280731b5452a88d913420b9c4e28a3b00722934057c34d1a8a1bb43f8403993420b9c36a8a55138a28ec1d088030c1606243ae88d919c628f447981d314c2183c52e82f9175a02bc01c8b9923561d5412d82c1070233bc1f28a44815f19645d68a6105c20e8417a80af0a0218a452c84c50eee1d543ea899d0afa321c89c8a388c5302241bb8c6113e618140338139205a37e42ab8a44898b024c04b865d18aa26ba0e9c60b14aa27e4039807100de01544df805100a623cc1bb86a1057a217452887f70e5629c4672877717321e240e089bd0da2252c6768a5d0c520edc33d84c512a6301452c91db03a63532676c8070bd629646fc85c90e7e2912672c07300e201bc02a805100a623cc80687550cb21cd412d8a5d137a0e1436885eb12952716039807100de01540288053106a20dc422884314e20be45268a6120ae1fdc53486d31296161c52c8015041a314460747f7a0ae1fda467c735201922de4218be68dcf0d3c1a08351147a291451c82e107fa331236ac9a107420b9c36a880519ca20dc17c85810dcd1b5630a82f914ba187c53088d907420b9c41b8c8714721b542bf859314b20c044e2834114891b5617383a10c2a0be441b89a1147623644a586d5017e1ba418246d585ce252c4d082f9106e28ec038806f00a223cc36a88b7119e050c0ee91408dab0b9c4a589f9137e1b547b2886899cf0b6442e81c90722114402d911288b717c422d88a491b7293c46d8ec499b707f41884cd586ca34aa668d1950fe532fe56b83471551196639a8120835f19640d746d78dae32be1778896995308741284c7ba4be4964198455786c20a1c1988c610852155c2e34c79992a4102622cc451bc9316e6b684670d4e3f744524c49893a3e524f3c1c113cd16961c685a5169a0b1c38a4403871a10142018012987f0234044855524e92fee0da90fa8c2318444524bb79056412c414498f931e370a5d1caf30c1e2bea262c6750b9218b43638ba30cea301431685c91c6231248e382eb205a131406b85ac974719d4602862d0b921cfc2df91c7234a13142d64b758f121d525abc0d101712b9e73c872113ba2cfa53dc73719e929ce42a8fcd186521c632a865d10e129be0658005218519963328669112526562478aec92ab48043f7410f8caa043c7ce411f909a047a4a1c241052121de3cc8240904f0b2c8fd482190522594120480f8382004a1a5c40d081e0d2a31bc6d108e62fec413440b85da39aa105c20b0c6d047e08f929904810a46205882c81cb161c33480e50b6908d630a8290831308d4931884503111d7e02485350af6176c70284eb08be033493b81328e7f1a046fe42b58e0a0ad438045839c9616fa2a1c8450fe1062662b8188846b062439082348a53033c099450d8ba601243598d89037a3b2c741801289a71a4453742bd90ba0b8415e445d8c86400215ec57b20f106260c48c3e846b1fbc3fd8189046a428c57342358ff620dc286800909a62e8c41a81891afa1d74170823507fe31ec73385790ca619fc35c85830a86444440882bd0b0e14a4693873e846b1d743fd8ba3106e1434170845d106a004c0e0840108a20ce411a87fb05c22e8c3ae88370a1a117400981c1106a1004228833903122edc3fa445d8ae631d221bc1e9180d087e4288ddf048220a20c4c21f24c61fec0c4893f0a51087e3fd845d0f22143441b821f01161d7c21b47bd838221743de857913cd11763af87fb0eba11745ba885d201a1f440f482358af6312c11a46858d0a265222ec843043e022c3af87fb086f062429487f303d20d2439f80d918b5087e3af81890eba1fec3ca89550a1a32a415e845d0026250c10f91e1046a0ecc2b8880f213e1f5443b8437202511763ca875d0ebe285c5ba87fb12aa143463c84d30c1e2e8c0c4852905b21f542b28a730fe60ce40f483490682086c39f91e110421fa411a8b5708b925564298a7b12a932a63fd81890a521d743af8a1716ea31e42698ba30f2a195c50f89b712c61fcc5ba875d0ff607a417087d50aca29ca63cc1890eba1d7c50b800918f132262b8801298f31fec2868ba30a52250c10f87f323c208d40f48349007a1cfa4a1c7fb0a520d044a14ae783d21fd23afc7fb0e6a07a447842bd8ebe2b9a0c4c7fb057a31e40c4850d1fde32a22abc55d0aae18020c4c18907fa103c20692630026211464487f283131fec63c82bd0a7a30849318835196a478487d818903d236aa655c67d0d02004a654c18903d23d5a63cc7fb0f2214343ca8c79057932263c987fb1fde07a25ffc7931a590af611a87fb057a07a4644857b057a1fec0f487330eba32a45ff87d099531fec15e81e90f22250a645cce90d89322661e8b74857b1d7415e836124c6211468842bd843a427c3998dfb1832069c0098795057a47b406984cd0fa931e641b87fb09661fcc0f4821d18f203dc5d590f307f647841a6926298f31fec0f483390e7e01341aa82b324c521de41b82e10eba21da63ac85323f1))) (q (ReplayFast.packedGroup 6 0xa3c012803911e60b9c437888b117223440f586e91296000405e8003000a075c1c0838507d2050a001c0a9134228ec14783a11006147c01c80251116234443788b911e60b9c6a382630162050c03c81910b91000600080750006289445b8d47021107ae0548025134220dc51d83a11006147c147803910de22e4441801111e60b9c17a86a110ba07240f786e906f2252c00e881107b649348cd81d7016217ac47c814300ea3b5a02bc28f004a23cc4d08d470dd2098c4a588d10b161624436401193420e843fd80112322015c0f58be7144a02f20f5c7fb2322321c542405793420e843fd80112322200c02b8e0b0c3e321c543405793421fec00891911476062439e83a11006147c054828f004a00e447988d905ce164402b921506020e7c437888b114223446438a6e80af26843fd8011232228ec3ae83a11006182c0c483b700ae1964170851f01520a3c01281e700720b9c1b08251042a028464389fd150e39140f586e9110e21a44a58589150604042ab412186c232a2008c305024223644d083a10ff60ddc41b880303de00441cf83788023217417a8339242a004400e437985ce00e4054802513420e844018a3b0a3e1ba44a5828f1116234435088f311b20c042c988f9017a17ac00183d904c50c1638f91b5106e0de44fe8a75017a196454240bd8152268451d828f0742200c28f8025007202f20f7c1ef0151048618280a9004a00e44d083a1106e28ec401851f051e04841bc89fd150a02f630d80bd110d0de638f8351178504863ae81211c920622182c57310ba268441b8a3b0eba1f443c68188815302bc17383a111b2342c18280bb06f202a22a4c12d0262176c027441d8392096c1c8401185c210a422889bf03820af4008804d23d90de63fd91951f0a20d419c82f5069e0d4441b801d23a62a3c1708ed503a607241c8842904b6196439a85491d422cfa12dc5731cae1f6472e805b0839077617a834f003a0d045678ac5189a48520e9c2e10197217466240bf8076004a054c8d905ce0e8418289a1100605b40118d0b017e164c05481d306a2032a0e9c9a10742200c51d851f007222847b3886e817f23641d08d0b06a20b9c4d08a3b03121cf446c83a1060a26841d0880302da28ec28f8023007223cc1738f671eca21bc44588b91142234453782630c2a26841bc83a1100628ec47982e70b2602fc4a58143032249348cd81d303b902f64d083a1100628ec47982e7017a096a2e4cf4b2499096e374894a815f268434b8a3b0eba02bc12d85e887b3268451d825b8e7a06220a5c18b048102be05783d913420e8434b8a3b11b20b9c1a68f5d129502be1ec89a107421a5c4018a3b0a3e1d740578851001200e447982e713aa2844579894b0b92052c57c875504b61b246a883808d930b9c47980af10a2268434b8a3b07b217244a582410d9220aa0a5c6e10eca052a364c75d07b649348d5874115f117263c5879115f2263457b43d993420e8434b88030c1602bc428800911e61fec17386d518562bcc2c385eb15e20e0c33f85c9181e0f6c1ec86c9129a15cc0cd8d5c8dab26841d08697100628ec28f80af0d4200e447988d905ce1b541a68d4517b60c041cf828f0b2623e44438a1901791b5634b80af10a2164436a85838cfe17242c18c0e8dab02bc35089a10742200c51d851f007223cc46c82e7069a35145ed839f051e23e44438587143a02f234bc0af001226841d086970eba201430586d5115e26d43fb8845113d1fde42887f70b921ebc1ec49b5815e26d469f8240937f112c8b3817a936b26841d086970eba201430580af10a220a44a9ce6712a522be36a89a107421a5c3ae88050c1602bc00488170ff6042c33f88451856399c45789538f2e203c20e48af815e205c36a87f702151b56173894b108a02bc36a8851115e1b7c3688af6915f211405788d9115e09044a980af10a230824a9cda507fe338c54b48af815e0b9c36a88ae8fef214446046d58f161e4485a46978daa1e5c3cc80130f221a5c057800905ce21144a9882708022bdc3fb898d181e227a4a9c6d5015e1e644288c32913f1d242c38af08fef2bdc5fe898c8e93211457946ed908a284236ac697015e214417388c10daa1b7e415882907fe090236ac009108a2bcc57885870da6252a34bc0af07420b9c2f4861910a21e2c479875504b636441c04619908a2be22f4c0af001200e447988d913420e84173869703122cb451689ed0bd2338c4028bc5154a186430d81f1110e02f485a87350d0a285a34bc0af0c5321443fb45e990a217a41a881c9151517a617a834f06820d4400e8ad315160ff4408458f90862ca20a5c8f30dbe1d0436a40bd8bd6163c0eb9140815f002446c89a107421fec05e8b29108628ec401814b10a602bc5d1414b8012268405e8b29108628ec0c4878b0eba23cc31440bd8296210c3fd814b240620d400488d9134225a41d086ed100a02f40f88d0b06821fb41348bcf177a0ff46138ee50d4902f64d083a10dda201430c861b13ca2894004803913020b9c44380bd184e1b4c4a585e90b1e09843a440bd93ca26841d086ed100a186430d8039110e227c44588d11106185451287fb0296480c47988d905ce1cf43c5853d04d20d045e2830103d629bc2c780bd0d2d1bb63fd814b240623646718aa105c227945128835007223cc1d082e70eba) (q (ReplayFast.packedGroup 6 0x15615c8a450002025404983e10855014e15c8a4500020f8494f887910390146142805114ca0e140408a7080a30a140488a61070a0be453888350572291400080c1147a01cc038806f00aa014402987390af6087c6ed8a4904820e7c52680cb108a2904536839902aa0bec0548a5514d224142c09046873f1ce42bd8ddb04821eb415e82e10f2e004c0e0844300b61b2a048c38505f200040608a3d1092210c5268a6d0fce1f941bc80911481087e428821f1bbe1e5c4a14385906a030451e883d107e20dc5308a4d14da003e00782bc87071dc44fb437986da10e2041c08300d90c1630a8d6c8573000415c87f286030cbc66a833685730ae41808a4d106a20fc4228a7109fa29b215cca6106020ae45264091812228e2180c001018228f43fa8c070e56299452882e3843a360484f842880f301e452842b990920a1600087f282cb19f47f94079989600060008a4d068a29140608a3d00f229c41428a65012f08746504079800229341a68a41068a291403c8a61109201cc038806f00aa024c028809700a6059452c865d0d5a25745f682b9050a26f215cc0c1147a3f7c87d428580f229840008a4d0467212462b4165800229341a68a41068a29141aa8a3900f20ce40608a3d00e601c4037805500a2014c527821d137a05943938c3714a105960008a4d00f23704530400180f229840608a3d05c205945208351068228e4522800114da2164119883d14e2335c1fe8dad10560a2c131c4d3065108ce0b28a4106a228e41a08a45018228f4170833900e601c4037805500a2014c65e8a51009229ec62b89bc800305945208341148a0d4451c807914c20ce4421823314e2000432e828514b229544e6861f14920e84131400180f229840b28a4106822914421823314e2024c04b86ad00f229844218341148a0d4451c84190672030451e807300e201bc02a805100a625844af895d191e00045f68a49103e206c01489cd07da26f452c890111561fbc37e8f20850b194c32e8ede84c7210c04980971e52200a119c0c1147a0b840498097102e214c66b8c9705f2194c1cb860f0d56200a0b2c07914c2030451e8165148a0d2451c803d14a21f9c536872b1c5905960b2807914c2030451e807300e201bc02a805100a6319c65283fd07ae43ec536809f137905960608a3d05c20ce40b28a39069229141198a65043a021439a8cf5213e0132119ca7100f235fc530416594e201e4530883d018228f401e816480f30ce40608a3d00f229141a08349068a290451c8a4d03920b8442e8c4d00220f6c1cb90c107920ecc2bc8a6d032229c441b81ef0d96194c0d592212576105a0f7c60b0a6636a45a841918af221740c584010482004c365853318e901e603c8a3906a20d545208a4d018228f4039807100de0154028805310ba09ac3f38a7114da20dc0c887ef03d61c844de41eb8f2602120c8c85d018228f41358a710fce29b441b82e10f5a294402687ef018228f438f872719ee299203cc191067201e4520834d149a030451e81d785c22174626842910f610720c8c33900f229041a68a4d0392030451e883505c231341c886e7085229c42b9883714da27dc3b8899b17421b2a03cc191019629340e480cb149a20d40608a3d18fa09ac1e48078832305940608a3d0e7203043af8a3c82cb32f4528411993363da2048c091012629542c0860d0231050e15f8d36818303047d58a40827f1e445db41218d0a1e5436f40c18182293466480cb908a1f9c53640c18fce29b43968e2d12a2298452287ef106a20dc1358a70815f1e243b587550ea61f4c3e8802f0572153c29082e3002627dc036881502ee2e5c64d40a9812a024c1ee842480f329c441b8a6c80af2d1488692de80730fac354402583821b0c5cc91a880230da41c8400391b202bc02b800319c62aa2001c0af00ae0bd403c800301823e149248378800701e405780570152009401c88f313420e843fd82e71672465445b8a3b10060a3c28f886f0dd222e44a58011000600140eb9242818302bc02b82e100f202a401c88f305ce0bd442e80cb06720d448e98a8f03a610a41ed841d249a466c32c81d7050a2cc409f80c081970b9c05780a900ae23641d0830112d226840f380cb0213312c58640cb81760b8415e87390f5a1d7489c8805151e182c0628b1b0baa16b48e284670f2a425c59f40c1946a00944b4871f0cb21ce439a8b31161a2cfc36886db08e22de205ec2bd00b602c62ea8f6880f302bc02b88f311b20e843fd82e700f220d47c2919505c202c418080c102c62a3c1198382816302bc02b80791f0a0b843fd9195106a23cc17a833906a2474c54781d307b610a48cd841d027619645984079815e015c47988d913420e8417382f510063b740b2839f16720e0c1a8924923a60f6c0e98a8e80af26841d080af00023e144018a3b015223cc46c82e700f205941cf838322820ce41a88b4f069a0f6c0eb8a7d14223b1402b8af080f3268405780011f0a28ec1d088030a3e02a41478025007223cc173886f0dd222e44a5801107d20f7c50880bd0006001421e401193420e8440180a911e649348cd81d70bd6000a000c011083202a40f388f311b226841d082e705ea20dc40180010c4a186c0b2839f03de0e0c00e83db05c207740658b290cb244e409082210fdd00064d0883714760e84401851f0152) (ReplayFast.packedGroup 6 0xd1c0194035806a28140188a01013a2874665815506a60ff45084035806228041a78033813a287403a8a29199e255c50a4031813a287450c8075145200d40188033006e281411d8a15225606d450489fd242a026211dc72b006e281404e8a1d00ea28a443189fd046e32cc50441b58e6e032e25185d30f4500de04e8a1d00ea28a44ab8a19019600245108581006200dc50a84730b2a24e448d872b097d032e00481b5144102760048a21143216bc2cf894117e2027450480cb06920d141a0834713fa28445028a01007a28542398d6d036b185414240cb8b5e167c4a4880b00ea28a401a80330fe60c9441a83db1841027604e87f3106a06d451280cb0dda13f451840cb80ea032c51441b5906a01d45148cb11f4a284204ec5af1432167c647896112822fc40048a2100ea28a404e8a250c1a35b411d8a1106a60d344248a01140a1fbc81d90fb0e3e12ec0da8a1484770ff4512833900ea28a46c08331065e2804111835713fa31ec1eb9277146228fc731409d80ea28a404e8a1101970ff453940c18482436a04ec33900ea28a41a9834d1402281404e90fb142a43642ce869481472154135409d8b5e167c4a2891b006200dc3958f0881330b943724077905620a48d584d280eb386c04e8a1d006a00dc0608a35063627f40518419052e28b436c809905f2282403a8a0106da01dc474820f0e421c1203bca091c36027450e8035006620c41918a0505da032c506407580ee00d4018807500661ca494b897d119a202c11e823b05120b3c46988fd064a0c8c17683ee85f30d8c1fe8ec48133027450e82f914020d1c1a78a090132281217cc339013a287470d8297145a1b640048a2105f228241a08a05019600f43f38a0d142a28c40c4872105da2eec3f48a1885f303ec17c8cd681470c6c4fe80c1146a027450e8e1b1422028c19c8345069a0d4c5048a05140203ec8408959226e1a5461c84d3174e2854518872712a9028e50880a319622892051ca11063627f404e8a1d018228d470d8035006600dc33f9081043e282450683dd01460e844748a31041e0eda18dc0c1146a386c18d8399142232c4512809d143a030451a908f0732386c0608a350636027450e83db07862824207840d09a6004c5d383d994621bb43f943c3873228440868313078628944248e52878700cc70d80c1146a0c6c01a832511d2083c1cc809d143a00dc33f821f074228c41dbcfbf05f61ddc51686d90e110e8649f8a108733386c0608a350636027450e83990742083421343a1813a287410f8a0d1c360a5c51686d9006a00cc01b894d0eee1c244be880b04d634645044399813a287470d80c1146a0c6c51283990742134c6d683848743030451a8ba907090e6604e8a1d018228d42138691174e0e1661e8a30852f1e2c14b431b821a0d241a8835506ae28245028a11140209ac65242f9850e134a14bd011084e20aa065c3b323e6092c26940c18196282406089fd069200d401b872118d225f440582968183032c50480c1144a20f46068341068a0d1c5028a11140200f415dccbd142903060658a090e42386c01a8033018223a41938a0d052e0ce41a08345068e28145088a010766330214bc033006a2f0c525827394621f9c50240c1806a00dc06040cb8196027450e8297057609cc51242bb8cfa2fca139c273142a1c9c6da40cb84e6285439380cb1b6a2892065c273142a1c9c04e8a1d052e386c2e8873f0026032c17c87f084e7027450e829701f6174c18d8a5304e6302c5008b5513ae06fc5088013107e0aec3f8431b852e027450e85d316a6127c18d8a0106ca4244214884686370a5c04e8a1d18160ce41a98ec50852284217cc83f142210a416c8cc485771c7c39486b3140109ce19c809d143a03ec70d8a53019606fc34081350d9a13342e240cb813a287407d8e1b0026032c4ac8273227e0aec66240cb8852314c5088a4f01950a5e4fe829714020ae61ab8c0a852f27f414b8a05190e386c41b883d107e28c45128a11001e458c50a429798ae20dc142415586ae0d1c0aa42858fce28c212bc7e91409085e1a08a0882ab27f44ac8a08813b1c8404e40c1841e31a204ec09d1442161c060409d813a28940048d7f146902763908009146a1fbc41b8a310c62002451a86f9006a00cc01b883f14221f9414b8a191afa0272074c83718ad032e1a68a04818300d401980370da23dfa054c733057d02560008c8d1dc603a45f68be9103e204c18d88988127163455c407984ee09bc0a7814509fe01b2038c2e71a29015639c900c80a7379c2a887d880a32d9c344881a808f095c12c82172125008600080211102011a000c0c1147a0144038871f0e561c845288a65000229841428835070a21244218a71149a29b43c88db918420b8423d8e5d18a50006038872b14a200040608a3d00a629b402a8a4d10ba0e7c61d8a7080ab014c53688450509014e038872b14a215ec02880c1147a1c84532821704361c7c15c8857001e293402987d10ed61dc4723807900aa2edc2d2405580e2215c0608a3d0e5629440078a4d0e4229940288205057229140008a4904ca379453888e7107e242402a407980a2081415c8a4500020e5c1e1807880a701c43908a650eee1e44538883f00a501e65248c45015101460288078812315e486640738ae63974362407180021fd2037c63f1ea9)))) (q (q (ReplayFast.packedGroup 6 0xc443041e5806200045ad41e180620004449418d800200c4447407b8062000403d4059800201620c5c00110cd05be000888282972bd44388af08247240c3ff411d891a1fe208dc5db22fd041e1998107065d026e3f39202810b1ce4270403386d2052c01981c90ba602147b44033813643040a587e7042e174c019803d06d20c3413e86990236428c09b811d088a10bc00987f11cee465208dc5d30aee1a64851811d0026046c16c8123088a170c2e084d11bb21a6a08ecff904e5046e009818b0479026e10b87e70296174c019803d06d205bc188809b0946127c08d812b023a17040c6869304790636009869b0317214c0c5411b8236170409a81bd0d36004c42982d90319046e07c85bd0026399c11e409b86d205bc188809b02961fa43f385d3006600f408d85bf0b8604740f0823b1e2a1c7c3998fd90456079416184d304e5078623b914f09c505be04d806b007a07f40f081df03f20c3c10b87e70296174c019803d06d209f40b787c109a509f60de80f9026107e63f3814b0ba600cc01e85fb16c608f404cc853041a02620b7c69b24da08f204dc2850296174c2e1816f050a052c10b81f904fa1fa42e9803d06d203e434d8e830aa6158408e84e10622026c1b483110536434a0b7c28502de052a142c14b04fa1f9c019803d094608f213ec36904fa134c1ff8289038601b416882848513134c1ff836921f9026e04d81fc84fb174c2df85fb052d07e60a585d303f206f413e82890b7e0a5e24f80988513070c036836909a60b441ff828590a6112a13ec0330e3e1f9c139d1950fe1046e08d831083f3052c2e9836904e6126c24f84d1047604d409b80f901aa004c03682d103f2112422987bf112109ce3f3814b0ba60da41398835232a16fc0c584d284e71c7c01987f0847b465410942178fce00248ca8216847703343518130842f052c34c8033007a084a08dc11b0b8505be2e985be82971f9c01980750fe5032e429800906d20ecc60b83f70296396422581bd05be056400b80cd19b501d603a80330195052e1d98b9a81e703cc55340cb807a0da406587f519963c14079c843154101d603a80330fce334203ac85d00e902760008c2d01e501d61b4816f00ea085c2ba823b013a052c36e85250a66176c0e4915f0d9a01ac11e827109c20a6409e869f026209cc3c48de10036421a139c30904fa144c24e871103ca033211ec03311e108ee1b4814b00ea085c2ba81c90bb61b3436e853300660ecc22683f50026158447887d0842f176c86087e902de072401e83690af63da404e864f01aa085a0b7c16f2521085e188813112f245ac1c9416f86d219dc33d80130297176c0e4857b19ce3da2079c16f075901d62ed8074806700cc1a380f30fce2b52079c033068e03cc56788431d3200ca079c85d000200c401983470bb601d456a811915ae0da407981c9139e043494786530fd22b242bd8f690296114c22682df07b63fac40f8acd046a26c20a5c60b072e016c6cc877710f609c208cc369019721540e480ca81e7072441a883715ae032e0a5928e813b176c0e4885d1ed24594673844d010a09048f281ab0d3d02162bd916519ce32aa03ac1c906d2216c08c4033807a03cc042803d020a00cc54987e90476085c4a089b10fde1c7c03a80cb153d01d601e8a9b013a01d2065c03d01962a74082823d03be020455482579f9e0c5c7cf423d807a1fa454d8369062202ec26a8321155208f44994075807a08ec0048aa900ea1ffc4cf8699047b00c454d89c7153a26641df80950ca619749488aa080eb2a6c0c486eb0dc601d43d98999152a0bb47974217847600f454d8a93021a268410b823d0ffe06247d487b31332136454a423d813a2a6a11dc03d0711085e00080311536271c11a8a9e810b00f40828389007a04143f4803306d202143f38aa70622336c14d821700122aa43f7803d15361c7c7ca84870946004454e8aa10cba187c49a86eb0c21085e0008031007a2a6c4e3810d153e08d4008894115421fbc38f90a31f2a1a642438fed1539021601e8105019a1fbc38f8c49214500ce01e8a930fd20ecc54a82ed007a0f2455390c1072e00cc55280850fdd0276305861f154202460e488a8810b1c7c85187890aee1db413840759f52428a019cd470da61fbc4d290a311aa1a644cc4031810a00c419c809d0066284403a8a29140a0d3c1a08a0114121cdc10e91168063332c5008091144a027401885d50066284403a8a2905c2217405ec57b0f5a1e540e080bd02ab0f3c366409181220e1204ec03104ae2854625803314220274500807514520d0488d8a08813b3e3c50a40999cce004a048c7e5006102163f48030806700c4019834d04ad00ce20c80310fca0f62018c031146a02444fe803319062842019c099012227f40198a0100ea28a464387f3197a28141a48a151412087484f8084813302444fe8033140200c451a8075145220d441b883d1462289439a82e1001e28540268cf714120d246254091806628040188a3500ea28a404c8835106e20f441f8a31144a284417092b113ee1dc40484099857601d4514803314021cd402487f30132284401e82e1140a33dc10b409980ea28a439a834d068a2814504821d21e61acc84f925880671cb401940379bd600d63ca90e0806700c451a87ef0fea20dc1a78272806300c450080351412) (q (ReplayFast.packedGroup 6 0x2c0c5958697159a43ec18190f28d2f0d141a48af3007a2a1234ac58f0fdd11f67098e7481bb037455b422d8bb208b423e84798bb21ce423c447d837a11f2346ccbd1605075e1ed8c4c81bb0d445428341159a0d3c54f834d15e6037407d828703ae196e6558bf283af163c3f7871f046e2cac393850d160503761a08acd069e2a7c1a68af3163a075c594858f0d1a2cac0148ae1000626c43f7871f216e319406e8b3083af0d445428341159a0d3c54f834d15e60ce40eb81c9106a20dc888865b16611a4e17083908d1b163c62b4679a18a00ca339c2b90719196632c86658fce2ada32cc84b09fa32e4594464997522e9c19e463f967e00245954303865a0c0a31ac7890fa91896170844b18fa40340ce87948bf71e4429645eb8e4e364a2f4ccbd158d14663c8805285131f94134423b98ae2b420b3c961134a26cc0b386a70ffe200c11d85190511172656a895b151917163ee805f9342251c02f4249a4fa09220e5c5730af2217495590c118fa06740e38c53039516de2e785b68b7b07241af83b307e2217422645b789461ccc6b18a370202170a2d2ca8918722c1a2cec85105b21ec4244442d87fe1004009842d00b631d22c6c3ff0802004c42887970dbd11e623c86b3002513461b68e5e87930d6c2bc8573085217da038c777102e21642c683c900e207242ce85931336167c51583390b4901c62c6807110b21ddc40b89ab107a134485188171b6a26aa1e4c0710eee205c1e489f707722f4c295864524f647044d582e1201d16362c68a2b0fce3eac5e9458d90b21ddc40b82e106da13744fb87710fae15e44d5883d0b19134602a84d08b4b333c43f459f8af6419c7b4459d8eee167460086bd229516763bb859f0ee215e4831868d23821c7c5e982e10b39167e40b85db10fe21644fb872b0fce2f4c2c9859d9a0e28aa2c9c2e12561164622487c70899163642c86a10eee205c40a83c9077249ec759887b201901c640b8b710c8e26ac41e858d0ef201c4544859109a332f443f4071902e2dc432389ab0c7a13442c68779162a18d441e8d7d0c16164c93d87e700e22f4a2c9c1771346256c5684591902e2dc432389ab0c7a13442c687791656195c31a883d02ee05f46be805b0b2249ec4d1843115a200cc1ed8bd31d4e207a2c8c81710b23aa456887e706c63024759458d9afe2cea2c5cbd71c7916260fe892282534894094458598f23e7a2bac1bf01ee04d22b5c0130ae619f47dc401980321a8a115c13b019208ac4504291921a3d3a106cddf041a134c148429da286171a0d9c82d20b20a72052c581134a267c4d48937121a258c2cb85f31b1606cc05280c882c72ac40628a7e828302940b181408aaf2fb44868fb68aa718347b5454f92fe225c3a2874705de13c4277825d0731085e10b827310450c5e4a08c8f17e226cc6b6859708da0c5a1d0c9b3074226da294c14f071d147e1f1881303c913fe58c83d11bad138e3ae8b7487d3160467f42b982ea19b2079c7fb0ca60bcc90191951086002459482b907d2080c079405385c21cd4029871281e7194c41a8cd704d2002459485871cce1a9407984e306820d1c55c810500ea0b845828221091e1b440098797105e0fdc3da82ed09820c660058975063231a2271c6531cce03cc3fa422188020a2a079c6a5106a1ca411080f3084e004c191c2e10515088635288350e3e08843948cd905c203ca15cc58710861fec191826907fa436c35282b915720dc61a88c068573043465282b901e50c8e086883506920c8c17682e50f6a2ae460b81570766384c3528c7d181603ca191c0e70692399c191837107b610045c9801311d61e5c48885b70fea121c38f86fb0e262cca1b8d0db06e22d2c352432381ce0d2480a894b00160f6c47290db06461fd437f86a4845b035c11644d995da20fc58644d18c922dc2260c587129512fe39c84be845b0db411644bf8aee13aa250c4a111e911f607b8b5488f301241b2847d00da363c23c8cc3042a49dc294447d88fa15ac27544a59d0608042aa819f0269123641a8af30e9220fc59784fd166111ee39c875e88e31ccc3c880a9220110f65978a9f0e5a347c598406382ea018a21cd1a90ae615e44f38012874324dc64783a088574164194442590562e243a9441d811a02242aa421183c2232c108412f837e416c097440d9b361d5c386871a83633cac45181b087df27dc33c43ed9e0e370c5e687330f261c3a1f5c77110290fa65428655150d0f860cd833087bb194c3018e8a87b3244c0f043d78356412219ec40d06790f0e72e8012876f40141d543ad83121ffa04ac3330662081404a43a192c6316a1a1c343164102561ed8094873307e40b7430d88e62efc378828f06190256698883a806300c404a40018062000433242358062000411a4389800200c42c2416b800205aa18ec03100020c721c2c031000223fa192c0010062221218dc03100022f9218bc03100021afa003c0310002001a187c03100023e22186c001118908960008224861300c425242d1800200c433942cf800200c426042bb806200044c3429b806200043bf4297800200c45e3428980020eb2016c031000200b20f6c031000207b2015c001006200aa142c00116b909f60188efe84e700c40008f0e847b00040188eb8847700c4444422b806221aa10bc03110c907f6018886883f3) (ReplayFast.packedGroup 6 0x4743c588510c52033c533815915a20d1408e862902eb43b43f94159801223b40d5824118a60b0c6d1929d08c6142a08ec721019e2144314815908120bec08e8ae91586483456c411d8f16033c428862902b2102417d88c1023a084c565411d8f16033c428862907b6056420482fb02ea230400480dd0b0e15ec37c811d05da082c368894b11ca0bfc2ed822913222e3c54b42298e7227fa105c2ed0af61be41a285430da2082c80a8aa704522a3208ec57b15aa2b1442287f9023a42e4114c7390092176c7bc4175918205d2109cb25241a2bc20b4c6d10b0e1fd4247816882eb301c0ba8ad506562b120bac00901ba1c841a28ad915da2bc417686d1091e161c0b4c94b063105663c5893a819f21443e64067819e019c41a8d430556377c13140678012101c06781590572019a0acc4070012023420182c10a5d033e20383310672033c3f984071845033e203833106720cdc00480cf03c608541ca82db034a0aac41a8212819f033c20383370d2208a2067c40706620cdc004808d0112377c219913705920b044e0838d072a10fc183817506ea38843f58159019e19cc0048b8d0b9a19fc25781690c9a13242d64673843e1072131c1a90482098a033d19300ce19ca348cb61043e480c2038f2c8cdb055c90d87d480cf464c13d80670cd90ae615c852f9a22298a16dc38d05b60e52137c26f0ea911e61a08abe82fb012439c8365001215ec2ed82410aea1b3436284eb02fa14bc23c864e8d1b16542cb80c3061d19ae3f9866b20da2aba335c34d190e29f2077c2ed01dd199645388148b3b16741d4432f87fa06ce0d9882d0cca0cbc16484d28ccb20a44b284d28cb3002406e464598be22ca2c7c7e91575162e69a8b1e8a3f438c4d844ef8eba13b45c1427584ea3ebc3a6929c891b161c5ac85b48573078c15c8e26874f38944008ab9074e2bd21ccc58b1f3d0c8e5999261162909ae335851e83d713c4277839883a7256419e80fb0d22306a06ec0dd04d62ada06ec0dd1652074c65c8af283a703740f5832316560374594858f106a20f42468b3103a60ea46108acd080215543208951153d190617087351cb916767f184d28b1f0c8c595826b156e163c3f9834f153e08746c08429213e1a322c7c58f15990ea64278fe318ba0ea22c7c26b1a722ada27dc79d0956367c38943238e4209ac55b80dd16521fbc41a883d091a3ce46038b31159a0d3c1a883fd153e2a14191896c891b0374594883d1662026642980991a7a134a04cc8531fea0262135c7e704d511d619a84d288e33db44e0827509a5110e6038721067232648cc42db82ea005a135c0dd03d5074e06e81d303d72cbc2c781ea83a7196457983fd109e30820c8c84b184104863f483d081bb04840c880dc82432cbc16d80dd82422b3406e848d0fe504860908ab704d603740e9426b81ba2bcc422826a824303745798443108a20fc5978b31024236e479c8b2a8887037465a8af2859f063443e82ce83b715ec428847083a7076c579412181ba2bcc0908b31107e07ac06e8af3165e074c06e8af30886048606e8af302422b341a2869f048221442bd80a9165632b454f872901ba2bcc090847515990486428824102422592221cbe11661100e20182b985720e52090c12101ba2bcc41f844303d62cba221c2db01ba2f8457942db81ba2bcc0e9c34d0cc9048643b8b3081bb0374090827103a62cba138c7af0f6221743b88b7113ee191c0e3844f0d960b2c0d585610025074e06e81210f6221740f5883716621e643cb82410026254c02d84428243048455b81d316060af47d58a9e83a709c45978c4b10ba048455b8341069e0d445668a9f150a074c0e482db08522e8421ec85d1c9a0fba137c0790ea503761378b2f01ba15ec58182718e561a6a06ec26f165e064442e80dd04e21fcc41b87f516621c7c2ce87d884e309bc597819110ba03743e887d70e3e0b642448bc3166109be06e838310ba09c421e826f0d721f24227443d84e2217406e9067102a2dc40e3844d089e0ce421e427190ba048455b89f70af21dc413887d70e3e0b846838a9e870721741c189f70c8a15e43b886cb08821f5a1c1c85d010609bc5b887c91c6509be2bc885d20c60fbc3e790a4810721748338815117a2dc203cc27504de01e400984fb13b2020a06ec121156e1a5c06e8341069e0d445978acd153e2a141c1842885b7216c3208647180219141e582da8707216c170857323520e0c2c946978d2e2cc43518c3b165d1a8e21e885b1b2a15ec34fcc4b16050fce1f98a068d2f215436f443d85c2332c54f412184d6217434b8837166210f40908b2a887b21741358697106e2cc40c8843d0f321e5c2138013038231fc34f443d84d6064421e82e10d3f302c54f443d887a09ac34dc1910fe91a5e0f5826a8d2b0b841b3844a887b1c7c42e87d90a5a38248608b0300221cc402681cb153d0c0e42a812084d71f9c59741eb8fe606460f5830301ba0ce441a88370e922cc41358acd06920d1c5428a9f0392313417092b5032243020f5c0dd03d62b341a2834915e62a14019868c83d71a5418180dd087a0d5c54f885d05c20f243f7871f0e421f640f58b2a887b1a543fd83030d2e028c21e4697950a1a5406e803d0d191a5618180dd06722bcc1a98355153e2a1423d868c8607163c75680dd06721a5438f872b0e42))) (q (ReplayFast.packedGroup 6 0x2bc4771820b0bb22bba0a4ce9316920ce45578ab906aa29dc0a48245048e2ac4024815904a71cdc60c91ed0bfd091e55c8aaf109232f20a4caaf157221247498b49043a166c0a48e93169208741238aae848b09142cd8849069a05241a6824786aa056453b424596920d341aa8a7701ee3a4c19c8c188467182406e42039d262d2419c834d06a229f407b820318322bda101cb49069a0d4453e80f701160ce4113833d066106660cc8203044f372c62b420b80921ce411484e90116121c6bc8eba84071ce435980490aea15ec70288570026157c2ae87d10bc61b143b58b7682b32abc19c8b491d26033c2cd81590332492441f8c5683331ce435980490f4a30e4252864882fb10141984159955e176c1198ab8813b2fcc65582190139053e39c86b310a205f2067caaf019e0cac2cd4149994e2ac2067cabf069a2bea04ec0fb06ca0cca040cc570fe608ec1a48a8880ef094c1b6804c80c71cf4067807700ea018c040809d014b205c085800907a2106490180dd18b2080c701863904c632d4734823512be1aa435387f30846200c4d2899f014a24dc486889b22a217c448f851b08b23b6204ec0cf00ee01d4031809d0832082a056ce970b0e02b4055890f125217ca04ec419240632d42c74081819e01dc03a80630102066420c92030fde1fcc62b872b06aa1692040c06300ee033c03a90a3029d018e031878b0012056402e8faf01022e7c26990f9013a27047b78da281031e2c0318149010204a438f8077019e053c03a408180c605647d7878b00ba052403a841900ee033c0048d2d01021ccc736879b093a102423090830a5220cc4f48e210a4219b409e819f048e09143f484bf0bbe0334714412982521c4a0acc06302921e2c3aa8077019e01d420c9203001205646cd806b210621ec4b5415980ee033c03a8f590e3e053e20c8fd080c701d420c80cf00121dbc031814f0c8a1efc3a68f591b362ed20a7c077019e01d40a7800901ba033c03b80750eba018c0ac8b850832480c6ee80eb134a26a464789630fde1fcc74090a308321c8419c8b330b36183c65e8f9d01aa327c58380e11f75066620c920305890566031876f0eda01dc06780750f16056420c9203058a066407d85ed00121fac7668ccd09a620948418283066d066607d85ed0012256452788251b361d6c84185c682b3033c03b8075029f10649018c810243315c54440eb873638945714063970a01d403b80cf0f1600240758b9f041a018c3df814f013a04820a7c0eb041a1efc3c58b8500c62e7c03b80cf00ea1064901800915aa135c04e8b3c81d7033c03b80750832480c0a780eb1bba048620c9203127e08ea075c14f019e1d7403b80750832480c3c5800901ba27042038d4301d6194c3df8159044e04844d28c8f0fe60ce419880e11d2e0662113c07700ea10640678203a40637720cccc571e49048690187ff02420e9a0acc407027a3cb20a7c0cf0eda1d7403b80750832480c3c5800901ba30fc0a78713090e0564204909b10660694329819918c627248028e94833310649018199040638ec16e4203928226843ff84c68333480c1e887e90d8105663c580cf187e053c389807700ea1064901855d1a5a27040ac8cbd1615056649f85e8829f1e2c39a87bf1a8620a45b5882b035615645dc8226813b09d4651801280c72704238806309a501d603a80778ed6212c067878b173a01dc2124075819e080c90182cd013a033c101920300ea1e2c0a78653029627048a48b4f09f610220a7c0090406033c90180dd029e161c1448af0829f1e2c03a92570332027417a800902b2080c5d180cf24062bec06e829704260fb469687331cda30fc204909b093a20cc0a781a90a52408405c41998406033c9018cbd15da315c57b8fa90296080c0679203197a2bb47d4815904062bbc0048bfd013a2e8c067920315f627543c580dd15e206643ae8769029213b42f8894f126e0ba41c4409d801205641018ba3019e480c57d807506ee1e2c06e8aaf04162bdc144814b15e2161c3f48aef03321d743b3814909da17c44a78929126e26a404e880283332bc457d90e317ea25042398fed03322bb214bcbb909de0172144cfa9042732f4576420ba406315a101c90b00e9056603a80cf12162bd203ac0cf0f16002406e81590a7a0264101820b166e2ccc5678b1f15c61b4439082ed0b0e13040b487ef12822c140798d751e722a1c03a8ab88417056410180cf04161ed4620420b8406033c04c878b0a7a002406e821304160a2417986a51086161c32a86d11a4e48b454691fd00ea4a9a105c2030132002406e820b0b0e3a02105c2030132002406e8ddd0416098e32a8e808417080c3c5885300120374307820b0fde257c38f90a30d4e0b8487f4213902e026408580cf04061e2c29e885321963ffc415882900260f6c32982130fde1c7c83a90a284270bcc352826910861b441768d2713e22c649168a8d052e47f401984788417251c2f989a10b8a2f9c1bd894a8407026442980cf0f16080c4cb90cb0aa9056610580cf02b22bdc0048af517462b649018afb0f16037438f872d0e561c4c7ac8a9715da121c10e8fa9158a052c57885871fda48b42e289408417033c7e8415995f604763908954819f1e2c08e80cf10a220aa08ec62910a2087c17d40cf843e04743148851019e1e2c533815915ee) (q (ReplayFast.packedGroup 6 0x39bc0ef920b20190f5e1d88e8f1692084494887a707ae0de2257c85905c23e5c3b88b7113ee13421ecc58713d6204c1df90030a960f621a7c2f5069e0072148c1fd125d04ee30b813b05221652252c3d10415121692f8484869720b41a588208343068419b44a1995e0c2224bc3a707f201b2244c4e90abe3de2242cffb002511fe0e0879488f715cc45e43898712082a23ac15308121182231c573080e1b2a21bc85b0772205460082df20c61f6c72b87bd0d8627840094435a18215e47dc441d88c612e2005c6d9091e002a209c60d0b0234521e1c5f111461aa214acf952476040c14b408784661184292829480ef0b8403b8086870f10c41c340df81be02e2148c29112650e361f8838d2156092c2258e2724d10e1e212806c85370a6c40e42f990b20ee416790cd102a1e4c3c142f7a1f643cc39a821d16be040c413926b223e040216ac423072a004a167c859119d0a861058e1701b9026e0c4809b0fce2c9204dc1890cb2026c15092950fce2cdc3f48b190c1a19640c48b370caa35cc5858fd1007a10da163c49108da1842154c94712963d3c17782ba8137062404d82a18e424a5204dc2a101361fba150c18905ba1f9c0f48203980e2cf20ccc2f921be0d6c42980a308e9033e428848881830a3406780c10332025c360419982922ae4067828d01822a440ed8ab10e6203048c240ed8a76161c24b8915115a03b405585f282930304350800919622aba067c0c1019e41ec5a482530291033e55d8721155e2afc067854280bf18542c0805e81830a343f980c110a6066419c83b11d1e0b84024873919b244e427990650542112a060c853033203045588ca70fe62aec28c8e8e8333030455c83fd10a606644218abf1b42026461088d715760ce41b08c0b1521066606080990fde1fcc38f81991fad0306051820304221fd40608a91057216ea060c20304221fd442a87310e522ac455d857b01520302108c3b1189a3a3a101c20307621fd438f83ff0482419442a80630f2e15cc3ec87d1086a0b7c5bb86ca84070ffc120906510aa07241018ab10ae61b2c21685931d1e333c54842038ade176c83441c59d1e21541ff82d506723e8c1d841998012107419c885311ae0ec474782e104420f0a0cac73308fd053e111847e813b05940094065949e0b1c4ac4005955e00245a48e9306a229f4002809d15e100160048b491d26080c57b8aaf06a229f419c800515da176c0cc814f1f1a315a002c00916923a4c1018af7155e0d4453e847b069e2d1c3938ca7090a001432c806304a6087c57c8afb15b21b641738003100e002c6e489750ef6065415a400580122abc1a88a7d1692080c57b8e9308f6329c242872715fa3e340028e3d128a1f9417b8aee800b00245a48b47155e0d3c1a8820315ee3a4c53e847b194e3e3457e8485106a1c9c350833907a21f9457782f7128a347446f80650ca6065440c80e1000a0aa40e281bf0d96159475a89731d0907161e880130ae61b2c0e28b71102a11841988387082500161678225122e00145e082110e0d0bde57e8875041e1b4475a8bbf10320bdc6e444858afe161c57786590fca3e3215ac705056a0844002822488f7121c6af87a7132a2bc218bc667062d0cae39a832a82474804091426584a609921afc581099d09be02e826e83730d7c0dc44798bce193a238c5e70c9505762f3815c802f179c00b415b8bce056a06ec60701b9118630280dc887f476c06e40df81be0372219c50301b910c631e80dc828f051c06e414d829a03720a9c15301b9109631d80dc88471a2c06e44098cf60372203c67701b9100e33a80dc87f318cc06e43d18c6203721d3c62f01b90e7e31680dc8737141c06e43958d0e03721c4c4f901b90dd628480dc86cb140406e41ef8a5607ba0b4c72302d10c5e2c3831686570d9c312426590a20992194c7fb19d50c669008840861f179c27f430787fa25b201bc733006d060e0c1843085ff161c3dd41dd869a077217dc35f11b5046e08d84e085d30d7c23d416b8e721432011c02302d50b760518ca485b7216c4cd40d98e6e0362093c367024d009e013830e858b0fe482a42c38e661282160c73717f50ae6429839e85571ccc26a429786b649fa144c35d0a690a0e02d87de801f216c00742758a462622131c3670b55095639c86b282cb173c0b2407984ee01e2129c84b09f9061e5b88186848f018c4ee4219833a295a101ce931692056419c8b491d262abc1a888dd14f901d602485db0aea01d20acc7951fdd01d610e804904a500265a48e9302920d340048af71fde080c3ca400982920d345a4815915da086441a92031b96264c00480dd00ea19242698af90ca62bc436c848f0b0e080c6e4832905ce350c56c424580ea019a10cc149069a0564242420b8c0203720c0c60301b9056674987391d262d240a4834d06a229f40ac8219041603dc628832d18ae20d40c08dca84171be41058149069a3a4c5a4835114fa30e457880490672022c75d85d915de15fc62b8e9302920d341a88a7d00922d2441a92031b961fb403a87970c9215c46be8d430aba1f442728ad90eba119c1738f3a84173a4c5a4815904320524101893c82b305241a6835114fa0ce45a48e9306661acc024825503ce30e437c80e101ee31442b88159128225a439086d118ae1bcc41a8dcb0eba1e5c3e841598296) (ReplayFast.packedGroup 6 0xa9c26c84d58e6628ca0cfc19f0fce006426a84e195ce1fd226ac19f0fce135400c84e10ed6215c3c487f50e3e1cac3e8857b09b1067e26a819f09c22bf456b8b3f068a301a270c83f15ee13763f38721083f00643fa42bf980e2cfa0cfc4d509ba15ec42b87e50e660afc2a3819f15fa042c5938ad716862bac369834505da254480a8aa9151e176c02487a709d6121c24e922d19d23d7a0cfc7330af6215c3f2883f210a35545778af1158a0bb4369857f0fce252c00c8aaf11ca3a24760841f040a29f41e887150bb613bc367819f0f290afe26e873309aa15ec42b87e50fce0a3400c8bff057e004c270841f1636042c56b8b430da60b943778ccb018a2aa454785db00921e9c0df84eb093a46ec367441f907e42145778af1158a1604369866705ca243c6e48ccb1222121c54b87a7083d13be36286cb251a1182273c6d3162d13861e8847489bb1f9c00c87f30032312c26c44d78032312a26ac7e709a700643f944d1868a2b5a267c34509931cac56344c790c62a3a261c4030b7d130625180d319563cca25fc409002512962c08ea285a3100c2524197832e0b4225cd2d7016a3dc21a1c8e5180e0d0a238c5f915e101ee03d878688831cac582442f95ea324c567442d86ca063406e4427997a2ac21ffcabd15622ad455d834d8b0e199c86341f5800a0d540fa4331869a00120e7c3310666103c40481cf048604b21fac9eb1036195c58f43d78caa195c59343cd8e562c321e5cc151f3e2c7a1d8ca7f06aa2bb210acafd06a62aa2083c215020d056e0ad80b884270ec4109414b82960d1434443b1868a17a2037c1c90bae01ba1cec223020d0e064318a8a86ff1f841bf85f286f31c8c73543418c2a417c1af4025874e125c86082df0ede00942294251849e094439c804c85af0d943ac42c98c2a231a158c1bd05c21f6c85988110a5606ac0d1818084df32443a9426d87ea1d0a12dc96b13d23af431a417b82f631320b0c5d102c10936204820a80bb3ebc02e875307360dd41b283f3002642b429441b78f2a1c4a020c653041500660db8b4900820ec41a08e8f00320e5c170825b0e6a093427b839d0e8509363c98e550fa9084606c808b05ad06de020834115761c847478041068203045608019072e0ce41d88b4905c20e440db41dd8ea6495c1b2806c836f36d455c41619956093200cc16100321fb4020834107623a3c5a4872b18ae49c455d80490bb20b0c06c418d82a62e64137416180321f94020834104d9024e1648054803349bc747804106820304560825b076204345a4841906720b8400c8391157220f40498abf0c3e200c4cf89a917da258c3f786610e3e0584556818d08921d0c0d686af0aca1f54164879503b90636747804106820304560883d16920b8412d83b107b60fcc1fa8b5105ae1ddc93887d5194e15443898aba82c3200c4cf8bed1c8226a44b18bdf07ca0bb467c8df907021ddc15887d5031a159445d86af02c206da049c39d19750066020834101822b045a48211157220f400c8abf13ee21ec5a488591d1e01041a080c1158220f41708c7306f1006693780410682084455c8e8f01822b0441e8b4905c2096c1d883390c3e200c4cf89a917da258c3f7871f0546024c1e592710d320b242738055011a111400c43cb80820d04060808915810a8e40d8d6f0d4d0846020834116920e74108426d81822b0468f8abe84b73a3c020834101822b045a483b103be2afc41b833905c208841bc41df85c22dc442c81de8443012439c84f3054609620bfc5890a2100662e980490442096c09b8013003205fc32f425b81f208862e98cc683bf0f3426841dda4e2329c55d41c58736101c10540418082077c938872b07623a3c5a4833905c20e440e28ad710a60884268844b07fe004c3cb81dd04d21fba0eec659072213745b887e5238214ac23841c583be49c41d8833900822d2474782e107222b3c044c83d1979011e1b2820a8083077c938872b15560ec47478b4900821cd45688047159e07740e4808923a605ec68f8ad482f721744fb83cd07722dc435d857923ca444c5b2843c81130ec45a481c9038a09042138573085a30a2023cad103be49c45a486a101120f5c41e8ad70cb21f9404c926f04da1a243068d728083011c56886d103be49c439583b116921064747833905c205ec78f84af13ee0f2c2b2852d09e61ddc02087e524de11cc2618919122e25a45e08bbf1c461c0a0bdce8f16920b840ef92710e562aac1d88ad501122b3c0ee81c910ba096c2138d1f23a5022604f8ad4808f0ec47478b490672011c0de81c3088a10bc2208795119e14b45b8817a808f3a3c5a48047159e022417083d704d220f44fb85fb15ad0f5e0ef8379997a49c2044c1df24e220d465e40479692011c1088089011a4952023cb4910ba011c02081df24e21cac55583b11d1e2d2419c821105c2096c1ed83f300262b0c34281ab23a60de43658d050aca15e493789f708e62b54261800312310de61cb860b05b6016c56a87d3106e16a2023ce8f16920ce417080468477182c1054019979200620efcb491d1e0ec4164833907ae1ce402482e1159e077c8e9883d047613ca164c3790e720b8416484e70f26036211dc0490e72178c2b880d904750b5e39c82e1011a15c416b84e683bf0ec4747804916920ce4170873906f2214c1108cd904b2))))) (q (q (q (ReplayFast.packedGroup 6 0x67c081846917322e2a0f6c76b000a1e3c90b8e370d390616043800502f21dac04182e110b2034c1b086650772058e7178163157235fc55d41638b0205e41ef8d7f15c62c145d286368107058c3f2808282c700140e481df06da174416d8f5507dd020e002800f010e058404191ee82c30264002408382c20014007808705c221640b18361030a038c04183d105a2118423485c7058a0ac4816847b0025020e0b18185010e05840418b15067a301a041c00510b20b841b080e3001e1a8401f82c503da004c1c1857320ce020c10c86ca83db001442c83610562160400781791afa0134170822f0eee07c40f6862b05ce0bc417789cb15622aec23980750ec21d8c127897512d22fc418686170b29093e2c08d5b1aa6122c10281f9049e05bc0f386171ba90ac600283b9071907c6002818b801e031e0bc87f4808b0e0455e403f8b0205e46be894b112e24644ba896712661fd45f181ed045e00fc5588abb177e354c0f3820504a100fe2528bcf018e0d440c58a7f007e01120f6c3431579058e0438005001e034a0b0c005001e021c0698117800a1dac170885906c20b140718b99002615cc8e040e383820fec22840d382f2107a043c7e502c21cd400282e110b2021c0da84a318e627dc07187950fb2034c64440e399be0f3c4f74021818a0b9448787e31a2a2fe445888e10c3a18842cc833f03e207b401080e3022d021e0b08735000a167417082370032021c5898c0d1635021e0b0800505c21cd411b80190842167442c808703be12bc17c82cf1c6e2dcc3bb879505620a2c1ed82eb0b02058c369904d1896284a0b1cb3501122c22043c00505c21cd411b84210b3a1794043816305d72b0458682a715ad021e210808682c710940b18ab901122ac20b1c01902c6303456741638b020b9415381630ddd021e39a8da50dee0b5425489ef05d6021a0b0c7e5000a0b8439a800f046e00640b08c4b15fd058600282e10e6a003c11b84211b4a328c655801302c2115c0a3443d800a0ee41f9844e828f00140e083d108c210f40a38b7088af00642c0842509ae2ac40b18ac705ca1bba212cf0b0da62c243958380846f0d8411b804d19e9108600288590f121dac46743e3800a0d841dc83f1134640a45e58fc71c263e6c13d43df90c62a221e1c42909090de62148c7a869b00141f88fc686870d44545433d95020d4455943018176098a17fc5810c1a155a018c57f17da39040184265959e162c543422995c62b745c88ada842f492c8e7419f8b7e170423482eb0465061600282c519550506922801c823f160472740158282137a002c7e7002a001400481850fe5001600287e7002a00240c88db911e2131200ac00504a60014031811f0fce00140608331109a085c33f90bb002a067c208819d0fea30440bc419f800a067c10bc11f1afa1f9c00280c10662213440b87e50216087c5b9894b06861fd438f90a302f201242ed857b1bb6122411480cf0116104208fc005023e1f9c060833104ca076c106d2d10fe9067e425820c821f1a0c120833d21c903b630685950b2e19547f68f9d2076043c22b84b501d90506589884915dd01ee3908af6803f160432b860d00f60f7c00f85ef0fde085c4d885150976251c2f884590a7213d45b7856680f7183432b858100f626cc4d889b7126e251c4b182270b2e16542f88f4f035e1a9c22c8925028101ee30686570b020f8c60a88131036067c210807b0a8a0f0a15dc721166509ae57e8b390b4e2b5a113c61d0b61067e3068657182a09ac1f188b5033e257c35484210fe5067e2c08bf1033d085e2c08c150c1a26b20fecaf515e244b457b416d89220a140fe825f0efa248c3a54005800a372c0b6419f928e165c0a08f4e82e32cd470f8b3282db1fcc3f3800881e3089c5994047884a011a03ac5810db21c8c1bc847319fe1bc417886170a9e259a002c075000a2b9c26d40058fce03c4002819f01e305c403a87e710ae27240578e9311e100b6250816e8003150439088e30b021b4c00086f50b3216540b686d3005a07ac248888c800311b401381fd0576185c0008f4e80eb01d40788b3f0fce492460340f180ea05c40788e79042a1fd204ac7210ef2199c17f84930922301c19c809501c23f3c2468c8f05de0bc44d9821685271c84590419f8fce067a063c5810c2e031a126cb17162a2c3c1a68afe83ff428c3fa41f58e423f4a03ac7e700ea067c002caf7000a301a0cfc83f03fe2f8203ac17100ea16dc3f3819f000a134a0cfc5b7107e067c9689184833f20fc11b866a80eb05c40cf83010fca1f9c03a8aef15f22abc56c800515e2160436982e70cce332c377829318962a5c062848709de2bb203ac4f3107e2f8419c81f5066201d4213419f90ae0c043f383d1033e093474984f90fce215c18083d1033e0934279ce9317c109361e88735043a3fbc38c8795083a0932180c7e709b213cc18085b709a50c063f384d90fca0c0427ccccb152d0c067f78301080a1e52279c7e709e50c0642b87351fde08746d287950e320cdc5d58301170e04f47b98c01138513ce5f084d9867207d47498c1901ee0562269cc4b15d90fae6258ac6833f37bc1f541718fce05c456b8ac1033e3ce459f419f82e21f9c5608ad7033e0a9c26a8b0c82e31f9c00c84d909a620fc0b844ef8f4e29f226cc7e7033e134c146883f158a) (q (ReplayFast.packedGroup 6 0x1f9c00580050042003c01f801905d60c0c063400b800a0084007803f05a2094c08b8b3f1afa2c3439080450fce020c593858705a22cfc2478b4303e20c4c11780fd158226343fa880700e2002c4ba83510ef619a415a40458fca058a010c03f000a216404180450fce00845938b1f15962ad432c87e500c60b945878eef08260a9c541808916010086022800510b2020c00c80730042031c1d481910c821532010c03f008a011c02a800500e603043f280190b0e0b8442c822f09661ce46398cd913ee024c0108fe307520f3c00940219afa1fd460380211629024e00288590113077c04940738106011400c803f008e01542c3800510b22ce456b8b4315820f5c17286d3121e24448b487f503be024c1e64055800a216404187e50fce018c123876b16362b0459c8b3f0c1a0f5c4dc8d7301262c32023c045007e020c32c87e70fca00645608b1b0216011c5a186d315ae0b9400286ef018a301c6258a8f167e2c340ef8210808f19642704045807e0014170808306c20154593803f01060014170836100aa0b4459f8721008a2ce41eb80471afa1f9c038c1f10b0e0b4459f800505c2216407e8ac1091a3724070848f0fea0a1c58683510e722a3c0ef8c4680ab001442c864907fa38d41834047800a0b8442c87e700c601545608b9915ce0fec14584c6808b0b440f8803f010619643f3863f15d61f9456086d10e422c6c0858045059e0ab417c8b0c808b00141b082e110b201545cc83fb20b2112c02389f6807f020c0028817007e011400780890fce01c43f285e101a6001417088590e6a369421b80d9101a01ca038c03f008a001400787e70032020c0388c4b160101c60a886670b0e06140028045001e020c40b803f01120b8442c8b7302f61cd406d8dc900e2121c102871711f61ddc13881c1209a43341ed857913ee113a06dcb730032472c3698ad301b62a2a038cb730032161c043894b00e247aa0bdcd7d16b20aba0a8c817007e01140448005001e0b8442c80830fce0f443f280190bc2031c39a8da500e6004c0a3c409028d0226002885902a101c64728d0d07d5011601f87e70112061400282e110b2020c3f28045078a01c459080d90f262ffc02940d9800a0ee421e83f31ca2004a038c03f030a1f9c04480050fca020c0228b110afe00646068b350da600fc56787e715720b9400c80050dde2e943fa81df06da01c42204045808a00640bd80d90da6303459a40d98fe61fd441e844116262ffc06c81ec808b00640224185807e00143f38421003202240c5842102f730345994089807e1372038c00505c2216439c8c73012627dc3324045981a16ca01fc00505c2020c1b087e503e2086416880890d42003c0b1824d008a2c8457286670fce0ffc0bd82e700e200fa022c21905a20014044800f02f2061403887790fce01120c2c7e504320b4404180050112003c0b1824d023e05e46be81f106c2061456f8b01040e0ab417cc7f50c6e259c77a41858fca08641688083000a02240078163049a05e46be81f106c2199c3e58adb0fce05ee126811f0d4235f417083ff05ce00fc0eb904c82c7001442c82e106c2038c007808307a20b140098573080e499a044c2d104321f940028361102e0b8442c80830112058c5998b15164245dc41e860d197a0c5c58383230e7231cc07089f7050e32ec62383db03be30542ef83a082c70864168881702f6058a044c2d1102e00143f38185059e02240bc80710ef20112168d11b0009061640b800522362ccc167883d1ce5058e10c87e5011208640f880830df2058a044c6f9010607c440b87e7024a0b3c0c28b0101122c7a0c2c6f902f235f40c282e71afe16cc77b8b04859f0014162836105c2216439c8c73188e27dc0ef8cbb08a610a47098e5d049f33741194219800a0d84170885900aa2e641fd83e108a1015608b876b000a0b8442c87d700aa38dc5c541f1800a0d841dc83f1197506166bf8ab882c7058c6bf8b1e82c735f40b1417b9afe26aa0b1c1630e4236d44f2809515c5058e6bf8b3482a307240bd859281b70f9443940878cce1232041c7e70fca020c0438161000a0b8442c80db03be058c0a88b39161a2c6c59f8179083e03ec4e8828701fa06140cfc5810aa50546002885901b6077c0b18083010e05e47178083000a216406d81df02c6021c17080d301f627441438151030b0b542e38deb21222ebc0098551238105460bc815082c705ac04941519b6a160455c8b33160a4b1457186d10c6e1fd444a82fd0a39036e043816101b62b045478371167d036e0b080870106058c0c280db0ee60014170873910b231cc4fb819f070e07c400c8c0d02a107c61b082c508a60b54709846081b70014170873910b231cc4fb8055188e205428982cb01b5067e0b18185000a0b8439c885918e627dc2598083010e067c5898d7f1629067e0438d7d0106001417088590b02067c1b083e308a632ec0d683db03da20f432b860d1b4e30520f6cab9258a2a1c5d283510ddd067e2c08d7d045e006420f904500431c845998ad100422a220c2c00505c21ce442c8c7313ee1dac02a8f971732337c1e78ce082c7021c0b091ef01061794043818502c605e420f800510b20d841f1833505aa17042df8469041608cc218902c82c70614041808702f2034c1f18162830b020c2f28087030a07b416a85c10b7e) (ReplayFast.packedGroup 6 0x482187c1d71ce5055655d8ac101d20552183c00d0b9616fc16282d4801b126c24f842900190bf654482f983ae315a179c60f16250bae0c687f285cf163462642e58f4227ac5b38ade85b704fc0d0883701fa0544483816085a331e440d417d820605f2167c1591902054215fc1c110ba15ec34085cf0d990ad60c287f28563100c0e2820b08d20dd42e38103256e0402157c147022e03f40ef85eb02e90ab6394872715310a9e42e84630852114203fc3f113a201fa152c1d70fe507f60fe8af8851b02343c68438800b00141a0428b800a11e2052c00501490a1e0028ddc80cf00140334271800a1722134c005061d099600291fc80af001402b41e9800a07a212dc0051805094e00284ac849b00141af4245800a132a11cc00523ed0886002872e8433001496c4211800a31aa103c00521d9080e00291d883ff001413441f1800a1ed20f6c0050d49078e0028d4083bf001488641d7800a46520d0c00524390646002921e831b0014901418b800a3c120c2c0051f19060e0028f8082f700144f84175800a2d020b1c00510bd05860028ad482b3001457d4155800a2afa0a8c005151905360028b18828f001459e4145800a2cda09fc0051689045e0028b0a81fb001459240f3800a194206dc00507a903660028774818f00145534087800a2ba2001c0050006021c60386a50fe5021e04380030182301c0028175018e001420c806316762cf40c48d7d0cb2428c55187b912e223846718ae5013209145908ad10b0e2f72063c2b9018d01864d08837125a1c8436880611eb60c9411e8fe4815f15ec3d68d6b0109021e001808701271fcc41b82be810f000c038c0050405000e00287f3000601c4031919480e3001400187f300c63e343c480710f5a091c41b80da80e3000c3f980630162011641b8044800700143f9803f010e1964060809324061e440ab87b5015e014c88d8071131e09a417980211086000c079894104c90086002858725b22cdc0108a8c815f00143f98093010e480c0ab87b5018202c44218b35015e2a82049c0870fe620d404980bd8e6a04fa049c7f30126211404380c1106a00fc10f80bd15f22b640578a96817b022410640af93f62fbc3dc4093800a021c96c80b1000a196401f821f0d62025c08b8b730b5e161c07e894b2416239404985fd0e49024e10f8b730e6a0ae406c820500ed02262ea8088810f00143f98835007e46547c68087106e011417087f50e562c342ea80bc810f00143f98f8d232a00fc55f8b4525b202c488d8ad505ca1fd43958b0b015e024c0388b25073e2a340738086816300146658aa681131ccc2bd80890162190c152829f0fb21e540e0815482871e4442988ce822f00144288583164903f600288510f22020c06dcc4b161503660028ad52112075c18f405d8eba01740c440d38eba096c0c440c58e6a1d740c4878920fd02be39a85d50af6290c45f80af098102c642e8733011215ec78d8642815f2f3407f8794812702c423f87ac81131ccc2ea8091238a012c3ca82c31c120b6400940838af61ccc3e8407f88fa4472038c2e300e20842029c79110a6014a02ec78900b901e642e81c911ee196a038c2e106da088202cc05902de24c40fc856908d6122c25e4055829a2e140c6404790a21e4403187330bb615ec05487d90fa2090414f8b770d8900fe00287ea805f21743c487330af638244f1802f05b201b424b81c7117a118c25f400f90ba0b841b080e302b1002e41b8a6a800b1f9c3f28005001e00fc3148047000a003c42d87f500161c7c05790a2808f002c1a78055158100fe002800f10b6002c01f814700f2011c00e87f4808f01c47d5804680f31c7c85192d10f2a15ec0a14071801e332c02ac00b000a0ce41a78206807f003c0058005007e011c1a7805500e22aa202ac03f00a901c618181fe80ab002c02a804781822b0201fc005001e216c0058817007e0c4c00c8047154a2a4454d86d305ca16041538a990af601e453a81c90122176c03886bb0c8e30048338b7105be0a643d49113089d01e606286ee80e70fcc00981c1089901c62ed8070808f011c01f4071800a072442d80910af61ccc2cf8c0104e23c6a023c3130032332a01fc00f0016001401f81c9008e2a4c00e836305b602446258a98808f003c01f800b0e5a011c1a787f4808f00145558363040d00fe007800b000a050401f8aa515262a4454d8a750da6160406286ef096e268c1a68c0715461fd438f92d1086e3f045ff8b71028a004a01fc00b0282332a007c7e7001d008632a8d26802f20f45918ad30cba00c2007c00f0032002c0028021002e07fc1d481910f2210042aa855d11e21c4a010c161002f003c00c800b008a005c00780191819005e007801900160082007c7e7000a21640058071008e00fc1dc83f113460d344e8800f1c2626740a089e1089e0b7c13d8e27224246c400b818300fe1f0c65181fe80e3001442c8047007e0ee41f889a3069a0ac41b18d2b1c260cdc4f0844f03c60b7c13d403f800a2164005803f07fa0304610834f03fd01561a78cca808f001400580630ed600fc1dc83f113460d3403f8e1d00f205dc5c582391732274c0d0403f80160494759828d069e00fc022cccb155100fe005834f107a00866658aa0801f001442c83b907e2268c158814d02a60d8c5b881cd00fe113c16f83868017))) (q (ReplayFast.packedGroup 6 0xd9405f41078cba075c0cb89a5133e26a449b8c8f17da258c4d787ab0c3e316a05fc06b0eda041c843409f813e2c82042c0030e7200340eb811500420ce404485df05c2430405f8197133e26a45f6896302e210741e980850aca15c4214816b089105c604482e103ae05c430581e301e605dc06c82330ca60a8a0cbc189075e380a0b8c1d7000603741058d2b0ca6346a05fc08902e20dd41cd8003058a041c05f829682e3000c083817101ba082c6958db7052d05c616281e301e605dc13c823308561d6a0b5c1ad0d5a1abc32e922a825b027c57241158006040e01e8e7281672a841a38ace801b003405980e783ae020206bcacf06922a1a059c003001a075c04cc0331ce50036006807d83ae0ed2023caa106ae2a1a022c11d0fdd003609281d7004239cc162807105c2075c19c8739001a02240678639008a35f40c483ad133e2fb44868099182a20e432b837f05921eaa022c0470eba147c02240718006477414b40478ae21e343ea404580061d745c28e25078e26a44b18099182a195c1ed86a9035a1642017ca891afe2a3a006c16b001a1ce425982c503ae0ce418382d50b8e040c00985370ae200bc02387770ab601144cf823b075901162d781d717da2f040228b33167205c403e8197176501165f68d7d03ae01144d289370132003c0384099813e2cfa038c00312fe2f045f685af0cc62ecc1ed83e704e6282c94981e1124211541028913092a1c2459d8b150e960df4130827d112d011e001802f05c21f542b181830a4e10cc13192d7016500e63f082f105de16e47528595022a11b41488038808b06240eb8edd075a2004110861f22e6188c1d1866313b607ca017c78d01ad00860178045013203f403887f3010e08f403186590b0e00840ac818d03b6011c10c819502a2039c0b04021800626ec0b080330606018c010865881331fcc41a802f00e21e4404c88c10319026604c802f805e011411e40b180061fa40e4814d025a02ec126402f8006011414d87f3030a075c0388089047203f409f8087016205840d0803305da054416d9015005e0862058c2e301610a6e3f9804503ae01c426a823d9896045a0f9c16f047a0a6a05ecaa90e622c32022c2f3008a02f496887f1108a134a084c84515da2bbc2058ac4817b0bcc02280bd18620a7a05ec07102120bcc0f9885101790bce084804500e20834029c30300a5075630d81d48557000c1ad83331826171c1fd8e42853f1cac5764109808a1fcc41b8108853b02dc517426fa20a0a72120c72b242108763958ada833b2c6c05b8305164d033e30a82f28153000c4ac8a4f0446314c06691e881071e241374045800601c439982ab0af6011410e80630f2221440ed80a90982020c3ec82c1008e0904067829f08ba10440ce8b7713850ad6001857b0bb60dac02492a309d614c406c412f800615ec39985db06d601243d390510586127415a80cd025d0ad63ca90d10025087602282b4832b000c10e835d0329011615580710606000c15580710112011401984d50fe620dc5758b2702162a3c56b800305da21742708b4312a21b4c554901506ce1eb417083db1fc21e52184c7330f2a285c704818305b20b7c03680130a621a3a17ac85d038210244e142b180061eb423f92b4808b01c417180450fe50aae17582a5055601c2075c18d01d6389457a42ad80060a6401b82950bbe1ccc1d681890c160064642804b05860a5c695820108c10a66001873306b6053c4b58bff006a127401d8296852b000c399835b029e128c895800319460a52147c1d7151e2a1c53c8c9d1505074e2c082ed1ed5046608c8002821f000c1b588510af61ce42ed87a7009232b4275845f2546090422e8c8a81df2144087834a80f3074c001407180f201c2073c0e701dd07c60f887ee80f301e43fa82078e42081c3f9422da30e2b62000d157000107ce0c687f080f3000c03c80631afa062432c80890fea428c0bc82b9007a0b746038ae5162a07b456882ed05910666001885307fa345c63881990206384473741d5874a20120aac9df13b50486001885d06b601a40e383f90bee118c214411d855a2c1c3988aa2812705bc313868c80f3024c03840578806313a021c003007e1d741ad807902a2051c368813f02f61a840908117048a080c147811d03be015c0ba883b09161d840ea8309118624ac02181f2823b000c090835b023905268518179058a0afc04e414180060f2442e835b01c604de3ae818917321f5a090c0030b9e1cfc3c284c2823b009415840e983ae1fc206bc39b0ac503063908b3e81131fa4001406f823a2bda01fc2f5000500761ed91be803338943ff86151625003e61289da801311d40e280128007000c004801909b20302004c0090182000c00c800f003a4914001801901820024007885d0672072401f88f70112175c037804f026e15d406b8795002601b42b982df1e9a1b3c02d83908013000c00480c10006006488d834f1572052400180c10032446c1a7814103ae00dc21340c1800603a40608331024203a400180a300310486001800900060064074885306720cba074c1550242000c1a8834f066208b45448a8f00060d441a78331045a03a40a8422d90ba0b840018019189a164c0e484290ae600fc2eb82990d9e016c8d4412182420be455d412180060d3c1a8800903ae006401f830f045a) (q (ReplayFast.packedGroup 6 0x2240a6824505c2217407183c90d421b440a8808702f60b1465580710a6e00942c0804302ea077c03a87630ec201646368d530916081412881e7040637544b38617005901662c086d112ea25ec5f8894b123a093417882ef01860162021c85d17321f5c3ae8b8516fe33fa012c2c500e202240a6885d010e02640128933127205d45e088751236010c5114045801a051c010802b02a20d5c06386d10e420d240b082e1027e021c0bd83390082217407182bd0f5a1d743bb8b9902ea02240a6804501fa08e404a80578da2016c337867100ae25d4636883b040a09440f38ef9177a0bc4177896712fe05b202bc969172a015a02dc6d11b5e124c2488057128225d44d885b5107637fc411405792d226044a586f10e8a0bc4177817e808b0b1404e4041801a0be40a3402b8006003409f8087028e008419c802b022e1c9c0228161068e0bb406386d100821fa405f80fd047209941438dc910323bda022c003001a051c0108339010e00ac08b8727027e01143f483730022053407e823904ca11bc3338941128a25a45f8891b041e145c0ec8057018e045c0a382030462084202bc03f022e051c0bd822f048a1b4409d830c808b00340a380210672021c015811700831c9c00e402b8006043409f814702f600cc01e8313018e1b4401587e9039219e494880910022053407e82390ca6182c163802f128225d45e880ad1f9e082407082250a92063c05d8e9c805f00fc5f88947129635a47a782f105de08aa015c003007a01f200ec1d70fdd00360018021003a0114010801d0226000c0068041003a00bc42e810d0fd200ac08e873b1a3e2cfc5938b0d163606740b98bf1063900ae0018041005e00343f4811f0392007442e80210672334c04886532146182c02b8b3f13ea2bac5548b2716361b44163805b0126143c04f83a507460aa40b78941094202b44b3802a813f1b444028a0f134a267c3858c8f121a1b5c6d89097015a0c6a049c0030392430414580d50a920c4407081e71d2e405c379405b8006008419c805b0122182c0e4885d19a6194c2ed83c90eba07a43b4876701260aa48af852512822294243811b0f6e1d4a02dc0910392217466988f701c60e44009805b0901024e00187e9218217dc145842901aa2db44bc83108083000c00e80210082011673e8cbf006620dc02240418042007419c800d0226004600183c910ba072447b80410d960e9c24b90c105be0042020c407097d0076010801d0126000c020801d005e00cc0bc8d1f167e2bac56b8b27161a0bb40b44041803a00840208093940620dc62b808595120d2456840618006430495592b523ca0b2c407404180060074170802f001a2174010833900661fa4626869307b60e5c1e390c1074e15e493386530812105c09b9113170a010459f8aeb15ae2c9c586810b245e2d0a020c8372441007600182e1005e003442e802106720504071801d00c2021459f89f515d62c9c54786d10b0e1c840448b1b0fde185467f8b0d0f5a0af43bb8b991686060c04982630a1e01044a0897501ca1c04381820504a2079c77c86f305e20bbc4b3828512fe097c3a340938176402496b8321141e028449983a50a9d02161708141106e022468f871f02f238243bb8c57162a2c8433382d080c3000c00e800d05c20504017803d0fd205e408f8d1f167e2c3404f8b1a803b00341708141005e008419c8115003a2cfc5938a8f0da21c84044810b1636018458680b71ce22dec3fe8111128240ba030c00300420ce4006811505c20224090885d0e720af403083a700b60a0c13192b5085202d435a824e80c30034017801d05c2008419c885d01c61eb45cc8b430eee0af40a08b3f01122c6c0858115151e1c843688aeb13ea0a9c030850f0a62149c5bd804112ea02bc35b820a80832fc44c087fd12961d1c23682f105de09740fc8092803b008419c82e1028220dc0448e7310ba1eb415e87770082182c00e82828083000c3d68777057a045442e80610a4e010434a8429080e0212020c3971002267c5f68041103501860018121255601842038428822b000c17081c90d260a9c1d390c0805f000c006885d00420ce401781151cfa32fc01985d1039220dc027812d826a03e42b582d908a611441cb90c107b607bc7aa4115805e003401083730227015c083caa906ae2a3a02bc837076900be0068021067200bc02b80bf140620dc04481031ce61854170885d0af61eb415f82bd026e1ddc16891bf0ca60f6c141928882072b241a48a80817f000c2e881c9189a1a4c05f81ab082e43042bc8ce71ea9015e017800d00420ce420180bf00ae280c0bc8d1e80af000c20180bf10ba015c15f9289057a064c7698496817f000c21a8692805f0b84006885d00420ce4044814101c60524162809d005e2cfc58d80b7161a1b44378896f17f202642c0809f8c2a33fa04cc003058a01c4655837301120484042860b074e0c04776408582420e24030c00304c602d423040258006217401281c4805f003441b81490fdd0036001800d03ae0264073400d80fa075c5bd803f001a021405f81d70832008431c83d70c1e022462c8167013e047c017812d126e323c4bb81b11f9e044c08886a90642257c4ae8b1517da018205fc00303ae040a042c07d03ae18e40eb8b7b03ae39cc00681d7022a008419c80890bbe1ce4042809f020e) (ReplayFast.packedGroup 6 0x1dc00680170112008419c80110016177403a8071031201ac03285330a4e0b8439a852d03ae00ec066808b01c245ac1ee80dd0032347c4d2899f088208746478bed1f3a287c565408b800604c409984450622090c38a406b83ae10ea032c07705c2003439a87d50a56159403280171922008419c803b0022002c04485dd00ea01ac13f806900e206240eb808b037a0234002813122d608041ee8181019e006468f89a91d861102002c0710312075c05d82a100320574002899f07ba14fc61a408d8006033482d81308117075c39a80130aaa086c7d988fb07b6437452383dd0302207c64a801880ef000c00680110016005c0388021067202242ee80750312075c01d87352182022c0c180d904c603cc0fd92a3017601dc095821b0e26164420b8129090e0f6c0d581a30302001458783990875022e00190c105c21f542be808d23ca0a0460e81c3255201b203ac00305c21cd40418b8501aa070c5be81310f3e0e2a038c1d7009500e664a82e4802f000c006800b0022008419c84b3006602242ef80170f1201c200bc0210022035c03781030c3e280c0eb8189075a26944cf89a9126e323c5f6896302aa085c00b828f0da60d2401c9039159501c639a807100ea12744b5407580060b8439a89e9218200ec7368f59099a090c3ea831101a22e12038c00305c21cd44f490c1056632dc95182c31b36004c03681bb18fa01c424e875509061f14275407189d21f145ba404f96ae000a005c0030022008419c800b1cfa32fc019804f005a01c441b885d03921744096407180060084008800b03ae39f401981d0805b031c1a381608017000c006802106721cd4170802d0016217426a804d039632dc12c87d90fb632ac3c487950306061c617400b80420044016806f001a0ce401d82e10e6a075c005804d01a632dc04485e50206328c0098071143603fa038c5e513de170c16a84a921f200140d28c7680cb1e4c2b687d48017075c0108011005a003450183ed000600840818fa9094601bc19c803b05c21cd400580e117fe01940d380ff033623245be8c1d17aa1ddc0938397040a11dc1948465134a269c27688e713062ec4092832715a5002e00589ee80df05841a481508017194c7d484a30e6a062400580650846249c16840658f2a262a005cfa90312022c3c98571072a23243ea800b030602ec0ad402d800600340088021067200f405f81d7011210ec39a802d00b703e407a81b6805b000c01e8021067200ec016804b997a045a01dc1f7000500b600182e1007a1cd4069802d09ee00ec25488c90b8e1ddc329842310720b44589403b800600f406680b90272068c21f874300320e5c4d2899f126e2f7c1148df90bd100b639a8ca2802300840088339001a2f640168249008208540c281d100060ce4399857b0bb62ffc01a814f18f606fc07b81ab07b604c436380cd0c161274389896b0eee07a48df402d800600ec0108011067200345ec8041215208540c287e91d3200b201dc00300220034010833900760924762806516be37b407d8c1f015100ee17b80028023022400680210672016c037911b007604fc59381071cf2042c58d803706f200443c9819d126624e46468875053a012c1118d651b8a0cca025c00300420ce41bc87930792012c07092771dc6129c28286530ac5012e00183790f26072488d83c910ba0ccc2a480d5019a129c048871280770034010833900b601bc88d8071073a012c00d883703a2000c14c830901160fec14b85f7007611dc24e808e80e3000c044800d00420ce402d806f22360f2442e803706f20724008804f25a21e4c68f814d01fa045c3338075128222947e7848701c21c4c6b2871d0162152449c80d5019a21d40388091970a14147a6840c80eb000c0a68037048a045c010833900de03f400883790f26023488d804f079225a45f880b11ada182c933813d24da359419692770bee38ac13a807183d20864697406f80060f0c3c984ab0cfa3594155826f020243a42fb405b801a00840eb911b00b6041c01b80bd0fdd016e006911b03ae016c74c80c680b70224006805b2236075c010806f008e177c02581d10006446c15682c3134a0a5c64780e11d323c4454d406f801a446c0eb806e80b7003402d81d703a20a54006406f806e074202dc73522560b8411b401b818e0d5c0a8400d801a061400d802100b20dbc166405982b20d140b0405789a22bf200dc00d030a006c1da404595460d4c57b404386a62a6a00dc00d030a008400d8c570055006e001801b001a0ba40bc802480572a241aa8af680370034010802b003601060ac8353018d006e010800d005608540c2801b215202243f7802d06a61ca457b402d952e2a8420d8a9a8037000c010824905f601944ac801b16be37b47f3402b801a0614143800d005a0224015402d801a00840128179187201bc1aa82fc805700ac060872116662c54590841b15ed00ae0068025830a1fba006c03f00420ce4006817b028e021c09f802b02a20d5c1a480c702c21c843688045022e0104044814d048a009407e823904ca00b42378667128235cc3c0813b12d2184c177830c805b000c11c80fd029a0b8442e80e30792054408b81470da21c840bd8121005a05d40ef82af00ae431c77b89750ec6194c17882ef17e2499c305868c805b2e645c287d6804b000c0a3813f022e)))) (q (q (ReplayFast.packedGroup 6 0x1fa42d1402184ee297c802876d05ad006e001800b0fd21ce461c819504aa003c0088293004e006c390863e8037058c0c2801b00420eb2013c721032100860c2899f17da03c420d81fc8037000402a8015071e0f6c2028013173215c41cd87d1046603743ae865317d500560018001072e40142bb800100aa1db41b2842d0fa208cc30587770ca63662008c00b0049003e0c28e028017000c000800b001e032c008818b005a16f400e40118006000400780cb00160044968801d0b7a347c65f40118006000400780cb006600dc2de807c801f000c0008369076600f4349800503ae012c001800107660da4349800503ae1fa401e8b11003a09042208179001e160400883ad00d6155c4cf40118006160400083b3048e020c2ab875d133e4102007c00300020ecc170826d007a1fa41b48693000a00740bc8795005200ec22082410e3e075c588805d0ffe26944cf8937001e01ac008872b158e4b0c0188b008023000c464805b019a037a005c00b041a000c000800b019600cc01b85bd214603a2005c00300020da41d98693054a001600182e10766305c1fb8853245100060028001001600840ac835502a1001600280630042002c00090b9049219640c4808900220ec439587ef108a025c577825307d22bda008c003000a002c000802121720924160802b0e4203bc005800d831a1fba000c021001600340208991000a196419c806303d20224008801b10a24204854800125a208b43f78845020a18644ea8aed0da612c401340018042002c0068089003626440028851210242a432c80110b02018c0f480410672076c00a8045214635f442281050c3208b44ea8027134a267c4d4870b126e25dc46a890d0dae0bc400040278c2a16040ea8805072e0e8c01f82f105de00bc0138edb129d00fe0018ef9112e079c4998267062100be1d182f105de0dec0f585f48037002c006818d03a20056010800b001a00144c883390fde1c7c851803517fe103c63d400d80420034005801500720164002865900c641dc0c48089045a04243f74015800612cc010800b001a0164002865900c6043c0c487e901d6033c4d2899f135224dc647890d12c6005437c81b50296047c0aa85f30036225c2738eef0156116a00dc0050cb2047c010800b00b2033c0a585f3031a261474b8315031e2b3c0768ac8802b002c0028659004201640c4818d002a35f41b782c917ee2b62006c003001a03bc002400d801a002c0c68005012e39ca006c003000a0b04005818d050e000c024802106721ce49518289000a0b0403182550fd2002c0c6865906321fbc4d289371cb60c8405d801b001a0aea00dc00301b601b418881cf01ee08fc93b400d800600fc00280790cb21fa408f80cf00c6002c18c89a5126e0b040c6809b0fde396c2ca84671afa40dc19080a71352258c4bb8c8f00921ce41448255062608bc086802102be06e40648013113a14dc2b888ef09ca0d642438499014a06bc7f6927703ca2c843be8442801700140218021001639f405180210086002c0028e7d0036011c00186590c1e210c63880e100c606641d689a5191e3e74758400b8006043402180050cb20084005817b010e00b463880a30112038407d8145029a047c07e860d1f3a19544a08bf104d2165408b846d006e00bc0318d7c801700840218089000a0134051800b0232003432c86150b024b4403181e90fde04141a38ad308e633f4511404d8006010c010804d006602cc9688e2c809b00141fe80210672214c0d94043800a014c010804d008619640378089020618542c0806306060ae40c4808519fe014453f4053800600840268043000a196403780890206185406b884300c6214c17083ad0fde269438f8721126e021419081430f2202ec0c1852d04c50136001803d0112010c002865900a60b9c0268087029a051c0b08117028a0bb40cf404d82f2001432c81f1019e1fbc0f6884303fe2c4c0e98b048087000c00282dd06160012008c04315dd003654c8347158d002e2238a9a800b00840028011001a061400589912172005c1094039899e0a7a00bc0030e6a0f040978b850569002e0108011000a015c0c2800d0426000c01089910e6a016485c8339036a1fa4024814b196e41449518a2704f226c44d0812309c60c62002c003000a00440108e7d006632fc016883703a10016001800b0022003401083390e6a0b84002885d002e280c0378837007201340e587d90fb61e5403087e90a6607042f08f548073000c06282b1057a1eb40448397218214cc3bb8795100200e417a4017800621741708735007a1fa46268693218215e42968f410f2a06ac9334005801a0084005801103ae005c038800501ae0224081861f00ca0eb43ff875d010501960108a0303ae26944cf8c8f17da085c65e828f00a30d2456340058022002c006801700e2075c1708021067202242ee8075031201ac00287770f2a01941ed8743072e0ca44cf8bed0fde014410e4065a37e09043f74005801a005c04480210672004400585dd00ea01c40c4806b03ae00ec170807700d201942938533011606f40468005026203848b581a703520f743a18181072e006468f9221134a110410e853f07ca323c7818aca811701dc00680170112008419c80110016177403a806b00ca14cc29382e10e6a14b4034808f07760014045408f8006) (q (ReplayFast.packedGroup 5 0x14b200ac7ef106e002c00382470049003e0038001223a4a1400c80b512f20052005c00700160004007806300ce483a016c1071995003e0058007001e20dc012c1070fe9003e1da800b811200940058001005a019c10f800e805b018c012400b8002001c008800900620fdc05a8033005a005400580631be63f52012c025000e000400887ef106a20dc0018b3f07e2280c603401f803e0b8403981c7170a0a32001c695000500d6195800280673f0c0014031982e000a017c263000500b680d8002804f0ef40014021983a000a00fcc7d0005006e609800280330d6c001401796d2000a00ac311000500461d98002801707ec001400986ce000a003c0070002087c000800700c6019c005818d0012002c0c68001000e018c0338659102e06240088791002e30fc04480cf0216006400680150fe6267c38f89910296243435885f3027249cc69b40178022001c031800100ce002c34c8015831a1fcc01c800c8023001c031800b0002019c007c0210019001e003800f25a20042007c00b000e061400789910fe5003e00180010fde1c7c8518035080a1682003c00700160614016800980b21fca003c00b030a001c00587ef003600ca003c007001606143f78003002e0ba40058020800f0024003800b002200e461e8440801300bc003c00900160614003826b001612cc08687ef004e16043908021036a005432b800f03121fcc8718a5b20ee25044d884f107b211c2007c789001d00564f28af5163e2b3c11a86671362324a007c73d0cae1fcc02f801f128226c457882571589001e001800900161fa42598185021a0c4c0188c39001e31643f78235052625044d880c1023e0f2c1fa8667077e152c15b8721000d002600581850002005401b800902ea012c001813f0016061417480170f4e096c0a3848703e900de0a2800b02b200b402c8cb0805b002c0c28031050d00560058185005a0054005803a8013000c7988055092e03740048365076d005600180150fd20dac0248739002e176c2bd87a7254613ac22f849707a600dc6f0820a806f100c105402d80060054005818505d200b2018c00306d631ba00ac00b002a00c401b403b80661fba01bc185004a00ce01c87f280630054017c00b030a00b63f7801b80060dac38f82d302f10056005801b04d6000c00d873906d60124951800b0fd2058c000818506ee00440138015004206d465b905104f62d341cb83290fe626944cf814b126e323c5f68471085e207c40981550afe00c45f483bf08360e12010c36f00f50056001800100aa00840008055030a00541c983ab071e310c20a8233034e1d441ba874f009e0772013c0030016) (ReplayFast.packedGroup 4 0x36002800b06921322004c001000600a40448b110022001c15881d70012185400683ad0fe6267c50182ff01ad003630a858103ae000c003800106ee091c15280d705fe195c499899f12ba1aa411383210676008c3ff40098002000c5ff8da507e6004c0a98016800b002c003872b14fd000e0058003001a081a001c00b02f2428c000800305720012001c00b21460b8400080110032022472d81790e3e00540c480090526006c00e885d1c12000c3bb83db07e615842ad801f106e161411d91be803f030400540098016428c000801102f2002400e885d000605941f9401d800e039a004c00b214600240008011000e009c1f8817d0292073401040158016428c0038001002a075c00e808100370004008800707e24474695801a803b001c000800b214600540eb801100fe020200cc00b0e42051a006c00b000e1c84015400b800e002c000800d00c6019c00e400d8016001c0a8800d030a32040ac400d801a002c00380890032007603787f4803300040088029001d0036044801d10ba00340058147000e01bc603401590ba2e040088009003d00360008011001e0fc4001400b802a002c000821f02ae003200ac0150fde20dc0eb8185106a002c0038089003200b45544019800200440038735006a002417081830972092c039802f0f26))) (q (ReplayFast.packedGroup 2 0x240ab821f04920baa004c0050016001c73c8837001a00140058089000e39e441b800900020044007400d84921fca004ce7d0fe500160018007000200140ab821f00c606340338e52800b00240c2800b001a0a7c6408004801b00240c280070006065472940098006002c0008029001200343f988370799) (q (ReplayFast.packedGroup 1 0x2410f8007000606341674009800600140c28007059d000e00280010006055c00880070016062c014872b022e0ac40eb8270800b001400180070002) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438034 : (runProg 6 (evenMask 217) (s2438034,get4 s2438034 0) p2438034).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h60 h61 h120 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u114 := (R u50 Z2541 50)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438034 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3180 u58 58) u61 61),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z896 u114 114),Z3945,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1570,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),Z3353,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4021,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1743 u114 114),Z2415⟩,⟨⟨Z516,Z3611,Z516,Z516⟩,⟨(R Z1292 u58 58),Z4103,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1886,(R Z2615 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3803,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1450 u61 61),(R u57 Z2070 57),Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3236 u59 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3961,Z937,Z937⟩,Z1593,Z2342⟩,⟨⟨Z368,Z3417,Z368,Z368⟩,⟨(R u70 Z1100 70),Z4040,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1778,Z2435⟩,⟨⟨Z557,Z3663,Z557,Z557⟩,⟨(R Z1345 u59 59),Z4126,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1935 70),(R u60 (R u50 Z2649 50) 60)⟩,⟨⟨(R u71 Z723 71),Z3874,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R u122 Z2157 122),Z2846⟩⟩,⟨⟨⟨Z141,Z3274,Z141,Z141⟩,⟨Z979,Z3983,Z979,Z979⟩,Z1627,Z2367⟩,⟨⟨Z433,Z3473,Z433,Z433⟩,⟨(R u71 Z1148 71),Z4062,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1824 u44 44),Z2474⟩,⟨⟨(R Z601 u5 5),Z3718,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u60 Z1379 60),Z4160,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u7 Z1971 7),Z2707⟩,⟨⟨Z775,Z3901,Z775,Z775⟩,Z1516,(R (R Z2219 u105 105) u123 123),(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1022,Z3999,Z1022,Z1022⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨Z474,Z3570,Z474,Z474⟩,⟨(R u120 Z1207 120),Z4081,(R u120 Z1207 120),(R u120 Z1207 120)⟩,Z1846,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z635 6),Z3760,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1406,(R u71 Z2004 71),(R u50 Z2759 50)⟩,⟨⟨(R u65 Z824 65),Z3920,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1541,(R Z2273 u124 124),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u122 Z3197 122),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3949,Z905,Z905⟩,Z1575,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4026,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1748,Z2420⟩,⟨⟨Z525,Z3616,Z525,Z525⟩,⟨Z1312,Z4108,Z1312,Z1312⟩,Z1895,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z691 7),Z3830,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R u57 Z2078 57),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3258 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z3967,Z947,Z947⟩,Z1610,Z2351⟩,⟨⟨(R u1 Z377 1),Z3427,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1110,Z4047,Z1110,Z1110⟩,Z1786,(R Z2458 u44 44)⟩,⟨⟨Z563,Z3682,Z563,Z563⟩,⟨Z1353,Z4132,Z1353,Z1353⟩,(R u70 Z1944 70),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z730 71),Z3878,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,(R u122 Z2162 122),Z2858⟩⟩,⟨⟨⟨Z187,(R u60 Z3283 60),Z187,Z187⟩,⟨Z989,Z3987,Z989,Z989⟩,Z1634,Z2374⟩,⟨⟨Z442,Z3500,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4066,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1829,Z2484⟩,⟨⟨Z612,Z3724,Z612,Z612⟩,(R u60 Z1385 60),(R u7 Z1977 7),(R Z2725 u61 61)⟩,⟨⟨Z784,Z3906,Z784,Z784⟩,Z1520,Z2250,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z4005,Z1034,Z1034⟩,Z1695,Z2395⟩,⟨⟨Z490,Z3577,Z490,Z490⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1850,(R u50 Z2548 50)⟩,⟨⟨(R u6 Z648 6),Z3776,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1413,(R Z2035 u56 56),(R u50 Z2771 50)⟩,⟨⟨(R u50 Z849 50),Z3927,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1550,Z2281,(R u122 (R u121 Z2982 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u122 Z3203 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z3953,Z919,Z919⟩,Z1581,Z2333⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3384,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z4032,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,Z2425⟩,⟨⟨Z530,Z3629,Z530,Z530⟩,⟨(R Z1316 u89 89),Z4114,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1912 6),Z2639⟩,⟨⟨(R u7 Z700 7),Z3839,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1478 u125 125),Z2117,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3262 u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z953,Z3975,Z953,Z953⟩,Z1619,Z2358⟩,⟨⟨(R u1 Z386 1),Z3437,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),Z4051,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1798,Z2462⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,⟨(R (R Z1371 u89 89) u123 123),Z4139,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1950 70),(R u60 Z2667 60)⟩,⟨⟨Z752,Z3882,Z752,Z752⟩,Z1507,Z2185,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u120 Z3298 120),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,Z3991,Z999,Z999⟩,Z1638,Z2381⟩,⟨⟨Z453,Z3524,Z453,Z453⟩,⟨Z1191,Z4071,Z1191,Z1191⟩,Z1835,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,(R u60 Z1391 60),(R u71 Z1991 71),Z2742⟩,⟨⟨Z790,Z3910,Z790,Z790⟩,Z1529,Z2256,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3328,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4013,Z1041,Z1041⟩,(R u50 Z1705 50),Z2401⟩,⟨⟨Z501,Z3589,Z501,Z501⟩,⟨(R u57 Z1235 57),Z4092,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R u70 Z661 70),Z3783,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1424 u124 124),(R u120 Z2043 120),(R u120 Z2793 120)⟩,⟨⟨(R u50 Z863 50),Z3935,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1561,(R Z2297 u61 61),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3219,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z3957,Z929,Z929⟩,Z1587,Z2337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3390,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1093 70),Z4036,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2431⟩,⟨⟨(R Z553 u44 44),Z3653,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1330,Z4121,Z1330,Z1330⟩,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3861,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1482,(R (R Z2141 u44 44) u58 58),(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3267,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z3979,Z973,Z973⟩,Z1623,Z2362⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3446,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1139 71),Z4055,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1805,Z2470⟩,⟨⟨Z580,Z3712,Z580,Z580⟩,⟨Z1375,Z4146,Z1375,Z1375⟩,(R u7 Z1962 7),(R u120 Z2692 120)⟩,⟨⟨Z766,Z3886,Z766,Z766⟩,Z1511,(R (R Z2195 u44 44) u59 59),(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z3305 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3995,Z1003,Z1003⟩,(R u1 Z1647 1),Z2386⟩,⟨⟨Z463,Z3564,Z463,Z463⟩,⟨(R u120 Z1198 120),Z4077,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1839,(R u57 Z2499 57)⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1396,(R u71 Z1999 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z806 1),Z3916,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1533,Z2264,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3339,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4017,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1721,Z2411⟩,⟨⟨Z507,Z3598,Z507,Z507⟩,⟨Z1275,Z4097,Z1275,Z1275⟩,Z1880,Z2594⟩,⟨⟨(R u70 Z670 70),Z3789,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1433,(R u120 Z2051 120),Z2817⟩,⟨⟨Z876,Z3939,Z876,Z876⟩,Z1565,Z2304,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u188 188)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3181 u58 58) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z897 u114 114),Z3946,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1571,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4022,Z1057,Z1057⟩,(R Z1744 u114 114),Z2416⟩,⟨⟨Z519,Z3613,Z519,Z519⟩,⟨(R Z1293 u58 58),Z4104,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1889,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3806,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1451 u61 61),(R u57 Z2072 57),Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z3962,Z939,Z939⟩,Z1599,Z2343⟩,⟨⟨(R u1 Z370 1),Z3422,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4042,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1780,Z2438⟩,⟨⟨Z558,Z3665,Z558,Z558⟩,⟨(R Z1346 u59 59),Z4127,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1938 70),(R u50 Z2650 50)⟩,⟨⟨(R u71 Z726 71),Z3875,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R u122 Z2159 122),Z2847⟩⟩,⟨⟨⟨Z161,(R u60 Z3276 60),Z161,Z161⟩,⟨Z980,Z3984,Z980,Z980⟩,Z1628,Z2368⟩,⟨⟨Z434,Z3488,Z434,Z434⟩,⟨(R u71 Z1150 71),Z4063,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1825 u44 44),Z2476⟩,⟨⟨(R Z602 u5 5),Z3719,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1381,Z4161,Z1381,Z1381⟩,(R u7 Z1973 7),Z2719⟩,⟨⟨Z777,Z3902,Z777,Z777⟩,Z1517,(R (R Z2220 u105 105) u123 123),(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),Z4000,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨Z477,Z3572,Z477,Z477⟩,⟨Z1210,Z4082,Z1210,Z1210⟩,Z1847,(R u50 Z2542 50)⟩,⟨⟨(R u6 Z638 6),Z3762,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1407,Z2005,(R u50 Z2760 50)⟩,⟨⟨(R u65 Z830 65),Z3922,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1544,(R Z2274 u124 124),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3950,Z907,Z907⟩,Z1576,Z2329⟩,⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4027,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1749,Z2421⟩,⟨⟨Z526,Z3619,Z526,Z526⟩,⟨(R u122 Z1313 122),Z4111,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R Z1900 u69 69),Z2626⟩,⟨⟨(R u7 Z694 7),Z3833,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,(R u57 Z2080 57),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z949,Z3968,Z949,Z949⟩,Z1612,Z2353⟩,⟨⟨(R u1 Z379 1),Z3428,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4048,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1789,Z2459⟩,⟨⟨Z564,Z3689,Z564,Z564⟩,⟨Z1354,Z4134,Z1354,Z1354⟩,(R u70 Z1946 70),(R u60 (R u50 Z2661 50) 60)⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,(R u122 Z2163 122),(R u120 Z2886 120)⟩⟩,⟨⟨⟨Z188,(R u120 Z3292 120),Z188,Z188⟩,⟨Z992,Z3988,Z992,Z992⟩,Z1635,Z2377⟩,⟨⟨Z443,Z3501,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4067,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1830,Z2485⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,Z1387,(R u7 Z1978 7),(R Z2726 u61 61)⟩,⟨⟨Z786,Z3907,Z786,Z786⟩,Z1522,Z2251,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3323,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4006,Z1035,Z1035⟩,(R u50 Z1696 50),Z2396⟩,⟨⟨Z493,Z3578,Z493,Z493⟩,⟨(R u57 Z1226 57),Z4089,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1851,(R u50 Z2553 50)⟩,⟨⟨(R u6 Z650 6),Z3778,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,Z2038,(R u120 Z2781 120)⟩,⟨⟨(R u50 Z854 50),Z3928,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1553,Z2283,(R (R u122 (R Z2998 u114 114) 122) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3204,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,Z3954,Z925,Z925⟩,Z1584,Z2334⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3385,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1086 70),Z4033,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,Z2427⟩,⟨⟨Z533,Z3645,Z533,Z533⟩,⟨Z1322,Z4115,Z1322,Z1322⟩,(R u6 Z1915 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z703 7),Z3840,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1479 u89 89) u125 125),Z2124,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3263 u123 123) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z955,Z3976,Z955,Z955⟩,Z1620,Z2359⟩,⟨⟨(R u65 Z396 65),Z3439,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4052,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2464⟩,⟨⟨Z577,Z3707,Z577,Z577⟩,⟨(R (R Z1372 u89 89) u123 123),Z4141,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1951 70),(R u120 Z2679 120)⟩,⟨⟨Z755,Z3883,Z755,Z755⟩,Z1508,(R (R Z2191 u44 44) u59 59),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u120 Z3299 120),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,Z3992,Z1000,Z1000⟩,Z1639,Z2382⟩,⟨⟨Z454,Z3545,Z454,Z454⟩,⟨(R u120 Z1193 120),Z4072,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1836,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z622,Z3742,Z622,Z622⟩,(R u60 Z1393 60),(R u71 Z1993 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,Z1530,Z2258,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3333,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4014,Z1043,Z1043⟩,(R u50 Z1707 50),Z2404⟩,⟨⟨Z503,Z3591,Z503,Z503⟩,⟨Z1237,Z4093,Z1237,Z1237⟩,(R Z1874 u5 5),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3784,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1425 u124 124),(R u120 Z2045 120),(R u120 Z2794 120)⟩,⟨⟨Z866,Z3936,Z866,Z866⟩,Z1562,(R Z2299 u61 61),(R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3232 u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z3958,Z931,Z931⟩,Z1588,Z2339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3412,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1095 70),Z4037,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1774,Z2432⟩,⟨⟨Z554,Z3656,Z554,Z554⟩,⟨Z1334,Z4122,Z1334,Z1334⟩,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z717 71),Z3866,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,(R (R Z2143 u44 44) u58 58),Z2843⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3268,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z3980,Z975,Z975⟩,Z1624,Z2363⟩,⟨⟨Z421,Z3469,Z421,Z421⟩,⟨(R u71 Z1142 71),Z4057,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1811,Z2471⟩,⟨⟨Z590,Z3713,Z590,Z590⟩,⟨Z1376,Z4153,Z1376,Z1376⟩,(R u7 Z1965 7),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z768,Z3897,Z768,Z768⟩,Z1512,Z2203,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3306,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3996,Z1004,Z1004⟩,(R u1 Z1659 1),Z2387⟩,⟨⟨Z468,Z3566,Z468,Z468⟩,⟨Z1200,Z4078,Z1200,Z1200⟩,Z1841,(R u57 Z2502 57)⟩,⟨⟨(R Z630 u69 69),Z3757,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,(R u71 Z2000 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z809 1),Z3917,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2267,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3341,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1053 u69 69),Z4018,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2412⟩,⟨⟨Z510,Z3602,Z510,Z510⟩,⟨Z1281,Z4100,Z1281,Z1281⟩,Z1881,Z2597⟩,⟨⟨(R u70 Z673 70),Z3791,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,(R u120 Z2054 120),Z2818⟩,⟨⟨Z882,Z3942,Z882,Z882⟩,Z1566,Z2306,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3183 u58 58) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z898,Z3947,Z898,Z898⟩,Z1572,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1063 6),Z4023,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1745 u114 114),Z2418⟩,⟨⟨Z521,Z3614,Z521,Z521⟩,⟨(R Z1294 u58 58),Z4105,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1890,(R Z2618 u59 59)⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,(R Z1453 u61 61),(R u57 Z2074 57),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3247,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z3963,Z942,Z942⟩,Z1608,Z2345⟩,⟨⟨(R u1 Z373 1),Z3424,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4043,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1783,Z2449⟩,⟨⟨Z559,Z3666,Z559,Z559⟩,⟨(R Z1347 u59 59),Z4130,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1940 70),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z727 71),Z3876,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R u122 Z2160 122),Z2849⟩⟩,⟨⟨⟨Z162,(R u60 Z3277 60),Z162,Z162⟩,⟨Z982,Z3985,Z982,Z982⟩,Z1629,Z2369⟩,⟨⟨Z437,Z3491,Z437,Z437⟩,⟨(R u71 Z1152 71),Z4064,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1826,Z2482⟩,⟨⟨Z609,Z3721,Z609,Z609⟩,⟨(R u60 Z1382 60),Z4167,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u7 Z1974 7),(R Z2721 u61 61)⟩,⟨⟨Z778,Z3904,Z778,Z778⟩,Z1518,(R Z2221 u123 123),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1031,Z4003,Z1031,Z1031⟩,(R (R Z1687 u105 105) u113 113),Z2393⟩,⟨⟨Z481,Z3574,Z481,Z481⟩,⟨(R u57 Z1220 57),Z4084,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1848,(R u50 Z2545 50)⟩,⟨⟨(R u6 Z642 6),Z3763,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1409,Z2011,Z2762⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3923,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1547,(R Z2275 u124 124),(R u122 (R u121 Z2978 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u122 Z3201 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z3951,Z913,Z913⟩,Z1578,Z2330⟩,⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4030,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1751,Z2422⟩,⟨⟨Z527,Z3620,Z527,Z527⟩,⟨(R u122 Z1314 122),Z4112,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R Z1901 u69 69),Z2627⟩,⟨⟨(R u7 Z695 7),Z3835,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2081 57),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z950,Z3969,Z950,Z950⟩,Z1615,Z2356⟩,⟨⟨(R u1 Z382 1),Z3430,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4049,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1794,(R Z2460 u44 44)⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,⟨Z1365,Z4135,Z1365,Z1365⟩,(R u70 Z1947 70),(R u60 (R u50 Z2662 50) 60)⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,Z1502,(R Z2165 u105 105),(R u120 Z2887 120)⟩⟩,⟨⟨⟨Z189,Z3293,Z189,Z189⟩,⟨Z994,Z3989,Z994,Z994⟩,Z1636,Z2379⟩,⟨⟨Z450,Z3515,Z450,Z450⟩,⟨Z1158,Z4068,Z1158,Z1158⟩,Z1832,Z2486⟩,⟨⟨Z616,Z3735,Z616,Z616⟩,(R u60 Z1388 60),Z1979,Z2729⟩,⟨⟨Z787,Z3908,Z787,Z787⟩,Z1523,Z2253,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3325,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4011,Z1037,Z1037⟩,(R u50 Z1701 50),Z2398⟩,⟨⟨Z495,Z3579,Z495,Z495⟩,⟨(R u57 Z1229 57),Z4090,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,(R u50 Z2554 50)⟩,⟨⟨(R u6 Z651 6),Z3780,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1418,(R u120 Z2040 120),(R u120 Z2782 120)⟩,⟨⟨(R u50 Z858 50),Z3929,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1555,Z2289,(R u60 Z3070 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3208 u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z3955,Z926,Z926⟩,Z1585,Z2335⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3386,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1089 70),Z4034,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1768,Z2429⟩,⟨⟨Z539,Z3651,Z539,Z539⟩,⟨Z1325,Z4117,Z1325,Z1325⟩,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3841,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2138 u44 44) u58 58),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3264,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z959,Z3977,Z959,Z959⟩,Z1621,Z2360⟩,⟨⟨(R u65 Z399 65),Z3443,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4053,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2465⟩,⟨⟨Z578,Z3708,Z578,Z578⟩,⟨(R Z1373 u123 123),Z4142,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1952,(R u120 Z2680 120)⟩,⟨⟨Z758,Z3884,Z758,Z758⟩,Z1509,(R (R Z2193 u44 44) u59 59),(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3300,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z3993,Z1001,Z1001⟩,Z1640,Z2383⟩,⟨⟨Z459,Z3560,Z459,Z459⟩,⟨Z1194,Z4075,Z1194,Z1194⟩,Z1837,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z625,Z3746,Z625,Z625⟩,(R u60 Z1394 60),(R u71 Z1994 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3913,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1531,Z2260,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3335,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1045,Z4015,Z1045,Z1045⟩,(R u50 Z1710 50),Z2409⟩,⟨⟨Z504,Z3593,Z504,Z504⟩,⟨Z1269,Z4094,Z1269,Z1269⟩,(R Z1875 u5 5),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3786,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u124 124),Z2048,(R Z2804 u114 114)⟩,⟨⟨Z872,Z3937,Z872,Z872⟩,Z1563,(R Z2301 u61 61),(R (R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3233 u59 59) u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z3959,Z933,Z933⟩,Z1589,Z2340⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3413,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1097 70),Z4038,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,Z2433⟩,⟨⟨Z555,Z3658,Z555,Z555⟩,⟨Z1336,Z4123,Z1336,Z1336⟩,(R u6 Z1924 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2154,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u60 Z3270 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z3981,Z976,Z976⟩,Z1625,Z2365⟩,⟨⟨Z424,Z3470,Z424,Z424⟩,⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1820 u44 44),Z2472⟩,⟨⟨Z596,Z3715,Z596,Z596⟩,⟨Z1377,Z4156,Z1377,Z1377⟩,(R u7 Z1967 7),Z2700⟩,⟨⟨Z771,Z3898,Z771,Z771⟩,Z1513,Z2214,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z3310 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1013,Z3997,Z1013,Z1013⟩,Z1661,Z2388⟩,⟨⟨Z469,Z3568,Z469,Z469⟩,⟨(R u120 Z1202 120),Z4079,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1842,(R u57 Z2503 57)⟩,⟨⟨(R Z631 u69 69),Z3758,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1403,(R u71 Z2002 71),Z2753⟩,⟨⟨(R u1 Z811 1),Z3918,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1535,(R Z2270 u124 124),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3351,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1054 u69 69),Z4019,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1730,Z2413⟩,⟨⟨Z512,Z3606,Z512,Z512⟩,⟨Z1283,Z4101,Z1283,Z1283⟩,Z1883,Z2600⟩,⟨⟨(R u70 Z674 70),Z3792,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1439,Z2059,Z2819⟩,⟨⟨(R Z894 u114 114),Z3943,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1567,Z2311,Z3172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 Z3196 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z3948,Z902,Z902⟩,Z1573,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),Z4024,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2419⟩,⟨⟨Z522,Z3615,Z522,Z522⟩,⟨(R u122 Z1308 122),Z4107,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1892,(R Z2619 u59 59)⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,Z1457,(R u57 Z2076 57),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3257,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z3964,Z945,Z945⟩,Z1609,Z2348⟩,⟨⟨(R u1 Z376 1),Z3425,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,Z4046,Z1105,Z1105⟩,Z1784,(R Z2456 u44 44)⟩,⟨⟨Z560,Z3668,Z560,Z560⟩,⟨(R Z1348 u59 59),Z4131,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1941 70),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z729 71),Z3877,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2161,Z2850⟩⟩,⟨⟨⟨Z164,Z3280,Z164,Z164⟩,⟨Z983,Z3986,Z983,Z983⟩,Z1630,Z2371⟩,⟨⟨Z440,Z3495,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4065,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1828,Z2483⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,(R u60 Z1384 60),(R u7 Z1976 7),(R Z2722 u61 61)⟩,⟨⟨Z781,Z3905,Z781,Z781⟩,Z1519,(R (R Z2222 u105 105) u123 123),(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z4004,Z1032,Z1032⟩,Z1693,Z2394⟩,⟨⟨Z484,Z3575,Z484,Z484⟩,⟨(R u57 Z1223 57),Z4085,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1849,(R u50 Z2547 50)⟩,⟨⟨(R u6 Z647 6),Z3775,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R Z2034 u56 56),(R u50 Z2770 50)⟩,⟨⟨Z845,Z3924,Z845,Z845⟩,Z1549,Z2276,(R u122 (R u121 Z2979 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u122 Z3202 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z3952,Z916,Z916⟩,Z1579,Z2332⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3382,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4031,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1754,Z2424⟩,⟨⟨Z528,Z3627,Z528,Z528⟩,⟨(R u122 Z1315 122),Z4113,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1905,Z2630⟩,⟨⟨(R u7 Z697 7),Z3837,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2083 57),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z3970,Z951,Z951⟩,Z1616,Z2357⟩,⟨⟨(R u1 Z383 1),Z3432,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4050,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1795,(R Z2461 u44 44)⟩,⟨⟨Z575,Z3691,Z575,Z575⟩,⟨(R (R Z1370 u89 89) u123 123),Z4138,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1949 70),(R u50 Z2663 50)⟩,⟨⟨Z749,Z3881,Z749,Z749⟩,Z1505,Z2170,(R u120 Z2888 120)⟩⟩,⟨⟨⟨Z190,Z3294,Z190,Z190⟩,⟨Z998,Z3990,Z998,Z998⟩,Z1637,Z2380⟩,⟨⟨Z451,Z3521,Z451,Z451⟩,⟨(R Z1187 u56 56),Z4069,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1833,Z2487⟩,⟨⟨Z618,Z3737,Z618,Z618⟩,(R u60 Z1390 60),(R u71 Z1988 71),Z2736⟩,⟨⟨Z789,Z3909,Z789,Z789⟩,Z1528,Z2254,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3327,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z4012,Z1039,Z1039⟩,Z1704,Z2399⟩,⟨⟨Z496,Z3582,Z496,Z496⟩,⟨(R u57 Z1234 57),Z4091,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1860,(R u50 Z2557 50)⟩,⟨⟨(R u6 Z653 6),Z3782,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1423 u124 124),Z2042,(R u120 Z2783 120)⟩,⟨⟨(R u50 Z860 50),Z3930,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1558,Z2294,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u188 188)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,Z3956,Z928,Z928⟩,Z1586,Z2336⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3388,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1091 70),Z4035,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1769,Z2430⟩,⟨⟨(R Z551 u44 44),Z3652,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1328,Z4118,Z1328,Z1328⟩,(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z706 7),Z3854,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1481,(R (R Z2140 u44 44) u58 58),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u60 Z3265 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z965,Z3978,Z965,Z965⟩,Z1622,Z2361⟩,⟨⟨(R u65 Z405 65),Z3445,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1802,Z2468⟩,⟨⟨Z579,Z3710,Z579,Z579⟩,⟨(R (R Z1374 u89 89) u123 123),Z4145,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1958,Z2683⟩,⟨⟨Z760,Z3885,Z760,Z760⟩,Z1510,(R (R Z2194 u44 44) u59 59),(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u120 Z3304 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z3994,Z1002,Z1002⟩,(R u1 Z1644 1),Z2385⟩,⟨⟨Z460,Z3563,Z460,Z460⟩,⟨(R u120 Z1196 120),Z4076,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1838,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R Z627 u69 69),Z3749,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1395 60),(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z798 1),Z3914,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1532,Z2262,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3337,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1048,Z4016,Z1048,Z1048⟩,Z1720,Z2410⟩,⟨⟨Z506,Z3596,Z506,Z506⟩,⟨Z1271,Z4096,Z1271,Z1271⟩,Z1879,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3787,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R u120 Z2049 120),Z2806⟩,⟨⟨Z873,Z3938,Z873,Z873⟩,Z1564,(R Z2302 u61 61),(R (R u60 (R (R Z3077 u44 44) u59 59) 60) u188 188)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3234 u59 59) u61 61),Z35,Z35⟩,⟨Z935,Z3960,Z935,Z935⟩,Z1591,Z2341⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3415,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1099 70),Z4039,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1777,Z2434⟩,⟨⟨Z556,Z3661,Z556,Z556⟩,⟨(R Z1344 u59 59),Z4124,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R u122 Z2155 122),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u60 Z3271 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3982,Z978,Z978⟩,Z1626,Z2366⟩,⟨⟨Z431,Z3472,Z431,Z431⟩,⟨(R u71 Z1146 71),Z4061,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1823 u44 44),Z2473⟩,⟨⟨Z599,Z3716,Z599,Z599⟩,⟨Z1378,Z4157,Z1378,Z1378⟩,(R u7 Z1968 7),Z2703⟩,⟨⟨Z772,Z3899,Z772,Z772⟩,Z1514,(R (R Z2217 u105 105) u123 123),(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3313 u124 124),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z3998,Z1019,Z1019⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨Z472,Z3569,Z472,Z472⟩,⟨(R u120 Z1204 120),Z4080,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1843,(R u57 Z2505 57)⟩,⟨⟨Z633,Z3759,Z633,Z633⟩,Z1404,(R u71 Z2003 71),(R u50 Z2758 50)⟩,⟨⟨(R u65 Z821 65),Z3919,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1538,(R Z2272 u124 124),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3352,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1055 u69 69),Z4020,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1742 u114 114),Z2414⟩,⟨⟨Z513,Z3610,Z513,Z513⟩,⟨(R Z1291 u58 58),Z4102,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1884,Z2604⟩,⟨⟨(R u70 Z676 70),Z3801,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1440,(R u57 Z2067 57),Z2820⟩,⟨⟨(R Z895 u114 114),Z3944,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1569,Z2317,(R (R Z3179 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438034 ok2438034)
