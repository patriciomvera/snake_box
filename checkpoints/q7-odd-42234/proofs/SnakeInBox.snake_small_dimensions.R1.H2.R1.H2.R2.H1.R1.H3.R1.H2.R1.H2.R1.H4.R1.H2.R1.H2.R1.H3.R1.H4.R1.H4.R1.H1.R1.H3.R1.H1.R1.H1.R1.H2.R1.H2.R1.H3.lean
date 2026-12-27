import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2072701) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 3424633) (lf 100617059360931) (lf 100617059360931)) (node (lf 139100905971885) (lf 139653278580836) (lf 139100905971885) (lf 139100905971885)) (lf 69825364451359)) (node (node (lf 1695919) (lf 141304224686273) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 139271) (lf 15906218155) (lf 15906218155)) (lf 141300197744817) (lf 61029942616163)) (node (node (lf 50031738724379) (lf 3244321) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 1966097) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1044949476249747592) (lf 61030076801067)) (node (node (lf 123705863954585) (lf 3195205) (lf 123705863954585) (lf 123705863954585)) (node (lf 136902151184565) (lf 138550679928886) (lf 136902151184565) (lf 136902151184565)) (lf 132505178579145) (lf 140203773485287))) (node (node (node (lf 1105927) (lf 140754468831420) (lf 1105927) (lf 1105927)) (node (lf 89464347790445215167578120) (lf 3408255) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823350956063) (lf 123710025212113)) (node (node (lf 10109040946669330530323) (lf 3227907) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 4228243495) (lf 13422362631) (lf 4228243495) (lf 4228243495)) (lf 5033730115) (lf 130857454854310)) (node (node (lf 6241394717) (lf 3162411) (lf 6241394717) (lf 6241394717)) (node (lf 93694038668630720082395158) (lf 123155503644696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5167996997) (lf 59930565189677)) (node (node (lf 3422904355) (lf 3424597) (lf 3422904355) (lf 3422904355)) (node (lf 34638576115755) (lf 12885639232) (lf 34638576115755) (lf 34638576115755)) (lf 8120967253) (lf 132507192107185))) (node (node (node (lf 237585) (lf 140203773386943) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 11274616837) (lf 1400875) (lf 1400875)) (lf 140200686117047) (lf 7181475939)) (node (node (lf 30238650343447) (lf 3244301) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416622121) (lf 16643981319) (lf 35737416622121) (lf 35737416622121)) (lf 125358017388676) (lf 132506789404901)) (node (node (lf 2214846491) (lf 3424565) (lf 2214846491) (lf 2214846491)) (node (lf 31339772813353) (lf 125355600674856) (lf 31339772813353) (lf 31339772813353)) (lf 15906480325) (lf 139104396091621)) (node (node (lf 88255274378863047984037892) (lf 3375461) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026805) (lf 136352864600136) (lf 35738222026805) (lf 35738222026805)) (lf 12765696389844702937114) (lf 9445818464107210014928))) (node (node (node (lf 918828892453732484) (lf 70926620958785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 15033171973) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1581121) (lf 57731139018789)) (node (node (lf 84626873552489231146975240) (lf 3162391) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3959857203) (lf 12885426193) (lf 3959857203) (lf 3959857203)) (lf 7047028807) (lf 136905372803273)) (node (node (lf 14966579355) (lf 3178813) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023593) (lf 128654940913716) (lf 66524816023593) (lf 66524816023593)) (lf 16040730831) (lf 61030076833839)) (node (node (lf 1368103) (lf 3195245) (lf 1368103) (lf 1368103)) (node (lf 95507501207548606221221916) (lf 1966170) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 68725718556749) (lf 17181909224)))) (node (node (node (node (lf 1335429) (lf 70926889361469) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 3539321) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9298023808194401697948) (lf 138553901154406) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15101321375)) (node (node (lf 270353) (lf 141303956119745) (lf 270353) (lf 270353)) (node (lf 12684992677) (lf 10200743943) (lf 12684992677) (lf 12684992677)) (lf 141300197728441) (lf 56631493189671)) (node (node (lf 10404368998033204142098) (lf 3178789) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 16912449553) (lf 103916265447589) (lf 103916265447589)) (lf 58829040083011) (lf 109412288176132714901618730)) (node (node (lf 123708011454621) (lf 3227975) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288604825) (lf 12482936890) (lf 106115288604825) (lf 106115288604825)) (lf 8855378520966094717072) (lf 140203773485231))) (node (node (node (lf 581639) (lf 2089087) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 3539327) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705583) (lf 123710025113761)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 737287) (lf 11879702695) (lf 11879702695)) (lf 1613893) (lf 130857387475110)) (node (node (lf 85837127663781805736280084) (lf 3309867) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835849238) (lf 16107372568) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 68726792429613)) (node (node (lf 11476967587) (lf 3227993) (lf 11476967587) (lf 11476967587)) (node (lf 94905178124558541550665754) (lf 128655746220096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8120868889) (lf 141303419363537))) (node (node (node (lf 630813) (lf 1153061708313116862) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 12214255621) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 105015911309471) (lf 6913024067)) (node (node (lf 10671562903) (lf 3162383) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 17046683655) (lf 132503030849709) (lf 132503030849709)) (lf 56630151028807) (lf 136905372803303)) (node (node (lf 2080595991) (lf 3359031) (lf 2080595991) (lf 2080595991)) (node (lf 35737953558553) (lf 136350717116456) (lf 35737953558553) (lf 35737953558553)) (lf 6376005711) (lf 139104396091565)) (node (node (lf 125905424130211) (lf 3506533) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064504365) (lf 15033172052) (lf 33539064504365) (lf 33539064504365)) (lf 68725987057755) (lf 9445818464106941382832))) (node (node (node (lf 253959) (lf 141304359002337) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 15435874309) (lf 4094009387) (lf 4094009387)) (lf 96718788228421268288241712) (lf 13134550210374361710628)) (node (node (lf 88520954929289) (lf 3424537) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405347) (lf 688145) (lf 3691405347) (lf 3691405347)) (lf 114912455614661) (lf 9150666052579048063144)) (node (node (lf 8191210140627843104918) (lf 3277119) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719541) (lf 139650057355316) (lf 106115288719541) (lf 106115288719541)) (lf 14966972615) (lf 69826438291503)) (node (node (lf 56628540153895) (lf 3309935) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557187741) (lf 125359358771296) (lf 106115557187741) (lf 106115557187741)) (lf 139103322218653) (lf 140754200363192)))) (node (node (node (node (lf 73733) (lf 14020102025499227422780) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 3391869) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564735) (lf 138554169589866) (lf 1564735) (lf 1564735)) (lf 17114587295)) (node (node (lf 1319057) (lf 9482770506747171569856) (lf 1319057) (lf 1319057)) (node (lf 1433647) (lf 12080021511) (lf 1433647) (lf 1433647)) (lf 141300197630113) (lf 13208337187768711561254)) (node (node (lf 12483526811) (lf 3211559) (lf 12483526811) (lf 12483526811)) (node (lf 103366442524820) (lf 92369177608216) (lf 103366442524820) (lf 103366442524820)) (lf 58829979607107) (lf 130857723322570)) (node (node (lf 8265006124671624773776) (lf 3195211) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7084382990303170461848) (lf 126456320278586) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 5704818709) (lf 9372026984762366017710))) (node (node (node (lf 1630343) (lf 14093889002893577404510) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 1105925) (lf 97318121808009) (lf 97318121808009)) (lf 96111964126363120197550110) (lf 141302345474209)) (node (node (lf 46732801187861) (lf 3514795) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226795) (lf 15301640199) (lf 12819226795) (lf 12819226795)) (lf 55530505183301) (lf 57731273498665)) (node (node (lf 14832345243) (lf 3244337) (lf 14832345243) (lf 14832345243)) (node (lf 105015642742935) (lf 98967321215016) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 139104396091627)) (node (node (lf 29139809902627) (lf 3440987) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399583387) (lf 139650862661696) (lf 103916399583387) (lf 103916399583387)) (lf 8120770585) (lf 132507057856721))) (node (node (node (lf 1417361) (lf 70927023841377) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 12885426181) (lf 129204227498147) (lf 129204227498147)) (lf 140200551833775) (lf 1876069)) (node (node (lf 1253401) (lf 3293455) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 11274616849) (lf 106114751766697) (lf 106114751766697)) (lf 13893181639) (lf 136904835915945)) (node (node (lf 6375596055) (lf 3522871) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136281) (lf 102266661453876) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 9298240007368016167084)) (node (node (lf 99517413531813) (lf 3424615) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860061) (lf 1966164) (lf 68723570860061) (lf 68723570860061)) (lf 51133398294557) (lf 811059))) (node (node (node (lf 1302673) (lf 141304358969537) (lf 1302673) (lf 1302673)) (node (lf 7315267629) (lf 1966085) (lf 7315267629) (lf 7315267629)) (lf 96718788228420168508112928) (lf 128108474179749)) (node (node (lf 101715094446217) (lf 3244315) (lf 101715094446217) (lf 101715094446217)) (node (lf 92484965266054652776169490) (lf 15033171985) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 114912455614601) (lf 9150666052578913616040)) (node (node (lf 35736342732825) (lf 3440961) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719529) (lf 12214501430) (lf 106115288719529) (lf 106115288719529)) (lf 1712209) (lf 140203907735787)) (node (node (lf 88859811084653856798556166) (lf 3391859) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139100906021045) (lf 136354475212896) (lf 139100906021045) (lf 139100906021045)) (lf 138553297830044) (lf 8389615707)))) (node (node (node (node (lf 1122437) (lf 141304224653501) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 3506557) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356211759) (lf 17047617662) (lf 35738356211759) (lf 35738356211759)) (lf 8657838175)) (node (node (lf 1812111379) (lf 3162371) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 12482723847) (lf 7449485359) (lf 7449485359)) (lf 9445602264933595480224) (lf 131407277777063)) (node (node (lf 4093878299) (lf 3408169) (lf 4093878299) (lf 4093878299)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (lf 13826097355) (lf 130857655943338)) (node (node (lf 6644080675) (lf 3178833) (lf 6644080675) (lf 6644080675)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (lf 1630359) (lf 9372022478413690945710))) (node (node (node (lf 110512261243017) (lf 14093884496544365527102) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560081976655523119240) (lf 1089553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405471) (lf 9445746397716005126304)) (node (node (lf 85772108734596) (lf 3211529) (lf 85772108734596) (lf 85772108734596)) (node (lf 16040583343) (lf 15704342535) (lf 16040583343) (lf 16040583343)) (lf 97926681079912863791333380) (lf 66527500738633)) (node (node (lf 12684861589) (lf 3277107) (lf 12684861589) (lf 12684861589)) (node (lf 855785096552431766) (lf 109962437656616) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 130307900350669)) (node (node (lf 55528357437477) (lf 3342687) (lf 55528357437477) (lf 55528357437477)) (node (lf 855787295844155546) (lf 125357748158536) (lf 855787295844155546) (lf 855787295844155546)) (lf 52233044189211) (lf 132507057660081))) (node (node (node (lf 1679493) (lf 70927023611969) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 688133) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751548574) (lf 59930162520101)) (node (node (lf 2214797335) (lf 3178773) (lf 2214797335) (lf 2214797335)) (node (lf 7084346957107568115856) (lf 12214255633) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1035941177416278150) (lf 132506789388457)) (node (node (lf 12819112095) (lf 3391803) (lf 12819112095) (lf 12819112095)) (node (lf 31339638497305) (lf 12080332852) (lf 31339638497305) (lf 31339638497305)) (lf 100949364644900102929465414) (lf 9298240007367613317292)) (node (node (lf 6641602578041397330052) (lf 3391851) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723839311917) (lf 15033172058) (lf 68723839311917) (lf 68723839311917)) (lf 68725987057749) (lf 70926621024313))) (node (node (node (lf 1433735) (lf 141304224751857) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 16912449541) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197744829) (lf 127558718357668)) (node (node (lf 828746454143238280) (lf 3490077) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 33538661834773) (lf 15435874321) (lf 33538661834773) (lf 33538661834773)) (lf 1044949476249747652) (lf 61030211084331)) (node (node (lf 87046200935750735069642768) (lf 3424579) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614297257) (lf 126456051843126) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573321) (lf 132507192058063)) (node (node (lf 127004935774371) (lf 3539315) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115557138589) (lf 128658162139236) (lf 106115557138589) (lf 106115557138589)) (lf 53332690034719) (lf 8523833403))))) (node (node (node (node (node (lf 548883) (lf 70926889607277) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 3449251) (lf 127005338427555) (lf 127005338427555)) (node (lf 139100905971869) (lf 128658296356966) (lf 139100905971869) (lf 139100905971869)) (lf 12913153249393756454942)) (node (node (lf 927837191354318982) (lf 141304224555201) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 1187847) (lf 11879686309) (lf 11879686309)) (lf 141300197744801) (lf 57731273482279)) (node (node (lf 50031738740763) (lf 3277089) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 1966225) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1044949476249731208) (lf 58830516477995)) (node (node (lf 123708011454623) (lf 3227973) (lf 123708011454623) (lf 123708011454623)) (node (lf 101716973658265) (lf 139650191573046) (lf 101716973658265) (lf 101716973658265)) (lf 132506252353741) (lf 131407411994831))) (node (node (node (lf 73735) (lf 140754468700348) (lf 73735) (lf 73735)) (node (lf 89464347826474012186542088) (lf 3441023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 34638576148527) (lf 141302345490653)) (node (node (lf 1220629) (lf 3260675) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 13422878792) (lf 7449468967) (lf 7449468967)) (lf 5033746499) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3195179) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579666835947558) (lf 125354526933016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6241755211) (lf 68726792478797)) (node (node (lf 6644129827) (lf 3473749) (lf 6644129827) (lf 6644129827)) (node (lf 34638576115739) (lf 123158187999296) (lf 34638576115739) (lf 34638576115739)) (lf 6510256153) (lf 141303419363561))) (node (node (node (lf 368657) (lf 140754603065566) (lf 368657) (lf 368657)) (node (lf 58827831877675) (lf 11275378728) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117039) (lf 6778806339)) (node (node (lf 10256524826167014998022) (lf 3260685) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416605737) (lf 16644104312) (lf 35737416605737) (lf 35737416605737)) (lf 1026932878649892996) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3473717) (lf 2214846487) (lf 2214846487)) (node (lf 31339772813337) (lf 126455112319016) (lf 31339772813337) (lf 31339772813337)) (lf 15906611405) (lf 132507057823949)) (node (node (lf 88255274414894044026257412) (lf 3391845) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738222026797) (lf 138551887888456) (lf 35738222026797) (lf 35738222026797)) (lf 1810525) (lf 9445818464107210014896))) (node (node (node (lf 253969) (lf 14167680481138641207360) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 15033475168) (lf 1417261) (lf 1417261)) (lf 35738356260913) (lf 59930162274341)) (node (node (lf 88520954929301) (lf 3211543) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 12886089792) (lf 3557187619) (lf 3557187619)) (lf 4899512329) (lf 136905372803241)) (node (node (lf 12819095703) (lf 3195197) (lf 12819095703) (lf 12819095703)) (node (lf 66524816023577) (lf 16107601972) (lf 66524816023577) (lf 66524816023577)) (lf 13893198023) (lf 69826438324303)) (node (node (lf 30239321546787) (lf 3309933) (lf 30239321546787) (lf 30239321546787)) (node (lf 95509714830349899919622172) (lf 16643981402) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 68725718556701) (lf 140754200363192)))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 3187075) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9298023808194401632412) (lf 139653412798566) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 140202833862863)) (node (node (lf 401425) (lf 141303419248833) (lf 401425) (lf 401425)) (node (lf 15906218149) (lf 10201653272) (lf 15906218149) (lf 15906218149)) (lf 106115557105825) (lf 61029808136231)) (node (node (lf 10404369013426501148690) (lf 3195173) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 103916265447573) (lf 16912621692) (lf 103916265447573) (lf 103916265447573)) (lf 58829979623499) (lf 131407546245323)) (node (node (lf 123708011454617) (lf 3342663) (lf 123708011454617) (lf 123708011454617)) (node (lf 136902151184553) (lf 12482986042) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906966672) (lf 140203773452495))) (node (node (node (lf 1122439) (lf 70927023726655) (lf 1122439) (lf 1122439)) (node (lf 101716168335525) (lf 3178881) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705567) (lf 141302345490593)) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 1106010) (lf 12819243183) (lf 12819243183)) (lf 42336097181763) (lf 1908841)) (node (node (lf 10805813403) (lf 3522861) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579116744491030) (lf 136349643374616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497029) (lf 13429720636300764741676)) (node (node (lf 11476983971) (lf 3277145) (lf 11476983971) (lf 11476983971)) (node (lf 94905178115550791936065562) (lf 16107700288) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8120967241) (lf 141303419363505))) (node (node (node (lf 630829) (lf 140203706269886) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 12214902838) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866551) (lf 6913024035)) (node (node (lf 12282175639) (lf 3211535) (lf 12282175639) (lf 12282175639)) (node (lf 106114751783081) (lf 17046757502) (lf 106114751783081) (lf 106114751783081)) (lf 56630151012419) (lf 132506789404873)) (node (node (lf 4228112411) (lf 3408183) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023607) (lf 138549740404776) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 139104127590605)) (node (node (lf 99517413499043) (lf 3539301) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504349) (lf 15301640276) (lf 33539064504349) (lf 33539064504349)) (lf 53332555816989) (lf 9445818463007429755056))) (node (node (node (lf 385031) (lf 141304359002305) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 15436128358) (lf 7315234859) (lf 7315234859)) (lf 96718788228421268288241696) (lf 13134568224772871192612)) (node (node (lf 101715631349911) (lf 3490073) (lf 101715631349911) (lf 101715631349911)) (node (lf 3691405331) (lf 1187924) (lf 3691405331) (lf 3691405331)) (lf 128106595147973) (lf 8855486620552901755048)) (node (node (lf 1318945) (lf 3350935) (lf 1318945) (lf 1318945)) (node (lf 101717107974313) (lf 102266795671606) (lf 101717107974313) (lf 101717107974313)) (lf 16040714439) (lf 13503516619794991923246)) (node (node (lf 56628540137507) (lf 3342703) (lf 56628540137507) (lf 56628540137507)) (node (lf 139101174472891) (lf 126458870415456) (lf 139101174472891) (lf 139101174472891)) (lf 138553499295948) (lf 140754200363192)))) (node (node (node (node (lf 172037) (lf 14020088513050138345532) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (node (lf 35738356244535) (lf 139653681234026) (lf 35738356244535) (lf 35738356244535)) (lf 1144037465621381278)) (node (node (lf 1450129) (lf 9482770506746634698944) (lf 1450129) (lf 1450129)) (node (lf 3288719403) (lf 12080701492) (lf 3288719403) (lf 3288719403)) (lf 7121298999747529801888) (lf 13208364209916567142438)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (node (lf 101167217803412) (lf 98966247473176) (lf 101167217803412) (lf 101167217803412)) (lf 12175256455500821782594) (lf 130857723322538)) (node (node (lf 1335331) (lf 3342667) (lf 1335331) (lf 1335331)) (node (lf 9150449853405433594024) (lf 128655343566906) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1531274456545656852) (lf 8855513644349823500462))) (node (node (node (lf 1122313) (lf 14093889002893577404478) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 1089543) (lf 128105521160357) (lf 128105521160357)) (lf 96114251527134608856825886) (lf 1153045214564942032)) (node (node (lf 83417800140907063963435012) (lf 3547567) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 15301927012) (lf 16040452267) (lf 16040452267)) (lf 55531042054213) (lf 66527500755017)) (node (node (lf 10805813397) (lf 3260721) (lf 10805813397) (lf 10805813397)) (node (lf 104465954168998) (lf 100066832859176) (lf 104465954168998) (lf 104465954168998)) (lf 13758980293) (lf 132507057873101)) (node (node (lf 55528088969251) (lf 3490139) (lf 55528088969251) (lf 55528088969251)) (node (lf 855787295844155546) (lf 13422461000) (lf 855787295844155546) (lf 855787295844155546)) (lf 1549291054011318296) (lf 132507057856689))) (node (node (node (lf 1679505) (lf 70927023841345) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 12885991488) (lf 129205167038635) (lf 129205167038635)) (lf 140200551833759) (lf 59930430972003)) (node (node (lf 18143619768341) (lf 3326223) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 11275477032) (lf 132503030833321) (lf 132503030833321)) (lf 127007486189767) (lf 128108608430249)) (node (node (lf 6375858207) (lf 3178809) (lf 6375858207) (lf 6375858207)) (node (lf 35737953542185) (lf 105565196386356) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 8855504637150434525356)) (node (node (lf 125905692598437) (lf 3457383) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221977645) (lf 16643981396) (lf 35738221977645) (lf 35738221977645)) (lf 68725718605901) (lf 203417839222834))) (node (node (node (lf 1433745) (lf 141304358904033) (lf 1433745) (lf 1433745)) (node (lf 4094009381) (lf 1966213) (lf 4094009381) (lf 4094009381)) (lf 106115691421881) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 15033573472) (lf 1482805) (lf 1482805)) (lf 128106595147913) (lf 1925227)) (node (node (lf 53330676293661) (lf 3473729) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288719513) (lf 12214550582) (lf 106115288719513) (lf 106115288719513)) (lf 12396576851988690042896) (lf 132507192090831)) (node (node (lf 88859811120685952352403462) (lf 3424627) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100906021037) (lf 138553498501216) (lf 139100906021037) (lf 139100906021037)) (lf 1826911) (lf 8389615675)))) (node (node (node (node (lf 1220741) (lf 141304224522429) (lf 1220741) (lf 1220741)) (node (lf 57727649128485) (lf 3539325) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356211743) (lf 138555109113976) (lf 35738356211743) (lf 35738356211743)) (lf 6510338081)) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (node (lf 3154468903) (lf 12483354682) (lf 3154468903) (lf 3154468903)) (lf 9445602264933327044768) (lf 128108608413863)) (node (node (lf 6241361947) (lf 3424553) (lf 6241361947) (lf 6241361947)) (node (lf 34638441930791) (lf 109961363914776) (lf 34638441930791) (lf 34638441930791)) (lf 15705145547) (lf 1941613)) (node (node (lf 2886000675) (lf 3211601) (lf 2886000675) (lf 2886000675)) (node (lf 34638710399019) (lf 139650460008506) (lf 34638710399019) (lf 34638710399019)) (lf 14966907031) (lf 132507192107241))) (node (node (node (lf 6198790635083801870468) (lf 141304358887647) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118005452542083208) (lf 1187973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117051) (lf 1153045214564843680)) (node (node (lf 98966516703364) (lf 3227913) (lf 98966516703364) (lf 98966516703364)) (node (lf 8781505959783715651750) (lf 15704580202) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840344261) (lf 66527500738601)) (node (node (lf 14832345237) (lf 3309875) (lf 14832345237) (lf 14832345237)) (node (lf 104465886920854) (lf 11274977320) (lf 104465886920854) (lf 104465886920854)) (lf 14832771277) (lf 130307900350637)) (node (node (lf 55528894308389) (lf 3375457) (lf 55528894308389) (lf 55528894308389)) (node (lf 103366643761306) (lf 126457259802696) (lf 103366643761306) (lf 103366643761306)) (lf 12765696389844770185290) (lf 141303419314385))) (node (node (node (lf 1417373) (lf 70926889590881) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 1089620) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751483038) (lf 55531981545509)) (node (node (lf 2214797333) (lf 3195157) (lf 2214797333) (lf 2214797333)) (node (lf 8855234388183685070992) (lf 12215001142) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1646665) (lf 136904835899593)) (node (node (lf 14966595743) (lf 3440955) (lf 14966595743) (lf 14966595743)) (node (lf 66524279119913) (lf 123157382692916) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 1957999)) (node (node (lf 8412490009117514285188) (lf 3441003) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723839311901) (lf 15301640282) (lf 68723839311901) (lf 68723839311901)) (lf 53332555767837) (lf 8658034745))) (node (node (node (lf 1695879) (lf 141304224751841) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 16912523388) (lf 11879686315) (lf 11879686315)) (lf 106115691389089) (lf 129757741613220)) (node (node (lf 828750302635278472) (lf 3522845) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 29140480991253) (lf 15436226662) (lf 29140480991253) (lf 29140480991253)) (lf 936859236700815496) (lf 59930565173323)) (node (node (lf 106113677910173) (lf 3457347) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614297241) (lf 128655075131446) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 100617059377319) (lf 3252619) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472885) (lf 16107995236) (lf 139101174472885) (lf 139101174472885)) (lf 69825498701903) (lf 8255266907))))) (node (node (node (node (node (lf 548899) (lf 70926889492573) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 3473785) (lf 127005875298467) (lf 127005875298467)) (node (lf 7084401006900703232156) (lf 16108011622) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 15101321423)) (node (node (lf 1187857) (lf 141303956250849) (lf 1187857) (lf 1187857)) (node (lf 12685025453) (lf 1105937) (lf 12685025453) (lf 12685025453)) (lf 106115557171377) (lf 61029942616103)) (node (node (lf 50031738707987) (lf 3457315) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 16643981329) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1663051) (lf 109412288176133265261609034)) (node (node (lf 106113677893785) (lf 3342661) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614280873) (lf 105565599039546) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353737) (lf 131407411994799))) (node (node (node (lf 188423) (lf 139104060407996) (lf 188423) (lf 188423)) (node (lf 89464347826477860678582280) (lf 3473791) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 34638576148511) (lf 123710025212065)) (node (node (lf 29138736029715) (lf 3293443) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 688135) (lf 7449600047) (lf 7449600047)) (lf 6644392003) (lf 127558852591782)) (node (node (lf 6241361941) (lf 3244331) (lf 6241361941) (lf 6241361941)) (node (lf 11437260579666835947542) (lf 126454038577176) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315497035) (lf 68726792478765)) (node (node (lf 87650737709102135901454371) (lf 3490133) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 34638576050203) (lf 125357211287616) (lf 34638576050203) (lf 34638576050203)) (lf 8120868937) (lf 132507192074449))) (node (node (node (lf 630801) (lf 140754603065534) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 12080021509) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117023) (lf 6778806307)) (node (node (lf 10256632915856673923078) (lf 3293453) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11215841098488869093392) (lf 16912449543) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1630279) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3506485) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136309) (lf 128654135607336) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 132507057823917)) (node (node (lf 95119098552483) (lf 3424613) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222026781) (lf 139651399532616) (lf 35738222026781) (lf 35738222026781)) (lf 53332555817045) (lf 8892402629997261095088))) (node (node (node (lf 385041) (lf 141304359002361) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 15301640197) (lf 3288703019) (lf 3288703019)) (lf 70922862583857) (lf 13134568226422340206660)) (node (node (lf 84122774184073) (lf 3227927) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 13422362641) (lf 3557187603) (lf 3557187603)) (lf 7047094345) (lf 132506789159081)) (node (node (lf 14966579351) (lf 3277117) (lf 14966579351) (lf 14966579351)) (node (lf 66524279021593) (lf 136351522422836) (lf 66524279021593) (lf 66524279021593)) (lf 14966972619) (lf 69826438324271)) (node (node (lf 56627600613411) (lf 3342701) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187765) (lf 16912449626) (lf 106115557187765) (lf 106115557187765)) (lf 105180088500219139439820828) (lf 17181909176)))) (node (node (node (node (lf 10872733828) (lf 14020102025499227553884) (lf 10872733828) (lf 10872733828)) (node (lf 8486322021408760414342) (lf 3219847) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9298010295745849426076) (lf 16108044394) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 140202833862815)) (node (node (lf 663569) (lf 9482770506747171700960) (lf 663569) (lf 663569)) (node (lf 15906349229) (lf 11274616839) (lf 15906349229) (lf 15906349229)) (lf 141300197728417) (lf 13208364209916567371846)) (node (node (lf 102815008792731) (lf 3227941) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 17046683665) (lf 103915996881045) (lf 103915996881045)) (lf 58829174300739) (lf 131407546245291)) (node (node (lf 7084274890716363292816) (lf 3375433) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136902151184537) (lf 123157785346106) (lf 136902151184537) (lf 136902151184537)) (lf 6241820741) (lf 140203773452463))) (node (node (node (lf 1237127) (lf 70927023595583) (lf 1237127) (lf 1237127)) (node (lf 101716705222823) (lf 3211649) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672815) (lf 141302345474257)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 15033171975) (lf 16040468655) (lf 16040468655)) (lf 55530236715075) (lf 66527500755045)) (node (node (lf 10537361557) (lf 3178801) (lf 10537361557) (lf 10537361557)) (node (lf 105015777091751) (lf 138548666662936) (lf 105015777091751) (lf 105015777091751)) (lf 7315628109) (lf 13429788191944845393964)) (node (node (lf 93469629776035) (lf 3359067) (lf 93469629776035) (lf 93469629776035)) (node (lf 94905178124557991190806554) (lf 136352327729216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6510157849) (lf 132507191877809))) (node (node (node (lf 9887797121271134814212) (lf 2105473) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 12482723845) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866543) (lf 7181459523)) (node (node (lf 12282224791) (lf 3244303) (lf 12282224791) (lf 12282224791)) (node (lf 132503030849705) (lf 10200743953) (lf 132503030849705) (lf 132503030849705)) (lf 12027628456416746422278) (lf 132506789404841)) (node (node (lf 6375596059) (lf 3424567) (lf 6375596059) (lf 6375596059)) (node (lf 31339772715033) (lf 139649252048936) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 139104127590573)) (node (node (lf 125905692565667) (lf 3359079) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860085) (lf 15435874388) (lf 68723570860085) (lf 68723570860085)) (lf 51133398294605) (lf 1007715))) (node (node (node (lf 385055) (lf 141304358969585) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 15704342533) (lf 3288703013) (lf 3288703013)) (lf 96718788228421268288176160) (lf 13134568226422339960868)) (node (node (lf 101715094462601) (lf 3162395) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840803) (lf 737297) (lf 3959840803) (lf 3959840803)) (lf 110514274869385) (lf 9150634525732254580904)) (node (node (lf 35736342749209) (lf 3375425) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107974297) (lf 105565330604086) (lf 101717107974297) (lf 101717107974297)) (lf 16040845519) (lf 13503584176538449985582)) (node (node (lf 56628540203047) (lf 3482023) (lf 56628540203047) (lf 56628540203047)) (node (lf 103916399665325) (lf 128657893703776) (lf 103916399665325) (lf 103916399665325)) (lf 123160135041180) (lf 8523849851)))) (node (node (node (node (lf 303109) (lf 14020102025498287898684) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 3441021) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356244511) (lf 16644964472) (lf 35738356244511) (lf 35738356244511)) (lf 1843297)) (node (node (lf 1712273) (lf 9482770504547611443392) (lf 1712273) (lf 1712273)) (node (lf 3288719399) (lf 12214255623) (lf 3288719399) (lf 3288719399)) (lf 9445602264933595545776) (lf 13208364209366475784230)) (node (node (lf 2214830107) (lf 3309863) (lf 2214830107) (lf 2214830107)) (node (lf 103366241058964) (lf 100065759117336) (lf 103366241058964) (lf 103366241058964)) (lf 12175328513094859710530) (lf 1071986469458493610)) (node (node (lf 2617548835) (lf 3457357) (lf 2617548835) (lf 2617548835)) (node (lf 9150449853405433495704) (lf 16107651130) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1827015) (lf 9372026984762365821102))) (node (node (node (lf 40134926082057) (lf 14093889002893577273406) (lf 40134926082057) (lf 40134926082057)) (node (lf 6789194545579406164104) (lf 1106053) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405495) (lf 1013431976714698912)) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226791) (lf 15435874311) (lf 12819226791) (lf 12819226791)) (lf 55531042086981) (lf 66527500754985)) (node (node (lf 12684894365) (lf 3309873) (lf 12684894365) (lf 12684894365)) (node (lf 104465954168982) (lf 102265856147496) (lf 104465954168982) (lf 104465954168982)) (lf 14832738507) (lf 132507057873069)) (node (node (lf 55528894275619) (lf 3277149) (lf 55528894275619) (lf 55528894275619)) (node (lf 104466222637226) (lf 13422510152) (lf 104466222637226) (lf 104466222637226)) (lf 1549304248956157976) (lf 141303419347153))) (node (node (node (lf 1286277) (lf 70927023808609) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 13422362629) (lf 102816082649251) (lf 102816082649251)) (lf 7084410014100092207262) (lf 57731139264549)) (node (node (lf 13745439023113) (lf 3490067) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607917) (lf 12080021521) (lf 132504104607917) (lf 132504104607917)) (lf 15503794375) (lf 136905372803301)) (node (node (lf 10805829787) (lf 3211577) (lf 10805829787) (lf 10805829787)) (node (lf 35737953542169) (lf 109963242962996) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 9298240007368015970476)) (node (node (lf 125906229469349) (lf 3539303) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221977629) (lf 16912449620) (lf 35738221977629) (lf 35738221977629)) (lf 68725718605853) (lf 2039929))) (node (node (node (lf 1695889) (lf 141304358904001) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 16643981317) (lf 7315234853) (lf 7315234853)) (lf 106115691421873) (lf 129757943210180)) (node (node (lf 720660063086346376) (lf 3391773) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 31339638579221) (lf 15301640209) (lf 31339638579221) (lf 31339638579221)) (lf 128107132035269) (lf 61030211084387)) (node (node (lf 53330676293657) (lf 3522881) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184567) (lf 123157516910646) (lf 136902151184567) (lf 136902151184567)) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 96218610196643) (lf 3473779) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100906021021) (lf 139653010145376) (lf 139100906021021) (lf 139100906021021)) (lf 53332690034767) (lf 8523833451)))) (node (node (node (node (lf 1351813) (lf 139104127525053) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 3359103) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823350956087) (lf 139654620758136) (lf 69823350956087) (lf 69823350956087)) (lf 6510321697)) (node (node (lf 1812127763) (lf 3195139) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 12885426183) (lf 4228243499) (lf 4228243499)) (lf 9445602263833815416992) (lf 131407143297191)) (node (node (lf 2214830101) (lf 3457321) (lf 2214830101) (lf 2214830101)) (node (lf 34638307680295) (lf 10201235480) (lf 34638307680295) (lf 34638307680295)) (lf 1679437) (lf 68726792478821)) (node (node (lf 3422871587) (lf 3375445) (lf 3422871587) (lf 3422871587)) (node (lf 34638710399003) (lf 109964048269376) (lf 34638710399003) (lf 34638710399003)) (lf 14899789974) (lf 141303419363565))) (node (node (node (lf 7379382255801213173892) (lf 141304358887615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123400) (lf 10200743941) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372719) (lf 1153045214430625952)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 1966087) (lf 1450033) (lf 1450033)) (lf 112163609419908) (lf 57731139051561)) (node (node (lf 14832607389) (lf 3375413) (lf 14832607389) (lf 14832607389)) (node (lf 1515577) (lf 11275026472) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 139104127639757)) (node (node (lf 55528894341157) (lf 3490145) (lf 55528894341157) (lf 55528894341157)) (node (lf 104466155389082) (lf 128656283091016) (lf 104466155389082) (lf 104466155389082)) (lf 12765696389844770185242) (lf 141303419314353))) (node (node (node (lf 1679517) (lf 70926889590849) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 737285) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588483047582) (lf 59930430971973)) (node (node (lf 3825410069) (lf 3227925) (lf 3825410069) (lf 3825410069)) (node (lf 8855301943827497320592) (lf 12482723857) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 4899528773) (lf 136904835899561)) (node (node (lf 10671579287) (lf 3506491) (lf 10671579287) (lf 10671579287)) (node (lf 66524279119897) (lf 125356405981236) (lf 66524279119897) (lf 66524279119897)) (lf 14027448519) (lf 69826438324327)) (node (node (lf 8412526040113556504708) (lf 3457387) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570810925) (lf 15435874394) (lf 68723570810925) (lf 68723570810925)) (lf 68725987057741) (lf 1693423836756508728))) (node (node (node (lf 1433759) (lf 141304224751809) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 17046683653) (lf 11611234469) (lf 11611234469)) (lf 141300197744825) (lf 1062977070777794724)) (node (node (lf 828750302635262088) (lf 3178785) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33538930286629) (lf 15704342545) (lf 33538930286629) (lf 33538930286629)) (lf 8560226109437932765320) (lf 59930565173291)) (node (node (lf 123705863954589) (lf 3490115) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288703145) (lf 16107618358) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353743) (lf 140203907735759)) (node (node (lf 127005338443943) (lf 3375481) (lf 127005338443943) (lf 127005338443943)) (node (lf 139101174472877) (lf 136354743648356) (lf 139101174472877) (lf 139101174472877)) (lf 69825498701855) (lf 8255266875))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 70926889492541) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875364007) (lf 3506553) (lf 127005875364007) (lf 127005875364007)) (node (lf 9298023808194401697964) (lf 136354877866086) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 17114603743)) (node (node (lf 139273) (lf 141303956250817) (lf 139273) (lf 139273)) (node (lf 15906250925) (lf 1187975) (lf 15906250925) (lf 15906250925)) (lf 106115557171361) (lf 61029808365607)) (node (node (lf 10404224882845128286226) (lf 3522851) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 16644186232) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 50033081294923) (lf 109412288176133265261609002)) (node (node (lf 123705863938201) (lf 3211591) (lf 123705863938201) (lf 123705863938201)) (node (lf 136901614280857) (lf 109963645616186) (lf 136901614280857) (lf 136901614280857)) (lf 8265082710607389065360) (lf 140203773485263))) (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 89464347826477860678565896) (lf 3506559) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705591) (lf 141302345490641)) (node (node (lf 46730922074131) (lf 3326211) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 1106004) (lf 11879702699) (lf 11879702699)) (lf 11880144576919061954627) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3260715) (lf 6241624093) (lf 6241624093)) (node (lf 11437233557518980268054) (lf 128653061865496) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315529805) (lf 68726792429645)) (node (node (lf 11208532131) (lf 3178841) (lf 11208532131) (lf 11208532131)) (node (lf 94905178124558541550665770) (lf 126456722931776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5704851481) (lf 132507192074417))) (node (node (node (lf 368669) (lf 140754602934462) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 12080685108) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309487) (lf 7181492323)) (node (node (lf 100615985504407) (lf 3326221) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215908654132681342992) (lf 16912539772) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 56629748359235) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3522869) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558569) (lf 16107503656) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 139104396091597)) (node (node (lf 99517145063587) (lf 3457381) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723839311931) (lf 737364) (lf 68723839311931) (lf 68723839311931)) (lf 53332555817037) (lf 9445818464107209818288))) (node (node (node (lf 647185) (lf 141304359002353) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 15301910628) (lf 3020251173) (lf 3020251173)) (lf 96716463925156082222497824) (lf 13134568226422340206628)) (node (node (lf 101715094462613) (lf 3277079) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 13422960712) (lf 3959873587) (lf 3959873587)) (lf 99135754491495030974873608) (lf 136904835670185)) (node (node (lf 14966841503) (lf 3162431) (lf 14966841503) (lf 14966841503)) (node (lf 94300641436780481776779288) (lf 138550545711156) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 16040714443) (lf 69826438291535)) (node (node (lf 56628003282983) (lf 3285391) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557187757) (lf 17046683738) (lf 106115557187757) (lf 106115557187757)) (lf 139103322218701) (lf 16712007864)))) (node (node (node (node (lf 1089541) (lf 14020102025499227553852) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447494) (lf 3375485) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9298023808193998979228) (lf 136355146301546) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 17114587343)) (node (node (lf 1187977) (lf 9482770506747171700928) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488486564) (lf 11275395112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115288670369) (lf 13208364209916567371814)) (node (node (lf 10604478619) (lf 3162407) (lf 10604478619) (lf 10604478619)) (node (lf 103366442524836) (lf 17046839422) (lf 103366442524836) (lf 103366442524836)) (lf 58829979639883) (lf 130307900137643)) (node (node (lf 8264866511433774596240) (lf 3162443) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 136901614182553) (lf 125356808634426) (lf 136901614182553) (lf 136901614182553)) (lf 6241820693) (lf 9372026984762366017742))) (node (node (node (lf 1368199) (lf 69826438225983) (lf 1368199) (lf 1368199)) (node (lf 128104447402121) (lf 57349) (lf 128104447402121) (lf 128104447402121)) (lf 69823216672799) (lf 123709890896033)) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 15033491552) (lf 11745452199) (lf 11745452199)) (lf 55531042021443) (lf 57731273498697)) (node (node (lf 12684861595) (lf 3211569) (lf 12684861595) (lf 12684861595)) (node (lf 105015777091735) (lf 139648178307096) (lf 105015777091735) (lf 105015777091735)) (lf 100344827939109294114947140) (lf 132507057873125)) (node (node (lf 1351717) (lf 3391835) (lf 1351717) (lf 1351717)) (node (lf 105016045559979) (lf 138551351017536) (lf 105016045559979) (lf 105016045559979)) (lf 8120967193) (lf 141303419347177))) (node (node (node (lf 1286289) (lf 70927023841401) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 12483338298) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866527) (lf 7181459491)) (node (node (lf 819742003801809030) (lf 3260687) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 132504104607919) (lf 10201735192) (lf 132504104607919) (lf 132504104607919)) (lf 12027736546106405347334) (lf 136904835915977)) (node (node (lf 4228112407) (lf 3473719) (lf 4228112407) (lf 4228112407)) (node (lf 66524279136297) (lf 100067638165556) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 9298240007368016167116)) (node (node (lf 125906229436579) (lf 3408231) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860077) (lf 15704342612) (lf 68723570860077) (lf 68723570860077)) (lf 68725718605909) (lf 1007667))) (node (node (node (lf 9961593105864873607174) (lf 141304358969569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4094042157) (lf 15704563818) (lf 4094042157) (lf 4094042157)) (lf 96718788228421268019740704) (lf 130307766132901)) (node (node (lf 88520954912905) (lf 3195163) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 1187930) (lf 3959840787) (lf 3959840787)) (lf 128107132035271) (lf 9150666052579047833768)) (node (node (lf 53330676293663) (lf 3408193) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297269) (lf 109963377180726) (lf 136901614297269) (lf 136901614297269)) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 88858040197222780681601030) (lf 3359091) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 103916399665309) (lf 16107962464) (lf 103916399665309) (lf 103916399665309)) (lf 138553499295900) (lf 8389615723)))) (node (node (node (node (lf 565253) (lf 141304224653533) (lf 565253) (lf 565253)) (node (lf 57727112241189) (lf 3473789) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823350956091) (lf 16913399932) (lf 69823350956091) (lf 69823350956091)) (lf 6510338141)) (node (node (lf 1543675923) (lf 9482761497348356702400) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 12214919222) (lf 4228259887) (lf 4228259887)) (lf 9445602264933595545760) (lf 131407277777095)) (node (node (lf 1946378261) (lf 3375401) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 102264782405656) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509478091) (lf 129758144315562)) (node (node (lf 2885984291) (lf 3359055) (lf 2885984291) (lf 2885984291)) (node (lf 9150449853405299277976) (lf 136351925076026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1826967) (lf 9372026984762097385646))) (node (node (node (lf 79791760533807327459983364) (lf 14093889002892771967038) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123428) (lf 1187845) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405487) (lf 1153045214564941984)) (node (node (lf 99516339658901) (lf 3178761) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 15436144742) (lf 16040452263) (lf 16040452263)) (lf 97926090784102505085681668) (lf 57731273269289)) (node (node (lf 14832378013) (lf 3227955) (lf 14832378013) (lf 14832378013)) (node (lf 101167352037526) (lf 105564391079976) (lf 101167352037526) (lf 101167352037526)) (lf 15906480331) (lf 139104127639781)) (node (node (lf 29140078370853) (lf 3318163) (lf 29140078370853) (lf 29140078370853)) (node (lf 104466222637210) (lf 123158724870216) (lf 104466222637210) (lf 104466222637210)) (lf 52233044189259) (lf 141303419347121))) (node (node (node (lf 1417349) (lf 70927023808577) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 13422862408) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548590) (lf 59930162520133)) (node (node (lf 1677910037) (lf 3522835) (lf 1677910037) (lf 1677910037)) (node (lf 132504104607913) (lf 12080783412) (lf 132504104607913) (lf 132504104607913)) (lf 15503843527) (lf 132506789388489)) (node (node (lf 10805829783) (lf 3359035) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023605) (lf 12080283700) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 9298226494919463764140)) (node (node (lf 125906229502117) (lf 3359083) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311925) (lf 17046683732) (lf 68723839311925) (lf 68723839311925)) (lf 53332555767885) (lf 8658034793))) (node (node (node (lf 1302663) (lf 141304358772929) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 16644087928) (lf 7315365933) (lf 7315365933)) (lf 106115691421857) (lf 129757943210148)) (node (node (lf 828750302635278484) (lf 3440925) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538661834789) (lf 15302008932) (lf 33538661834789) (lf 33538661834789)) (lf 114912455598217) (lf 61030211084363)) (node (node (lf 87045020344130017658339344) (lf 3547567) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 101717107875993) (lf 125356540198966) (lf 101717107875993) (lf 101717107875993)) (lf 132505178595533) (lf 140203907735783)) (node (node (lf 100616656707747) (lf 3506547) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115557138605) (lf 126459138850916) (lf 106115557138605) (lf 106115557138605)) (lf 69825498701915) (lf 8523833435)))) (node (node (node (node (lf 1613957) (lf 140754468831452) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 3383707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823350956079) (lf 139654889193596) (lf 69823350956079) (lf 69823350956079)) (lf 106390194929471084095471648)) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 12886007872) (lf 7449468971) (lf 7449468971)) (lf 4765294659) (lf 130857454854342)) (node (node (lf 4093911069) (lf 3522857) (lf 4093911069) (lf 4093911069)) (node (lf 30239992635415) (lf 10201284632) (lf 30239992635415) (lf 30239992635415)) (lf 5436448843) (lf 59930565189709)) (node (node (lf 6644097059) (lf 3391829) (lf 6644097059) (lf 6644097059)) (node (lf 33539064487963) (lf 12885590080) (lf 33539064487963) (lf 33539064487963)) (lf 6510256201) (lf 132507192107217))) (node (node (node (lf 7379454313395251101828) (lf 141304358756543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034107016) (lf 10201636888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372703) (lf 6913040483)) (node (node (lf 30238247673875) (lf 3195149) (lf 30238247673875) (lf 30238247673875)) (node (lf 26941189365801) (lf 1966215) (lf 26941189365801) (lf 26941189365801)) (lf 125357748953220) (lf 66527500509225)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (node (lf 35737953558581) (lf 123156577386536) (lf 35737953558581) (lf 35737953558581)) (lf 14832738501) (lf 139104127639725)) (node (node (lf 88253503491431971867082756) (lf 3514795) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1548349) (lf 16107765832) (lf 1548349) (lf 1548349)) (lf 12765696388745191309338) (lf 132506789224625))) (node (node (node (lf 1679533) (lf 70926889394241) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 1089626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371806279240076607646) (lf 59930430971941)) (node (node (lf 2214797321) (lf 3277077) (lf 2214797321) (lf 2214797321)) (node (lf 3691421747) (lf 12483436602) (lf 3691421747) (lf 3691421747)) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 12819095707) (lf 3522875) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 126455917625396) (lf 35737953443865) (lf 35737953443865)) (lf 14966989007) (lf 61030076833871)) (node (node (lf 8412526040113757855876) (lf 3178861) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 68723570810909) (lf 15704342618) (lf 68723570810909) (lf 68723570810909)) (lf 68725987057693) (lf 141303956185273))) (node (node (node (lf 1695903) (lf 141304224686305) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 17046741118) (lf 12684992683) (lf 12684992683)) (lf 106115691323553) (lf 1892455)) (node (node (lf 1269787) (lf 3211553) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 15704662122) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1044945627757707400) (lf 61030076801099)) (node (node (lf 106113677910169) (lf 3178821) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288703129) (lf 136351656640566) (lf 106115288703129) (lf 106115288703129)) (lf 123709085556937) (lf 140203907735727)) (node (node (lf 127005875314855) (lf 3408249) (lf 127005875314855) (lf 127005875314855)) (node (lf 139101174472861) (lf 138553766936676) (lf 139101174472861) (lf 139101174472861)) (lf 69825364451407) (lf 8255135803))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x38160ab81630931380e4098e01941e37fe45a89ef0fa537f63be857b0f9137ee22088469bf30e240c580fa9bef0fec1884df589a61a7a6dbcdb7127d37ce30286329be31dec64c4def8d961a826f6c1e10445247648e88af140a1f726cfc18b1a0d251e4a38d9f0fb9356609b85431ab137ae16b84949bd30adc11e4de78b0a18ca6f2c7f719c1378e3e582ad0f8137860fa823a9bbf069c1874ddd83ee0cda6edc6051bb313442ce4dd78ef21a7a6eac1e10d51374e10283369ba307841914dcf94da1c745324dcd851201826e5c41d106537260f086a09b8f0e1c3f24dc5870e1f8a6e1c33d0fc9370619e87ea9b7f20346decce9141d36ee3b88c8c9b73346c4184db7942624626daccef060d36ce50f89c099c3107441a4c5998b220c24b4ca6919c22992218c06f0862233c4f389689b6307546d7c6d90ced258e50689629b5b1d246d5c4011041368620184011b4136a60ea86d91ac31cbc33b45498a9235826d3c37d1a75369626a85009b470df46834da18e8e01826cfc8b31411234e1f2830e915301bc45488d29b3b0f341d44d9b8ece20c26ccc2df0605365e1b787e69a870fc44124ced99da350a6cac3eb1045364e3a180609b230fec411491f9166247a48dca031235363e0b382b508b5362e0d3800c99db33b43f08a710dc2362c52a4d499b022042676cced1a9136363da867c9b17169c52c4ce1802e00546704d898e861f2a6c3c741104136163a38d589b0711046864d81986a25026bfc63f0d1935f631f86909af710d419a4d7983fe1a826bbc44b076d35d64e189189ae7183c6b8c78b108535be26a869e99fb211467e88469adb0ad40414c5998b228726b5c6d50fc135a636487e09acf17fc3b188389acb0dbc3f24d639ab625ba6b0c54b1061357e4b083e29abb0e043f24d5b942624fa6a1cd4314e9270e50989c29ab31d240304d579886245a475c9bf11d535566a387dc9aa71b843f04d518fc21b845384d4f89aa16726a6c75d0d29352e4a48a1f12d922b64568a0091db282c4764d4994b2168c5304d479402280c4b84d458dce33c26a1c5a914b135060b3845c9a7f20d42ab883291df28344774d3d99d620d269dc2d7093534e61f883b69a6f15f43e34d3586de0cd2699c3c7102134c64a182231a5f22bc48e4d2d8fa624f450f89ee9a571d340304d298da2349e1c587e29a4b1ddc4224d23902234864ff8d1f9426284268ec8890fc1346e674893c9907088c6418a1c9a3321bc303863b0b3a15743f084ef09b1345e43687e09a2b310c49e4d13887630fa455c8ab139d344642a8d0f8bee20d2686c3690669342e2c2863a99bf337c48e4d0987e22082683c2d7093934163ad86a09a070f041d34d019166251a67fc777108533f6308877f010533ee3a087ca99f30ff403049a593fe284c49f8302916322c44d24cf790fa1f9267ac9c713da268a679c9a5137e25124cfca13133d33c61c287e699df31944a14ced910a29c2675c9fd19d3287c50e4ce7995a27f2672c5c91021338e264868c99c318fc3344cdf93da281266ec57d0c71244e4fd891299b70dd43f14cd9874e255e45a895699af0b8466ac01500260c0a669c3750fc9334639b8820999f0e0444387e2999b182431d4ccb89aa1a924c4c9fb1311332632387d2998f21dc303863a98ef31dc49f4cc587f61272661c36f066d33063648cbf910a1f8265ec86b19770fec4104cb989aa1b3c3524cb791e6249e4f38926996b0b841e682fe9967213c3ee4cb185be0d040f483030d2232be49e8cad943e2732655c53f00c132a62598668994f18fc3334ca590de1f92651c7fb0fa5320629a8c8081a70b7c50e8a23116a22b449e896d129a0c0423580d3064932861498248993f19e433b85410e8a018264ec6790cee150425e4c8f8ad6323a64dc25b0e3132663bc8082992f1dbc38c4c95909e20ca649c6410e3a1c12648ca0f13af287c4eb4c8f8572020a646c86d1085322e1eb8853101d32263208708990f07840d64c85843e2734641ca1f122d320629b881e985f30bc5f687fb17b131fe227844d010531f63be8867108531ee3be8bee98f3270c63bca1313fd31d659080af16b531ce191868f18e3253c637c9ed13a531b60f581ed187330e40034c2f985e096c635caaf14c60032634c44f0c22212a633c0a30605319645789c698c707a41914c5f913a001a62cc8b51339312e00381bd189530be61783bb155e2bcc62d8bf518be31643898a6318ba2fcc630c7f117b1317e62d8bf5185e113c1de4c5d87ea3102628c7130e320a3429b8060985f31740978af314c62f6461787f118a1317662e810f02622f643f88bf3104a1cc45f74c5d97b21fc45f987f717ea298c579810d18823172617cbd90fe22fcc38b8af314c604bc1f980610a6a30ba62ec7130ee22fba617cbd90fe22fcc3fb8bf5185e207a62dc7f717b131663c487870105315e4658c55809a314e44f88be98a331045f94c4f9132001a626c0071897013444c8a0b117931265058898988f0c8c622c9fd1887287c4a44c418e7e1cf40304c3f87ca0eda61ec427106530ee1eb880e987301bc44e8a0d119530de465806e986b22b450a4c3386ee03ea618c1f90d4930be4338bee985b07fc3524c2b86ae2db2614cb6d184f0d845994c2598462db41ab8b4e98470d141a58b52984330545fd86ad1809) (ReplayFast.packedGroup 6 0x3c8c5124f3590e21f92799c41d1e593cc64438d689e5f221c6ae4f2d85be3c0419f8f269e571b543f34eb98c7e1ac475c4e7986ea39e43f24f298c8e1d744e34f27942a3c964a6832492a325dc4a84f2398de1a32790c5a115d53c7e3fa88329e3b0dc424e4f1b8712124a78cc3251e2f1f3c4194053915e0254048804f00a617b42f88e830c753c564338cfe9e2733ac4184f119dfa20d2787c09501261d6c3ae87c70e622bfa74ac3f108a93a2e35586e31d2939be0498091082239bc745849a9cdf024c0488e6e9e1b3aac4184f0b8d721ab45738da515f53c2669087dc9e0f11e41874f058d861a82781c6d716053c061eb88109dff22145814e778822105c73b4efd99d61f7277dcef716053a5674a868e9df321fc31d4ef78e82025404988790daa1f2a77acad307062b5a779c41710653bc650e8b02998b024c048838119893bbe36b87ca9ddb190433348cd919a01ba775c6c10ce93ba63a08e809dcf1d6c3e34ee59d660c92771c86b1bf526f64df89bc9dc321b45814c9199221c1a76fc71b0ced3b7643880930122110476dc37509353b661df88109daf1fcc1e688109a671fcc6994ed58dc61f82769c7cf064531260038c4911f93b463ad871b0f8d397631f8e5c9d9f20440dd8ecd9436340417f4ecb9b7a2042764c80d1d8f36f44184ec5886a2b7a761c7e706ea224a760c091011e3afe065837b01f53af616f82fe9d77104442249cd92922734191868f1d43104474fc75b10893a66048808f067a0d2c1b18ea115b536ce0dd8ca6916b36cc4a448af80a6013c45786070bd922be74c8aeb0be622bc5798b031d3e22d275cc1bb0cd13a7e74f85a1160e3ac6370859f15cd3a7e398809501261f2c43c8cfa9cef0edc56f48b595fe22d4587884d10aa21645838ae30fc20254049809100ea01cc37086c915ce1e643e3881d1d3e127245acb0f0fea22d4418875b0eba2bec50e8cfb8b422c1a50ec095012621e436487c8916b02540498a1d116a27042d08b0710f239dc57b86d519f539de3798095012601d403986410fc21aac37086c915ce1e6425987c70e361992739c095011e392e26a86cf0a0127be0578302938f07a434748af961e2bac2e1862315de1fdc7258b070fca1f8473b8eb115ae3a4c4578e7315a522be57d8af70c7e1aac0dd8b030dc22b9c2598ca91382271c45a88af13de268c3e9859305be02bc56d837b159d3ade16f88ab83d21f4c34788ab13e13ad61918eb394462536501894c9d63371c5678b030dc2169c5734eab94463aa650189d09cef39dc3f04ea783760bfc6778ca89d3f0e342d38ace9c972bac74c8b0f0c462bbc3fb8e9f15ae392c5718ea715b60d1416f85a9159e16945738ea916063aac36586e50dae2bec5698af70c7e06ec757c7d313de22d4756c93d13820c0c2c886689d570254049808f00ea01cc28087cb0f92135439887989d53025404786ab0a0213542cd8afb1bf21ad45694ea79d3a02440478ea581960dcc07d4e4b95de1fdc57586231d3217cc2e180950126215c1ab8ea5116a26b450e85bd106220d407f875b0822105c56f83b7103a392a74fcaef15d6188c74c85c3161e1fdc04980911d3e2b6c753885715c60fec24e837f1d393a9e75385f30126024475288b5143a338441a8ae308220fec24c4ea59d4a3a72753c09301220cf41a58cc515c53a964fe899d012a024404787dd0d56169457385010a06166c25480f51d47028c2c94e9f8122023c74f85a91d432b3c06580fa9d3f0db474ec5a9159d3a6e0278a3b019602e274cc053009e17c274bc32313e2284c4a54e9583d22b4a749c6d516053a463f2847300e601c41f88d6508a93a3e39887c69d1b0efc17f4e8b86ea2b6a744c3850fc531e663c86669d0f08143544e85840a1a92741c87f1605343e20b8d0e9d03219c4104e7f90ce207a73eca2912eb11ac459c8b312e939ee3ae868c9cf3221c5814e778d922c0a73ac2e7064939ce3718b02986b30d44e24e7186de0c3a737c411084e12641f58ade9cdb1d743474e6b86d21272734c75b0d1d397e3f78e5e9ccf08542344e6589621992731c4130649397e42e8e5e9cc31fbc72fc71d101d39760f486909cb7190438f84b50cc9317e1df830e913b283444e489f913e12bc62f4c5798ae01ba72cc27304da11c272bc2df0649395638487070a4a144a6e5c7f50eba372a729c0ab060139461e0846a9c9f07843474e4d86ae0b841e082fe9c971f1c5814e4983fe0cea45ec8bd0099391e35c8e4589661992721c873160539064458b02989f10441da489b9136313a71fc411077e126271ec3d710ba204271dc0af060138e6037876b11a226dc4f44e378486091c2de85bb02020414288850b1899263e505898e881314cc26044078812016c2034e358c7e1904603876f181d38ce3f68811141e22d450e8c3c9b13160c6c44e3186e238be0ff823c99f30ffc67c4e2d8a7a14e433a4e2b84061a92714c77b04061a82713c371066538867108e258bce1d2c40f4e219a563882711c1890bd218da710c81f104217a467c4e1f9902146270ec4d71bad386e2a180610bd21d5a70cc53f0979385e29f84c09c2b1dec3e44e1380a2014c04a87570f9538367068bfa9c231aac00e801f14ae1af4707c67914cd38365df86bd168d382e7048bbb0d7a2d0a704c6af0d622ce2703c5f717c5)) (q (ReplayFast.packedGroup 6 0x33a7d1cd8b14b600e47d0cbd105ae1b9424a823f047a0f941f381a703b9362e7c58bd31b163e7e58e8bd111163e062d78bc89e331b9416b8f7f1f122dc43ee89fd143e25245008a03144628144f689d313fe284c49f8a111f02124c3ad83bf07ca1a3c78c8b5703c20c7417f81af046d362e5538a5b00722f4416b86e5047e362c11e4f9d954e2bac7c28f9b908a211c3078f510efe2f427ccc58503123df27cbc1550256063a7cac0391bf13e4e37187e29f231b743f14f8f85ae2f427c6c6e317a13e2e3738f8a8fd31b9c3f44f8b9eea1fa27c4c371066607dc7c3caa714b600327c2c87517a13e0e44585850f913e065758a5b0936124c44083bf07d20f9c5ea880f00c21c6c2c087c49eff21344278bd117aa0b5c1f584949efb1d443e54f7b897619d27bcc3bd076a04bc6284d938e361c4a3a8c7451b251d3e3a7805f0ea13dde1ab8345173e10d45b84f75910e2f427b9c1ff0665274650189d10d1d3dc6173842707513dbe61e88331edb105c5b64f6b840a0cea22cc05d00b61d4a22bc45900fa115a769c69313a2274c50189ed1446253c76988329ed311246474f6798ee0bfa7b2c5e70bd201827b0c05d00be10127abc16708b53d5635687dd19ce1a427a3c313061e04e405c4f43887e031c19a4ef797260f1c5d44c9d993a3a5600f8678955f00745574e918cea19dc00f8aaf8392003250ec53d0b0d1e6e42f8f00878721b450e8aaf078600b4017807700f228d45498cc318fe1e6c74888231d021d246c2813b0e8228d400581db06293a461fd8e948f3738241e18ab7005a00bc5578a9319862a5c4368c7f151e07a46a98aa30d6e21143ad87711576191c34789d313da253c68b879b1d020fec1f88a9f153636861a38cfd85ce104c1914c7f8dc63a221e1cf61143a21b467e8f6110da354c50e8ef70efe0aac42186071eaa1b8c77b877f10da210c3038d531c120f0c5f58bbb139b167c5e643c390da354c77b877f08a2210c30383c316de2dd426ec59f16e10f0e4368a1d1aa63d8463f8ef70efe210c3038f5910da28746a98f611c122abc2088c7f1dee0a443bf82ab0886114442185f30c0e3d541e18e910f8e1cc47a682e7139a07a426e8ba917be0d1c3ff83231947252c56fca1313e21f4a4e6c7310e362b7a26ec86d1b8607a47048ef705561dfc4368a1d1086181c7b08d531eaa3a443e387311e9a1c6c3558411155e0c8c4e6894b129e287c50989ed138227c44e9869119463d1c52d871b1b0a04f43558d53104604ec5ab8bb309ba19b40d783149947328c33284b317690f0e35586d51d22299c5ed8ba516ee29945588af517ee2e3c5a087c71b0a0b9c1a381e90ffe1cc46d0811306462fe4411894b129e191c2e18a1313da25644d789d30b7a38dc2dd868f02060e9c2a8850b0786315a77bca1d1ec238244368d53010618440b184d90b3935ae3238c729a33072433b4adf9c163bda557ce0910da2b7c68c8d6b1ec228744368cfd1ec2287463f8aae9c1321b46b44d6d805e35b256fcf6110da1cc43b88e81108a2b7c1d78e1f0e2934667a68f6110da354c50e8f570e363a041df8d1907d63d8c7a18f51156e3b547044f579ec221b46a98a1d155e3d5c7b1c77f089a21127abcf431eae3d427b0c60f18f93d5e7a68ab715462aac55d8aa70d5e3b7274bc2cd0efe1f22557c86d1aa6346474087410e621c6c50e8d690fc21aac371879b10862114303860f0c222abc208844308a23d6c74b8f571eb20f047afcb9f17463d762cf8b9c9eb32e245c3859f17193a5e5c78ba507820b8474b4d199eb204f47ae886d143a2b7c3be877f1e861dc43bb83bf1ec2017c1fe8d19156e2aec3238e091ad735ac5594e099c123d7a68cc0830c22211c0ac81631a3217b27afca9f15463d7c5474f619eb204f456f877f0efa0bcc50e84051ec2181c3088aaf81062a8c557859f154d3d86436884708e61f927acc86d15be3d6473f4f5d90da3b527a1c2e105be3d0a56fc86d15be1f827aac7c30f921d1c2c34adf90da287442288430c1e184456f8607077e1aac36486d50dc21b8c7488f5d063211447aa808305c22adc54f8aa315662a3c31f8f5f86a63a9c5534f5d88220efc22a82ab0f8e1c6c3988e971eb70b8416f8b6a9d2f3d5c5fb8bf916ee2e945ed8b4103d2191c651833f1d2d3d5e7a68ef71eae0d4c1a08b6c9eaf3d3c5e68ea717753bde7a68b39167a2d1459d8edd8966328c3328c6513e93a463d885870a76207a56fc44307fa0ffc23a8083146a3614030881f0a761f1a50ec86d009e0144049809500a63bdc73f882315ee1c6c1df8f5715be3d6c4228a1d0f922bec35586e315a63a4456b840505c23b747a7834115b53a460298e9110453d6e4368f589eaf21b40298823077e39fc38d83eb07e22b8c56b8f571eb31e6c3f04f579dee2bdc04a809310da211450e87c908962bec35586e315b62b4c16f833f1e9d3d0e7aa8f51005a00bc7a18a969ea3020c63f8f509eab2a6c5b580831ea7114c7a8c611108d3d3e0dd8f491b653d3631f864118053d2e6ba82229193282c4644f4999de0bfa6d0ca671b422d727a3ce7f10462d5c52d8da09e8b0b8417f4cf599ea19a27a1c44b06753d0663883229e7f21944214f3d8fde1c744064f3b8e363ce63f6880c9343280c4d049c59406271279bc5a3159d23a650188e89e47) (ReplayFast.packedGroup 6 0x362c5d98f9917a63f6427b8d8b17663a445e680e91f322f4c5e886b917962bac5538df11f021aac52d849b02fe00f4557823e9f333e046c58bb31d2234a45e64f819b162ecc7ba8fcb17a53a4607486b30d5e2f445e98bcb0716221c7c849dd93da27726c5c0e90d563a445538a5b09aa362a7bec03901f93a4607486ab15d6296c5e68e911f020fa41f380611f3a2f4c5e886ad05ae16047be8bca9f033a445e680e90d562bac52d8fa717a62f4435682d71796125424c8389163a3e647c04fa787163e9a7e6c61710613a460748f7517a62f445e686ad179613dc3ce86ab154e3a427cbc1d3047d13de07486ab15d6296c27b8f9717663f345e68d2917a61ae45e88bcb05ae1f0c3e4875107d212640c48e1d14393f3607486ab15d6296c35986af17a22f4c5e582d70f860e2c3a883e909293e5e7c78f9707ce2bac52d83e900c213dc07486ab1fa53e761c587e89f2f3e3c27b80e90d563e5a27bcf8f09ed3e2633b84bb0ea913de7ba8bd31f9a3dd45e980e90d562bac52d84f707d20f9c0308f891f3a2f427e7c2ff1283280c4a04f9d8b021f142a088ca9f131aac5758a5b179a2f44356858117961d443e244f789ee03a43558aa714b63e2227bcf7517a62f444458bc91f9e03a45e686ad1796124c5e48bd10d562bac52d8f9d0f8a160427b4f9d95d6296c3a881851f69276650989d889ef124c3e284f703a63e7403044f7847e13dc33e4fd78256125a7e9c68917a13f062d88bb29f2f12541c48aeb1f2e3e0c5e848cb89aa13e245fc7ed1f8a1d8c03788cb141a22fc7e087250e4601327cec1851f393f3e1c48fb58b5e2c727c4c6a11efe00327c2c4bb0cf935660aa83b6993305841db40e995d6296c64c8bd31f9e3f5c074884f10aa2f445ea8bc905ae3ed2508c5830c7124fe4108d59104503a664c8bd301d22ecc7ec893e93a71ccc39a8060927f3f5c7e78f8916e232645e980e9154e2bac52d8fd317922f4416b849509360efc1f283eb07d20f9c0c58b5717aa018401e82df068a1fb4659858313fe281450989ed142224fc4e9880f05fe3e1438d81af0db21b343e3823517962f343ad81e10cb21a3a7eec4d70add2326464806e9fb70a0412f4fd79fae2f5a7ecc3890b622c727ebcfcf1fa62f247eac607108d3f4e64c8bd301d23f462d58bb29f9f32645e980e91f9b2ecc7e5cbd111163f262d58bc89f8f1a2c1914fc58bbe3f0e1ef88109f83203c40683df07ba17740264fbf854a0a8c1914fbd885e3ea62fe88349f3f02ac1ef83009f37049418048c5809a26dc4624f8d827618d2693c5c9178d32667ba8f8d1a4d1a263e1853d0f9103a6074833d07162f4c1c48f9f1f362f5c5538aeb0d122f343698bd105ae3ea4427885517aa2f241f58c9909313ea65538aeb0fba27fc5098a111f5212647de8c998b0a3e0c0c18e1519313ef67c08b1c9f6b0fac7de88208d133ed47c48b7101d20cf41c58bd307120df45ab8f9f17a20b5c3728b1d05be3e6c3448bd69f532bac52d8fa88d132bac52d85af179216143e58fbd17aa213c3444fbd87d636144a4c18909311a2638d87dd129227fc5028a1313da28444f889d30d120efc1f58bd51f771fb4407468995d6296c24c868903121a343a88fb98c7e2f2a344c6890fa63ede3fb8bc6929328045018a23140a27b44e9868f12921f347c54fb581d20e2c5e98389163a1d6c5e882d70dca3e0c7c0489d913a001a7cbcf9709313e6e5538aeb1f3525264fe8a1f129228144f689d3064e1a4c7d9c0bd1f6313142ce4faf821a0eda629c04d18a624ba7cfc0e907162f4c1c48f9e930727ec4c14fad84b20ed27c2c4951f0a08fa4c0ca0d13013eae1f588209f4b04b405d4f7f83560ed27a8c03901f537a63f885c9101903a65538a5b01d22f3426a86d31b1730c400640e99f122dc45538aeb01d2362c36f8f190fce2d5c5e982df068a3e946f48bd71efe1f744ff8a13142224fc7a88fa79f1e12527a8caeb14b60efc1f583e907ce0bfc5ea8061035e1fb425d880f0e3619f26f4c845108e3e9c30780391ea20b2c6f44fa58dbe3c645ab8f8916e20b7c3f38bd3068a21343ee89ff142624fc7cf803901f203ec0518491060606bc11f4d8b9f122dc45538aeb14b6362c58e8fa50fd22f4c1a88fa717ae3dfc3ee8bd113fe0b5c3728a13092a28447d4c3bf07d60fa41f38bd500c21fb42c0880f0e361f2a7cbcf97076d3e9e42288470ada18443038f510596125424d83e9031d3e966c58f751f3e2f4a7d1c75d10613e8612d83b49f3b0edc7cb84929f1717cc4184d8b81d2296c01c8fa1007203ec7c4867f154e12442468bd10dca08f411f81a704220abc1da4c678dce1f9a074cf8916e202f46c586df1e322d5c16f80e917ae1f9c5e98c67068a3dfc3ee89ff13fa284c50f893f12920c9c0f08f8f092a08dc7c2c3bf035e0bfa633c6df0fce2f4c7c48b71017a3e7c4268f1916ae1b7c01c87e717a60d143ee82df13fe27f45098a1f127e252419381e1047a08ec24881af18ce03f2074c6df154e2bac7c28845108e1844303860f1ea20b2c15b8495093608f41f480e9031d3c660ea88d29b1702f47c48b71154e2bac5e5863f1f162f4c7ce8bd71efe362c7d18b1d06a21f744ff8a1314223e945ea87ed17a20b5c3728f19092a055c1df83e9101e063c38d85850f953e961f5849702ae))) (q (q (ReplayFast.packedGroup 6 0x2fea74ac01d1d293ede21388349e9f2e445bc82e7084e0e9a72ecc01169a302c72e8b829c43007400d83129be31e8c3d7871095971fcc3f68b9a958f023c01f4ac395862ccc1a48b1095870d7c1a38b14957f2fa42e48bda95772ddc54b8b4e95172acc545880d101e0f345ad8ab78b922d62559c7f10fe62e2a555c27b0e252a8e4ca85c918d52a7e018802f0d512a6e5bf89ed03560cca518c1a914612a5e0dd8cb495272ddc1bd8b22951f0c4c188828903b52a2e5098b8b0fe22032543c6cf0fcd2a16170835303760bfa53dc413068e11a252fc71105021c6251ac17506be11c2518c27d03b1287e1738413068e07a41918d4b08d1284e5c68a0d8b922e2a505c1b9194d280e3588f4e93f7220c710400d94e600324fbca5313ed27d652589f493e729ec4f949ed94ee27b24f3ca7f13cd278653789e0937f295c4df49b7948e26da4d9ca3f136526be53589ae935b299c4d649a9948626a24cbca4f132d265652f8994810728ec0414991947626424beca3912f900ae00c802a804328cc010496b801e25aa4fcc2a71be100fe00c803e8077006401d403d803200f2008c08700460042041ca350105002e0058082801b2afc00649f7953e00324faca97001927ce563800c93db2b0c00649e7959600324f0cabb001926fe551800c936f2a4c00649b3951600324d7cab7001926b6559800c93532a3c0064997953600324cacaab00192646543800c92fb2a14006407980f2003203bc077001900c6018800c805f00bc006402b80560032010c021001925ae518800c80f701ec006402d805a0032026c96b0099001e4b5800680df26dc03748a5936e2292461c9e71185229e4f388a69147279c451493393ce24ca47bc9fb11ed22864fd88a092f727ec4d4490d93f62432472c9fb11c923764fd88dc917727ec45d4979941a27824bbca0d1321248e50689229217283448548db941a236a4b3ca0b12cd24865058920921f282c48748e194162382483ca03120d23ee50188fa8253284c094495f942626ba4acca1312b1156650f85589277287c4d6427992ee09e246bc97711ad23564bb88d4814325dc050493992ee257a47cc9bf11f123464df88d0918f26fc4634937937e26ca297c9ed0a5d129e4f684a6834b27b40d247d393f21f4a495c9f70fa5241e4f987d2920b27d43e94559932e1562297c9950a5d129e4bd84a691f725e425348f992fa129a178c93905e123de49b82f091eb24ec1784279925609e20d2c9050349235e48381a4825323d409448d591f604a2468c8f90251233e47b81288143235c05048c791aa0282037c8d100dd230e467806e809b231c02648c191820132453c8c30099001e4538006914b229400348a39146001a450c8a1000d380e3f78e029c6f1ff471b4edd8c823b72069c34301a53a9e35e8ea698db009c636493f812224fa44cc01511313d5631f8f549c27024c7094fb590ae372a6a6c6471a993da60188f689c470dcc7a14db38d6236ca61ec8831c45030e01280c2858f022c16342c581160b120bbc08902ed05e60448178816b004c05a44cf8ff230f20e1c015038506fe00a81be838300540e040c5804a03120f8c02703e107be01381ee83e7009c0f944cd8052133225cc029099d12de00b84b8806f005c25b4011802200da2b9c08d0ae502ce00980b299171fb46454c958fda3252649c7ef19253e9636d87e69f1f21f47d54f198702234a6f8c0931be138661be8f18998b21f46624a1d812a287270bc01f1c31328600f8e1689b300c426c44bf803e12fa01fc02b007d161e04a85868b1702542c54589812a162205cc01b017102ee00d80ba85b7024c16d42d981260b620c6c091031900ee015803a807b00ac01e426584ca32820c7c091031d323e0188c8e819f00b4067420f805e083a104c02f041112f600f84bc85bb024c16e41df803a077a0c8c09103210836017820c842300bc108420b805e082a260c01f0981130e00f84c283bb00740ee41db803a076a0ecc01d03b13dde00d8fa48813007c2044e918dba1f9a44cc63f0c92192c00381c11132282c4844df184f60b726c5c17506aa11aa664c05f081d2a9e4408f8e88f7221c7c940e981d22a9c57584370872020c6c5847b17a20b5c6f886cd0f9215ec2be8bb3179234a42d58bd2955f135c3544a01831618f223dc0e908762f5c5538aeb086e10e40418bd114022abc1c5847b17a6213c42a8bd5179215f43028ef893e3284c4f88cc8955f28045e882d71b1603a421d8bd715d6296c5578bc91f6a3edc5e9884f17aa0fac6c28820955f21547c98bd294032f445e68d8b01d22a9c57584370872020c5578bc90afa3ed45e98a0108f6181431d4a019eee2a9c57580e9086e10e4041857d05ae10ec5eb84111f6e3f2c7e887dd1402280c5118e909fa32bac52d86ab0d5a3dd43a88bca9eef03a421a8b711eee0d445ab8b1d07ca062c6d14fcb95d6296c3ad875d0f8e274c5e74fb787d2062424e4fb587163e4a557caaf07160e247da8bd29f4f1cc44104f8f87d624fc24e4aaf97a203a45538aeb086e10e40418f8f155d3e660c2849c955f2f4c30a8aae9f1f2f446c58f929f0315b42af87c89eeb1f0c2b087ca9d233edc4194d8b81d23dd45e98aa715d610dc21c808317a2222c5e48aaf9fa22f245e986e50af616bc2688b1d09ef00e428040e99f1e) (ReplayFast.packedGroup 6 0x209c3a08bee857f40ac15f8bd72026168460e501397ae2d348099061a0c23002838c5a3165d418683087e0a0270b842d18b2f0fc21f941c68bb1150a24f46ff863f211d0afe815909d057e404c2fb85a1178d175e2ed85d718a9418e1ad904785c241da809c5a1213a0d6c5e38bd50b8e27fc4fe8d5b12be33a441a8fb71062105c82390131795411e3ad9069179e2f443ae8bcd0d8241c2809c417173e2a945748a5914b62bac1ad81bb0d763d14823839d179e40a47fbc5c30b79171e3ee86ab0d761ad435f8bcb179a2ecc5e884d50e821a9433b81a71f0d0afe81582bf17aa2f9460d85f70b8e20d47db8d15882e2e046698bae8b8f17dc2e28a79158a0b845118a21144e241c4af89bd0b4616ec2de8101020a040c8338bff20c61f8215fd02b057e171c2fb8bc717c634548574feb8b462c7a68ac5f715da2aa452e85fb0bfa0b842d18b1f0fca0cf41bd838d16e63dbc5d08fe5150a0f0449e8c4312ae37fc1928fbf0752190c3228c37013a2272629cd151509171e8158835082e10441cc85c717a63fdc5d685a320f62caa2e3d02b106a105c1cc85c70fca168c8208feb071a404a2e3c835082e3edc5cf8cd316e112c633484b118a50afe51389bd1442257c51182e10732171c5e98a7515822c145f185c50bee241c2d185bd0b76040408281030a0a419c5fe8279181e41a439b8821103e1c5c09e827f056617b412e853f035219ea13cc4a51442257c5148e370c9e142c28786fb113a226c45e8c37079206dc15f8278a0cf129480e86410c8a227400388ff132605dc30f851f0a8e14522e3c5c70bee2f1c8578a2312822a1483345c78b8e2f1c85490af97b642b63f090ab8daa2f82854d01d20cf2e842d19031163d3d7635e8ca88b8f3d7483385c72152168c853c7e10fca4104853838d16462c54361905f1649429e853905f16d942a65e58bcf20d6426636a8bd08b8f28a44598a2112be2564511894105c2105c1e0835307523d1423583a708d233540808105036206dc04482c1049624a449288c50b8e16ec48384a511422ac455c8abd0daa41aa833d067213131266248176a1330b843f087e5213241442d190a7071a2c8c3618b24a14f2e943618ba6a1332f2c5cf86c306ea2f3482f8b70a0cf28a44598a231d5225344a082e1082e0f041a98d8b08d23d1410d82151cda0c8c3f087e520ce2a4a7aed01d1b8606ec51189411e8a0efc7ae9099214b1aac3f04f5d8c7e288c4a082e106061f9485280af1eba0e3459290390b3e2c6a7aec63f174e40e47ae50a5979a35a45e850999446271484c866698a7250448d8f4507960f24629509d967642742d08b48a147032c07b509d967a2cec2e2909d166e1f941c690a18b462c4284fc0af162142762fb8a8d14820b8420b83c1106a288c5108a29129a241c4ac895f11660ea41d385bb1b16041408181a3094a2c4444e88e30fca030c19e837b064a2cca788c41706c23c4284dc669186e14ac62a50998e36208284bc72d009a279284ac215201d411e0dd864106b61f744ff89fd1386356c6748667208e3d12849caf9156a315a848ca3514f62cbc1bd8b82a11f302c3648c18a11b19dc8418ba2a117421c4ff50898c9a2b7a843c2e113e142160f381e51871420e0d78e4c9e273c4c3ee50819c9a086c234507f8cf219d414581d8a0fb1d043e04e2d9c5a161a83dc37320f3032c19a5077879241d60db82fea0e7241c2dd85bd20a2192428f8547020214544c788bca0e32dc45cf8bd10e821f0c350867705aa08140ec506f8d822fba834c7370e22207c4108c8120d141b64ad89b11c6e0e9a835c737103e208433a853f20d304f42f650678d861b546025065916628a282fcfb7084e0d040f4905ea0c71b5460b50618daa306282fceb3201d417636a8676a0b71b0c3f05059884e318a82bc38d0fd5415646e88f0a0a7109c19250518c8e1d7456f904f944220c2826c75b0f81412e361869ea09315742c35047906a20c43b1871f0e420f2c822c42b0852315a629c223044e0a5462982c6a0871b243f150418fca0dd41bd8b18a07f2fbc6b48beaa07b0dec3f2503b820a31324f4c9e90ed540e636787e095df2bbc0058994a06f24f45424985896e001c4c2503592a20c8a819c2e115bd40c61c687e4a05f406c083502d914223c2815c7f90ffe2f9a814c81f10460ffc620502791ca2332812cfb720472b7c51050218d922f8280fc63f15bd40663219018a03b105c5428d1b1069406e4778c36a033191461c5017a02e0d841ab8b30a02f2cdc1ad8b52a02b40541a7835b169d405659883451665404e8088f6c950b0f0454250118ff21fdc5c5500f85ce0c8a126c24d0e2940365f885c917c5402e2af85690a01402620983c708d1401e12d8f789fd73fac5975005a00a2ccc1b28b14a00b0d441a78b10a0072dec38e8b76a00305840874fff97ea17245f34ffd98021aec5a64ffb85660adc0d64ff984061aa27fbcb7f172e3edc60e4ff597fa39846074ff384b6274c3894ff193a61c427f7c6cb0d3d3fb63f987ef17253fae58b8fb716293fa60ba861e9fcf1fc43f78bde9cdb191c7364fd397da17245ef4f6d9eda3f4a7f2c417084e2db27b6c8351f6e3db27efcfdf1fc7304c38e8c009fc33edc5be4fdf98263f446004fd99e9a1c743324fd3970a33845b54fd18c8219927e5cc0d0e3a)) (q (ReplayFast.packedGroup 6 0x40f4590512996e640f458f5113800e0cf41a9835b06b20afc1cc8acb0fca147a693c5d91a4d147e214842b05c22f8c8068ac1160a17dc76b8a15141e2864483893b19d226f42dd85bd1062154437f84a5020222a44618993120614540bb851f0c3d001e15f83991596001c59f8b3d1502109c20b8b33166e449c889511f8152241c2dd8199223d449e59f90778b422cea003c2e1057e0f341cc8acb000e2f648779077127a34044ab8ce914360ea441a85b91dad41de8779077221f2f641cc8acb221d44964ff89fd12b233a41d485b91069443e5f88bc90b9e3b5c50a8a0f115a33a465988330b4a1aac35a875b176e35bc5f550ef97b2105c5d1842716ea104417083cd1792173c76b8a1512820c04057907b1641001e1cc82bf1596001a703c13701f9001e17083cd000e2a0452e8aa915da2f1c2ec8ed7141e255c67483a7106620d469f829f0bfa43e2540c5c90bee3b5c6de88348a13176476b8a0f19d216847038834800f109c20b9121000e2f1c5b88b9f0b923b5c50a8941152e443a003c4170852109c21582e1079a176476b8a15141e28644a0893b19d226f466a8f452176411c1808a97036202a405785090bee20c42dd89070aa21bfc2528007224a43ba003c515132601345408006a24b011428f861f0b3e05dc47e88c9152a2ac455090a786f63e92284c0af0152176476b8a0f12ae285c4ee841715522bb428490a6a2434484891cbc717a617242fb8ed7142a283c4568ce9196620c42d586ab0d6a1d6c5d98d6f17994486214842b05c20f342ec8ed70b4228545078be314ea2b045828941127633a42fb8f45060220c42dd8907036202a488fc551094a30e288ec63f0d6219a288dc2e1079a3b5c407852d21f6446408d812507520c044a0895aa233179445389b4a22f002c4d45115801627b287dc2e121f5444e6698b48a2231b845e8510f97962f44886c6d519b5442e16a87caa2131d74603509b9062366c3ad8c070d961f0c350871305520b54102825c8a1310a421582e1079a17ec41788cd186e228462a909b0a121c8c3268704a20f1bf41255105953a40c45445103819603e2880cf45208e43fe0d88c4ca1bb0b848238301114e02644798108a0c341841ad835306b2437460e50618bb23b5c50a89410b422a5c8308c1ca0ef2a5c83b4edf85c20f343b4829f17de2fac1d386c912b624e44a08a1b1e8a2a5c40781af1dbe2fa287ec2e1142a283c4a0890712ae0ea41d381a30e02092c02381b7021202a418250f385c20f3487c8d3f144628844a08d1f12b242ec8238ed70752178487988ed117943e617083cd1186232447990f91dae203c2f085e3117a43ee823826b19b3336449e50f985c22854507894112ae43cc1d450f78e02092a87ac0b1060943ce17090bb060202a408450f18c7e3a9a877d041162943b62d18b129dcb02f477250eb8b422d6a874c6cb1add227e8738dff0cd20bb444f50e78c8a190c44e50e58eba2fb24dcc3c1082e1fe4170893d12ae33a41d483a7106620d40a6829f0aae180e45489b90c05438e8138151064943862d18b2ca1bf06ac12e50dd976240c45974d638782358a86dcbb108262e0a86cc3030c8234b286bcdff1382199a86ac205005d434e043808b044d434614c82a3043d409e1928fbf204e030a867c3bf1045433685e824a9d832b6c7608ace9df73bec57b4cb7821232dc12550cb8b462c62864c38d06ea2c52863c6db0fc143168188a3ea18740c459150c182920c9285fca670e8229ca85ec64d120d358e0578d8b1ac60c02499c099021223cc49982c4a1770b841e590b981620c0285bc15b093142ce38385250e11426e477892304960eac04c8108a10f1cbc834506b8e5e305a834c6c10ced40fe320871f0e0d404e0dd863f1b661da484d494783761aec4a38f449f1706ec3364c599882208215fc2bf16ae2d6c62c85a116c931665ad8b570b3e2d546a98b62933326642b942bfa0560afc5e48bf517e62cfc81f8bf106b642bc5f48c59127a34046748a090fba1aac35a86bf0b522fac5db8b211ade42c43ad8f8a98b340ac5e48b3f215e2fa41ad8bf505c2404c62c85f320d20c0c18081af077e33445f685a90b4a2c845db90b10fba27fc4cf90870b262fac25486c50cf141a65ec86010bfe17cc5e48b3f215e2fa41ad8af114c22ab417080a9015e2c842d28bb72166288c85887dd13fe2b7c85b8bed20d241ac3ad86c510662fac21486490c9630e285bc6010bfe422483750b1a1622cfa859cb3f115a1f74858c6ab0d6a2fac5f784d51ade1d043bd86a50b3a19dc0d380cb041141be327889d216230da62cd02b17922cfc8578be920260d6c5fa82e121660c0c18081af077e33445f685a520a22edc5f5906f0cf235bc254875b18b2164a859d02b17922cfc8578be920262fd40578b21216620d47db8411216b105c5ba907b174542ce5e480a901620d6c5ec8af114c22ab41708a23144222b4483895f0fba16f42dd86ab020609e48358beca0272cfc1709012a16310a43b28832a027170c1ad858f202542be1ad82e10d761f744ff8adf0c7e19045f58bed0b4a2edc5f790a989aa1b2c84ec76f0d3d40fe15f8bc9205640fc83bcbe920ee1f82847c939145140fe59f82e1211e24f46ff863f207d423e0dd8dc305c20c0c54280af174640c459050778daa2fba809c301077e) (q (ReplayFast.packedGroup 6 0x453617783a8a1bb3ffc5ad8b65212b16845ab50918c9607943474fff800e02345a690dd229630747ff835321293ffe5a6909118023ffc54b5091a1223ffe6808a1b1ffe3b5a848cb4d229630741e68bf505c232d418080a317ae17648878ed7165e285450d894d1166167c5e28fa5071a0dec8488bb0a12b45345d85091970642442099094a29f31540b782c1186d45364438c18a2973b7c5fa50dd811a001c60f90dd21f321e460c5091969a2c3c51a847121222cbc0b580fd1f4a00fa86ec08d17ea307476fc5a117ad26e632688a0818b025c061408d85c2001c3fc80c5011a2ab45308af1167e09e45f983cd2296221c5d1841706a62f2486e88351a7e20cc76f90f9137228545078a1b1282255c45990bb075211ac0a6913da27a05e24dcc7f915e20d4c1e68aad1dae203c2e7871b13722a1465a8be9035e417286ec353079a0b845118a211452250468f8959116642ec76b83a908d6173c2f0814121b9452e0468beea1f30f341708359221e24f4680895714360ea476b814d0b9e43e2883c1a3220d0afe4a0830084f321e45f7408d818a1fe40038279011a0afc5408b3ca1fb347c4a542bf882e2cdc4438b46811b09e41e680c50ff20b84003808d15020afc2ec8ed7141e255c67483a9106a34fc419814d15522bb41708a0f12ae0e9c14f806f118624a447990fc857f1fe415f51498cee19ec36d84bca28f360476b408d879a20041708417011a224c5cf8fe50bb23b5c50a8941221e2c6489dc37b0b3e2e74890c6e10fcd443e1ac8e3a811b221c04690c98bee2f822a5cd81060105de2d18ae8811b109c89d90c9157a448450c89bd011a283c67482e1079a28544a0910f17a205dc05883050376167c8a341778ff220c417083cd128243bc20b842b0b3e451c0dd83050152241c87388ff151605dc2a5861e811b2ba42ec808ca28f2fec7d28bbea2770f341708359224228544a08301224702bc5e851219dae443e2ec8bd09e471d9c2648f231b3543be00980150609023604680890c3d423636187e6a03b16b45df4d6386aa358a2e3c0f901f604cc0c8427984f2001c0628b4b10f22d1a13cc0c5000e171c5ea8279175e224c80e90778bee2f9280ec353082e358c59683c10ff2407441a8bff144628a436a8941129a22cc7a28469042a403c839cb8120cf0dec3f34d0f8d9e35ba2e3c87d10f21fe41708bd117c22af45388b011756171c2fb85c5082e0f04510901d12b2257c5fd83a71c6e16ec1208c0d0a0a1cdc38b45c78ff22f846878baa8a3f105c41a4279910e305a062c7f9000e0314400889108c2171c5a48bf104f20d645f1851f15011426397867484f32fc45a487f904f214245e945c7818a171c59f835b21de443a2e3c5c706b641da624cd271dad171e89380c50b421fe489142bf95022f1a13cc7f92241031600380c514462504456827917e62cfc5f8835b0fba1aac35d8be917de1d04440908c84f3031400385c71692306c15f8278912b19ec518871684f3001c06285c717a62c145608a7518362d2451389bd1442257c51189410ff20b8482390bb22762f8c2e285a315be16ec2de8505020a040c13c9067181e2ff439b87170e2228c433b87a3112a167c2308bc118921b1460345c78b8e16845ea45c7944622b483b835b0b42171a624ca27137a28844af8a230ff22b7c2e585bd20e6192c32481050206312430f51418d821d0433b45cb8b9645028a2cc0f0c822ff28a1c3c11b1542061e09080a28304042de45238b7a148c2e0513d9186240a89bc5050e2142d61008332a16325644b750af8d6a07a43ee8c45201d0e8e1709136818b1fe400383a317e62fc4062913d106903165e485a90be62f245ec85ff0c021fe459f90af17d22c841ad8af114c22ab417085a5176e42c43ee89ff13fa282456f8c43216a20cc3ad913f17d61da432586870c9230dc4668323113a239408280a9018a028289fc6c51add42d62088427216944f620b8ba311022fba1d1c007074644ee2fb9139978e16845f150538e6e20921d1c7f9106a105c1d19052a26f0f2c7cd43a38ff220d420b85a1074544d62968c54a267248c12551138b422c12729c2e10796394a6b1c2e11ac5414e8298bd4a0c309043895053973e22045e842bf86a60afa1d1cc1b057f30544408bac800f0e6415f8acb000e2da41d18b56a0330f3c407826b074d2a2e2158429186d282e3948a0a93270b9c8294547882e44b21d1cad5148a2d6c1cc85d916b217dc2d08b650746288c5108a271a3e257c4de8a8b102234cc2de85bb04ee14941e88103073e013445389071326240c25286fb0a2a151c30f85a302ed0e8e5ac8b5b0bee176456a8a91148a3edc41a8831169e10442158429082e2d4c8308b5d0746444c87643a3942a283c49d85bd0b7604141d185512032241a889c37515aa2a4452283991516204413b9113077e0f445b18497092a3154167817f186e15148955131a0622d4a897c5310b0d44b61e3817508d544ae56b800b136d44a63708b62a2271c9c5ae9061a21a2d8a003c2bf000e2d345eb906117e9001e1cc82bf1596001c8898b3f15a22a3459e85c915023b5c21584270852105c507893b19d22cec2fb88310b4616ec2a885a11192254c1b35113800e0afc1a0835b06b2444c895839915962a048948be2a227001c1ac835b0682444c895cb7517e2) (ReplayFast.packedGroup 6 0x1c291894717aa2bac52d8b9f17961d048ad887f104e3d9416a84990c5e1f1c3e5918f8eb61aac789518d97022ebc596888b22e9462e2d88bc2a2030b543e3452386b6105c2138411077e2a9452c8523115a1f7435586bf0d6a2bac8808bb3179a03442c2803b1b49462624c87b90c7944065ea8b1d16e22e7c43f91748a471fe44d8839d07920f2c5e391010a464112880c7f9144620c44d8839d0aa217020f9c1f3058e087a87dc217168d43ce84083a698ef31dc1805081832e099c12544b18332070210bc4b1000e420410b50e397423c945b950cd973e3c945b85081a1e6438c5808a71157a2f4484083cd0ff20b8487d8a15141e25044ab8ce9196a0c0482383a7075220cc69f81b10152053414f88cd00de228449490cca1f70f343fc82e11dae203c2f085e321f6231462a89e322021cac54b893d12ae33a41d383a9106634fc0a6829f186d44063fc82e10b72250485e8301015244022dcc7f912b6288c2dc511b8c92241a879c3cd0ff20b8455e8a711602438c41a8a231442347c4ac8ed7101e40641d490f321030d4c1a09080a1e7046c29688c513c623044a083cd05c22a5c65a83010e5606c404c90bd1141438e213841721032df45d58f259112334a788c49705520a1416d42178962001c10b8f108b730e9c37c8832842f30541ad8b0114e22af41e687f905c218547928217127a34044ab8ce914360e9c1d488331dae0a7c0a685b921e6446a10bcc151e4a0d6c1e68b01157a0b8418080a317a2443c594821716fa2f842e78ed7142a286c45688b319664614840421786b60f3417082ff042e0f341ad82e1060202a488787f9106634fc8c48ed7142a2534871518986b60b841e691878b1e0c02792c35b14e6109c5be8f251a02282465986ab0d7e1ad45df8c0509aa1a94742802e9e4b105c5d5842716fa0d6c1e682e10602028c5e8910f230a2ca2788cf251e2146160c58e3a9e4b12c47928006a267283c49d85baa24724e450d4f25982a2f447928d0114363b5c851c5cf17c13c961ad83cd0ff20b8465a8301221e028c594818b1c762df42138fb7042f288c4a688ad201e085c6594e3b86e6428a55bc8ad196512c62588b46943f0d5471d44b1956e001c2588f25182e2eac1a983c1082e2c0455e87f905c22f842ff8601143e24f46ad895719d225bc1d3883308d20a7c1618dff186e1c040d19132943f21ec1a983c1160229c455e82e1150a3d141808bfb0362416c6028bd1221e02a4594903d16fa287c0f482c1201e30dc4a5889d20bf192456f4f25982e22245398b03205230346698b7d06823c945fd81bb0c8222243fc82e10fca0e345948d2d05c2448c18144b1956e001c258905f182d45ce2f48822a2df18dc31e855f0b11417e43d87f905c22eac20b83c106a620d45118a29128225344598f45060211a410a900f16fa40f48918b2889632adc25880069fc322248b3873700a6207a258c88908c21fe460b8a7116022c0c539916f177e40a46068d1d20621aac59487e506b200d41ba8fe116fa288c82f89c5180a1b0c5fd81bb0c8212c28b7c8890ff240e4602905f19a62df255bcab7168d40a681485e922dd2ade55b9172a307319448251818046009c558917f8376088a8becbbd22f716945e74d2b8e9634aa8bcd0d303762bd28bbcb1d22eb062c1b98496a2cf459c39b916d803a007c33d48afa2da024404a88af0c7945ce60a9151977e3ffe2d28bd09e4b2c0c53985f3187a27ea752c18b1d492ade0038ab71e4a3c4660a91610ff22eac20b8f11106a288c514894122a12ade0038fff156d45c63208dfea2df40a462c83fd1ec9231e17080a9020a231a8b6c091012a18ea7ffc5f30ff2305460b8b0314e60d6c61e8fff13fe1f7435d89fb17f53ffe1ad8a71157a118426d82e11386356c8318bd11ffe2fec0dd86bb06061f7405780a9140a27f444f8d2f117224bc008916b844e088c14a82c69fff30f45398b0313f52ade55b8fff000d43d617083cb21e945a6591907b16ed459e668915b87fe27ea7ffc7f9182a305c1ad8fff106a288c4a688ad0fba1aac35a8c0522b62ca40c584d50d4a07848078b7d1d0a00ac7524fff94e62c0c208842716fa456c594818b06e6125c1fe8cf91eca15fc31e4ab7800e3ffc55b916722c21fe41708c15157a29c45808bab177e105c1e086bf0fba27fc4fe8d5b12b233a48238e4d06020ea41d38d3f106606c40a68099053e01bc61b889d1252422412551678ff230545d58bbf0d7e3c427ffc0071ffe2adc792516186b60d4c5d64f258ff20b8430a8c15157a2c045d5835b082e0f048b08b291e4a1f744ff89fd1412356c4ac8ce911660c041d483a71a7e20cc235811d029a0a7c89e4f25982a0d6c5d584170be61fe417086ab0d6a30146b784d50eb6167441980bd0196288c7928b7ca2c330548adc5a917a145464599080a1bb066c1254fff8ff23ffc41a8a231452250445688b3182e220c60a835b0fba0d6c840cc1521022eaa7ffc41717562ade4418c16800f001c7ff8b6916b6454486e916122b6221c5a984170ff22d6c41a8a211a3e2adc69951658d921f9a8b1c61d08d5151e1af8546a2c33ffc5b1515f8bbe0f44408515d85320a8c112515b8bee2d628acc275101d455e1638271079e203a8aac225044609b41635153a12a2d6a8a8cfff000e2d9c86e887916c5))))) (q (q (q (ReplayFast.packedGroup 6 0x234a837c8712061413643b8fd49feb05740674e958aa6054c61b4911814a0b94180489f87ae0d544a089c5060e0bfc05580a50fa20b8c33386690e4e1ca42568c4c8793221c88643a58d761f720f9c00b005900fe87d8007073207cc40083a5080e222c1e68427082222bc1e4889f128e00fc5bf489f879243ec003839903e620041d28407111622bc1e6842708222ddc01fc89f007e438a44fc3c903e643ec0038ff5113d0f2687d8007073207cc40083a5080e222c457842708220f244888b7f007e2caa488c3c921f6001c1cc81f310020e94203888b084e1044488904d158e16945b78e95163541361ad90fb000e0e644008407111622bc3fc85850dae462450a8a0f115a33a465986b520de062c31e863b027a17cc20688310e8a4132837c03b1b4a2c92488c3c921f6001c1cc81f310020e94203888b084e10444888ac720dd426e0c580fca0df101c5b88b1d1d2b0dcc0c5849b01fa0a1409c840c922343ec00383991002101c445858516e22c741b9818b093618f4142813d08190f2687d8007073207cc40083a5080e222c45783cd05c2034401d89110b52443c6808a1b079245d2488c91117a534562ff8d9a92230e640f98801074a101c7e090fb000e222c45780d100760d642c286d70a020f2450a88ad19661ad426a8bcc87930f3487d87f9000e3b5c40785c30e3634521d2c3a503e60f3420b8427082243ec00383c91fea24444a38e9492232e9444589109feb0f3420b8429084e1fe417083990b52443c53a8ac1160a2dfc5d68bfd127a340486e888b19d2286c2c28ed7101e3fd42e185e10bc61c6c3948633208a17cc84d43c9874a105c213841121f6001c8bb83c91d2b2eb444590d88793105c213841121f6001c1e485a5173a222c83743c986b607cc20b841107923f9458c8ba10b9e3b5c50a88ad19661ad45d380cb1ed627da1e4c35b03e60f3421484270856104487d87f905c2001c8c48a15141e250449d8ce921de32d41809187035e222c45786d70b0a19dc74a83c90ea204dc24b863b0be620c48c68373152a2b6488f8b72a31b2a24566911f163d462600390fb111622bc2c283cd0ff23b5c40785c30e3618f40c5803b1a2945de1d281f3079a105c87d87f905c2001c06885a9221e2c1c5d68d010076286c76b880f0b861c6c68a91758b4e2f028abc4bd0cf9438e5958b23128f0d6c4a350b38ede1a821d2c417173e43ec003888b03e60f3420b842708220e9444f89112166251c86c489f83e60f341ac889ea1bb0d641e687f905c2250c49e8d011a5e255c50d8a091dae203c29690e314ea2c145e08bfd006a06ec73086bd0e52088c1139157125a24bc4908c55023643741d550e3879a251c8668bb8913f2f4c4a38bca874b43ec003888b084e10441d2889ea1b32dfc8ba8b2aa19b1afc65950b3867a0d6c24b818b165541be5b791751635227e8bb8b70874b296c00390fb111622bc068803b03e60f343fc83a51a02286c76b880f0b861c6c68a889e9be715f43194db98afa37ca68ac88b115e161436b85010c7a1f2c3e086770ad6060c16782d5001607621d2c00721f60d640f983cd05c232d48778301035e02941d2889f9f822f4a1d2c88b115e10ac20887f90b0a1b5c5748aa50cee1c6c39787510792203c5e781890b8628545078bc70c76241c49d8ce90be619342dd88310aa241ba0f9d0fb000e07cc1d28885084e34521d2c417084e4334442841705c235a41d28fe5174e41043f08359015e1b543708ba5173a06ec2598523860633bc88e43a5910a35a44578417084e1fe41708cd314962a545248ad916f240a48718b7b0c8e1d748288dff120e17fc49e89b113b62a2c6e19047217631542e6850b21660e942df439b8bfe20c20f9c417084e104487d87f905c2001c1cd81f314ee2c1c60d8bad10fe148c1df8cf90bce160c3a386330c7a17cc245818b0f8e2cac3ad8db9221d148e5bf887f22ea2cac0578359160e29dc8148c0f0a462ff40dd90d883e7105c2138411073207cc2d4889f16162e045d78b2d111600fe0c5837309360a14206813d027218f407e8585007d227e1ad83bf0b52251c20b8427113e21fc4578ba514ce2c8c1fe918903163d9470fc5830c79227e43f88af05c20d6c1df85a9082e109c3fc83990e82459c2f3813d2312101413f828920d22e9c35a87dd13fe227c5d487170e26159c70f518999f2006400d8a4b147e45a60c5837301f9459e3a08d8790fe207a61ec48b0c7907ce1ad8417084e10440f989470b5230f48c64911974a2ddc8ba8b22913f356c56f82ff0c8e06bc8348ba683e7105c213841103e616a48c643c99116227c3a841f38ff2109c2148417079207cc6c3489f831246220f9c35b05c219440dd86bb0fba27fc50289fd1386356c6978cd506064604054889f15be244449786450c7e07ca845c5a91645361e20b8427082216a461ec52322d22e92291c87f1b0d0e6e5e9841721f6001c1ad85230be62f545758a5b173e30f46c2839b128e27ec5e5503f8b0618ca1cdcbd506b60efc1e583c90736422c5e586bb0fba27fc4ec887f082e2e7c52d8aeb14b22a94574882f0ff240a45e38bcf0bfe40fc822508b90fe105c5cf8a5b15d60d6c20887f922ce2f3c4138f6505aa126431787cb0d561b043ee908b1799148e5748522a2b727fc3ee452386b6105c20890fb0ff2) (ReplayFast.packedGroup 6 0x39b44f0867b0e5e0032113c01f003a1aac33c40a1801226a401b804b94ce42fc8b640378732002405089f307d647bc9138961001227cc0dd86bb068a0b7c23087dd13fe28144e18d5b1a5e0c0c17f812307c6012c1378277044e31e47c58eed0c8627849148a630b5625fc45b8011015e00da914c00911063e9c0065227a44e47be426885514c629cc52d85a9147e062c8f75227801206ec35d834505be28cc00787dd13fe356c181922718f21914321889b01523e1a913c00913e61c6c5398fe191022082050c1bb0d760d1416f83991472003c3f6884f196627fc4fe8a091386347c6ad8ce91886438c18182ff07be488c45e88ed244a3f84052810701414896217832502a220d2911c7271f1614a440651e78132041a7f0ca7300123f8453191db8b423e1a7f0ca3f0316222c8f7920e9bd700246f58fe123b62a8a050c2df1466003c56f90dd0c86226c05f80a50141476e8ed8a570012479c2d889b2a43f10bc0608324a3b700248ed800ca3cf0e2490f51db80121b948ed838923ce26ca90cc01f003247927f0cdeb239a29fc525801f0032002400e91d505ae4864531888b1fc226fc372858504723e0c27e82b70d3a084290cd1d5001216ac2d789bf147e1b9490c51e7803e00642d791e69fc3007c00e8fe114ce47de36c86789fc3213c3f6834505be002435c8cb313fe28144fe8d1f18de33a4408880d21c60f7c38d87270e3a27848fb87c30d9a407c4d74deb801227cc6f59221136538ce2fb87f7106a16f420880ff076d37ae0048389001a26dc1f580190012007416b91db1bd608d43668437042137ae4408dea936f38cc4db8fe0a3df007c00d8019001216948f780f49fc33f8451f800913da27cc90785a114c6062c441801b003203d4006801f0032002490b91ef937e16148f784faa43b007c00c86ab23ca384290cc38923b5484e05e80f4a41f00247c34fe194b600242d489ec936f002471989f3239a29fc52589b714c63f84862c5a31f0d3f860048e3313e621f486249b7949e1fe421382e7001248644db8a5b242621f490689b31fc22b7c4a5832303c21f942d3838b137e26a465c81e9135d3f8652d8009241a26cc43e920f13c23f84533863f14d640e490ac5a714ad483e320864714ce416c535520d871a487a719ca4f239a292c9068e33148e48549078a76a42b292c8e68e33148e29fc90a884f1002007c00d8009003a48744fe87dd0d560c4c1be89a90cf21aec533521d8ff233a47db85f300aa006c02c801d0be20c4c18a921d090e18da719ca7f0ff2109c1738a391466002400783cd2426488c4f6884f1c660c0449e894119d2310c4ab8a15192a3edc69f83251f7e0ea480c8ed7101e0544464852d023622f2719c3cd0ff2109c1738a391466489476b8e33142a283c4a68ce912ae0c9469f83a9012e035c0a49026a44b00242c78f86a4470024006921305ce34741e68009237a3e1a90fc01b0032426a909c01b00320cf41a1909b147d48368e68a7f149e1fe452584270012298c428920d136e2a044ca520d8036002400e920f062627b41bf85af1365473690f91cd241911ce18984730629144e2508512a41b0024909920d1089487e906921f108548862d48a5a92cb229c4b283e0a43b006c00e831309120c52906c009241a1114308921ca43f0024909520f803600749074ed99db20c5290ec847242721d4006520da41a00243bf800c98e707a49098c72a4370fac1da5219803600741fd8314a42f169452d5215867a0d149085213867a0d04908ce21148d483e1c08312a41b020c004877d0019482e1f283b4a413191c4555207855a0b6a902c7f908563ea2901c46f023e11a2900c869108547fe0fe82cb057547f64418822a3f707ec21e8338a3f310b47df8832a3ef28e4004800f0eb61dbc4198831135e10b474a86ad1afd47d612c8712a3e705ac05e801b0032036407a8a3ea3e310741914ef38ff23bca8f5c6bb23d547be2cd863aa3db1fb478051eb8376190486b51e98316126a8edc019003a476a8f3ca6323cb16142814c798d7606ec63c87dca3c705841dc51e18c1631f2079c01b003206040b180f2a3bf183404151dda3ae210a8edc2d7047d4766397867aa3af1dfc3be8082a3ab002400651c380aa006c00c91c2a3a7190c322889a8a4706ec29151d1871e1f928e7c00923893d267a48f8aa39b184430784430105472e00d8019220547263f0800d237b1b548de8a66a38f22246ae51c5910a00328e1c0fd01f2055c0c851c1a36a26fa8dfc7ef13c236ec00651bd80121b2437186e1135e26a48788a56a37702c48dcc4b5095e31328dbc009236b1b8400651b380120f0c00651b182b606428d7c72907b22052776c1bd1dd946b639d873900c146ae02e805b0ead46a63708502a34f100420180609957208440f8401080632aa6e6c821103e19dc09e8dcca34b168c5eb51a3851204bc20751a182620eea8cfc1bb169946761db827f0779466e14d819b049146661db83bb05623f6a8cbc1d50ced46561eb835303764642793c41d05be3c9c645519387b605c42385191938a2504333918d8fa20bfa8c4c15b031945de22583b4985f30bc3ff8b8ca23f12cc886d1830cc931ae579800b18d543be32282e3120d312e0da8c4aa1c70f74394880ea1bb19141718adea1b30dbc1994e958052315474a48d386fe)) (q (ReplayFast.packedGroup 6 0x11a202cc85f0bb23b5a025c037136e28fc0258059019201f45298a4b00aa006c00c800901ea05ac8d8815902aa03cc53f8847109621347338e511da6265a733c059136e28fc0648019003603d40ac8055006e012c8d880f314fe211c426884b14b6298c00489950b8a055403e896f1a3e3b4c5278ed713e621947334ed380ae00248e683bc81e700dc4db8a3f009601640648a5b14c6002400c801b01ea26542e2816b027e292c16f8a53067e28cc0078859083a1fdc2fb8ce1144628845148941129a241c4af88b321720c94191819f0b7616f472884a5013a40b4083405980b229fc00480f30fee2652747c6cd0d4103ce004803714a6292c02c8a7f083a012c531885900aa06444db8a3f05be0cfc00d801901ea02f4192894d144620d42fb899480b326dc51f8037009601540c880f300b1399e2d089ec9c2309641de40f3803600642cb80f480b303cc02c4e0f8aa61a32079c04b14c600248d980f2864347cc2354059806e012c02a819105e6015c00489f3081e383c01b804b14c626dc51f801b003200248e180f5017a0164079d1db13d9016601b8a5307ae012c531885f136e28fc5258009071e296c4d485d900b246fc3cd405985be0cfc50a8a1b1282253445982ff1cce0c82025ca4b05be00dc529833f0012012c4f983d700b2213442e8a7714e648cc52d405980ae015417980370096103c02c8a7f0c0e26dc51f8deb01e6383e01b8a531496015c00484110826265c1da9229109537ae00d80190302032407a40f38012012c4f980f314771fc44ca439390e60032079ca4b05be00dc529833f0012012c4f983d7136e28fc07980bd064a3cb44a58d5b230e296a079c3d70036006400480f502d6296c4ca846b0b9e25bc68f8f0080b300dc5298009009627cc1eb89b7147e292c16f833f147228cc00d8019083a1fb44298059064a02f407a816b08d625c44b6894119d20c044198d3f244a025c813405990a61fb41eb8a391466003c4a5894d1a3e356c4b88a23191647b417f922b08d620d44198d3f04ea14b40908299028e315a025c9b7147e002452582df006e294c19f801b003203cc53f841d009617cc4ca87f700b221343158ce11dca03d202cc0f314fe00244ca87f7136e28fc01b8a531496107416f833f00b2215c53b8a730fca0e3c6b48393135226bc041c7d303d240d202cc0f314fe002402589950fee17cc01b8a53149610744db8a3f05be0cfc00d801919c2288c514894d11660c9405e80f502d61894867846a809700248f78a4b05be03cc53f803714a60cfc20e8083017a0c944a88a09129628ec4db8a3f001201642cc89950fee2b7c1c9804b0c7e190453589e10d3e1aa43558deb0fba29dc3f2838f1a1e03ac104863b010216226f5c7310d9a082415787128727002442b8a7714e61f846b486d52431020e51d80f314fe26dc51f8a5b0012292c16f803714a60cfc02a801b003203d407c859d0302043c26283930106117426b855d09a226bc6f5885714ee29cc3f091bd077e0f049134deb94ae00dc5298a4b083a26dc51f833f00ae00246f589a905b238440f48ed30eba29cc74789e09bd700241c7921713d90e4e0798a7f001226543fb803714a6292c20e82df067e0bcc00f801d052237ac4f6839310ae084c91a87dd0d5647947075235947228cc4ff89fd15be33a462188331a7e0c8c9128687119a067c48981f09bd70204004800d1aa635a426c4a3b806e294c52580f314fe10744db8a3f14b60b7c19f8055003600643ad923501ea03e42ce8a3b02d60604087856b01060acc6f583bd144628a45278941129a22cc1e08f451ca20c8c2338857042a29dc1c78a42a46b1d6c01b8a53149603cc53f841d136e28fc00482df067e02f40648325129a288c91a80830ac218ec07587e5132a27b43fb8857106548d601b80f3136e28fc06490c514960b7c53f8a53067e107405e8325129a288c3ad8a5b056637ae02a8009132a043c3fb83bd1066293c42b83c11bd629da862c2b908b903ce4db8a3f0c0e21a44218847057203cc51d80eb0192431431d4a3b9476006c00c80f50b3a060464740f3936e28fc00480f323ae0032800c03714a6292c02a80090822104c4238845132e182c3069000a46746f43f052318b8618da917c3d7083a0b7c19f8a23145248b64a0894d11660bfc191821524570f5c4298468a1ff06dc87f50b987aa42e2728c33f08263942914c2b301061e1c12f5227876e265a8f2c0090d7229cc4df801f00321b948f2521994ce18fc4d752158da21f9a906c8351a7e180a4dbc009136e48844f651ef90fe0032862c561010526de00489b7218a298a551c00915454006800808305660ef28e6c25f0ee200328e4c16b0c6d47163718390a2db1f943f086dd072126de52d82f3001226dc4f991c522d926de068803710f626da8dbc0090b4e26fc53986e1243145b601b8a5307ae292c16f833f1bd700248e449b78fca1f841c886e7242900de0048f87006e29dc0048deb137e26dc4d985a3217f298c8db9219001937ae2cf85a714c6483451f49b7871a002400683e3910e1b843f540a18a96203a01bc9b70036007401b8a4707ca0c5201bc9b71496473453f80091bd626a401b8a6701420f8c4f949618ec623221f1c01f001200741f18a6b0cf21b0400643e3868a089c6598a0518de007c004801d03d2) (q (ReplayFast.packedGroup 6 0x133c191875b1ba926ce567800b13653fc616f833f064532ae3ff8ade801300246554f938012469a0f9c00903e534ae0048d2a9ef300248d64c59801231626e6c0091b993d9e00490d49ecb00247f94f478012401a03cc00900f13b960048ff080ef002403b402d801200b203dc00900f500be004802e806300240184a9f80122a7a49fc009127d2a9e0048aa68ea300243a84e1b80123d926f5c0091ef1274e00489d29b0b00247a34cf98012386a64fc0091b0927ee00489fa98bb002467c4c518012327a030c00900c1312e0048c50988300246204a7780123172535c13d02620ee2533c5330a31298e13e825c94b704c40874a53868a0b7c7b387dc948f0c4418a838503b506e600481b8948721a440f481587ae205251fc4b5095e312a4f6c76f0d451fa60f390d10d1d06e64419028836706e40d98c4c806f0dc421a8f72803f06d41718302803b0dc419c401b819a0cd2007c3791f250026007884d006e002400d8a3f236e27b48e583731bd5006e0048a5b0b4e16a42d189bf217e29da00cc4412099003e01b8009001e291c00c836f06da40d44f64019a422003e007801914ee0cf40048ee514b626cc91391c106b20d544df8a63148627dc44487e880330cf401b801b00320d748818a3e801f00dc00f801b0032002490791b713da16942d485a1137e28fc53180cb01ea003c53584d50b3a18a427d400f803a299c00491b713da483c2d48a3f006e472c1bb89a90d7606ec00c85a114c63a9452987dd13fe270c0078591223946de90791c1236e298a8e0c0370b4628fc1bd8ee4a36f483c00491b7239e1fac8e09227806e169c8e58a3ea36f483c01b800906f646dc4d952218dc632fa8a3d147196948763c291f4a4331e04422521790ce21128fbc15d021d47ce3cf86389af31b346bc51ef89aa13fa8f2c87b0fc10f4e1e981bd060d477e16181b9043d003e00e8a670376270c6ad8db3223a0c1c181827707aa003a8eec411108d476e0b880ad11a928e61708a0294670f6c2ea8810801f00745338a39001e14ac2578a33117947663008834a3af0f7c0558306a3ab060c24d51cd8dca00328e1c75d1e3d46fe15e87c4895b12b43218668946728cc00782e505c6226a8dec1e11ea946ce2628f54a30f15f43e050cf8842315a83ac867108d3b968e58036828f05140a3883498e70aac16e4a7390961e8c4234a5786e6012e0658d7a803b002477289ed009600744f9885d18e627da00ec0091dca27b400f801d14e61d0433e86d7242e295a800c2b50415012e0258a771dcb007c00e907514e53b664078ed39a3e25ba551c37314df062c2494a3b83c20cea025c00900960032113c7f3101d012e6398a53001228ec4d48aa3044e007c00d801d0cf6012c38d874114de27cc3f787dd13fe347c4078c3b077e0c545234e218fde2042525c875149531ce01b8a5b0b5228fc1b991ca95470cf41ad921094ff060c31a4a4b8882211251dc01f003a47dc8ea429585420a521c9c19d032a0bfa14ac29508d1015e1758ade80ab025c626404b803e00748ec40378096291c01b8a531496002402a82e7132e0e4c4f9805710a6213442f8a7314fe298c7b191bd1086211c22791d6932b164c2d480b280af00240258a47149601541738997072627cc02b8a5b0b9e26521c9c01b003a0c861f8831480af00247c380550f9e012c523801b003a0e4c76c8a631c42012c523803714a6292c00d801d142a286c4a688ad1166433c53b8057062a3b4c1df832106510e4e0048e210096291c00d801d0726285445690cf14ee31cc189439380aa1f3c0258a470036007476c40558096291c01b8a531496006c004801d00aa104c4cb839314c60c541f889f310be2a8c51d83930096291c0048a4b006e294c02a8413132e006c00e831507e2296c4f98a6310be0c4c7108a15115a433c53b8c73870e168c4d94a3b877e002451d8810872700dc5298a4b00aa107453f800907260154525803714a6107453f84111fa9293e3f789f080af292c01b8a53083a29fc437900080ab38840258a47006e294c525805700aa006c004801d1dca21341898315236629dc1c289a9149e27cc205885f10a6298c5398a7f1ad2461c90e8f63135e299c31f8c730eb632348dec60b23bd293e004800d236629dc0258a47003600747108ee5062a0fc4527800906260e144d4884d149635a48c389af14ce07a431f832312960f0c53f87f915bd46ce7108ee5109a00dc6f5ca5310c2215c5318a7f14e6296c2d48a3f1bd6181c8ee4e218096291c19e8e209dcb012c523803714a6006c004801d1dca252c4a7894d12a2270c4cf8c6f12e228248678a7706260c541c28387077e26a44d9846b08d20b04161816d02ea05c45398a631da6221490e8d69135e461c533863f1f0e28e4519800f0d221a3c2aa8c3718aa12d4332852d01b6164a8c3c01f003a41d636a8678a06b41d44d94ee580123b944b888ad206a27b4867c04b148e006c004801d0626488451f838313521f7435d822714cd41d62d48f86a06b292c19181e10096291c00d8009003a0c4c1c28387135226cc0f48a6b1972295c2d38a5aa05b173c3f888109e5b21e46b44ee594960c940258a47006e294c00d801d062a0efc1904ed38096291c525801b001200741898385135207a45358cc114e5399e1e99074936f0f4c17f80f384da) (ReplayFast.packedGroup 6 0x203a94ec38f0fcd4a4620e8ff09dc309cc137821e9a0b0784682409390e21f82029c053161e3c2c7708f0b16064a4404986e115ce498e027926315e54a469488f0aa53706a40ed5299916e004411252978196360a94ac25b0e254a4e0fb83329ceb104c73a529180a62c3c1e18b02a51f11ac23882970589384e3b88875012b10ec422409380a62c3c328809501261f243b88e12a51b013c2d18af29b2321ac6c85271834e361292fc2df064d3b163bb8dee9d631da464a82a11d15014e5758053160e013c9384e6f864e355c111405380a62baa662ccd32062033a657c8871aa5014e0298afb195e39cc5734caf809e167c5794053960601d4039807100a62b8c6578b0b198a44ac43e8e6f1d6218fc41480930122497c24d849d1d8a0efc1f5845f0fc60c6400786e115a62b9c75383591d81497e19e837507162b6c569925f05be1ac47a08e8a995f3ac40298ae3009e2bcc039807100ea17645818887251a0cf41c0837507160e348958adb15a62b3c16f81bb24be1ac44f78caf1d154a363f6804f15e6214404980910936127420883bf1e433b2c4194eb180a62b8c0278af3012a024c3ad8b03110e3ac43e44f178bb23ce2029c0531d073a0c7854f0f84e209dc2384f0b960e3bfe0278f2115e53bc613782c49d330db41874e8b8c7e1a3a741c3191d82013c57985a315d5393e1b7916495ff1c743208e610cce0efc0d7830e946f069c0ed408586c20e92029c04f15e6216456d805315a60d1c51b8a8315f6021458383a513fa33a47274a83868e107431f86b103d21a3c4ea8c6f12a2289478b91f0810b02147968b02946f021456d805315a60d1c0278af310b21d6c51b8a23115a0e945838a831de22bea541cb0310f23c3a51bcadb00e601c40278af300ea3a62042cadb00a62b4c1a3841d009e2bcc42c846110520254049807300e201d458587ed1dfe3c2c38e8b0315fe3a0c3e287c70d56224436487df0dc22bec573863f03d23a2c3b38769010a288c74c4085883a2a0c048808f010a28dc4a68ea923e20ca434882e905d602f426380fb11422b3c06088cc9d171b247458afa9e1701c40398075009e2bcc7858ada9dff2c2c56d871b009e2bcc038807300ea3bfa741c75b0ede20cc57d8a230c7e1ac40f489d080a72b6c0278af3012a024c039807100ea2c0c029875b1d062c1c37187c90f8a21e438d8f0b96163bfe5778ef590b217246f28dbd1e713a7611f823d1d37069c0ee4e8380e201cc03a804f15e62b6c42c8b0300a61d6c1a58e8313fa33a474ccaef1bcb21642fb8de49d071f7435686b915f643a4573405395b6013c5798859012a023c0298b070696393c51188ad0fba1aac7854e4f95b610740398071009e2bcc42c807510661fdc5774ad79c9e06b2029cb0315b610740278af310b2014c56b8f1f10662bfc3f68b0b10f2390e398881e95af2c0c3718adb083a288c7218cf115ad390e7218aea9cef1b8c6784e43929a2504049808f067e0b7c7f881e1047208f40d7838f13de2b3a027c04f15d53906090846a915f0f5c16f8300809f013c5718e41115d36961ed80518bc62042027ce43161e3bfc5838e831616214c23087ed1d3a0254048808f00e601c4028804f00ea014c31a8aef0be6173c74d8da519c220d456d80cb06da03d42078f771ced36967418b0b1d3a390c58787ed10a63bfc5838091012a014c31a807100e601d457785cf1d363a645118a21115a347c6d287dd1c7a2bec35a8ef49d3717cc04a8091011e03f407d80a31d36166c56d85a519c22b9c51184fb134212a42c9528b8122023c0279289817603f26d2ce43161e3a0c5858853012a023c74c85a50fba2b9c3558da4a50f0d2c19452138146484a942c5bb101a141438d8710a5071b0c3f15281817a34d293fc0af060d49f61b88f72a4f7073c18a52798ed2325274ece9d160e3bfe77f88aea4ef1fcc1e3880ea4eb02e418a4c2d8d8e30b2939cceb1e3d3a0e74188aea4e31684579526f91023642936c27108d149ae0b6846aa4d31c7433352679da611aa745ce8b24cb3aac41952638b3e2baa930c3411405497e049808f03c207a4569838b0dc608f2762c2df05c23b1456d525d9efe0822721ce43115d496e21a9259025a30fa92cc3690621495e16b87c2a4ab0fc41da525396d62e6c7948b92a1630cdc800833494f7104c1738a7b21620e9a928c25b0e2d4926189830f02724922927c30f249b0fb41f78060a4970c4c18786770cf204e42a09249851a0182923c6d119e149161c283870075490e2de9241926e289a91fc543027a018291ec12b021d48ee2c286cb09aa232c91d923d098210242a0923f24824704304863502ae1672920c7790c0a15ba91fc77b0d4f1a9c15487c4a47b48ec36585851942232a91dcadb0d9613542c28501227e3874352877b238218242ce80c9007607e40155239a46e17a470d8c9f07e62082817c5c10b76052c08d902ea46f208c40f83f5193d48d66208403104548ce4e28941231a19a2914c6cd244f07f43504e658e4e3992908c611241f111442351cf8f1a472e2218844a3832b6c00589f4a36f22048d6c2d70f95469e4198d3f028e0a6461b5103a1aa2ebc42b8c1ea1ab213c42e8bb0a17f1614445863c8cdb005c00a866ca06b28f456688c4a053015c17488a0a00f01344f2872a9fe719648c64dd5884e)))) (q (q (ReplayFast.packedGroup 6 0x13c5534751809e1d427b4c04f1ed1386e0278e1a9bd7013c6f549d3809e274a67cc04f19f1327e0278c9e93f7013c4fd4c5d809e3172628c04f18a100ee027803a807b013c01e4c8f809e323a030c04f00c1312e0278c4a9883013c6204a77809e29da9aac27712c9296e1dd83b502be296a623c6b503d2311c3ee53538d961de426986a2a6a318fc3568664a69f0c4c0e3802ca4d31904934534d877a4d2e097810ea6930ddc83c534790e63f5288ac04f22294d1602786110c1e44529a1c84521120cea9a0c04f03aa465c33c854124914cfe60c841d17554cf63e88326a6772dd40f48beaa67318dc31d853b0b1113be3038fd510860ae422a92b902b21674277863aa66f013c3038fd51086113c6479335819e1672999c8851aa54936027924c9da73b4c93b5331816e0dfc188532f91b623fa996c5d91e794cae0278c410e2547ce3ce91f2a653214478b5117809e445a993c04f1f261d047bd50fb809e0cdc35290fb0d41357e60a885b17dd326642e8baa8fd311341da82b31095118e0b38c9884df3d2c88e414f868207a4358863f037619a44e089cb195a310c48f8d011d161a4419183270fd2087c17f83030aaa053c1378463024623246af5325856e0822814c7cf20514c8e7558e8aa6434c7c60f87f117cd4c7e3f687f717c94c7660b87ed18314c6e3fb8be084bb1c5c38882b304b948d60279235103d4c665d48857181d440e8818c1aa62f2e1442b8b96a62b013c3a08f7b1b994c4e0f486b70d2111ee1c5847aa623158c28c530f8da21a82986c6d319954c2e0e48ffaa61318dc3da8634a60f1b0435053058b9e3ce2981c6ad16bd4c063ae8b60a1271b9484952ff86a22d3a97ec88b24ad4bee4878908a5f30b9c65552f783d207ac0df52f5831618ea979c9211179479e2df85bb029a479a978c60b25df1df442152ed8dca1f2a975c2d509394ba602787c30f820b542c18e1b18ba209a897c55b225d4b9e51084ce8657109c173832aa5cb16243194ec98fda3b22971c7ed1e7236f467052e184f60b6296fc04f0c5206244e987c6a5bb07ec71352db813e041a96ccef31b7a49da96bc1f904754b566748ef2a5a7081c35052d1884e4b3e56f92cd944220e2763c7ef1d8e3cf2965c56900e54b2693b92c79b7a147a962c75d15054b0e674893b106a20c42dd82a50aa238e2960c04f0b0a0f8c319838d071600ec65091a8a57f2d441738b4e9cc70cfc73152bd9c02203255dcabb16654aee19f835316654ae60b18454a56f0d242098f3683e7013c0f952b597d64ace2d18b24a563168c59452af8d622d1a956cd271792173c5ec52a797de4a7e5e8928d8b3e2efa945c55b0a62162a931c379077a06ac105522988a2457a8fdc60f23db1e1c421515f8f122112896c2b90f254496027800b13e5441e27f85010a72130287dc163191d437e01c823ea12700e411e5089856e014e0278052a10b013c308800b238200bc80cc02d067537561738dd4807f0bcc01f42178426085a7ecc82920312a064288a80811b0bcc0464f0b8d863c2a776c6f31fb11e463908eec8f1f013c09680608bdf1e3c04087908bd717ac02e85eea0531f44814403f842600fa10bc829042d41463fc9124836700540d94a3f802a28fa80cc2f321f53ede3f9901895031fcc540408d905202327b8c7f520a13dbe013908498f30d6c63c454790b2151a79bc85f22593c2e89f8c9c9e0729a48494eff8ff23dba28fc7f90a3d399e1a98e669d071fcc8af45cb8ffe172a73dc7fb211137d63238e7a9adb1fcc94f4a0b8d62282a68ac77b24512c3e3fb8d149617214c8f64b078ff23eda57bc7f91ee12bce3c086a895d70dc48fd4ae784d6441a571c2af21bd2b6e2b184d894c706a453149af809e002c4d749f7809e002c4fb4ad39bea2b3e027800b153d023e0b2833a80eb2d240ff8c0680e7013c6b64053801600ba027d26315ce014c57b8f03009d01c60ec867a809f3c2c5858ae300ea01cc0388acf2256014c57b804f15e6023c1eb871b0cee19d457581af095217649468e8315b60cfc16f8e73127a251462188b10b422c1c2c980a315a52b8e77f8b0715d62b8c0278af3161e0e3479b4b0f9dfe2c1c0298af724c62c3a793c2e7064d3bee1b4844106653b06213900e96172c2c0298efa959f498c573805315ee013c5798eff160e2bac2d18acf1d7b0e1c7d24e93839e361273cc3d71ce70cfc75e4d3185fe0c1c17280b499f7112c1994b0381960db419b4991806a34c44f7430b8daa333a047caeb009e2bcc67d805315ee023c18581cf13212bee36a8d1686172bac0278af316060c2c57d831286172bac0298af7009e2bcc185859f161f3e945734b0395d6013c579830f15f70e1c79b408f80e601c403a912b011e0cf45818ae306aa2bea581cf0b067a01d40398071225639e456d834315f74a2c567408f9dfe2c1c03a807300e244ac575804f15e617642d18acf2516023c1c68a15254e2b8a048c8511e71023e4a08eff160e01d403980712256014c57b8091011e2b3c76082df25160e3457183d70602028c07a80bd1e4e2c3c7498d1716052b4e567804f15e60244047859f01ea03f45738ec1017a0e3c739832715a607a457d40a18fe60f3405052ab815e0d0c18052a9870e1f9a953c85f10294a9620e80d319c14a8e2fd8d9aa5430f5c766529f879a) (ReplayFast.packedGroup 6 0xcfc5d64c23984630aaa5acc19182a52ce42a8beea963221c66954af91021f1aa56c9390fa552ae7f68b990ffa3042a54cfcb101d529e2cf8bf49fbf2f542d08bf289eb3f7c60f44c389ea14e426154a59796528e2d08be889d7017402f840a897f13ac25f54a1974a0f5c5ae549f98022da45c18b4d18162ec47f182df06820f5c501549d982a305c4278c188a8f41942a3549b8b5a2cb2a4cc2b5292f09540d65495889a113c0055493a89a305aa48cfcb182d523e9c487dca91b513c60b548b96822fdc5fc8b7723863aac7945489980a470c606545fa892517aa43cb4d010a2ec2a42c1630b39520e56587f9173152065c4947f8b522c5aa3ec2b905621c4aa3dcb890b422e32a2fd45f183d51e644587c6a8ef114c228800aa8eb3c9460b944f000e2e52a39c0071731518ea2d8c1d28c6307aa38c8870fc93c3660f8c111e1a30226cec2e11b3951aea358bd0a8df03e407d8133017551b6323868ea8d72e545d58b6317de358c5945469979e191c5e6533ba6762cfaa33c3f728cb0da4187546390b62fd2a30d4510cd23bb45b081bb1689517e3f687f51821516ea2f945b1835517e427885517e5440e86a9102a2134424607545d97f21d745fb545b90a22fc2a2cc385061d515e5ff8ac5161230245a58b8116ce053e16f814ea8ab30646028f0d1819514e3fa8f0ca8a33d345fc864717ed513e60c885117dd513660c944b90a62eaaa24c7ed0fde304aa23cc0d168e2fec60a8b630c8231e2a22c5d917dd510e187831528830e0c05c543f982a50f62d08beea8770d5c16f8c46a8732e7ca1bc5a9163150d66af8c16a86730ec4068b9f286317645d1542f8fde3032a16c539097950ae0b1815d077950a660485cf17b9509e02e805f081945ce0dd83530445339e44592f4884b1ab47458ce70fb9108e2118425186d27ee441917313f550960f387610d1d508e304860513cf002c4f34e1f9116387aa10c2cb283f10f424d541d85ae1b3411e541b8f8e1f04153827b0db20b6286ad0d5175a214c60e541980c20fdc9d052d7838e4b5aa0bc6d9268150563c0884aa7e707e49f954138d8e50460e48c9ca81f03240f9540b8d8e1a8281dc10120754eee26a93baa8130ad410453d18c22183c02950858c0e3c522cdd3d10c1e502441f883b210a081c19d90190b363fe2a04d3d10c1e1844a04884508a22b3aa04d3d10c221e34a0453d1a8164f4442593f9281b3dac017833aa7a31144229883d27a201ec567540b908e210c228845328131ddc9e8800ca80f0f346b6912307515016065859d1faa210c2298c8ea807032c1b98338a42f1dfc90b540183f60cea9ffc1fb06714ff61658234a7f7031c19c4e8f8eee3a3a9fcc0cd27714fde2d485a516354fd61eb846aa7e71b1c35253f18d521de43bd800aa7df033421f833aa7bf135c21f843d27bd4fb621a83b6a7d743ec93e53e985561f1a9f3c7c70e36391a9f2c56d02ce0ae400553e3887e01cc1b4843d03e60cda9f0c4d727bf002c01853dd8f0a1e0c0f953db8f921f0414382d8a7b3243446053d7819a114c7b58076a7ab1ddc43a8848a7a70dac7b953d1840a002c3c58aaea79f04d40c653cd86d64e729e5c00b00194f2642e8c08a6ff0fe40c74f37878e3cdc9bf896ea7471dfc9d153c7807614029e2c78710954f0e09a813d0b1218d29e0cd850172016c0ed53bf9a3e37a2569c6a1040e2b4a9dec28305b54eee36986a2a7731e2c3c681f2a76f2b1c07d53b58896212a9d9c775226b0b343e2429b832a0a6c1339134a7630e240c580f6a75f0aa416d53ad8a8621f49d68499026e018414083b4a75b150c1438061275704c41db49618eca25829d4c3731af54e9e42a808ca74b3d8c42293a38efa07ca9cfc81d273d4e8605b8310a73f0c4405b8c9ea73b07fc19b539b9606032c83c8e232733376c03953978b9e16fa1fbc3f907ee018297dc1e103d22c0c5bb429587ae0a5423482ff136e085489ac1f125f6070202ac8530fda1074343864900a909c61eb88530fda25c450a8a23245611ac6458f0104e2469c0909134a72b1c6452f8ae2a72716845e6539186f60de401d538f90d23f529c6c6e727170de43f35389a7122c641a58b14a7130d8c1a88b6ca70f2c9c1b18ba8a31318f48c48632a70b1ff43fd8b8aa7071b8468b405587ae0cfc16f8833144628845148941129a347c4598323064a3c0461d89b706020e4c092852d00a94e060e486789e1b1d747868e6ca6ff347c672537d877e4dee0e3830ea6f3208c40f87471f254dde542863f1a594dd62be8a0084af095c0055373908621140b3860b0886002a9b8c78d10894dbe10281f70ddd4db631a87bb0c6d4dae1dd936982be043a9b3c3b526cb0eec227810e87cf0fa41f38060a6c70fd41f98060a6c3142c62b523990fe48e2648c6411cc21c74648535f8f16212c2b486a8a6bb10d41994e39906634fc71c526d84ee49b2079c27301e54d6e1a382e903c647c2672cab319c94d669ac8b410d6a2fda9acc6ad0d762d0a9abcbff0d762d2a91fcbf10b8a2f8a027c04f247d49160279244a493013c924524f809e493a91cc04f247148de0279236a497013c92541b9809e06e2004c04f00113e4e0278f929a57013c6954f79809e3de262cc04f18b137360278dcc9ecb013c7b24f47809e3d1a772c04f1dc9002e027800a954f)) (q (ReplayFast.packedGroup 6 0x2e72b2ecb891de62e7aacad59516a1398e17394c71cc6052404e8c6cab0f561c5ca565b93ba2892b2cc89915bd595e3378739249159565be834f168d594e5aa834516dd59465ab834516e1593e2d28b38ac9b0f3417083a6ac970d6c1b28b12ac930344061564782e2315ab22cbc50b4a2f5a98ed31d2bd9590ea8d8832abd757ac60e56418efa1f1ab1fc5770f8d58f65188712ac771124223800aac7307a479482df18e247c26dfcdbf106558de319848d0c6958d61bf9418ac671dd48fa5631a8fa3eb2afcc4372bf158be1ee8810ac5b232449682c6ac571b5c7e45629876e0eec158825e93230d0416f81e91321589e3928c56ac4b2bf455c8a6d04e23042a1dcc091696306c5d78b8128762d9ab11c289081d58865d683d716c9587e0ab93389fcb3f9486d561d8b4a2f0ab0dc7a50c7558663178498ac2f2cec0f48b70ac2b304c5b08b0b1751584e38e8ba4a8ab2d1c6028b7d03d25152b08cb47182e2fec5ca8b63165206ec1ac9146ac1f2e1c59c8bbb16de36845ce560da87a2f42b05cc1517de21845d556098b3e2f02b03cbbb0b4a2f32b02d1951429580e12783bcac0315b43ca55ff97aa43845f955fd8b3e2fbaafdc3b5054e1252afcc2cf093157dea748c1f17ea217c5d855f597722f2c2d38b22abc320c43ae95e0abe70b5c1b88492abd30d3c5b84fc9abd23f245d9551faa3e2e3aa93d527106157c6af88c1d175a21645f855f1abe2215c42a8ba2abe32fd44308bb0abdf2d5c0dd8b3aabdb56f441a55eb96fe10745d655e98b4216945db55e78b3e2fc2af2c5a516dd30a6614834b069e2cdaaf1c55f0ada1f1aaf0cba919c22deaaefc86d1ec53c36a2f8f0cabbb21b43b88844abb70b643e355d996861d745a255d7aa3620c2a91c77f10ea548aaeacbd72ba716a459755d196f610745d455cf8ad215b435455cd849e06b2ae5cb0d159230045a68b69029e2e0aa92d525169557265d3841d16f1571e12d83bca9172ddc5d2841d291557165d2871d1751570e7768c351cc157060058201292d56fe5e68b3b173e2f3c9628b70ab7b4cfc5be5497a92e002aaddc7112ab61e5aadcca9915ba2e3c59a8b91029e2daaadbc207066556d659889c7169d56cea4994d0ab63109c5be55af97ee2d0c5d38a8516bd56b661a8664ab572e9c2098b78ab5352e460b55a797a25116a228c16aabb557460455a5862a0c3c1c380b8a58f4b1c69955a395962042ad0cd331b7a3bcaacfcacb102253c45cd8b5116162e126d0c1e91b41567640894f1171a2d443cd8b84aae353c4ab88b50ab37031c0f95599972a34cc5d555978a3e2eaaacacef316a554a65f58b8d2a522e8aac9d0791b0956462f98636ab1f2e1c20b8b9cab1b2f342d08beaaa4f20d4a93875d2b09562e1a78b7cab130d145b15537831654daac3c4cf16f9436e86d8b9a9427284c5cc55859722105c5d35583899e2e52ac0c27f035955fe20e8b84aafb00b4017801caaf72da41ab8bb0aaf3105c5ca557786d60c3aabac285081955ce19d80532ad200ba125c3ab07520a74125553f8fe654faab8c3d7170955be3b88848aadb33545224fd7825e3f5aab5d565172955a6100833aaacf4f640df55659756104c5be555faabe2dc2ab1c2e716fd55865678a9f9ff22a7a63bcc770fb9557e2098b9eaabb17645f5555b8e220acc38b5559868a0d7458a5557971e133c5bb555596fa2c1c5ca555397222c1c5bc555183ea06b2aa7c1c50359553603e8796aa9720443f98b94a87f50fc5e8554996e2551e2d08b74aa8b2e1420e8b6aaa87518c0035541a11e0e9aa9fc3cd075554f612b8712aa77094438b52bf9eb64afaa9cc335066600b410081f2aa6f0dfc07d5535884e2dc2a99c18b217d54c63bd82cf28f154be5f88b2b0b462f4a27acc011826307c27a8c351e7954b65c78417174954ae5cc8417175d54a63ae8ef2aa4f2e4c20b8ba8aa4b06ec5b35523859e1f1a857cb9918362d2c5c08baf069e104c8575521979e16845f6551f88262e92a8ed4ef10223cf477b551b980a1d74606551987020c42a8bcbcf0b522c9aa8acb6f2a2716ac5ba551196ee0d145ae550faa1a2fcc60d8861175d5436a868bad10be2fc2a86c85b10ba2e8aa85c16303e5542626c859caa0f2e5c76b8b64988f0d3c623550598322fbc42c8baaaa072d345b4910f165d537ea6f8c18aa0316ac5f954ff979e2f5c8e18bcca9fb04ec09e8314a9cf01fca7354fb86d60c4aa7ccb8917ae3f645ab52f590ee4bd2a7bcbd10b522ca264ccc99182953d660a8c99182d53ce1b68312a9e30f341e38b52a15f2e645c08c09183642bc5a554ef971e34cc5d254eda8fa117a9f4c2b927d153ae4498d64a9d353a45f98859175d53a642988511745539e040845ea9cb21f466954e390fa40c2a70c2d5295d537e5d58857182953769268314a9b700b4018859ca9b30d2c3ee54d79d56470aa6ac3930529534e6088b8118123ca45a554d1a98a3062a03c2e1280d494e5c89253166914ce29984bca99f2e6460f8b4b042e2d9aa66c3f70629532e80b87dca9932e5c5b282e10751531e17083c1075153165b18fd91729335e66b8a4ca9872ea48e18ba6a983020422a54bf8eba20e2980d30116bd52f65c1834516d1151e2a3851ea97730443ae8c08a9732eac42f8beea96f0e0c1884c2b944220d2611cc2316fe) (q (ReplayFast.packedGroup 6 0x34429cdc36d27354e5e3f89396a5d3222c97440a185c20282126c05b0499483e306920eadab0b44b6a54e18e925382a9fc2e12a7d36763f98d9ca6e721dc9b9542186e25082a02c60728093f961cc8fe4af7f1184bdf56d991025b62b98c8752e61144e290851298470bcc61154238c0e508aa41c829290548f60aa923c809f0a3402757ed85c217643f98e011dad437e1c490deafd702240458470afd31cdc33b57e78ec207b4a3657e58e82207abf1c0990495423e20b8ef3211e531a40cc8191f0a3e4abf0c7cb1eea161abefc3010ffa24f2753cbf9177a3a9c5a257dd98e23ca2bedcbc910a22f5abecc1751cf95f3ebe78bd6afaf2efc35b8b46afab5f2c0ea823f04760b2c10857d3970236845a557d196ea368459f57cfa0e22fd2be6c8890fd555de0ea9576af97073c92557c98a7e19d2be3c75d149e288478f57c58b462e32be1c1d5070a492abe0c38f0fd55ec620b97b0af7f5ebc1a48b12af7b0a0c3e557bb839e3272aadd55b14c61c5abdcc38f1f495ede43787e0af6b222482b57b386de1f8abd8c3c705c25e92bd7c33f06862c62bd6cbd125622fbabd5c5a316455ea61738ca31b415e9e4838270af4b0d5405782bf857e09c2bd1c7cb055a1e62bd0c12d01715e7e3589268af3b2e742d38b18a58b2fa45fa8b3f17462fb49628b74af370b9c70057998d625b82bcbc5430a761f2abcac6b716815e4e5cf90cb1745314e5a38b95180a2fec5b18bab18a65d4abc8c28b10415e3e5eb8bc910b22e7abc6c28b061d5e2e43d8d649cc7104c7315789941e204abc3c2b50421553603f954caf0b150c3ac5557aaae3002bc1c4b317895e061c287e4aeff0e0479a577d90a2001abbdcd4b1b415de67598328aeef069c017532da65a5dd661a8fd0aee70b841e08ea6a5b3214c96c5535aa6a2e22bb8d30116d15dbe5de875d17895db6a2e8c00aed72f3c3ae8bd6aed30a0c1448498aecf2e0442d8b74aecb2e6442d8b8caec72fac42d8c08aec30d045b24d638826358abafc95b07515d76221844522295d6e3a681cd0cf55d665b08e4d17515d5e4fe8c432eab2e54602975397562df46d08b46aea3300c5d48b7b1b422d12a7dc1d529f5530603f94c0ae9f04bc0304cb788d211ac1498141196d5d365ba8b712e97168c58a568d8a525a32ba4cb5d0c7e2d7aba3c35717555d165d583c116c55d0e03f807d0f255d0643b8dfaa41f21dc907573f830e18d2b9ec6470ff9449642382b922495cee625827f08155ce60ac816301f55cde1be81c7062d5cd61688492ae672e5493b8baaa80f1fcca035725ae4a301ab98c77f08862122b97cbcd2aba5ad2b96d55f2e515cae0ac8454ae532e24b0b900f16e15c9e3b8872f2e4d59363f9964cae4f51f43898a630cf5498617383cd24c15c966d08b7e8ffb1ff4b6e572385ce2b7ab90c443242d5c7e1ad8a96a687112c9d29342ae3b002c4d6431f8d220c7c6ff571b950a2ceab8cc2bd2d9d5c5e03f80810efa1154424571588a22112892c45322495c4ea55951d14262afc7e9871d24ee2e7c9968ba2ae232d045d28da116ed5c3e0c48638a9e30e2424d4227a9e2089ab86cba31a662e32b85c14302f139f673e91c2ae132c942d48bccae0f5c14b838b1c990f090464357078b422c82b82c5af0b522f22b81c2af03560842b80c7f920655bfe7548e6cadfb310441256fb974e0d5c5af56f9816e061407e56f7870602dc0c38f7cadeb2fbc2d78b28ade716845e856f1a1162f2a9fec1f527f95bbe12d81acaddb04cc09a8310add72c5c58c8d3316595ba62d88bc4adcf208c3d78824adcb16945e256b38f625acc64f56e38cd233bc73950b782ce42dab70c2df0fea18fc7948adf139d5b7e15883b6adbb0b846ff52df859e1dd496f408385ce020ab6dc94b06455b663a483fd104d09364e9877504995b5e1f3843709315b561be81d104695b4e2d28ae89f471fd47d156d18b4a2ee2abec371252655f2b67c3c106ae11a2b66cb8d05c22d6ab65c121251d5b2616b837d11160fdc24a56c78bba1c9c79c56c59d160a8441956c38e520f3c7dd56c1a1c622f2b5fc4b3173d5af64458da2ad772d54b5cc5a516ad5ade1c4818b09395ad65c88d33174d5ace09a8638ad632ee42d28bcaad5f04ec030499b8eb632522b9c99b0ae55ab66ad96ab8b220c0ab54c7ed142a09c4867c41f219d5a9e0f083329e2f282c3948f16ad4b112422391148ae730dc2b9816f0c3d5a8e39396831e2f30d478b56a1941630d4b4b569f8b5e2b32b4ec089011611bab4dc775059e10dc96f8498ad330b149014297a1a2325414b82a1043d5a5e39483d91f755a561b484d127c654e2b49cae90b422bc2b48c7ed0bf617f461b8c552d1f177c1ed881083cf079c3b48e8aad1b14b4332568b8b522cb2720ca09116627fc68f83db1c822042b44cd1f13861c9c9a885291e715a1e01480270d215a162d48b1280a30f7c028529b84fa4a6a867cda5219d5a0e25a87270cc95a0651188ad0109144e2a7851295ff270c68f8afeacff062c685400380061332b3ec3eb104d59ee1ea846aacf30554095818cacef466c38450138ece404ab3ac5f32ce716146735671837649a2b37cb41138e2ddab36c0cb072d59ae9fb8fc1163959a66028e6d1819599e5c385a5171159961b083631621598e5c8875d172559865cf965f8b4a) (ReplayFast.packedGroup 6 0x5d0c0af884a9ea30e247a8592b839e19eac94c27b0925623ec478c16b24f30443208bfeb24b110c3c48848b2470d045bf592186da0cd29e4d3c9174d647e3598bbe9f2f0b447cb41d185a6074411f591d86c62ca2c8dcc031e7a2fdac8ccba716be531c5c85917b21a2d9ac8ac1cd0ced644e35686b3177150bea1794a8b2230e0c9a05575892e55d424d590f97fe2d9c63c8b4ab21b2e64a638bae9e3705fc78d590b981e2ff438e8c1ab2131ae435d8b38b20f2dd42a58b5ab20b21b482159038eee32322a5c2df07ae152a957d2af180964061a98b10b1ff0f5cc49454b8a962052c7ed0c718a563ee1c887e49a970c946a593f4ab5f56bc5c852278f0a489a9e0d0fb1ee54e2e368938a951f4f0454758f98e3619d4a4858f78f0a1c62c7ac387150d63ceb76819099b7221c66d58f1929a395ac77ce2900153b2e3f68ecb106163b613d825eb1d74a6c1dd58e98e3641a2c73cbaf083a2e02c72c5690ada1a7ac17d82f0779638e15682a90d41638615782b30d41637e5e898dd9652636e2d38bbeb1b3271433582fb120d635e12987350e25332602e8cc8b1ab0e3454358d38ace158c74358d1849e0eeac67c8930fc16336c5e8073191e1a82c65c2b90f29596e3fa87052cb63c7ac64c02f00621a92c63c87d1b2963165ae82df16ed630e5eb8bc53183169c59758bf8d4a1a7c15b8794b17b1a94844869eb1771a842b586a4b17312ec9b157fdaf7e5ff2c5bc38719495dbebb78bbab16b2214be058b38afa18eac58d2ab165162be4ec8c05181a62b63238706b1570b7c81158a9b072611abcace0b2f2a2ee2c53c9490ea162960c4863caf2b5e545fb56e18fda20d46de8fbaac272e9c59b8b5317525b845b6548b974a214ca4555d1a006574420e9612b0f72e74429987ab1472f545e185a716593c863f68f20b1430b6413d82850769077614581dc9e67214c799589f8c7e5e9ac4ec1330939626e49e8e72b12b625433a853700c162663f68dbea5570b7c9555897828e11aac4ac679051619d2c49c2df067e610a748c38f1d21624621d8846b11f2e541e68b628eb3017402d8758aed75dac5e6588d94da2ae457e8c56b11729945588af518ad1d562a18754b1130d0c4f7588787163a4240ec87d103a3652c22c0cb06f6611483c5885859a07ec11e572fae5e3022be8cb8d2fa22e8abe9cb992fa62ebac41c6e3253962065e78bed30ff168c59356dfadbe0eeac3ec7cb0f820ab416c587b97722eecbb78b3915062dba755ceab1cd961e6c338b210b4e2edac3bc59f16a9515e5ea8bff178612cca2b58758e3a2d82c39c0cd03e561c68708bd4b0df283c67495e0b0db0b3411e55e1abc2572441a586ba1962e7ac33d867176661a62d18b1ab0cf167c2d68b1cb0cb0b7cb5044ff8a0213fc29c858ab0c7288cc30c94d2ea9617e19289932afd61765c68bc917462c845ad83c1143d616e48481c0b0b32e7c58e834916e1615e36e8385302d615666180731a693e461bc8f90a9af535c6fa5853867e0d1c5984e57867e395ac28d7d71809613eb1c8c0cb09b0a240ef584b8dce1f82c24c8010fda3b2c98e5847851a103a6eec0cb1bb9611603983369d6b3ad441958438a962042c20d29b076960564439814b07f0e347d2545983aa5162b48c41d0fda3ef46708c372d22315450d817307b625d2c1ec2eb114160ee3a18f7ab073017402d8754b06f073cb77583580b6075c62858338dba5f0ac18d24d249e0c440eb80b700c160be8ce825eb05b2f148538b82b0570de4748580b85be0cfcc0597a6b053113c423582785be241ac12cb3b06a62dc4b0b82df23e1608e373929cb043131427c5263866a498c19d581f906a20c4208875b1e8d5e9e3f682df083a0cfcbd3581d86f64482c0dc49d0556125ac0cc7f30ff2307a812c7f905ce4092c0bc1d52f9608fc11d82a90421605636a87eab0271c6c3e1581188a26002a18c7f324ee50c4406580f83c24362c06c88b059e1cbc3ba87c2b01701548f857c18dc65f024f3c9e710a627da6f1c8850dc216146f15809974a287c59158078f92287650e87c2a2bf110c8af5805871a0f8ac01c443300321b4bffc77f108926fe00589beaffb0d5458a57fb8e5e51f2bfcc3c105c2287c5428b10afef0a143e357f5973e217c5e457f385a2074c86f57f1830218dabf7c4bb00c113de2c284f6af4b22f4460889b121a02a4180830506a6070220ac415298d5ace42f97eca0271ac480956a187ae5e92867c853219d22fe3b288be9e6f0e6479b4f1790a23c5ab44c7af2d414e9e42796889f1f18549d3481d903a3e3a98ac6d726294c9e36b9326a6630fe4998569790a65a5a92dc3ef24b52b3e3c092191ae6210c3088acf05621c64a3e853700e64c443544e2590fe36b470d937893f7220c4fd8e2518b95aa642996a8a5871fdc96150cf8fda433ab48c8592d2141b63fd906c917f214445f56a3905257b202ac02700a93cde42f8f36a34f022c8d3551d90a25a8a2a3c8510a8d3fb67f6951ca8c31944a30426f8d6209ba01fc829007d423e3fc908ead43013cb59562d811658b2b1cc3532c7157ee42996a0ab4310dcafd53ad90a65682963c853258d207640e93aca583221c96052c990a64b22971c85325c53ac63568eb0842f0bcc10b52df8c564b7a0f3c6b103cd5096323942499231fbc6484d118fee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61ae6748de4a34b3cb462dc6c92552316c9909871234a1b249548ccf30d63304a1f8f0b0d924aa4cef8b1516462c7c2fb8de51dea288438d871d12be63ac59359df8d924aa478599df0b462dc2cefc6c90b462f2c5e38ef50e3a2f3c84e84d530cd676e2d18bd498b71b246678cc12bee2fd43648ccf19822e8c5ba841d17e6316c7858be9255250fcced8a0f19d220cc3ad90e933bb61e45e459dbae1a203479e871b17da1dbc90e86a132d21c4ac75c5bb0ede44da91bc879246e0fc44108c9f29fa04c4c7559d987760ed40af90c4aa8b10441da90dba1b63f94aa259d7970a214c5cc5003a0062e027f1cfe3183d67565ed8be50e3a2f7ace9cbc309662fface4cb73083a2e82785cd693392073c834879d1e1567465d785cf173d673e5b68853170167367f2900eb397638c70a59c98d926322abfceff14462534194832b2afd0ece1f783b2b38f181c31959c58af218ca9aac7ed1e722044292811926a963c6670841d31e2288ace1cb750bee2dcace0cbb116d22e0c4578c1e9dff3bfcaa28832b37f1fd43fb8bdeb37721e43f059b9910e40c239fc8230e7e386acdac0cb28dd5f560eb8060ae6b07fc9865647928226841aa8bd7255602bc5c18307035e2f9c2d18bf5271a2d340dd8c010db6479460f85cf0b2612a433c555d898e132461c40d585be27044e58c43123e340492f822301aa0c0aaa5c49f099952ae91f8bd2a8875ddc187543fa55a2f945f985c517a913ce2798ac6a83b21ec1f9c821103e0fcc70d53fd9ab62b7c86e830705ca4dee44d83d511794d3e86e82e30e5647363278ade81b3036423542bf87ae0afa3f1c6d10fc537e6234846b0582591a56bc0611a563dea2bac03905ae0e24a0e977721bd130e1c480392aba08f2130c261071200e47a8817f09862b5c2ba94da95af130c1308dd88987098401c8df90986402c37286e7287d130e1308f5102fe00e41c48575006200e41c482611ea205fc2618575838e4ff400544c380720e24017930d16064734bea910684c35cd413099bb005912fe2a185ec84c30324cdc86e70dca1b7c1c48039269e12fc1309435293a15d430384c325e912fe0648389007212fc06480cb071200b40e393fd11a6117a25fc44303e647ec23c937b005909869a7973533721b9ccda80cb0dbe032437286ab071200e4a28802d0aea071c26184bf081213049fe805f03e666fc21d860f04c24bd42b794430eb60efcaa589cf15ae52ac5e659bf97a230542f7856f0c0a50f2b9ac389016e06147be534f81920e2401c934f0ae9552e68f954b182d15d601681c727fa07cc26884fb0aea0fdc187534f87125cd4071934eadab5b540305735b3721b7c25f86e701921b941c480391efa02dcb9a802d038e4ff40f98bd1182a50f4302857f09f666f66508634b377071c1fd9442b37303241c48039005a66de0e397cb1bc2002c2689106b36b0e2401c86d325ae00b2b9ac3f72e6a0182cd9c1fd059608f2cd8c8751b45552e956954ab35f020403e82cb047a01cc24959ad838e07dc11d59ab938649a468f86411cc20bdc56f59a98d8a19d2cd3c81f0a7a18f2cd2c5610ada18eacd1c09b02463132cd0c2d9054e0aac1da4c85868e07a464289c6b33f21ec410881f333b179c7c9599b80621aa2cccc38516d22f5c1bc8b8305be0e3c597838b17622f9c8d28bf523ca307c99083d7143e24f46ff8cf106f22e0c1c7838b067a1f843e68b6905be2f5c59780af176221348d28bf510f6307c1eb85cf308546968d28b2eb32f3db46de959ea45b0f5c20e8b0b04e248b450d5995929a09c2cc9cb8b1ada2d62cc8cb9701422d92a78c7870f02136212ecf790cf6075c0e7825d0a6a0182939c41d24e65362a59c411031653c20a2d4b31831050e0a281430649663e2d58bbeb31b1fd4789578397ae5e0c600598bb2c22f4acc4c34916552aae39a8aab0f85661e0eb8676a32f465c56a56db8d8e465a89eca4f2db504560a081152279661639187251181660e2258846b30316945df49e180162782cbfcb3706ca2c62cbec6fd074d65ee5d5834b16f937266e48322b2f33f5415c8842b2ef1e34421597582fe53c2cb9c77f2e2965c64a08e72b2df53f4ad25055a0aa02ca3a2c7450f8965b6360869e9d1f07e474757d1afa22faa2cdc3190b3565ae5ba9957064955be43a956eb2d306ac104514397922e7c5ab914316395e6e0f48224aabb437c0d38210a9575144a558b7917225e6caae5589ab122df2cb3c109075509f613e825eb2cb07541c1830ea81707fca055921818e6482a8fd51f16ed64c660a993117f5658e60a8bfb0d722efacb0cbc109662ff2cafd95d0b422fac5ba8ba332b62fa2caecbcd173e2dc45e5995b8d5a5362cacd08316bd655e5c68b7508262e8acaac039302d5576aae8c08b2a73144ca8c1d300c1309e1a58c26b29f1b0cc5e52278da2489a9ffc33d27fe405aca6c49509360f9c1fb828d329704d4206591b970a1ff45a9555daaba646aca4cbeb0d662edaca3d91317761ae45fb59458b4a2e1a4a3cb3b0782251aca1c7fd13f9650632087fcb23f647c602593f8f6e0a9c389593d97d2216c5ff593ba6b21f72c9cc039047164de2289568b26b0ddc01c9884a2f32b548bc8ad0b2675c445c759318d762d1ac97cc23184a2d929c0c6df27014bfeaac92ff16255d1eba38b62b25b) (ReplayFast.packedGroup 6 0x689ec7298bc95e71e04d138af2b4e713548ba470b8a6e4c443855a71901a307ad37c5f7179169b66008be90bee2f6ad35c66d14c969a6559880eb4cf10e41da5a658f061e140055a638872002ad30c16301ed62ee35098bb0f2945d6b359174b4bf2cbc1a88b82a2eb2cac8ba8bd2b4bb2df41a88b28ab0f561c60c5a5ba02220c2d2cc6cd05ae08da9e9d3e327a51c2e385869eb4af1dbc39987c50a621c4287ed9cd21fa49dad2ac5cf17ad694e70e800ab4a31ccc2c187c0b49f1b343b79a4d8d4200be0fc802eb4970f9c21c8498b49307fc36690b2b48f2f5c2e78be6b48b2f4c2e78be2b4871dec3bc800ab48307a47aa5a3f9106317424b5a3d89a63fba0d1c7f112b626c450a83a9074e16ec40981a3094a1494135903ab477306c7658c1cb47321dc8e75a3784f60b6ad1ac36d20f168ce4df8a20b463078475a5a2f8eee43a2d16c8730c0e2122817c2e905d62284288902e932f00e44cb59f1b3e218cad15c1a70411102e05b840a93e73ca463889f2b4531ffc5d05a2795c61c62d12c6df322130b6a0598c903fe30b46478163066d688e308860f00156886012802724be2a52152c831054a20d269dc3891a75687e491889d020a092ad0ed20f10de457c8f6c00b0c1647b2d0dc5a7162965e6d0b938f0c0e65e44fd94c134335cac99c5a1787e634ac2f483f5104565be1c097cc9a373d6c77f8d1b05fd64ce39b98af903e19d4c22c53f1b99602650f92ab16d95fe6229800aae3b208c2f48c58a6ef0bcc1e082ff26ee5fe4af7562997422cf45428bdaa9b7169c5c3542390f61cc472185e70bd2208470d827f18961dcc9e5c5190e2d4ddec048bcaa6d72534483863f32654c6ea6088450ada211a915c38119ed445e040845c997312cc58d4a5ba63620d2523ca4710f246d41f88a5b1a8632e488b8311245602e288bca471972296c6a1887910ca21f48da83f1070a0dbc88b83152b4a48aebd0845924230eec8e0c25b00f1445e1f8929b24aa0eeccec911702be017422c845d0e32020428c4cb9a382296c6a1874d0e6e0fc438d8a4710f2219442691b52f420eec1db96290482104474981cf03561f7c64e8cb9183266fca8d8833315e28828e0c3212257073c03c4a5b87e2296c895996e948f0fc441088230a86419452d828100c265bc09d81a9148d46d61f88387062202dc88b916d861e44ae0d4807880f7043cb6f845d076d01e603d807900ee002a88bc3f126d6495288ad00b09fd41961f8882110463344695874d026253f40e796289f0f21c47c1d15f23f63cb6908800a990b4aa4cfc8b03019608bc279859c95df17dc28f4a778c0e65e24fbc6bb2ce127d62f087231e7127ce1a781e91d8127c66cd87670aa61a4a4f6c7d105c60b944508f6f119a1da434749e790d2290ccce8820937f1fec4f848958e6e225239fc73f07e526ce2df8525101926be1ab8270935b09ec11c49978b0a1b94280497d85ae1b947c1496b8d9a27b239fca770e7d0ce64199065245507ce170937680a7110419c402b9f4a1b6c02987e08043107419f82df057d00360dd8c848017002c7c3800b004207cc00640219352002c010884d0fc200ac8da89be8057002ca6d86071352008442687e50fc200ac2d389b3071a61141c3838f13ee279c8e0912b222e27cc16f93cb24723cb436a8997135e26b41e090f08043002c4d494db0be64f2c0f988852666508c65f8d69137e1b5437189af0b4e26b488b89b30c7e12ccc2291c1204a1f9431f800b12fa25ac010838d070e27dc89597a7029d07ce00589a929b631ac309859f10da354c4df40538fbe189c280402b801626a4a6d81f300a60cf43f28337238200ac63586130b3e3cd44df89f718ce0d1c88b402b867a26a4005802b03e6222431589f701f60d244d949a98016003488a89a9001600c4015916d1f0e16842d28c6b137e536c36586d70dca5f0c57785f3284626bc26084091942445c3fb805d0a8207cc00580532e3a27d4789884d109e207c4f949f5867a0d3c19b89f4af87161427d571d8eb61d7477289e0a2db4454005916d137e16947c3516da22a002c018802b342d26a6005803100561aacd0d89af1352686488a49a9801600344d489bf001600c4355802b0a0216140f98d170c2616724d4da1b135e1aac00586b70d5e26a4b8e97c3305611ec748916d136622142d68c6ab4371aac005803100a61a92d0cc6b3279626fcd0bc5010b0a3e1c2d08c6ab42b16143658500b4271d0473f5a1180b6094c9954fa791023e9ad07c5f30b3968361bd903d107e0cd2d04da090fc9682e1c29164b4131f9c3718892b40f04f42f845398a7214fc31c5a0589aa441acdbc03907060324cdb8030b4072f5c2ec8c1eb3d3601ccf493dab3970324c77802c943b672cc71877b143968061028a8eb3ff0efc816580f8822603acfed16506de4692cfdd3bd092567e61c38ebf20f20564c7959f789aa392c6878561317d3b4e7699008a64b4c9435259f583aa19cc01d8502b19307fc36398bb281663247b5930b30e53f861fd87411fc167ce319863b33e304dc0c659ef8ad61402cf6c50f0ebe1c127cec8891f39348e69187dcb3d71fc45b959e98b0e017c16c59e79002316e8b2838506de382462d59e5835611747bf83bd07de043acf1c5f7258d678612283a6a0ef41dc60f59dfa6221c42c75d35303e5)) (q (ReplayFast.packedGroup 6 0x56d46f2930128462d6a989c94b138618fc43c98af33761aac37186c90dc20f0c45a84df364a2ccc0dd8ca916e1137e4a78c6f1a5e252c4e1863f166e2db40f4931303760d0426f8222b64b253451183c333761b8c3558e8d167a2d3420e87f71bca20e43ae8b3f28462d12746c94f18de34bc4a589c30c7e07a498981bb22e6137e26f911c916b2ee45aa8b39173a2dbc5dd8bc505be06ec1a081e9083a47c445a894b0e36356c7468820b6432f1c3ff9b20b6472ee45aa8b8716722e740f98bbab6432f2c5c48b3b179a2d5c0f98b9eb63f2dc458a85a716dd6c765da8b1f0b4e2f1a81bc7fd206d6c6e03f807d0f3147868f0921732e65fe2d8ccb3505c22cc2d8bcb190b4e2e7ad8acba1082e2e2a90bd217351241d2d89c84502ce210ad88c44509316c3e5cd82e116d14e169c28b930ffe2f7ad86c4c109f152fe21394bea6d74afc4a0936b2b5d62be3a086d510f262bac22d845103d6c2e15b82a90f854fe681c86cf09aa224c41d87e70b3a4fe49dc80c907216c264388094b60f21bc30388430d2e1672972d33900ba04dc97251cfa39e35ccd42844500156c160c5888b093960ee36b983ab607150c14589d30ea21d5ad80c44106666be4d4493d524e2082ad7cc6072e615c86cb99ada9e870b3c221849a80a70cf45989015202e0d745888f43167e6be442d885501962d2c5a68b4700a63b8cb9093d0b5f33d0c598835d1622405c80a9af9166a001c220907ab5f32cc41ae8b11202e405419e804ab5ef1fc468f895f102216f41df80ff0771520e5a2871d16813d0e598835d202e405419e9af71e86222c5a3537589264dd413d83b4a6eb0b6c15383b49e872d1c588818b26ea3d0c975d2eb1c353d0e588818b283e3d0c005857d26ea170c5988b4b35f2125c2088441086a2d3459a94831dae283c67488350be6339ad7ccb4b1622062ca0f8f43001615f49ba85c3077e013cd7c8411088211d45a6947935ff1d6c7905af9a0f22c427a1cf4316214dd60c5941f26ea002c063818b217e4edad7bcb3106ba2c4480b818b202a0cf44269af7169a213c5a58b47283e6be4005857d25d66bf670d863ca5d70ff49755afb8bce387ad7cc18b087e68fc2f38747103d507e167941eb5ef062c426844109362d1c1679adb9bf6483cd6d5af5855a002a9bdc18b11020dfc1fd849d26620b5464f8e1b35e5007e00f83d326f60c1a65cccb916394c96992869e92bb0eb44ae85beb5e70fecd78c883104d6bbe01d84feb5db208c25f8820b517100cd455adb8c16002accfd2352e3a013cccf5acfa3f648a47a9cf53001565e643291e535b61b6ccbc473d8e7a6b3a88acf4700f1381e05b8e0689ff445427f859d00fe033ad75c6db1c96135489f856109fd490692085bab13b0fec64f87b3313a0c42d74c28305b16b9e16c87c4b5c76b8c20084031a56290ad72c03309f56b8e4349adcb5bf02dcd6f5ae190fe386cc3e88270b063e4a521ce1b14856b7e1b6831084bb419439b923519a2002409e825cb5bb2084411874d1c356b263a69986a85b13a4a165a898c166b22d0cd039271e181c53b9a891ae66864d6dc86f1faa181c22987e524020cbcd6ccc8f0b396b5e3978bd0b5ab5f541875ad3870e4e8282ec72f20b96b4624b849d05560b6ad67c73719a2207c09e8061359b0a248a4473d8e7a207cd65cc81112b14fc44a5ac98c1a002a4aec93712b96b1e0b2800aa78307fc36693c0a7f70ddc9fd5ac591926b0e496928eb583299c2b38712b57f1cbc60c5abd84b619d4d509abb94ce4942d5cc12f2b8d6ade3f387e50dc2224a34cd7770d3219dad5ac7730eea002ad59c3d30606007c18382e507aa46e29fec35303761ac431f89c31ab636cc33483d3060614ac25787cf27f9363e1bd90791606363c6425ab190f640f2d57c87b103d6ab60ac815706756aae8518f20a22f01fc88b5aa9868222d616f8db3116a318a638cc71138d6a9e1738ca3201d6a965108d1f19156a8e5ec885117cd6a8638985670e2d2abe3c18aaeb53b6a740408259076a0ae4d4fc7130e3214dc28c5a9db53e6a741875a9fb53e0dbc8e0815f876a0eecd48815f1fea002c30787870b3a158c38c5a9f9e320f941c09a9da5360c44bd083bab53762ac6705a99908621147b19a9782ce002ad4acd5330f149fe1eb927e9c23111c7085a9380fe020422d5a838b8a2f9a87cc6e721f21f82cced235333a5c722f5cc67007909e6d4985eb04f26a0ad49da930bd66a0c43c92b1352617acd41887930464a32d49c5eb350621e45e85a9187760ed40af845cb51f0e3c90a5a839daa6a0c5e85a8d8da21f82d45c45910416a266b99a85350f113c226800ab50b35cc42393710c22002ad41d84b23a261e2764c8510bee3b22c44c2df31116a0602e8cc923ee0edaa2fd45f2bad4ebe9d7849a831f5bb40c75a7f84b60eead3ec769085220cab87c5c9226637a2aa7c88b2e1d4bc62228443001526b643992f0838b07144d6954eb4f7306c60e8bad275a2e5a53fc60914fd69ce1018ffb0d415c1e0ab8634a7e769cc8ba80792e0e69ec36281cf27e644fc33b803b0a021e7ca7b5a7ba2ea69cc03c9a790d9653dcb83c0792e0e1b140e793f3227e19dc01d85010f3e3052b83c0792e0e69e688386a503f200ead3bce1b0c6648d440f853d0ea55c1e3658c14aa5f5c1ca975a758d8a) (ReplayFast.packedGroup 6 0x620432395ff16c63f9cc134233a56a428463d807909b208cc423884b109a2194436886f287e16740678ff52e86571c95f8d631566567450a894130ce61726b1cbaf165a2e045b38bf317aa358c5cc4233a56a31ec03c861100166004cdd88450fc21f947fd8233072166ee3038c7b0c22219441d943f31f6305c5b18bd11fce21349588ba316422dd41eb80af312563ee03c8257353d4ad695a86110c1e165cab958af8f0e1e2400552b5a56a211ac4ec0cd0b3942868509a8510de21b4953587f8b2a184441d9560b0af04341de5335a8ee135c74350a1a1424ad6437915ea39f135c99a515fb0ce6772850cc7b00f235cca3b9a8d31f531ee43891cf26e6612c438807918f661fc308860f0fc23cd400586ab0716457c2219803108a1d6c7fd81af13224284c2b4991963e2f745e38bb516b22dcc4c88b3ca1432d8c5e887fb256a5d3432382df214161fe4388847088a110c00588430efa4dcc94f8c7ab0af61fc5e750a195be273c4e390a0a6e721c403c920f209a181c9b98cc535b131ee63d9a2330062fba63dc8711086211c63d92f0b09721c466955b9b5062f5a8b7d84b0e9a34ac3a5916f2b715156cdf8be10bee51528b7c08310f6386c411813522dd612eadc887b355e20842f39acd1c3556e604195b917dd5efe2d18bd0af5f5efcbd78b528bd71b7494e9857070a17aabecc08317a15dce04186dd253a5dccadcd5b917a15dce36e91e52b97020c5f755b981064ac2a42c5f71f4543e6c25886521f1508e0868463290a0eda9b0d87917a117d62fa85ba90f34f44b0043c38a1e4d82041c8790786334c1e188791aca508c04199bb0d921b8cc57958eab6b2fe45ae8b8f16462e945f48c010782105c42c97d8ab1f6c845c4542390f20f0c81e808333761b8491c986717914dae5918b11208207cc58943c3ab1e508c9b5808333761b8437186ab315e21e45e58bb316762dc45cf83c31b8e2f5c5ab8e8d3049563ea71936ba6d6508ecdd86c901062f329d2c427354d4dae9b58a47010666ec37198af17962f1c59d8b71163a2e24b0b863f069a1ffcd5383c32a694dae04199bb0dc21b2437186ab26d62ecc5e38b3b179a2dc458e8b572bde585c31f8359006a0b7c111891915be0f0c3fb98c2a6d7020cc578bca810766ec37086c90dc61aacc57808307864dac9d29423247206e495f96bf1296273c929958f31864c4c67b833d363e109c6318ea79d4e2ce2ac7d4e30105508e041887920626a529d2d9bb010621e4c4e536bb64a020a989d313177548de2f38c5c939b2d7c5fb8ba716862e441a99772916b104cd5344df82ca4e92041c3c310f222d4d4a99bb0dc61b8426f8b39173a22d458d835f176a2f143fb86c9177662bc5dc863f10f248e45c3958f364635940418b6e916b66ec37084df176a2f143fb86c9315e1b8c43c89cd246e40f445a49cd9b8e6c8a26fc4df1c4a273443c9a94939b137c43c8dc689bf66ec37098af10f2137c81e95f510f2137c81e99bb0d924c4c4e685a7163d4c4e2d38b24939b66ec371887909be40f44e68ea78b4e2c424e6d9bb0dc221e426f903d31861fdcd8b89cd1cc7169c58949cd8b4e07cc58b92390b3e2c8226fd8af33761aac37186c9364e4c4c43c880109be29a45af8bf7156a2de45d38b431816572416f84b3139a06ec3fb86012b724dacad783c112b624f4b7183a91886190c08295b489bf66ec37186ab315e20047318ba5153a2b8459b8b6d16a612cc0f4834109be67340a74e63b15e66ec35586e30d926c9c98985f310f2398c5ae98c516822ddcd368c0124721fdc20e963926d62e3c3f28bf912b60f041c88e43074e17a4120932b0f4a6ad40c08ef89cc766ec36486e3315e20042598e6316662d3c5c199c30fee48e40f995b89cc718fccdd86e330a6398c5b48b310fee17dc20e81e916b66a9c91c8b509cc766ec37198530c7e12cc36486e10d5662bc40082df2b9629045688b4d0fee17fc2fb841d0fa624ac59f8951127248e419195b90782398ca118ea7098e144447c55cb85be614c0f48e8d1b4247c4ae55b2797b62cf45b98bdd17ce2e845ac82df03d20d1c74691f0b13b0e041fd989d10416c9643c8cd2b4df69bc5e356d980be016c2f696d8aa6b54d45eb5919891605fcd5a94aead7f51449c28adea62766ec36486e30d5662bc43c83c326262d745a08b77174a2f6c5fb8c0103d258e43fb841d1fe22fe44a68e430e62288c4108de5107204f45f4875b1c36592613f8c4aa62721e4c5799bb0d561b8c36486e1078622d49898a6916be2ad45ee8b79174e2d0c60587f7037610744e68b912b5e250c49e8c6512ae12b4c8c8103020a310cadac41d26b6395c3f288a30722239cb2449cdb3761b2491c89cd17d54c4e43c98af33761b8c36486e1078622d440093132b6a6c9454e8ae1166e2db40f48341339a5afc0a75b2587864c4cada863f10f262bccdd86e30d921b8445a9b2516662dcc5c187f7364e07cc5b55b27b3761b8c91c8b750b3e6092d92d9bb0dc64aec1e186e1315e2004d928b4d1b425e0cae55b2585be66ec371841d18c62cf43fb9b2528462d143ae92ceb64b66ec3718b3d0fee2cfc42c9a9aab6b21e4c5799bb0dc61b2437088b516622d3c5a98da116a248e45ad859f16ad4c4e31f99bb0d920f0c37186ab129e25346378a2326262da45ac8b4f16a6))) (q (q (ReplayFast.packedGroup 6 0x31ee30391fb29e24ce4075859c9577057c55d9883351e301255dc15f00f22b1c55d8c7b1c0a35cc04191e510f61aac3f2833d22863064ade8b63168e2f845df8bd1180a2df43fb82df0d862fec3ca84b3190e2e54a0e873f0e363b746064c8796c606ec16f8bab2e8a2a14919893d12b6310c1d38c871fe1450e43d91e501066864cbc86ea9ae731ec55d8d7316be33045b14d739ae62d0c6608b469ae7057c5638e051ae632fc4428cc10d561b545e68ba7177630245fb8a6915f22ad45bc942907ae12cc0dd8deb2dc6302ca2890a18ee23fd630388429ae72f845d58a71157a2c045e88c05182e2df46b985cf1bd63062702c37b336935ce66097b70c0e21bc6529b071ae603ac99c4deb85be33161a9922c98f72aec0af8a6115e22ab45ad8beb167e2e8c1a98c7b06f62dd416f95cb287e2fcc5f78d6910da48b45fa4c7ba2ca2fba55dc15f107b40c4443888917dd0cbe1c59214849b1b74a08415f82be457a119c4271501057e119807902be34744448f250d561f9419e838b31be020c36486d52642630cc51883d09b227342f9860900160cbc95f8c7b035e077c02f8519049a5144b5f87d31296273c6809253196a2aec5af9059166131ee95f800b00f23fecc7d96bf28a2273c51089070fa6494c4ad8d011576109cd53883903c25dc40d682412c99273604188891a3a1674662815726da18ec2c187bf340e381241ec07f0c0a15f4067859d0c7618cc2b5848f031217c42a187c68f2b077cc269790865f095421b82dd877a4d2c1da415f85ba0cbc0af86050c12002c2cb823300f21e5404186c90daa221499091432ae658ec15c89cc8f2b057c3028609107a1bac8b78794907b057c30286090016165c2ca8079329e55849f287851ed652a23cac23329261aac00585970be601e43758c7b107a1e541c8963b2ae520f603c98fb27ca571c9a58fa08f2b524c63d82550f2a06b441e94991efd1e56a498c7b264206bcbbb83371832305caf08991144628844a68d1f12be1e541df83bb01fe16f4ce885cf1a370f5c5ab4795982e3064a499849205a2d8cce898251799057e1198079031a057c16e879507221f94426888510f61bac63d8d1b0b3a2b6c26c855d00fe02042b59117041e326c6f581ad23466a426f5ca31107a0edc91e810f275618d241eccc91079346e0678ff502c650ac1db95c7350228c441ed8a922911e5616e832f8dc6637a16eccbf31bd071603c96431066096c3ad9a9f222e37aa0afc18d046601e419790a1197e47943f3833d072207e498799990eb6057cc65879531c269cc0d791cf076a20f20afc079031a42843f3839103f24c3c3ad8233333200f40e2833d23ca32fc197922705ba08e40d781a9239e057c41ed545107a524c9908d1b165a2d9c5cc8b81099e0f0406951cf99924f0cb114d1ba57e346c9b591cf0b9e567c5078ce92b0d473e52e8aa915da5a845ac4d1b96ae0f5c68d50a1831a0cbc03c86c90d861b44d8e83910fca213443d91cf0d2e52a4d4f825b214152a61c887e510f608cca5451cf8da20e443f2884d04661b0c364832f00f216740678ff500fa058c8e786a903566a7ca5451cfb63a1e54ae390a1982e2f442e79610865f01fc8e7418d846601e40c682052716428436486c330ba6004b1d84d7155e0cbc43d94a9a642524ca488b4716c6305c355883d07ae52a450a919517f561763648079040a3dac1998599019a1f7c7439361a6c266942b099f0b0031b2403c8205352656743ef83370b32033474395b38572002aaced36129b7056499c50a1831a01e41028233197e479474286a10b321d6c7b58411107a305ca4998c317a22d8c1eb9aaa831b063444298de98f7533ca7c883d18f64284acf8a1512822d8c1eb8a1f05c2536aac7d58f16326404589558fab1e0d641aa8b36ab1f2d4c1af8b30a6d72c7c5898b170b9e451a8d1d1a3077931ee5898b2f102b3f6458b418d8fca0de440a832f0b3a033463d9361010608cc3f283790fc220542ce80cd065e31ec9b086d5001601e4990818d00b6077c7fd95c1139b63eca2889cd2b1e6c8c2d3936b162d06360c6936d0c76160c2f85361a6724b940c64c7b846631ec31986370afa59e49e78823076e56ca850c5cf14ba2aa45768b5917ce5ec45c54c7b8fc208cc63d818d0c7615f429d86eb22de17c263dc5e9026e04c409e863b076e15f4ad9483daf3a2e7a40ac4d90aba01fccf9423380f231ec8508233102a20f43038a7710864d84a3b856b065d4d86303933725725304a84483d907a020c9b0432f8b3a0cbc3f2546b810647165f087fb181920f603c8c7b214208cc40a883d1ac651dc8a149cd979a27345dd51438fc247143f24d638c1e4bba41ec07918f642841198815082256a46b195a9180a50fc208807930ba600450a91fb182e5254a354815909a2194436886f107a50fc8a18a1516c6305ca35980104b61c4c38d880d102a1fc45d0546b956656728a1c86f10da3014432943f109a1044c2e844b2bfe51acace8a1b116661e48a18b88b0bb5d34bd78b63129a2504a1f979305be395cd108c632bfe0f5c739830128d63c0404b89071436226445980f2a8d71fc46308b1f0b462f1a95ac7fb17c9358e225946a8467428463d92b50466183c42393c5109a2194436886f3002358cba65801a87e28545b18c171fce3c04bc94d63980a) (ReplayFast.packedGroup 6 0x269c2da4c85868e0b7c8d84c8389e62d1c61590a719062d8c642837b1e9636dc5f04f4b99f6112c4378847108a183430590889b6f1fc45fd81bb17560d4c1eb815b180a1ac45808abd14e23064a2695fb17a240b42e78a1515762504877923305ca363e8dd8306990b320c5b18c2b214e2fec1bd84f3168e2eac0ad8c0517de52e45f081bb06a60f5c3588b01157a29c43f885c91e022aec50a8a0f05c60b944e28941232a48cc49d8a0b060e1c9c64285f7256a3062642c5bd0b76045c2508c4c990713cc615880102b6314e1bd80cb346a42c4225963b1bb66ada279c4f31832314c1bd8c8316c632940659a0d1909320e5a38b9518a6429c5fd8c2b0fe62eac0ad8c5983e63012629c15b18a621346e398fc98a7056c2798c1918b22fbcc5b97b70db6314a62cc15b2eaa252c68f8be118562eac5ca83c719c913ce6158b9528963f645b1838710522eac1e387f31002056c06892a9356e185462c80cb16060cd46ed90b104023d5cc2a859d09e65ce262ccb951756105c5a38c0516022af45be975505ce0d1c0f48eb5129625343b3876912b225c41d4811508d530ae5d5815b182e608c5a38c2b16c6371c8da884d10ca21ec5ca8d8f18322fbc3fc8b7d05ce0d1c8648db69857305c62c887b17de219460c884d30462d1c5d5835305e62f843fb85f718560b7c5be80cb06f6429c19a833728de1f9c5fd841103c200cc35581bb190620d2615cc1718b221ec5f788651832056c5f085f70fee2134c118b4717560d4c6028db701960dec853833517f6104431f8adf185536de60c8c0516fa56f4af68cb19d66318a62ccc1730462d1c5d582f302b63014068903d0fc2431c5be86ab17f6314c63d82df03d236dc5808abd0732053c2548c17037618fc1a984db0de62f4425a8f4b022642e40588c591882250c6589363103e34bc262853b35ca45ca7a5cb0114e2230484b88bb194e00447a54db786a6399c6db91de8e7b2d8c16f87f723e2252c56f89bf0c7e303439e8bfaa38b1fdcd4d51b18376123286bc2df037637fcc4d4fcf85be06ec86b4ecf8876125a706c3d705be3b3a6a4c87b2bf92aee6a482fe891b09c41eb8fce82b74ce4d47815b067a0e1c1c6848c8c571fc49508f00891b2f445be867f0c56123436790391ade5edc43293f88c572d8c16f8be10cfe306499f87f70c562a1e36784d5207235bc352884d0eb668c2246cabb177d056ed478b4717a201e499c8a87211a1f945df8bfb1c1a2134259815b0192166424686a91ff2069c0d591b128860c4c09c8c4b238a3034320932d2696471c67b929ea69707845be8bab068e679499f9aa717294cb6606884d17f62f44432886f253f305ca48932d17dd46c65df8bd10cfe2aee2cf8aba891b02f45e8908d1c1a2d1c5f08b7d0cfe1d6c9dc93dd091a18ae94f8aba891b30643f2884d091a471c67b8bef182e5114a488ec8891b2fec6068c1917564cfc1a38f1f144628844a68aff1cea305c5238b9482b72a1c5df8bd1211a2fec2599a8f1c1a2b1c3f287e728de03e407d80b72696056c2ce84d70d2e123431581812bf918ae4268bfb17a22f84c7998fb194a21ec60694911832305cbba9304891b1234241817f09225694005929b0575056e315815b2362573c8378612a6971a6ca21859d091a18ac8d8533986f6032c6e98078a61f059cc664e8589aa3a1403c52bb977e1b9c3f3838f2f7e2ca295ac44b20f148f65f590e5a1ca2fd2916da430d45489ebd78b15169e0d545b651cf96a610745b44ecd98760f5cbfe8ecca347020c60c516596c21fd45b45149a8d6450a6b8c8471ae265dc227800aa2873f9c95a8c109d4366fc60987fb17cd31ee0418bab16c62f845a38c0d30a60b7c4df81e92c72191c4a589cf1832318c34788651d4120f615a820e849b057c41e824c8cdf06b43379aa0849b2aec0af8079229231ecc4191d1049a2fbc5b18bab14e22af4580886f17f621ec60c863f2f4e305a63dd149157619fc63d808317de2d8c5d597d7168e21ec8a18c87309e306263dcabb2292057c8b291a316c62f845d58a71157a2c045e88c17168e0b7c19f85cf1bd607a460c860710de32947ea8843082231ec89e8c0ca34719fc702815f197e221436a87e52346473c5a68a41151a2cc45688b4b166e627c5a051cf8cfe468c99091cf173e2e745a98ba505be12cc90ac63f037637fc4e0911ca39f07a433f91a326420cf403c91cf16ce2da45ae974910a610745419aa70eb64c045a88f651e8e326c02e91170a31473e33f91a326420cf416f9215239e6ad43d281811999473e19e867f23464c8416f9215239e1364c7d80c90c1216728e7c33d0cfe468c99082df242a01e43029117239e3d1cd91521583d219fca288adf129636848f8949f28ad473e33f91a3239e167426c855d010215ac31d8633030e17c402f85432bb5473e0f4833d0d5602f4075925f26da3a342e18c0117fe29945588af51bd5468e4d6860714ee13648b7c00b019216728b2ca6115e22ab45e48bb716b62e8c5f7943f17e62cfc16f833f1bd60f5c8788bf515f62fa28a4ce0502be03446b98b6d16de2d3c5be988316664aec5ba8b7116e62e042e787f107ae32fc44286ab0daa1f9454984b3037648cc50a8b0b10262e0c80186071b7538160af807906f638146ee8ac69ae7020c5f79ab116f9321e3f0873d0dd5)) (q (ReplayFast.packedGroup 6 0x381485397ac9fb321bc6b98fd920d748a422991ec9fb3162cd0e886f1ef21cbc98d90c70c0e4b92561c4131e6d1f7e5618b19166e0d345b6470d982e2fbc5ca8b291756559479b8be084af3f6439c983320d6095c926870d00f2073cc1b8f472932083a386c7890f0e1c34005844f0769162e4378d73089e11348f64257a0d660cc7ec858b2cae1f7c1c08739263614648a78079108a210c38c816704ad162e2c59195af7601e28a7c7890e1a083c03c90ef839e06b26b9c86f108e21143c49a888b173f64bdb87e707020cf4c198d7320d63f6439c87370e5e162c87784112b5200ec38d99f50a0612a4a1f914f22fe164c0518315077e305cd348a15129a4ac4be8517f97aa2f1c5c48b1d173e3cdc5e4514fa87e26744d08c43142a5cbcbe98ab3101943be39787391fb241ac3f383810b1660cc6b9803b21de1f84805883b0c2263ea877d8331ae641ac7ec884b0f121c34cfa820f035a01e22c5c58b0abe53049e24fd99fb241ae1b796571b2d3f668358fd90e724326926807904b6073c7d09499352141ae1c0906aa147173c5e84fd98e6e1cbc38d98331fb241aeb2b87e69fb34c841c0836f2926305c7ec902fa1462f42814d42917993f6640698611429056e24e815b092d284e509927728622e7a40ada0317e90286a4694cf102a2e6c5eb8b2f169a2da41ac80af01412056a4694f90b462052764d03931aa224a6b9c72f0019352694980789a6b5f2c03c4c87b0322b2c5cc4c7b8392554240ac81516252bce39b906a94bf062c31a473d8a86125c24a8137050e0182305ca5f15e509466c885431041056e15593bc801b09440ad8d7317a20034946415b84a22f440068bbf1a9231ec60c825102b62f84602860b0fd60cf41c78387071a2d1c5d581e90e79182e355825102b6003460287e523a2371c3054c7b84a2056c0068c0510ca1f8481e87e523a2371c3558b7d0c170e346438c7a84a309445e8800d177e167c5f797b525522d8cbdb860a84a32f440068bbf04a257f40068615316e093252dc0cb06f62b1ccfc946e84a30944205cbd1001a2efcafe88892061094660c86ab02b62f845e88c170b9e30ac0068bbf1756524c69a8a5b16fa102c12895ed30924b1c51083bf172a36fe4af85bd0cdf03fc908425182b600345df8bd117c2305c61585cf0d562eaca498d3514b62df42058c190c162d8c2f9807904a213642ce80c9001663ec7fd81c7039e1baa128c079070e3b24128440b983230145808abd14e23034a8d964329ae5f1c7908dbf1442131c1ed90293309094633782510352096c189840b061d19be33781ad038e1baa764c08100fe01e4a49977703566794a2184eb077e6aac9249aa12a35296e0ad8c05001a3064a498d350c162d8c60b80cb1606296c2f9859d00f2131456d84d90ad606aca6b87191819296e5e88be118322c0c1c38a5b1442347c81683bf288534d63058b63082256f40658d349bbf104483c460b94e22c0460b8abd175630645e8815b17c230142e78b0b142a2534c058b7d05e6003470245898c6e18f430585889857305c3f88be08a0f0e343f344658b923b22006cbe1001a40c4006838d08ca3e945fd4465801a21f460b888917de1724283838d02b630142328b7d18563cd460c87f705be118455e863f1bbe2d1c1a081bb15760f7456f8f578d6207a448c894b139e288410f922503ce27c4b164ddf801a0e346334c8383d20d04358917e9857003442690308a0f00341c68f3518322d8c130846516fa056c6028fa50fca471c5fd884d17de18fc2fb9025172a4cc4283929b07ca0eecd33810e8edb069c106450791a640945ca4465801a0e340ad906f08ca2d8c81e982301962c0c83c90b108f2377a232d38d05e6119400644f38206315a232c38d19ee032c6bd9474801b608c006407b8b922fba006cc2b17562d1c6418b7d00f62f847ab84110a0e2fec00684f30b922fbc4378fd4801b056c60286b10c7e104442684651b8e21145b1875b001913ce5a3815b180a141c5fd86b118562eac6418b7d1eae106420d841100f62f843f884f303d20e647068b63070e2f443b6902d077e6104187476d8c7e10445f0882916022af45388a15141e3aa4483893b1d1635f43ad8555109622a446685f313d640bc3b64e0d868e3832283cbab19062df47ab8419083630ac03d8be10fe22d1c1a384f30732056c6028b01157a29c432886db218e3af4bdb884d16c62fbc1eb82df0b92624c7808abb142a283c0db81b1128224ec5e890b90152241c32497a5114223c4466850723cd3d5e615807b17c21fc45a3815b180a320c5be81e9175620047ab8b6307ae3fc44a58d1f1ab639cc0dd8bfb0db6431cbdb884d2b4e3c027abcc2b00f62f843f88c8316fa13cc5a38bab02b630145808abd14e20e1c75e98b70fce2fec5f794b90d5617247ec924d249e6b4c7ab4fd980ba14747a583bf061e3d5e94d93669e9718fc0f483471022285450d89c51d5222cc50589c71afa11ac234855502e6453a03dcb4702b630146418b7d03d22eac1a38c2b16022af45388c192b7a01ec36d8db725522d8a6dbd9951fe101ee64195bd18562004a268c19168e056c6028b7d175613cc26d87d501a22c0455e8a7117f62a0c3b38769190a2d8c1c38be1356e18545e88db7077e0c3cd69929b00f601f4d484db78b9e5134c2486011192) (q (ReplayFast.packedGroup 6 0x135444484ff065e00ea506ca0d1eb2293456e8a990d92020c5cc95ed170a50a478595a516a2345c9bf8b9b162e57f47488deb166950a60418b991eb250a4cf38b50a85357b47ac86c928522c5cafe9431171e2e140419539173228347069a8f166957f67ac86c920ce2daaaf6cf590d922e2444387eb071a2c5c2d39039170d4dfe5c685a3171105b620d816d08dd28367ac937f171a2e540418a0d1731576e0d381d8a6ff33045ca50f1911240e27acd0f11eb21b6c5c58b89172a020c9bf8b990b9e576c8539383300a2e6ca1892a91595576e5c48b172f8a4ccc7accf5921e256945ca55b3a0d635caad2c6d5197d561e1bc9a08a1e343c458b8b9528532e242d18b8d0b4e4ccc5c350f1a1e22e6c8088b8917162e445c7863f2b0e2e14a1495a52b662e342fb9a9b16a24aa42cf8b950dc22e1aad9cb85172218fc5268add15322e5404188851732371cbd38b50ab4b561c5b5837b172a40f48909883110a296a878d0f127062e52878cb95170e2e245c78b912b4a169c58b8083173221b468b87e50dc60cf41c3837b166a2d44ab892bf21e156965c48b872b4a169c58b55a590da40c2ac3c38d28e22e52abfc6df302d55ceb028c3aaac3062c1b9849aaaa31b9474b554582b23be2a7cd53929f24e12a9ccab3173153e68088b9b10d22e54a78c7711c8617a470d96492e39533e2ab8299119152fe6a2803b0d9e68129bfd37f26662e329bfc5f727062e6a6c1c2d710ea11046c194a91b4e055c9bf54a988820dc424a549f85ae1614372897d0f961cc43a08749193e33e4aa781890ada42de85b95b30931526633b882728eb074c70d546f8c1203246a749f59b4a27d445e90cf12c220caa35c1213585517e3b4945e98af4e9c7588c56a8bf107c41951bda37a0ceaa2bc2e501520c0aa22d06b2452510ed448846a8632e14a148d17173550a62309317b3ae4c5c0418b94a7ff35b4891d1232c994fe60c1863888470b9c450889d119a108ccf053c583ae12ecb1a53c390ca21129dec8512d2137e61af8df895972b2cccb4db7867e36da9d1c8293091284e4008a12a6ef11849bb536f863255fa06ac34d01a9352e16f8d4aa6d720a4c3d536790025c4a9a6c82928bd4d2e00999a29d1b1af474652e58fea52fa95dc7d5007d4ad618c99cca34b682c8d252b182c264b22a5c54b2869182e3c0860aa4ff1fe4d3e49f38d6a27ca913c35524fd477e32399ec95df21645774c25a7fe30928c5c2ad327d3f66d0599fc994b2c7458f902d16592a6e8c58b2c835b67445d0419180f206b419b8335326e07dcbbb8441089651dc9e881911b0a510cbe58dd9158e2a6c65299f89537489c9b78c7d09d5064603c81ad066e0cd4a3b8fd908a611048ef80bb1536064407b952e95375ddc03c89ad1bb62a6a7ecc1ad066a0cdc03c993727a251dcbbb805d1fb20c3c8ef8dd9244f327425e936f0cf61ebc6b14fd9835a0cdc03c993727a20cd4a3b844b08825ddc09c8313080e31f48ef8dd915374dbc64e41ad80f203340d6844b19f606ac9a68f7e835b06b403c80cb1d26477ca4080cd0196165c03c8a9b108e212c9499539109a4ee49d1878716c62ca4170835d1fb230cc4ff8be1137e303254dc07928ee2a6ca9789ad16512a6ea9785a9135a2f420d6c07901963a4c8ef8599019a2f8c5958bd316ca2a6c0578b970ffe0b848ba952f00322eb41aa83c1060224f44ab922708220cc4a3b83a70af209040d681c90076140433884faa44f4d1c60a4a9b8632112c54d82dca3bf3e94702514fb526116c15c98fa9fb35c246034f798b522c92766c1c9046a08dc36f803c9cb31674308860f31f5334e0b5863498671f7436ec6b5168d18ae2bc84d109f1152e426949d24526b6a12bc0391865071605087370e5e305cc158737038a50fc05086dd253a095c397871b19a63e1cad4915f09b6152c91392bb23bd152e05086dd253a1c6c397873704ae07146698f87244e56a4a1f8213179a2d5c5e38aa516e22c745cf862b179237a43f882df02ea152c5078a1b014a22cc72c88991bfd334e36e929d23760e2c7d2915e838b028436e929d0426095c7bc87370e5e1c6c32897b71a3a4c84a4987e730560cf4ccc80790326305c5b18cd304b6453c5d59aa50389334e990949316c64afc86d9571175669a47668a15141e286c4a0894d19d222cc4db9a2108d611a40e0890b234d11f609a812b34fd02860508fd90e6e1cbc23e884d19a6524a23ec7370e5e305c12b872f16c611f4050872f0e364ac485386db35ae2d1c5948be1015e0d642e79305142a26844a08fa50b260dd42548bab0cf206bc93f529f801a2ca223ecfd9357d028638d872f04ae1cdc7ec929f25624ad497286db000e3e94c1f87e108fa0284244932d9f4201e2972c6db1a394ad636d8d1d29194ac639792a1801a637a050c0a117194a7e39b8fd904ae1cbcade8c17175630645388abd160230140068b63168e2df4ac781e91b6d4926c738c1ea39f473c5a751bb94e22af45808c17183200345b18b2916fa4cfc5d5986517a1453e2089ab92a893f6612b872f229e46ec8a787371fb2095c397871b1f0e1b6c0068c172b1e56a4a1f8bd123be47b62cf9868a3bf2d6c5908ba3015e641a8ddc7e70fc221c400683908c572f545ab8bc716e22e7c16f862aa36b688c8d8d8290015453e7ec82570e5e) (ReplayFast.packedGroup 6 0x5cbe2ea8d23023216f2a24cfcb0d9661229efc60133a93d9e5c9871d171d1a6e393872317f11a5e34b98692eda3f2c4008f670676614c06586c930ea5e4234bd86909ae1a5cbb68fcb100210449ef95c53126002c22984491fc65124429989b0d921b3434d990b2906370cc4090cd058227fc5048d1f11665cbc4058468b1373d9c34b86a0b12761a49ef84110d2e2004148820708a2111c7f194490d4262067e588010d9a6204364990ab10320046e194832b8a214c34b976d219a27fc4fe8a091c82347c67488b32e5e34fc405852d312e5ebac3dc60530f3182400558758b62642ac34c6971c9f3a1c03c46978d2e3f2cd21986930321824c4e469790023f2c3bb8fe31c9e642c4279a43019a1d6cbb686970d3a0cdc19d833d0822325451188ad0fba43342d886b9309a2d02c34c8011c9e642c2d5976c9c9f3f2cbb684db2672393c0af576daeda5d12c32ccc132155f5e6508632aefb15ec280576d9f9659be3658e84ac8321d4b2055b58f863dd43cc55afab5e5714bbe82f30c2a2004ada979120de59baadacfcb2b6a1b84bb654a18dc25282bb6c5ad2e8956d67e58d172fad56be30a977d10026754a4182e1079a0e649c28dc310be172455d81bb19ca28544a098652b5e0bccbb655af88c220046e182f31f960e64ad78a931a2e56d2c32d77d29060b841e68399270a20046e1885f33aa172455d81bb1f961b84364974515265ff2c2acbf70e3a300abebc8012efa0bcc30a966eaefb3f2cbbe847b2b895df640099d52fae5df41aa9790aefb5df4ba297d72ffb16b4bc857d7b1063f2abbec5c9079a0b841cc93852efa571442f9843300202bcc119790aefb32bc7e5576d9f9635a4426886d000d59bec0c977d1fc552862cf9744a35b221c81c4ebf9f963afc8c3c6c91a393afe5fc87ef1f962004a288a932f226004cea85cf238e5f140578ebf318a37fc4ce85932bea12a423d8585007646a275fca931f960dd41f195f49d771aac8d6935895271f5457a8a6515623f2c40094511d76400c549847b0dc65f045d2886d1fc65e9c95497c49d773f2c400837b300267542e791871d762e9475f94a11cee5ff275dc37b1f96601475d518786f6615275fc8011fc65db44298ddf1e412a4ea41880132162fdc7e59003230e07a41c6838715265f1475f93831fc53afe5d2880120062bd45328ab12ba236da549c80132162fdc5fc8a931d7e0dec1c398c5149d3afe549880132162fdc5fc8fcb33aa26fc75d91871cee631275dcfcb1002032cc418ac71d7e03e409980bb1e5e5f5a549c80132162a4c51089cf1002642c5fb8bf91f963aecc5a97c1109a21b47f19a6d1f453aee5fb880132162fe4bca8e6d30aa3f8a549c9cf12962fdca2880d11f960e341c7837b15260e1c5d297952cde5f143ad976d1fe221b475d5855b0aa3f2a8c3c80132163f2c8c38fe330ab21b43f2518797ee2004801990b28a2520c5fc87ef1f9651748c38887300a5e544e389cf1b8e631456f51879002642ca4586ab0fcd3c364459a43230e61524e6c9cd09aa3c34ba25861888a4f52786c8011a3a60042d2990a939b1c6c7e5985d0b3a3f2c70e807931de200438d985d139a642c0648f0d34f25d12c2ec88b0c0a1824c2ada4300160b3c3e1585389ae0334c778078b09f169cc0051cd85d24732c26d7911002613494e990ab09b30c426a98499e1a5d12618cc3100f1161e29d8586b053135cce55819b0522fa2bd7d63f17f21ca4c46563f8e4a1c74c454f0d8b4a6002783c3f708ea58fa6e1cf0d2f5e370ca41981932160d3c8018f072f9b3d9c5814f079b863c34a41981932160d3c80197cd2f5e0cf4a48871b346a2c0c80081a71e0e2c0cd1a9001034e4f8c065984908ea0c3ac24cf752bc637643765841b27a216cc14c71d17d9609638e872915fa315c6015819af9a5ebccdc94909b873c34be6949129065f141ad990b110e370ac00cbcf0e3a2f2aba2cbbd0e3a2ee2a38c88720853c36be6833d29222d2c7868b6706b651c4c854f0d96965f34bd794911e1a400c1a7990b110e371a786d7cd2f5e5244c00990b1e1a222c7ef4f0daf5e5f3478693e2aa0310f421f800aa7c74f8cd1a4f0db0325404a4897af2f9a6004c8593570e3660949cd8b031bb2518c0f085f30ada5d14786582581965ebac0cd7af252e5f32a80cbc3158e5244bd797cd3002642c7529500b003221c81e57cdaf5e0cf4a48980116962ebc1b0834706a6642c8018b6722422b1cbe65801af5e0cf4a489483303260045d25819a9065ebc19e94910e3a2ea4c00c361068e0d4cc8590032f8a5ff68908ac72faf5244be6cdc72f772214cfc57afaf76520cbc8835f2b8a5ebc80197bb2f22520c1b2990b29625242be2d87516b95eeebd7900329222d2c596835906be0d945b38baf3216221c6b257afaf5e2d2c1a68b2caf5f520c1a69791964e1c74591577591160fdc24b849503120b540305755b5122122ba2c6cb0af61f0204ac8750eee0252b97d599260e3fb2b89c18336215a8667395233511383e16992ec9b37366c3b38e0ea1f743ec1995691868a595e16f9224ac931d9c6714f9b85be0d141ef8f9b1a4558e636682d724ae1f14445912eac2310744d756058c02108441a55fd8316222c69d55ed87ae40b2a18c87b20713b0e3678ec3207150a61ba97cca6ff28345ca4f59a072))))) (q (q (q (ReplayFast.packedGroup 6 0x4f7a4d7d267042626bcbe2869710065d1484d95d0935f37844fe8ce90d2e571442e8a0518de1fb40b694511082366cb43945f141222cc4ff8d1f115a373c34d83d71e025fac4d784212f5e2324023946aa4cf37844fe8ce9115a1a5cae2884110020ddc1c190032ba25f147da96249bc31a5cae2885d10065d140b68fcb1002499c3728de0a4cf370cc9d4de1b0021a5cae2885d0b525e44420816d28a2373c400917b0fba1ab45588af51bc20ddc1c190032f4e5f126f0c8032e8a3f2cc0085a1303216142d497910072140c27b84c100ba1f544d48599017603e24d4c4d1007266dc07d80790302071c6f089a8a2f7200cba286972b8a200419e834b06ae400cbe2909b807266b403c4fed8ad61e62401c4db1002200cc24990a9f870b9cb5f42a38d220a8c3464f678842625a75fd2671021283643695df1ac646d2401c803309e5e42401cfcb10065f146e38885141a6002401c16d1526200c259980090071a5cae283d7108205b454986af1002200c80194511f965b8c0dd8de3b106520a401c4db1c0a136c34b8fcb1aca39dc4428ac7303267e4bfe469790021a5cc8588031fc63f2c4bac88712e9200ec0088010d2e642c7e5882910066064a5088010d2e642cc008fcb110e168c3f5838d2f21200e400869732163f2c401847b1bc5200e400869732163afc38e980102da67542e78fcb110e601440197449bc7200434b990b300205b47e588870e365e4401d85a72e8a1b842c28de325821f0480587989e5b0dc46eecddd00f11a5e34b9852921f222c16b8dc48d2f1a5c4874ebb8e4a3e8c8e18e951be937260b6945110825a1c6e7869b2f5e6094a128bf89b8b16149764d078baa3f0a420c16d30a91a5ec00818b1f96222c0b6871b1b921a5c35593591d7634ec92b8561057221043cc46979b9217cc0c58fcb11161a5c38d8801228667546e285852d423f8c7968a0f13fa40b465983bf067a341c6e14f2d8b9e1a5c34d8fcb100233a449d8831106a0a942de85bb0eb6052c2a8897d2f5e370cb974dc99f96222cb3f8dc58b4a5d1234bc8010d2e642cc2488010d2e642c4278fe330823f2c6e282cf35122134b3f890f921e5e426e2c84d10021a5cc8598410e363f2c0b6884f1fc637146e48d711baf483c0054dc9aa461dfc2c286ed0f85371640086973216213c7f198411f966be438d8fcb10021a5cc859841109e3f8c16b8d71109a002c22299752f2237142c285b12e8937164008fcb05ae1a5cc8598410e36213c7f18d710016060c4269a890c7535c62be964090571ac416f81bb05fe250c49e8c6f1886271c4158c628d2f2014426816d1f96600434b980515265d1438e8803141b167cc0c480398061abc2599805071a62d4563909b0146164c4d18c651b8e518234bd8011f965e4440186e10d2d25d6c018d631e59200ec0088030b466062401c80332de5f12401c16d30022004403880328a23f2c0f8900306ea0f8c34bc5a72e8907c616f8d2d255505b67e5880102da642c36481f10eee3f8c34b8851197e606234bc6972b8a20040b6990b1e623f2a34bc8010d2e400c7e581f10eee3f8c3ad816d3216452420e883312ea5f141eb922f01a6520cd47979092eb20047e5816d33ce642a0f8c80102da642c8a4869720063f2c0f88fe3141a221c44295c5303267542e48de51442347c3cd8974999f61ac5074a0d9f9620040b68d69321525d6cf397c483e33f2c400816d32161b2438d886d33aa1f040f89819139a2834ad797c5320a37144ba9790939b21b46b8855f353125d619e8fcb100205b4c8586c90d2e400cad797c5199e2b0cae241f19f962004c32816d90021a5c8018fcb139a5714bb6981902da3f8c3bb88ff1ece104c4e695c51f965db4c0c880102da3f8c3bb88ff1ece1a5c80182e710ba0d2c0f88971129a22b4a6c86ab1b9107c67e595c530322004cea88ff10ba0d2c0f886ab0fba27fc68f8fed0b9e600247fc8731ec61a9ed44884283e33f2c439871b0f861f0415e857d20126a647b3416daeda60644e695c510ba200434b900306963f2c38d87ed2ba205b472094d903e21aac353974482430f6c42e8c951e4228a409089748d4f1a9c26a8dd682db273434b95d12b8a2174400900322f6288c51488ad1166536435581f12e8a05b447f890f8b52600247fc06d2eda60647e585851b9e2734ae2885d10021a5c801834b2d3a1a6c9368c5511fe1c6cbc8817908de4fd415e82c12f8a1f14a41838309ee1a7484941f1939a571442e88010d2e400ca6c86ab069616c4866984d290505b67e59449027e690c6e789cd2b8a217434b95d11002400c1a5917b145222ccb4e869b24da315447f88bd121e288c45694d90d562534bb698190cfe1c6c2c287c5057a05b4237900908d25c2c0a18f67077e4a1c17481e103e24d4c109800b05926682a24cdcf139a571442e86972ba22004801834b22f628a4459969d0d3649b462a892f11fe288c45694d90d565db4c0c8fcb0e365ebc2a294492e8a1a9e2c284d5119661a43049a430d4e002ac34c58521d2353cd2181573379512642e85b1219a05e49efc2c508dd45ee4e686972ba2571440090030fda21746708d3f0d3645ec9ef97aea2f7273434b95d1192a1d6c7e5876522f643a4ba249cdb0a651244e647ad8306222c3d68583349561863069860b0a76064bb6c5a13001) (ReplayFast.packedGroup 6 0x388455d8a15035e241c323867718161e7489f53c385be3dc279fc2df1bfd12ae255852e840701e434f82030d41372694f821928ba306210ccdc9182e4a7c10c91e52891372610c8dc91052513c68e944a9b932f4494f800d2a3608646e48f3f1eb2636a79fcdc906ea08643f34dc997a24a7c4148dc916c602bc4008c0d0eca2c045388abd2a3645245d591bb2f620f5c1aa8b9517c2173c8169843142a1f441728941244e08549c58b469b932f4494f951b0eb6372489f98da9b932f4494f800d2a3652fcc6d4a9fa03a4a7a10cc2192a361b3c9504a35801a637210ccc19031a086436d92808433306410c875b27863cfcd1184431756003454f9451183208643ad93c31e7e688c221886525da4dfca419149146a1b9c3ef8c05168e37245be4a9f84321d6c60c8f3f3446165454f5483983208643ad8f3f10ca51deb8a9a22a8d721946b2421984324a82940d29f093e2efa51ad29f18322efc0c6849f8b5a2fba10cc6ab0eb6452436786db0dce546ca288c1729222fec0068c0d18322d1c602803b0ec21d7c0c68be104322df40f4849f36124dfc930977f16c5127e5f785c9253e2c0455e84db2b522eac4068175142a28644e28ea9137a19946be84a9098a127c26684fb131615c445485f90c3d0866367951b183206345f78c1717c217243738b470db6303494f8bfb29221aac8a4984b2b522eac406957302ea0d7c50a8a1b16c6271447488b306de49a40d78313061e028c1df8a3508d60864208928101c1518661a8f3895270dbc3588a92a7cb28144fe8c6f19d2560c72e52ab974e2ad457c8a6916f25724642526b819641e4858825b2c7637649f285650e311cfe43d873ea3270f3495551598ede1c4a80dc4af0cd13f6e04081f5292d38be1ee9159231924863698e2e91a311041b9818b2ac2125c14282db240e5c5219cc3fb02b60c3a160c3530582107c3b28338842b06c40db8353073220046158b0114e22af410a85d30baa43fc45e8511124209241cd8a2114522764459870912c21084935439bac0a23244b0839a842b2c045388abd00422df40dd8bfb036e06bc1a9846107321bcc4008c2b05e63c0450a8a0f1432286c4748ea9115a33a449d88b32c0a406c089817123264fd446882150432086c20880ff2cd203843ee80bd182a0cec7b586c3040e19dcc238fdb0771406e1e185bf0b76041c2ff901aa7c34a7c9f0945d831a5126bdf8beea7c34dfc5d58b0114e22af494f8c192f622f429efc80129260634a5c5373816a0004bf15361b1c24b843e253538b9258ba038c05f0e9601c250eca1d33d1080e10193e0a5830344041929ea0b7416c58992c116ad4bb64218845089a688a960c5a916c946c60f08aaea2f76a248d8512989aa685282dcb571626416c2d38b54a0b70e4489487e69f535de46f24d738b464a7a437d02f161513be9269a9c831b13bc0c6858bab4a00320c6d37309de5edc36d886f20b656940c6858b1ae656cc0e294c128fa6a24ace418d89de5edc36d886f20b656943038fa9031a45ecba19360831b181c27797b70db621bc3f2836f03193ea64378fa9266d499e03f94da98e30ff4521478d975e2e046048b4b0c7e31c46d046eb8572542a277d26710de181c3f286eb09de01fc2bc8ddb334a03ac9b999f289df1bac30397b710de01e44239373292a51dc27746eb90de499cbdb92c10c0e1bac3c6878b360e587c00546eb90de499cbdb92c10fca1854375838504994b06303877f0efa1e94005863b02b23f52933c86f1fe945ee42494c12b3931665d58c59168d448e4228843089a6a22801c18300153f2e2be99f29f5321bc2258fd49d2b020c6024de3a5a65d526f0d88f1025373e58f80af178d37260f488b495ff448c76b48bf90a228545118fbd117d2a4e57f89cf144239b4c0791c29467270cb3848038dc61f9a34bc8011f96200cba2854f321628ccbc88de11002153cc858dc91fc605b4519979115261c7457e8ab90d2e57146e78fcb083a3a54be28c851bc53a56400854f321628ccbc888032e8a3f2c37092a89bc31b8483390029b9320042a7990b10065d149c18fca94676004400854f3216200cba28fcb0b464cccc0c469bb3de1e622a7c8010a9e3f8c7e598010b426064439860714ee358c34d800a90830af43e3469b9002153c7f18fcb10e6200cba285850b5218ec0c097908a9f1a5cae2885d10065d14420816d28a23f2c40087ed1bc227fc50289fd1a3e31bc674854f0d561b946cd99d5290658145198dc88a9f200cba28fcb0d3660642c28de1141222cc4fe8ce9140a31bc4ff87ed0d2e571442e884102da514438d88010a9e520c6e1935924ce366c6e48421028e3254237875b237d153e34b95c50a9e0d8c8bd97908d37210434b95c510ba1fb46f089fd19d2517c4ff8d1f0d364a8c4d7968f2f5d26be2108fa88a9f210434b95c510ba1fb46f089fd19d2517c5028c6f13fe27640b694511b9e1a6c4d786ad17f22bd4a2e872523863e8c779842124ce22f4bd78e951242153cb3b8d4ca4cf1a5cae2885d0fda37844ff8d1f1b4a60024d7c21310821a5cae2885d0fda37844fe8ce928be28244598a0518de05b4a28869b2d0e366c9338421135e5ebcbc8804700820f6c0b89ac4a4cf210434b95c510ba1fb46f089fd19d2517c50488b31b9e1a6cb4e8e4124da3154bd7892f028e)) (q (ReplayFast.packedGroup 6 0x50fc1e488131dae2144bed944f155a29849798dc0846708cc6ad83cd05c222243f188031f220cf41c58cb5035e40846e786c320723272810c3cd05c20c0465a82f3152e427caf74f9184661f8c44483cd05c24a0c6e790431a3e1fcc1e68bd114e22af42e796769b9f2f2c8618bfa90075ed4364800c8fc722246ad87e320425ed23f1cbc7079a0b8458f8dcf221e0c0459e833d0fc508ce02c88291ab6347c1e682e12c5208cc5e38bdb17420f244448803163e464c8878b731f222cf2401d0ab2f690f26400943f100508ceb1480592d062e7c5e58bd10daa0f245b882331a3a2f22b41c0591052356c68f83cd205a37049ef929f289e464c7928b7c9b830f3468f902d109a173c1708dc1174a430e68f902d109a356c23d8b41221e430a6e0cd1f079a1fcc409871b1ab61b5433b81af1b823d12b14cd1f0fe60f34400962914d22f3455a8bdd205259de40992f38e3a1c9c394832f12b2356c3f983cd05c25c0486e86430cb240ec12590f525e558a63f982e1203d200ed518ed680b3256468f87f305c2214c64584170e36593412096771006194434b805922b2407c5e6405988c2356c68f83cd05c2016450f902d1ab6347c1e688012c522f64c5a8ca49007347c64582e112b2105c4298fb7161614b41978d9d0236356c4018cd5118a278c395964d20671bf4795c7f32065200eb3b833d06a6200c7958b40900759dc19e8802acef0b846ad83cd17a2287c94f5647961a063457856258d9a495a197c32f15d11f6e42d8ce4865f347c3f983cd05c2587c4098ed7065e2c1456f87db15ea589457a8b010dae58be2d28ae48fb7356c3ed8ff2ac4b0cbc58287f31a3e587c76b83cd10261c6c6ad8677035e1f6c7a2432f9a3e587c76b832f15e2168c42f8d73159a2b84c02859f15c90cbe68f961f0fe6019c0328063008a010402182e1031a2c345858ae116020cbc7818adf0c7e2bd436a8d1c865f347cb0f818d161a2c045858ae11ab60f3417086c92f6a2b34887832f15a1587e2e78aec8963196425845298a5614a440955d18baa348aae2c2cf1116062cd82849b009e4fa2adcc05f00b617c2ad9cc550a4a14ac8f38592ab3b2c0c80090789e133c24406559b878e348aac7ce0d169a0d6c60e54c597060d3c5a65493a4f601e22a9c4cd0a9a154c2dd54498c8a0bb46ff53a383fe08da75dc0cb2819314eadb959b06692a8ea808aa2905f1c8c75d4219a19256cca2490c9105e2f447068bab292600345f08c170b9e4b1c9bf8c530eb60864d4e83bf07de4e8c1b78d852536312a629cc171c1a4b1c9bf8bfb001a3b2c76383bf353a3032417d0c917a23834a248bab29264c8455e8a7116022d1c5fd929f17c2305c60286b12bf618fc1af86010bfe173ca309265119222f4a6295bd105e314a932c1e70ed2107c93254618e4e5184b4154c582e20f6c75f4c5397564eb49bf836f00f2314c93890d908226aacc4c83bf353a5242a53d271229e4362a24d1c70429432601590c7111208568d18bd080571b6c006802b1f4a0e4410a8e8510df0284a2442159e7e00ac006803b292638348a490c916c6305cac78b47165253145e88be11756303460282c1015e173c1eb886f0c8e610c50a82e5128208549134dbd9b7a4c12a24c677289219d2015ce0d005608648a486db1e7e365c006803b21922f445f08c170fbe524c2e78b47165256f45be8c05106662640f48a2331f226844a684a926df0ca406b8592a1931b6ccfb504b9126431a015c6db1e7e633c36d8f3f1b2e529c00687df0076524c70690c9190e1354352904b005616740f0875b017a4dbc5be50c98db6003401d95831b2e4322ac1c57f0976140aa53c0a10db652368958676a89328c425d950a9e7f2f4479f91a39ae62fba838d7e90e6e28c433a9ac10e2d3cfe36d91e49d935fa439b955b0cea299c25d808114c6542a706cc191c1a3b245b494a70db64aa479f97ce9d93529c7648caf17613b260418c1f1c1a529c26d8f3f17ea0f5c40a93210f362854b238b2f305a0b7ca244e0da94e3cfc5fa8bd71c1a54148d1948d300a41c2706ce0d1e7e30045a6959d16d2529cac18bf52b722f5c60586b1161a29f456488012642363c5d88c19300a5f3a6c7c1bb06a60f5c78095731576285439482e505c625046c792329c1b2d34600959d16d23cfc5fa8ec9176230640418c1f2bee2f5c40a93211c1a2e0c99c90709d93529c3678f3f20721354443887d1d923b0cd77559da94e5674ad9d8f5297d567679f94a71802302c31f959d2b662e0c5a681e917620d1cbe78bb1070e6adc523937f205622d2ad9c36f2b3a529c79f91a3356d5676a538caf18315416a8295f6a94f529c5eb550581065412a53cbc5294e3cfe60c88851ad256cc5b48c1901064c8460588852b3a2d34ad28c012f06630c0dd863f223a270481e8f3f170556ce5eb8c19110a56745e28dc7318156be38d8812920324040bc55a98306692aaced3331831560e8d18c1eaa171c4c38b85670a31316699987e10db61b3c9bf818d20562fec62c8b62a9b71a940d59324a9730ed4cec9a91056a1a82a50c3b5292b1124223800aa90766943cc545d80be150cc3e5449ab4a601436d8d171762020cafb944925522da2a24c6db1a2e2fd404187e1067e0f5ca24905d035e680c9908abaa8930f5c19f8bf501061b6c8a48c133406) (q (ReplayFast.packedGroup 6 0x21dc3c086a68847074c624842319ab21dc8fd8dd6884701342118c0c9893074c43b8a7693cb04f42b0863888470f3468f87f30846204c026902e884701341e68a71157a2f84170832f0fe61c8c6f141999a3e1fcc1e68d6d1c5e2042026c1d3065e356c68f87f3079a0b843818d6d10221c6c296819908461bcc392869718923fcc66a83010746661402689e5208e42ac861caa9205a2a92855c7f305c238bc5e380a9137326e456f50478e4a14b43f9934e9fe721cc179833d06b6014c16b86d91ae21f0c3bf800b088a4752717c52d065e1fcc1e682e11bc7278456f4c499a3e1c0c3f983cd10220164d224a4f9e866a220cccd1f0fe60f34381881100b269146248d1f0fe60f3438188111ada14b40e98873065e25646ad82e106ae393456f8cd506020e8c7178ff30332230480386f3149e193437e8697074e0eac20884130132228455a8a950eee1b046f14c49879a1fcc68f8703102220040d649e18fe6193c3928c488e07074c68f87f3079a1c0c38d88130b8621cc4f0879f338d32d665a8ac09f231254a13994c9e6b5cc43be900323e531ae5e585cf17b51836439860d10851c0e02c82e10e0631ac3bb8f9118d61df43bf800b0eee1c0c170885d208e111479a5047a68e074a821cbb5204316c458f4fd390e65c8279aca4f174d30e65608a751871373e5f1885d174132d642e8a9c98d7074c4f0c8731fe91c0e0e9887300b2108c8508c0f10ba2ea2211c1d300b2356c170839908461c0c6078bf92e3e2d14b5f86cd0fc76184786470383a621cc3b886a7a09a110c353442383a621cc02c8d5b079a0bcc21181af1e8a42ac4398c0f0e060d740c58b268fb31dc4389470385e6303c1ad834506ba014c5bd8b27088234ea211c1d310e6108c222844300166a246b8857d08fe18ea211c1d310e6108cb98956f10921df44f0867710e6060cb0d44238c0e074e02c89591ab61fcc1e6880105c21f646e78d5f2a1e1f8c5f88be903a6108c3818bed0ee21c443898241074e1044810956e8e07108c6ad80590fc62fc46e78d5f1002543c3ec8be903a60b848348a4f17d5108e3f18423167e356c02c8bf106b632d40d890470fb22fa45308aad1b9e3cd4400950f1abe0cbc4af89591a3e1fcc1e682e10e361cbc4098fd30ba639ec81d83a92a7e293c56f84112ec61c0c9ea85f30b81108e02c87e317e21f645f48a61155a373c79a88012a1e357c426832f12b2356c68f87f3079a0b8436c82d7208610442228441088659346ce976718d6040c08283450a8a3dd465a871b0e5e065c4098fd31cf6108a821c80100b2373ca878d5f0fb21f8c5f48d5b17e2074c4268d1f0fe60f3417082f320860c04861871b287e204a861c2d70db2495c7ba877f18d62f24cba8c74a0870b5c36c884d067a0d7424d8b21030a31420e9c84d079a20041798399035e3d141ad834506ba014cbb38b2105ae074c22094a9329634ea3f1c0591b9e3cd4400950f1abe21343ec8d1f0fe60f34179885b0b922ff4409871b0fc6410c60790ab8ee21c4c51890618db2495a821cd1f079a1fcc02c8dcf1e6a1724409885b1002543c6af884d0e461c9483080591b9e3cd46af884d0a8a13cc208904289e7016453a8ac1065e2564b268d9d048a040427947e39a3e0f343f980591b9e3cd42e4881310b629d456088012a1e357c426832f12b21f8c607872320c2151484f84112c9a367412281010206589a84fc77d0c1e2122830d75d2087211c422877f26891f8e68f83cd0fe601646e78f350b92204c38d87d910b62ff4400950f1abe21343f187712ade1c44810c56514ce19ea7c8ca4f180d3cd65f1885b17b1373e68f87f3079a2004a1f88109893256473d86fd1f211f6668f80590fb22f8c5ec885b18911f666e7865100b2347c3f983cd10023cd4426950f0fb2216c2e488130d2e1dc442287e380b2358cbae47d99002016479a950f109a356c68f89c30fe60f345f8902110261f8c0de8f45068a1f64bb38791194e11047e992192ec51f8e68f83cd0fe6408440982e10fc63f4c3208ade8fc7298468f83cd0fe6408440985d30baa0cbc46088dd118a24a445e85cf00b22fc455688011e6a543c6e789591ab60b84379877114965d9c1a2830126e624443f150219002016479a950f1b9e356c5f8971f167e0b5c5308aad109a194419789590fe60f34170871b0d2e1ca439387711496495c3e397670dca1b34897834517d61c5465a905f048206d47c8d03b07553cd66e7865100b2347c3f983cd05c20e646b6881119ca1a5c80687711e6a3e445d14f359ab61fcc1e682e106ae3cd27c8cd5b14962dd41a28f359fe62b7a6e7c0591a3e1fcc1e68801073250d4408900d17de1f6c5f047e3a3a62b7a258c27527b212c202cc0591a3e0f343f18e0d17ce2f5c816884d18321b8cccc87ea8fc71f8c4ac8d5b1a3e1fcc1e68801031a50fc4098ed70e361a5c4268dcf23461dc4422841120c259326e7c18d17a25fd45e5877108f6292c59d8b7106822a5a6e0d8e5261d1f8e6ad8d1f0fc61f843f3884d067a35b465a871b100706bc33b47e38fc61b541cc93e08fc70164c438e0d10e23cd43f0838d0daa1b6cc6f43c980da0422119cb1d20420d6459d405980b2347c3f983cd100208cc0d68ba1173e204c76b93df1b8201645288a9d25e508ce02c88291a3e1fcc1e688010466) (ReplayFast.packedGroup 6 0xcbc05280151a3e0f34273c8111ada14b425843c9814a347c4278d6d04ea1fcc1e688110a5a00541978d5b2e3e0d6c1d19047200d092e30a80a5002a0cbc6ad8d1f0fe60f3417086ab0496213c6b688110a5a09d41e4971f25760d6c1d18cb3200e22b42dc43c9909e0f2458f84c9814a005471743c9814a347c4278d6d04ea1fcc1e688110a5a00541978d5b05c20d742d48f9f1c5e4462125c36700b21fcc1708b2b04962d2436c86cd17fa407c603424b80b202945f186ab065e356c68f87f3079a0b840dd835917fa3e7c48886d70d8220145e08c070a52174c01a88130a4e149412584c90bfe1d9c2ac898d09cd092e02c80a51ab60b841e681bb17fa347c3f98be3065e0d647cf8911100a174c409871b035e1c8c607867b14ce06dc00a8ac103621b04603905f114224944ac824b0206227436b8bc1006a1aac4458a8b1ede30e4b26829105261da4120800b044a1c540c189170f4a33a441c85f30c750d9e02c8d1f0fe60f342a28367079213cc4098be300b22b040528015065e25643f983cd05c217542e9882d075254fc1339044905b174c2ea80591582029419787f305c204144028b490db21b345fe8c07037a5962402cac1002a06ec87f8bfd0d82417c60344f3911615f41b383c913720164595854500fe356c1e682e1100a2f8c416810109e61c9c5fe86d9169230b68878bd2905b257c4ac87f3079a0b841d4882d0b7913ce05282750e3601645608015065e13ca4dcc0591582151403f80a5002a0cbc68f87f3079a35b4408871b0a5a09d45f185d509e741142798c0f200e6ad40dd87c705ae2d221e4c6ab0a8a029468f884f1ada09d43f983cd102214b400a832f1ab620041708ca506ba16a47cf8cb3154a2f1c822905086cf15f44458d1f0fe60f341b3884f1ada204438d85c30f8215b431943678afa222c05281af00b2356c1e6880105c20bcc1cc8b2b17a602bc887919306022d245bf833d05ae08fc11b87cb007a3e441988dda814b013402c8d5b079a0b847a28305014602941e491d5009a016417083cd1ab63d1418280a3014a0f24400946321aa0d9c5a48341230a2dfa4aac57d2cfe28042b685c32b5e1f021b3c801009a0164052946321aa062c1b382e10fe60f346ad8f45060a028c7f983c91582213419e832f12b2347c16b86d91a76254c208964d1b3a045c04c895500160ae4c0687c3181e1c6c121824712d7204c5e980130bc226e44604955831625ac69d4367809a016417083cd1ab63d1418280a31fe602941e4880128c64354426833d13860e641b38b7f06820d0c5a48b2b05ae062c24d94e712aa25ae0b193b092ab2cac0c582d70936028c0058073057225ac4aa93b092d72cac8498bc117fa2f4ccc58ca90cd61aacc09495597fa190431f8c0f180e25ac366982886cf0b8402c804d079a356c7a28305014602941e48bfd1002518c86a836716920d648c28b2a92a7062c1d59b0486cf013402c82e1079a356c7a28305014602941e4836723a9236e16b950109363e440c1890f001600f4c42436780b2013405290d51fe60b5c109831905c20f346ad8f45060a028c1e48ac108c22004a31884d00260cf44ac89c301a22b9c0c59b0506ce1044a80895312aa36741d588db022e026435586e5016a474c6548bc087932004a3190d505e60d7442794bd230a2cba1d5c57d1eea1f247c0804f23e502966ad82e1079a0c140098f45065e256468f87f31ada20442968125014a19441e488a7200e23cc46f8c2d06ba2b7c37e83a70756052c04c902f021130b61978d1f0fe60f344088d6d0a5a356c17083050026029432881250792401c026805912b230746168b7f15be109c7db4c2d85c201641e68d5b060a30b485591d59656468e0578bd2985b013402c8c1d065e347c3f983cd102235b42968d5b05c20c1400980a50ca204941e490071e8a0cf420b83532f8e2d246168c06a157034418c804d00b2307468f87f3079a20446b6852d1ab60b841828013024a0cbc1e48c5512aa029432890071e8a0d9c823cd1f1ada01644ac87f305c22b7c01f8fb78dfa59321e4cd5b05c20f341828d1f0fe620442c783c899cb0bcc1ad8053068a42aa1e4cd5b05c20f3418287f312b2347c6b6826b075602647db814b082220440928ff31e8a2004179839907920d6c726834506ba014c05a88d911da0424672904721572dd45b695fd2ab1411e58e8b9f287e2b9e16b88a5911655821e4c05917a502966ad82e1079a0c1468f87f3102204946b6852d00263d1402c832f15be0f241ae80a515822ff48e996c087931fcc1708adf1a3e35b434b86f31ab60f341828811024a14b47f980131e8a013402c832f12b20bcc1e48bfd15623004803835b2a2209ac7db805334920eac5fb80990c96192445188a511e6237c4948ae7205f40b405a43c99a3e1fcc1e68811024a35b42968013065e256417090e321ba229c46288f311be24a49b9824b0b9e0f227f9c3cd1ab63d1402c8c1506ba2ca41a28b7d1c9a2eac17083051a3e1fcc0268801293a204405191852b4d0f2668f87f300a235b44ac82e101522b7c084814b07912b9e214842b15ce659a1e4d64d1b3a0f245734e2f9a3e1fcc1e688110baa35b42968423865e0b84258404d80b2347c1e68801009a108ca7a8de397c2375e8168bd0896312c456f4cd58c0e21dcc928cd49893)))) (q (q (ReplayFast.packedGroup 6 0x13241f88d430a7e386c2f6813b29251326bf487370cea556c76485328963084c0d8842320e22bd2211cb010362084c0418b050d760f24426888115c20d840d8808b010e1f745028d2f044a078485943c98ede1cc438987110f861f0455582a70a620b6462e8fa68747168457441b183622c143648b0086cf2bc42cf8ae884cf09fc70d424b811602242098466845f03349ee421796062b320f2d6d315c906c6b698ae50d962c020cccb2f009a30742d48bd6824b00fc1ad915a823742440f28d7d0aaa1332052c0a50baa174c46240a5902220341ed8727118901661688060809b306470686e333321f9a01fcd5b009a00fc08d958f00b242ec5eb4059824a356c1e682e1009a00fc08d8059183a2d34b8f80a520c60bcc400954318322b2400a832f12be347c3f9819903622b7c10b9a551025085e4f090068363222c17985d3102614945eb95030b7617cc2d2967f17890666026803f17cd049602c82f31002013401f8c1d0236550c30a8d5b079a0b84ac78301014a2d340d890632e3e2b2400a832f1a3e1fcc86a8bb11ada20442968125114e401c4da81991e56179432697a48237013402c8213023608bc10b90d509e508be08d8213009a01640528015065e347c3f983cd10020b84a3184e6842f013401f8c1905ae046c02c8c1d014a0cbc4ac87f305c20bcc445822f067a0d74a5e8b2f15ce540420889532c9a36740cb826717ce041410b422f809a00fc6ad83cd05c20c04117804d007e30641258c010db20f3405281af1ab60b8418080a311160b5c1d1424b809a00fc1e687f3014a06bc60c8d5b05c20c0412580990146222c16b811b065e06f40da821706ce2cbc1d1c18b071257f44a9823734c201ca1b3c2e100b20134052803f1832356c1e68301035e3074b7482d70dca437c117424b9ab60f341708301009a00fc60c89590fe60ea420895fd045f2cbc0578bd6842f084c564801513861aac36c86e50d9a30045e28c0b1132417c7328c4c8237013401f8c1900b225646ad87f3079a2004170811b109a4354a3182d7042e0c047298117165e52cc1d44217809a00fc60c8059023643544009463183a2564179835d297a2cbc57384111b3a04045f3411b809a00fc60c8059183a25646ad8d1f0fe60f3417082f310223a0c08d83a317ea0ea41ae957b297a10445738b2e807f013402c8d1f0fe600fc86a82170426092c028822e842f085c68f87f3079a0164026803f21aa20446ad82f3202e0f24294424b842e347c3f983cd00b2013401f90d51022356c109822f07460d5c5cf422f9a3e0164026803f21aa108a10bcd1f00b2013401f90d51ada1fcc1e688110a5a029413a8015065e25641708bad082e59346ce811b118a278c56f82750cb21bf4395403f814a00540d7804d00b225643f9880105c2092c10b8c15007e2134a31818b09622d2469d84112c9a36740cb8267045e2ff40e089090b7213240c58d3b05ae0e2436c823712a601cc09f88ed1582226c1b38108845f256402c8c1503162d2469d84111b3a156411785b982022f8a2acc9590822367402c84c9820a2f8a117c0a512b2016460a818b169234ec208964d04ce3674026832f1a3e1fcc1e682e10732132411781670ab248c440945598e4e1562117c18b169234ec15a838905ae01cc22f8953066208bc07d44c980b22d241c480a5035e305416b8ac1065e347c4e187f3079a0b84849823734b22f043558c0717c622644168e650ab2204a258c213079a347c1978059014a092c10b803f109a200402694630376356c17084b1067a0c04051895906e62dfc57b8117084e59342648ac70482026460a8bfd03161fcc07a85b9181e1cbc0649ab50e2516e60d881b71582347c4b586fd15bd13265fe818b182a1fcc2c2967f0dae255485f85c310261c6c3e582cf30f112c602c804d014a092c10b8c15100200fca3181bb17fa062c4268d5b1a3e1fcc1e682e109622dfc1a08301014603dc26485852cfe1b5c4aa90bf2b8a6b1a264c213158e03f2258c059009a02941258217182a200401f9463042606ec5fe818b109a347c3f983cd283e3a94563967f0dae2554c3c403f842e092c0528015065e256468f87f3079a35b440882750a5a132401f964d09e606ec8199006884735b43f983cd102214b40528015084500fe05280151a3e35b43f983cd102214b4197824b042e132402c82e1007e12c2264c059182a25646ad87f3079a200417082f30732044c2ef811b07462fc41d4833d1116062c2089574842f092c23089591ab6347c3f983cd05c20bcc4278811042e13242ef805102360e8c1e483a900a6104416b8ce5114a2f22264c84f079213ca10bc84f042e13245f0424b809a0164400824b293a30545948217099216a4402424b80b22004125945b0b72023410984c9163e16bc5ec48059a3e35b43f983cd102214b40528275002a0cbc6ad82e106ba3e7c2d791188b73347c02c88010496516c3f983cd201a2042293c3712745092e02c85271656092c02c83cd1ab60b846164367a0be39ec6039087181d092e02c85271656092c1b3880105e60e645a4880516fe0d0c2dc480591160dc446d45b9879a0b8402c85271ab62cac8d183008ab30054258452784960d9c6ad8d1f0fe60f344008399109e20441e485270a530e8c279452791160bcc19e955911b6014a279c7f305c2) (ReplayFast.packedGroup 6 0x1140d88f030116021c1a0979a862732bc443903102bd087610b8ae1043a2b948e38366843b0e041f1421781160224402831d15aa085c1af8347159a2b645748aed043a40b450d88b308da1044d1a421d868e2b641af8acd067a06c410983bf1ce256740d38b02842f0c7456a88050362084c10b97eb2d3a0efc1e3841115ba087456c841d141a2c3210ece7121b2069c1058081055e528210bc31d15aa201403180650086019c020804503623c0c045808712e225b448d8ce9042e1aac3588af51a2e2c341898d97035e2b640f4821c8627018c032804300ce010402281b11e064174c468d971b962b6210bc91b11d22b5403180650086019c020804503623c0c04580870112434c11281af03c207a456c836f19860c4c05e80a301c2085a18ec80500c601940218067008201140d88f0304260bcc1a983d72fd625c448d831d31161ac48bc431d88462bf41eb8353100a5fac4b78d1f12e2250448d880100c601940218067008201140d88f0320ba06bc86982ff0d6e1f3c572831d1e01108e1eb8353100a5fac4b78d1f12e2246c400806300ca010c0338041008a06c478187ef0e561c6cb1f86d51e020c7457286b71006434a18ed333287d06c658081b11612010c022806300ca019c020882d3116236c58286bb063a06bc109842315aa0d6c258884d0f2924462d48ae8884706c4584882d11b62c1418e81af0846139c57083a315e24dec9f9442380860114031806500ce0104c4586bb084612c20d8c043008a018c0328067008220b4c4588db160a1aec18e81af03626234045808712d649a456a89cb123e434c110834f06ca078410b8ad891b706c4021804500c601940338041105a62345808083161258fc6b48083161206c48a4888733ce2b843958ad4905b2c0446d8b050d8632fc46d8b05131a0c740d789111e162b544b9882c931b3c2c56a833d06a64a0c4438ae0905b2bc44888b0d105a06c48a4808b010e08740f08f050eb63c2c56a808316123cc457083d72fd625bc4b68d1f19d23f34585497395e22c340418b091232347c7988aed15c2172458549118d86345a46dc1e5063a196626a86c52eee1a920ecd76903b10c760218067008a019402080630362623418e8ad50cb22c1446d8b0912d6244457a496b86b606ec35d89f71aea434a488c659160a2c0483489110d7e2b9457485a115e216a45668955a8de690c89f49118cb22c1418e8ad506b6236c5848b010d82022c0438911140a1f74659885d161a2b843bb80950d422b740f0803f12320892488c71b03621964582831d15aa0d6c46d8b091602022c0438d2f044a0784b698ae515d23b14586884f0086019c02280650082018cc4687ef2c3e3c2246dc31d15aa19645828b0106b6010c033804500ca010403181b1311a4504c4581bb0d76190425890d3109a246448b89c30cce1c6c46d923910422bc41f5886115c1236e0218067008a01940208063311a19043fe8adc8cb319642aac5551611226643290c88cb306c48a4831d15aa010c033804500ca0104031988d0cb21cac5708f31160120b658086c9109a1f82395c3d706a61cac402c85f10a6591a395ced92fd51966033806500c60114020871b2c7e1b0c33b455581062c0218ec31d160a2c0404199e71611139e42e855516110c7618e8423869e0d841b28ad915c22b34197c3a315e25b4c9cd8ae4863b1f540218067008a019402080630362623404580870846139cb698ae5065e2c2432c988b0d7619041d289ff140a282469788b3044a4fcc0f0808b01122c0c56c8aed0ff62b7c173831d15ba11bc4698ae08cb34fcc36285b9816e6b2456b432fada62b9427381b10b722ba42d08af128de2bb42e7832f227e690c580432f8086019c02280650082018cc4687ef065e622a2dcc7d527e5139e42684e71612213c42d8b0d16022bc4279c7771fe9139e3ea855515c20fec273830e8847108c2798b09062a0fec570855590c22bc47128b0089e71f5442e8ae10626139e1bf93f288471f5404584230d561aec35f8b0115ea2b949f9924b0cee60ec1bf836d0e361d04a6e8ae115b22c247698adc884706c42118b09062a119e1df83fb15c23554bf544238086019c02280650082018cc4687ef0fba27fc68f8315077e39844078af50e3641a4580432f8d2e1aec78441b188462c240d8832f08ce2c14b498b0503ca4fcc26a8d6f28de689c9ee859c896312c43ee4467b3ce2c02197cb0109ce0cbc8438af4865f16e42aa8ad50ede108c58481b1042642ccc7081e103560824279832f15c20f5c233432f88462c240d890b303c213cc48c832f15ba34bc5028095086a4fb45868559160a0dd44438d7b0bcb3f5c8fb44679a5e25cc045808906a65fac233884d10a610444228b0c8b7315542738ad500ce019403180450082010c843988b04fe0efc0d8808b011242cc0f08ae309e60ebc69789730b722c347098d2515c221341a984708b7306c42118b09077e42cc0f084f31232347c3b78aed0b722134428885315e22b84d2883e68b7340b4574455986b6213c1d2455583621dbc64b870b0e2513ce0dd808b010e0874110835306b60d6435e8ae1160a2b34c028ae489cf084c51884f303be0a2c27345298e5e4562279c213146206c42798509160113ce33984e7a2b22c02258ccdf21a5108e2118af503621cdc33a84b13592)) (q (ReplayFast.packedGroup 6 0x135478188e913730b5c4be82b7098526d658688ff2c5d263603c81a70ced05de0bb81e492e715f47c0863292d715f4005491d906a20dc3e78fc682ef012c5688177261a2be2273c869308a66a2197c0bd1a9d05de197817715e22c04125c82d161a21342588ad901c2012c568806700ca018c0228041008623ac56e88ff15c2139c42e8ad516120f04a78824b311a5cf44b648ff8dca161474b9a8912fa243c16b877d0016060cb89804f0c7105de0258ad110c22b84580879502ed0cbe197969311d3012c5688b010dca2b842588ad901c216144748b0910fe23fc586841d2d3a1c0c4b686ad19d22bd47da993315f923fe5708b0100962b44372858511d22c2443f84b1242e3a5c475845535125512474c0e100962b44474897112de25b44a688ad1a3e33a43ee88ff161a21cc74b88eb35122b7431989118b8634ca47fc6ad15ea12c456c804b15a210747da8c9515fa1a143978ff1232d23ae43988ff1ec61df48bd48e989622b64070808b011211bc8048411083a2b7458688731ec6510a197cb0100962b44197879585ae1e5246dc1d5061d20b6426804b15a2215442b884f15e22b845848b011007243ca4f874718b91c0e2588ad901c21c0a3cac38921251c0ea6c8d472d39137e4349a1689630cbc0258ad108e70ddc6ee417782ee2b32233c37127810d9e6c281c700f10cbe4888acc863b1fd441a40e181c25a4a189c87507f624fccd842178b86150c7738f2083631b646c440e1867a012c56880e115c20d8c1a58acd1bba2b62070c1e500962b440708ad9068a0d4456a8261159903860258ad112222b3401c8ea4810f4bac85f404b842e2c140258365159a0d84570834f15b20d6c1978ad480970d9c03180650086019c020804503623c0c10b8b050d6a022c0448b01063a2c244278cb3141222cc233875b0eba2bf40258ae12fd611bc1e38411222a2b72025c36700c601940218067008201140d88f0308ce1d7457e875b0116021c10b8b050d6a2c0418e8b0919662814697822503d22b64427804b06d22b540928add086a4452025c04b159a018c032804300ce010402281b11e06022c0438217160a1ad41b38b01063a2c246598a051a5e08940f48ad903c2281c475884f096206bc044935d15ba049456a8333066e02f407080a308e5012e03180650086019c020804503623c0c0458087042e2c1435a836716020c745848cb3140a34bc11281e915b2078450488b3109e0224189846f15c20dcc581804b15aa049456e431380c601940218067008201140d88f030116021c10b8b050d6a0d9c580831d161232cc5028d2f044a07a456c81e1141222cc42784110625119e1b3806300ca010c0338041008a06c47818217160a1ad4580831d161232cc4fe8ce9192a10440458087140a34bc11281e915b2078450488b3109e2ba418985a915990c4e581940306262b5218ec31d15aa119c7128af088db1ad43ee446786ce018c032804300ce010402281b11e06085c58286b510aa24741b38217160a215418e8ad500c601940218067008201140d88f030d6a119c03180650086019c020804503623c0c0458087042e2c1435a822503d22b6486981af061e0db4b4f442387f6519218ec06300ca010c0338041008a06c47818217160a1ad410982f30846281469790d322f20c740d78ad908da21fcb49446d842e2c14b498217160a24445668367105206c406581e50e82161436b8ddb20fa5fa4bd14423842e2c14179836700c601940218067008201140d88f030d6a084c3ee885710aa2b8457881b924722bb4c468add05c2108c4fd91788847018c032804300ce010402281b11e0626fc48c4367842e2c142368ad508462b841b08b0d16020d9c584886700c601940218067008201140d88f030d6a137c3ee886115e2478491c8ad915ba0c746ab8da089bf11b456a8217160a108c5708361161a2c041b38b0910ce018c032804300ce010402281b11e061ad41098a05141234bc4599179063a1d0456c8e8123c20efc57888612fd511b610b8b0516020d9c5848e252d25108e574842315e2085c889442386ce2c245808b0d15d2219c03180650086019c020804503623c0c10b8b050d6a084c0438e2523c227ec56a8ad9202a622c8bc81e905be06ec48c96ad04dd0d9e10b846d159a085c58284df15aa0d9c42d8af110ba2b845808b0d00c601940218067008201140d88f030d6a108c1b98ad9063a24643818add0e5710ec82644df842e2c141b3885d15c211b4566837f084511b64888b048847085c5828b0d16020d9c426885d15c2216c578818b1e866a24b3f81e487470da4d8084231bf50d9e10b8b0516022c3403180650086019c020804503623c0c35a83670fba0cf41a7836106ca2b645708acd10ea0e8c6fd8af108476a240c5941e86cf2c3410b8b0506ce2b54211834f06c20d9456c8ae1252e2b32211c36715aa28244598a051a5e2c04586806300ca010c0338041008a06c47818217160a1ad40458087011208940f081e915b23bec570846f08220ccc1b68acd268e16bc5784367941222cc5028d2f16022c3403180650086019c020804503623c0c10b8b050d6a022c043835b024a0c741128add15b20784225833b043a2b8443a84df3121085e2aa821716010c4e570821d87ae5faa10bc21715c20874189431d80c6019402180670082) (q (ReplayFast.packedGroup 6 0x21341ab8461158a223c1eb8a8b13fe347c8614a8b8052009c0208ac1109a3d54558872f0fba1aac35a8677151a23a60e48078905b0e045568029004e0104560884d06ae3d545588a953442252c4a789511ab631bc5048d4d29b22ae43558abd0e5e21fc33b8ac5035e39e21c0caa5008216845604041957a23a44168381156221340418887110a2ab454e8ac51592009c0118029008235f44ea891f12a245cc9488a8d2b0e2a52020c0250d561abc3588aa1151a1f9cc11837915122a540ba841d008123a64168ac907022ac4426802700522a4455e8887110a2a745568a8b0eba2ae44748d7d0d5e1ac45508d45151923a65648c6f144a23a454c8aef155123a60418ac50fda01e4474981e9517020c56287ed0c7e009c014869518de289441888e98bee2aa244acc4b04b65cea1c0ca8b0702225438188e9158a1fb433f802700522af436a8aab1a9a2ae40e2850920ba28c438987170ee6299a555c6d5197e2ab45488a9d158a273c68f879b0bb22a921c0c381151720b456443818702278e5568981910a2af21c0caa9004e009425887e71b2e0cf41c08a95153a10747d44895912a60cc5484895aee62b144168ac9154a2aa42e78895153a23a64438abc912b5dcc56287ed004a3cccc158a94905b21b455e400983aa002433e4805805e1fc442885c91bd220442dd85bd04ee149408c90068e07020c55e455586ae2a42258c6d515790f2655e8ab10d56009c01186e3151a45cc8c08359153a221c88243058d8a135435297770cf1092e174983c843b12844c08977096e1c7428a41f9805e17fc30087dd13fe347c982902d04ee173c4af899f0fe2233461b898312ee07e402481230232164c2df85a50942145479e84b683f300bc477895f133e56ca0f2c39d106906563658e15055634920bbcd0b22e9038622188752ffd02565c48b99205a2e2a045cc0920525ad2044d4f900cf2acc3ff8be480cb113c99640638d5619d4610404b80fa01fca509a9080871cc4041888119762d9403180650096010c41040658e622204410876f0e621c444408c8118b9018e39888811976020c5fe881f19a264cc62e86d90a6a2252025c0830e6222045e08821010622045e984b3180e18fc3988cbb16ca0fac5cb82e100621ffc031804b05ae37fc5a489c11d71018e0418c5d17a6160caf3404b805e020c1f58b9718ba00c43ff888117a61cc465d8b6505c214741df8c070d5e12cc31f86f314ea2b0402594af183a1d6cb808dff0fa6273c4e089392c921a343478669098e06540de903b343e2a2c1d4404398ba220439880830b024c545fe804316921b948db40438106012c0218c1c8097317444087310ee2320438840438376010c04183eb172e0b841df87f91bfe24f417f992318ba160404183eb172e0b841df8bd30e62443c1828b2b0146646471d40458dca495a021c881010638d431f8641180e303c365873124ae0f22018cbe101062f8a017c02f160a15540258ad1005e2c14022838515aa0de456c82df071e2b3419e803115c2010c1eb821d12e2250450f8ae8808b00bc582804b15a21f9c3718b008063012c568802f00622c12021c02f160a15540178b0500962b44402803115c1010619f8d4a806311ec580402f80860114031806500ce0104474988b005e1ae457286ad15f21354355804b18622b42017cb01005e00c4570885710c221745868af116120794426804b15a2019c0328063008a010402186e50b0a3a5cd448f1504963c0a018c02f11d205dc0258ad105ae00c4586808915e2216c5848ae92db20c4c2d28ae50b521b945668e9b21bd02260188b0d005e21340bb8089056a1114d4492ef00150226017884d00623f545864031805e20b40f2402f82ee012c56881e101c2010c022806300ca019c02087dd140a31bc018988d011239b40178af8811303843ee89ff13fa310c5808031011628244598b0d012a2b84381841103f21ddc04441f982ee0384bf583bf03f102565868043008a018c0328067008223a4c45817703c2038443a809508763c0c74f84248117010c022806300ca019c02088e93116623432084b115b22b749c2972280632c040708043008a018c0328067008223a4c4587dd13fa310c0bb81e109622b640188f03084a1d6c0458ae113c62b74760900f161a104443a884493c7022c5708043008a018c0328067008223a4c4580e102ee07840188f03084a1d6c258970316021f744fe8c4315b2012c56889e308225e1c1918f6505be0fa456a83bb025a5cda4fbc3eb1f4d278e021804500c60194033804111d2622c070817703c200c478184250eb612c40458ae12e06278c1f48c4a93c705dc01881f989625c0c1da408b81c205dc0f0803109625c0c3ee8a09116627f46218ad919fa5fac3818add077e313a018cb0100962b44366909d02ee07e4018408982ee012c56881fd03c212c456c80e1011602244f1841108de403c570843b15b9278e0bb93d1109523a658088e915d127864ff89fd1a3e33a47dd8e3f192926d63cf863c91d35a4c0258ad10db223a442689e105ae36244da884f16121d0462e9498936b012c56888e913c221344da969293c32134b49804b15a21b640bb84b115c2215c42e8b0d16121d04d858a43210a645410848e9ad26012c56886d902ee12c4033806500c6011402080430b4a16a45728acd09ee) (ReplayFast.packedGroup 6 0x2b14af68aa8884700a455a8a57153200fc562914115790f2602085a915810ca60128a950046009c5028d2f044606bc4ff8d1f06522a741b48423158a2aa41d18ac900822b044278aa518be40b2194c3a315920ca454c87f913fa33a40148ab5154a0104560841710ae2af4419875b21d20aa2194c025152a01040148ab5065268d49f9432980522ad422384490016135c55e9a431c9d00960118027140a34bc11282bd13fa310c1d18ac9154a01045608029156a0094195925f06522a645488411083a2a741f285a127e62ab41bf8a6e874701045608aa500522ad42d28aa1345e2af2193c6d30627135461842a98b4a2a82035c87707462342020c029156a01046b48abc80831c0c5628029156a2af4436888733ce2b2454e8a9115521fb44c08aad109a01045588029156a009c01180250b9217dc58598f1142a286454a891b137a4ce49c58a8900762a347f491730ae21af47258aa080d31b3cc6a8ec31eb1010603489e3008200a455a933915121b0c74285ad154101065548a9500d60cf40148ab50d86010454882a9159268844a68a230fc22af44438885153a379455642a980522ad43618d17157901ae014908d156901060148ab51e162af2014c02900824294014804100d618fc0348ab084db2114421947d344501ae0148041004e008cb4389d5123e01ac558826d05522a341e4918122e60d6454e905715110aa6136968713aa2544014804105521fac3718abc85530cf41bc9a2084db00a40208a912f0200a4548968713aa0104546826d1aca2a52136c0410052371c5448951123e009c0118025069a0c9c194822305ce06bc9bf8f19153a107455e8a0d159101ae014804100d312c43f0402995820104013802905522b2455e8a2f151220b423086931572191c189899b152a01a4546838905ae01ac4a78c6f0d2a1a443ad86ab0d661ab492b87c90d122a8455887410af64bc4ca6406b952a0104013802534420c9c54882e70aaa2a62034c06b004e008c03480250d6a5a1c4ea891f12a20894111826d058e24b44b38329064e0b9c219499b9bf665ccd11431386262a341a7835b152a4a5c5484313867a01043498ab90c8e2aa43fd899b152a0d14548855504c20c4c46d8a9915422b14558869732260b9c88f8aa49337032c4cd8dfa905b28bc5448ac1153a20b419e834b06c22b42416cac1105a2a745178a8915822af41548ac90082009c01280290c0e50144758a951532104c9438ad7129e2b146378ad8945f2b042d78aad15820aa45648abd268e2b0456a8a9d00820aa45648abd145e03445548411159a2a54229844b08a22a64d11800b18fa2b1479b8fcb15592b365608acd004a2b0402082a915922af451780270652253c6378ad50052181c4758a9915ae2b1456cd20129e21d6c55c86470d292b5e0128027065225344b8894b1a3e2a7465a8d33078e170c8e4846a95ab01041548ac9157a28bc5668ad51ac64bc256ac8eb1532181cb9880410d262ae43238027004a00a484f9a2d242e002c3ad8ac503061a544e789d5007e25445488da707463c9c54a4acd8b5e2ab2349c7710d2528be068835106ba0d8c1b28a9515222a7454697211b05266e5759a228d2747ec97888448aab0f94c4895a134450aa655e8aab105a0aa454a80410cfe009c01280290aaa1a4c35586b30d6a1ab45508a8d156200e45178acd0652253c4a68c6f1446353455c872f32661f044cd8ac4959b104420e95fd153928be54a833d068a55fc54846938082009c0128693129e28141958a99145e0cf41a2834b069e2a4454e8a8d07ca367a517c025004e32cc92f8ac51c4a2a42349c041004e008c0148d2f18de35346be869315722ac43ad872f0f8e1f0415e86d9151a0d3c11245558b0a28ba154c82d155628bc06580411bb60aa400581810c12342c55e42a99556155451782a90196376c020802700522b3456a87dd140a31bc03c8d4d2ad22af4bfd8ab895ab215c55e8a9d2a020b3cab04acd8d561ad455e9935151915565588555145f2a842d28aa48aab2aac517882d05530cf406580411bb60aa40c0860901f618ec278859c8553032c020800b0aaa68d46129403055255822aad50100e62a74581855495171824bf84a2f8052009c3568d7d18de281455580411eaa32cc42a8857158a2af45568a9d0b0a062c1b992eb14010106566804091b70df446d86d903aa0fe462843818e863e12020c38100822b1443f8abc905b2a2c5564041953a0104560884d004e00a44168a2f1ea920b654e8041158220b4517c33d06c60d841a58ad4905b2a9456b802f105a2a445588ad9152a2a940208ac110022a744268027004628bc0148ac9111e1fb456e87dd13fe28144cf8d1f1a5e31bc6d28d4d15721cbc6d88aa9151a173c816930504463b841df9007035e0c542958ea295bb20b4548804115821ad454681d506d637746c24ad9954a0104560882d15222b6435586b5151a16a4c888a8895b30104560884d004e00943ee8a0513fa31bc621933d2d0d2b5e0208ac1157a21cc2d08aac905b20b45648abd10e60e0256aca8915a32a546ee8a8c905b20b454e8acd957a222c1c0c38115592a2e2d08aa4905b20a40208ac1109a009c014835707022ab44168abd10fe2a2c55c8d4d0eba31bc5028a250fba3c7c35a8411151a4d24555ca890b522a92545c0411582))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20d4208855532520ed2071c5f30c1218149a688350016096462740898faa018c04a808703ca0e8c13080d101c60fdc044815b0fba27f462182a90d120aec43b8c19172a120c7d989928577021c0c5826106fe108c21942a98c42189c219415b84c20dfc070408984c20dfc07083a303ca018c04380890316331c60b80e307ee1f5404a826106fe1f74154815b0be6297cadc855485531f744ff8d1f1bc6305a071c063010e02243ea8095031607941d1826106fe15fc6638c1701c618d42f980e10fba27f40ad8ce91a465554d23415b93fe27f44af8ce92aaa2d345f38b9b1816691c2de82e7073a311a071c3a303ca018c0438089031615fc6638c170faa0254130837f01a2170c29f80e11a460efc34486e93042120a070c6ab1a6a4d6204ac087031609841bf884d086656e41e4949d35a2331c2bf83f680c7038c1fb82610746079403183e5012a60ecb06406780ce54e204ac3bf2c1a50fc3ea8581012a135436590a909f2450c2549a2f21d2518c258875b348603242ce85f310623ff427a4095a87e4d6407087dd13fe347c468809517ca30245ff82e702b503863ea884d28c61c0cbb1993d2eca07a43498f4d22860384d539a2323b9056e3ff901e822321d47a140ef9ff2688a072c17f019203da071c67100ba018c0f283a304c20dfc06887d500f20c3c18881cf035203bc072817f01c6043c26284d509a20eec005811128c6120a088d3590faa0aa4221943510961f7415d87891f8627fa072c1a70352017c02e815b01ca11140649a67022205a2072c7d509220aa437480e525e218b424940e589a237640729106855321d46b182a88923135435493b90b39056e0d381a9032601743ea94630c22043c1dd849109aa4fc4446815a89231f54a3180d10922120c262859d01ca441c374857b0e6653b2308c0d10192699c2ce84c509aa120a077c079034e06a40c980d10faa03bc308861302ce699c24b8493111a1edc3d590e90e261242309c193021e0eec3094611a87e1f543079a230c220384a1a815b107661fcc7d93592286165660b94911e1103be2ca8079032603443ea817f01de043c88383bb0c26183cd1180e108861ba4c3f93708c27184c2b2856d2b9e1c64248467186fe01e418781cb2c6918b6903884a8af7125c3de84928aab4e840304491990e1f54a3193590fba27f46218ce9140a31bc4ff8d1f24a605147f1881534e1120e643802f00464d643ee89ff140a27f46378ce91886397415d82e7099e2c1c2138145244a155c000902685772e445c79a4116690516017802312b20b9c2678b07084e264c8fc92250aae409c037809d12522b7c57b83ad04d243da071c59d01c60c42031c3fb0af6018c1fd826106fe1f546fb830f01de038c0a2808109a23764d15900b0abe15b427d867113010516031837f1bee038c1fd830f02fe06141308555028a07941d1861300161674d7684c509aa120c248876d00f2073c0d4935924aa0aec3ee875b27c9018e3168062902f0204a7399fa8c5b09841bf8339102e18b438d855507f60e8c3ea8df7061e02dc1458d2b2c6a28dc2a0853d13c629bc26a8a4f0d5129be0d78ea1028a1f549ac945115121f7426289ff140a27f44e18c6f19d2199c72e9a6d2bad018e1308555028a0fec1bf87d5104a37dc18780b70bda017c29d853f0a6a278c5378bef074609843ea80632b761f745028c6f1512131403c81cf28aa3972544c4f922561ba2537c3fb04c20dfc18284d5146e4a6c3548717149f481c517d8cb0925278e04084d1345613e427d80e51bb215b489589818d521ba22aac3fb06fe21ac2bd9aed104206142aa482d90ea0dfc689843b105a3f5c4b3c17f021d246e1539a3691a32acc408482d87ca3b3a381c70316951b7636e8c048e07216c59f462d87f64cc4b7e457b91024cc4d7644b1944628844568d1f0fba568c9ab41e596e618b4017954909622e04cf5837f0af61c0c1d188d11a461f744fe8ce913fe257c68f8a4905e611842f986070b7616f45c181e526a918b6aa484b1170267ac1bf857b0e060e8c4688d23077e062c130882d2b7218b46738b7c8c5b16143169ad0905b20b4aa448d1aa92170c416c18b217e2df2381c26116661aac35d87028af72e042bd976689632dc42d0808716e90e8e1d1834f09611c0e5bb802516f91a261bf85ada2560c3a2bdc18b109a213c5c18b7d149e59fa258cb712a8e0dfc0c584b12b160e8a2aac49d050e6b422a7c18b09630f2485f4423ab726b421d1c2611676168459f818b08460e8a219c18b06fe18dc5458a010c0a15fc00583f73035108e130837f1676168459f8b470793161467395c530f5021e0c5826106fe220c0438338874742fc5a342a9ae62002a020c54f1bd100a63049a4280472a940208ac1055200a455a8023064e2a32011caa500822b040148ab500461afc35d8aa115622af41d185a112aa2ab21d1c04115562b02194c6990d49088e7118027b4862b4a012d83b306a58d2011c041158200a455a8023069e0d941ad8a9515125f34548402380522ad41d18ac9154a010456080230b4a1f7455e8aa10b521684426885709aa1b2c5448aad153a062c2c288cb2cfe51bc85f9a751941008e1d18ac9154a01045608029156a009c01189ff140a347c6978223035e009454a8329152246041e48a8908462a7442b8abd2282) (ReplayFast.packedGroup 6 0x15cd4e88dd26b62a7406880b30b2536de5f08caf1b6d378e56f8ac09b9718547f58d8b06f640f43f38be10dc2221c52d4d8b8faa00c46c5943f031a01345f28bc714ba2f843718885316a3a2458f8b59015e11ec3f58ba106f200845b94d8b97c23b546e58b59109a2f8404186e3110e21b44428be5174201345ec83d71616286c459929d163e362cac399c89b9739dc5f04db78b3e2ed26d3d3231065367e8568d9f1742221c5f04d9fa15a3674026886d17c1367623090ad109a29744148d8326422f946cf8b3d1b3a2f8436a8db71b4e3c2c5ac8dcb20ce2dca6e5d22f156a20cc0f0875b260d369e5f086d51b3a367c59e8d8317ca2f7495487e716b20dec6d34db7a0ce67226d3c46114ba2dccce481e91569367e7488d9d978e42b458f85a317b222145f04d8f889621142b69811268605940b092629b071f540184d75a46a57c4b0587710e623a0409e8f930a6a3b92201c13b08060c426b4c815122607ba6abc34d18c5355656286709a973174d784d478e8e209a69ac24504860f0a2a3cc0917d62c945a18547174d337e03f84d8998b2c645908b15164a321458f4cc382ce4b2a65ac447216932960f48c6323e21044aee804c94f70f1c53d433182ae101c09a840f021e57341989602990b07a462f4c6d81021df4d7349998f7a2662635c3fb23f915ee957857a98bf379475991f098af1f8444295fe8e8b016c3a2828318a1315601680f4989f5f54a33445188a25fe2626c11508d530e635a8b38986f3874d2192d300150e060ea836b0702493a616c1b707ba294a612ca7d14d21d745364b0d981e2d841a28b7a96134d647844b058d2e2032580cc1b1cc22ff257ec36d005a42c257cc0e31bfd2bd639287230ce12bc62e583c295db40545a4976116fd2ba60058073056243ba469c1cf11a52b9e450881495cb3ee45e64a919362285451185bd0b762c1c5484ae1867e09c456ec94d14bd2b6644d867095af2efc0418bc28af72fec0418bfe8aab1ef4338424b98d615ea052c55517ed008e011824a805f00bc0524ad5805e30e2569c02f200d2b46011802f2c2120be017882e959b008c017920c8737008c017839a959300bc0118d8e917f008c01788be878700bc01183c2958b00bc01194ce9583008c7ab4431804600bc2184abd805e008c62b4ab9805e008c6424ab5804600bc6db448d805e008c2464ab1804600bc6f54aad805e008c7a549f5804600bc4fa401f805e008c00f4aab804600bc9fe4aa9804600bcaae41a3804600bc0d14aa5805e008cd594aa1804600bc9a549ed805e008c4f64a9d804600bc8dc4021804600bc01042bf804600bc15f4a99804600bc6fc4a95804600bc6624a91805e4d5208ac023005e0452546c02f2acd2a2e0179984930b008c4c24a89805e425a53fc023005e4ef2537c02f00465e9a52fc023005e602a527c023005e5ec24b2c02f12c928fe011962c946f008c01796a88ae7008c01785728c0700bc0118602945f008c01790ce80ab00bc02a4a13805e008c71c49e3804600bc81d4271805e008c13849818046474a4b0c023005e25820a7c02f0046053a468c023005e4b0a466c023234d06ce011802f03652326011802f147d227e011802f113d175e01785d6918b008c87348c3805e008c80948c1805e008c82248bd805e4462454c023005e409a451c02311452276011889c914f00bc011906c9143008c450489b8046226a40bc023005e30da40ac023005e23323dec02f004623223c6c023005e22a23c4c023005e230a037c023005e01ba3b6c02f114d1c0e01788c48d2700bc4604689805e3152338c02f117918b60178f6e8c27008c0178e368c2300bc6364595805e008c5aa8bc314aa2ce45ce8deb16dd15ee017802316ba2ddcc628a65174a2d046628bfe8aab2d7c5a192ab181113d6509880c82db05b478484b1b2125ac2248d26917fe2f54c9399d30cd10e8e1d18bfc8907309cacd4433a4a214d4a8544238efe68b21e4c7c727d20b621d1cc070c7e07921cec78d17fd07960f28c0685b71dc4914906b2ea90aee6e3915e8553310cbe841f996fa020c5c041e5972e2eb45a497a916fd056e1f891a135d9038eab18b9681c31b9427c4095983a2e5c6038bfd16fe18fc81240898e321594d4f406380c60224a3780870c0e21dc6a793b91085021e3ea80630112025426a946f06fe153c04381e507464c8407083bf07ee0f942bf80e31a9e58dc05e85c30a7e13e460c86ab0fba348c4fe8b991886264a071d32109aa038a070c0630112021c99087d5012a1354a37837f0a9e0e8c07080e38c0a002c60c85f300f2689c8c78ff881c31354a37837f0a9e062c1308d4f0d1201e418793310396043c94d8a3707761aa440b920727ba28ba044c37f00c6153c043818b074609843ea809501120f9415d8877264203842e195b90d124d643748c192f0a1f744fe8ce901c658c416d8493082210e4419800b0eb618ac204871081c74d642ca40e180c6021c1bf854f01120f9415d887726421f5404a818b074609840ad857f01c229fc31a87dd0be618144ff89fd001633a421b80e309262f9c60f9a4712366bda0adc063010e0dfc2a7808907ca0aec43b932107321f5404a818b07460984c18935918322f443ee8a0513fa31bc674815b182e008c9ac8a71168e2f846028bfb03ce07e20adc3e506fe)) (q (ReplayFast.packedGroup 6 0x2ffc60f8c090b3e2fcc7388b4b1cf62d9c744cdc7110a003273dc1e90c7e0d049d2814e9ce32f0c5ea859f17e6628cc5a8c1693333f6460b45498a9226624c0c9810cd1394e3c489029b3b305c6ce86d5197e2fcc5e1859f17a9367660b86db197e2fcc6ce90a730e1367636d8cbf073a392c5c0924918ae3af45b382df30462d2c1ce8c1f17e6392c5d786db0fce0cf49908d9d190a2a1c6044e4b995e621c864439d873a4e0c60b4e3f855e65a271dd4bf0fce4914d754e39834e082a646c44b1e8d0e7660b886d1c723824646875b0efa1dfc0059a23108e4494227937f1c761aac37186d5073938ee68b8c16991b305c71c8e0918122ebc4368bc3031a2fcc6468d63108a4bb4d11845105562e04c0386e30daa2d2cbe98bff1d1a2d9c6e3949a9c7306345e18c1710da2fcc818949a9c6f1d0cbe44e2f88f6001a711c923102d385609791f69bf7071433b4df9815202c456c4deb8f7a2bd26e7d4512579372e42388430efa4bc26cfc44532e9362e81590111735360e98884d90ad61c4269bc37103fe4faa4d2c35b037626941d24ca58dca16042814ac58eb635fa560c7031269134e269977c952705540ae80fa847b08ec141823c94ff43a45ee4991958a11ba12bc0cb0dca13dcc9a8257030213440054975909a2f8c5d08dcf10ae2f948f08be691bb1b9484d47a7a2464c82246c48d17c1157e410845935d912362468031031a2f646c58b3d1b3e2f6c0418be50f4e2d6446e8ba110be157c8a499d52ae5157e6c58b3d0f4e2d6446e8ba106a6367c5ed81bb01062f94018886d031a2f643b88dbb108a25d49bf8f633532112c2af8b7327b60b7c73c86c9127a2f746218ca492eb0d4c42f81bb1a4e451a46ec97500611e9e797803110da2e843d38d6516e51e9e4c8937f0f4e2f740418be5006221b40c68bd91b162cf446e8dc7163d2646506803091bb5dec95b47a78106679c5f2448d9b3e362c5f08031167a2f6c35e8bb510da1ac481c8bdc80631e9c9bf804d1b162cf46cf8bdb0faa29740188be511ba2e84d8a899116b206ec1708353091926465e38be115262f644428dc7163e4ccc2d38bb491bb11843ea803117ca2f843d3937f15262f646db804d1b162cf46cf8bdb1982471c7928bdd16b22dcc1e687ea8f4f2a4c5ec8db7009a362c59e8d9f17b6360c5f288dd1bf22d6469b87a7174229fc4298be1110a37acab9871b132211242239ab5001615f4bfb83c893231e9c5d08a9317b236dc6c18be51b3e2f6c02688531bf22d646c58b3d17c237acab9871b1a6e332446e89911bf601824c8cd8317ca01343d38ba110a623746c58b3d1b3e2f6c5498bd91b6e37e45ac8be1110a37acab9871b1a6e29fc4c88d7b0e4e1ca49998bb503762974089812f2b8e3844105833306f62c7c44f8a151616169c45e4991850a6284207882b825e38423d3cbe11a6e0fa41f38a9317b2222423083bf1bf22d6446e8d8317ca36dc0268d8b167a367c5ed8dcb132212143d39a511eca1b245ee87eb059e082c9ae8b728fd718fc0dd82df06820bfc501882b1ab61ca456047a791121e9c3f549918e66160c6f588891b162cf46cf8bdb16b206eca3c8d7b0f966ad437081831db6126c1c689909b970f9c3998439086e11d4d5a8e0c9a6f37e45ac8a9317b2362c59e8d9f17b62f8469b8b731c461c6c70a84113552372a70ac04d1b062f946fc8b591a6e29fc5f08a9317b2221446e8e2313a60624afc8d8b24ba126415e87b31c2a42cc5ee4e23809a360c5f28df916b234dc53f88dd1c5e388c21b8fac9c5f01346c18be51bf22d6469b8a7f15262f645f0888511ba6ad43b7843903062f7424c82bd1c29388e6fc8be1009a360c5f28b591a6e29fc5498bd9110a383415e8dcb1c2b37e45ac8d8b167a34dc5b9834105be2a4c5ec8be11bd6367c5ed81bb1b6e18fc0f4821f15be2462706d4790afa160cad4800a9bf7094ca854d3795262f645f08deb110a362c59e8d9f17b637e45ac81bb11ba360c5f28db7009a29742f28ba12666214c1a983d7176a55cc38d8d37082211242239ab5001615f43e382bd08d225c481e889f163d34de4428fa1076a0edc1298259334235ec105833b02ba6ad469b800a9af71b243b787c28bcb0dd46bd84350bca4fb26fcc8dd1b3e362c6fc8387353a01346fc836f16e6367c6c58a9317b223748e399c9070e360c5f28ba110a62f6c59e83bf07da0fbc9268be1110a33044e9858317ba462454182170a6a1d6c16c82590e2937e65498bd917c222143f24df786220c3c94d83bb009604b408748dd95262f646fb8b5911ba471c5d048dd9bee2d645ef8d8317ca2a4c5ec804d10a623745ee8cc117c137de6c18d9f33aa2f7c5f28a9317b201346c58b3d17b62f846f5967118ca285c6fb8c8b174137de6cf8bdb1b062f946c58b3d15262f645f08deb2ce22704656804d19822f747948e6d16e607841ba935c9bd7362c59e8d9f17b61ac46e5ccc117b936de026914926421cfc8084aad90a25b1a549c0b3178d29fe5d08d9f17b6362c59e8a5d16e6672455c48dd9b162cf46cf8bdb0eba2a4c5418b7281671f54018804d17ca21449908615287e372c5b98d9f17b6362c59e8a5d1b6e2e84ce48ab1068e2d645f091a517ba18fc3588f1724ca2a0ca8e875d0ece2ab45ef8a7f077e0f1c1ed8a2314424dfc34989a1129a) (ReplayFast.packedGroup 6 0x167c250852105ca12dc8b8851488bb35cc15d40a5b366002a034c0a5057601a494640a5814a01a402682bb0bb2200436a859f30ce3a4428392a90b290dee04c8117020d02ce51883b8814b01a405282bb251a0aec443903130cd029603482bb014a02ca084c10911de205a052c0a5009a167c5b78de51739029624685d9009a17dc2cf8b9d258e4dfc40093210bb201344288a211a3e20441df859f177e2e741eb85a316aa2c6cc418091870e37da034c2bb06f601a46b986e1009a12342fb885110024c8405286511c963e9419e845d2552024443795e0812317dc42885d9144628844a68d1f12be024481685bb0b7a09dc2928119150e20745d38a5116a64f0c402481d8bee0f5c20e8a4516622d7c6318805103a1a4a543cb4f0f362db222ec2bb2e9620040528e4b1f4a0dec15d8069067a013424685f710a24c842ec845d26fe3db486d8547258e0b9c5118b19166e25346ab445d8ca217dc42885d908ba288468f895f012240b42dd85bd0b4609dc2928119147a2c445698693198a2076288802288bb5784125d81f00f1029615d837b00d2029412597aa870b33a449d8e3284970aec1bd8069014a4acc15d837b00d202946b9804d091a17dc428863f04963cbc1c2902526fe432c4288de51dea288434b8d1f33fe6a721c2c2bb06f601a4052974a84970aec6b9804d091a32bc1c290ec814b35cc370804d091a17dc428880126421764c0292a9014a092c565881d0ed21d9c22e801314a22924c7f8a4488bb18fc42885d90bee2b2c22e8835239e2a1c8168a15120e0b7c5998b6d0d622b22543c63f07ae0f745b68b3705be0d04449c1bb1bc511762fb88510bb2288468f895f012240b455685bd04ee0efc07f8119076e5b7c344845d027e205a40ec5f710a220c45108d1f12be024458285bb0e36141439fd25100f101a61bd806921921b3c86384d5227e1a943ce869880d31b3c15d804d100213540348d0f213a12343ad869708c91246c378b0486f70aec248837b10024c842ec83270e7e288c5108d1f0b461e6c40e847b174e2db45d2887b8c7e609a40ed82316511cfe15d804d091a17dc24886e710a2200439f931d07161f9a39fc04d08f6620c1c2c38521951246c1182bb1a8a43b21bdc2bb009a5ee41bd847b09221cfc246974b2f7221446f28a211a3e40b42d183bf28b22c4a39fc47b21960aea248c2bb009a1234bc983858bb22c2c667974a86f72004725904a85772fbc15d86e11a2e200465783852b0e2cfc3f3836f16b60dec63a8b21272257dc5d187e1091a4ab4af68a15134225042c99227095206bc0dd91a91b1a2fa21c2cb750e7e0b9c9bf82bb0dc21f9c2488b5b070a2cfc68b8fd917d64aa40268801195e57dc5d1881d17d24b14d4e8a8307de1d6c7b28078903b2dd440082bb0dc2345c2488b5b1fb24ab43f38385009a32bc5d1841d2bee523438d80a1247a626239fc2bb0dc2345c2488b5b1fb2123495687e7070a4cec59f8beb25522c840268caf17462dd420e833d100257dc6308eb51aae43944a58d1f15be5c34982863f0e362fa4d5e807889230aec3708d17009a32bc5d18b75083a1f9c19e8c6114c20bcc01082df156a31d4c118a8726750aee8af82bb33722fba15dc24d05762fbc36a92a922bd0aee5d18c6110022fa42488beb0c7e2fbc15d95f722be0e1c6e398832552296c59f87a3258a2dd499d8347116a4dfc6fb83ef112a01e215dcbef10da0aea248c4911c122fba248cfd917dd00c61ce803101064a821d0c7f905de0e8444e88390c02205a1e9c5110a16090c56c4031873a020c006839d23ca1b9c0418b47073a1244a72978b23ca1b9c43d8c5901061244bc58b6329ca2eaca188c05031a4a7c39f8c0d23ca1b6c5fd8dc928a221ec3f2833d1aa21aac6db8031009a0e64a0e871b17a236cc05789c1139632b44eb8dff1a0259a484887050e0e0b941e9919b0a222284492473f89225394bc591e50dce21ec39f8c588923063402680830922224c208881d2b624dfa449c083286206348f286e710f61f9419e8491245606e460286ab009a30345a38b7d16c63ca40f482df1e8112460c6943110f61f948f286e70d5601340418391148e667c9bf8c05181a5d4c5a397dd16f90e7660b8893198212445f9839d20ed12467028b2d18ae0e7460f94e9175e305c4498fd916ce12449908d9d21524ce4c939a9b17013816ced8bf298af305c44991ad0921224e2488c1726662fcc5ea849118ae224c2d198231659315e2488bf317aa0e7460b86e1109a57dc82b90e09127315c179839d17e641dc5ea8d9d17fe302431f8c1709224c8460f94731126241c2d18f7114462cb46088835300a49241bd926a9127224c62bc491182e1b845b392a918ad224e2488c170dc257fc16f907280d301a444990389af718fc4554aaba23a164455544918922305a4ccd605054a205a248c491133239c456398a31b8e221cbdd49999c0a1246c518e7b09226a3c5a544919cf60e745c08d9d17aa674c5e1932117fe1af44cc82df03763a345d7859f17e6124460b88850d9242cc0f08d7a89232ffc6089927230612426bdcd9d17fe06ec1a082df073a307c99091f11296253c4e18adf1a5e3e2cc93821f0e360af46bd4e8d9cf6628c1c69471182d394e729817893332d9c1ce89991cf7628c5c08d9d17aa674c5e1839d2642))) (q (q (ReplayFast.packedGroup 6 0x2e7c1eb885314b21fb41798b0b142a283c4e28ea919d2581458782b117a222149998bb30d5e0e3c0078b3b2bde0d4c55d84ad13d90e3e0c6804d161628544a6808b14b2297c5b842b181162f2c10cd5a517a106b620e8b7081172004158818d009a4c8410c808b10a6124462c86970ed62e745d28ba90c8212cc1c78b370bca318435e8b53139231944588a17035a447c2c982f910251dae15891c7031a01340458853109a08643b58b552262398a3b5c48d0b9e0ac410c849118b21a5c0c6808b109a2004990876b1a5228d436497b528521f84afa9b1f05be37fc4e0899d127a3a9c4288c748fc3086462c84912bea190459385a717791dae3b5847b14691daea28884d031a4c8481893130ed60b7c7929b1e8ed737fc4e095f51b663a9a248c21909222b2c36a8a3489230ac424891c70bcb0ac4045884d1b8e0634026885304325e72248c38f05620634026808b10a6213410c8801264228d424897950bca03448989031173a2e9459b8ba70c7e06ec65489c11bfe0b7c82099ce8bcb086441e82b1031a013410c838f1002022c51a84912626214c42693212bea18fc3b58b1b173a2ce41ac81bb0bca34b44f7476b8c7e12cc2d38b19162206ec88e89c11bfe179617082df26fe1794d8f44918922461c158449185620634026808b1982512a1c7c2b1031a01340458853043212441c7838b2f391246045884d0fc9025e04b83248117022c0068219011663720e2c1c50b29022e15895a5049a3cbc2488219049a0ac44428c7f19825e546e3818d009a359466485830afa002c09f808b138a1dac3f084ef28a2522c722936a8fc30ac40c6824d198212344428d651992160c248857d001604fc3f0808b0ed6253430487b10fca0cf42e78dc718fe0864400932126fe436cb079a1b05ce373c1738325017a360c2ce476b8116253412682b1198212342e788851b8e31fc10c88010d2e13bcb07876b1442347c2d396ea8ed70ac40c690db10024c840268d3f1dfe4dfc12682b1110a31fc6608801031a4c84026876b0ed20a6414f8b43174e29ec5bc476b8d2e1bcc04582b1049a22146e38c7f19821e344f5876b129a0ac40c6821910024c849bf960f2e2218fc2d3890705ce2c52045c24d056233040c6848d0b9e22146e38c7f10024c840268a1514464c148168b05077e09dcd4e937f21b6022ca778eff078e0f4469f87270ed229442aa4cc9892209341588cc1110a371c10c8157997e01fc304863b02ae542265fc00b0c0a67ca248c24d0562221424685cf1b8e20040c69321009a01f4248875b356a2c145078ce9106217cc65f91c70f4a67ca248c24d1e5e09341588cc1091a173c4428dc7043220040c69321009a359403e8081019e13642ce98fb0be61242662c71325c21f1a65cc181018e03ea4a2c00b0afa18146734657860624f44a28dff1162195c2c94c75837613fc58d8cb90d7a3e2c2c98ca9095a1ca439386451bf1318625986bd1fa1093615882190c2a093262ccacb0daa003436a821931b92b2e1588cbf043228d241ece6316a9086640082b1031a20f472595a5043243249c691ba90a306ecc4442199a8a086241ec2b12666200415882bb091a173c0c6804d10a23e745b18bab16160f5c50a8941271a608cc588b7c841b0834107883d056e3d1a2f2c375086a179419a833307d247dcae38e110415214640082b105760634990804d159631645b18c611e4a2142630cb630d2e512c5d58bfb255e55cc5a34c59831a1b3c26a90f11d0a1f9cc5f8391220e03b46ed4acb90020ac415d8acb0d9e13548788e850fce35bc35283910f0651bc8444acb90020ac415d848d0b9e06340268b6315963c945d58b0b142a25040068b2917f62d1c0dd92269597200415882bb031a2d8c990885196fa207616f8c05001a2ca45fd8b47037618fc6969888857706346a2933304310ac615d82b11ae5165603c825b306e1c4c15b820e89ff005c00985928943217c69942b189420ac44368dc7352911765888ac3166d0ac625082b115f62d8c15884a108ba0ac42508afb001a214456582b10b2a12343f882bb0bb21b6c006974d103a0b7c27f848d0fe20aec4a089070b465e4c73c8647035e37ec5934acb856213fc25082bb0b462c9457d800c88bb0aec438906f218e619a158c45d159613fc2ca84a1057617641588c59141a3d6a158c86d091a1fc4a288f871b761dc42f99a2325da09b442282b12ae21c6c38c88130a0a44ca62cc4a1091a1fc415d85d9120e28543cd8a0d26fe0f34409859f0d2e3e1c9c18b9c9597128415d8b6310da354cc3b44ff89fe0aec2508acb0da20c4a565ce09251913fe2508595159600ec27f8e09251a0aea27fc6cf2072135443684fe98af21b46924acb894238240064a87950e25fe228878b12fd2a1e1b7938b21b20644d00497fa66a01e22cac4a10b2a11744369a9490a347b415d481d942a1e6c5d54595894240f4436800c8a4321b46c799828943117403494b100d2200415d84a106de167c2d19587356e296c58d44a18576117403484a10b3e168c5aa981d1625128615d85d9009a148424685f7258e4dfc40093210941148615d845d00d244ecbc944a18bee21442ec880116160f5c50a8a0f1d962684674893b106a0a94b0285bb0b7a38cc208855101fe33243de8817233a25fc477897700c20dec0898593020e) (ReplayFast.packedGroup 6 0x160c3a3863909161f1a23fc88b08fe1efc64f87b912911efe2c1888b25d2352c3df961888ff222c4f588272a9e327a02cc88318ba68fc24a818900b111165ec893308222f645ac8615091a2f8c2228be71d662f94990884f08fe2f842be95011d462dcc5c58f5b007e252c510969123f22b3223fce0517c212345f1844517ce3acc5f2884f264211fc2088bd916b21854a3c87c90e361aac65989ff13fa347c6748c433326325421a8b7305be48947df8acc9d6711fc4418eb317c251e44f58ec3b14a327a759cbe1178e12345f185851d4f16945da4ea3886e698a222c47f088a110cd44800b1d462f8443b857d1ae21f244f596892dcd3a8e43b8ea717c235c431d86330312150c2f8447f855611fc751844500163a9e2be8be09d4711fc5f38be105562f645ac848d17c60b5c2be85850f7e1ee459e800b176a4ba421c86bf17ca2e2c427812488ff11fc155987a890348e45f2447f88fe120431d4ea1909e3a7ed168be69d372f6c3568bdc9d1b0b5c1be84949cf71c9c3444a7f8d7e1ad453f8bb49ce35e849f646a790ee68e490786a70f16002a705ce2517c131ae44181b9197631ac1458cf8987f343492d91f7187d2f665e3848d17c616847058bd89bef2f1c55989331c1637da731cac71d49382e2468be30b4a16a45da8141163d37de2468be317420d8c6fb8b1e9567123489c8bd8936f18fc6cd8abc926724cc5ac42fd8cce0bf44074933891a2f8c1ae8b1f068a2dcc1ad847316790a7e16b9b04852723ac5f3421b87061b7ccaa4141a736018a08bce15076904262468be315662f9c1cc8d8b08c26c540a08ef307820d5c28f8d3f0212086c235410987820b844b8896f1282256418083a7298e0a7c0a68099022e042210dc48d17c62acc5f3839908c26c546c581411a7e3bcc1e08357028e382c10d896f08d20a64566421b87820b846ad895906020e9ca6380db053e04520a0c3c105c20d5c5118a211452250445689591166393418087dd074e531c23589b708d2086c08e8293028224ca559cab31c16181c5ec4e4b8d6a2f72559cbe1156605ac2468be31c162f64439863b0b0a2ed4722c5a5178d2ace2468be315662f1c2d485a1163e2f64719c87328092ace2468be306ae2acc3ee8b731ca225bc01f8be510ce3c545ee86ad0d662f6c98a8bb4956727fc504803f11662f947288ab316e5382e246913898fb219ccb99a23156741d463e84508f4f1e9c5594e0591162f824dcc64b114113de400848d17c629743ee85a50d562ed401c832717ba1ab45f08bdb0b0a13dcac184d11c0a2f9c705800b326a2dcc56e8ba113721e5256ecadd15a1382e30480c9030218d407a813b0be138162c288730c0e55446858181001525562468be31bee1f743558ddd12aa2cf401c832707062f74c0b86ad17b525562468be30fba021435a8bdb17c225545ee4dfba8de690a6eec48d17c6032c5819a3506da37746ed8b3d00e61ad4a378bdc9bef12345f1833d06c20d2c59e8ddd16e5196e257865b004637fa6e7c08b073936ee21e84989b470df49a04d758ede1f12692c1652e0d26ce9b89a88854718fc6be82a31ad120f62e989b283f32dc404581f88aa31fdc7808d8107ae451c18385bd0b763b2c08b8551107911363fd844c914f0794bae884d1ac63052226c907114d0796af8960b109a09b40f243af889e1134005877d0e6231f42b28715075e2082136cd631ec646d20f2d5f12c16543c4268d7504da303c69281e50c8e301a136c7310ee209b20f2cd7503ca2eb45cb8b6507822dfc20980e317c61ffca558bf114ea303c4838dba9a4b34945e941e59aea2f4caf8960b2a1e213469281e49aeb57c4b05884d32e6358c7a941e596fe21346ba8c0f180e191c5e995f117c61fec91f937917e22eb453a8b9701c6079420989071b760efc6d18e809b7718644534da397e22f4c2cf8bc1193e04ec09b952f07063df20add37920ca0fc47409aed273e056ca7e838325353496692877736262fc498d80731d8a58226cec74122821b040eb9ae09b1f69144094d8dacca65fa4d9c7f1136228544d9441983da10641914d839b06174c2e78a590d11360e52e8bc70bc21a223d3c80126423f9c43987710f4d355e2be858311165b241fb8da302b2062403996d49aa714a43b793609aa3205417588e5018534c61b086b503d21f7462292869a53062c1b683e5086a125c44593749a2f0d2c20e8d0f0c2e3382687ca291166458a667c2b10061332643982cf0f425d5263ac443088a002c23a804f2c81316616a9a4a98a302dc6284bbda6c6414ca3a97e88b9b142c2e685ba96370e247cc4acb86d2160c2be95012ee929ee2d2976e946b161485f89eba9c2386a46fc2d72d6d227e4fe8c4319d227fc76081e302891ede24987b7092d214644586d905ae629c92b483d9616283c49d87ed106a10841eb899911de16f41bd984305ca041a3b5c04d0fda0ac440095f70ed60f5c04595870fc32c745b89a6f25491dae0458b9e8bcb0f5c42987ed142a288c585880f071e175457a42b189220ac2259cb712c2e12b620e8ab48923022c10c42b181162f44910808b031a2f445e58bc70562174c2ea804d179a2e7c1eb885314b21fb41798b3b2bde4ccc705835324ca57ec5d9876d0ce2237c1c78a231282227c698438fac0a2c3c3de42b1831a01340458bcd178e)) (q (ReplayFast.packedGroup 6 0x12345f18df701662e8442b808f30f617cc09599c90f3f0cec3bac20100f118365f080b3174212345f1860717ce215c1fece0b16b2042491c8b8a811f2f84303808e876738945f2408fb0f60ad401485f301662e842468be317ce215c04783fd17b60ecc5c5845702122d64581893287fb12345f186bb0d5a1ae459e8bdd27762ed21d9c48d17c602cc5d08be710ae17ccc3d808f24722f942238b7308224c7c41a8a23145222cc4a086ab07662ed435f86b3167a26d45ee43b3891a2f8c2088be701662e8442b85f330f6023c91c931f106a288468f8a23115a2f9435582ab005216143e2871b19162f1c5ac85a912aa2c7a047c0b3174212345f18be710ae10440478b7308ae0d2c91c812b891a2f8c5f2931f1a7a32ca047c0b3174212345f18857056a111c5c581090a3e2d645118b03115a2c7c1b187dc805315b41fe802917ce6a243bf8be0805318340478be1167a00a40598ba1091a2f8c1b0885710521d6c2f9812b1e2648e46c5412b967a02cc2468be30d561afc35d86b5176a2f6c5ee85850e824504bde987c805302cc5d0848d17c60d8442b875b0be64c7c78986b500522f82047c0b3174212345f188570c1a1d6c2f9861514ba023c5c59a5b362a28845148d1f116604ac5f28df702420f1c69992d908d21c6c936852d057a22f45f085a51b8a2ed2095c08f171612345f180b31742215c0848e0b16b1023e3ba860d011e2dcc2f9875b01662e842468be310ae672441b8a23115a0ecc3558a29116628844ec8d1f128215b45ef99bf02561e7c5f289b517b667545f08e5f0c821c1cd2183bf0482478a4dac48d17c619fc1a5885714ba194441d8b5932224fca41dc3d7156a0b7ca6a43b3891a2f8c0598ba110ae5362095c48d17c602cc5d0885710522f742f78799055a0acca6c80b3174212345f188570eb61ab43598bdb176a48e46e28be50e361d44c4c8c8b0b862d644da812b0765023e0598ba1091a2f8c42b88290ada1d6c2f9879f263e37dc789877517c2023c5ee87990d5a2f6c9858078811f07fc0479a428eeb2f843ba987a8f3f48e45f0460d90761834990887f17c1183641d8be7109a1d6c2f98831144622b43068be0805300a45ee460d909a12345f1887f17ca37dc41d8be7196602cc5d0987b0ef62f7435986b5176a2cf45e385a9163e255427bc4f716b102ce0598be087fb0ae4d4b417786e6314a059c0b3111605dc3cf8a1117ca18342e18633016617cc1fe8be70efe6a221fec0b302ee28445f2860d0b861e9c6fb888b0eb612345f1884f136a0ff47894a118f3e1e844458747193e31742f48189093218e415c81670ada002a306c0b302ee1e84445848d17c618344278be70efe1df4d44800b1e6a013cb89460d8f4e37dc05981770f3e1e8438d888b091a2f8c78483fd0c7a669431d804f216d0ff60bb80b3091a2f8c0c481830ea2690c74d4177911602cc2468be30c222ed44878b3d07fa1ad45ee9a4303061834b3f81768c1b12345f18611176a243c59e83fd0d6a2f74355985c87fb18341fe8be50f4e12345f18bd916b218445da890f167a0d6c2c280b30eb659ccb5085f317ce213c78949498b522c7a306cb1f091a18345f143fd891a2f8c3088bb50b0a222c1fe8a0112672c7c306c5a9178d0ff62468be30c222ed444580b31c362f1c1fe82d50b522c7c0c596730c1a1262428ce1f1a951efe4458a111a9518462468e4517c506c616b81b08c1b0ae4c3d447f9326487c05f8610888b0b7c8fc40b397b22d642468be3088a2f8423f8be5126625244288b3d0c1a2f7c39780b317ba1ad461e89ff007e4cb45c5460d888a2f84499894910a22cf423f8be5091a2f8c3df80b317ba1ad43068c3c9093161436b87c08c1b1efc0598bdd088a2f84499894910a22cf423f8be50f4e222c5ec8b5908c212345f189ff140a27f401f8c6f19d22e2c0868be710925d54a9186292bf1043635a94250c8e213c6cd8f2923863e8c0a98430816711145f089331292214459e847f17ca222c5ec8b59091a2f8c3608f0d0f821f0c30685850b060b545f38bb500c2213c35f81251716043405990688f7f11145f089331292214459e848d17c629fc2468be308fe2f942228be1111624cc4a48751031212646648be7109e1ee438d87a71bee1efc784494997c211fc5f28445091a2f8c5ed89491c0a2ed461e89ff13863a845ef86970c82391c5e34ea197b22d6423f8be5088a2f845ed8949187a27fc01f8b8b12664cb274fcfaf00c138164a4893317c211fc5f2844517b22d644be8b3d1c0a27fc4e1803f2ce22e2c9968bde9c0b11fc5f28be1088a2f645ac848d17c6156474f494997c212345f186b90d762ed44be8b3c926711fc5f28be1088a2f645ac89330b060f9c5c5803f13fe252461ecdf7091a2f8c6598e9e92932f844998585176a11142468be30d7e2cf4afe902092670efc5f0888b12661c6c027894917b662943a8494997c211142468be312922cf4afe897d208525265f0847f17ca1e9c6fb8445091a2f8c5ec8b590d7606ec8c88a151d42203a499c3bf17c211fc5f287a71bee222c222848d17c61f043e386ab09160b3cbaa8be7109e348c3dfc5c30c7911fe2228be108fe222c49989490f7e18a43dc8498929324cc5f0888b13d63b0c413493397c2222c62e85e70b061d1c61e87c688ff222c23f8c5d0bce) (q (ReplayFast.packedGroup 6 0x57a5ecce3f26221c625dac215073a022c0488bcd17b20134d3797db179200a43f88bb500f24a54c0f871b277e28825ecc78136112ed63b78bd096b3096490e870b31ed071610a839d0116024407483e51e32546494d83bb076a04b49b44091842a0e740458bdb042a0e7404597f5287e00a43f88b9f06f207e40269a6f19c2288468f8f0116ae20441df8b8b33ce071473b8091353907161bc945903892cf62b685610c69296e2a185350e2910ce12d804f086526d6c5790c48dab04f4207457bae8605949da4551835626d47bf4521873a020c2bd43b99462588c1dc437996b20e740458379173e10d452b8bd9187e057a1bcc37916b20e742308be286f311845ac839d0a422ed40268b3d06f2022c59d8029287e69bc36a8b5706a62c2c5078ce9127615440d795ef17a241745e546d596b214841bc94eb06de2cf4d5b8d971aca296c36a87af0f464a54547452196b20e740458520967b2d641ce808b167a14862258bd118ae14825edca0d17a12cf61bc8b59073a2ed45ed8461167a2f8e5b98be1811622146608d6505622d5a59ec04d073a022ca1f9a6f009a022c5e88be1167a1b84bb58d971a363b2a5f0c46117bf296c8af4bdb96b20e745da804d01162f3c5cf8f2506ea4d74d3781e117a2336ca3886ab28a62f325ecc39d011632bc5e84bb5809a022c42997db1e4a2e7a5d0c031042b020c10a437996b20de45c593c1073a022c0748b8b24420de42909a0893332c3c4cc4b8b873a2dce0458bd096b3020c400803117de020c5e880831ae52cf63678e84963f0b8408189072ebd2b760b7842108d52b669bf8b969567013460e4a5d8a22142c56c4567ac621c5c3899a910ace528251dc33724e242c24bac8611066343c790409b84261ad41cb96a71cd9025e04d8096828b0db47c99adf35a9000669f82e7028a00044544955b46a1144065860f1bb116e636285b92925056e433815a9293219c13643af8ee2219c1d7884492670b94450429783760a5a488c1ff155e540493e42a1854210c245ec42d24f11e9e4b084ce8c4f21d43139a230efe472a313c8751b9500a60148ab28c230fec7d344f786d20cca246c07904b66a821fed177276a0964d1143b3a3f2284a197c079040a096c55794a084a7094c70d4293902a0bbc45040b3825a0c82014cbe1091a0a4c5b98029178e2f8c5f38873280a2522014cbe107fa1e9c6fb80b3091a0a4c5b98975174218545f1802917be0cbc6598a0513fa31bc6748611176a59bc5ee864728be470c7d18d9b0842180a197c29316e62f845e3848d17c60ecc1978bdc876712345f186b5167a12341498b73178e2f8c2398948805300a45ed83fd1bee02cc2468be105262dcc4ba8be3178e189c5ee83b3142a22b42d285a90fba2ed458f86b51bba13dc59e43b381662f841498b7300522f6c3138bdd0e5e1bcc1fe87a71bee12344ba8bc717422f8c52e8da5076636c45ac8b0b1916178456988bd0d662ed412b8948917b322c13a8b0b07ae32cc4ff8d5b0b1e0c1a1d9c29316e612345f183fd1bee02cc5f0802917b6189c5ee8b3d0d6a32cc1d987a7174225d44fe8ce928be28146378615117a104421091150eb66ad44188603019a28ec4f848bd891a2f8c1fe8df701662f841498b7300522f6c3138bdd0d6a32cc1d987a712ea27f4674872f106620de3ad8691a3821c4a1d9ca09116627f46748be107fa1e9c0598ba1091a0a4c5b98975178e36946fb8b8b362a0f1c1d946278e5e1dbc3609a4932da354c2c199de82131a5c93b402982122d646fb80b3091a2f841498b7312ea2f1c0148be30b52169458f8bb51606032cb3781e10b3a46cc5ee41099bee02cc2468be105262dcc4ba8bc700522e845f18109171616a42d28b1f176a032cb3780791bb616745ee963b098a46f21fec3fd17c912062c299f287fb0a4c5b98be1016612344ba83fd17410cbeb378ea685272f84197829316b10ece2358fbb08d220449368d8311990a4e1d9848d17c62f1c0598ba10b52169458f8bb50b0a25544ff8d1f1c4a2f942408be7052621ccce38911171512067128be50f4e2f1c2468be30b4a2ed40598ba10b522c7c1d98955141222cc4fe8c4319d20d2c30a841d192a33843ad90e917ba517c566814702a211bc6989287057a2cf40f0838321250ece0598ba1091a2f8c42e83b2865f12345f180b317420c645f08bc700520cbc426885d10ae2f945f392390b4a2ed49c78a772e56342a197c0b317422f840848b8b090202cc5d08109171612345f18be1178e00a452e85a5176a0a4c20e8ad115ba25345ee832f1cad183648581c082572aa4348408f8d5a3c22014cbe10c1a2f946fb848d17c6181c5f3931f01662e8442b987b005217cc09586ab011e2dccce48ce11446288451488ad1a3e22cc31383d716b220dc5da8955126520de6fb848d17c61acc8668bdd1a2a2cf2313c80f08d21c6c15e82078f86189c3e2408f8c1a2f946fb848d17c602cc5d0860717ce215c04785f30c2a29741038b8b362a147c08483c7258e4b245148b590a5a22ccd1a846b24da2c7c2d481711179081e095987b011e20dc2468be328020cec59e82071c9520de302987b011e29fa095c60d1bee12345f1860717ce02cc5d088570c0a61ec04785f302566724d8a883714ff29fc12a807894ff52844dace15077920de3038be70c1a) (ReplayFast.packedGroup 6 0xd49bf8afb2f825c6c5e5402b84fa00ac1c3804d2242620c13c404d801a00ae158802b009a4074594404d9cee00ac13e827905622a7c015c04d0db63514015836f2f6611740418898805700ac041838a805701341c8802b10ca431a026c27d056200d49bf804d174e2c9412681f906923014041839d15862f72126c04d06de09f4050824d356e4e0c602424d84fa3a52026c029009a022c283839c809b01341b78378809b351413e824d168e020c9c1804c849b00d49bf824d21b64e0cab2424d8fbe00d49bf81f905ce093413e82b118c6252c4a78d1f18de13bc1ce804d0b920d042508baa89df514440080831b9214844e3424d849a13bc1c5808317a20934277838b0a0f020c2834547964635ec58845079ae60ac21c5c39d0716022cc2c44ef849a0ac4c33824d04fa0dbc22e803518ce3e94a358a3b019a529c547445d873a022c1bcd1110fcd013601a90db190e0284a82804d073a4dfc0fc82e70fbe0ac401485f70a8e3db4658845c849b0e1c126912100190936960827d073a022c5e692a9049a1b8c006427d86f2020c050827d0d864aa471d9867056109f61bc8083001a52fc13e44918e0e34d4382437986f2028427786d1158e1244cfc8a8718b60284a75849198b6003427786d1092113be6cb8cf12552124662d83918fbe028401a870c87170e7404580a1006a4dfcaaf917e86f30284c7a86cf1c76020c62d4341a706382413c42b181420ac4ae5839c8563028415842bb92e2288c901846f1a7e581472942b181162f2213ec0a1250109e6041839d01162f34041839d049b022c050803526fe2e7c5e497f51676349c6998a15129a36845ef81f8843317ec79140a18062022c10c80a1173d086610c8031011648845e842198062022c10c8b5717a2330466742198062022c5e8803101162cec5cf8e89163a0d7c01a937f078e0634026841714b21fcccf395a517c22f345e581f900525ca454181e92bf625343b390fd12e2288c393960515310856100987a82bf0e2c67b40d5835209f2050c18d0062214c02640699c46092201ac215006a01a40af8083073a1a5c04580a106f2283402680d528a245240fc976b178e2f3c5e68b3b1796119435889c72b7e2f244e791c733562d5a10ac15f01060e7404580d500d202845e68b3b17961ac40af8083073a2834026885301160354050803506f207e45e78bcd16762e7cbed8f29238e273c5198b5682bf057c06a8069014200d41bc8215031a00c4026944d17f6022cadf421582be03541bc800d17a2022c1ce8a4707222fbc3f2884d10ca00a405080d500d220042908a4702be00d4a28837903f201345fd8b630bee4714b09415f80d200d45c5880107d621f4018855e81ab02840af80e9042a0354018421582be03a45cf802917922f44034803506f207e40418a0d073a013434b8ef482bf022c1ce803100d2057c414886521f247448af415f86f207e4045839d006209e4c6380350106291c0509149009a5414a288bab083a2d8cc55964280d3085403480e92ee6373a034c215014200d41bc824d02be020c5068caf073a013403497db0575057e10a821917a2022c1ce8a4710fa431c0af4215842a09362488030842b093410a8219014200d41bc82b1010628341ce804d00d25e3c15dda6f179e2f3459d8bb32c2e1adca2942b1814200d48a4837903f23724c288b8b148e416c60282df181a48245a3424d8432028401a914906f21f54bb985eb073a022c5ab8b9f05620f5cbfa87e10681085610c80a106f20854bb985eb073a022c5ab8bdb0ed508567d2833d218e213410c8029014200d48a4837903f20e4452382bb073a50fc0458a59179e2f3459d8bc9173e2f44506804d2ed60854d379485190a1c947658a2105d20bac1ed822d92be29742dd4219843260fc11642198b160864960839c845b162c748837903f21f5475e822d073a50fc1268a5916762d5c5cf82df152a0d065ed8ab2845b020c79f42199d22022c1bc80a1179a585c59d8bb30432426428342198142022c5e686b7006a2f3cbfa800d141a0134d379452842b17dc9df904e814302840e2c08b17420e72050c0a12fb20e72050c1c501422f443648777320621b4aef9a99139a4f6cc8287c90ad208b435140a1900207145cf8035005245241bc81f9009a02845e4943f1bca28845e88d1f1fb21e6c5ab41c597a202841bc8091110e1b2482b915e82af3b1cb3889c5117d02866608bd0812340e436788870a0e3d6201ac0910062022c10c80910062022c01a80e9014203565e882b1110a31fc5ab40a186f207e4048818d009a00c4045803501d22e7c20e8a590da2491c5ab8ab503c242cc5e84035812200c40458379006a2f345e8876f110a1b24d28869f17b21a8201ac0910062022c59d8bcb06f207e40c6804d0cfe2f44442803505622e7c9998b5710a62a0c6e3875b353a13bc1f787330b0646243e38157054e296a01ac0910062022c0c6804d17a222145e58b3b0d620de4b0b8a5903f236dc23091c726662d5c81895ef17660b7c1a087eb163a0f7c1ee803501aa320c7378917018232b44618e8a812300a41bc81f9042a0e7404587f1012211840748b3b176a02845e581c50c7e2d5caf782df06822f44709804d2fb61fac1ee8de2814308541ce808b213208541ce808b012203a45da867f01420de42ca850710de))))) (q (q (q (ReplayFast.packedGroup 6 0x1344228833a87170034230950f00ce0e1c4ff8d1f09ea3f7a1c3c46132ba16845f48b7532b62faa1bcc27903f10dbe93b8de917190d06399827901d60d0413687af0f6a0dbc1bacfc909a26c321b7c77118d263ea1a0c00d01d62ff43b883410c7e301c634826d0f5e2d64d294341801a0b7460d80290e3609e415884612a1e2fc46f48a0f1276403439989d300ce1dc495e826d0f6a0d045bf82df16ca49341a4884b350e0dbc387856f17a61344b04436f877603fc2df85050e310d26d11883f1f590d069da83fd1056688a158c00d0562189c5d643318d623f3a16ec77110ce1cc47218e8106620b7462e433190ce390c19883af0ee204f4202827f26550cc639888670ee2208491a8f9305bb14d438842db95be27fa158c62704f20abe5d185a1173d0a9e42e959a84fb00349c48b7f33122eb2075c0eb04f321cc85041a9814603d2075c771035203ac0c6c08100fa63ea075da230ee2212c39780eb0e221a440c685332e4d06a639787710d221dc40d4884b2ff61cbc38880eb14c619dc33d86d70a6506a639787710e22183c533915f0dae14220c6c6d70c4e0634298855b0a3106363e282a704f60b6401c85010a061344533412d801a045e08b8bf081d71cbc3ec4089801a03ac5f88089022f2f042cf8bd281131dc40658e5909a21144425833b34460abc04440eb90e60b6a063c9c51b6501060208279008202042258a7e80830104d1199828083112c09683b7077e01040758241018e213408b82dd0eb609f208bc44b0082045c2a88cfb031a031c0d4836d0b2e4ed4c39800d00764d7c3be856b0ac21ba4280966a835300342258041022e154467d812d076e12240c6966c825b112c02081170aa203ac0c681a902ba47dca4b805d025a5374158827c8617003460d8c0f17fa5884ae142b1801a031c2b6877d330652444269446831b06346bb82b123ed063622592930b2e660c9da836b0aa2389c07581a9049e0cc436a80cd03190b760068c1b181e32445fe418d801a0632158c00d08964a4c1bb859733064ed42a88e2701d606a40ae967902620636a4b877d167a225a08bd82f031a045a020c44b067608cc020427db4464ed2020c00d08960cd419e833b03c2031c014827d041651440d58f7f05ba0ef41df92b102c223ac9da99830eb621340208c0f17fa301c5a48b010d62274450a4041a8a264ec9ac89ff140a347c637868f181201045f5427d88965032097c57f09f9031e22580c7067604bc7bf8078825f112c063833b025e06ac15783b1305d04be097844b077a0b749eb92b0825f112c1de812f018e0cec3a8827d344629cc4c6427d818e09e6c9b8078849b0cec119c1f700f1031e0638078831b60bc12f805b23ed031e22580eb04aa031a075d42b05b9031e006844b0aa233ec11988eb018e0db407593f30af503ae225855119f6031c1b6823335125d049da88eb0352093c00580eb279e493459e853f0eaa19ea075cd772f4249ea063c23335125d049da824f0896154467d824d018e03ac0c6800a849b003411988eb35125d040d4824f0896154467d8397001a3054b3586df1f124e02119c0cb03f30034a9741c5801a30520c6cb3d0daa4eac0878d7680cf450c99080670ee230aa050c84d04d9019e03c800d00521fc460d806726421f3c3e6825b191a326c94a8f4701126a7c5c0855b0e3614dc208843b175e0d2c0c69a7f077e10cc625924d026a2d9c05081c517fe1d64c878e8f18121ab4a6c8a5313fa06bc6218dd12ddd071603380290fe22bcc94a418d80521fc40339321191a2e047a38c9b04b66a7c044929515e600342ad932100ce10ec9b4813108fa028401487f118362ebc1a584110e361f3c3e68bff0eb206343d7870b18121ab4a6c89ff13fa270c6218667064606bc0f096ee831b358c990415f90e618e2050c00d109a18e4a87409386c62cba048da2d213e022e3bf800a810700e43728585351218ec3198503026e14fc2f84031801a29d45cb8c0f020a040452e400f85ce328c73a400d801a00c494f400d801a003c01891c7093e020a018c00d1e5e003e007808b16e600c2045c00f001a022ca7197ac81172e2c007c00f1e62003201ac0cb15d5003e045808309b60034c33838d001e6054048400f81161854006808309b6619c1c68cf7287e0e740e28b57179a00d49bf800f1f0e5f6c7178bd0801f2f2c01a937f079a0034007869710262f4450a847b138a36cc59d4091838a2f42045c1c5179200344449031038a00d49bf803116ae0b84006800f17a2569423d8ae5179634b4119408381062ecc0458ad68107020c04881f930960032048c08301261b84006840b0106024404986e1001a3e1c6e486cf28a221c46ae86e70d5600d49bf82e7031a003c6028b8b0abe0efc5e88b6303e2151a049c09300190246006808310e2431a041c00d006a4dfc04886db1a3a057c8648083061602820afd88700190246006803526fe0244041847b1e5e4ccc050c39d000e022cbed4091801a028404881f91716057c9158bd1001e20745b140a1801a0dd4a7283e31715003e01a937f0ffe00a2006c00f001a003c05097ac809b51dc421402b96c22a145a2400f81060e74045802b0562028401a937f0faa2d5ca1f97f5173e34cc1708029142a2504cf18ab310da01341c58b1d06aa2bec0079376809b21b4041839d0116) (ReplayFast.packedGroup 6 0x19d433d86df14612eb63138b6297432d6c5cbd09507452e2e97f95fd0f690b2e3da887708860b2c19e91e925fd2dfe700902c868f309c2198347091103de1c4849d027203da5b9c2e12fbd2d9636590fa96b3081487d42b596060ad4d1a47f1b4525b720d1c7d10345046e358811a805f1fc40174b499c4a69da437c86f3381009636280248a131424acf45cd8ff61732128c86b04a1217e42f8974965720040338fc492eb0f5c4008067102114ee40080671c79085e29d82168fdf1fbccd544918ff612423f6c7ed12e92b8620e8ae08237001408d49e1909e27823aac3830ea90c7e656831e81d71f3c0754445868a111242cc8591a2d0e6e3fa839a954b1fc4b874017802e2a922adc55b26cd2c369c2952684f709ec56c49998fee26621c7c7f7071d254e445895284471b2c111447988f23c1a580c7f126a52bee09e93aa95f3179ccd34aed851a5e32575d95d075d2b8e42b927295bb019cc864ad780ce645a56ac5512b31015602a84ac9587156ca1947f390a63972153c7f3054d2afe36c9952956b216456e4a9f802637e21c0c6d707010876295821c86af0d5c672404bb4ce012a54ec53b28b92a560b39266951b1fdcb0249af90b226ba543c85728bd23761b688dc950b220c97545758da615d253fc017153929d600a8a8c930b005c4c24a73aeb2112a533cfdf07f9298ea438ab294b710f496e4177aa0205da269c6cb09a5266e3698d36915f21d44cd433f867e22ba47fc87511fd291e03e8fda84a30fec128473d809e1cf243cc2b710f1200e441880294671de4d1e4a0d86d64d024e8c7fb23bd273636f97f2938f1b94c9a49a9acde48ea4a7c777260d2486cbd81c48e771ceccc3454b8a961a3a461c86723c122fea7b81c4914f327cd814899b292120a44bd47b15b122469e48386911f5bec1c3488daca60ec2444d51106dd221eb2883ae910b599c56c487da97a2aca438d17d089521beabd8ab290db4e4c1c34865a70e112a429cffd1565014e0298488847b00e465c823c9097690c6bc423d83fe00e411e483f8f9a405c40e835706ba11cc58c423d8da64e7411e988531d508f60ff8921047a31cc7b9482b81122d8a40ecb5306c62c4c80b84730f99020e372993510e6020a3f5cb6707fa0d5c5d7437781960ddc19b47e78ff220d23f2c19b196d1f863e287c1059e101204dc3c12a810036006809a8fbf00346c747db801a44223ecc00d114d079600681e48fab003458647cd801a64ba3dac00d15d91ebe00699308f37003457c40e3801a038a3b8c00d15a9025600680948ed70034a6f4759801a45123aac00d1351152e006854a8e6b0034d3d4719801a68ea387c00d32c51c3600691748e1700349f946f1801a6642377c00d33151bb600699608dd30034b0546e7801a511a371c00d32151b8600696a48db70034b9246d1801a5d72367c00d28751b2600695ea8d870034b10468f801a53d2337c00d2be1183e0068c228bd70034a4e4597801a518a2cac00d2991162e00690ae8af70034a5a455f801a541a2adc00d2a1915460068c988a8f0034a874531801a516a290c00d2869142600690d480eb003403a4507801a357a27ec00d220513d6006931889df00348b044a1801a38d21cac00d07290e5e0068396893f00344474489801a2d22241c00d17e111ee0068a7488bb00345d6444b801a303a219c00d16fd102e006888c880b003444843fd801a306a1f1c00d112d0ec60068bc0875f00345e943a3801a2d921cec00d16550e3600686ee870f0034603436f801a2ff216ec00d0de10b1600686e885630034610427b97223d545c7418d84720e2401e414d801a02245f88c1b17a62acc2ec814d172e678c014414d801a2f4c5f880891836518c0338029156617dc1258ab30bee17645108d1f12be20442de83bf0cdd045e0668dd281d716ec2df814d25b502263b880890d220034075827905ba0ac408b818d04f60de410984612a1e019c014838d070e27fc4fe8a091386347c62188b307221ab44b483a306de0e743948b8d32ae2dd401783c705ce0d2c49a846908320b121d1c00d04f203ac16e82b108c2543c08b818d04f60de4014838d070e27fc68f83910c7e019c5cc972317010e76006827901d60b7415884612a1e045c0c6827b06f200a41c389ff1a3e1724250947a87230034a878beb18121724b5a438d801a1184a878bff171e2afc6998a15115a0e1a1bcc00d06f109ee006827905ba03ac5fe818d022e0ac413d800d18364034033800d17e22e5c2508a0f180e18fc57c837988e654ba13dc0890ee21a420c6c771031a09ea1a0d359299509ee006811705ba09e415884612a1e03ac03387713446212c1a0827b350e114485783790d5650fc1c5848328f50e2e00683a286f31dc41a08089056211841bc931100be14c4d7343798ee20224388427b801a045c04482b108c203ac3b884d10ac6157437687150f8a09ec6364341801a1dc404482790562118403c929506823964065952e8683688c42592b91cb1045e04487710e26045c0d5807883a7347c01495710fb62e340e98b5a822f003413c8ec51f92045a044c7350682022456787af0e1642cc5718c96811300341a087350e661c6c16e827905621184a8780eb00ce1dc401483790716306c5fe8c0706de18fc507808915f10e2e1c580cb1cb24c4438c8ae31f92)) (q (ReplayFast.packedGroup 6 0x44c16f82e515b210cc065833b082258ec8e18dd9005228842f985c504590ca6362913f09aa0ca230ccab30906167c1d8802503ca026c1b7844b0e36071430c86ed0cb241a2376c1c50dae117438d8387238628a4459926d067a1bb4065898d066d1bb63e6821b068d186636b84110d92032c4c6833a8bb720043e896b30baf0b7c56c804108650f5663e81c485eb0db40c8402581360dbc38d81f905ea2b6407182e1074607146d88373075e120c2cf83b1346a2c0c36b80252f96400217ac26f08660b7c1d1809b06de07e41bf9831075e120c0e2983b17c909be52b81f883370b7c219416f8d561b0430c40f18f9e17dc921883081371c6c32886e3038a026c56c8c2101e1042e21a83b526ba568424a8f7f31d903c60cd809b075e112c4218ab30fea19440e286e30e421c7c320848308f6079422e826f01e20b7c17182e50866042c5118a21145226844a089d9116605bc17c82f501622a7c55a84690e0619c44b0892904ca1c24288802882df120c0b785c5005105be22e84830b46164c1ce8663002e04a623984ef0911042e179845d0fea11ec8e18f1f135e34fc41a8c070bb60e1c3b2816f0bee19c447785d7181e02c41ea810b025225ba078c71b0896194437181c510860ebc04d845d15b22acc1d18d43182a308c0fc832101461c6c6a185c30ca2120c1b6838301e210cc2448ca10dda288c6f280288ddb19444d08ea90b261bb432e8f29070e1b2c8f745db8fea3c7c3b285da98472b641d183f108962acc3fa897718460db40fc4c2381fe170c22e8ab3090610cc01485f72486379260ac09b15b21944371871b1a860fc4421830f080628ce286810f12ef0eecb6f80d48c333ca41c345db935e34fc40b450d80fa0354025426f95b22acc22584110d9207e413783a307e20db48b6925484df1174210841f082207943fa848308f60b8c172859f01964d2483c833b09120cf40f081bb04de1d8c2fd8831144628844d0894113b214342ed80b1002e164a137c1bb01a21ef43b888b7095e00441e5826f070d143638186711252226c124850d191117f61f892551a725e84188831506d64a6a0cdc843156628cc1c386510dc6026c56c844b0fea0714390864109061c6c4838a23182a066c30c91c283372acc241844b15b20e1c3ed8c150bf617f432087f515be273c48389db1836308422e841d083e205c40a8923131225dc124819b000a353473686af099925de40b89770fea19046448e55000a128c6fa8d4d0d6235a2610c8811f553076bcc84329837120c2fb8c159ee221347d581e494671944371809b15b20ebc225884315661fd40e28641090600a42fb859f076201e436584d5064e3fbc51986a531de3a143ad8e3f259e012c1f586c8981f11741d187f508f620cc69f8c070eb61d940b786710c1e59ea603c7f5135e25844194be1910259f204dc84317c2026a5fec245048e1dc25f0cab309062f7e2fb802881371c6c225871f0e42194437181c510860ebc5ef8bfd0136120c1e5c59f2cde0ec204dcab30fea1c8438f86410e3610cc2138be101361be4967409b980e0e8c21984270fea190423d809b182a20e43ad87630eca303c24487b50376306c1e58cd921e9306e3448817120e1f4c4ad895121820eb260aca23144242f44ac805711360e9c1e58670813710cc213839903ca117404d8f6c980f0e8c21987f50c82091c0da8c06981f2204b124c07884e1f4c81292cf11ae21340f2875b03c658942444be18c8210cc38d8be120492ff632886e308f6112c24186410e42210c55983af0e361c7c0e28bdf0fb62bc40144bf186b20e725f3c47307392f962cf83b097c7168c1ce4be1909a32ec0f24af18fea171448392cf136210a42158af10b752f7e17083a317ba2acc2258641090611ec22e80290bee17145778bd314412f764408cba82e7038c968416f82e605bc2aa460f8746183c2778d79091121164af85ca90870ebc22580290ff6194437181c510ce120c38d81f90b3e31f4313826d1ac60ec45ee8843108a6c4cd11807305563b143e186e507152f764338d6304da189c63e877f0eee688c005838b20ea032401c81591cfe3a0407d80f5027a0e0c05d4bd38ff6257c5e985110b752f4e4af8adf0b7a0bb44f14bad8b9e0a9a2b4c78b0ad265b25cbc8732ea92afe5a386bf177d15a62b4855d27aa2afa40ec86910392afeb6d86c1306a31b24d9c9ff1a3e428c56a482b972e2d6c5b1887309e6020a40ec9b3108d139e36284e6810720ac1d18b5f01062d743568bad16a600a45b087fb103a2afc5b3885d0d2e3c242e78b56957f00a45d68b5301062d8c55f8b5516c21fecba48b5f0746219c5e9886116b648e4461858516a22d3cbd48b310dca3a5cd448ef90c6624fc70d804f1c1d2f4e1d18b5f01062d74356881d0fba27fc5b08029137e2d8c4338bd304da2d425e9c39918fa4afa55fd6b9074520765d6881d0745020e5af8bad07462d8c5e98ba1157e20740418b5697b7191c3af8ce281072eb45b3957107462d4c42e8b5101122d8432380290ff6173c5bf82a7257e1ad43598b3116aa16a40418b12957f2e845a8808916c2191c01487fb175a2d4c4618ee934262d3c7b085e92f522afc5984bd992be1fec8e689bf05d629740754bd396c60e8c5ab85a111d62d6a5e3c079091a6a1c7d04bc18b9e347c4af9284976b) (q (ReplayFast.packedGroup 6 0x1172274c1c50d2e1b641048ab3075e173c40081c1006a1c6c27496db04d63874005855d0d9213f43618f208abb1b6444582d703063624d2544e9838a1a5c36c8209075e173c0e08399006a112c38d8387075a222c16b890f1b1256d41f395f90aba0624ca843ad95661c94400843308f6117436484fd1e423c7c1ed8a2115ea23b45ec4209838a0704475803483830ebc2198035089611ec38d938515b2038c0e081c5075a1b8c1fe864f005213a41c386471bfe24ac49e893704121bb416b88db1ae20e8c36891932bfa0e72376c88b091222ac35b83b10b0a2124a91877d0016060c66342098ebe1d8437b8209272d193e22583ad07fa1c8c39280e315b24e141d7843308f62acc21380290b9e0a6c5118275100e0f442678b071a7e2bd43b286010f79186604c8592894f164c2538a9e89cf0fdc2c18ce689970d0c1ce43ad838200d40e280e315b24e14219844b09ce0dbc3ac80290e360eb42138ab318e23a021d6c90714461f4c49c87210e3e2004230861508f61c6c26583ad074e046408183bf0ce21a2451688631d021e9c55944cb9002118430a84cb0c4e2aca265c6f9120e4b3c51186010bfe132a273c03513f60702265c6f9048a133c3de8a2b10c50a6e85e89070c9e1bf437d89e312b909d64ad8a230c3107060e081c483af21a4d6e8a430512017c27384bd0cf507060eb87cd074610cc56c845d08260ebc22582750dc60ff4328803f12de288414d803f12961c9432883c10866104c23d8ff103c2253c1c386db0c8e07ac3fe8b73127a02c40e08e7885370ff422e843308f62acc27e82712386250441d427580522b6422e81d707460f043e684330826038c9c283af089611ec38d86ed05360e1c32389bf0f362c7c5b98907354e273c49e80b112b607b40f58e73074e06bc13a86f90fc61c7c32f8a9f0ce21a3426587bc8fc736bc1b7477b84ea4b9430c85ff0e3e1ef4c2d429b8dda084c56c845d03ae0e8c1e087cd0866104c0719385006a112c23d867f210a2acc3bd97010ffa241cd538a21127a256c73983a704ea0a6c38f86188ef72b6422e81d707460f04219841301c64e1422587590dfa45041d381af32e2256a376cad908ba075c1d183c10866104c07193850896122435185fb070e45040d78e73127a255ccbe87fc8d47122456c845d07824e14219836f0eb2435a0ebc03503ae1b8c316ce25038918661d483a70206040437c82450ce220e42ff87bc83af2b649c2844b0e36075c0e290690c3236c424441d7838a075424481cf03ae11740718ad9270a0ebc01a844b0e3618643608d9d1dd60ff41e38029264a173ca16987d109a21cc5bf86f50e691866219845d070e17ee32397a8838307044868a8a8abb222c46f86d905ae418401e95b5056e08e2274c6c10fc500d601a81c4809b21ac7718441009a21e4a01441989763e4a1e1d83b306a5062104c101020637aa01ac0351566189c012409b86220c540ea8394804b11742258209070e191c01a8ab300521fec04d836f0e3600941fe886734263ba409e85ed18fa09b42198ad91ec25ea424486d90011009604d8025041213a41b7855d0746112c0148209004a026c1b783c3083217d60fc856986da5f2c57e4419874628341b743c38e4a120c1d781e508ba0e1c32387fb08f624ac56f8b7f126e252c1df83db15ea0f0ccb281f8878710cc1d785c50ff611ec244834703d244f420c841b0f7a0f0c2fa455d89061b5c1d8859f075d13a601483af03ca117422583870c8e1fec1eb8b7e8413026c1b7803515661c6c10481c50d8241a44a787770cea65b42b4855d09d115a63a287c50452576a104c09b06de00d4559871b0b360714b6d86c120d2253c3bb8675039e5024104996d0ad2638c3e284e989d238b201ac09b06de00d438d857b875e120c2cf8329076110be33b86751462611429f881b234217b2214c7f519d237fc37a8830859b07fcc5d418d85ae0634d2c426b8d8e1dec0fe82cd0d461f14a168674806b1c6c04d836f004a09ac014844b070e191c3ed8829075e1fd424185f71ee24b3c426857b0b2e079416b86d9183656d456c85a3084e0e7401a843284d70e1c2258025090609ac0f280290bee3dc2135c26b15b2112c1c38829004a1c6c21486ed0b2d10a61358ad904de122422583870c8e1f6c3fa8025086622ac04d836f04d62b641c384890d6e0ec40e2862d08660094214842d085e0ebc22587f5090611ec38d861907461bb41fe85d90bf602c41ef98428bf72bd43de85fb1ee11bb660d80288c330ebc241861906fe2f8a30ccad9075e026c1b784830c322f8a316c43309120cf41a687b5073a1866c1d9830885312241c3843303d21f6c22587f51d6a0d343da839d07ab234c03c426b8896120c01283af070e1f6c24480290c8e1fd423d85f70b8a241c3e992cf15e226c4215842904ea09ac2de85bb020a1444287862d11ae1dc2034c29d00d108b651791c2804b07e41d7802501360dbc241871b0b3e0ec411683d508660b7c1d181c50bb71b5ca4643d589060f5417a83a287ab11742ed83d507f908b603c8ab30e36026c1b784830b3e0ec41948387004a0794225822d03c2069c33b86ab17be514a116c09b06de1c6c241859f07620ca430c8387004a0794225822d0dae0712116c19315661f3c241847b322a19d433b84bb0392073c03083a3000e) (ReplayFast.packedGroup 6 0x2884d7b82b3283505860b08ad9082e2f4c966410b8b86007422e812f006a112c23d871b02161b8c1b788c310fe00a438f872115661fec91c8e2510422b641d183bf082e0b8414d827483b3386c43f8079104208141449580821704bc01a871b02160764124966f1c2e3baa124c00b019a21fc4618799109254220ecc12f006a007403e8e1b10fe1c6c0ec80cb00f21e7c2ce975b285a4fa20ecc87f33e61614386410b825e170c00e803503b2002c0ae810b15661f6c39a86e10eea092212fd0ef18f60e5a124c00b00f20954ae08a6b294243bcb1141d9806a1c6c097801d07fa170c22e844b00fa03340ec82490be214fc12f887308a2211a12fc38707fa112c55984fd0fb61cd4370833b066a078412f8e21142a3aa4a3686ab1319097e361836b1c7219ea124c13f0b8611ec089817d02622bd40b486e108a62b6455989612759076609780cd027e00d400e83fd0b861174225847b03b2044c0be813115ea05a420886e112fe2b6455984fd078e258479041d98d8238dc2f8415d8d8230da085c451084500761d7801d006a222c0858637006a042c00e888b0c66062c1ce85850ab9042e0ae803502160764445893e83b300d40858e1b05aa04bc0ae801d11161264c5995008217057401a888b025e1c6c371824902161b047869501030657cc24b836903061b04445966f019a3dac70b81d90cf90926371815d006a222c097871b04923f4c12f826b0f9656d43178dba84d70b5c243425f8db2121a124c6e3003a00d4097871b0dae222c2c287cb059e243cb39803b10923f4c34d415d803a00d4445812f0e36057491b86e30492161436b87cb091618ea124c13d090e11cc1b886d9121e06c401e8f9700c10576097801d006a222c38d825f09d20574b378c37087e060c06698c90c7234347b5858303b2455a0aec4e9006a222c097871b1fa609240ae847306e20b5c487803d310a56d2124c43d08ea56d20aec4e9025e00d4445871b02ba1f043e1857d059e121400dc01b0015057638d8035025e09247e983bf36360eb416782b7114a05741ce826b15b10eb600e8035075a002a274c25f006a04bc36c86d7090f2b1c752870c84d7122422583870c8e09aa124c88b07460da4565959309ee092471c43ad911637ca135c0af06b22dca12fc01d006a222c371903f18b9042e01a857d11161c6c3bc89eb0f821b04371401d806a222c097871b003a1b8c085888b104e386c312862113d60b542b695010931042e62e85e7103d02ae5428850803b00d44fd8035025e007436b80ab087a0b3c452870c815761ec01a401d806a222c097844b0e3600741c3825f2a0202ac3ad875d040e2acc1678b96815704bc38d80351116097ca80844b07fa00741c386470e461c9403385f308f6182400582cf114a1f2c3e1839d0b0a2b2c31086290efe0ec41d1810b2842507c24c8ab315b2122419e83bf007e1adc4e78a2117b620e446080ab16e5097e2be856d0f8100764458f0d1b82060c0b28d0d1ed600740ec8676803b07fc00e41b1911606c2085c71b025e00d408583e70b06222c0ae824930f618ca124c2cf056e1f1a0aec3e726ba121c70f410b806a04bc21a888b27da0ed412482d5059e097c7bf810b0676123c0ae800b30f63372124c435111612640c48183021d0826299989483830e8c44584330f6a0d0c36c82d7073a3dd475195fc82df0a44124412f805207140e0812f07fa058691c8034825f0ebc0e08399086600d4225847b0e361a5c0e287250b9e0824559826b09120eb4445812f15ea23b40b781610312060c786838703d22f644e78e6d1a9a1adc26283b10b0a1f2c27c82d52fdd0586225843303820e641d78697038a1c942e78209156609ac244812f08f62bd4476816f075a00d438d84e902c20e74786880130ba14e20b0c3af02c215762d383b08a7310e44458ce70b0618dc57d85f082c3222c2c287cb05aa3c340b0843907ce3a7a274c44b08660e642e78ab3091205bc445847b070e14e40f48bd907ce273cafc8e6d0d6e0ec4a41884882df11ec360816f070e2f644e7412f84122acc1d684e9038a00d4445826b09120ebc225869710021fec0e084330e36044c2ae83870c8e193c0308583025e14e435586d711560ec416f83a30b4e0f941ce95f930f6339a29cc58311161f2c3e082cf3636002c2b6856b0a7213e41d88ce70b4e0e72097c5831116060c0c5803b0e1a1b5c25d88490f9604bc167856b0015193e089888b00be0b542f8864f03161c34376c5851ddd193e44596d7349656d4706800b0f4a578c31c455d8226071401a83ad11161a5c0e0871b0d823c340c1855d18b201822aec3ad006a071434b871b038205863608f0d0872060c03e888b20d23bac06a853902c20ef2274c1c5006a222c34b844b08f61c6c3ad87db0d823c343e187c1027e0b542c1896100c2044c57a43ad84d6082455983af0b9e112c0e2869710021fec0e0839908f61c6c22e86c909fa0d1c1d687db0dee3bac25484e915ea36941ed8a151d7e04764d0811d0b2513a63b287fb12c20e6c3009240875b200427e86c908ba2acc2e787250ff610cc23d871b075a3c8478f838707b6288c5108eeb15ea26844a6895f239a12a44768593012e29748f3426b84122acc0e28697038210cc01a844b08f61c6c36c84e90fb61bd4b6d826b1c3a0e8c0058a6f0aba)))) (q (q (ReplayFast.packedGroup 6 0x327c91b858329ce4fa4d4b87be82bf4bfc3e6818b05966a24978857d18ea057a144c59f110d0a162d5888c839b10ccac48229111a10cc97f87cd0f6a0a140e68c5d0b06544a142c7b50f9a0b5c2198b4f25fe0cf40338b8105062dd41ab818b11160eac20892f11d4621f45b5884f04be00fc510959110690a0e11484dd111901f603e80813199097e1df84330b862a140278b810f86213cd7f425585ae339c2c1863701ee31742f8422db0f618da114c229045909263ca86e505ae0adc2ba84c2845b2dd421985a116e108ae01f8b6a845310cc1058b7c842b220cd7e420ba5fe1ed43e68b8b2ce6265c6618794839b220416b91b70e8e327c62e8b1a83270bcc1ad805282cb2e040208b98806b00d40e2415586be0d6422e9af30745006eadb801a825f0cec2ce821500f1042e36f80d59a3201e2034c451271d00d603480350e36361c3718035021604bc0be8ab30fb600740b28155045203520aac1650e3600740348035025e05f40aa844b1b0e0ff4391872502162acc3ed838708ba15f40e681930cee19ec3d186d70a8a0204323847b075e14cc1168ea90d1a1314c3d856e83271c6c01a812f003a01a4085844b1b0e0ff43928723039a05f40aa8ab30fb60e1c03c81af02fa2acc22e81930392073c24483a30d8613bc1d785450c8e11ec11689411d520c1c913868d153e0e7426383b10196376a0e6c57d0a8a02040be81551b0e0ff4559844b070e117423d86ab0cee06bc03c99151a32073c16c848907461f1435b856d076260ec1d78061045a2504913973f0739059638d801d00d200d4097817d02aa112c6c383fd02162acc3ed81cd1b72035638d801d00d200d4097817d02aa2acc08583870896059406a41cd82fa2acc04081cc82cb17cc005816702ca0cd419d81e128a61aac33b822b1c710556426881f09f903560858035025e05f455987db08961fd41c38069003a117423d871b02aa213443f83fd0452002c12a80d50d561eec36b86d90912082c56c825f07460b04124942b067600a40f096ff0bc9097ec90870c849309240d5807684936ab431a40d587fa05f4559867701aa097c56c850d28560a24124828484bf082c22e425582fa2acc22e86e104a908a643f83fd109a05f4559845d0452111c12ac20b15b108a643f83fd109a05f41148ab282ab042c01a812f02fa2acc3ed8069003a112c38d881f07fa13f40aa81cd839a08a622e820b15b2080603c82552ad2080485a80cb04bd082e1e38ef31442347c014902d075d073603e817d15661fd4208844710662b64510803f07462ba403c415582fa207c27e83fd15661f6c22587f5070e11ec0058799027e21241d8815508221b844198ad91446288401f8ea9074636c424486b729ae50948488aa900520bbc4df415582fa207c27e8ab30fb60e1c22e844b039a1aac36c822903c2082c73681ab18de28947798ad9077a055431b4229b55a18da0e6d5b50cee0a0c16c8229039240620bec873135a65cc22894428217042c37183ad02fa073403c417d8e36042c3718035025e007436083ad07720f24775817d00d2101c34e9aad0612370431a440f8c1218d2203c71b02161b8c360898d0d491006a168eea82fb1c6c01a812f003a042c37186c1075a0ee42c1806102fa0f243d480690c1218da1e4c6c1077201f46bc82d90f8a16142c184bd1dd50ee6d218d7925a6002c2be9ae90f890eb608598e90dc50c26a16869d1a4a0cea142c07f080e103c370985684930c2419a4161a06e1172085c71b00d2361c01a4069825e00d4085857d00d21de4040987b1fba634c03c4069806a01a401483af1c3621fc225824915661fd4085857d0a8a170c00e845d025e1c6c1c387db0c8e05841d6860104ea0ec491c8ad9082e0ee41df8401050a0e8c3e582e12e021aac48389cf12b61a34a6383a7098e04145fe43b98e3600d4034887f10410eb6323826308f609ac164d23915b109ae3fa8417107228844af85cd17a505860b0803480d300d4085857d003a04bc38d86e304d61814034426b81021de4360940b0f8a1d1416c4069806a112c097801d02160924371838715661f6c135863105920ec432383fd0e461c9427e87f50a8a170c22e847b075e08b4014890700d2169c1ce847306da032c9db4333832601e2164c44b070e191c1248ab30fb60ff43918725003a13f43718035021615f42a2845d025e11ec38d83af045a00a42e187350dae2acc3fa8545010256e4483806907020b643e2856b0a0213e401d84bb05370db4c18406987fa2acc22e93ad09fa1fd41d186c316160b9417187191e42285c300841f13ba01a43b885110e1109ae2e18ab309fa1cd413a83b104d600a213ac07f1bb6032c240426bab7211742a283fd00fe170c38d84db04d6288468f8b0b074615f403f870d019611ccd1a859d191e0f22135c4db08f611741fe871b151a470c208841f0f7a2bd408985f10a7e1c342399a35021e0ee433d422d942a288c1164249806a042c2be8081003a04bc38d887311861df437197550f821b64adc83c8821700d408581618c42188c2f985c3003a1174097844b08f61c6c014860730f618243fd8ab327d2092470d826305921f1c3ad9a4305660adc1c3864706760ccc065826b06de1c7c0b0426b84be01e2124c71b27d22acc00e812f08961b8c1fe84fd02ba0e1c3ed8fa30e6a) (ReplayFast.packedGroup 6 0x1f34160862706ae1ed43e682c105ae022c105807305b20cf40e0804300ce0ff413c838700ba0a7cafe817f11120864a3c85830afa0f9c31f83a308220b7ca5683a315b2593412085190e290866afe9ab50ee61bac3048cdf0b3905feafe888b04f20b5c36c9061301a254c375987b2a110176105833d0f9a1ed416c807305820d5c0e08279070e010c43e83b105ae0e8c04584830b2e05fc02e86ab0db2222410c8028851310b43b481ed1b4d0866033863f07fa0b7c23d82191c02341a10cc5f70c7e0a2410c887b142a288c5808fbd054a1552144caad186a399202ec2d700ba1f120bfc0430b2e120c1fe875b356a1dcc114817f15b23a8c24983bf005217242fb871880bb010c1fe82d7074644bc144805d0aee0adc56c82290eb63b9215bc2d71d463b94d5a87a932e90a2689797e10f521c4213cc2d70d9a095484e9a57209235d212fc4650051070619e87cd0f6a0b6403982c106ae070412a820b04f2120a101da430405095636682d703160a7c44595fd25fa254cd2186eb0c1209520e0c87d0faa082c16087cd003a0d5c04583a305be0b641c387db0c8e070456c825f100208a401f83cd109a14c4510818b25ca17cc31b85c31c05097e160820b00e60b643da87cd07fa097c0c58289056e57f212fc2c10f9a082c1fe888115b21ed416b807305b20cf418d849d092a05fc12f431b8416120c16087cd0faa0e1c43e87db003a022c23d83bf0052191c2fb92e5144225644ec884515ee040c248425f910211dca73845f104e161c9f441c184160b043e687b505ae0cf40e08aa707f9070643e87b50f9a0b0416b807305b220040e0884d0a62062cafe8ea3086e669470641c190fa082c3ed838705821f3400e87d506ae0ec41d180730116097c1b7831b0382120a18dc6470fea0b7c81187f510660c6c1ad8f391a3e273ca3684e11a990d6e2ec83ae84bf191c3fa86af042a273c510825f28d90d5e3da87cd05820b5c16c85750dca0d163ca84c303ea01e2114c03f25cd061637289cd00c20614114434380724a22184c883051248dc500857f18b90b2e88d88a08513220cb5b882705a2386a12fc31b1065011612480448417082cac4422b84be08a2105c88701160d14875888704161694446407385b21ed43e6833d00e60b0416b82fd059608ac24187cd0f6a0b64160833d00e60b5c17e827985120ec2115c3090f9a1ed416c82c101160e8c16f833d00e6222403ec2d7360a013c445822b2bfa062c17e83b1039a019c38d8e1f261218f43ab83e702ce1ec413c845f00fa0e1c31f86af22190c2619e87b505b201cc16087cd05ae0bf437741cd85ae327c44081cc85fb00e43728e9d051608fa16cc08b25fe132c1d142c1ab1207120afc18b02be1d3a10ac9c31a3e0bf20afc88304561d4c29e821480e701cc160815f0f6a022c039834510562da497f87cd16c64c042ba82cb911a1694443415f910e01cc0af82c18e5e56220afc15f00e6022c1a2882b16d20cf43e692ff0822109c5a89589050b1d440c283e90f6d057e3da808b00e60d14415916525fe1f3419e815f2b1108a601c82cb01fa002c05d8139335d057e4158b690e360b5c3a08b67109e3254c4c8a210bb2347c5ad880f077e6c12039c15f01161ed43e6833d07460b7c1a1839d058221f40e282d70e821d443a1872f00ce0ff40c282290faa0a14426853111be013c16c81c50e820ff4160887d067a1f343da815f0746022c16f83430ea21d0c397806705ae0e740c282290faa0a14298884d1a763a8c56c803f14421b6441c875b0fb61a8446f8d3b00e6058c0b3825485b317cc9844285873a1c6c1428ea315b200fc6b693ff1442285478f8701120d0a160c282d70e36124c24d83bf07d21e747dd96e115b2283c2f993ff19d20a141208f1f001647fc3ed42cb81923d42160c2c10e820712160c7cd02be1b443da833d038a0b5c3a1887532990a160bf8f1b01920a34ba78168850700e436f850284570b4414696b682bf057cac4822a84bf00e436f85791efa402c7c6422b82be07120e6c3ff1635057e38d808b0f6a1f3419e82d70db21d043a887430e5e044c3ea815f039a08ac1d184830686254c1ce422b8f6a1f3416b808b067a4bfc1a2895316b5073643e87b50db21f3416b8081039a4bfc70e84c3050907361fe81cd005108a6208842709260f9c56c41cd88ca38743ed415f8a8a1c6c19e8029105621d43be8345329a37f43e4847b07fa104421d83b10ae215f456c84830fb217246f493ff280e285c1238243048a00c40828103102e1dc4255868881171f343da833d08664bfc114888d02be2df416b86d9039a2e0c43a8d9f01161d043a1994d0886002c26e895316e9022e43a82d724ae3dd404541cd886608a41428433039a2e0442787b502be2df436c87cd05ae2d3c97f833d16ea0d5c0c5888b360a06c420883e704be2dac01f8a212b221f9a0e6c8290f6a2df43e682d7045222342198b4f25fe0cf426e8b7506ae062c15b9b0482bf10ccac4815f0452223421992ff0f6a1f3419e82d7360a544a0afc43311122d3c97f87b50f9a0efc0e68b7d05ae1b345bc863f05062dd41ab818b111610440af887d056e019c5c0884f0456170c10b881107ce283c95f8dfe8457222c0c58b4f045617cc9b6422b8866213c2088835045a288421b822a856f222c62e83ff07d6)) (q (ReplayFast.packedGroup 6 0x1e14c3d442589aa1aa2117c23d045e353a1bbc4731685092e0658ddb292a0cea11ec4d51c9d005e5d5801712420d841b1823c802f2fec5d58c1908fa005c1bb876b0fba092c4fe84ab06ae33a469f8b9509561bcc3ee89ff13fa33a462188330eb61094602863f098e121c31f87dd13fa33a44198769141222cc4ff89c317a229c4400881712f25c04a248adf16c60bbc44e84af26a219a493681af0e5a14747c98e99117d131e5ca972316f9109626a8dd500f23a1c5be424b802e11f43b580290fee0ddc3ee842513fa17fc674824a884b131c00b80290fee2fec23e84db0ed61f7478989ff140a27f430089c318de33a44198411267e56f420f8475102a2d8c489898909ba301431f8d7f1d162b7caa58eb90849137626a84dd1c9d131e5fd8bd114e2005c23e876b0eb6135c3ee84c713fe28144fe89c31a5e33a424384f9180a22fc2398b4724d60db45b1850d83762aaa27cc47d002e1d6c26b8bfb0de619fc12d832707562d8c5a381bb21a1135e3558d6f0561131e5be95bd17f62f443b586150fba28144fe8a0918de33a462188b3090e131c602876900de1ef449a88fd09ae16a42378179008e5a62237c46f1de211aa26bcd31188e07a405e87cf1afa5a8c2629a0e898f005c379876b0cfe00a412d83ab0fee11145b1447783fe43ea22cc47b1386356c86e9457118a406c3b84425833a07ba00bc47d002e071405ccc190ed62fec05c837785620c8619387ae81732eac5e88c0d172a02e47798ae314462df445685a9010a08f65948473168d02e660686412a3608f451188ad010a1f7405c8b46847b546c26a875b172a4e14acb85f31a9e0c9c03c80bd168e3a1c1b0800f16f9039e4fe875b25a902e65d5833d12420d8c11e8b28802f306423e876b0172039c190803517562f445b1883f006a0ac43ee89fd19d2281463789ff2a3651446068bfb180a005c1a387f515c63c7c86e8a870426366c2108d68864311f405c80e70ed61b9ca8d82b1038a2eac6068bfb180a2b8c41f842516fa07841bb88be81cf1dac19387af0dce00d45d58bd116c6532c80b89ff002f356c4e187af181a2fec5a387f50e4219040dd90dd28ae19a453f80b1002d02e61f880b90e36039a05ccbfb181a19045d581c508fa1dac05c82b10bde546c6028ae316fa11d420884470892596ca6b987b0016141426285790add02e605c83f101cf11dc03c40b9981a1fd45fd8bab038a11f43b5845901ce131c05c9681168d039e22c83f1146502e61f88321061e02e4073836d1a9e17ccb5144c787e20c84a20830e849f0fc470d824f00f1094e1f88d4304a6159a0e5c079104a386c2f481cb24e90cbe26b8e4e84b70fc419784c700f2096ccec44e9869633f2197c3f1065d13763c287830036002c75d8397019a3922265ce110015131e88a8079222e096cd4f44ab8ff253e2245cb3908e62dba243ca8d00510b36363940b31920ae4166447da2a2071223bc8251c3617a41274475b46a17f218dc4d70b320c6a221da870f16448a21ec2e3126510563ff81030829108e04481c4880f22cc94743ff898a2b121e9cb95328230321e4d98f17dd0ef65c783a50d5a2cd41938b908773131415143ad81a20e5a1d5c06f13d10e865f486b9176d0d6e5d18ce116e90d5eabc8c18868f59a460c433780ca62bcd0842b7856e54a45f6424f849e6344025810e863758ec7b542d997ea2e8c5f48b75167e2e3444f808485a72fb45fa8ba3247a2b8c5ba42b78bee2c32159c5370a3508d60e3823485572ec41b08b4c851f64745d5423583ee4a4c19b823502c60aac22d426b86965452131c34718521172123c7f70bee3c4a122c8c3182508de3fd86f3006a11ec38283d30e0d07661d787fb0de600d423d8905120e4b3c4ee89b108561c1c24885d10c2505ce219817315b1055620b87f5107209ac510824313b262b2018c15500620e1c70d874903b1055601883871c361d242f3887f02aa1b046e64155848a00c41c380291c361d2443f87f5046e0ebc07186f30eb237fc49e890713b60dbc2198ad9006a11ec179815500ba42ec123875b348604fc24842478e9221fc3e192e905a61a8a122ce1b0e9221fc1f941558d561b347e78488806319fc0aa845d0eba191c01483af1c36098c2e187f50de600d423d8245120e256c4ed8705315a144491c8ad9082e09ac1238601006109e63578edc848b386c3a4887f07e6386c56c82e1046f36ac1d14155870e08dc3868387046e0e743798035048a055464f8a11031228d20aac803091221fcd79882717c227ec0aa83a3077e2b6451c836e848b0e1c11b8803007612242c2887f0fea1d7441486f3006a191c23d80291c3648dc4f582d50e921f2c4fd86ab06de09143cc829105720acc14781af194e27046748cad13ae37fc6fa90910e0a62b44e884a30742486c56c42458ad6328427d423790fe1fd43ae8647046e317446f848904f20ec4a9985851c36091416a87490d561f2a13cc87f0c8e1fd411b8c5d11be12240c5875d0d6e0914413863d0e821ee42be836f26f62a8c60e83a2848b062c542837306fe10cc75b83a2846f062cd7d42198a6a146a105c57d1eca326c12d847d07d215948d0863880632b6422580350e0e0914382847b0922143c01883c5229a1dc20e0c4a10e2505fe11a82370dca00f2045c5cf257901ceb1c871080bb) (q (ReplayFast.packedGroup 6 0xc0048ad901c600a456f8dff0fa6241c4a5893d1272276c71283a300ba0f0485d94c7082a6024248810506af1d8c45441cb8006072c71283570052090c1d98bb118162da4600923917361ffc1a3c1f3068e2d32121ce250e6221fc91c8cd104863d84a8543b380060d5c01487f70396389402e873110fe0ecc5cf8ba516da2e9c5a9863f05be169456f8b9d1296161491c90db18c62cdc3728e0f2766386cc3d8de68767000c1ab80290fee072c712805d0e621bcc43f923921b64afc1d9831f16ee2de431f8dfe8767215c02e896d13fa2bacc9d87dd0b4a0b341de96cf057a3714c898bba863f215c3fb8ce9188607ac77f985f06461a2c3438685063d0d5e00181cb04cf1cc43b78713048721fc72182672e3907ae42b8ce918862a341d941cb8006002486d938506ae00a40e58bb117ae2e0c6098b9b18160d2c17385fb0c8e37fc3e98b4d354e003c49e893903d60d1c3288e2516d20f047268415143e2dcc1d380c504861834471434797ae000c43f85a5178a16a42c286e5165e265c01c87550a06130465083468397000c1ab8009270a436c0e58b6d16f62de442b86472386288c4838e25257d072e001853303960d5c0148009270a436c43f853114a22e7c5d48b85174e3894d6e82e713e61d7432389bf32362d4c1df87d3120e6a9c510893d21762c7c17f83931272276c0f6877b092114c6001853303961d041ab802900124e1486d887f0c2a215c00b92bf0a621f7435585390b4a14f475a8eff1446250448386830cee65645c8453d8eb62124bb74539a70a29645e78b89179a2d5cbb594ff0782423c0698eb5144639f40808103020a07ac16589008a63215c9c289ff13fa14c46ad8ce90db23bfc33b966321065dc2298c857270a436c4ff89fd0a6233a462187d1151a3bfc69f985f064647e4b318c250002067c40a9751017e1934450453386ae002486d80030a662db45bb8b7116f62de442b86ad29ae470c2628a23115a1f74a4782630b4a265c5b7453386ae51440148009270a436c00b805d257e14cc5288b9f17522e945c28b53174e1ff43ae86ad354e270449e92cf0f22396c0f690bb0bfe18042aa4533a57e0174a28938521b6215c2988aeb0b4a1f742d482cd077a2b7c6ff9a9b0782252c510893d0bfe18041808eff015222a21dec3bd170d14c69c289ff13fa33a477f97232cc50d5e004938521b6000c43f835717622f5c5c18c13173614cc2988c008a670d2c320800f354e02f40f085a5178a1b2c26a8d4f0c1248b21abc87f06ae14c63a0851d8d8213d6c228eea86af00a47128357135210621abc05d270a0d5c27a8857262e2e7c5d286410b4a6a9c5ce81e10d96332a1abd2bf00ba4e141ab87dd0d5614742988ba9174a2e145a986412e0114c66ad87dd0d564e1428d85a50b522b7c70e853117722c8c26a946f317914c6320865514e62e4a28ed2bf00ba252c51083231a0a3bfa28dcbcb010a1ae423ecb3b064e2eca1abd2bf00ba19fc9c289fd19d2310c77f922523f21d6c50990e906ae2e945c2994116a51066af28b7086af0d2c42b867f270a27fc4fe8ce918862a341ab87d123f2284c32096b086af4e1456f82e711090d1e7b08d46859b4c0c5ae42538ede1cc443f921d31ae386c41393630b0669443668cc48397389402e4071979e19045e540179c4a000a004d2390007071400b847d0ed6200400180710012094c57994d10472051403c81cb083264aa129c00900e2000c23e80170472094a0a2c14515fa1d2c25d992a84a71dac60c8bab172a2d1c602951b1de60d846758c32801301c4001801708fa002412987370215094e166876b18322eac1ab8346849700e462a407188fa005c001807104961dac26486ab0dbe098cbab87dc84971cdc89f86c5060a1e0cbf484bb0a32556a038c00321b6005c23e876b00e2094c1258c19068f2d8ca8d9385106628846068b95180a0cce323970084a7436c3b58c19270a546cc318832849711f400b8163b44a22fa038d13f0d8a135435298bf131a01fc6ed80cf0e9a34ac70d81871679000e00b847d00061cdc28d82530a3a5534038947d091a1e5a038c531265a4d8c1fa84bb00e2043cae34003802e14e40018533202d000e29c801708fa058c11c80031832546c3b58c0d168e301435a8c33140a27f46378ce9068e3c7c0f0841104960032001c539002e11f40b180290472136c3b58c1905e60c641cc87f72a3630345a38c050d6a30cc78989ff140a17fc30089bf18de0ccca128df500de1e3447a898b000514e60b18473117d14d63fb87dd1e2627fc50289fd0bfe18044df8c6f19d20b8c7368a871ad108e63628e8482c7306411c951b02c61dac60695bd16fa30145b187f50c8e62ac419423988fa005c18284bb26c614d20b1c47d002e0fc429a816318322eaca8d8c0d16fa2d1c60286b515c5058e1f886df344a075404d97a11a720eecb6f91171a8227e4b81800b0472058c2ce84ed2702466433e45358d8a135419394db2971002636f94fb03aa55dc09c88191a560022299c33d07e216b2298c7370dbe3dec5de451d8e6e68443898e1b176a62e4829451b802e1cdc129847d0d8a66a4bf484bb26c62ef45188566802f005c0e244f988ba0d54277839d09bb11cc24444c7966a11cc58b437786ee2c92150c7f70bfe15342dd415382a60a82117c23d045e) (ReplayFast.packedGroup 6 0x3424183af004a112c3ac836f005207e42cf83b10006120c55985f7002e19bc0158473091259bc1c386b1025e52141d180c7144504bed1a8b0308220784755831c8057000c24183af0b8a2acc2fb87f508ba11ec33786c908660c748129a9b1442289c56c83a312be276402b91cd137a0fc42e685bd0b7603fc288850f0776227412085730eca1c1a006c0032296000c1578003294a090c001800d00521fdc09785a10486000c337808500562cfc0ce837916e90676a6c8327074104be3378085179204bc59d819d06f22dc2121c003055e00a4001800d2a42000c33789fd19d23e8c12185a117d61fdc001866f13fa33a44188ce10eb6094c5ba424393fa33a4001866f0fee20c47d18ce10eb62f341298b70825f19bc5e78bcb179a5dac356998d15c60d840978b70833b338451188ad0b56021423e400d800619bc01487f70bee17fc3008ba317da2fa41218beb247a1ab41698ae3005627fc50289fd137e31bc674946d23860adc54381e1033a10446b4833b08ea0032015cbe917d61ab45d1866f010a00aa121c0290bee000c5f48bc917da2e8c3fb80170cde090c1568b7504ce27f46748ef310662e342088079040a0c6c7b580cd27e1099e2d4808504ce2c82156cbe915c61aac35d83a106262cfa121c5f717d22e8c30085ff0fee19bc3ad87650f1a20544c5825304862dd2133c473167d094e11e8fc8848719fc5e48a61048602140048b3e848719044ff8a0715be008c257851111f2169425c42379cb614ca0f9c079040a3a1c21286a10b324f3416e41cb8e6e207c668813d0e261c4413f8c8100c1005e00b81c482c31b2478f412f86f22cea015c2d306f22cfa00bc0032c1900261938fc88007000c0e5801708ba2acc1d7802b048638941b783a304ce0e1c31f800915b212ac17083c103e61f4c2448d0108e6287c1ce402b802e0ebc559845d000621fc225803100560e1c3ed802900122b6409785f30c6618dc2c2870d030e327c6c3402b802e2acc001844b0062072c91c8ad92cde1c34712847307461224015916706dd04be2258647082e1fd401a847b02aa4b3c41c85d105da0bbc51089d9046d00ae3208160802f072c00180171c4a090c0978c0117622f5c5b485a9005600245978c0b173600a423987ff055904be0018017048638940e5812f0b52094c00482bb174a2e9c5c28b53107e2c6431f86ad05c211cc59b81bb0fe23ab215dc0030396005c09782530b52090c712885705760d04109883f0fba0ddc23986ad16450aee00181cb002e04bc2d28253001200a442b84ab0b52090c71287310de621fc4ff8a0513fa28244568d5b12b231bc67488b3151a09d45438b0f102e248c15d883f098e105c19944c79ab6335c4e184ab0b522e3c356863f098e2b7c0dd8347a03627b215dc857095618545a88b552b2a105c41f85850eb6210415d433385c20f048798e4c84eb215cac28b9116be284c41982992d9d094e0018267002d04be1218e25173e2d5c42b883f179604bc5e68ae50d5a1f744ff92392e022e22097c243179638945ab8b9f04a669244a38b88802f072c001887f002e2f5c09787410b4a16a40158bc504ea2cba097c0171762000c600812f181648e49c28b9b1c4a0d1c5b442ad83e62d32097c01717ae072c001802b8b4a59bc5e240178396000c43f802b0e8204bc00b8b9f0b4a16a45ce8b1904eb161436b884901961f2cd8d8ddb35e9005e001887f00561d0401481cb025e48e442b84f5002e16942d4853d0a6a1aac2ae8539082e3bcc5108a2911661554199858510921f2cd8d82ad001661ec13a433396aa0ccc438455596be2eecb678585057a1f2a29ccb91110a14e458b846d30f6271c59a453590ae155442b8a0513fa31bc6748ef30a691576355885713fa282467488b3161a17cc29c84171de61d6cbb897190f8514e65c886b30d6a2e1c59a8585109211ccd8d99f28a6b215c18c8b9317222d44b3191c31cda20fc20881e10a6a0cec006c0cb001913d642b8003005604bc91c874110fe2e245e6976b082e59745118a29115a22cc2368b3b1c4a2d5c41f96cf0fba0af43598dc5176511b61b0846c825f1b0443f874109e900ae0e5800300565144004812f14a22e7c5d48ba5174e2e143568e2516a620fcc8d89c1122e24f42d28e5b0f2242ec34485a9117224bc58c801108e62cdc0dd916a825f0024014802b0396000c42b80170a7204bc9ac99470b52153435682571645153612b8b24825f215c3fb94510b5215342aa89ff025e2d84b808b928aab20fc3ee412f8eba215c50289fd18de33a46fa88331de613142088b17019604ba2a6cc0316be223c5c899430fb914e65e58bcd2ed61ab441f8efd2cb914ce3c88670877b1ab4a6b402b8396000c91c966f002e5984b37938510ae0ef429884b1299627fc4fe895919d200ac5fc8b8f16ba54b477983c105c25c0438083a68057356cca2802b0c821ff41d9453188e61c321dec857179e2f2c5c48b571766190441f86b90fba5c044ff4115853204521d9c5a516a9072e00181cb15661b241d98243086638941d182df00ba1bcc1d7845d06de099c1c3863f24722b6425583c10052241c3e988b5001e07c458f895b1a0207b42ca83a71e8a04140619081124e239a1d9c1cb1566000c43f844b00625f940e587591566112c3fa803508661b241d7845d08f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e44aa8fc8802f000c434938f280a01a453b84530e1a15e465f400f8006003c044801703f23f2415795490dd20194d1280f90e6e070444b84c908260b9c355823b29b2168415489fc80cb000c0078017055e55241a580890dd23f240fc80b3056253644fe8a09188622cc032889708260b9c73a80bd033e5f442d0823a833f0e0c01c80fb02d601e49be846a80cb02cc001800f002e07e404483f100ca62bc97683490fd201e40059a7f1936145c19b878f251652dc16283748167000c0078089002e1ba4aa482af1f921e04059842509ae225c0f094d9188a13a200bc8693339003e0018029001e6b8c0fc8fc9055e5524d1280f9002e225c20982e7047616840cf894b2fa108ee0158bcd188e2cea00bc00335c6005a07cc30509763e4c2dc400f800600a410481f91f92548415795490ff60d2c123945104b6225c20982e704ce168400788b5017a078499d8bef0dca0e0c01c8867047603e407d830d127d099e7e481f9000600ac5e68bd1188e219c59d93791b5a0e0c01c8e0700c2097629f8ca484b7082400b4247855e0d2c00180292a421fec7e48017112e02142d08be90c822fbc45a81e11d8902161738327179600ac59d864105b6021200bc1f9002e16845f7815b82b6000a104c00310d238944f38607271e3fd453b9a8b16920034146828b2636115493a912d28de2a520e0c3f1178d067e5f68b7517d62e3417389be802f005c5e840b387e20194c5792ed06921fa400580b318822f1a059c3f1155e01e40d380b334fd039e0448bd080572f244308b9e804b4de41f88d09193e53f40988976802f2524001400d93ce21a41f888231c360a049b292548007000c3378017001a1cc401480250056067c22e848315660ebc1d185f70b460e742cf80cb076242a42398387000e122456c84ef0382039c1b741c188f606ec0e08a231442271455541c18d6206ec3fb9265151a20d45878999071e104422c88b7067624640088dec833f00ac0128029002e003439880030cde3f248a583792152001c44b819f01cf1b5c21780e6833f1fdc0fc80cb1f92136c1bc82af2e0a20fc9ac834113fe28144fe89c31a5e33a44b48a8d029217dc68885a1048e0a942088b5717962cec5e68767102a0cec45d81e1002245ca0a4c9c317922d6c5f48b3f0a1a2faa073d0532fca1cc41fa936300f260ec7b292510f460822015c0250052005c0068731000619bc015848315660ebc2fb87f703f2167c5819a350762078420890a908e60e1c57e8489028a20d40d5836f1446070438986b11d5239a2015c0032296000c1578025000600ac1b08379224d00ae012800d002e000c33781f91f920de41b680cb346a2c0cb37926b21626a4c0a28897035664ec0739a9e804b00a4001866f00560174012847b08ba120c55983af08660e8c2fb85c51bca1fdc16f85a331e26a6c5108c5f033e257c2dd85bd094a02740a488a30487239c06140258006452c00182af0056017400680250052005c39880030cde3f24aa48ba106521b5c20e82df048616845f58c4701aa2cfa121c2df17922f3462f80d52c2d00ae00680250052005c39880031b520974015845d09062acc1d784330bee17146f287f71442257c2dd85050e2e37c471f84c9033b60dc03c402b8056005c006802500060e64b1584c88057003401280170e62000c7e48897264e47042b340258052005c0068731000619bc0ce802b0ffe009422e848315660ebc1b784330bee1714577902504862882012cfe50cde452c0128253aa920d2c157402587321bcc7e49549055e42a4173802501e20c7c4fe419d8cde067422e848315660ebc1b78433074637942fb85c50fee2884d4d824392be128489b85ba833b19bc8a587f7033a3f24aa482af2152338451188ad01e22baa0cec05d0de617dc5d18bc917d22dd45ad82df033a03c48548fc8833b10743fb89ff13fa2b7c31f81ea805700a40068003005611742418ab3075e10cc56c85f70b8a1fdc6f283f11b7e2882015c003112e000c8a5802b001a00a4001866f04b6031c5118155915a657a078d4d90b422fa43568bea818f1fdc33781750b420d6a015c003229600341798029000619bc3fb85f70bfe18045308ba317922fa45ba834b083a096c5f586ad0c7e1f7414489ff13fa282440b88151386015c56f8c431166242c4728023095e5c149a88669018649b497b9286804b2f245cf8b71179a2bac20e834b13fe27f45048ce9188622cc5c4965d0ff22c1c6d0927f240a155c00087bd018d003600b80030cde00343288741033a11ec22e848315660ebc012844b0fea15ec0fc859f070e1f6c1d88647005217dc2e29485005605547b88a231442289c23980f11342257c4ec89bd028a027c2dd85cd13a21c1c1d18511034210f44c2889d11e2164c2b9806d06f5067600b800d0e82000c3378029033a07e47e4914b2a420de40658329028a20fc12085a117462cfc91e8beb08da1ad4502998d18de17cc7d88df484832f2459d976b179a1ad4123419d8052005c0068741000607e47e4914b2a420ca40ce87f70cde16845d18b75247a2fac20e8ae31066191c35a8a23167e241cd1282df174106768a587f703f23f2419495210cde2f245cf976b179a51a45b885f715c61ad459d9a2535362e820bacbc9173e37945b8412f8d6a2cea063c175125a11ba006c0170006) (ReplayFast.packedGroup 6 0x31e421489fc829f051400781e501e20174022880126b20864379914b0b42552442a8a5916ae2f2c59d8ae5179a0b7c003993b18f257bc0f4814f134a2814529852b1a5e3b840918a888433011476f88550b4209020a2c00f03ca000c44080f100ba01145f48b3f16ea30bc5ad8bc905be07cc5f687311f5605120f9c1bb0d76190475740f1800600640788369000649bc5ee8403097d07360ad81f881e307cc241801901e200a463e8ab30bee0e8c00188810e82072c56c82e10412112c0e681d9870e1f6c32381d88413000c440804519a2390cd658c5c825b04b48a541f3803203c40018881262a3f220e6c7410006220428e41cb9f56000a078c00304de006463e80f1008a072c00c8c7d01e2452c0788045032600a40e69385003231f418c81f317d22cfc5f68b8d2d9a1aec0dd8641179247ac2d28adf0e422edc4e787fd2cde270449e923d17d619a485d9457212229fa0f9c04503264e14001846110aa3e3c2fb8b8f166a2e4c35d83a50c823c4c4ff89fd18f21d943b186f712be33a46888431029617020e6c019000627dc00c8c7d01e20114014814503972da45ad8b5110aa001a0a2d14b03261fdc0968be9167e5b345e481bb1f9242a45f5863f1bfe270449e96ab223904b67c7889681e3000c00c804307460dbc3ac80f118fa2aca078c0190006120c0788ad914ae072a078c00300860074022848901e20f2c1d740f185c2112c3fa8387230636ca055c00307d603c47518d59001501160018019110205140e6804501563f240a28003003222040e68045015604b2022c473008905160fc80ab80320514001818b039a0e240554145828a00620f2c6270005075e0c1843f0935072e5f183ae828b000c401870c81e3000c1f5804d9d461262015c079028a08f200cc1c5001b000c00c800f07f600346c889fb18d617a4435999d0d4e41343038ff5225a158497a927480330064001800d001e09446c8886b0bda04dc01581f88033000c006800f04a232f41be801915da018200cc003001a003c6c8837d0805003e001800f13f65832007c00d0006003c00c80f100060034007804d03f103c6001800d001e21acd67400f801a20ac07881930f5e000c435960d0d4e003c5be8b47181a301416f81c183d241347fa84110eb635aa078c1c101e258320e0c00d000621ac7c1419f86fe5be20afc0871f91006ea80801a82b70ad471c8b02829301e40f98145822e699209ecb1d06ba2d5a006c00d2c1904d62e28384821f1b4c6b740f9971e2e247238b8680b316a458a400d9832000c4fd800c805703e4001400d800606e40068003110600ac45f818b06e63a940658ac71bb65404ab08f11280500ae298810f00060dc444197350bde00ac31985e700b2540426882190add043e0018a5b30f500ae00183710af215fc01540e7ac96014a015d50100b1003600780e701e200345fd8b7d181a30145a3979916c5003607880e7001a00aa07cc37f067103c60018bd1117e16940af8309177d039e007808501ce01743d78bfb16fa30345a38bd116c61fd432081bb05be3aba073c00311061c2c1bf818b067102165e885a5064e2efa015cb9516fa303460289f3168d005e5be8b63180a0b7c80f400d8006220c0068d94801f06e4001400d8bd2093a001c00f0056000c00b8ee9342604f400685ed12923d8200bc1c52c1a005c0e2960d01ce00ac006800310d26b747b0808501ce03c40018869271e3fd498d912c81e30034015800310d26b747b0881d03ae34ac02781350c6e16243628dc081cf583401584df0005021639b81cb14861e1c13f93ca8057000c006882b0052003c015847b08ba0ebc0f284830b8a167c1d881c5011231f44a4844b0eb210cc56c92bf08260f04d178085089a25bc30d8e50810b0e1c21982df137d00ae0078003001a20fc01582af06f231f42cd93590dd21f744ff89c312d25bcc0a4402b801e000c0158089287a039a034d05f13722b7a015c003001a20ac007954905be00a4a9087fb2e0a0abc0349451107e2b7c6ff8907129627fc4e0893d12b655b401585a1217203c45f487d70dd208dc4a488e1112e65ac1e08415018a2dca015c02b15d501a6006800f000620ac0149521055e3f24aa487fb064e01a42d08be9167e19045f790d712920f0444b4069801e3f2400180292a421fec1578085112e25245e8400f802e000c434800f0c0e4e3c7fa91fb136a01e40ac8af92e3a18dc28c8e1b009e54ea007c00f000621a40348607271e3fd453b931b225a115495c81590b3a03be31d858509b101a6001886924724e3c7fa815b266e6a1c03c8561334a0fccce381871c36013c08798d080cb2b946558b88801f000c434881d033e53043038ff514ee421437584551a9e2a52006c003001e108c0078003001a6b8c0fc83af0906167c1d880f9070e68942448145086600a422e844b0ff617ec0348ad8801b003c1d78003001a01940fc8483019668d415a859f08a2688c6ec83b0801b003c0018423001e0dbc0018029075e00d422587fb01de0e1c00680e3071609e41d8806503f200e41c181c510ce4de4703825d0bd900360078003001a01a40fc400d90d23894d45800c81df003c1d780030412120c2cf83b109aa07143bb8f1501de01e20cfc869088620720add74318d102cea60851880d3056c0e240658c5a003e001800f002e)) (q (ReplayFast.packedGroup 6 0x134014808911d605142e7803508961d6456c83b10dde0f344098a15142e27144d0866b0cca164c0da81bd09ca138405880a914ba14bc253404d801a000c02283af07460dbc1fe804d025a1bbc0ef805d08660b7c0d99a4f006a1d64014808b09fa0e2403e825483670dbc09681df086612240d9836f091206ec16f812d0762078c0dc87588367000c2198ab307fa11ec0d941b9800604b41d882df091206ec0f186bd158e0ff4445818b037207962e780288373000c321864507fa0b7c0dc81bb03ca3e2c4e089c91396310c4588d010b26463454b80a3077e2b6407a95f9017a032492f91b1001507960068727153e195a0f1c00d23063d720efc003001a0ec41fe847b08e6122456380290d7a3a942e784fd159211720ecc00d1bfe270449e96ab0cd506e60dd872907ba3d220d9c6c9157211720cac3cd0ffa5e22022c0650089053e001961c828b21cc3bb80890d9616140ca87c90f826a241438cf90c650116001800d009a051452c8b5717962f5c5ea814f109e04b45d986b9196627fc50289fd1386347c6ad87ef007e34bc6748c4321c62f3c5c49a4f008a2cecaf78ac716e206e49118d991cf2294c7cd969101462e7c1df86710f7a222c0c5854501ea57e4a074145800601340d98145029e16940969a4f17862ee45e28a551672072e006884f0d7606ec2ac89ff1386347c6ad90dd21c6014491194570ce229fc4c041b9801a111414b8b328367000c006804d028a16940968bc3177221c45e286970c82213c63c8b3908e62dbc16f815f811600a20a7c83f00ba00640c94145809a16945aa812da8de1b2c101404d80ca0132038c6b91765019643984f2809b000c03283af07460e740578ab307fa11ec02684330042117438686cb09aa16144658501098200ec2a0890e80cb000c032812d17ae2f54427814500062f545e580710d2e31e459d83270e1904b60968145a1521c32096d08b001a019403386970e1a16a44d48b27165e00a416f8641109e022a033c0032d150136b37870c808b1dbcd2498d700f2077c10296ee80630fa4026401991160b5c1b881d71095003e16b86cd1c6100360338003801e000c4fd800d038a003c7128018801b003c00c8e25001900963859517004a16a45978b1513e62c92012cbd716e227cc5e640198032000c00781b9004a0dbc3ac8029089600d41d783a3008a122400780030ff605145598031025a01741ac839d2a66398a0a2c0450912003c00188c30d4e10cc1988386825b112c02284890006003c01882c903760b843fe89c1127a3d744f783b12a660e72012c029008a00940a2812d03ca2d320a2c02503ca3002096c025025a05140a781e51825053e16f804503261fec0f981e517ad0516022812d0326003c0a78145048a2dea0a7c00317ae3f4c5b841458ff6003c2d4814f247205120a7cb1511862cba096c82b16d10096001800f1106011441480251676169459c85850b522c440c5953302be48dc2f48e1b13d6327c16a99a50f324fa424c4025804a003c0968bf91796053c91c8b8e834b3a8c0058183092d053e00789f317ee422c0af96d0825b003c91c800f000600940a7818b06321fdc95f812d1726109c4389673146a057c2f9875b28a24b3a096c319257e003c001814f031601743fb80450c8204b40dd81f3171227cc5e6815f158e2b7c6ff894b127a264c909830282bf000c0c588832a6616143658a351c362844885412d8c820c6402e87f710522d5c5a8812d084e6a9c2d281e116aa37ec6f7414f801e545c91c8319257e011401d805d0fee003c03281f3171227cc386912917990196b428b56804b003c0228003004a062c0328b3316760dcc54295332c9d01960078003004a062c0328b7717960dcc54295332da101960079239001e000c012818b00ca2dec1b98a852a6621c2032c00f004a1fdc0228145032601920a2c00f0006062c4418065028a2dc41b9941f150a08b20a2c1f30b4a4afc1708b8701e30dcc2a740658006062c5a78b5706e61694542953316a90096022802500872cec2d48b10804b545c0079239008a039c3fb8025163a2c4c5918b1705c207ca012c00f247200942d48bca804b011401d800f0d761c342d489a916ae57bc5c482e1179a19043fb80651bfe273c4e08df50cd2131425497c2801f05140e2802500063f840074025828a000c021802503ca0062012c1450eb2112c1b78ab3038a1fd40a283af0906011424480f1086611ec0078029004a17142fb80e315b205cc48389050eca1d8c4d885cd0b96184c2dd85bd0a22041408187710366078c0d24145801a0794007800301e202ae0af81f8804b000c30888810049003e00781cb001e000c021800f15660714055800f074603c421982df09061d040a280290af62b642fb814e8157003c05581cb83ca0712055c00f0006010c0078ab306de120c1d7859f07620e8c022848901e210cc2258759038a1fd4bcc83870d9602ac6b78bdf0eb605ca0a7c1d90895051600188810e82072a021c043038902ae001888100f21354714869f039638743d080aa825b2da45b08b4f16622d444f98b5e801f000c0078881028a1d040e5820901e201147e495491742548444b81e50652452c0968b3f13e62faa0a2c029001e03c402e804503ca05140a7914b1f921684aa488550bee42a45ab8bcb16762f3c03883a505be) (q (ReplayFast.packedGroup 6 0xc1c38ab3006611ec1d784af087a24c42c6859105ca0ff41ce80ff037606f417b88c901be204c27e845d143605c420340ff85ca0b8c65389cb1a020c1c8eb83dd14fd037e16f843309520b940dd88c90912044c372890f12fa296c31589d30f3100ce00182e305ca11ec1d784af113622dc21e89310b1a164425482df08660b8456c858509b60ff438d80350e52198c53f83df060e250c4a08d2f18de2854585845d121e12240f3916b058e00cc008821f09f6037c0f088cf27de134407f84ca8163000c1d183870c7e0ebc1fe80b102f619944e488b1041307942c9417b80060e8c1d783870c7e02c416f843315660ff438d817b04121b0c10a8db50cd108560dd84dc841354cc48785c30912164c0dd8cf482f7000c16f8433075e0ff40f28593134626846328a150cd22c2c0bd845c8163003400182df08662acc1fe847b014602c4057858f05f60be41ce86692466272c50a891f10262044585871b0e521c9c27e8689121e45a44978489006645aa0bdc0350e3606bc0dd817b0911081600182e10bad07ce16b838905f9078e001800d075e0e8c1fe8dff141e24f40af86c30fbe197c17f415f801a243c38d815e83731784a30413d801a0f7c2f180b1308501f600687692d8901360018045009a2d5c5e58bd515ca2f34356807d03722f5c04488730d2e04f438694050c0e09b45b8888524c200fc59d89ff0fba21745cf92f52bfa15f4978413d96ae20fc02e8193027a1104afe41b9979a2d5c38681ef000600345ea884f0d5a296465989ff140a27f468f803f18de33a462190e31712366c0dc8abd2d222dc452b8487173d06e60068d07005101f6001804d179601145e686ad15ca2f545ab858500fa06e45eb808910e61a5c13699c71712170c17083cd054e280c59d88ff173d06e6001800d0d5a2f5465989fd19d2213c5028c6f1b3627fc0148003001a2f54758884f14b21ab43f78bcf1a3e438c9d3895f1a0e19c455e838f0c022e7c41a888b0366052c7fb407d96ae078c09e404d80060034022804d00520224a28807d17fe1a5c0dc808b10ba189c5d241b9800620acc6282e100822e3a03ec00d008a0134044945110e620ac03e9947029e1a5c3868871280a09b402e92bf110a44341e6859116e501f6001804d011201f434b80290b9e1614022945110e620ac2d4860704da379c31d95b919f20654a02967303025c5c048c09127d2002a0cac00d164e065458b407d801a000c2c2804d10e602244158c1100fa181c1368de70c762e6409b82e10b5217c40f98b2d0a7e2d2c01c8ca480fb000c41587eb11fe064a026c04d2da2000c0268bff1802213c0228bf714ca01f42c281b90d564d642d48b230072140c6509533174a08144a5825714be2dda102c003174a2ffc0fdcd1f036906e60018bff109e29942d48b2303c632cc4ff88ad1a3e00fc5c781b916ee2b445d2888b2ce6062c014987b205a0efcafc41b980062ffc0788ba5036b57b4014404d836a053c026884f2dc90136022807d036a651c0a781b9009a1f7438681ef80ba11cc0c9404d93fe28144fe803f18de33a4621870d0b4a22145e2800d1a3e01448719947138625a431f8d9b157a5a445b7847314ae00a40c9804d173906e62d28bba836b003403e80450b0a06d406881b903de1aac9ac86ad0d7600e42a68c0b14d207ec2818b79128212a46509533174e39e419f865f0caa63620f7c003001a011403e81b50372078c2c281ef181618fc10184fd2ce6153c078987b07122e0c1678b4d05be3f3c455871b0eb651e2101c00d0fba27fc4e18d1f21ba438c0288adf05be0b945c18a7f08e6467c33441ef801a078c022884f196627fc50289fd115a270c68f90dd18de33a4621896921c601440e581fb0c7e4e9c7588d9b0e0628dc55e89152d2207bc56f8f55098a265cd8c8b3714ae2cca0fdc0d10b0a2d0c37280390a9a140c5bc8ca115a254cc5d341b9800600342c28c1f18121ab431f81b9109a13f4b39854f01e261ec1c48b81059e2d2c16f8fcf1da222aa0dcc00d0c7e1ab40f187dd13fe28144fe89c321ba31bc6748adf001a000c31f8d9b05c20b7c0dc8b991702295c2438bae83c720fc0c981dface6265c3ca8cc32bf906e616f81b904260ee44cb41b9800618fc53c8b4b2a4a0d1a0dac07d008a06e402e81df00ce574c00681b5109e32cc4ff8a0513fa270c68f8c6f19d2310c4b490e300a25a442d489b7164906e6ae980670372077e3568f788373003442783190b0a06d419e883f01ce0d74445890f05ae25f42a6871b0eb618fc10a8a21192a20c420885f3092a1cf4b1b41b5801a213c65989ff140a27f445689c31a3e43746378ce912d2438c02881cb0b522c94588863f1b364e9c7589035146e245458c81ef1cd225f20d9c5851bce18f496f987a80fb01f41d9417b91160b5c1b881d702fe6ad40fd896b28f101f6001800d16ba2da402282cd16be2d9c4278a4500fa01745a78cb3051227fc4fe88ad1a3e4e9c67496850052173c816930504ee05ec6d2838f0ce105ee001800d148a2d9c5a9967515210516445890f05ae25f438d89d30eb66ad40bd89e080fb000c5af82cd2e922da45ae8a4516ce5a14014847301e22d4c41f804d801a173c4278cb3161227fc50289fd0e52347c6378ce91b362a346d28abc808b000c006804508f60ff41b783a3075e) (ReplayFast.packedGroup 6 0x258420f8c9482af222cb4d987a8063062401840ff8ede1a42034c2cf0015007e2c286cb0f81005e00f8017038901460068f66809b00340344017803e2f4400f943d003e2f4400f8bfb0006007c00b868f009a0ac40288029105620fc3ee89ff1a3e04e4af68baa80a3000c158868f16c620fc3ee89ff140a27f445689c318de33a44b481390006003468f868f21c62eac60c8c05274e18fc6cd8a36809b007c00b804d01fe01443d783270e1d0146001883f0d1e1f744ff8d1f00061a3c0da8baa802f007c5fd800300a200a443b882b003e055c00b833d00ba064c1ae944500821104a2894910336173c0ca818b2ac2508424b82d135125d5420689e50f25066e001801700ba01444158193067a1104949835d165a053c0168f94802f000c006801f02ae0ac4028802910ee20ac09c85cf180a18fc00b819b16fa0b7c6ff8a0f0c0e3354c4894911bc1066e001800d1056152c020949107a6623cbc44017801a16a459487dd13fe501400b41578d4e014600f8bfb02ae013400f80510582064c1ae84731651014600182b10bd61f744ff89c312d204e401f85a9172a2ca452b8b7d00a2302c31f820280a300343ee89ff1a3e014487189fd188633a45028c6f2d2230140bfc00d136d055e00f9151009a007c0bf815717f505fe02e899b0325055e026801f027229c460c808503962d1a09cc003182d03fe001801f182d01365b1801f8006003400f804d07fa0e8c1d780ff02ae01744578003009a007c2cb8ab302ae017409c83a282af000c006804d07fa0ebc00f83a302ae03fe2a3845d029a00d43ac80ff0052081404540ff8006013422e801f09060ff41d183af0a8e17644ba8a150b460e745078ce9138a0534225803506de2acc07f83870fb636cc26e816081ff013400f848307460ebc5f283af0d9603fc742819a82af01341d7801f09062f943138003009a0e8c00f83af03f200cc23083fd09060dbc559859701fe0e1c09c843302ae122437282d70689055e006863f1e2e224a09cc1f90253023c52b808d15b103fe001800d0b2e0ff424185d9215200d43ac92bc809b007c0268fc881632c8452b8b8c809b007c026883f00ba03fc0588b5681ff007c026883f00ba43ac058c193011f3cb40fc404d8006003400f804d17922d5c5e58bd510b602c45eb8029011268bc2e48697011e2f32058c003001a07e45ea8bc910b629640588bcd0d5a1f744ff8a0513fa347c01f8c6f19d2310c8718b2b112e4a8c55e9691135e2dc452b8b9e8163000c0068bd51792216c52c83272cde42a40148b3b2a922f3c5ef85c90d76055a026c01f2946000c006801f21d601342a385a1055e2fcc1eb80b117ea00a4d1785cf17d61ab469140b1800616845308bf3055e151c0e58b3f064e0de45f595490c7e0b7c0bd8020809b007c875804d0b422fac3138003001a18fc35685a114c22fcc0fc859722961f740e589ff140a27f459f8d1f18de33a46218f2d21c601446cd95492cae2af2026c003003e43ac2d09a2f064e2fcc5308bf503962cfa00fc04d0746007c02e80b10e1a04a406fcea508e62b1a058c01f00ba01341d180b108ba13bc1aa848904ae0e72058c01f009a0e8c06f80b10911037e445801f00ba0cf437280df121e25f416b811303ae07741459ab5252633e44b9950081630cf41ac854f07390116001800d07fa19ac61a87de803f01140268387075e0e8c1b7801f0052022401a844b040a02c424480ff04f20ec207fc003001a0e8c0448205006a0ff41c3863f11fe1b0c70087de8163022410280350c7e06ec0ec401f80060034026836f008a0e1c31f83af07460ff423d801f07621bbc38686af016213f422e817f05be10cc23980290912173c56440b1801a0e1c386863f0746222c01980b1091257f446f841115be252c07f8139017503fe9d89185017a0c94219403385c20b7c56c8a570865007e022804d06de0e1c31f83af0746007c01986b1091205fc48780ff0e3619840ec417f800600341d183fd09fa1174361817b1a5a0c020bdc00d0b1e38044ba40ff809a01141c3836f0d62122431f83af0746243c06f871b073a02bc07f81af022610cc001800d075e0e8c05786b1091218fc1fe8dff03c607c44ce88090b25044e16b8371046605fa07fc30319de19aa019c003001a007c2c2804d156601141b783870c7e0ebc1d183fd006612a42c8858d15be37fc4e78a0f127a2c2c181845d037612244be83ff01c100ce001800d003e1614022804d06de0e1c31f83a3006602c424486e50072265c06f8503098a13f4204830b15be13044e785410d1a1d6c38840df83e6243a058c00d242900ce001800d003e0134022836f070e0ebc1d183fd073a02bc2918489006613f436181e5308500ce006863f121e1c6c886401f80060034022804d070e0ebc1d1836f07fa11ec17082df05ca2b6421980330d561ac424480b1095e12d42c8865d0cc2037c22e86c30fbe360400f40b1809a01141c3836f00661ac424486ab07460b7c21982e115b202c42398003001a0ebc1d183fd073a02bc06f86c30fbe28544d0820881bf222c21a890f12fa0b5c1b88e270e7a075c4b9908881630e1c358848905be10cc38d865f121e11742398003075e0ff41ce81e5015e489c679859280670e8c17282e309b60ebc23d8615016212bc44d89a7006603442da4033801a)))) (q (q (ReplayFast.packedGroup 6 0x1192003c0810636005c0c28009000e2e347e4913f09aa60ec1949a4307ce508c3a8425f888a0fd44b087bd0bfe0a92124caf50ce2174c10c41858956020400b80b18052452c7e4913f06521d6c38d8464813b14a4518908681030c6c00b8081000e02c412e83a31566120c04e845d029a00d43ed825e813b2b641d7848308f609742d1859f03f200cc52b809d1442347c0c2801d26510276219825d0bb212241c3847b013a112c00e864705ed027615d83df03d204f423085d9030a24644a58c6324be10b43de8789116e24b44738011018603148aa809d06e20f7401486710bee20f415286810589061637986511a3e257c01485f7100902c68a580b10636020400b8651030a09245f58b5b047a2e8c59f83d70d6a07941bd4249802e194418d8081016216840c2421187720ce20c2cb57048e29645e48bcd173e2cec1eb846d0d6a27fc4fe8a0906f6347c67488b30bbe177430b861d05fe3e8c7878ad28163452c18d8081000e08441248beb16b62cfc35a87dd140a27f46978c6f19d2310c5f58b3f0d6a08f423085a90b4a02c45ba933b117a0fd461683850309092618d8081000e1684108cb57179a2e2459d86b50fba28144fe8d2f19d2310c5e483df16761ad4123846103f216bc2d58a5716e2585c45e83f5185a06163de8a3f2531020618d824904ba2acc24183af0bb2020422e814d0b4600d43ed839d313210449a486c88103005c16b83af09061b642cf81f907620e243ca90df0072023c0d382110102061425d8ca48493452c124828517d62d6c5d18a61047a0de45708b74850b092418d85a1055e0de45ab824714b22f341eb8b71083a12b421787ed0d0a0dea124c4a701d20e6416b80170db20c6c2d08285144622b43ee85a9113207e412480b1086e130a142c4a701d2168425a923d047a005c64a8411049303a41cc82d70db216a47e481f901620e242618249050a02042298581030912d607485a1002e1b6439780e907320b5c2d48fc903f202c4261824923e9129e18d84a717d62d6c11e8b8d007e27fc3ee8229011e2dd2253d0950636225c25384ab8b42091a253c5a1007e2f344ff87dd0452023c5b844a5940a27f46378ce9021912861148b6e82a7470c7d181531cd911f63d48634876b10d41da418d88fa063224fc6010fcd126615682a508661d6c6bc4229807e252c11486851d81121e49d88d10297052c145447d88660784760400d801a359a13ac00d04e907ae00681ea85130034144408b801a022a0b9c00d02e50b2e00682ca8007000cadc42d9801a0b6223ac00d1a0d11c60068b7e88b300345e0445580061faa229c0030fc10536001814c8723000c1c8404180060102228c0031535113600186d4800300340004445801a1112221c00d0a9110c600687de885f003442c4429801a196a211c00d11550436006810c8827000c44a440d801a2a42205c00d1611101e006879a880b00345824403801a51221ffc00d1e110ff6006855282db00340b643fb801a47e21fac00d2d210fce00697a887e3003475f43eb8006370a1f4c00d15990f8e0068d9a87bf003495143d3801a49921e5c00d150d0eee0068aba8773000c92443a9801a27d21d3c00d20bd0e86001873487370034d53438b80061c621c2c00d13e10dee0068d2286ef000cce84375800621ba1b9c00d1dfd0dc6006984286bb000c448435b801a62b21a4c00315b90d1e0018ad6868b0034c7f434180061b8a19fc00330710cee0068e408673000c367433780061a3a199c00d2bad0cc600194ba864b000c533431d800617aa18dc0030b2d0c4e00194d2861b000ca48430b8006162a184c0030a8d0c1e001952a8607000c2754301801a284a17fc00d15850bf6001852085f700348f342f9800613f217bc00d25790b6e0068da485ab00344664057801a015a169c00d24490b46006911e859b003461d42c9800646aa163c00d1a7d0b160068906858700343e942c1801a2b7a15fc00d1e9d0aee0068fbc856f000c2f842ad801a3382154c00314f10a960068830852f0034419428d8006127a145c00d0b790a1e00685be850300341d4427f8006304213cc00d106909ce001840a84df000c202426780062e0212ec00307f9096e0018bae84ab000c5b3425180060f8a127c0031659091e0018bd4848b000c604423d80062fca11dc003183d08de0018bc2846700341d3422d80061d5a10fc00317fd0866006880c842b00343834209801a1c12101c00d101d07ce006881283e3000c5a541e780062e620f1c7291cf5051e15f80db27e904460c583892bfa04449789a890afa4bd203ec00d0d5a1f744fe8ce9140a31bc03e89ff274e18fc4e18d1f03ba282445981e3028e10847208ac108dd078e00686ad0c7e366c03e817f00de0f6c49a96cb1a4507760068729101e09cc33341d9801a1ab465989fd19d2281463789ff109e07641e895d083b3003468f884f2d861ab431f8d9b274e2af446091d880d3222cd5a87c10f8615f403441cb801a32cc4fe8ce9109e0e3c33883db2ba106f6001808918921a3a0ddc00d05c2340a0b2c00d000630444ff89fd15be1ff416f8164836f33a4006841d19c220cc69f8151115106d620e883a83371dbc38986cb0b0a007c3e2918b25c102d6366871b0d2e1dbc97e4047808e06dc1618e67060e11c41728179265e02d20caca8d0736) (ReplayFast.packedGroup 6 0x31620b80170b0a1b5c5ab85cf205a4eb450d875b260222cc39791bf08d1013e0ef818505f2005409f8029000e005c32880c5009e051e03f8609019a5422027c03f12de0be486d804f14d22e9c5bc8271128206d2027c03f13fe013c65940c5aae2185426d8147018a00fc510896f05c255c45e68ba72b0a09d42e784711de61c0457f40c5807e2884170927f161e1e244d585b30b9e40b41b88a151432004c06241df830a0be40148007110a077c5a84185802a001c0c280af2c89061600a8007030a2d5c05783b2830b0054003818503ea091c057814e83eb213c1c580af8306222c05741858306222c44280af8b0a333200ac0070c2a00541d18ab3070e2b64057815f830a0eba057c017000e00a41d1815f04ba00fc4a583cd05c20e1c55983af0b9e1c340e486d9015d07262448ac720b23a94219415f84ba0f3417083871566185436b83af0b9e0614057c01d089600d43238e02802b005404080152d760054b22884f002a081c2e18007015e55c41bd838b01e32e443598b86815f213c2e1888505c20f341b8837b01461c34b039185009f1acc2504015800e005c10385c300520054605823b16d22e6cd878bd7079a013c17c914708e206bc32380591825013e11d83cd17ae1b5c445801d1826191c5b987fd015e283c59781f32ce61c6c142987a802b001c00b86d7040e00a400a82a904aa09140f3824705c2013c17c825b060e0f0419c846b08d216a40b582bd049e027435a81f1132e00e4268958300160adc09d824b03ea0724c9c409d85c21f7463b89ff13fa02a4b8083a719d2192c44e82d4809f091c17082450dae0074198827f137e273c4ff8a21009e1f5c13f82450b5237d412784c501e2265c189404f8fba16a426786b504f2093a00ac007040e170c014884f002a2d7c5a88b57009e55c45a9850906f64eb450a86b50d020b1459885a9257e095c589404f802e2d5c5a88a45109e1b5c2e1888b003a2d8432380430d6a2cc40d882d7121e057c15b804f257e062478e4043909e32cc1ff837b140a27f41e88c6f19d249fc4174015909e005c26d8615013a0b8401f83cd1dae451c1b88a2106f628545078a19035e00544ab804300b22c3430081470bfe03145e68c03174e561423893ad0e0206ea062c03f1442213c93f80c51029051e42780d10b52051a062c97b11ca0f3417080c50b66231c238864b0595016636b8d60808700fc510884f00865c24b3980f10be6554a021c84f0d6a08a413c80590226010a02cc05916e109e6078854f07122cca04ec84f002e02740efc2f7290102765c48b910dae007404e8cb30b521ad458b81df16690276230884f13fe027468f8f3b121d081e1038029002e194413c82f9068e29145b4825516be2d445aa8b530d66105c65982a713fe27f4504833b0ba60f7668f8ce91166052c93b434784f20be41038347181608ec5cd8bc5007e1acc8ad434784f20be4103802907ba0aa4122825b03ce0c1c11b82e10d661f744ff89fd12b233a41a38415161e49fc08283df809a20521eec27905f2081c442838b8e1a581c01f89ff19661acc35a8229091509e610396bb040e5914103827901010bfe2d8824e84f3001c4458207002e213c442803f0e1a27fc510818b196618dc35585f3003a0a94bb785a52ed5081e00380170b0a00a417282f9040e2da412a8b5116ae2d4cab885cf082e4b1c13c83f0840f005c00382e505f200a417f8199002e520417082072ae200fcb8489ff1966051c2e785a908e22c6434093ac828f00fc4b782e1173e296458e8417028d0bfe00b800705ca0be401482ff181608ec5cd9b0f17ae2ec4ab8803f0b9e11c4153894b0d061ad495a8b4d04ae2e0a17fc017000e0b9417c802905ee0bfc103c2e10dae1614122825b060e0f0419c96cf08d60af40b586350be63dc413f872f356a081a19cc97112da22b41628ce90fba1a0477942ff800e00a400b82e505f20bdc1709571007e27fc5108cb305fe17cc28f82a5174e2e7c340847085ff1b5c2c28635030e1d4403c99153076018217bc1e7172229345c48b852ae2173c1bd8ae10d6a2dac12b8b3485cb161444590bf0c660624c3d8751050b0b3c37642798be6334a0fec1fd30d909be44581b107ce237a02aca6d16f6008416f805502f506361238b3b179e1ad42528cb2830b097401f8a2112de0f34170847b05f2117409e8a4f082e3bcc028846b058e1da4729414ba4da470c5694133970a2e442368b34813b27fc50289fd007e31bc6748b91166a04345c94081829e091a034c6b50d662ce201bc75102664c2200ec72f00d1001e18d801701021b04003825d07462acc24180290b9217dc00e845d0d8609bc4ba838b141e38743ad8ce9227e126450e401d8052001c1d78483156617dc12e85c90746020418d8017006e0274225801d031a4ca423293bf154a0b8c1728a0f0ec61d9451085110ee224ec0a58278806f001c1d7802909062acc1d1801701020c6c0c2803708660b7c0c6872f0af506362fb825d08960074232808b0dfe2a920c2cab30bee09742e483a30cfe2b642af803f079a2a04bf68a0f12960e2c24386f505ae0e8c12e80170d822b643789147015e06bc1ce90df0a4e0632003c01701021b0433f831b0ca2001c0c28b5b047a29845fa8ba300522f24af68a1514363f244a088b31d0a06d45ba40098eb6)) (q (ReplayFast.packedGroup 6 0x2a347d191c3053a14442db8815087a380a023cdbd054900ce0038013070e2acc1d180150052005c018870d0066011c4df844b0e5e58cc4a284390189011e4e7894b00620ec40198a5704de10cc2448c630d6e3ca4208844b018a1cbcb198944807f191c4ff89fd1a3e27646748f39041216dc7d14013807e0be40148007002e004c0238c0b04762da45d883d7024208ec2c286d717ae173c1bd85a90d6a2cbc0a58b4c808f012cb5d804b2c0e012c009803f05f2005401480070102185404e8069196627fc68f96612bda015402383ad00b1012e009803f002a001c00b85850dae034cb84814b0095034e00380170dae1614009803f05f20054069813d009604fc108413d848e052c03340d3800e005c36b8585002600fc00a80d3027a012c82d813f872e016209ecb5702965a12069c007002e1b5c2c28013007e0be400a8029027a0f5c069804b072e016409f85cf06f604c62d4814280b30334224833480971b5c2c286090302032431a859d0006113402c804b09da28c433c40d38dae16140a5815f0262034c2d48a3d15c22c52069c3d7163a29645b884ad083a1a140698c9482630f5c659837b0b9e04c20afc0cd089209320a5c6090302032401c86350006016209ec60906ee2e7c2d48b190302032431a859d0006016401c84ed166e19d435a871b07fd0166ac196af01e9004e01f82f90052004c605823b16d22ec41eb805902432f143599a5506f5016611d8b6917620f5c17c8029000e005c5eb85cf2bda16a41bd8a15165e1ad44a08b4d00b2095c6098b8306ea191c16f817a8027004cb5d8013007e0be40148121027a09145d38bbb16860f5c35f837b0b9e2f3209ec121002600fc014800701021c3417c861501a2011c2e7965f07ae0dec2d28c388243004cb038013007e0be40148007013a096c11b86b30fba27fc4fe8a091ab633a445983cb151a0e3c47e892d05fe096c10982f90c2a034423983b904ce091c23782df217205e204ec70d08e601542d28a55173a2b845b74055976602743598ab6802700fc17c8015073200a40098a4504aa2d7c5a98b570b9e015459886b508da0dec1ff89ff13fa0f641ed899f12be33a41e58b0f151a042e0e588170a56149447782fb0b250156003801700262d5c01f8b5f00b25dc45b096850c8e00a4003801716ae09542e78b53148a161417c8257132e0a0c5a791cf098a12a47da97c71e420484c4c8a2305d60ba41ec8a8b1142297447d4013800e005c36b8585007e0be400a802900265c24085839700761404268800b027a084400b813f00aa16a465981438d6a2c4209fcb9f14b212ca09eccb500f1042e085810d80ce091a085c059021a173c2d48b19164e28f41eb875d15c23c8458a84110402042a086c059173e2c745e783d7021a2dc420e80d31f69043602c810d02171614005987b197e1344085879d056615ba02cc6d70b0a1cbc02c9ab527661c443e2800b0ac608c4280413194b227fc4fe8a091a3e33a445984750a760b341e5838f0b86174c38d8af50ce22f3c78793b302d661ec31a4013800e005c01f80150052004c09e8a69048a2f345d38b430b9e2ac40988b78827b005c0038029007e004c17c8015027a04c4108413d802e001c014803f0026034417c80150c2a011c02a8cb30d6a2cdc5208ae1166604c60658ddb00160436223820080ab173c17c839913fe28144fe8d1f18de33a429d9305166e1c6c086961500b26ad4b1e4047973e296459d83d70d6a11b41bd89ff13fa28242e98d5b19d222cc1e58a8d008e072a009c0d10dae161417c821304ae265c26284d100160a440988013180629a41228bcd174e57245bc85cf07ae09c416f802107e23c844a680a902860d5a009c2f900260ee4133827f23860b7c32382c51445004e09f85cf00aa004c524834514a1015609e95ed00aa2b8450a8a0f0c8e3aa41628ce91a9a0b8c5878a8d1ad104f65d48b6d0c8e0b7c09e82c50586022c511895104be2bd209fcb9f14b22b845b841318e5e4eca04ecb9f14b22b445b8403f807e005c00380150062591201fc03f002a001c04e8439018a1c3207bc5b1046d0316304818311160324673863702d2160c09882b6813b00fc040803f002a001c00b884f0e1a222c0c58945059e57e4b6b83bf1b12387c35585c306f500fe0038017002a00c605786d711160b9401f80310076153c02783e7090a5e5a018c2e50dae161444585012b06134415b800b059e00c2027c88b2ce6062cafc987a807f0b9444581b105ae25f415b8189334a00c200ac0070c2a013c1d18ab3070e2b640af804f15b20e8c00a8007015e060c445825d007e252c1708387156618243868ce70192072431b858305ae03dc15b404f802a00a4003818505f2013c605823b16d22e6cd878bb12ae200fc4ff87dd08da1acc5a68bc517ae06642e78181019200e40d48370809f061417c8015027e00a40ef804f05520954122825b060e0b8404e82370d661f744ff89fd1ab625641d38ce91c9a06ec1a4927f161e065c0828ae6813b013c12a81df030a096c1e082e1060e091415482f9002a001c12385a90672093c304846908d60604064809d0d6a07c4239803908ae03d47bb8168809f077c0c282f90052001c00b86512ae2013c5228b5f16a6105c0628b550d6632cc15389ff13fa282419d85d31a3e33a4459814b044d) (q (ReplayFast.packedGroup 6 0x1f744ff89c312d200b405440b1854e597a054c08d05f218fc35687dd140a31bc4fe8ce91d6227fc4e18d1f03ba25a49d38b85039600a2046c083011a2f2c5fd800706d20314845408d810602a4003808306d2023418e884f018a5752054cbcd180a001c1b480c51ef102360038369010602345eb8c19018a574a04bc71b0d2e6ad43e3408d8d5a1f744ff89c312d2020c046802d000e18fc1b48b9517122cd40628a3b1b0a00ec06681af195244745c384a92d2a5f0a046c6ad0fba27fc4e18969010600b400389fd19d218fc5028c6f0d5a0f8c4ff89c306d2118418c8b951712054c4458acb05ae2e4c0eb8145356a4f9c5c3408381ea52948a5837926b20c6cc9d89ff138625a444b958d005b07640144021878e1ab45bc8b2505ce00844a5896f01b2264a010cd1f24ee194c1604019806607645878b772aae0b9c2138ec100020e9c23f4017972229345cd807d171d004e1798007800e07140038b63000e04e400b8013000e006460c94f700a6454200cc829005a02341eb8019107e005c32880130cfe001c19b8a712b7a2df413882df004212b44a0894d07260a5472b809712da035c0db402d805202341eb8019107e004c003833717a2173c1bd86ab1d0a4542009c007038a001c09c8007180a0234009808307ae00b400c87cd0052001c19b8a7117a22df4af685cf0b520b7c50a837b068a11c44a680a90c92192c341889d0646497c471841b018500b600380b10389004e00381c5000e30640588019002600b40038c0514e22eac5708b7c8163001c09c800700325d1c016800700320cdc60280b1117e11cc61940b1800e00645d58bd1066e07ec4ff408d800e2eac00cc00700320712019c42b093d006600394f7000e006400b80330316454403ad46f0d8a44fc26a830506526994c5e84bb067e0adc59e4033800e04e401981f880bb37a410c85cf179100ce7e480330032005c029c6c500f244fc26a8e2b0f16688c8b740338032005c00380b117dd006600381390032001c45f4019800e00cc602831d109a0064a028cd50e5601745be92bf181a014c5a386b5038100ce00388bf000e2d8c0298033003201d43958c1880eb03440038c0516c6014c0c98c3313fa310c6748a0518de34bc0198b470d6a118452b8b7d03d230b445e83f5070a205451f88bb044a3ffc00840538032005c00388bf0712062c8a886df04560d0a019cc05172a2d1c35a8124805b001c5b14019800e5832009c139000f001c02e80330cfe004c22a80190746117430784ef06aa1d6c3b787773486122403a839d006a2acc9fd844925b22b6200cc007107e004e0168033000e017400c80530026592c5f883a28027001c02e80330026005a016c00700ba00b441f845d07460d4c073402d800e0174019802d0eee292a016c0bb000e00cc02e846700a60e8c1ac839d067a005c360808d15b24ea45ac802c811b02ec003803300ba119c1d18ab30636023205dc033000e01742338193174100ce003805d006620ac0708873017620fc22e8355280a0e72070c007006602244158029017620fc22a888f0d860c24102844b0c8e03ba05dc033000e22bc02e4033800e017401980e1074602ec27c40e789120d545f340bb8746001c02e833d018a0e741ac80bb09110386003833d006620fc02e80c501ce02ee00b870d0b0a243c05d81130ce60382062c54f01bd00ce003805d067a00cc1d1801702520e741ac83550912117416b80c500f104a601983a3000e01742418ab304ba0c6c19e83af0bb204a422e814d006a1f6c6ef989882532acc18d8128818b07dc7664033806607e205dc4d12a0255f2019d15303de001a00acd1f1d0648140bf40078176001cd17870d002e02ec3608e1d000e1ddc00a9a2d0066633200ac0170176001cd1786c1018a097400a86c3011220ac10280290612120c2e483bb035e327205dc0070112031422583870c8e097400a86c3006a20ac1028029029623ac05d8007005220ac00a80c50112081422583870c8e05f40a5c25d0d86052a05dc0bb0b9e0eba0a5c30901df11c41d740c5800e0314439860719fe001c06288730c0e0054077870d028716142408ccd02b24d1a077c007018a21cc13680150c0e5014b8b934714ee4ae4005859d030203ba062c0c5000e04fed178fc8827b17245e4412f8c8e11c45e48b3b0b921ad41bd40c581ea03144368bea818b031400a8007011254843239549055e001c41582df002a0c2401483d708e22f242e4885f058a2852090c7511f0a0182062c007002a0c24415808906f2031412d827f048a07c4323816508d903161bc800701120104184882b0052074c4ff81330fba563435a80c5167d03d612380d38b4208f2062c3cd0b92216c2d0812f06f502ee12e81f3141e0e1c03fc647080d005631380068027057403f8176800f005c00986c1000e0054019870d0097161426a8327278d00ce30486c1025a060406480792826327456381a701ea4c1c05d813b08fa18da00ac0170d823874d21800b317a63bc89f8d1531c6005c36080150e8612f483f4015802e1b0420087c4802700a40038017002a004c12e83a3156600cc17c845d0d86012c397838708f60974570843300aa051cb19809d891a002a02ac72f307601e4246851924a1012e1c3847b04ba112c01a87db0c8e0b3450b8a0f13ba33a41ad89d10412) (ReplayFast.packedGroup 6 0x5400b8c0b17362ec41e380191706436c1738c47169a36a4609864708e22f5a00ccbb117ae173c15386ab0d6a030c5a640178052000417c804321b6005c5c88ba716f20f1c1738bcd0b9e40b423893ad141e255c0f58701057d005e000804321b600a417c801500d2019c1e38019002e32cc0128a0f205a2dc45e782e72f8d00660038069078e19443798da9003211b45998b3b05ce40b418f8a0e80cf001c00a800105f2010c86d806916d602ec1098da92cc62e4c571806701e101a60038b8516da0b9c62397c7166e36a45d44043800e00a4000801500862e445d38bcd0b9e0a9c35585a9018615a459240438052000417c801500d2010c05f8017196611b435580c32bb22cec2e793ac8187283400340bf800e0054000802900d2010c5c480bb03aa53ec36c8c5128fd010e0038b8514a22ea45cf837700861acc35a8b9d166e6894a1b4017882e27fc4fe8a09002e347c67488b324ee34cc58791c3006649fc936852d311901a6003802900020be400a86510de61cbc6d4806901760064659846d0d562cec33b85a902b62c4200cc417078e27fc50480171a3e22cc81692771a66296400c40bb8052000417c8a4d171204cc59a85cf13fe27f445686b506f60ffc4cf8ce907b20f6c5878a8d0796072c3c4883d0a5623cc30c810680d32e145288b3706ee1ad41bd83ff19660f3c1e889ff13fa22b45698ce9107a2c3c019927f020a0e7c1ef4067800e2e2459a85a904362c5a012cce918860dcc8e194c30d0a598c2748b7a8043105c0104001800204e400380010476079c122801511b607c412380f5004a099c4f9827f0b4a007411b40258002005404180f48003000460c800700022e6c00a88db00ce452c5a68bd72dca001c0a0801d0049019e00080150106452a02dd537000d014600383690dae0f0a000c00700020144c8f805b028222fa02dd60d00a3001c00086ab002a236c0168051010e00ec02682e50b0a0074ac1850301ae0adc339813b2999014600380010d56005446d80830be901360558006805b01a45dd86bf16850006016884f196627fc4fe8ce9188600a4019806700a255542ff8b7d05ce109c26783fb13260004a44881519da02fc379804d075501460038015005a32cc4fe8ce90052019c028836900b6017e003939b01bd014642782730176104402884272aaa17dc5ba4051800e0da40288c4f00be13dc83d8d0d019a36140c781d5275d02ee6888bee80cf001c0148cb313fa310c4ff8d1f005a213c00a88db00ce020c046803b01764c14061871b0e1a035e44586d70b0a1bb44248501059e3fb2061c01d0e1902ee5e695352e51007636b80af00390236003884f196627f4674803301a20dfc2a780010831020e0038369018a016a033c00713fe347c055800711b6213c1b48067048240b41df81cd061d019e003884f00ba1c6c46d81f9000e0da4d1a93e302b61dcc23c830e80b73a4c03c4051800e0da402d83f92dda55dcd68400193fa310c67489ff084e0004267402d802a00b40038b910d6a2cd446d8b94805b213c00a8cb313fe347c5c48029205a0efc054800706d255dc187815b28fd008665982a713fe27f450480171a3e33a4459927723860066936852d15a5005e20b833a802b019c00a82f9002e091c00385a50b5208dc043824e802f005417c8067109e2f5c00385a50b522f140438b2e802b019c046802d21b600545fb8c01174a2e3c5328bcb01762fec3559359328e16845f48007179616a400c8b22802b019c046802d21b600546058bd717362ec45c1863f0d5a0f1c17384710fba27fc4fe8a090676270c68f895900ae310c45981dd1cc208cc14087e5201d00560038067011a00b486d8017002a29a45d38bcd00a21aac1589359328e563401080198eaa265a00ac067011a00b400b90db0d5a32cc4ff8a0513fa270c68f8c6f19d2310c4b496c31d62006400a80d7010601445b64017a1b62e445268b8516d61ab400b8cb32bf607a469889ff140a27f419d827b18de33a4621817f02a22472046c067048a079c10f80c304cd00b6033808d0c2a00b45fb8c01171e29945bb8bcb01b227fc4fe8ce91886006404140d9800e1f742d49947010e2c8a041c42705ce33a46218083160d00b6033802d18162e6c5c180c38c7e1ab417387dd058227fa016c067005a001c5e696070b52021c592408387f60b1c041402d81861ab465989ff138625a401640d796e254d417382d307d1030e03380a9800e2e2444285a9010e2c5a046c00700ce02aa041c2d30c05019e0038083011a091c05482f900ce0c72054c08d043e0914356863f048e08ec0f382a901061f744ff8a0513fa270c6378ce924fe0f8c054825b060e030c9a884af005200cc20182930581030e009821f048a1ab43ee89fd19d2470c31f8a0518de0f8c93f8a09116627fc4cf89c3048e0aa4936802900660e3c20182c1102e23644ef82ef113a1cb425780492d1a2652054c139000e019e1b480c500cd023604682f901522fdc6008ba5171e2994a968bcb01764d64239908a81771f7415389ff13fa282419d85e107b902a604680a918162f5c5cd8bb10d5a079415340a9811a0be404180a914d22e445d39585179a01441589359328e16a42a64051878e1f7415389ff13fa282419d85e11a3e33a445996c30a3e3bcc0288d5508d102a604682f90d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x60ca7380a4802b1a5cd3584050406049c5c98b8f0c825a3400a4033970e1ae45c7402b802e00ac01980290002037c387806a806700ac0448029002e01cc258888500662ec45d68bd6806700a4015808905f2005c03984b10fba27fc68f88850176282445989fd19d21bcc000867f006634ccb3040338066173c1bb880b2cba105c28f84690aae0a641d54073b49e0002015c01700561c3c00080df0fba27fc68f802901e20b7408780730f023124350812500b901ce000802b00e6043e0038369029103c60008017005624440398c49254d01ce00b870f000201cc06fc31d037a141a039c7dd13fa310c67486f3000219fc60c80df172900ae000862700521bcc00b80730e3603c4d2784b101521f741ff89fd0b9e33a4621802a81e3001c039873307ee274c000836901e2222c0c497751cd610fc3d98c3680e7189c00b80730153213cb22407380520004313801700e612c408780f10de61f744fe8ce9188600ac05496e5000e0234385402b800219fc5eb8b8900562dc2087c007002e0004039876f06d203c44458acb018a4404a988d852536076c38a811731a6002a078c0171f9103b62e7813c80e71dbc03940df80562df2033d331000d00ae173842707f60b4c1804017800e0004033801700a61c2a00bc00701be000403386c50056005c26a913f317e15842b6823900f230c4be583951bb203b428040df800e000403386c5002e00ac26a913f0d4a1d6c3c29a6501be03c4d15924b0d320e5438d946f18320abc96c889681e313543628c3081bf000411c8067802e000419080670d2e00a400b802b0173154407b40b38fba27fc68f85512e65019e033802b002e00043c084d50b362b3c08784250c16094471f86070e26505429b80b280cf000403380170056154426a80f10fba1aac61887ae80cf005c01580670172005cb0640678052005c015855100025cd43d787dd13fe347c11780668057001c01580010226037a092ce3f1b25044e00380b10e1500ae003800101be000411c80070002037c0008017005600a438d831d13361ebc07b402b800e0004015870a82131ebc1ff40f1863a30644fe8c4319d200045ca8dd516f900ae0038017063a0004043837f04c200ac07887af0d2e041601480f7a1460ffa078c0070d8a66a49e28676805700ac0004017800e00043858001025a005a077d835000d039e0038585344a0e0c01c81d10a0615041164077800e1614365838300724b5c2698077348644d400540e1800e07fc1b58b6481bf018c38540d98d96012a00bc001345e001c00b80d921b6000436584d52152037c385800730761b2cc1a806109aa3874c5e86a50636032405b898d0b3a524c38d85f3077e5b848a540df863600042ad8a0f19d200a48a582af112e5c146188aef05b10366b378000802f001c00080ab000e088c3854001802e000409c40c3820217441e291da8003005c00091508087001c239838d0ad1000600b94f7000e030cd1280170086154400080b1180a2e54ab58b4701ce2df2061c01700520ac4021855100d726cc3ee40438086005c8a84043808600040358017117d01ae003806304c201aa034c7dd1a4250ba033c07b15a9010e00b8bef2de6005e02180c3049e01a400b800100ce03da061c043048a030c0f88069002e096c000808904fe191c0f38e3307e6099a061c0690086005c00080c300ce1142061c0070086030cd128080818701a40218001010202fe43985850dca00e4aa8850335125f5a058c955000d01a607a804380d2010c386406980d2010c00b8067000101a60fc804380d21aac02180b101be00b2058c0070002010c00b806901621aacd1280be816301a400b80430002022400380010052030cac680b1344a3f22058c3090d6a2cd459b8b4516660f1c173812e80d3000400b8069012207e4034c0d900d2005c02180e12c0e00a444280ef0b9e02c2077cb9f16762dc4aaf885d01cf0b9c62340e18db2037ea08807881b3000471980691f91035ea0b800681870bd40034069800e005c02180010dae689403480bf8b0a21cc30399c71a162a7409b82b680d3001c0219a250dae005c003802906121f744ff8d1f072227f462185692fa21684b96889680a3001c0288062808700040448697002e01a443980430d564d64ca385851d2e6a2405f86ad06ba2e445d39277078e286c459863b02d611ac0be95aa817f161443980890d2e2e3c5d2885d24ee0f1c50d88b30c7605ac235817d2a3d010e0008089002e01a402180918e1a019e30388730285010e0008089002e01a4439804313fe1f7442e8b9f0b4a50140488b9c80870004044801700d221cca288697005250140218067012321cc30397170121019e4e18067110a0b9c16040918c0e21cc04485851bce342c0018cf90302024205dc3ff24ee0dda034c02900d25294356958c80d30c2434b87dd07fe27fc2e48d1f174604245c6406796e2391c5b74043971e4be45bb402587a207ca00bc627000100560098b8f03ba2592000c0170272001c01480170476000418381e7048a0be400a802504ce0c2c1738da9066209fcd198372804b0be411d824704b6091400c81f108da27f467491c304fe2bcc0a780218bb6001a00cc6d90185005e00b8c19002e3014003801700020be400a865117562e545388021323e1ad40b18b46802f001c014800105f2) (ReplayFast.packedGroup 6 0x9e1ed817e804b001c00080270d960092013c0ed000e0db400d800120f249ac20886972a426264205875d01bd009601384493241005600a8247029e001c0008025002a087c1c180390dca1614b7b803d03a2140c030827f0812150439f402581ea0056014801b05f2009403b9645003602443558015328e021c03885cf0b4a693c5b78697083a012cc4c409188e6084c00d810f2cc232cc4ff89fd1386347c67496b12d2e0244d278697080a21c433685d5032a0922048d6b1196627fc4e1960712d201f203bc0f9004b3f2400d82f906f2452c00d8213004a0abc12985a114c22fa41938076807b001c11d801b05f2237401e89970772091426283bc80e301c45e54087800e0e0c3558477328d01de03e8bea804b006c1098b9f14b22f2c5b8834b00fa0c9c5e6401b800e00041ea80010036009403b800706fe0f94689843b24164a6c48d8317092602dc4b34077803601dc5e880070002009400d8d29010e660203bc0070036009400082730156001c1bf83e5086a125448d83b4804b001c00080e904c2660400dc01b004a2b1c003800107ca3f240c5888b00b657e40648944804b001c000882d14ae021a00dc00700020dfc1f28261053e3f22000c00129ee006c012800100c702440fc40018002009403b833d0036018c0c88c2880ef001c03b8063344a454203bc06300020cf406b4063804a006c0008063185203642d280b12cc20d8459c4063804a00042398921000211cc0128063021e000401280b280c700040128473124200040128473003602fc1294025800201dc012801b200a22bc0264025800e000403b80250126018c2d280ba80ef000403b811101ce6972088c00704c245440038261003604447e440e78c4e006a03bc01b00020cf42208d48804b001c94b801b8002006c012807701cd03c6be6800681b303645cf40e797560d845a340778002009403b801b051d01de012801b000211cc49040258036000401280770099038659d8365163901de012801b000201dcb2a40bb96720d3c5b74093abd22cea03bc05f00365832026cb2906ca2d1a012c007004a006c0009a5d17a20984cc04025804a006c02f94f6804b009400d96f4804b001c00d82610791006e012801b01e1012e3ad9a4c807b001c36696f700ee274c0734025800e006c000833d004a4014a628087158e00f4049884f1116062c05d403d83e20d3c1334025800e0134000833d0d9a009416b804b0126222c006803d1aae07f411f87c90f9661ec3b79a430592229c9fc4093800e006c055404b800e006c000833d00f602aa00dc00700360134000804b2f9a3632025c0e10095006e0268001067a006c3bc832e809b013404980f1800203c4087c27d185203e4b30834b083103e600389970dca1d52078c253000102ce1358f5e81270134000833d0166024c0668d8c81bf2d0c1b08ba681b30d8459d40cd800e056c15a9a35019653cc187987b08b60564b9c859d016e0c0c0a384f1056e103a049c04d0002024c12d836308e6093a049c001067a035c000804d08e6036406f8001009a11cc06c80290002024c109831905f20cf4a1c8363162e2c8c58e8417078e18fc2e78f212b4611c496387670eba285417685f30c02219475482a3098a1674066914f1a91037e3568b2306c62e92049c093176103665928363174d02ce026800106f202cc069c25b06c207c2059c04d06f20004155802901da000444b82af258e0d842fb8b3e809b0134086804d0102001c0a0832480e7001c1fb96c92d7a539c15c9002809b001c026888b00020cf403980b3200a5314043818b109e2b1c05dc0fb01922514167849d09360efc1fb8411042e387a059c073009a000419e805f010602a6386808d800e017c01d80af2d2a5f0c650888b1bce36e4c3d9501216a01e2039c007009a000419e88db00e600a403d9a5f109e02349fb80a58b9e0b5c445858512fa02bc48780970eb6011cc4c85f308221cf46f3408d96e20d4458e407b800e062cafe829f00f6059c22f83f70b06571470f407b800e139c14f4073809a000419e806b80be01461b38006809b01347e4808f00d601440fc406b83f2001c7e4831b00020cf45819a3501964f8c0ad8dd9229610442b2856d061e17cc9ca83bf07d65b82006c12d01b1000600680010271012e003836b08e600f411a807880030034040800d00021b2c12380d3025a012a019c6c1002f4654003400d802e45440038001002e0034015c6c12329009600386c11b45003600b802b0d2e0094006870f0aa202ca006c00d002e00040328fc8804b005c012870f001a00a4015869700021a9c17e807b07fd0096313800c801f1754012400d80561a5c006831d002e1c3c082400d80561a5c00b8001001e0be4039896f13fe28843ee84b100660054035870d10e23f2428d927701a211cc01486150b4a283c86d8bc516de255c234846b001a0a5c08a8af680e71a5c4e18d1f04063bdc03983c7173a2e945cf86411c8d01ce5c7864101f101ae01983c7002b2e7435c8ba4801f005c05480070056118400b800f09621f744ff8d1f13860054000870b02da12c456380291f92173c752808d17ad003e003801700020df436682d71f9201ac00793d312a600f2035c00711160b5c00086cd06fa005c035800707ee02ac386888b0316160cbcb863c80d70a7cb5e8e8d007a)) (q (ReplayFast.packedGroup 6 0x2ca2012c43704b2055200ac36300f9004600a80110271006e21488148023009400a801b0022009c01586ab026e2afca37913f060a014c26a807900ea1964d328ffb2c0212ec14698bf030e0adcce2402b804e03c401480330036005419b802b185203da013c011002a009cc8f815d0db9009e0008015004a0044013803300360cdc0158c29020900ce00880150e3600cc19491508067005401586dd002a4544000802500220054013801b0e3600a40158093066e30a41bd83bf0066181c3f48079041e052c05981672b9a02dcbf740338002006c00a80250022009c014802b18522f440008015004a0044013865100360cdc01e8c1880570054008815d22a1009e038804280230054014803300560044851802680230054042801080570044012801500021c6c186921d005651bc04e40118052006c00a83370066004404982b112420ffa049c0152145004600a82b1006600a400d833700021c6c1868bd10b9e00ac26d809318520dec1df8011178e3062008c01500360cdc0084093802a00ac186871b0002024c02e803900f24a543c398af350e2a4cae34093802a306400a803316fa0004186871b0562006c19b8bab083a53644fe8ce9106e0a5a019c025002a00040389150805700548a840278036005419b8c290211009600a943d17a20056000801511d603d4000801511d60054012802700a600ca013c025012600ac02485a1004d001e0ad800682d3067c0034167b256001a04dc09b000d059615a800682c736a4003415f9d1a001a0aeda25000d0566694800682ab482c0034153a4b2001a0a8c381000d053e46d80068297524c003414995fa001a0a3c73b000d05169f180068287344c0034141b46a001a09fc70b000d04f65478006827766dc0034013802629d209bd911000d04cec1b8006825f004c4b2412bad7a001a094d635000d04967498006822f2c0c0034115a49a001a089cd85000d044600988f6821f004c178410b9c32001a07fc369000d02de05b800681cf0c3c00340df8026070a06cc013037d035e18a800681a70c4400340c787da001a05fc3ef000d02ee1f280068167073c00340ab838e001a048c37d000d02061b5800680ef0db4003405d8706001a02cc37f000d00ae00a802900020094076801b06120224020809318520ffc38d8007004a176c7e440258002005447580f5004a04fc00a4025802a022400d8001008200a434b830900ba055450a4015800e005405580250d8204b48ca4025805602040008015012600ac0f882450d6a08ec00d825b05f200942368a0518de01dc189402b812259140038091002a00ac35591948057001c0488015005600a404880150126194400d82f900b2006c61487dd13fa310c6748a0518de00f45cf8a5916762ecc5b88bcd01322a3445e81e926b6318c3e882eb025500f62d2803c80b3001c014809100020054049801b05f20db414d874315fa056c581907900b20c3cae081ab08220efcd5080b3144628844568d1f196640b406c40b3852e29eca7f40ab81223f2204cc1ad173d024e003838301ad024600a8001010f001c36b80ef3076493403080b7292501de0038025344a08340ce404996761ad45e6403d80261f744fe8ce913fe257c68f899f115a006c06880010732173c27f9305205a09dc01e8a8d05b6012416383a915a620f429585250b260bec04c905480931f744ff8d1f05b627f46748a8d260a40b413b85cf133e13fc4af80010732107cae48b0f021500f600989ff1a3e4c1481682770b9e267c27f89fd19d2257c456800107322db45d38091081a22f458780490c02205c4b183e0804f2cfc35a8bea804b001cc1d829a802b0094123814f004a006c17c821f002a034c0f883a513fa33a44ff823b04b6034401380770772099c1638029151a04b412283cb0c7e34c43c480570485009e07a8025807a591400d82f9002a00f4258808718521f7450488b313fa33a45028c6f13fe347c0128615000200a4049837b07fe101438d827701fe5ac44e1896900365984b038a8d004d024e00d80d10b9e17541bb85d314b22f2c5b89697151a1db4338841d055a240c14b81791321021e01e8025002a00a4b22801b05f2021c078800706da000457e907901960ad40ad8059082261ec187859d077e2b6c6478f211936581c3ae8870810f001c00d82f92f9a012a01ec025002a006c17c80010732136c01480871852024c53e8c0110a6298c5d88bd713fe28142e78d1f12be31bc8d783ff05b600f439381e318161fcc3b689870c7e23cc1fe82c1094603aa049c4db025a0046003801b185203449ac993b009627fc50289fd115a102c4e18d2f18de33a4621869712d21bcc0088ba516822fdc5bb92fb151a22f4587841d23e235449434011803630a41bd827712be267c068872701222a341ed81e302fe22e4ae48b43060200448ae82968123004c13b800107322e7c5d38b6d12ca22f4587840d024604643008593050e087440b4087804a01de0008071800e0db45819079019601649cc404ba6b2173c1bb85d314b22cec5e580d9179a57ec1e981ca807b1c6c0cd8696804b3f248a5801b002a0be4014802501da00f4365801b055e552426a90a9083a1a5c34f875b313100f6076801b18520be49ac993b08160dec4ff8a0513fa09dc4e18c6f19d225a40ba80c72946168430082af17d6) (q (ReplayFast.packedGroup 6 0x11cc21982130c7e0ab49718a2314421ca439389c5058a347c02b82e905b603e40098a7f07621abc33440198022000400182f908ba0dbc5598483005217242fb814d003100960008011002a00941ce836f15660e1c001845d00561224afd86b115b2105c1e382f90c7e0ebc0dc80290b9e40b41d092c714361d9c30088b315310096000802b004a185456c800305f20dbc55980d1005a0044000845d070e12241e98417078e10cc13186db1506252c4a6876712b225c46268af6805b01dc066402b800200ac1c3836f0006084c1ce80290022005400083af1566117456c8417078e0be431f84710b9e40b417782ed07424b1c50a8a1b0ece1da430089a11166030c40a88170ee224340f184af008a164c06c80dd01e500ae0008011075e000c22e8ad9078e0be41c3836f0c7e11cc07184710051009e0b883f0804b0004001845d15b20534005c00100222acc01a87db25b1000e00083af070e0dbc013802b005a12243588ab300060ec4005844b006a318438689c100b203146568f290865002e38680bb02ae0094445805919ce15f40d240038002004400a83af070e0dbc24486b101760e6431f8585015e013c01d8003089600d43ed803308663ca421189cf05d2270c4ec8a0b1dda085425484af09f6008c268892502de002a019c0ff0119000e05785850176222c01281570366002c31d800309a20624030853f2f8500b605d888b0256237c0af81891d461c3430280911116243c6f388a7022500ae000802b09122b64013838706de18fc559802d0866038c21381e905820e6c4a5833d069a0cac1ce80bd0a9e2b1c02d402d81fe023402f870c805700040148027070e000404883af11162acc015807b005a17cc386897d121e379c2a18072805b0004008801506de18fc07182c51362173c56c817305161d6c3b387690202040c4be88170762078c35782d080570244035402780220054000802908c20dbc559838709060c6c2e485f7004e0e6405d83af0b3e04d44ce8a0f13764ca4556902d0e5204bc08f8123023207e430f85930516295c32e895f08660a2451082bb0885009e000801106de0c6c01484830b922acc2fb8019012a023c0fc80ff022e051400381490ee6039c0d580671895006600080111566112c3ed8ec6802b000423d401184ba00060008011027d000600a802b0002009c00c80110216018a013c011021a00ac0138015802a0124008813100e9009e008870d0032058c4748027002a1aac008800102a200b406b8679014612a401980370b2650e403e85a9133a33a40344037806600640008151004e058c17c80150d562f5cbb5809931321c6c06a403380320004474802d01ae00f400a86ab0b8601e468c8a4730f600da016c0150d56000406380bf0241009e00a80190002042c01686dd006200f200cc01500a61ab403a40158022043400080190052005400880270066010401f8337291e27fc68f8dd7077e026cbd083b7089e6a1c06781f91bb61c3201fc0270022018c00c4033804e000400a8011006600fc04d97a1242100fe013801901120cdc0088033291e27fc68f8029077e375a019c03f0029009e019802a803300440868019109e01f200cc027002a0044021828f002a00446c6801904f9010e00880010216010c8024027802204fc013802a8097049403c403f8022000402a873900f204540928133065a3e82013c02700660054025807d007e00a2034c011164a2c9c7da8b14807f1f744ff8d1f133e173c27f806905b616a40088b25007e2c9a034c011287101363978054807f1d7401f4027809a00cc3ee8bcd17ae29645cf976b179e00a4013803f93fa33a45028c6f079620bc01f405580f21234d5d8166809b0054025c011000201543864043800202ec0088e7102a500ce00a8011000207e4018870c802b0054008810c802b004409f8014804f17541ed837a802b005401380330096010c2a8404b8002009c05080328087000400880bb028610ecbd081552536035a019c02b004e00a400a80110002022434b8041200a102c47580ec804f0054000839900661a5ca288043063a2fec0258069081664ec09389ff140a27f44e18d1f13b231bc674896903ba1994b46812f0ce2263c60c951b0666009c2898c931819012e008804c808700a40198697002a00440fc804b00fa11844278085008634849824027804e06546014085802200041cc80e117ae06345e6407d80225752019c01129ee00cc014804b85f200540088d8d00960dec2058277327627fc4e1896913fa33a45028c6f28720f6c0298075004e575203ac0112e11014e00896f080970be40259a5480670044019884f2ba900ce00a803d0066010e008993b067a02a48024033800202ec00a803d02ae222c0198025002227fc68f8219008602bc2c29ab50016025c31d820b091e04f2021c0110e1900f600881f8806700a400885c30b9e03b458e888b03663f02013ca8d02fd00560088001002a00a401380330d2e010413e80b9002a009c008806280670054044802b802222fa013c001002202ec04881432f42034a00ac02705f2084c008802b04fa523c4ff89c312d2005417c8011287216a45978b2300fa2c9200ac011163a0be45cf8bd7179600545e6402b810200440284027800203a40088027109e574a013c00101d20244008802903f21c342d48b2f014a) (ReplayFast.packedGroup 5 0x540088ab30052001401a87db08ca120c1c3844b0c8e000c0a78489075e173c00583990ca200c41d886b7001e10cc0f484231e520ba417589cf13aa267c68f89d9123e07cc10a820904d2142c2888aa10046226c2c989251212138c13280df0441003e07f81590095001600580bb00060014445800f356a060c3d684630c75003e397869080170004008802900062b641d785cf001e117417c800b1a661cbc0b1814d142a12244a686db005a0084386400f8002004400a802915b2000c55983870026112c01a87db0c8e1194241808301c6101c0b982c5141e18044ed800f0921004e0008003029e12240148ad915660e1c0028083003a10cc0718ac703d21c34003c0010022222c1d785cf031605a400385f30c6e339c2c182b6800b0004002400780220054213888b00b2062c02d80bd01920cac4a2894b129a0b3c160849d077e068a002c3af09062f9436b983b028e04a40fc40038002004400a80250732000c17c845d070e0dbc31f8ab3000e0e74014801309121ac4afd83d306be0ebc2e781b90032001420e81e9004e1a243388817071e0304bbc4005802a004431f86b10b9e00640dc835f07a657ec01780270d1219c4349881711da263c1c78601144628841628d1f12be0a2c075809f0222001479e8514805f005400895fb0c7e10845178817102a285450d868913123aa416283db02e202b446a85a7013e046c0884019961e1d9c5118a211d52257c150868c802700040148007004a000c1c380010022084c1ce839905f211741b7863f15660ebc2e78013086609f436480190c0217fc01782890ed207b4c4c82970cba288c4d0894d26dd00be00880150b9e009c40a806f102e24d40f1808b260a008c50a8a1b095e2684459859301b611ba013c01107b6009a00cc011002a173c15692e31446288451487290e4e26841628d1f12be015c45982e9005e0b6c145893514fe1db42c988f301b6041c036846e80270204028400780020054008802500060be422e838706de18fc55980190c2a004c24486b12bf60f4c1d781b90052173c003843304c61b24541875b0fb61d9c01986ef006e180440b868905b60f6c50a811d07e100de000801100562aca019c00101a2136c0198601102a25ec2da4033802200ae15684591441001e000838700e201dc0b280cb028205240038ac730f603ec2ce84111ed2039c0c384c50826535c22540138002006400182f908ba0e1c1b78ab3042611cc2198029002618042ff80f9000200441d7836f0c7e0ec437786af0512205440b890d005656b4982402b802a004439481e305b60f6c50a8471138a0ba406c8ca88027004400083af0b9e)))) (q (q (ReplayFast.packedGroup 4 0x245594007800604fc0088001000a0d04001800b016a1dbc38d869101c62b64445801f158e022455984330052016c00380c903c22abca9e999a801700041a083af0006120c2cf90a90761001600180f1027e000e0088001000a1174001800b10e609b456c83c7070e02242258647006a10c4507817d080d002e0008003090600141d7859f00c6000400180290112112c01a800509060c24009800b001e021c1d8400f8002004400a800f002610cc0018089006a0e1c1b78483000a0c241d7859f0052112c2e48219142e27744e88a151d522714507845d003217e400e84890d625e7cbf3801b1dd900760008003011200d4241800506120ebc2cf83b10dca00a42258013001609b402e803900f202ac883823f02761eac63485c68033004400a864701160bac17485c90432285c4ee89d1143226f4507893b142a3aa455285cd0a2222744c38573099a1d840f68694802700040018483075e167c1d880b1001f000c00280628017000400883870b92086403f8a0e800b189c001c0010022001417c845d00520ebc2e7800b0732000c3288ab3070e003c22580350fb6191c02393053132022c30085ff142a285c20886c9083a107c4d089dd028220543c4821504120e744c181a10a16144408780a70b26169c25b400f8006013400540058002) (ReplayFast.packedGroup 3 0x40048003025a1bbc1d88007000a10cc1b7867f0de6693c1d5848904c63efc35e87d10cc9002e0008011000a001c17c8ab300061174219802906de1c6c1a0871d0ede693c131800b0bfe180434880010022001400382f908ba10cc1d780290b9e000c33f8ad901c60e8469983ab142a25347df400b8002004401583ae80130004003845d029a00d40044007800200440038005075e00a42e78003027e0164004888b001a189c0c586ef0016028c2c989a1142a07cc1df9b05092e0a7c1678ac72e722512005c18b0006003402c80fd01ca2b1c4a295fd086e01ea004c001002200a41d780030906167c1d89a2f21d2)) (q (ReplayFast.packedGroup 2 0x2acc22590e90eb63a140b04007800e000c00286c1001a005a003c001000a000c36080ef0af604fc3a18128800b002400180650022000400380050d920be45598003027e002422e8433075e00a42e7836f025a0ec4377800b25c60864c4c85ff0c0228543ad89c5129a003c2258c611fa212243559a4c801f) (q (ReplayFast.packedGroup 1 0x1c0068002800f00040018007075e120cd178be4800f001400186c1002e00440008003000a1b04003845d029a00d41d784830bb20c2410c8a0f19d2) (ReplayFast.packedGroup 0 0xc00081c48007000c00286c1002e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h105 h107 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3158,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z3860,Z935,Z935⟩,⟨Z1525,Z4152,Z1525,Z1525⟩,Z2398⟩,⟨⟨(R u71 Z313 71),Z3305,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),Z3939,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1622,Z2595⟩,⟨⟨Z590,Z3471,Z590,Z590⟩,⟨(R Z1292 u58 58),(R Z4007 u56 56),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1850 u108 108),Z2713⟩,⟨⟨Z772,Z3633,Z772,Z772⟩,⟨Z1414,Z4075,Z1414,Z1414⟩,Z2049,Z2843⟩⟩,⟨⟨⟨Z88,(R (R Z3206 u122 122) u125 125),Z88,Z88⟩,⟨Z974,Z3882,Z974,Z974⟩,Z1544,Z2463⟩,⟨⟨(R Z391 u41 41),Z3321,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1127 7),Z3955,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1647 1),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u6 Z648 6),Z3517,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1343,Z4024,Z1343,Z1343⟩,(R u6 Z1912 6),Z2760⟩,⟨⟨(R u1 Z809 1),Z3710,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1439,(R Z4093 u109 109),Z1439,Z1439⟩,(R u44 Z2235 44),Z2889⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3257,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z3905,Z1004,Z1004⟩,Z1567,(R u57 Z2493 57)⟩,⟨⟨Z480,Z3375,Z480,Z480⟩,⟨Z1168,Z3973,Z1168,Z1168⟩,(R (R Z1744 u97 97) u106 106),Z2674⟩,⟨⟨(R u7 Z688 7),Z3566,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1377,Z4041,Z1377,Z1377⟩,(R u70 Z1950 70),Z2790⟩,⟨⟨Z868,Z3775,Z868,Z868⟩,⟨Z1482,Z4110,Z1482,Z1482⟩,(R Z2302 u41 41),Z2906⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3283,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z3923,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1587,Z2557⟩,⟨⟨Z548,Z3422,Z548,Z548⟩,⟨(R u57 Z1223 57),Z3989,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u44 Z1807 44),Z2690⟩,⟨⟨(R u71 Z727 71),Z3598,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1393,Z4058,Z1393,Z1393⟩,(R u71 Z1994 71),Z2819⟩,⟨⟨Z898,Z3811,Z898,Z898⟩,⟨Z1502,(R (R Z4136 u56 56) u109 109),Z1502,Z1502⟩,Z2346,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3174,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,Z3864,Z945,Z945⟩,⟨Z1530,Z4156,Z1530,Z1530⟩,(R u107 Z2415 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3309,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1100 70),Z3943,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1626,Z2610⟩,⟨⟨(R Z602 u5 5),Z3488,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z4011,Z1306,Z1306⟩,Z1858,Z2726⟩,⟨⟨Z781,Z3645,Z781,Z781⟩,⟨Z1418,(R Z4079 u106 106),Z1418,Z1418⟩,Z2060,Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z978,Z3886,Z978,Z978⟩,Z1549,Z2470⟩,⟨⟨Z431,Z3328,Z431,Z431⟩,⟨(R u71 Z1142 71),(R Z3961 u109 109),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1693,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z656,Z3524,Z656,Z656⟩,⟨(R Z1347 u59 59),(R Z4028 u56 56),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1923 6),Z2771⟩,⟨⟨(R u65 Z824 65),Z3727,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1451,Z4097,Z1451,Z1451⟩,(R u44 Z2239 44),Z2893⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3261 u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z3909,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1572,(R u57 Z2502 57)⟩,⟨⟨(R u107 Z507 107),Z3382,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1193,Z3977,Z1193,Z1193⟩,Z1752,Z2678⟩,⟨⟨(R u7 Z697 7),Z3572,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1381,Z4045,Z1381,Z1381⟩,(R u7 Z1967 7),Z2794⟩,⟨⟨Z875,Z3782,Z875,Z875⟩,⟨Z1486,(R Z4115 u106 106),Z1486,Z1486⟩,Z2332,Z2910⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3293,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z3927,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1609,(R Z2565 u58 58)⟩,⟨⟨Z558,Z3434,Z558,Z558⟩,⟨(R u57 Z1231 57),(R Z3993 u106 106),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1826,Z2695⟩,⟨⟨Z735,Z3610,Z735,Z735⟩,⟨Z1402,Z4062,Z1402,Z1402⟩,(R u71 Z2002 71),Z2824⟩,⟨⟨Z907,Z3824,Z907,Z907⟩,⟨Z1510,Z4140,Z1510,Z1510⟩,Z2371,(R (R Z3103 u108 108) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3181 u58 58),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z3874,Z950,Z950⟩,⟨Z1534,Z4160,Z1534,Z1534⟩,(R u107 Z2427 107)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3313,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1110,Z3947,Z1110,Z1110⟩,Z1633,(R Z2618 u59 59)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3500,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4015,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1869,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z789,Z3663,Z789,Z789⟩,⟨Z1422,Z4084,Z1422,Z1422⟩,(R u44 Z2132 44),Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3232 u59 59),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z3896,Z989,Z989⟩,Z1555,Z2477⟩,⟨⟨Z440,Z3337,Z440,Z440⟩,⟨(R u71 Z1150 71),Z3965,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1705,Z2651⟩,⟨⟨(R u70 Z668 70),Z3547,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1365,Z4032,Z1365,Z1365⟩,(R u70 Z1935 70),Z2781⟩,⟨⟨Z847,Z3737,Z847,Z847⟩,⟨Z1462,Z4101,Z1462,Z1462⟩,(R u44 Z2243 44),Z2897⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3267,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,Z3913,Z1037,Z1037⟩,Z1578,Z2541⟩,⟨⟨Z527,Z3388,Z527,Z527⟩,⟨Z1200,Z3981,Z1200,Z1200⟩,(R u107 Z1777 107),Z2682⟩,⟨⟨(R u7 Z704 7),Z3579,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1385,Z4049,Z1385,Z1385⟩,(R u7 Z1974 7),Z2801⟩,⟨⟨Z882,Z3787,Z882,Z882⟩,⟨Z1491,(R (R Z4119 u56 56) u106 106),Z1491,Z1491⟩,Z2336,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3297,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1073 6),(R Z3931 u56 56),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1613,Z2583⟩,⟨⟨Z567,Z3445,Z567,Z567⟩,⟨Z1237,Z3999,Z1237,Z1237⟩,Z1832,Z2699⟩,⟨⟨Z751,Z3616,Z751,Z751⟩,⟨Z1406,(R Z4066 u106 106),Z1406,Z1406⟩,Z2011,Z2834⟩,⟨⟨Z921,Z3835,Z921,Z921⟩,⟨Z1514,Z4144,Z1514,Z1514⟩,(R (R Z2380 u106 106) u109 109),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3199,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,Z3878,Z963,Z963⟩,⟨Z1539,(R Z4164 u56 56),Z1539,Z1539⟩,(R u44 Z2441 44)⟩,⟨⟨(R u1 Z373 1),Z3317,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z3951,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1637,Z2627⟩,⟨⟨(R u6 Z641 6),Z3509,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1322,Z4019,Z1322,Z1322⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z802 1),Z3689,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1428,Z4088,Z1428,Z1428⟩,(R u107 (R u105 Z2211 105) 107),Z2858⟩⟩,⟨⟨⟨Z187,(R Z3237 u59 59),Z187,Z187⟩,⟨Z1000,Z3901,Z1000,Z1000⟩,Z1563,Z2485⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3352,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,⟨(R u71 Z1156 71),Z3969,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1716,Z2661⟩,⟨⟨(R u70 Z676 70),Z3559,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1373 u123 123),Z4036,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1944 70),Z2785⟩,⟨⟨Z858,Z3757,Z858,Z858⟩,⟨(R Z1478 u125 125),Z4106,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2280,Z2901⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3274,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,(R Z3917 u106 106),Z1045,Z1045⟩,Z1583,Z2548⟩,⟨⟨(R u44 Z534 44),Z3412,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1210,Z3985,Z1210,Z1210⟩,(R Z1795 u97 97),Z2686⟩,⟨⟨(R u71 Z720 71),Z3591,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1389,(R Z4054 u109 109),Z1389,Z1389⟩,Z1979,Z2805⟩,⟨⟨Z892,Z3803,Z892,Z892⟩,⟨Z1496,(R Z4132 u109 109),Z1496,Z1496⟩,Z2341,Z3070⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3301,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1079,Z3935,Z1079,Z1079⟩,Z1617,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z577 u108 108),Z3456,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1275,Z4003,Z1275,Z1275⟩,(R Z1846 u108 108),Z2704⟩,⟨⟨Z761,Z3625,Z761,Z761⟩,⟨Z1410,Z4071,Z1410,Z1410⟩,Z2042,Z2838⟩,⟨⟨Z928,Z3841,Z928,Z928⟩,⟨Z1519,Z4148,Z1519,Z1519⟩,Z2386,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3160,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z937,Z3861,Z937,Z937⟩,⟨Z1526,Z4153,Z1526,Z1526⟩,(R Z2404 u43 43)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3306,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),Z3940,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1623,Z2598⟩,⟨⟨Z596,Z3472,Z596,Z596⟩,⟨(R Z1293 u58 58),(R Z4008 u56 56),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1851 u108 108),Z2719⟩,⟨⟨Z775,Z3635,Z775,Z775⟩,⟨Z1415,Z4076,Z1415,Z1415⟩,Z2051,Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z975,Z3883,Z975,Z975⟩,Z1545,Z2464⟩,⟨⟨Z421,Z3323,Z421,Z421⟩,⟨(R u7 Z1129 7),Z3956,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u1 Z1653 1),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z650 6),Z3519,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1344 u59 59),Z4025,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1914 6),Z2761⟩,⟨⟨(R u1 Z811 1),Z3712,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1440,Z4094,Z1440,Z1440⟩,(R u44 Z2236 44),Z2890⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3258 u123 123) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1013,Z3906,Z1013,Z1013⟩,Z1569,(R u57 Z2496 57)⟩,⟨⟨(R Z496 u43 43),Z3376,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1174,Z3974,Z1174,Z1174⟩,(R Z1745 u106 106),Z2675⟩,⟨⟨(R u7 Z691 7),Z3568,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1378,Z4042,Z1378,Z1378⟩,(R u70 Z1951 70),Z2791⟩,⟨⟨Z870,Z3776,Z870,Z870⟩,⟨Z1483,Z4111,Z1483,Z1483⟩,Z2329,Z2907⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3290 u56 56),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z3924,Z1057,Z1057⟩,Z1589,Z2560⟩,⟨⟨Z554,Z3424,Z554,Z554⟩,⟨(R u57 Z1225 57),Z3990,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u44 Z1814 44),Z2691⟩,⟨⟨(R u71 Z729 71),Z3599,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1394,(R Z4059 u56 56),Z1394,Z1394⟩,(R u71 Z1997 71),Z2820⟩,⟨⟨Z900,Z3816,Z900,Z900⟩,⟨Z1505,(R Z4137 u109 109),Z1505,Z1505⟩,Z2348,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z3866,Z947,Z947⟩,⟨Z1531,Z4157,Z1531,Z1531⟩,Z2416⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3310,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1102 70),Z3944,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1627,Z2613⟩,⟨⟨(R Z606 u5 5),Z3489,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨Z1307,Z4012,Z1307,Z1307⟩,Z1860,Z2729⟩,⟨⟨Z784,Z3651,Z784,Z784⟩,⟨Z1419,(R Z4081 u109 109),Z1419,Z1419⟩,Z2061,Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3220,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z979,Z3887,Z979,Z979⟩,Z1550,Z2471⟩,⟨⟨Z433,Z3331,Z433,Z433⟩,⟨(R u71 Z1144 71),(R Z3962 u109 109),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1694,Z2647⟩,⟨⟨(R u70 Z661 70),Z3534,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1348 u59 59),Z4029,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1924 6),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z830 65),Z3729,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1453,(R Z4098 u56 56),Z1453,Z1453⟩,(R u44 Z2240 44),Z2894⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z3263 u123 123) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z3910,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1573,(R u57 Z2503 57)⟩,⟨⟨(R u107 Z510 107),Z3384,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1194,Z3978,Z1194,Z1194⟩,Z1758,Z2679⟩,⟨⟨(R u7 Z700 7),Z3574,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1382,Z4046,Z1382,Z1382⟩,(R u7 Z1968 7),Z2796⟩,⟨⟨Z876,Z3783,Z876,Z876⟩,⟨Z1487,(R Z4116 u106 106),Z1487,Z1487⟩,Z2333,Z2911⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3294,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),Z3928,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1610,(R Z2566 u58 58)⟩,⟨⟨Z559,Z3437,Z559,Z559⟩,⟨(R u57 Z1232 57),(R Z3994 u106 106),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1828,Z2696⟩,⟨⟨Z739,Z3613,Z739,Z739⟩,⟨Z1403,Z4063,Z1403,Z1403⟩,(R u71 Z2003 71),(R Z2829 u56 56)⟩,⟨⟨Z913,Z3825,Z913,Z913⟩,⟨Z1511,Z4141,Z1511,Z1511⟩,(R (R Z2376 u106 106) u109 109),(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3183 u58 58),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3875,Z951,Z951⟩,⟨Z1535,Z4161,Z1535,Z1535⟩,(R Z2432 u109 109)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3314,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1113 7),Z3948,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1634,(R Z2619 u59 59)⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,⟨(R (R Z1319 u89 89) u122 122),Z4016,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1874 u5 5),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z792,Z3670,Z792,Z792⟩,⟨Z1423,Z4085,Z1423,Z1423⟩,(R (R Z2142 u41 41) u58 58),Z2855⟩⟩,⟨⟨⟨Z141,(R Z3233 u59 59),Z141,Z141⟩,⟨Z992,Z3897,Z992,Z992⟩,Z1558,(R Z2482 u108 108)⟩,⟨⟨Z442,Z3339,Z442,Z442⟩,⟨(R u71 Z1152 71),Z3966,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1707,Z2655⟩,⟨⟨(R u70 Z670 70),Z3548,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4033,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2782⟩,⟨⟨Z849,Z3739,Z849,Z849⟩,⟨(R Z1475 u89 89),(R Z4102 u106 106),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u44 (R Z2245 u43 43) 44),Z2898⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3268,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z3914,Z1039,Z1039⟩,Z1579,Z2542⟩,⟨⟨Z528,Z3390,Z528,Z528⟩,⟨Z1202,Z3982,Z1202,Z1202⟩,Z1778,Z2683⟩,⟨⟨(R u7 Z706 7),Z3581,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1386,Z4050,Z1386,Z1386⟩,(R u7 Z1976 7),Z2802⟩,⟨⟨Z884,Z3789,Z884,Z884⟩,⟨Z1492,(R Z4120 u106 106),Z1492,Z1492⟩,Z2337,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3298,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1074 6),(R Z3932 u56 56),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1614,Z2586⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,⟨Z1269,Z4000,Z1269,Z1269⟩,Z1835,Z2700⟩,⟨⟨Z755,Z3617,Z755,Z755⟩,⟨Z1407,(R Z4068 u109 109),Z1407,Z1407⟩,(R Z2034 u56 56),Z2835⟩,⟨⟨Z924,Z3837,Z924,Z924⟩,⟨Z1516,Z4145,Z1516,Z1516⟩,Z2382,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3200,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z964,Z3879,Z964,Z964⟩,⟨Z1540,Z4165,Z1540,Z1540⟩,(R u44 Z2442 44)⟩,⟨⟨(R u1 Z376 1),Z3318,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1122 7),Z3952,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1638,Z2630⟩,⟨⟨(R u6 Z642 6),Z3510,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1327,Z4020,Z1327,Z1327⟩,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2753⟩,⟨⟨(R u1 Z804 1),Z3690,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1430,Z4089,Z1430,Z1430⟩,(R u107 Z2214 107),Z2886⟩⟩,⟨⟨⟨Z188,Z3245,Z188,Z188⟩,⟨Z1001,Z3902,Z1001,Z1001⟩,Z1564,(R Z2486 u108 108)⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3353,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,⟨Z1158,Z3970,Z1158,Z1158⟩,Z1731,Z2662⟩,⟨⟨(R u70 Z677 70),Z3560,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4037 u106 106),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2786⟩,⟨⟨Z860,Z3758,Z860,Z860⟩,⟨(R (R Z1479 u89 89) u125 125),Z4107,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2297 u41 41),Z2902⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3276,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,(R Z3918 u106 106),Z1048,Z1048⟩,Z1584,Z2551⟩,⟨⟨(R u44 Z540 44),Z3413,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1212,Z3986,Z1212,Z1212⟩,Z1799,Z2687⟩,⟨⟨(R u71 Z721 71),Z3593,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1390,Z4055,Z1390,Z1390⟩,(R u71 Z1988 71),Z2806⟩,⟨⟨Z894,Z3805,Z894,Z894⟩,⟨Z1497,(R Z4133 u109 109),Z1497,Z1497⟩,Z2342,(R u44 Z3071 44)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3302,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),Z3936,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1619,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z578 u108 108),Z3458,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1277,Z4004,Z1277,Z1277⟩,(R Z1847 u108 108),Z2706⟩,⟨⟨Z768,Z3627,Z768,Z768⟩,⟨Z1411,Z4072,Z1411,Z1411⟩,Z2043,Z2839⟩,⟨⟨Z929,Z3854,Z929,Z929⟩,⟨Z1520,(R Z4149 u56 56),Z1520,Z1520⟩,Z2390,(R u57 Z3122 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3172,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z939,Z3862,Z939,Z939⟩,⟨Z1528,(R Z4154 u56 56),Z1528,Z1528⟩,(R u107 Z2413 107)⟩,⟨⟨Z315,Z3307,Z315,Z315⟩,⟨(R u70 Z1097 70),Z3941,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1624,Z2601⟩,⟨⟨Z599,Z3483,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4009,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1852,Z2721⟩,⟨⟨Z777,Z3641,Z777,Z777⟩,⟨Z1416,Z4077,Z1416,Z1416⟩,Z2054,Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z976,Z3884,Z976,Z976⟩,Z1546,Z2465⟩,⟨⟨Z424,Z3325,Z424,Z424⟩,⟨(R u7 Z1130 7),(R Z3957 u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u1 Z1659 1),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3521,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1345 u59 59),Z4026,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1915 6),Z2762⟩,⟨⟨Z814,Z3713,Z814,Z814⟩,⟨Z1442,Z4095,Z1442,Z1442⟩,(R u44 Z2237 44),Z2891⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3259 u123 123) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z3907,Z1019,Z1019⟩,Z1570,(R u57 Z2497 57)⟩,⟨⟨(R Z499 u43 43),Z3378,(R Z499 u43 43),(R Z499 u43 43)⟩,⟨(R Z1186 u56 56),Z3975,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1746,Z2676⟩,⟨⟨(R u7 Z694 7),Z3569,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1379,Z4043,Z1379,Z1379⟩,Z1958,Z2792⟩,⟨⟨Z872,Z3778,Z872,Z872⟩,⟨Z1484,Z4112,Z1484,Z1484⟩,Z2330,Z2908⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3291,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z3925,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1596,(R Z2562 u58 58)⟩,⟨⟨Z555,Z3425,Z555,Z555⟩,⟨(R u57 Z1226 57),Z3991,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u44 Z1816 44),Z2692⟩,⟨⟨(R u71 Z730 71),Z3602,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1395,Z4060,Z1395,Z1395⟩,(R u71 Z1999 71),Z2821⟩,⟨⟨Z902,Z3817,Z902,Z902⟩,⟨Z1508,(R Z4138 u109 109),Z1508,Z1508⟩,Z2351,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z3179 u58 58),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z948,Z3868,Z948,Z948⟩,⟨Z1532,(R Z4158 u56 56),Z1532,Z1532⟩,Z2418⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3311,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1103 70),Z3945,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1629,(R Z2615 u59 59)⟩,⟨⟨Z609,Z3491,Z609,Z609⟩,⟨Z1312,Z4013,Z1312,Z1312⟩,Z1864,Z2730⟩,⟨⟨Z786,Z3652,Z786,Z786⟩,⟨Z1420,Z4082,Z1420,Z1420⟩,(R u44 Z2128 44),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3221,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z3888,Z982,Z982⟩,Z1552,Z2475⟩,⟨⟨Z434,Z3333,Z434,Z434⟩,⟨(R u71 Z1146 71),Z3963,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1696,Z2649⟩,⟨⟨(R u70 Z664 70),Z3545,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1353,Z4030,Z1353,Z1353⟩,(R u6 Z1925 6),(R Z2777 u56 56)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3733,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1454,Z4099,Z1454,Z1454⟩,(R u44 Z2241 44),Z2895⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3264,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z3911,Z1034,Z1034⟩,Z1575,(R u57 Z2505 57)⟩,⟨⟨(R u107 Z519 107),Z3385,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1196,Z3979,Z1196,Z1196⟩,(R Z1768 u43 43),Z2680⟩,⟨⟨(R u7 Z701 7),Z3575,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1383,Z4047,Z1383,Z1383⟩,(R u7 Z1971 7),Z2797⟩,⟨⟨Z878,Z3784,Z878,Z878⟩,⟨Z1488,(R Z4117 u106 106),Z1488,Z1488⟩,Z2334,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3295,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z3929,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1611,(R Z2567 u58 58)⟩,⟨⟨Z561,Z3441,Z561,Z561⟩,⟨(R u57 Z1234 57),(R Z3997 u109 109),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1829,Z2697⟩,⟨⟨Z745,Z3614,Z745,Z745⟩,⟨Z1404,Z4064,Z1404,Z1404⟩,(R u71 Z2004 71),(R Z2830 u56 56)⟩,⟨⟨Z916,Z3830,Z916,Z916⟩,⟨Z1512,Z4142,Z1512,Z1512⟩,(R (R Z2377 u106 106) u109 109),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3184 u58 58),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z3876,Z952,Z952⟩,⟨Z1537,(R Z4162 u56 56),Z1537,Z1537⟩,Z2435⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3315,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1116 7),Z3949,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1635,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z635 6),Z3505,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4017,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1875 u5 5),(R Z2750 u125 125)⟩,⟨⟨(R u1 Z795 1),Z3675,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1426,(R Z4086 u56 56),Z1426,Z1426⟩,(R u107 (R u105 Z2207 105) 107),Z2856⟩⟩,⟨⟨⟨Z161,(R Z3234 u59 59),Z161,Z161⟩,⟨Z998,Z3898,Z998,Z998⟩,Z1561,(R Z2483 u108 108)⟩,⟨⟨Z443,Z3341,Z443,Z443⟩,⟨(R u71 Z1153 71),Z3967,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1710,Z2656⟩,⟨⟨(R u70 Z673 70),Z3550,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4034,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2783⟩,⟨⟨Z854,Z3746,Z854,Z854⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4104 u109 109),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u44 (R Z2248 u43 43) 44),Z2899⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3270,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,Z3915,Z1041,Z1041⟩,Z1581,Z2545⟩,⟨⟨Z529,Z3408,Z529,Z529⟩,⟨Z1204,Z3983,Z1204,Z1204⟩,(R u107 Z1780 107),Z2684⟩,⟨⟨(R u71 Z714 71),Z3582,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1387,Z4051,Z1387,Z1387⟩,(R u7 Z1977 7),Z2803⟩,⟨⟨Z886,Z3792,Z886,Z886⟩,⟨Z1493,(R Z4121 u106 106),Z1493,Z1493⟩,Z2339,Z3052⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3299,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z3933,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1615,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z575 u108 108),Z3452,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1272,Z4001,Z1272,Z1272⟩,Z1837,Z2701⟩,⟨⟨Z758,Z3619,Z758,Z758⟩,⟨Z1408,Z4069,Z1408,Z1408⟩,Z2038,Z2836⟩,⟨⟨Z925,Z3839,Z925,Z925⟩,⟨Z1517,Z4146,Z1517,Z1517⟩,Z2384,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3204,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z3880,Z972,Z972⟩,⟨Z1541,Z4166,Z1541,Z1541⟩,(R u44 Z2448 44)⟩,⟨⟨(R u1 Z379 1),Z3319,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z3953,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1639,Z2639⟩,⟨⟨(R u6 Z644 6),Z3512,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1333,(R Z4021 u106 106),Z1333,Z1333⟩,Z1905,Z2758⟩,⟨⟨(R u1 Z806 1),Z3707,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1431,Z4090,Z1431,Z1431⟩,(R (R (R u107 Z2221 107) u108 108) u123 123),Z2887⟩⟩,⟨⟨⟨Z189,Z3246,Z189,Z189⟩,⟨Z1002,Z3903,Z1002,Z1002⟩,Z1565,(R Z2487 u108 108)⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,⟨Z1163,(R Z3971 u56 56),Z1163,Z1163⟩,(R (R Z1741 u97 97) u106 106),Z2663⟩,⟨⟨(R u70 Z679 70),Z3563,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1375,(R Z4039 u109 109),Z1375,Z1375⟩,(R u70 Z1947 70),Z2787⟩,⟨⟨Z863,Z3762,Z863,Z863⟩,⟨(R (R Z1480 u89 89) u125 125),Z4108,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2299 u41 41),Z2903⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3277,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),(R Z3921 u109 109),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1585,Z2553⟩,⟨⟨(R u44 Z543 44),Z3415,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1213,Z3987,Z1213,Z1213⟩,(R u44 Z1801 44),Z2688⟩,⟨⟨(R u71 Z723 71),Z3595,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1391,Z4056,Z1391,Z1391⟩,(R u71 Z1991 71),Z2817⟩,⟨⟨Z896,Z3806,Z896,Z896⟩,⟨Z1499,(R Z4134 u109 109),Z1499,Z1499⟩,Z2343,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3303,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z3937,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1620,(R Z2593 u122 122)⟩,⟨⟨(R Z579 u108 108),Z3469,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1280,Z4005,Z1280,Z1280⟩,Z1848,Z2707⟩,⟨⟨Z769,Z3629,Z769,Z769⟩,⟨Z1412,(R Z4073 u56 56),Z1412,Z1412⟩,Z2045,Z2840⟩,⟨⟨Z931,Z3858,Z931,Z931⟩,⟨Z1522,Z4150,Z1522,Z1522⟩,Z2392,(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3173,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z942,Z3863,Z942,Z942⟩,⟨Z1529,Z4155,Z1529,Z1529⟩,(R u107 Z2414 107)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3308,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1099 70),Z3942,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1625,Z2607⟩,⟨⟨(R Z601 u5 5),Z3486,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z4010,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1854,Z2722⟩,⟨⟨Z778,Z3644,Z778,Z778⟩,⟨Z1417,Z4078,Z1417,Z1417⟩,Z2059,Z2846⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z977,Z3885,Z977,Z977⟩,Z1547,Z2469⟩,⟨⟨Z425,Z3327,Z425,Z425⟩,⟨(R u71 Z1139 71),(R Z3958 u106 106),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1661 u41 41),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3522,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1346 u59 59),Z4027,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1921 6),Z2770⟩,⟨⟨(R u65 Z821 65),Z3725,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1450,Z4096,Z1450,Z1450⟩,(R u44 Z2238 44),Z2892⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3260 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z3908,Z1022,Z1022⟩,Z1571,(R u57 Z2499 57)⟩,⟨⟨Z506,Z3380,Z506,Z506⟩,⟨(R Z1187 u56 56),Z3976,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1749,Z2677⟩,⟨⟨(R u7 Z695 7),Z3570,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1380,(R Z4044 u56 56),Z1380,Z1380⟩,(R u7 Z1962 7),Z2793⟩,⟨⟨Z873,Z3780,Z873,Z873⟩,⟨Z1485,(R (R Z4114 u106 106) u109 109),Z1485,Z1485⟩,Z2331,Z2909⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3292,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),Z3926,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1608,(R Z2563 u58 58)⟩,⟨⟨Z556,Z3427,Z556,Z556⟩,⟨(R u57 Z1229 57),Z3992,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1822,Z2693⟩,⟨⟨(R u71 Z732 71),Z3606,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1400,Z4061,Z1400,Z1400⟩,(R u71 Z2000 71),Z2823⟩,⟨⟨Z905,Z3823,Z905,Z905⟩,⟨Z1509,(R Z4139 u109 109),Z1509,Z1509⟩,Z2369,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3180 u58 58),Z35,Z35⟩,⟨Z949,Z3873,Z949,Z949⟩,⟨Z1533,Z4159,Z1533,Z1533⟩,(R u107 Z2425 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3312,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1105,Z3946,Z1105,Z1105⟩,Z1630,(R Z2616 u59 59)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3498,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4014,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1866,Z2736⟩,⟨⟨Z787,Z3661,Z787,Z787⟩,⟨Z1421,Z4083,Z1421,Z1421⟩,(R u44 Z2130 44),Z2853⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3231,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z987,Z3895,Z987,Z987⟩,Z1553,Z2476⟩,⟨⟨Z437,Z3335,Z437,Z437⟩,⟨(R u71 Z1148 71),Z3964,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1701,Z2650⟩,⟨⟨(R u70 Z667 70),Z3546,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1354,Z4031,Z1354,Z1354⟩,Z1926,Z2780⟩,⟨⟨Z845,Z3735,Z845,Z845⟩,⟨Z1456,Z4100,Z1456,Z1456⟩,(R u44 Z2242 44),Z2896⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3265,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z3912,Z1035,Z1035⟩,Z1576,(R u57 Z2506 57)⟩,⟨⟨(R Z521 u73 73),Z3386,(R Z521 u73 73),(R Z521 u73 73)⟩,⟨Z1198,Z3980,Z1198,Z1198⟩,(R Z1771 u43 43),Z2681⟩,⟨⟨(R u7 Z703 7),Z3577,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1384,Z4048,Z1384,Z1384⟩,(R u7 Z1973 7),Z2800⟩,⟨⟨Z880,Z3786,Z880,Z880⟩,⟨Z1490,(R Z4118 u106 106),Z1490,Z1490⟩,Z2335,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3296,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1071 6),Z3930,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1612,Z2580⟩,⟨⟨Z564,Z3443,Z564,Z564⟩,⟨(R u57 Z1235 57),(R Z3998 u109 109),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1831,Z2698⟩,⟨⟨Z749,Z3615,Z749,Z749⟩,⟨Z1405,Z4065,Z1405,Z1405⟩,Z2005,Z2833⟩,⟨⟨Z919,Z3833,Z919,Z919⟩,⟨Z1513,(R Z4143 u56 56),Z1513,Z1513⟩,(R (R Z2378 u106 106) u109 109),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3198,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z955,Z3877,Z955,Z955⟩,⟨Z1538,(R Z4163 u56 56),Z1538,Z1538⟩,(R u44 Z2436 44)⟩,⟨⟨(R u1 Z370 1),Z3316,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z3950,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1636,Z2626⟩,⟨⟨(R u6 Z638 6),Z3508,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4018,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1881,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3680,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1427,Z4087,Z1427,Z1427⟩,(R u107 (R u105 Z2209 105) 107),Z2857⟩⟩,⟨⟨⟨Z163,(R Z3236 u59 59),Z163,Z163⟩,⟨Z999,Z3900,Z999,Z999⟩,Z1562,(R Z2484 u108 108)⟩,⟨⟨Z459,Z3351,Z459,Z459⟩,⟨(R u71 Z1155 71),Z3968,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1715,Z2657⟩,⟨⟨(R u70 Z674 70),Z3557,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4035,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2784⟩,⟨⟨Z856,Z3756,Z856,Z856⟩,⟨(R (R Z1477 u89 89) u125 125),Z4105,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2278,Z2900⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3271,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z3916,Z1043,Z1043⟩,Z1582,Z2547⟩,⟨⟨(R u44 Z531 44),Z3410,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1207,Z3984,Z1207,Z1207⟩,(R u107 Z1789 107),Z2685⟩,⟨⟨(R u71 Z717 71),Z3589,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1388,(R Z4052 u106 106),Z1388,Z1388⟩,(R u7 Z1978 7),Z2804⟩,⟨⟨Z889,Z3801,Z889,Z889⟩,⟨Z1494,(R Z4122 u106 106),Z1494,Z1494⟩,Z2340,(R u44 Z3069 44)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3300,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z3934,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1616,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z576 u108 108),Z3454,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1274,Z4002,Z1274,Z1274⟩,Z1838,Z2703⟩,⟨⟨Z760,Z3620,Z760,Z760⟩,⟨Z1409,Z4070,Z1409,Z1409⟩,Z2040,Z2837⟩,⟨⟨Z926,Z3840,Z926,Z926⟩,⟨Z1518,Z4147,Z1518,Z1518⟩,Z2385,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3205 u122 122) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z3881,Z973,Z973⟩,⟨Z1543,Z4167,Z1543,Z1543⟩,Z2459⟩,⟨⟨(R u1 Z385 1),Z3320,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1126 7),Z3954,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u1 Z1644 1),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u6 Z647 6),Z3515,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1336,(R Z4023 u109 109),Z1336,Z1336⟩,(R u6 Z1909 6),Z2759⟩,⟨⟨(R u1 Z808 1),Z3708,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1434,(R Z4091 u106 106),Z1434,Z1434⟩,(R u44 Z2234 44),Z2888⟩⟩,⟨⟨⟨Z190,Z3247,Z190,Z190⟩,⟨Z1003,Z3904,Z1003,Z1003⟩,Z1566,(R u57 Z2490 57)⟩,⟨⟨Z477,Z3373,Z477,Z477⟩,⟨Z1164,(R Z3972 u56 56),Z1164,Z1164⟩,(R (R Z1743 u97 97) u106 106),Z2667⟩,⟨⟨Z686,Z3564,Z686,Z686⟩,⟨Z1376,Z4040,Z1376,Z1376⟩,(R u70 Z1949 70),Z2788⟩,⟨⟨Z866,Z3763,Z866,Z866⟩,⟨Z1481,(R Z4109 u56 56),Z1481,Z1481⟩,(R Z2301 u41 41),Z2904⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3280,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),(R Z3922 u109 109),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1586,Z2554⟩,⟨⟨(R u44 Z545 44),Z3417,(R u44 Z545 44),(R u44 Z545 44)⟩,⟨(R u57 Z1220 57),Z3988,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1803,Z2689⟩,⟨⟨(R u71 Z726 71),Z3596,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1392,Z4057,Z1392,Z1392⟩,(R u71 Z1993 71),Z2818⟩,⟨⟨Z897,Z3810,Z897,Z897⟩,⟨Z1500,(R Z4135 u109 109),Z1500,Z1500⟩,Z2345,Z3096⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3304,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),Z3938,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1621,Z2594⟩,⟨⟨Z580,Z3470,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4006,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1849 u108 108),Z2712⟩,⟨⟨Z771,Z3632,Z771,Z771⟩,⟨Z1413,Z4074,Z1413,Z1413⟩,Z2048,Z2841⟩,⟨⟨Z933,Z3859,Z933,Z933⟩,⟨Z1523,Z4151,Z1523,Z1523⟩,Z2396,(R u57 Z3124 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
