import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2457780 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303419363565) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 3244383) (lf 26940786663461) (lf 26940786663461)) (node (lf 96114251527134608588390430) (lf 15705260138) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 136904298930391)) (node (node (lf 3422724115) (lf 1711436585126035516) (lf 3422724115) (lf 3422724115)) (node (lf 11879686309) (lf 10201636888) (lf 11879686309) (lf 11879686309)) (lf 112713432342723) (lf 15101321435)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 93694038668630720082395158) (lf 15033171985) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 13758980291) (lf 128108608413863)) (node (node (lf 53330676293663) (lf 3424565) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178124558541550665754) (lf 126456051843126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 5839151123) (lf 1941613))) (node (node (node (lf 1089541) (lf 9445818464106941382832) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 3424615) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208975238779568176) (lf 16913301628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9150562459341049888920)) (node (node (lf 46731190542357) (lf 141304358756543) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 14362386518) (lf 7449600047) (lf 7449600047)) (lf 56629748359235) (lf 53332555800609)) (node (node (lf 1269787) (lf 3227925) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 14630977560) (lf 31339772813353) (lf 31339772813353)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 2617548835) (lf 3440955) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 136351925076026) (lf 33539064504365) (lf 33539064504365)) (lf 14832804037) (lf 139104127639757))) (node (node (node (lf 79791760533807327459983364) (lf 1876181) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 3457393) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 106115557171361) (lf 139654889193596) (lf 106115557171361) (lf 106115557171361)) (lf 53332555767837)) (node (node (lf 1237015) (lf 141304224686305) (lf 1237015) (lf 1237015)) (node (lf 105564995944616) (lf 16912523388) (lf 105564995944616) (lf 105564995944616)) (lf 44535120453701) (lf 9445746397716005191840)) (node (node (lf 2214830101) (lf 3277083) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023593) (lf 14631108648) (lf 66524816023593) (lf 66524816023593)) (lf 1712327) (lf 132506789388489)) (node (node (lf 95119098552483) (lf 3162439) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 117661166649416) (lf 139101174472891) (lf 139101174472891)) (lf 119311441649815) (lf 62129856929895))) (node (node (node (lf 1679517) (lf 16711884985) (lf 1679517) (lf 1679517)) (node (lf 128655344107691) (lf 3416479) (lf 128655344107691) (lf 128655344107691)) (lf 6644342851) (lf 123709890928845)) (node (node (lf 117657945956498) (lf 3219847) (lf 117657945956498) (lf 117657945956498)) (node (lf 31339638579221) (lf 15435874311) (lf 31339638579221) (lf 31339638579221)) (lf 110514274869385) (lf 130307497435301)) (node (node (lf 14832607389) (lf 3408169) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 123157382692916) (lf 136902151184565) (lf 136902151184565)) (lf 12396716465226405969936) (lf 61030211084387)) (node (node (lf 56628540153895) (lf 3277139) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244535) (lf 131955623329876) (lf 35738356244535) (lf 35738356244535)) (lf 66526426882073) (lf 17114718443)))) (node (node (node (node (lf 548871) (lf 141303419363537) (lf 548871) (lf 548871)) (node (lf 57728185999399) (lf 3375457) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551866551) (lf 17047437438) (lf 140200551866551) (lf 140200551866551)) (lf 136903762043033)) (node (node (lf 5570224147) (lf 16980484285) (lf 5570224147) (lf 5570224147)) (node (lf 15906218149) (lf 12080685108) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 17114603743)) (node (node (lf 119307817394327) (lf 3293453) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579666835849238) (lf 16107044881) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314784459) (lf 1071984270166769830)) (node (node (lf 87045020344130017658339344) (lf 3359031) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559979) (lf 138550679928886) (lf 105016045559979) (lf 105016045559979)) (lf 51132995624981) (lf 68726792478765))) (node (node (node (lf 565253) (lf 1007667) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 3178857) (lf 128105521160359) (lf 128105521160359)) (node (lf 11806208974138999439392) (lf 136354877866086) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 122610379350171)) (node (node (lf 83418980732527781374738436) (lf 1153061708313116862) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 62126769446959) (lf 15033475168) (lf 62126769446959) (lf 62126769446959)) (lf 12027736542807803314182) (lf 12986944728738332016672)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558553) (lf 128653061865496) (lf 35737953558553) (lf 35737953558553)) (lf 14027432139) (lf 13282196226605859799080)) (node (node (lf 3422871587) (lf 3277119) (lf 3422871587) (lf 3422871587)) (node (lf 68723570860061) (lf 116561118134336) (lf 68723570860061) (lf 68723570860061)) (lf 1761367) (lf 132507057823917))) (node (node (node (lf 109961364447364) (lf 2039929) (lf 109961364447364) (lf 109961364447364)) (node (lf 58827831877675) (lf 3359091) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728417) (lf 68725718556701)) (node (node (lf 47830836387863) (lf 141303956250817) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 10200743943) (lf 3691421747) (lf 3691421747)) (lf 48933703852103) (lf 7181492323)) (node (node (lf 6241361941) (lf 3244321) (lf 6241361941) (lf 6241361941)) (node (lf 106115288719541) (lf 128654135607336) (lf 106115288719541) (lf 106115288719541)) (lf 1827019) (lf 128108474212521)) (node (node (lf 99517413531813) (lf 3375433) (lf 99517413531813) (lf 99517413531813)) (node (lf 139100906021021) (lf 126457259802696) (lf 139100906021021) (lf 139100906021021)) (lf 999917878962077846) (lf 69826438324327))) (node (node (node (lf 385041) (lf 8523849851) (lf 385041) (lf 385041)) (node (lf 3020251173) (lf 3539325) (lf 3020251173) (lf 3020251173)) (lf 5570650179) (lf 139103322218653)) (node (node (lf 18143619768341) (lf 3293443) (lf 18143619768341) (lf 18143619768341)) (node (lf 31339638464533) (lf 16912449543) (lf 31339638464533) (lf 31339638464533)) (lf 128107668906181) (lf 61029942616163)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (node (lf 106115288604825) (lf 131953475846196) (lf 106115288604825) (lf 106115288604825)) (lf 16174948557) (lf 58830516477995)) (node (node (lf 88859811084653856798556166) (lf 3473749) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 14631485526) (lf 35738356211743) (lf 35738356211743)) (lf 66526426865737) (lf 62129856946281)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057660081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57728186064937) (lf 3490145) (lf 57728186064937) (lf 57728186064937)) (node (lf 139650796044470) (lf 131956428636256) (lf 139650796044470) (lf 139650796044470)) (lf 119311307448473)) (node (node (lf 10403094675) (lf 69826438225983) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 12483338298) (lf 3288719399) (lf 3288719399)) (lf 125908377247941) (lf 17114587351)) (node (node (lf 119307817394325) (lf 3244303) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 92369177608216) (lf 105015642742935) (lf 105015642742935)) (lf 129207314768067) (lf 66528037642343)) (node (node (lf 123705863938201) (lf 3506487) (lf 123705863938201) (lf 123705863938201)) (node (lf 104466222637226) (lf 116560715481146) (lf 104466222637226) (lf 104466222637226)) (lf 12544200349672429731908) (lf 13429788193594314162220))) (node (node (node (lf 1613957) (lf 1666398938913718322) (lf 1613957) (lf 1613957)) (node (lf 101716168319113) (lf 3441003) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197744829) (lf 136355146301546) (lf 141300197744829) (lf 141300197744829)) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 141304359002337) (lf 99516339626131) (lf 99516339626131)) (node (lf 91880723694654925561987088) (lf 15436128358) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14430052551) (lf 123709890961617)) (node (node (lf 102265051635858) (lf 3408153) (lf 102265051635858) (lf 102265051635858)) (node (lf 66524279136281) (lf 139648178307096) (lf 66524279136281) (lf 66524279136281)) (lf 14027432133) (lf 128108608659625)) (node (node (lf 11208532131) (lf 3408193) (lf 11208532131) (lf 11208532131)) (node (lf 68723839311917) (lf 15302393920) (lf 68723839311917) (lf 68723839311917)) (lf 52232641470535) (lf 139104127590573))) (node (node (node (lf 630801) (lf 8120893496) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 3506547) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 84022336846697872777953286) (lf 9482770506747171700928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 12482723847) (lf 3959873587) (lf 3959873587)) (lf 57730333745161) (lf 7181459491)) (node (node (lf 10537361557) (lf 3178789) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719529) (lf 139649252048936) (lf 106115288719529) (lf 106115288719529)) (lf 1958111) (lf 136904835670185)) (node (node (lf 8412490009117514285188) (lf 3162443) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472861) (lf 138551887888456) (lf 139101174472861) (lf 139101174472861)) (lf 48934106603593) (lf 132507192090855))) (node (node (node (lf 1215997190170869766) (lf 8523833403) (lf 1215997190170869766) (lf 1215997190170869766)) (node (lf 4094042157) (lf 3441023) (lf 4094042157) (lf 4094042157)) (lf 1613893) (lf 1826911)) (node (node (lf 48930482233367) (lf 3449251) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363464594523139899412) (lf 12080021521) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7969930299079227113608) (lf 61029808365639)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 9150449853405433594024) (lf 102266795671606) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085556937) (lf 109412288176133265261412394)) (node (node (lf 127004935774371) (lf 3408215) (lf 127004935774371) (lf 127004935774371)) (node (lf 34638576148527) (lf 128657222615126) (lf 34638576148527) (lf 34638576148527)) (lf 53332287234073) (lf 62129856913457)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014928) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 3228003) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356228129) (lf 15436906598) (lf 35738356228129) (lf 35738356228129)) (lf 136903761928345)) (node (node (lf 29138736029715) (lf 1720444884026638398) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 13422862408) (lf 4228243499) (lf 4228243499)) (lf 8412670172895966150788) (lf 53332690051105)) (node (node (lf 7969822190145161576596) (lf 3391763) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096552431766) (lf 105563317338136) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315497035) (lf 66527500754985)) (node (node (lf 123156108116120) (lf 3277113) (lf 123156108116120) (lf 123156108116120)) (node (lf 104466155389082) (lf 15302344762) (lf 104466155389082) (lf 104466155389082)) (lf 12544200349672429617172) (lf 132507057873069))) (node (node (node (lf 581639) (lf 2039989) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 3285391) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115691323553) (lf 138554572243056) (lf 106115691323553) (lf 106115691323553)) (lf 122060489179290)) (node (node (lf 6641530511650192507012) (lf 141304358969537) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751766697) (lf 16107217008) (lf 106114751766697) (lf 106114751766697)) (lf 15503777987) (lf 123709622460577)) (node (node (lf 2214830107) (lf 3522841) (lf 2214830107) (lf 2214830107)) (node (lf 31339638497305) (lf 105564391079976) (lf 31339638497305) (lf 31339638497305)) (lf 15906480325) (lf 136904835915977)) (node (node (lf 1351717) (lf 3178821) (lf 1351717) (lf 1351717)) (node (lf 95507501207548606221221916) (lf 136352327729216) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12617996333166656897046) (lf 9298240007368015970476))) (node (node (node (lf 9887797121271134814212) (lf 17249018073) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 3187075) (lf 129205167038635) (lf 129205167038635)) (lf 9445602263833815416992) (lf 139103053766869)) (node (node (lf 118207768879251) (lf 9482761497348356702400) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959840787) (lf 14362001415) (lf 3959840787) (lf 3959840787)) (lf 99135754527523827993837576) (lf 15638241477)) (node (node (lf 12684894365) (lf 3162407) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297257) (lf 109963242962996) (lf 136901614297257) (lf 136901614297257)) (lf 62127843418185) (lf 9150634525732254580904)) (node (node (lf 1368103) (lf 3178833) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401632412) (lf 123159530176596) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526963769431) (lf 16175194343))) (node (node (node (lf 663569) (lf 1711436586065690716) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 1089543) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 69825364418591)) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 13422362641) (lf 1499191) (lf 1499191)) (lf 8560262142083443753096) (lf 13208337187768711561254)) (node (node (lf 1318945) (lf 3326257) (lf 1318945) (lf 1318945)) (node (lf 34638710399019) (lf 117659958689846) (lf 34638710399019) (lf 34638710399019)) (lf 5839167571) (lf 130857723322538)) (node (node (lf 126455112851618) (lf 3539287) (lf 126455112851618) (lf 126455112851618)) (node (lf 69823216705567) (lf 139652339056726) (lf 69823216705567) (lf 69823216705567)) (lf 119311441764553) (lf 13577312605488510992432))))) (node (node (node (node (node (lf 548869) (lf 132507192107217) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 3277151) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 16107913328) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509721)) (node (node (lf 5570207763) (lf 17249050845) (lf 5570207763) (lf 5570207763)) (node (lf 12685025453) (lf 11274616837) (lf 12685025453) (lf 12685025453)) (lf 117111478853827) (lf 140202833862875)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835947558) (lf 1867793) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14698520779) (lf 131407143297191)) (node (node (lf 53328528777241) (lf 3473717) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550600218) (lf 128655075131446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12470386349580669698066) (lf 68727060930667))) (node (node (node (lf 73733) (lf 9445818463007429755056) (lf 73733) (lf 73733)) (node (lf 97318121824393) (lf 3457383) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806208975238779568160) (lf 17047519358) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9150593986187843141784)) (node (node (lf 46732801155093) (lf 140754603065566) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 1785861) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 12986944728738600517712)) (node (node (lf 1270031589472165906) (lf 3277077) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 31339772813337) (lf 123155503644696) (lf 31339772813337) (lf 31339772813337)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 2885984291) (lf 3522875) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504349) (lf 138550948364346) (lf 33539064504349) (lf 33539064504349)) (lf 121510330671253) (lf 139104127639725))) (node (node (node (lf 79791760605864921497911300) (lf 1876149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 3482023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 68725987057741)) (node (node (lf 30238247673875) (lf 141304224686273) (lf 30238247673875) (lf 30238247673875)) (node (lf 131953275011240) (lf 17046683653) (lf 131953275011240) (lf 131953275011240)) (lf 48933166964805) (lf 9445746397716005126304)) (node (node (lf 4093911069) (lf 3391773) (lf 4093911069) (lf 4093911069)) (node (lf 66524816023577) (lf 123156577386536) (lf 66524816023577) (lf 66524816023577)) (lf 1827025) (lf 132506789388457)) (node (node (lf 99517145063587) (lf 3211591) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 14631370824) (lf 103916399665325) (lf 103916399665325)) (lf 122060287959238) (lf 69826572574827))) (node (node (node (lf 1679533) (lf 141303956185305) (lf 1679533) (lf 1679533)) (node (lf 128655344099490) (lf 3441021) (lf 128655344099490) (lf 128655344099490)) (lf 5033746499) (lf 139103322218709)) (node (node (lf 117659959230615) (lf 3227907) (lf 117659959230615) (lf 117659959230615)) (node (lf 33538661834789) (lf 15704342535) (lf 33538661834789) (lf 33538661834789)) (lf 128107668906183) (lf 15369543845)) (node (node (lf 8117414157133615939732) (lf 3424553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101716973658265) (lf 15302295604) (lf 101716973658265) (lf 101716973658265)) (lf 12396716473473078755344) (lf 61030211084331)) (node (node (lf 56628540137507) (lf 3375445) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244527) (lf 136353669906516) (lf 35738356244527) (lf 35738356244527)) (lf 53332287332425) (lf 17114718439)))) (node (node (node (node (lf 286739) (lf 141303419347177) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 3408225) (lf 31339370061861) (lf 31339370061861)) (node (lf 105565935583414) (lf 15302656096) (lf 105565935583414) (lf 105565935583414)) (lf 123709622493385)) (node (node (lf 5570256915) (lf 1153060608667254972) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 12214255621) (lf 15906349229) (lf 15906349229)) (lf 117111747322053) (lf 14967070935)) (node (node (lf 101715094462601) (lf 3326221) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437260579116744491030) (lf 16643981329) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14698504387) (lf 127558852591782)) (node (node (lf 87046200935750735069642768) (lf 3408183) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105016045559963) (lf 139650191573046) (lf 105016045559963) (lf 105016045559963)) (lf 51133264076869) (lf 68727060930637))) (node (node (node (lf 1122437) (lf 811091) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 3228009) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691421881) (lf 138553901154406) (lf 106115691421881) (lf 106115691421881)) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 140203706269886) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695672361) (lf 1867781) (lf 62125695672361) (lf 62125695672361)) (lf 13490512067) (lf 12986944727638820388896)) (node (node (lf 120407060603027) (lf 3277079) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023607) (lf 131951596797976) (lf 66524816023607) (lf 66524816023607)) (lf 13758980293) (lf 132506789404901)) (node (node (lf 6644097059) (lf 3309887) (lf 6644097059) (lf 6644097059)) (node (lf 35738221977645) (lf 117660629778496) (lf 35738221977645) (lf 35738221977645)) (lf 48934106587207) (lf 139104396091597))) (node (node (node (lf 109962438189188) (lf 66527500640313) (lf 109962438189188) (lf 109962438189188)) (node (lf 32438747488291) (lf 3391859) (lf 32438747488291) (lf 32438747488291)) (lf 141300197695649) (lf 12839366271999003951132)) (node (node (lf 47832447000599) (lf 141303956119745) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 11274616839) (lf 3959857203) (lf 3959857203)) (lf 57729796874311) (lf 6913024067)) (node (node (lf 6241624093) (lf 3277089) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974313) (lf 131952670539816) (lf 101717107974313) (lf 101717107974313)) (lf 1958091) (lf 136905372803273)) (node (node (lf 125905692598437) (lf 3424585) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115557138605) (lf 128656283091016) (lf 106115557138605) (lf 106115557138605)) (lf 122060220711062) (lf 61030076833839))) (node (node (node (lf 253959) (lf 8389615723) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 3359103) (lf 4094009387) (lf 4094009387)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 31337759301653) (lf 3326211) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464596172608782372) (lf 17046683655) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128106595131529) (lf 57731273482311)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184553) (lf 136351522422836) (lf 136902151184553) (lf 136902151184553)) (lf 15101206729) (lf 109412288176133265261609034)) (node (node (lf 88859811120685952419553286) (lf 3490133) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823350956087) (lf 123159664394326) (lf 69823350956087) (lf 69823350956087)) (lf 48933972287513) (lf 62129856946257)))) (node (node (node (node (lf 1204357) (lf 141303419314385) (lf 1204357) (lf 1204357)) (node (lf 89462576903014139050622984) (lf 3514795) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1581121) (lf 136354475212896) (lf 1581121) (lf 1581121)) (lf 136904298930377)) (node (node (lf 10403111059) (lf 1720444884832075870) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 12885426181) (lf 4228259887) (lf 4228259887)) (lf 7822338331541218279556) (lf 1843297)) (node (node (lf 101715631349897) (lf 3260687) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465954168998) (lf 98966247473176) (lf 104465954168998) (lf 104465954168998)) (lf 1679437) (lf 62129454243913)) (node (node (lf 123708011454621) (lf 3522871) (lf 123708011454621) (lf 123708011454621)) (node (lf 104466222637210) (lf 117660227125306) (lf 104466222637210) (lf 104466222637210)) (lf 12544200349672429731860) (lf 132507057873125))) (node (node (node (lf 73735) (lf 2072825) (lf 73735) (lf 73735)) (node (lf 128105521160357) (lf 3457387) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115691389105) (lf 138554169589866) (lf 106115691389105) (lf 106115691389105)) (lf 122060556427418)) (node (node (lf 99516339658901) (lf 141304359002305) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 15704342533) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15503794375) (lf 141302345474265)) (node (node (lf 119857237680274) (lf 3424537) (lf 119857237680274) (lf 119857237680274)) (node (lf 35737953542185) (lf 98967321215016) (lf 35737953542185) (lf 35737953542185)) (lf 14832771277) (lf 136905372803303)) (node (node (lf 11476967587) (lf 3440961) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311901) (lf 126456722931776) (lf 68723839311901) (lf 68723839311901)) (lf 52232641470487) (lf 9298240007368016167116))) (node (node (node (lf 368669) (lf 66527433523256) (lf 368669) (lf 368669)) (node (lf 10994520702001000833058) (lf 3539315) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 139103322218715)) (node (node (lf 84023517438318590189256710) (lf 9482770506747171569856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3691405347) (lf 12885426183) (lf 3691405347) (lf 3691405347)) (lf 99135754527527676485877828) (lf 13060772241828601151522)) (node (node (lf 12684861595) (lf 3195173) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719513) (lf 100067638165556) (lf 106115288719513) (lf 106115288719513)) (lf 1071978771065159878) (lf 9150666052579048063176)) (node (node (lf 8412526037914533249156) (lf 3195211) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7084401006900703232156) (lf 139651399532616) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882133) (lf 140203907735787))) (node (node (node (lf 139273) (lf 8255266875) (lf 139273) (lf 139273)) (node (lf 7315267629) (lf 3473791) (lf 7315267629) (lf 7315267629)) (lf 42336097181763) (lf 69825498701911)) (node (node (lf 31338296188949) (lf 3482023) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363464596172608667668) (lf 12214255633) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560226109437932765320) (lf 61029808365607)) (node (node (lf 4228112407) (lf 3178801) (lf 4228112407) (lf 4228112407)) (node (lf 9150418326558640242840) (lf 105565330604086) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132505178579145) (lf 109412288176132714901618730)) (node (node (lf 127005875314855) (lf 3424599) (lf 127005875314855) (lf 127005875314855)) (node (lf 34638576148511) (lf 131955757547606) (lf 34638576148511) (lf 34638576148511)) (lf 66526963769369) (lf 62129722695761)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014896) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 3309923) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 35738222010417) (lf 15705342058) (lf 35738222010417) (lf 35738222010417)) (lf 9150593986187843240136)) (node (node (lf 29139004465171) (lf 14093884496544365527102) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468971) (lf 14227767301) (lf 7449468971) (lf 7449468971)) (lf 8412670172896167501956) (lf 53332690018385)) (node (node (lf 7969822186296669536392) (lf 3522835) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465886920854) (lf 109961363914776) (lf 104465886920854) (lf 104465886920854)) (lf 5436448837) (lf 57731273269289)) (node (node (lf 123158188531868) (lf 3309881) (lf 123158188531868) (lf 123158188531868)) (node (lf 1548349) (lf 126456320278586) (lf 1548349) (lf 1548349)) (lf 121510599237829) (lf 139104127639781))) (node (node (node (lf 1122313) (lf 2072805) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 3375473) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 141300197744817) (lf 139654083887216) (lf 141300197744817) (lf 141300197744817)) (lf 1810525)) (node (node (lf 7822122132367603810436) (lf 141304358904033) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030833321) (lf 16643981317) (lf 132503030833321) (lf 132503030833321)) (lf 127008023044291) (lf 141302345441441)) (node (node (lf 1946378261) (lf 3162395) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119913) (lf 109962437656616) (lf 66524279119913) (lf 66524279119913)) (lf 15906611405) (lf 136904835915945)) (node (node (lf 29139809902627) (lf 3195205) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187765) (lf 138551351017536) (lf 106115557187765) (lf 106115557187765)) (lf 12617969311018801217558) (lf 9298226494919463764140))) (node (node (node (lf 1286277) (lf 17249018041) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 3219847) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 121510733455517)) (node (node (lf 118209782161559) (lf 3162371) (lf 118209782161559) (lf 118209782161559)) (node (lf 92484965266054652776169490) (lf 1785863) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 99135754527527676485877768) (lf 15638241445)) (node (node (lf 14832378013) (lf 3211559) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297241) (lf 116560312827956) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192781) (lf 9150666052579047833768)) (node (node (lf 56627600613411) (lf 3211601) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298010295745849426076) (lf 15302557780) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287348761) (lf 17114734831))) (node (node (node (lf 1204243) (lf 1711436586065690684) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 139269) (lf 11611234469) (lf 11611234469)) (lf 11953832472922519257092) (lf 1576312652513853470)) (node (node (lf 84628054252196339615170568) (lf 3211529) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 14227767313) (lf 34638441930791) (lf 34638441930791)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 53328528793629) (lf 3162419) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064487979) (lf 14631223350) (lf 33539064487979) (lf 33539064487979)) (lf 5704933443) (lf 1071986469458493610)) (node (node (lf 126456052383911) (lf 3277149) (lf 126456052383911) (lf 126456052383911)) (node (lf 69823216672815) (lf 15034171488) (lf 69823216672815) (lf 69823216672815)) (lf 136903762043093) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 155655) (lf 141303419363561) (lf 155655) (lf 155655)) (node (lf 31339370061863) (lf 3318163) (lf 31339370061863) (lf 31339370061863)) (node (lf 140200686117051) (lf 16644784248) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043081)) (node (node (lf 1812127763) (lf 141304224653533) (lf 1812127763) (lf 1812127763)) (node (lf 15906250925) (lf 11275378728) (lf 15906250925) (lf 15906250925)) (lf 125907571876035) (lf 15101321431)) (node (node (lf 88520954929289) (lf 3244301) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437260579666835947542) (lf 15435874321) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15772262603) (lf 130857454854342)) (node (node (lf 53330676293661) (lf 3506485) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178115550791936065562) (lf 131953610063926) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1744981) (lf 62129722712141))) (node (node (node (lf 172037) (lf 1007715) (lf 172037) (lf 172037)) (node (lf 128104984289447) (lf 3506535) (lf 128104984289447) (lf 128104984289447)) (node (lf 11806208975238779502624) (lf 128658296356966) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 9150593986187708924056)) (node (node (lf 46732801187861) (lf 140754603065534) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416622121) (lf 1785989) (lf 35737416622121) (lf 35737416622121)) (lf 56630687883331) (lf 12986944728738600517664)) (node (node (lf 1270046982769180699) (lf 3162391) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 66524279136309) (lf 15302066200) (lf 66524279136309) (lf 66524279136309)) (lf 7315628109) (lf 13282160193960348811304)) (node (node (lf 6644080675) (lf 3277117) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860085) (lf 139650460008506) (lf 68723570860085) (lf 68723570860085)) (lf 14295802005) (lf 139104396091621))) (node (node (node (lf 110512261243017) (lf 1745077) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 3506545) (lf 1400875) (lf 1400875)) (lf 106115557105825) (lf 68725987057693)) (node (node (lf 47830433718291) (lf 141304224555201) (lf 47830433718291) (lf 47830433718291)) (node (lf 131954281685164) (lf 17046741118) (lf 131954281685164) (lf 131954281685164)) (lf 57729259987013) (lf 9445746397715736690848)) (node (node (lf 6241394717) (lf 3178785) (lf 6241394717) (lf 6241394717)) (node (lf 66524279021593) (lf 15302197288) (lf 66524279021593) (lf 66524279021593)) (lf 1958097) (lf 136904835899593)) (node (node (lf 125905424130211) (lf 3227975) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665309) (lf 123158724870216) (lf 103916399665309) (lf 103916399665309)) (lf 122060287959190) (lf 69826572574823))) (node (node (node (lf 112161730035844) (lf 141303956185273) (lf 112161730035844) (lf 112161730035844)) (node (lf 1417261) (lf 3473789) (lf 1417261) (lf 1417261)) (lf 5570617411) (lf 123709890928797)) (node (node (lf 117659959222418) (lf 3260675) (lf 117659959222418) (lf 117659959222418)) (node (lf 33538930286629) (lf 16107044871) (lf 33538930286629) (lf 33538930286629)) (lf 128107132035269) (lf 1062977070777794724)) (node (node (lf 2214846491) (lf 3457321) (lf 2214846491) (lf 2214846491)) (node (lf 136901614280873) (lf 126455917625396) (lf 136901614280873) (lf 136901614280873)) (lf 14027432137) (lf 59930565173291)) (node (node (lf 56628540203047) (lf 3391829) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356244511) (lf 138552693194836) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769429) (lf 1144046262788374758)))) (node (node (node (node (lf 548883) (lf 141303419347153) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 3440993) (lf 57727649128485) (lf 57727649128485)) (node (lf 139650863194298) (lf 126458870415456) (lf 139650863194298) (lf 139650863194298)) (lf 136904298930389)) (node (node (lf 82814444134824463330082835) (lf 2089087) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8707709976289488486564) (lf 12214902838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840344261) (lf 140202699612375)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015777091751) (lf 16912449553) (lf 105015777091751) (lf 105015777091751)) (lf 15772246211) (lf 130857387475110)) (node (node (lf 87046201075363972919820304) (lf 3424567) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103916399583387) (lf 105565599039546) (lf 103916399583387) (lf 103916399583387)) (lf 51133264076821) (lf 68727060930605))) (node (node (node (lf 1220741) (lf 811059) (lf 1220741) (lf 1220741)) (node (lf 101716705222821) (lf 3359083) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691421873) (lf 139653412798566) (lf 106115691421873) (lf 106115691421873)) (lf 122610245001371)) (node (node (lf 99516071190675) (lf 141304359002361) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 1867909) (lf 62126769446957) (lf 62126769446957)) (lf 118210990497987) (lf 141302345490649)) (node (node (lf 120409073885339) (lf 3293463) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772715033) (lf 136349643374616) (lf 31339772715033) (lf 31339772715033)) (lf 14832738507) (lf 136904835916005)) (node (node (lf 6644129827) (lf 3350935) (lf 6644129827) (lf 6644129827)) (node (lf 35738221977629) (lf 14631305280) (lf 35738221977629) (lf 35738221977629)) (lf 52232775721031) (lf 139104396091565))) (node (node (node (lf 237585) (lf 8121024600) (lf 237585) (lf 237585)) (node (lf 58827026554915) (lf 3424627) (lf 58827026554915) (lf 58827026554915)) (lf 141300197630113) (lf 12839492374438441746460)) (node (node (lf 47832446984211) (lf 141303419248833) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187619) (lf 12080021511) (lf 3557187619) (lf 3557187619)) (lf 57730333745223) (lf 6913024035)) (node (node (lf 85837127663781805736280084) (lf 3359011) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107974297) (lf 136350717116456) (lf 101717107974297) (lf 101717107974297)) (lf 1827015) (lf 136905372803241)) (node (node (lf 125906229469349) (lf 3457353) (lf 125906229469349) (lf 125906229469349)) (node (lf 106115557138589) (lf 131954818023496) (lf 106115557138589) (lf 106115557138589)) (lf 1777753) (lf 69826438324271))) (node (node (node (lf 385031) (lf 8389615675) (lf 385031) (lf 385031)) (node (lf 7315234859) (lf 3383707) (lf 7315234859) (lf 7315234859)) (lf 13624713411) (lf 9298154428528259072156)) (node (node (lf 48929945346069) (lf 3350935) (lf 48929945346069) (lf 48929945346069)) (node (lf 11363464596172608782356) (lf 10200743953) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107668971721) (lf 61029942616135)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184537) (lf 138550545711156) (lf 136902151184537) (lf 136902151184537)) (lf 16174948553) (lf 109412288176133265261609002)) (node (node (lf 88859811120685952352403462) (lf 3539285) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956079) (lf 15302574166) (lf 69823350956079) (lf 69823350956079)) (lf 66526426865689) (lf 62129856946225)))) (node (node (node (node (lf 1335429) (lf 141303419314353) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 3162467) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738356260921) (lf 138553498501216) (lf 35738356260921) (lf 35738356260921)) (lf 123709622395033)) (node (node (lf 84672462880915) (lf 1720444884832075838) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449485359) (lf 12885991488) (lf 7449485359) (lf 7449485359)) (lf 8412634141899923931268) (lf 53332690051161)) (node (node (lf 6789122479188201341064) (lf 3293455) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954168982) (lf 100065759117336) (lf 104465954168982) (lf 104465954168982)) (lf 5167996997) (lf 62129454243881)) (node (node (lf 123708011454617) (lf 3211577) (lf 123708011454617) (lf 123708011454617)) (node (lf 855787295844155546) (lf 14631256122) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544182333624451366932) (lf 139104396091627))) (node (node (node (lf 188423) (lf 2040037) (lf 188423) (lf 188423)) (node (lf 128105521225897) (lf 3309933) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115691389089) (lf 139653681234026) (lf 106115691389089) (lf 106115691389089)) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 141304358969585) (lf 117108525703317) (lf 117108525703317)) (node (lf 91882494649641645491191824) (lf 15704563818) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023060679) (lf 123709890961569)) (node (node (lf 119859250954395) (lf 3473689) (lf 119859250954395) (lf 119859250954395)) (node (lf 35737953542169) (lf 100066832859176) (lf 35737953542169) (lf 35737953542169)) (lf 15906513101) (lf 132506789404873)) (node (node (lf 11476983971) (lf 3522881) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 128655746220096) (lf 68723570810925) (lf 68723570810925)) (lf 52232641372183) (lf 9298240007368016167084))) (node (node (node (lf 630813) (lf 66527433523256) (lf 630813) (lf 630813)) (node (lf 10994736874783114616866) (lf 3252619) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 84023517546408279781031942) (lf 9482770506746634698944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 13422362631) (lf 3691405331) (lf 3691405331)) (lf 99135164195684672269221896) (lf 15906709733)) (node (node (lf 14832345243) (lf 3227941) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184567) (lf 102266661453876) (lf 136902151184567) (lf 136902151184567)) (lf 1712209) (lf 9150666052579048063144)) (node (node (lf 8412526040113556504708) (lf 3342667) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401697964) (lf 117661971955796) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106603545) (lf 16175194347))) (node (node (node (lf 270353) (lf 2072701) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 3506559) (lf 7315234853) (lf 7315234853)) (lf 46734143692867) (lf 53332690001951)) (node (node (lf 48930482233365) (lf 3514795) (lf 48930482233365) (lf 48930482233365)) (node (lf 103915996881045) (lf 12482723857) (lf 103915996881045) (lf 103915996881045)) (lf 8560262138234951729288) (lf 13208364209916567371846)) (node (node (lf 6375596055) (lf 3211569) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405299277976) (lf 109963377180726) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132506252353741) (lf 130307900137643)) (node (node (lf 127005875298467) (lf 3473751) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216705591) (lf 136353804124246) (lf 69823216705591) (lf 69823216705591)) (lf 66526426767385) (lf 62129722695729)))) (node (node (node (node (lf 1597603) (lf 8892402629997261095088) (lf 1597603) (lf 1597603)) (node (lf 97318121824421) (lf 3359079) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738222010401) (lf 16107995248) (lf 35738222010401) (lf 35738222010401)) (lf 8265118743802991411352)) (node (node (lf 46732801122323) (lf 141304358887647) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 14228168788) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 53332690018337)) (node (node (lf 7969822190145161576584) (lf 3178773) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 116558433779736) (lf 1515577) (lf 1515577)) (lf 6241787981) (lf 66528037642313)) (node (node (lf 123158188531864) (lf 3359035) (lf 123158188531864) (lf 123158188531864)) (node (lf 35738222026805) (lf 128655343566906) (lf 35738222026805) (lf 35738222026805)) (lf 14832836821) (lf 130307900350669))) (node (node (node (lf 40134926082057) (lf 2072789) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 3408241) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 141300197744801) (lf 138555109113976) (lf 141300197744801) (lf 141300197744801)) (lf 53332555767885)) (node (node (lf 7822230220957683957892) (lf 141304358904001) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607917) (lf 16644087928) (lf 132504104607917) (lf 132504104607917)) (lf 15503909063) (lf 9445746397716005191888)) (node (node (lf 4093878299) (lf 3195163) (lf 4093878299) (lf 4093878299)) (node (lf 66524279119897) (lf 116559507521576) (lf 66524279119897) (lf 66524279119897)) (lf 8707854109071898132676) (lf 128108608430249)) (node (node (lf 29140078370853) (lf 3227973) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557187757) (lf 139650862661696) (lf 106115557187757) (lf 106115557187757)) (lf 12617996333166656798742) (lf 9298240007367613317292))) (node (node (node (lf 1417349) (lf 16712016089) (lf 1417349) (lf 1417349)) (node (lf 102266125508770) (lf 3375485) (lf 102266125508770) (lf 102266125508770)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 1482805) (lf 15033171975) (lf 1482805) (lf 1482805)) (lf 99135754527527676485861384) (lf 15906676933)) (node (node (lf 12684861589) (lf 3227943) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 117659824472116) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192777) (lf 9150666052578913616040)) (node (node (lf 30239724216359) (lf 3342673) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808193998979228) (lf 126458065109076) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526426882121) (lf 140203773485287))) (node (node (node (lf 1543675923) (lf 1711436586065559612) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 1089553) (lf 12684992683) (lf 12684992683)) (lf 11953868501719538221060) (lf 1576329145255452702)) (node (node (lf 84628054252200188107210760) (lf 3227913) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638441930775) (lf 14362001425) (lf 34638441930775) (lf 34638441930775)) (lf 58829040083011) (lf 13208364209366475784230)) (node (node (lf 35736342749209) (lf 3375413) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576115755) (lf 123157516910646) (lf 34638576115755) (lf 34638576115755)) (lf 5704933395) (lf 129758144315562)) (node (node (lf 126456052375714) (lf 3342685) (lf 126456052375714) (lf 126456052375714)) (node (lf 69823216672799) (lf 1867994) (lf 69823216672799) (lf 69823216672799)) (lf 119311441764505) (lf 13577312605488242360368))))) (node (node (node (node (node (lf 286727) (lf 132507192074417) (lf 286727) (lf 286727)) (node (lf 57727649128487) (lf 3342687) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117047) (lf 16913219708) (lf 140200686117047) (lf 140200686117047)) (lf 119311441666201)) (node (node (lf 3422740499) (lf 16980484317) (lf 3422740499) (lf 3422740499)) (node (lf 12684992677) (lf 12080021509) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 140202833862871)) (node (node (lf 101715631349911) (lf 3260685) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437233557518980268054) (lf 15704342545) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 53330676293657) (lf 3522869) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124557991190806554) (lf 136351656640566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 48933972369429) (lf 68726792478797))) (node (node (node (lf 303109) (lf 1007699) (lf 303109) (lf 303109)) (node (lf 101716168335497) (lf 3539303) (lf 101716168335497) (lf 101716168335497)) (node (lf 11806208975238511067168) (lf 131956831289446) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 122610379350219)) (node (node (lf 83417800140907063963435012) (lf 140754602934462) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62125695688745) (lf 15033171973) (lf 62125695688745) (lf 62125695688745)) (lf 12027664485213765386246) (lf 12986944728738600452128)) (node (node (lf 1270046982769172498) (lf 3211543) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 35737953558569) (lf 126454038577176) (lf 35737953558569) (lf 35737953558569)) (lf 100344827939109294114947140) (lf 13282196222757367775272)) (node (node (lf 2886000675) (lf 3162431) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860077) (lf 109964048269376) (lf 68723570860077) (lf 68723570860077)) (lf 990910679573102740) (lf 132507057823949))) (node (node (node (lf 92369178402948) (lf 1135043460841767092) (lf 92369178402948) (lf 92369178402948)) (node (lf 32438613270563) (lf 3539313) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728433) (lf 68725718556749)) (node (node (lf 30238650343447) (lf 141303956250849) (lf 30238650343447) (lf 30238650343447)) (node (lf 131954281685160) (lf 139271) (lf 131954281685160) (lf 131954281685160)) (lf 40136939708425) (lf 9445746396616225063072)) (node (node (lf 4093878293) (lf 3211553) (lf 4093878293) (lf 4093878293)) (node (lf 94300641436780481776779288) (lf 126455112319016) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1663175) (lf 136904835899561)) (node (node (lf 99517413499043) (lf 3342663) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 15302459464) (lf 139100906021037) (lf 139100906021037)) (lf 118761685827734) (lf 69826572574767))) (node (node (node (lf 253969) (lf 1153058409375531192) (lf 253969) (lf 253969)) (node (lf 3288703019) (lf 3506557) (lf 3288703019) (lf 3288703019)) (lf 6644359235) (lf 139103322218701)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 16643981319) (lf 33538930286613) (lf 33538930286613)) (lf 114912455598217) (lf 1892455)) (node (node (lf 2214846487) (lf 3522857) (lf 2214846487) (lf 2214846487)) (node (lf 136901614280857) (lf 128654940913716) (lf 136901614280857) (lf 136901614280857)) (lf 15101206733) (lf 61030076801067)) (node (node (lf 88858040197222780681601030) (lf 3424597) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956091) (lf 139652204838996) (lf 69823350956091) (lf 69823350956091)) (lf 53332287332377) (lf 1974385)))) (node (node (node (node (lf 548899) (lf 141303419347121) (lf 548899) (lf 548899)) (node (lf 57728185999397) (lf 3473761) (lf 57728185999397) (lf 57728185999397)) (node (lf 139650863194294) (lf 128657893703776) (lf 139650863194294) (lf 139650863194294)) (lf 123709622493337)) (node (node (lf 10134659219) (lf 69827243532351) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 12482723845) (lf 3288719403) (lf 3288719403)) (lf 125908377215173) (lf 17114587355)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 17046683665) (lf 105015777091735) (lf 105015777091735)) (lf 15772377291) (lf 1908841)) (node (node (lf 106113677893785) (lf 3473719) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (lf 51132995510293) (lf 13429734148749316948012))) (node (node (node (lf 1351813) (lf 679987) (lf 1351813) (lf 1351813)) (node (lf 97318121808009) (lf 3391851) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115691421857) (lf 131957099724906) (lf 106115691421857) (lf 106115691421857)) (lf 122060556427466)) (node (node (lf 117108257235091) (lf 141304359002353) (lf 117108257235091) (lf 117108257235091)) (node (lf 62126769446953) (lf 15435874309) (lf 62126769446953) (lf 62126769446953)) (lf 127007083520195) (lf 141302345490593)) (node (node (lf 120409073868947) (lf 3375385) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136297) (lf 138548666662936) (lf 66524279136297) (lf 66524279136297)) (lf 15906480331) (lf 128108608659657)) (node (node (lf 87650737709102135901454371) (lf 3375425) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723839311925) (lf 123158187999296) (lf 68723839311925) (lf 68723839311925)) (lf 52232775720983) (lf 139104127590605))) (node (node (node (lf 368657) (lf 8121024568) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 3473779) (lf 58827831894059) (lf 58827831894059)) (lf 7121298999747529801888) (lf 123709890978005)) (node (node (lf 47832447049751) (lf 9482770506747171700960) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 12214255623) (lf 3557187603) (lf 3557187603)) (lf 57730333810761) (lf 7181459523)) (node (node (lf 10805813403) (lf 3506467) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297269) (lf 138549740404776) (lf 136901614297269) (lf 136901614297269)) (lf 1958087) (lf 132506789159081)) (node (node (lf 6641602578041397330052) (lf 3490121) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139101174472877) (lf 136352864600136) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348821) (lf 69826438291503))) (node (node (node (lf 385055) (lf 8523833451) (lf 385055) (lf 385055)) (node (lf 3288703013) (lf 3408255) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 9298167940976408625308)) (node (node (lf 31338296188951) (lf 3416479) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 11274616849) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262142083443769540) (lf 61029942616103)) (node (node (lf 4228112411) (lf 3260715) (lf 4228112411) (lf 4228112411)) (node (lf 136901614182553) (lf 139650057355316) (lf 136901614182553) (lf 136901614182553)) (lf 16175079633) (lf 109411845445267746617638954)) (node (node (lf 100616656707747) (lf 3359063) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956063) (lf 126458199326806) (lf 69823350956063) (lf 69823350956063)) (lf 66526963769417) (lf 62129856913489)))) (node (node (node (node (lf 1597573) (lf 132506789224625) (lf 1597573) (lf 1597573)) (node (lf 89464347790445215167578120) (lf 3195235) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738356228145) (lf 139653010145376) (lf 35738356228145) (lf 35738356228145)) (lf 136904298930329)) (node (node (lf 1220629) (lf 1720444884831944766) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 13422362629) (lf 3154468903) (lf 3154468903)) (lf 8412670170696942895236) (lf 53332690051153)) (node (node (lf 7969714099905612644488) (lf 3326223) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101167352037526) (lf 102264782405656) (lf 101167352037526) (lf 101167352037526)) (lf 6241755211) (lf 66527500755017)) (node (node (lf 105563922071704) (lf 3227961) (lf 105563922071704) (lf 105563922071704)) (node (lf 103366643761306) (lf 123157785346106) (lf 103366643761306) (lf 103366643761306)) (lf 12544200348022960848916) (lf 132507057873101))) (node (node (node (lf 319495) (lf 2040021) (lf 319495) (lf 319495)) (node (lf 128104984289417) (lf 3342701) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197744825) (lf 136355548954736) (lf 141300197744825) (lf 141300197744825)) (lf 120960977551514)) (node (node (lf 117110136316053) (lf 141304358969569) (lf 117110136316053) (lf 117110136316053)) (node (lf 91882494649641645356941328) (lf 16107044869) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14430036163) (lf 141302345474209)) (node (node (lf 1286173) (lf 3490073) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 102265856147496) (lf 66524816023605) (lf 66524816023605)) (lf 14832738501) (lf 132506789404841)) (node (node (lf 93469629776035) (lf 3547567) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570810909) (lf 131954281152576) (lf 68723570810909) (lf 68723570810909)) (lf 12617996333166656897094) (lf 8855504637150434525356))) (node (node (node (lf 630829) (lf 17249018089) (lf 630829) (lf 630829)) (node (lf 102815948431523) (lf 3449251) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 121510733455565)) (node (node (lf 100615582834835) (lf 9482770504547611443392) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959840803) (lf 14227767303) (lf 3959840803) (lf 3959840803)) (lf 99135754491495030974873608) (lf 130307766132933)) (node (node (lf 10805813397) (lf 3309861) (lf 10805813397) (lf 10805813397)) (node (lf 101717107875993) (lf 105565196386356) (lf 101717107875993) (lf 101717107875993)) (lf 53331750395977) (lf 8855486620552901755048)) (node (node (lf 8412526040113757855876) (lf 3457357) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401697948) (lf 14631469140) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332287348809) (lf 140203907735783))) (node (node (node (lf 401425) (lf 68726792364093) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 3539327) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 69825498701855)) (node (node (lf 84628054144109948558278664) (lf 3547567) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 846777897163456660) (lf 12885426193) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443769480) (lf 13208364209916567371814)) (node (node (lf 6375858207) (lf 3309873) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 116560447045686) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 130857723322570)) (node (node (lf 100066833784994) (lf 3490135) (lf 100066833784994) (lf 100066833784994)) (node (lf 69823216705583) (lf 138552827412566) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509781) (lf 13577312605488510992464)))) (node (node (node (node (lf 106663500726404) (lf 9445818464107209818288) (lf 106663500726404) (lf 106663500726404)) (node (lf 101716168335525) (lf 3408231) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738221944865) (lf 16644866168) (lf 35738221944865) (lf 35738221944865)) (lf 9150593986187843240088)) (node (node (lf 29139004497941) (lf 141304358887615) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 14362001413) (lf 7449468967) (lf 7449468967)) (lf 47833655337027) (lf 53332555800657)) (node (node (lf 7969822190145161560200) (lf 3195157) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558581) (lf 117657945423896) (lf 35737953558581) (lf 35737953558581)) (lf 7315529805) (lf 66528037642281)) (node (node (lf 1335331) (lf 3391803) (lf 1335331) (lf 1335331)) (node (lf 68723839311931) (lf 131953878499386) (lf 68723839311931) (lf 68723839311931)) (lf 14564368581) (lf 130307900350637))) (node (node (node (lf 79790579942186610048679940) (lf 2072757) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 3441009) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 106115557171377) (lf 139654620758136) (lf 106115557171377) (lf 106115557171377)) (lf 68725987057749)) (node (node (lf 7822230220957885309060) (lf 141304358772929) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607913) (lf 16912449541) (lf 132504104607913) (lf 132504104607913)) (lf 1646665) (lf 8302034753247350751392)) (node (node (lf 6241361947) (lf 3244315) (lf 6241361947) (lf 6241361947)) (node (lf 35737953443865) (lf 117659019165736) (lf 35737953443865) (lf 35737953443865)) (lf 1712331) (lf 136905372803301)) (node (node (lf 10773096719422698307588) (lf 3342661) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115557187741) (lf 116561655005256) (lf 106115557187741) (lf 106115557187741)) (lf 12617996332616565440534) (lf 1957999))) (node (node (node (lf 1417373) (lf 16712016057) (lf 1417373) (lf 1417373)) (node (lf 128654404575394) (lf 3391869) (lf 128654404575394) (lf 128654404575394)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 100065759912082) (lf 3195139) (lf 100065759912082) (lf 100065759912082)) (node (lf 33538930286643) (lf 1867783) (lf 33538930286643) (lf 33538930286643)) (lf 128106595147973) (lf 15906676901)) (node (node (lf 14832345237) (lf 3309863) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703129) (lf 14631206964) (lf 106115288703129) (lf 106115288703129)) (lf 12396644407632368042000) (lf 1925227)) (node (node (lf 56628003282983) (lf 3227987) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 128657088397396) (lf 1564735) (lf 1564735)) (lf 48934106505241) (lf 16040943847))) (node (node (node (lf 1812111379) (lf 14020088513050138345532) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 10200743941) (lf 15906218155) (lf 15906218155)) (lf 11953868503918561476612) (lf 123710025195735)) (node (node (lf 84628054252200188107194376) (lf 3326217) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772698647) (lf 1785873) (lf 31339772698647) (lf 31339772698647)) (lf 181424519471170) (lf 131407277777063)) (node (node (lf 53328528793625) (lf 3391797) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665770) (lf 15302311990) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839151171) (lf 130857655943338)) (node (node (lf 1384489) (lf 3211615) (lf 1384489) (lf 1384489)) (node (lf 96111964126363120197550110) (lf 15436824678) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123709622509769) (lf 13577312604388730732592))))))
set_option maxRecDepth 524288 in
private def p2457780 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x240648080589bd719c43614de9864a21426f3c5791bcb028c2c94c9187be0e4246ec8dd1921378e2e6884c9bc3128c2db4ddf94ce33fc2c94ddd875e21f26edc0a305d93766045812293a329644e843d788da14ac24c43d587ae017c1ea48f990d221f452e88f914d631ea6b0c5751ac1375e1a88dd583e60902680c3d11a01374e1a883129ba3064c33486c09b9f153c4514d93897a364a6e6c53b00ca19a43dd4dcb8a6e124a6e4cc0b0c022fb26e3c5370931371660e8bc70e422d126e1c339007a03fa64fc65f193d370625b846e9b7f152c29f88209b7b1f6c2b688209b77101c4534db986d2065408e4db78c2a1b126bec4b30e0925fe6be82ee92c325844bf4db58bfa171a6d9c34110a134360ca8d0c9b6317744264daf8bba21426d6c33710a136ae2ec884c9b53174c6944da78bb221426d2c5e510a1368e2e98c5c9b4317944264d9f8e4621326cec4b10b8d366e0f78316939b290c4e64d998e2e21326cbc6851b2b12c42e44d938fb21c126c8c70f109d363e38e884e9b1b1c5c4274d8b8b9a21426c4c3f51aa9361e1f588949b0b21e46c1ccef14b936063e28d029aff1f4c662496194c225826bec2c9151535ee1f588969af335546bbccdd0b6d35d652b89f293df29b44f74d7380e20ffc4898a39135133b625186f499bf15dc66f4ce999d233b26b8c33d10a134b625b84871a5935be25a84f69adb0d746864cf58052008c38e8cf49a3b00a40128d1c922f0d7415f844e91db01c4476891691cf244c4738a030cf533de1d2838093cb27945308a0a99eb157426e4ce999d2030454f8cf519ee2aea67ac0c1153e173441b85c51536179c67a8aa69ad704bc1cc4d698f4e019267bc5f30b9a33dc553496791ee259a4b1ca5712c5359e478887c9acb12d42e34ced99ae2aec428833d19da2a1a6b1c7ab104535863d388229a7f1eac69f4d5f880e343a6aec34310a123c647889809ab723c44f34d5988060c526abc1f30e0d3556339889699d317842ea8ce91575354e3f188a29aa312d43824d4f912635366778a089a97009c012802301fe0bcc6a4cd45126123d64f5887d11ea299a653cca714d5351e4d88d4594c225fa6a1c71710a5350633f85c49a7f1eb40324d3d8662214269dca13126d336e66d88949a731a1c4534d37896a172269ac39b072534ce3e486fc9313262453689ae9a631bbc4274d2f92e624ee52c893a927b296c49e4d2d8a0211ba695c2bf08ad34a601480251a4f15e42ca4965873e21f2479c8f312c93496418897d14da2922691c68b1a43143c31c4d1f87820e4a3d8c7b100c9347631f85989a3725f447c8a6b112534665308a5e9a2f07cc18b4d15990e25f2689c40518f923be4778a1e9a2319c42e24d0f86920c52686c2bf08b1342e1ac83169a13144431c4d078c9e18ca682c8f7130d340e47c8a6b112934061e7806499ff23d44f54cfd93d633ee509898499f329844f24cf78b8a33d633f8aa299e712742e54cf186ba073411d4cef94da29aa676c843155533ae34685ca99d320dc54d495d94aa2572673c37f133b23e44ce4ce5804e00941774ce3896a3342670c74119bf123c27c48e180e2238448749cf91ea273a470c8e1127a048a66ec9f319b7295c5384cd99576335e41a8aaa99ab12d43854cd39222271652a89c499a317e42e3496f947225ba667c2cb074a0baa666ca6d1439332e14782528a2b117c28a84ff08f6274452c89b89993096c3bf4cc794ba28b65368a2c998b22d44514cc38a5e18da660c54b0c5d32fe64e8b608f471e8c607886b1943328460a4cbd8fb622bc4514cbb819e033465a4cb986061bdc65bc98f1447290c5114cb583c60794637cc6f0021328641d8c0a8f4732843d14cb3825e18ca658c0cb0609328e2e885909937329c4f747a3993609645548ca31962305c4348c1517f604b43d180650eee19742a8862e9963328c64d825915522fec096868f0fc201943178caf8a761dda651cca30c722fea656c5cd0b86310a651cc9b04b22fec55486370d1e305c4348c151946197c0324cab91de25fc1764ca991c2027446f8010994f23e44f14ca38cba18da64fc65d00c9326e64d8c170fc2328a64dcc9f155221a460a8ca7072e21a460a83c91935329e3be87a307920e5a652c7790efe0a2c2978064993f327c651c77f1943143c5fd4c9f95521f842a58c170efa21a460a8bfb025a1e8a64ec33718c5326e5548869182a2fec1e3850900c932664878c9780b23256470890299271f0437b4c9191b60042647c5110ef932360528c8b8022016446d8a591201322600889d914b2236a643ca6d131122b645688a29907320c4864c8584fe0e42641ca5913b11e8e3d187a100c932062878c7f8d1e18ba63ec3bb072531ee1fa889498f30ebc43d4c77896a170a63ac4ab18e7142c2374c71871e18ca637c07111be296c4874c6d921e01c2478c8f114c531ae236877698d32134428871106562eda633c49d0df1319606d85c698c71c444274c6183e61c2a62fcc4310a13176195885098b71c444264c5996ca1c445b44c57866e2dca62acb7318a70d0459a4c5197ba1c445f04c4f989e2fac2f78bc0989f17642ee8bc4989b312c5b9833716a5312e192832b16ad312660f8c190e223072623cbed0bb2302a621cc43188a2f542ec8bd8988b17942e98bea98872f8c5fa85cf1825) (ReplayFast.packedGroup 6 0x2d6c7b3c84317b53d963df87c517ba3d8e25e87049ec320ec5ed490980b228144844f5f82be1afa357c44f0d5e1aec0ca8e830b893d762f7884c9eb721ac7acc78310f51ae635c88229eaf206c29a88209eab210c5ad4e5d8aba39747524a419482290c5074e278592032c19183071c4e16f27a9cd1913e13b7676e87f69ea3383c7a7cd831cd53bc632188789c4b1efc4528be706d62a743e287c317ba2f7c39d886710721c1438386010c12170476c84bb03e23bc41c6801f077e38927a6c19308a93d2e434887a9e9319fc2e14f478be6213246fc8df00213d1678c84549e871bec060849d0b913d063df87c917be1e4c79fc56d103932561588059192a25d24deca5513793ce6149829106053c8641a8be29df70e6c1c84ef593b626ee52d89ba9de33c642294d15808a3bc477d49f394ae27cc2dc49379dca2ddc58e845107762d6c19182c908ae05e41de839b01962a743a88ef510ce3454309803b1dfe03f41cc89371e72284c11d89911e413bc630a8195023e3bc42294f3d8ea218644334f3b8122054405e4f398366075279bc04502293cd60da83909e6721345f14f319cb61fe2797c68f17ad34561648243048206e40ec82eb1a2a0c1a796c0cb16393cae0ec823a9e53011427c4f2794c2297c43d4ef1811e3bc277aca9d1dea20e458e8045048609040d881d5050e09ec1c84f2598862132791c7bf0e093c860ec83069e3f1cf425a8607008a13dc2a185c29e173b945bb8f0b17b53c760f186cd0ded3bf63a48607008a063c77e84f89e3715c435f444d8c0e011408d811d012e113417781b904853c6677f83929e2f1d4430288669e2b1f244494c838ac2320c0384f1384b60e42788c3931dfe113a787c1b905d53c362f980fc9e17210c5ad88351e0a2f8a783c39b088e3c1a784c1b103a93c1e17581b904753a0e2248e829e0b0c944274f038d1a22aa780c57703263b8a77fc14f03313bf624680649df701140ca861502393be65f18bd50b9a310c2f08b1d008a36e2774cee90de93b967728ef79dde2f8a72cc7f7143b396450e4ef58b9a176c2ef8bd9177e232c779c75110cd3bbe41a8bda9dcb0d4418981ef1ab22a744248ee50b9a3bbc5ea8c430bba17845df8b1d01ae01140ca801f023e12ac2b584f7044a113c778c3bb077e02f2777c5cd153a036c06e8b1d003e17cc25b8bd91ddb1a142e14eeb9ae22c72774c82b0b753b9e466857710413b961a8831303e62f740f78d59153a21343878c510e2e2f6c5df884316b635c458e80d7008a007c25584850ada13ca771c7b510453b8624284f49dbf1fe476ec87b1db7346451e4ed987320e440a98ca49ad30c741928b5b0776113a3dac7a91ad11ece3d980630f693b5e19b83251752100c5bb49c194b2270276ac1f306253b4e0f98dd29da30b441fa83809d9f31ec44a83e716e53b360fa831a9d9712cc3854ec994c62834322887d02861a92763c3fd1d8b19e444b4ec38196177c2dd4e8f905220b474788949d83150475fc54f10393af6333866900c93aee221843106250f4e030806307a53ae62ae87c10e261e0c3fb4eb78b9e384a75acb9d073e2ed2759c3271d630b441f083029497292c41844c3898613043514cb98d9232e2757c2cb05922dc2486ca591219388e4188e230b6d3ab62e9884c9d5722ac451840511b124ae03880d1122628e44954ea985960baa753c0e91c193a964348e029d4721a443c4ea190f23a7e6ad859093cf295c4f345b58b6a136a499ca5712653a3e7478a729d3b108c4c483049d230b246ee831f1d213a6e53189cb94ae272a74cc5f918ed3a5e6c586c49d2b17a44284e938d921f2471c4e9194c638bc1824993936e264a747ca230de93a362ce85c29d1721bc44a4e89803612ec06f85ca9d0f17b44264e858f7e1de2741c0df01260e4a740c5b70dea39fe51189f49c6b175c71a4e7d9c5a224a73dca730ffa39e65218a409cef1c7467dc5e9109927ae4f58cfb05d939d61f388949aef1f142518d77112539ce3a0882299770c1465d8302922324440384e7189961a8a737c3df089d39b66a686a49423284c5084e6b90d61e0c43c4e69998e1db2733c86d074a21f24b2c86d12c939962ee8d989cc727bc5044e618bc2214272fcccd14b939763fb8e5b94d639665368a3a9caf360c43e4e5590f2394e6c188929ca31a94727c87d1c9b34645054e4b8f82392636486f49c8f17bc722c71d1099390e16482ea9c8317cc6ae4e0f90de383a669ccd300e138fe2f28c5a9c7b06e471dc0a305dd38e60f086f69c6f178c71ac55d0d4523be0f088310dee23bc5254e33860638c65388e2f94ae2632716ca711443295c5104e2b81b60d4c08e4e298bda3572713c9f714262642712c0bf0129388e4f88a61149538862e88e0c9c3f12742784e1d868a386e39188529c33032c2dc4e119c220bb270bc2af0ff138563df881c9c2715e42c84e1193de25f2707c7c3112538362bc85929c1707d43864e0983ea1c2a703ca77136b108c47bc8f7136938163e486f49c0719cc4494e018aba1ffa6ffc70f109937f63e486f69bf70d2422c4df9840210826fbc57f11b9336e1818cdb1319131e2dd84c701f5237e52d88de993332640384df585920c1228cc7730eda146427f4df390de1f246c34df1813e0bb2693c0a31a4d37be19b82cb073a0baa6f6c73d0e09)) (q (ReplayFast.packedGroup 6 0x225c3df87c917aa19c45ef84b117ae143c2a94447864632c2221c5f510a1087e487821f177e110c5ee8f0b1dde2f8c38e87d917c1110e78587171ded087e223821f077a2a741df80651dc6243c785870f17b6153c246870b044608743574227948628ca10fcbdb1dc6111c1de8a9d077e01944878f0b0e1e1234221854f091a1c2c10f82270d5f1b9429a84f28887110c49b86af088e0eec5ad8ee516ee2f8c19283bd153a0efc03284431dc63c2c3878d150ae23a0c25a85ff09dd1abe22184571dc624dc22383bb16b63b945bb8be3064a0efc7ce8f1f0331111e785870f121e3b8c76584431e161c3c22386af1df2110c78b46af921e3b8c22184511e161c3c765444786d6114c4338f3d0c263c62221cee3121e3c2c3878ee516ee2a7435783bb07820efc22483bd088e2d6c0328eef17c635a45ed848d0886227440488010dca3e7425a870b044213ca221c6af077e2a741de80651e1638944878ee30736110c22383c117ca3bbc7728b7717c611246b48bdb091a0eec5ad82c90e1e22fc2b88be7195a26dc4c38f070e06362c2774cad90d229a453b887d10a2224c31d85cd0ce21afa44ecbe117c60b245f284430736233c3ee889d17be21ac3c1887b14c6295c4c08f0710a21c0c65646af8d5e3b8c3ec890e8d5f3b8c7778f0b17b6243c3878f011df21abc765c2b907221f7c12f81f11d953be61b48ee516ee2f8c7858bdb14d63b8c387856b09663b2c11384f70bfe3a0e0718ef88d5f3bbc5f18ee516ee29ac22781951d061abc77ccbe31df22142780c90f1dc63bbc5ed87e31f1d3bf6022811e9dc73c2c3878a9d1dfa3c041df83bd00ca3bbc5f18c51057e15cc7718bda9e033bf4785870f153a3c445f18c51057e2f6c22a8f011e2f11441b48f449e230dac7cc84509dfb3b945bb890f1c4a3c2c3878a9d1dde2f8c62888bd118623344008bdb17ce2f945ec8a6b10d23bf41cd83bb077e0ef45ad80650592123437281b905d6261c4db8a6914ee21f4428869511253bf67858eef17c631444668ee516ee2f6c5358f9d121e202415f8efc9e1f15447874efd9dca2ddc5358bd91e161c3c54e8f971df93c3e2a785ca9dfb113c78880451dfa389e0e58242921f3c2c3878ee516ee2a744878e27177e3c3c5ee8eef17c61c745f08bdb057e206c53587b5077e11540c98d931f393c3e785870f153a1c4c38b8be117c62f6c15f881b06d61ed41df84509c4f243c785870f1dca2ddc54e8f0f07762d6c7c682bf087e3d944528be71c4e2f8c1928d5117aa3e7468a8e611639389e78b88671e7a2f542e68613163a1c1c3828bd903b212747134f8d9e1e0ef454e83bf00ca243c785870f1eae3e327d4c79d0dc93e7662f8be2926f0dac78b89369e1f3c2c3878f0f057e3e366be8f649e1f243c785870f08a20dac5f18d7d08a20c7422a870f18a23b9c40d8bdb1f1a2f62487cf0b121e0afc5f08f0f1e161c3c6be890f1f330afc7b2cf0b1eab314477b4f2f93a213fa487cf0b1dca2ddc7778be3121e2efc38e8be117b623345ec85ef1f3929ae1928f54921f3b945bb8eef17c63894785870f153a3cbc7b283bb07820efc22483bd16b635a40328f99121e29aa7d3c2eb1f4b295c4c0490f97c623342b9881d0a7221442e6890f188529ae5f18f9917ce2f9443482c907361c3c5f088cf0ae22f6c2468fa517be1e0c43d8a6314ba295c536898114d60bac42888930372173433886e50a761afa7d2c79d1f471ddc7d0c5470e093e663878a9d18a215cc5ed87b510393d967b28f0b0e1e35f27c7c83b119d3d967778be31e1631444668bd91f323b945bb8f0b17b6210c5ad8325089e2f64628870f153a3e3440e85731ec93e3654e87b5031e3e52517ca61145d3d96227881d1eca072c7c780649ecb090c27386e49c4b3c2c38787bf1c4a0afc5f08eef1f193d060a784529c4f19cc7134e259e821efc785870f153a3d941df83bd00ca3d5c5f08e251e1f2efc38e8ef69c4b3c2c7a087bf0e1e3d941df8a9d077a01947ab8be10fd20eec5ad83c117ca3b945bb82c9073638945f1832517b612344528be710d21f0c43d8bdf14c61e7452b86e513023c3a712c36b1c4a24de5ea88351e7a24da7b2cf410f7e3c2c387845106d62f8c7b28bbf0e2e1c745ee8be11f3f20847cdc5410e093d96785870f0f7e3d0422883691eca3d147738be09ecb3c2c7a0845106d62f8c3df8369114a2f9c58e831d0e1e3d947308bd49f171efc3878bdd18a21f2440d8bdf0f262f6a7bcc5ef10a1243e25a84ee920721a47bd8071121e296c4818f9b1ef13d067c58be111922f8c7a08bdb119a2f642f78ee516ee3e764218de916b53e6e3c4878700b13d067a08bbe9f330c747cbc3691f2b2c747c9c5f310a13d063df8f0b0e1e3d046be8bdc9f1f063c7884f419f162f8445e8be7057e3c2c3878f4117b53e2e3df8f0b0e1e3e3c5f387c517ba3bbc7c58be29f2312142374f2f9e5e22aa7c7c7e71e161c3c45c8f8d97c631447c5c71d1afa2efa7c4c7970f3201927c3c25907213e162fa884c921b24340384f8384fe097a7c0c683114d3dfe2518ee89c93128c7244f7d89b6137422e847e9ef719141db887c9ef321ec43c83b7076a190c02c4f7785420a7c1814f7587fa3dce33b88969ee317d46b84f6f813e0edc1764f6d87f632627b5c14905d9239e47380709ed3) (ReplayFast.packedGroup 6 0x32627e3cfc7166a0d1458a4fc786620cbc5884fc5968617bc59d4fc39f121dda7e0c5490efe298412e4fbf8e6a1c127dec86d10d62e727ddc54d0a9211ba7dcc86b180137f63648dfc9f6f0f9c1fa8b729f6b30d461d8c2d1f671f043b54f9f9f3e30727d8c3f5112d3ebe4368869174917c62f88fad9f5a17bc2fa8b229f5b2f142f98b1a8be3304c59685f1179d3cf67b28f3c9f571c7c60f4f9f8f06306a7cccabd00c93e5e60585f316493d967b28beb0bc22c8a560c65715813e5606e83149f1f21b45ca4f8d85860a147c5c2790ef13d962ec85f3163d292652485d914a13d167338b629e7b304c5fa85db16593cee01680310b4d3c8e5b08b5d0bb22daa78cc06102613c5e3bb8a610f793c465c38a43036a0c4a52cc1b314b13c2e38f884e9a3f2dfc1ad8b249583189c32d8a6100c92ad61f08327084129b6288846e94c31ddc13f877e94b7061c19f842894b309ec0e74a5785a20f8419381e1060629564c4842094831a9c52087fe94a72ae400f4a519542007a527ca9d003d293654a801e94972b0400f4a499552007a521cabd003d28e655a801e94572a6400f4a1b9512007a50cca81003d285e558801e942b2ab400f4a13950a007a502ca91003d27de552801e935b100c68f404b8056012a023c02b008d01260158048808301cc020403f80e600fa021c073008501060198040807f00cc01f40438066010a02cc9ad00b100464d6801092f326b44bc48ff935a23fa038ca0500e123a650288e8925b281449649079472241a475ca3911d5239651c88e49237295448d491594aa2452471ca5511c5278652a8a2a932f29544cb495594aa2552494ca551251248652a892091fb295447e46d394b61b4a4e9ca5b13a525ae52d896a92a7296c4a9491f94b6247a4a1ca5912850b6e52c82da934f29644d3496994b225a24acca5912b1249652c892492f7295c4bd49b794c2292a0a6ca6102990236530808c933f29844cf494f94da253a489ca6d1225242e4db890a934726dc4d14939936e24e24efca1313ed149e52185269063294c41849d794a220c24bdca4d1061253e5248830929b293c41846d3942e1b4a4a1ca150da5246e50c86d29233286c369458393c2160a48ac9df0b05149e4eb852685b725ec16d41af929e06ba489c94d035d05364a1814c811b2464046490b92360232038c91500e1241e489807080b3242c02c4905920a0162475c90700b10046475801091d323a400848e591ca0042471c8e3002132d601b8cb49e13317c60948db804e236a6c4c8711b1134ce3648d329ba323146e84cf58bde33d2783c5d91b59034e01a80d2856b01dc15a42b380ee0aca15bc077056d062603a8188831b01d40c6418b80ea062a054c025015131ee4388c7a856301dc15841bf804e06fa06ac03501a9034601a80d083d300dc0f441e7806e079a0f5c03703d507b601b81ec894f00e425344a9807212a223dc02908f51456014851488ff00a423f447d805211f22afc0790abd01060118040807f008c01f456380f2158a2b0c0790ac1010e0118042814f00940534f0190d231e277cc8691129372e0188dca9b8f00c46e344978062125a05cc02d017102ee01680ba817b00b405e4ccb84ce332a249c031092502fe01680be83af00bc0eb44998062126224ac0310929126e018849a83ab00bc0ea41d1805e07420e9c02f03a5073e01781ce9dcb00b479d43d780620f5a76bc6010b8534560e181c904bd236e36586cd002206fc46d8a5912a132b613c82c494d7061c19a842294670584337806307b92636022811c889b1594278421f889a263410f82bf0fb21cdc7cf421f97c23bbc10f4987897a1c3210fcbe3131a087c2018b77080a2f9c1ef8a3317b61cc44218a6b16b6213c164871d130e12cc5df4a33843e28cc5f14a5f8d861af40ca8620946726342018b7717b61cc45358cac931b28cc226821f08062ddc2028be707be2a7452f8bd90ade3b945f18ed71df20da421a835d163a2d6c1648f011a2a26341828851019617345ea86850d893c0615f8f8b109d3be676b82bf1df2213c54e870f1c4a1ed45ed4ed7843e100c5bb8ed706622d6c58e83bb032a35b277cc3bf03261162772c2bf06d620d43a688671c4a20e430b86130092090c12082891e11297e52f831d06d60da47ca8be294bf297c771cf6117c93b2e287877694bf28cc15f844d043e100c5bb8a9d14be2f8c5ed8a6b0e86214471285f30f6a2c741df8d69831e116252fc21f080a2f9c4348a33057e11341ef88350e9a36fc41c8d69112a29bc5308a5f1c4a1e0443c863b17ae18bc741c5510a862082712c81b0a8a208a6b4c2bf043e36fc5ee840517ce100c54e87bf0f92206c5ef8799199207540fe823a9a2b295c538889510d22f9444c8e8b0ce22f7c5eb850f0ca618ba519ceef17c62f6c10f840316ee29ac487444d843e3bbc5f1844d080a2f9c2018b7707be2f6c398884314d62d6c1648cad1466261a656cf23146712cc25e8bbf1b5e2f524c3c7050e161f7c0ec8bdf060638c474549818a1e18ba49bc50f0fbe1dda226c21f086e100c5bb840517ce0f7c5ee8eef17c62f6c4218a6b16b6243c3a1844d0d5f36345df444d91862f9443488cd17b20b245f1856d0d5e29c452b8981131a0c1442880c1188617cc2268b1c921f3144427489d808a13da357c8951aaa))) (q (q (ReplayFast.packedGroup 6 0x438e8778baaa1970a6c7d282cb1d52405c17690e90376161c4a0897b12de1d9c12a50c98c7e399c52e8cef112e19dc44a83a5059626741bf829b0702298c7d289e71a32347486e90c915de2b2c4838c6d1282048c05282f10b26068c85850c993ce437444b86770ce2225414d8d551f4a0b2c86483210672432c5768ac921c5432e8658b790c12433a878c0a505e1432e86e90cb21de2bf4871c90718da250487150ef8c1240ba865d0a315b143264f390dd112e19dc3388895053635547d282cb1d5241c480b82ed21d206ec051893f12824324865896f0c12095468885c520f6036c56788e2a1db19dc338863f1cce298c7d289e705960e948418aef15962d344868c6d0bca254449e90dd0246014c05290eb85e243960d181bea10718fc7338a631f4a16141d290e50b9a310c2f285e715ce2c2c5968c6d127a43a41909082a1d30b2c83882ed21cf027409150e58c7e399c5318fa513ce0b2c1d28d1d218e0cec5738b0b18da24f486e90e382460294870c2f10b26437e0dd90b0a1bb15f404e8592a18f18fc7338a6313ce34747d282cb074a36947549071202e0bb45738b0b0376027423b509386ee42147d79093218e435286dca23129943663a58866a1ab20d460550c7a18e433641a8b44a18f433419c83f521aa431a86bd0d10b9a433a863d0cd06720c7431f8e6714c6279c68e90d114ba299c5088a631aea279c1fa82cb218e19cc2bc85b90d4616dc4a780351fc1431e867885d218d433631f8e6714ce28445318d751f4a279c1fb83f507f20b2c1d28ce51d5241c480b82ed0376027405190cd21ab17342e790cf21a1434e41a8bb0a1a320d459250cf906a2fb48508b7ea19b433433985790b723fac01a8476a19b4324865883521462dfa865cad915fa11da864caed159211da863c83510ce18245f6509387ce0fdc1fa83f907be21d41bb909316862bbc5658b4d166a2ce431f85e51cce299c50888511ae20c7458890c30ce6431680c8b3ea1270fd42c2909316fa304c19d8851109e3c242f685e90e322c8c5e290991819424e1f383f707ea0fe41ef887506ee18fc7338a671422430418e833b06722b9c5858bb9170e2cb4849909121871a940bc845308ae2434141894507b604dc0c4509187be4242860c63f1cce298c7d289e707ce0fdc1fa83f907be0b2c1d28ea920e2405c67282ed037602740518da515ce2c2c5c38b2d08ee2ee485fc353212511de486847718d9421684290bda1722db285dc7351aa142e641d8b6288ef240423b88dea16f09b41c250b586a60c5406080db16ba42ce3399078a10b421465050a998221f0c6075085a0da421485450b18af615f446f50af921a31b448888e31202414423b50ad8bce35c2855c1b504b93f7e1fc8fdea1532d3c854833b214d42a66d290a7987a429641a8c209a23262c5378305112e030468850a38c12428606d868b0b894216842906c9a8f0e746a3509f8af22fe284ecbbd07c22e2a84dc9eb1c1942168429074a133036c6b25085a10a20cc19d9086a12f12f484ac68b0b9535963038d64a127161480c8c42a12319cc80c8bf4a11f0c145c3508d8702422e0908632a11320ec58150879076307a23bc57b08ee1642842c8331076369460f4fdd860a3ddc7ee80d2a10740bc5c3508190762ec283fc7c5176541f61b68355162941ee2bd86cf12f5351e0518a6b1a8e0bb283cc5790b7141de1ce8181084541d641d8b44a0e715e44bd507185960e8c837c0a505d941b6830906b97ca41a64208c20a0cf0bb409d8380a0cb24f44b58255070a418e03f812289bb00f426e5061907a3d8282fc1890d4d3ff653b88f714de267c5388fa505960f9c1ce8ffc91c30a6c470505ba0b60e0282ec7d10e09416e4d18a76a0b330343e28c10a0af11c42ca505588d6172a829c83b17f94146320863d192d413e19d90178596405a826c33b1b49412e3e28c7aa093118423d504781f624e4513504590663012821c57b0afa2372820c63d0aad40fe06d81189bcb179c6f2503d8682213a81dc0db19c540e67e9884ea06f15743e187f6a06b2c145708c98a0671c8c5e350318bfa40be06d85c4a05b0624355502b83be076c6375029909a30122abc5570d45409e6f7820d0841409619d8850a0471e9440c5021969a400461b501f855e108280ec33b109d406e1a9901981b60c5280bc3a1202b06f41755013843608640d081eca0230abc52d500f985e15745e5500d9076301a7f4c5cf0af229c453a89e71aea3fa44bd500b8f8a353c71b5009a0122f642e88bc4a013173c2eb8bbea00f23dc53b50059c5e3f3a801c4a31d014006157833308413ffe396874517913ff6176838114d6108c09c807f02ca3fee09180a9124224fa7fcc3f506093fde36487c9136e29bc4494ff58f7e20627f9c72d0e093fc6244846e9fdf0fe41fb8c989fdb237c49380d099a700e41fb8cd309513fae03c80750d513fa650885b71fc21a8a52bc2af14ad3f9e23d8011137d3f8623385930b220274260851b1fc13f9616589b69fc7238c49f4fe188f626e44e088dd0d9a12a27efc3f712553f7649489109fb726dc5374fd9831223ac4a54fd7928a06227eacfd506820cdc5994fd596720cec5ab4fd39fa60cbc19d8b529fa72ccc1928b349fa330245fd867317d13f3e16883029f9b150c2a684f69f97096c76c4fc98ab6) (ReplayFast.packedGroup 6 0x34644cf8ea91cce0dfc13481a30c86443e482906792aa06fa786c06f04a9238648a8acb15de0b2c1d286771e1a298c52e8fa5133a33bc176838106fe225403f88e09e1b399c34a885122152a2e1bb8faf222e2a2c19d8d4b906e43d2545d117122a20dc004491585960e94833400985960e946a58a8b14c629747d2899d19de3394754901705da0e041bf8d55112a225c0dd807f053619dc091893f128224844b780a904aa1d9c4bd8915001244445858dd98be635c2545c2cb074a399c43d864319ce4404545889714e229bc53a89331f4a38bc4cf8a1119ca3aa4176838106fe325c4828909037601fc87e89db124225c4037816d02ca02a412a83050f062e1c2f991189517399c8878695157637a45454d4b85960e9417c8d4b14c629744998fa5133a33bc6728ea9202e0bb41c0837f1aaa225444b81bb00fe0a6c33b8123127e2504490892912de02a406a82550ece25ec48a8009222201d40398f0d1615352e16583a51cce21ec3218ce72202352c44b8a7114de29d44998fa5133e28446728ea905da0e041bf8c97120223ac0dd807f21fa276c4b4892300de05b40b280a904aa1e0c6ec91198d5203f401e85609a97399c1d286710ce61a5434c910f1a962a7c8188a7ea21f399c34a910f10a22b9a88bceef2219419e7bd8a6314ba3e944ce9066a22b2bec54d82cb074a445444b8a7114de3e947178d19133e0c14733838102da190c87e511595ae2bec54d82cb0ce6443c8888bd51a322c743048d10a2273dec4788f6ea22319dc16583a5221e298c52e8fa5133a33bc176838106fe225404c88e0a21f19dc16583a51cce21ec3218ce7192e24246368a35221e22545388a6f1f4a267c87e8380a21f1f343e3878e99cf0b2c673510d97c60cec428884f18861c3c38c871f17ba364c5f045278802149c883510b906e2d32884ca6714221a922abc6430aad441e59e910590822d12881c5bd0b6e022406850fb8ce219cc8188b3ea18b0fd459a83e707be3e4c59c8b1106a621442ec90c48a4f100423e8526a07701f42c085b89f5b0af44114f9d8f9230a2293d08506ee3ebc20085830a4d320e0de82f08b070cec87c452788fa001227ec3f707f20b2c1d28891122231b44718c9720ca13f43c386cf0ed511f641b8eee88d31d9412a4023804a008c67480fa81372ddc58e90ef17a900161fa800516162bcc428884f0bb217cc2f7871915fa2bb457c9099160900161d282cb000a298c7d282ed1d5206ec0dc901719ca299c5088a5d133a299411383f707ea0fe487d90f9109e17642f985ef08fa1c6438f80550c8a026c0a0813b070a11a45648acf15b22b5484c8ae088d317bc2348c830d4d11a6427870f0be617642e68671112201c4488897111c60954367897b08d21dac3c085270b063e748188fad1d322c9a7cecc4f17da1da624786e48a4f2ddc7ce902f1639134606d811a88fb0fd442785d90be617bc38c847d15ae2b245678ad915aa40ec570447d874a298c7d28ea903760b2c176901719ca2974677899d14ca0fdc1fc847d0c86326223ec3f707f232642f983f707f20b2c1d2847d1126241c636892320ca02a4041807f12f61d9c1c2447d8bde17cc1fb83f905960e9434d890711da31b449189bf20ca02a43c3800d010601fc23e897b070a1da4293400587ee0fe416583a51cce3dec321910109a23e94672901705da325c475892321f643e42f980a9000a31b2880cafb10822c0a268c4d121f637662f990f889a337642688b1d10822c926ecd1011bb2369c55d51019b4e2b9a6ecc5a91cce190c1d2887b1ef6376462185d921e943fe7549017212706ec6454dd98ce626841fb83f90596424c6368c97202e09b44be838513de048c48cc581010a16e2268c4d117aa21045f644d187ce0fd41ef891909a22b4c80d8ace92332a4c80d8a8a89a329c44d08e670c860e9443d8f7b07ee0fe41658dd921f61a5448184d1070a09b464c44d191260fdc1fc82cb074a43f44c1897d11e6253c64c81bd04e6424c091800b001a01c4488891911fa1bcc26850fd8596405c17688eb00fe250409150fb90a243e65f190f59082307a6ecce670c860e9443d8f7b1bb1160e4208b7e801f002c007858289a3085410984d1008137664d083f707f20b2c8498c6d192e09b46ec8384a127241c4a04401859642141d283771f5e424c60b8ac315d62c3c5a8863f1cce298c52e8a6713ce35d44ce8a1121ea0c8419d833306722e2c61f8b3121462fe42e785791d6e383486e897b08c20294200838106fe06b4471893f024619d40b286a48803173c200817721ef05a435244018b9e383405290dd0af20b2c2008299070a048c49f893b1252251406881890b763f843554401880201c44d550f59b4a435e61f90c9906a308a849d08506ee3ebc84990c921aa435a879c2cb14c629747d2897b133a0e041bf81ad0ece095402981bd0246027417850e985960e94483890d128243a4733887b0c8e19244808ce7a02e09b4673897ca1d30b2c5318a5d1f4a26748748380a1af2d0c609833b2197304c5a18585109e3c2438787190e3e30346c98c10a1930b2c1d2863f1cce298c52e8fa5133a33bc1c0837f112a225c6aa829b0ce219dc87690c90b9a178c2f390cb15de2b2c59f8b3b120e25042e190e9096a0c745a388670f8a1d2c5a550cb94c60e94865832121ad)) (q (ReplayFast.packedGroup 6 0x247c4e386a7203202a42ae8bd50b02452a82fc3f707ea0fe41ef863f16ee2f8458e87c51ff223b448f89c7203202a45ea85812296175c81d5049a2ae299c50890df10e20b2c1d28a631f4a44d44f391591dde417c02a80a505e206ec8b08ff913ce26ec858897b2092165a8b0c5e30b2642c47fc505f85960e947d2913507ce0fdc1fc905f22b545663229158a2bf20d456f50df95f618fc86f515d9ff2419483d88dea2b720d460e51598c863fba8abce670c7e3bba8aac3f707f20e9443882cb0672444c8aa8a6314ba3e944ce8cef199e0bb480b81bb01462bec56b8be11c1e41947fc515590e20b2c19c9113074a399c43d86430c7e2a6c57d8ad717c2446e3c68feea18b333c88d90c4a2a715fc2db514f84161ff289dc2ab0f1a1fe289ac025004e0bc2886d03115f943b67fc8fef200a0aac3c689831cf21fea872c099037613f286fc07900ea1a9a669c871112e0fe47d88cd31fbe16fa865ce671c9a1a8a7e4c0791f9143161c281bb04a9351e19a8d46a183046c08e8157033542fe002909190664292841c5790b6d417e636890720a2252c82f5005867237c480b8c96a0030f9c7b0c39d2001320e1f388968b0720dc002400985960e84641400582da3d8443a88d3082640145a68005063a0ce41908b8700122f8c609863f1cce299c5088a5d19de26745318fa513ce0e9443882cb0b06225c44a838106fe19c433b829b2105160e5968b0b15ce2aec60982cb07be0fe41fb9091217e3f5c178859321be3fe2004d0051ec22d3400285850b0500166098b4d074a21c41658009000a2f8c31f8e6714ba2674677838106fe225487288968013304c0048b4ca00b40145a1833b11c2432c5ec500582da3d8443a88d308260e9443882cb200a0cec19e8aef15962c448628b3d0c7e17947338a6314ba299c7d2899d19de2844860913b112a0e041bf90e5853643b2862d00506764412860c871112e0fdc1fc82cb0d4a3f5c7fc890d05e2254c4a2818900a604e48728384a00b3d841d288711b4a40145388a6f1f4a34646678851109e21ec0dc870f0f02430459e8fc50ed22d12802cf612182369459e8871218a355444a8897167e19c44288dd9109e17347e28695162240bc74c8e67166a2d1c53186ef200943066d291352219001643890c1000944d67b080098b0a21c400289150b0a21c400280089ec33d84650504d814a38327b0d14f226a3d845a7904d17c93d8683a90250bca3d828a8c39d14d5409e1ce9026a29f20f4834514d8bae157471a81450d511e162ac87850fed452e054800d00fa12a42df505f9f92417a8a4c189228f241c4a540b982a2024405c5145933e26c206ac92501a93dae1658f6aa2871cbc6a84f6b87463daa89dc3f522762cd28a0c525192d44fe8128be29be30b2c1d18df09a8f0b2c6a3407380f201d403986ab01fe24cc506513d9faa214289dc673167e0f7c1f3901b167144e67858be0a26f0e141228778a26717342f29133188544d68438c3ca17f17945dc90bf165940b67e4902ca267171406d8b2ca10b0e9c43d826d06fd3fe61fc83f718d910061688ff882db05b484283771f5e2dbc2009131a1862d6a895c89707ee0fe443e88790d460e9c28f8c9887070dfc1c182d9024544967e98850a18721045b150b58e32213a200d12d224a0c745b0863f15e22a1c5998fd51fa60d042f283451626100485a8a7114de29d44f38d751a322844426887d10f21c6439183a707522d945ac909916ba19cc2bc912aa16b2c4c5b08d55112e2d7433880db0b8a181c5ac87231b41100658985e50c7e2bc4566887506ee0f7c1fc83f70802299c508884d21861c64391867316ca2d6484c8b5c88030fdc1fc83df1626179431f8af1159a2a1c43e8879074e0ea485a8a0d080142d62f28d75216944be1cf818708454496892912da24e2daa895ceb70b721a9429188eb2253252c0b38188a24f20d45b151259b4a2d82200c90d1932251428f902c82db10040b68c0881d303a435251218bb22fe20b6c401168205b4200908506420cec19c912717f60ddc7d78b7b180a2c8441b912522464482893c40117f605b419c833306760c8418e8401210a449c41b816d06761004602512787ee0fe41ef837710ea30148918e6714ce284456d8aff17ae2dec5d68b21224a430c2e7901917d1449633890ef1fa1448e31f8bd682db10045a0840117f610041bb90851f5e05b27ebcfeb0d4a24340a08fd682db05b4551c84117f905b616583a502da2a8c56d8aff17ae18fc7338a5d133a33bc1bf8895112e0a6c33b90e8a243399c88fcd83112d05b6293816ca18f2f743e28be08a4f20d45fe416d97ae0fdc1fc90c70bca3012042c16d010a048a200c4010a4e446288ec17718d9446e0b790fca2332f9c545c8411845149e20085271515442e86a8c1299cf0b2c1d28e6710f614946738961027e05241c082ed21f73e944d050eb85960e94733887b0a4a086c4b0814502923dbc6a480fe92c3192c47589fa843706f480b827312c2086a545cbd911c32104605452788020b2c84283a506ee3ebc2938a8b167a2bbc54188e121f6225c5388a6f1f4a34644cf8e671ef621ec1c0837f0c8609b4482892112aa442c19e826d222e02a48755117801601fc0df82f0a1f7442c7e9833d21f62c42470ca8315de0b2c1d2891511c2225c5388a6f1f4a) (ReplayFast.packedGroup 6 0x191c3c1878491e346748cd88f0a33b3c2c57348f190e2383c1fb83f9199e06ec80b82cb074a0bb46728ff9233a27c47858be320e223c48328e67233f268c534519d85960e941768d19133e399c7b59064a26f0e9443882cb12fa34144ce8cef14d2225c4498e0f1cce21ec8aa8f0b0f7e30c43c0878b15762b9c5858fef027e44da8cdcf0b161540fe1a9903e93af33fc4eb5199832a1b026edc3351bb545b61f3916ca32f137c23584949cf721c46368ff91cf546567ed88949be300f42bc80a306720b2c4f389331f4a25ec2ca80fb05de37c480b847908c203148495171866645c28b1d09122c5464e4a3818ca323224c70787c51849463e38e8db0a2c7458c83ad075169d0de61bc8894a31b21c41fb87b18f8e22523d7c7af0f61462e58e9189832a0d4c229518781f6251c0b3818ca30b11e42695183867645d28c0c1950c0638aa813d16f204e30dc8b88bb8a04f45bc785916f10e22edc1f3903d112e29c453b8fa5204d45fe41e8bdaa2fb1b244db5163a2d2458c8729086a2f701644ee50f185960e8c8785169a2d230e28bcc5ed10a145de301902ea2eb1c8c42751738bba440a8b8c87107ce45b480388968b6b37c401e901710e219e48b888950f8e241c636894b200a06342ac85b501f945c64488fef0ab21fdc29184dca2df0cec1998bb8a2db0e7480f516b8ba621045f0516990763072813c8f7204d459e0518594a2cb17fc63b502197720e748105027986e409c5db5163987a30e4872c33b1e1505b60b690e5224d39ee3e382a71cf5458632283a910f911fe23f89bd120945561d391118f1a21ea753cd7513ce3a9c83c40e994e229d44f38d7514223834074907882db455443a90e502da444446742b5921a24444b9895d056a404a888cb6b16664444391916116b144465b58b611666213c6d0884d1fa60d148888b5aa2c32dac599871916ca1f645998b6b0e323efc5b2515984ea21ea15ac2b504e60e9c43d4fbf89663efa8aad0e516da20cc8aa4e7b9cf622528abc0d10b7145568728b6b16c22db441e8b5b166605b48aa8fd511862da438f8da0a2ab43945b58b6116da20f48a5cda516b5446e303902ea22b1b340ed86f6a22711b42958494a2232c4c7918db5a062036c2a68db4a1cb001487251099c9a1a9a872cc2316a24394879c835187d43b68848e66a1cb305c19d8da52231438e25184d2a1bf0f8c1f28c6ea18b20ec62050bf8ab6148c3fb507d8d9e238a82fc49f22a541261498218a05b451c0c54ffd82e23f5a786c17121d111a60d68468956b3e94176491f9a32267c733887b210a0e043c5813f12c1245605284791fdd01061fc83f7121a276432386491fde44ec3c682ab0e42157c3fd40058082435400248f185960e940f683f50c8e19247f780090b1a02747ef90788f0b24244b883a5059643122c1c3a510e2341453484fd9cce21ec32386492235091e3c587f681370fdc1fc88711ff23fbc3c2906480e73dbc4b04041800a433485f83a5000a21c4165816d0b06010427e88c900e6026c31f8e6714c629745348e2f133a33bc47b8381112e355444a81710ce240b47eb807715ee2ad4123409b80e621c45d483331ffa245444b8d55222a19c404d4073874a0b2c478833910e22ea40398ffd112d13f643883a5059613f448f86710cee19cc786863f1cce298c52e8d191c5e33bc44a902d1fae2bb457e82470c120c84688502d806a00dc5648ad9061643bc5674fd7859629744ce837f05360e045318fa5226a01c44838c6d12e22504879857d2162048c0dd90f09e1b13f448f86730ce221c404d8321122a445248fc871112e29bc68c915689fb21c41d282cb09fa225c03988f18c7e07b434bc8f11ccd01ce19c807310e20b2c8898a9b15ae444227ec33900e60b2c88983a514e229bc7d28d19133e44d40f68ccf202e399c43d838106fe2f840dd86430f06082e48490fd12e23c32020c3a505960f7c1fc83f707ce01045d48fb715262bdc569863f1cce298c53389e71f4a28440f68b1904163fe48708fd70ce219cc871420b86b6173c80c8baa83db0ce46ed404187ea232402086710ce607b434b809b048e082c5648acf21de2b62123caed15e643bc57e420b87ea19c4339904905960e947338a631f4a44d452e899d14ca089c73c89e711220fdc1fc88711ff2244449e891f041602740528123070a13f43c682ab048e1fec85888e30d3625ec230859089fb0b2c7338a5d133a21c41d283f9014a3fe449e809d02460e141fb89071296298c7d2913514ce2844532822707ce13f481681ad0b0e25ea824cb85165643bc5f9420ba26a0bc4107820b037642c42c9869b0ffa456a48fc2cb074a44d44388ccf05da405c83881bb013a13f234bc63f013507b61d282cb067201cc0f68ad70c7e028c733821791e20bb2039cafb0c7e028c2f3807283db21c4165833922260e940f68e6714c6299452e8fa5044e267489a8ccf05da405c87241ed90e20b2c19c91131122190c31f8697153643b45f0404187ea455483e915f22ae299c50890df10e229746778893133a298c6ba8fa512c60f9c1fb83f507f20e94165904900a6015c0de800920be3f5c48f809d0bc63fe44768911229224f44ee88fd12ba1a9c09180410ac20e143e282ab0fde091c0f68216923f0f9c1fb83f507f20f7c5bb8be1163a1f147fc88ed2292)))) (q (q (q (ReplayFast.packedGroup 6 0x37c401e898312fa26144a78a6314e223cc4f78cff112e3ec444985b70b2a0fe41fb83e70de2131415a4467874a21c4165869322b6119c44b8a7114de279c7d28a211a32267c89a8e6710f645541bf83810f161e0c09f87ed11d6242464b8901128225c44ed915f122a06b412a904300de1f1c14b897b0246003404e89430e2a1bec73d855f098213242ca41ad9f4a06ec0d682f10b1225ea48ac13f0fda11ce349896084170b2c1d28ccf037604fc89a820a88cf1fb48ad915f122a11f452e8cef05960e945318fa5226a11cc19c831d07ea45c441a8bb1164a2ff40ca8467219d245643887ed19ae457c8aa8e6711e211f2239c3f707f20e9443882cb22be1fb42398a6314ba3e944ce8cef199e0bb480b8e0f037631b44b58255070a04ec83247ed906a2c0a239c871074a21ec3c1878b1cce455466b915f1fde083e1fb83f507f221c41658f6b027e260c4be88f3133a33bc1c288930f8a1fb43f4820f04aa25c44b6901300e1083e0dd81a70429026e14182c28133458c1d2887102da11cc80290e515762b9c585820f0b9a026c04c8339165a1854301860f179e2fd45f1824b8cf2092c52e8fd71a05092e2bc83a510e20b2c733887b22aa1924323878311d6241464b894118da46345388a6f1aea25ec4cf837f0702092c0918085001a16ec251891a8133439404d8b0b15ce2aec1d28871059624545318a5d1f4a26746778f0d199e0bb41c0918d17c606ec0b8809918d92456872809b16162b9c55d83a510e20b2c3498e6719ce19243238f0d12fa07b482d8b2d0cf2180c5fa409b8b9a2c2c5738abb0d26224404d8339165a1854301860f179e2fd45f187210da6298c53289e71cf244ec0208e13122a383226ec0a51fdd026e4488b0b15ce2aec1d282cb1952298c5328a5d1f4a39e44ce8ccf05da405c0dd84dd17c607b48388b2d0c2a2f3c390809a99532c2c5738abb10e21b4c6544d49814607b46a48dc2995317345858abb0d262f8c305860f179e2cb4390803d21d5083e6549021200a43941908b8706722cb45858ae70ce20e9443882cb180a40bc5fa8679041e29744ce8cef070222540908fd71a0e2f8a107d16f06722cb40ca8b0b15ce2aec1d288710596399c43d91550c761e2c35f855521f219244758c97128231b473d918d041e29c45378fa5133e0bc48738380a04332a480290e5183e40148728b0b15ce2aec8108a5d1e1a466a810d00521ca2c2c5738abb074a21c416586931cce21ec673878b0c923c344d7897d20420bb40f68097165a065482d81710cf205d41c08bf5134240fc717908ea0b70e9443882cb21d243f482d918c9e1b0e9443882cb133a33bc1c0918d1e1932a680290e522ae45ac5318fa5200a439419c8b2d22d629744ce8a651cf2298c1f38bb9032a0fd45c3889116162b9c55d8671074a21c4165902f17ea468487c8579129e32a4108878b0f1a3e667f790f1041e453a654c57915ce2c2c7fc8c0513ce0fdc1fc8abb10e20b2c34985550d7e19543288f9904ca438428d91a30b2e41ec3688ca8a1c30fdc1fc890d13b23fe41658fef0abe02942e890e0a34724f416580550a36165c04e9065024606b41c242118fee08443fd51a196162b9c55d8693008243e28cdc84117c545ae438916aa2af40148728871183e455c6828a6922d7399c8aa8b0b15ce2aec47890f8a2af43941d28ccf0376455c52e899d05960bb404b901707ce2ee41fa8b8707ee0fe45858ae7157621c44208be303da41c404e8b2d032a40fc5fa85791ff2253c83286cf11bd455e80b8b0b15ce2aec1d288711cce21ec7b5878b1fdd401661b9005226f1734812502786fe1d8c44a5005986e0cec60e8671204a213c3918719179a309c8b58c7717e53a6e4208c1c88e7458c1d28871059605b4813919b0b9a46848728abb161611cc44b8a7114de3e946ba8d19133e399c43d915506fe0e043c58783027e240449d915706722cb4301860f17ea2f8c4f9c08520f111ce8728b0b15ce2aec2e6847306722cb4301860f17ea2f8c3c2d1a30013160c2bc83f510e2224c70787c500121b4c04e8a631fbe27ca239d0e5074a0b2c89b8ccf05da06ec23984dd87ee0fe45858ae710e23fe404cc099122111ce1d282cb17c61e140f68bf50c062cb204ccb0b15ce2aec2e683a50c16183c5e78b2d0e42026480288e30f161564239887b1d3613728d0d025186d466e8b183a510e20b2c0b6919b2342225c5388a6f1f4a34644cf8e6710f645541bf83810f021e2c3c1824522ae0cec61891a58ef2152c3be51a187be0fd48d0831d06760ce455d8ae716162e1c5968315032a036c5fa90f517c6160c23391a394de346436951a187ea0e94165913705da025c7858c1f170e21045f1878503da2fd4596919d832a40fa8cdc3a510e20b2c61b833b183a21045f0919b112e29c45378fa51a320bb4812858d1ccd466e1ef83f5170a40942e985ed17e6406c5955157827e0b2c1d29135199e3c2c0dd8b0b0415404e4ae80332025334e2bc809d0b1a455a233c57910e20b2c4498e0f0f8a002404b809d023e3f7c02584bf0da6298c6ba897b0b7e119c66946d390e2399c8aa88f080133fe41d288710596002417881bb11e2399c53189e712f6165c23086d291e319243238fee8f0b0fdc80b82cb19ca0e9443888f114de34644cf8f0b1cce21ec5858be30c92) (ReplayFast.packedGroup 6 0x18ec3388e531ccd2a9660f8a83a2ea2f1a4f9ca631ccd250e19c8c1f109e214438787190bc213dc60c84b517d924e65c391891659086e5ba9189163503568c58b76804740945858339130a34ec011803d0a4a370c06a8145031a30a44a3871b0436325a06ac03d130a34ec19c90251b8603ec5c381790182115476682bd039d022601e83391b8603ec0a2818d011203544a245df8bea177c5fa491586722f8c2218bbe8133424448a80988da7194c36949158b9a24548128c3c922b44dc84346d3954a3af204cc3e707be010443882cb02da41b43698abd187a2ee446080990736340433385750f561af43638671088a065440f8b2d0f7e346c0f64099957a02643298c048da70f9c1fa83df06ee1b4c2c1891517122eec59788cd123f06541a9845705060f6c0b0815d0d8e047c2bb804a922b160c1f383f5107623045d88aad164a0f3c48a81951d7a246e2ba86c6922b3404015802d151a2a040ca8353023d1b4e1f383f507be160c36988c1107623c65d88b7f23122c92408c46b09250266460888b1a7e064c04c4785857a1152369cb8917762cbc46691888c1b0af440f42b58aee338204cc45510221b1a020c16d22c6001c5a58041013208442e68d7110a22c447ea82b51fa5026604c8211a19a2d3204cd10715962bbc1d28871059602641088a6314ba3e944ce8cef06fe0e048c6889502e21f0c636893d12d6092c17890f121cd08463388acb15062bbc1d288710596399c8aa86470c9223ac4848c971282255c1088fa50c1a3f4c19e8b11205e2cfc33c8c6d231a29bc4cf8381222e048a306c2ed0b1a2142108c871134229c41c0918d02e231b204cd10715062bbc1d288710596225c5388a6f1f4a35d468c899f1cce45541bf83810c8e19245a088eb121225044ab808501323f4c19e8b110422119e2e990788497068c134825481330bac0d18269037d010686683e716720fd459a8b4b169a010423388910ce20f9c59c83f5166a0fdc1fc8b4b15962a0c577887105961a4c125833d162240bc59f88ed138e441459e85d30af21b4c53189e71aea25ec04c884d097e1c4430690dd1c263f7c23084a90b7518363698a5d133a299473c8a631f4a0fdc1fc88ed13ba3fe449e83a510e20b2c323864911e2157c3c687fb04de099c2dac2f121ce0e12125c67107ea2cd41d282cb220e092c5318fa505da214405185d3162240bc59f45838bda35c2020cb4d07ce2ce41fa8b3516960104233c5cd10a20cf458882b58c2a0262020cb4d07ce2ce41fa8b35169621c4020833d1622441c1258a6314ba35d4677809911261efc3e28b47168a1cbc8a18705167e12742e9908284972b2c5778a830da5084659f867f205d06b60d281be8133012c59d91810e3a36c459f404187ce2ce41fa8b3515962a0c57783a50596441459e858305da025c0518b11032a40fc59f80098ba62142003d16302da1a4c04c88490012456c02081ad0c2e1834300861319b20b2c1d285cd122a21c4003833915922c7458f824b1635001e16583a50b9a24544388211000e298c52e8fa5133a33bc0f68381112a2b247fe4007874a0b2c73380070c8e19244be81ed15922c7c33c905a84230b2c1d28915042216d423341ad99ae1fb423e83a510e20b2c8af81ad14ba267467783811ffa22520d6c2b50642457c19c847d074a21c416586931cce21ec8aa86470c921e0c4758059192e24044a089dd0f0a19e42bc8c6d0f8e0a9c8c68a7114de29cc510897b133e39e41bf8381035a0a5c091800d12861c543fe86fb0946157a2dac3a510e20b2c48f42b58fda0e9443882cb056a11f466b800712fa16d2003ce670c9221c48aa8647121225c41d2887b0f060b2c4ce8cef1e1a0dfc8c6800704a916d623e8e670c9221c48aa8cd70c8e23ac50183a505961a4c0f682ed0b1216342da90fd20b619ec1c08039006a26846ba85ba8b6b21c40b8867902ea0e044d08e2f060a1e12233c9b122d90ad65318a5d1f4a26746778ccf202e0dfc1c0918d112a06ec0b887c304aa25c48af807084230b2c1d2891510e22c7456b8bd5177e1c8401e90eb14c6299452e89331f4a272c73c8cef0b690106004915b08fa1a4c23382b514c6299473c8a5d133a457c3f682110f1a1e2c16583a51f4a44d444880411f311e1686890cf0a4d0846448821100830fe41fb88ed140e244416583a51f4a44d444880411ff2279c438867b0af225ec48d851b0f0a165c83d86d1013a238a48dc3f707f224344ec82cb074a44d4020855f0e4244ec870478580ae468a233c3a50596335c8af87ed056a298c52e8fa5133a41c466782ed202e06ec04e83f707f221c48ae42b58fda457c66b86d2841f027487f420b90e22684538902680130e9443882cb08ce173430b860d0c02184c15a89150012225c5388a6f1f4a35d468c899f226a399c43d915506fe0e043c58783027e23ac4a0820b06722c744f98b1e80130b2c1d2891500120ce45648a7f163a1e1458f400985960e9448a88490d2633641078a6314ba3e94677847d03da2b240048b1e922b01d45768afb1a922be2107c871074a21ec3c1878b22aa399c10789151cce0e94438887b0f064554107878b07f245c447586d3129600d40198ac915b2063483c80fd127227e248acad715363fba15ac3a510e20b2c5728ab716122cac5f08bf3179a0ce40f680a30af2)) (q (ReplayFast.packedGroup 6 0x2a34018802b002e0054009802f064a2a245098aad237a1c3c38f87230e321b9455c8a2b156235f44018d8b09f146f67828a8c8b1f163c26951bb8a8e1c328dbc3fd060a05d444b5111876a4442063c3fd018e0c1285bcc63142d0ad61b482b49b1f00c401585770bfe13e2544ca8d006200ac00b8015002600bc6c782bf216e2aa45448a2b0e9e15dc11e8ee709e61c0c0fe50b79b1e005c00a80131bd217bc2f98a2b15021d3c8db4d8f864a005c00a801314a642dc6c78a98a16f005c00a801314a62ab4018802b0e9221044288c63153a17342e990b695130c9400b801500263a5454451b9896613ca8dbc369211d46d60098017002a46ce41e8a4ea363191c43c51af8b9a00c40168017002a004c31d858d0b4e293a8d6c83515590ad6016802b056946ae30b82b4a3530a5c48651a788be13fa8d1c3251b4946868138990a1ef19d487b518b819e16e28c4cda51513462452749a59512210c55643b991d626941dc518990822ab28aec71522b928662f68a18a2e30cbc785516d87820e428b5c8351579459e3fb884d09921bd28b1c405114d45763e086c911dd41de1f29076a2af21c41fc8f729e733ce43fe514f8ba638328a3c4270286108289fc8b1114544d628d851d1c25445e8838423028a050470651078296051c70650ff923e16ea87ec3fb1eee2252875c3eb060539d64388e74a1d317a454c50e78fa242ea872c8511485438632789f6a19f21a46ee508f805600bc84750b794a213d425a8ab09d3b00b4015811f023605e40608e9ca11f0afc121506d83ee1c2a810c05b005a00ac810506580ba00ac01782c50485416e43487c51dbd40fe251803d0e1e028c2ea8579130625f44c289cd13de33fc69d84db1bc2164c6e185550ce218ec0bc86c310c61afa813c9df1d8538662518e4a9c2315e42ea80a31c223862810c19b023d398e2bc8de11cc638da80bc7950eed404e2a58638a00b101445c88a69ffb253c52e4c9b8b9e15e470c8c9b1bc93fd62a486369fbf1a344fb4fd78f3e1e740324f9983c21b2c18380cd11c53c36030805f0f7539fe2dd8e7f0df13b363a584f89d7b12946374e7b8af217548b34df1825a18da4f5c5790baa028c4f585949bcf15dc27b4d6f8aee1b1a6a4c5d51bcd346e1828cab9956262a681c39304fa0e62673c39f14ad335e14b81a704a532a641682ea992710241c849438c6618e40b0852d00c924e61a78312923f00e464b911c922b0bb467e859291e31a4440bc7e31155127e182829d060d086e2bf849f0b75042e0f98359047d03563a48099808a13d2044c6c91925008e04c804102da008c04480d5226e307a06ac37710ea0f5446683f507be44dc5c380d5165a1854301860f032a0d4c22b828307b60584602856f0d02297a06acb0b157617341d283e707f221c416586930672466c05181ed12fa2614682899d19fe34ec5348e6710f6191c32488f1179e00f46e180fb031a25144a3893b192e021485b4089811201040b68377013221d401183d5119a0fd41ef8b7f01aa247c59240d5811201044a1816c811301040b68377013221d401183d5119a0fd41ef808901aa2e1c48f8b2c81ab0224020816d06ee026443a802307aa23341fa83df01aa086c025918316ea042c58d421b867601040b6837710ea0f5446688710aee1d046818a5d19de213c42887190ba6086c0ca86c70d8a058433883db11261ea47fa421b808e2c9c6b78b1e81ab0224020816d06ee026443a802307aa23341fa83df01aa012c420821a856b065408f421b87aa2ddc58e810b86a6065422b811f050605741ed40d5808205b41bb887507aa23342bb884116ee2c741a9819508ae1b1c141816107b502260b68377013221d401183d5074a0f9c1fb83f905961a4c073804701aa160c05181ed157a2b9c58589851a0a34ec5348e67011219245e785eb1b86451c0c640d586ee026443a802307aa0354420891481ab01040b680e7008e0ad454e8089808232a40b64023813201040b680d5021602242c18023183d02261f383f507be44dc10d40238b9a16141d283e707ea0fe41ef887105961a4c0738583014607b45dc897d130a34144668cff1a7629a4733887b0c76191c3c08c0511e218845e785a90cfe370c011808902f2165422a86c308e2205c37248f196162b9c2e68871097e17fc5fa85790b2a253c230847b13763fe2085c0d507ce0fd41ef804102da042c49c8bb1119a23c249cc583183d042e06a83e707ea0f7c020816d19ae042c10dcbb9119a24e2085c3e707ea0f7c020816d0216460c5d388cd0435042e1f3810b1f6e2c6419d884f10a21c642e98bb321322eaa085c33b01320fd41ef804102da233442788510e32174c67381952312114c5468b8116f232a40858d649a0705b402088cd0aee399c31d86c7032a339e54080471951335e06a8099074a0f9c02082cb02da039c2c180a303da2af45dc89851a0a011c4668d3b14d2399c31d8ca9179e17ac6e181790ade1b1a06ac16d01aa335c6738b250c1e2f6a673c5cd067233864288c1e99af1734420913e954b1f4438340d587ce03545d488411761035604c83e707ea0f7c020816d119a0354478894381ce0ce40238aa50aee250a06ac8cd07ea0f7c4208a9d16ee03548c48047122a32a646688710aee1d0427c86dd091a206441187bf057a01940c986c70d8a) (ReplayFast.packedGroup 6 0x4c7e54fc380263f0a560c0131581007e009801e8f6b004c3da4ed980263b627c4c0131f1137360098dcc9a7f004c69f4d018026340264fc013193d01960098064994b004c65250e582c205541ca50e18c22045a85bc1530261423e13d825ca0cb056c0cc4ac5834e07a2556c67907de2262550c6730d4527de1d7888081f316e44fb80f8953b0d442018ed4952b1d3443346978d2e333a009c01315592a1640186c295031cdc6ab4a7d83b2030418d4a1b807a286a529c59d0c6529463e48e8a949b12c42794a2b8ade206250dc4a109b1285e0bc8f36856b18fc67f882f1bc9042e1f78c988063128c73f402b8c7e384a010c50f0faa1dda00bc73b021500562bc85ba8027008400b80150026210c41a8a1b148629f4529802b006228ac18e833706760cf418a8a4d150a2a0406d81f3056a316c50b4a2b802e00540098835148629f45298841153a008454a85e90bda174c5158a8114a2426485b4a95802e0054009883521c92a4636586cd11c528663178a138aa21dda02ec7e10d1e22aa018c02b002e005400988351486210454e802106260c745508013002a005c015802106260c7418d88351486210454e80db143100be0b4816b112d00ae00b8015002620d45218a7d14a6210c50d908f00622a5419b802b1e16284a015c05d058a0084015802f20ca0c3411e4031805e00c484786e50f020f7c00b8015002620ec5258a7d14a6210c50d80210056101c2018ac515223ebc1d2804110f60d4452e823f19de07cc44a87c5142d423e00b8015002620d45218a7d10822a744218a1b00421c3c8478a4d080e100c5628a9100821d24874884ca11f1c3c00b8015002620d4521884314362aa619b884e94fb210454e8017002a004c41a8a4314fa2aa4550c009154140864558805114d2aa65548a7d802e005400988351486210c50d83370676293453e8a84a02b0d4c7efc0db1ab12aa600b8015002620d45218aa910a13cee06d86031a813a7620488aa9553210454e8017002a004c41a8aa91485286650c88509bf30c6c1a980e09bd70abc1d78ede9b1f34644d84abd86a606542274ab990da21ea554c5e90bca28ac55487411b1d2a660fc831a951b21ac43e4a8986260c6c06d837494f322f453c4a7d80420d443a1908e94f3101c4524a498f821fe215ac5cd002e00540098aa11492178415a8a8094730a7451c4a4f835206841754a3985221082502c07d191527de0bc8dea934b21ac8be402180422692485c55d0ff91fd61d59014820f0eac175826f0841016e04e890a8043004c00b801500b6293c0108aa1020e2aa441b8a430bb2438202dc0211542041c55485cf21c246b455e402d8c7e399a010c10722d62a045448a95151a016c018802d0056005c00a801303361fd456283eb0042293c2fe883d0b4e045c525863b018221a4748402195122a54546810715520c7c00b8015002600846d28a4280432a2454a8a8d0fea2b141f5810700b6066c8b58a8105920c7c016802b002e005400986091066045c52580c100420c123fac017002a004c7ef87f5020e2a345448a95063e2aa400b8015002620cc52188510bca46ca3faca89020e016c0cd916b15022a3454a82dd00ba005c00a801314960f743fa89f70b9a182462e8a4293ef2a2454a8107155245ac5408a8d063e00b40158017002a004c8108117018227dc8c48a4293ef2a2454a83af020e2aa48b58a81151a0b2418f8017002a004c41b836f153a284c31f89f71bba21ac1828a391c5e35fc4d9901f14a527de164831f14c629a47d28e2f11ee0bac6fc8300820f017402d82dd15122a641ee8a79158a004c00b80151e76294434381070feb2a2454a8a8d00ba005c00a801307be0f845028391238622aa083c013002e005479d8a5114f22b143438a89152a2a6452583af22d62a043018a8d05920c7c74e89f71a82170c0608107060a262c7178d191a8a26cc176842114fa22046e78017002a004c45b88bb1486294c3fa884e94fb2a2454a8a8d0c7646bc3608c5d116e2af253cca89152a004c00a80171532292c1d7916b15023cec5288603151a0b2418f8a7d14f200b401583eb10d2008418280c1022e05e421189b3135e3e9467782ed112a46dc03e8fdc804321a41d78a7d14f200844c58e2f1a3235144d98a711e02433c17591c90846225c44a82750a4a051414a816b19312a660098017002a3cec5288a990cfe27da54cca89152a2a348b58a81236a004c00b80151e762944301831f0b862a6450b88331486213c74a8c630e1e28ac6c78ab8953312d454c8e9510662af279dd1ad1e75473631d86c0a3970ebc1f582c9063e29c453b8fa51c5e23dc1758303040247261d78420a38f097c1cb51c585920c7c1f480cf0609424e0de9092a0df0eb483751c38fc2097a8e0c7c31d153cee00b80150026290c79d8a9d0ba643865468a89152a0c7c428464d91d627ec3264f3ba2d62a0400b80150026183c8708f3aa37f239c44b516b8026005400b8a89152a46b4521916b1c522a728b5d16b1552005c00a8013235a290c018802d13ee193c2d385cd1ae145ae00b8015002646b46ec8a4299ff0ebc051863f0bce0bb44c28fa519fe298c2c988271bb9131e2bc85d5014627ac176897d130a27bc69d84c695132ab4544916aa1b3232486c51bd842e21ea544ca8913492ac60fb870c9513))) (q (q (ReplayFast.packedGroup 6 0x2dac9718b6925e22d949738b571896317442785cd0e3a4bac5b152e79146449c5b588bf25ce2134979c70f0e3a1c142598b58a5e3449c5b5871118c6213462588bf25cd4bb68938b6b25c62da444f92ed0a8a1f8c5b28c59109a4b9c631884d0662173458992ef832a1b12976d12716d64b8c5b48b571896318c62e884f16c62d942e6871d25d721045ac8b5b18ee4ba60048b5ca5c71f6c97152e796c2449c5b585cd1e4617bc2e184b116b14b8e5b692e325ce449c5b588a3117a2d4c62588bb16c22d8c420914aa5cf1c3c45188bd16ae22ec5b0912716d610245aa92e516ca1c5c38c8b6316b22ccc420856d16b6179431f896514c6279c6ba88511c520c74589804525ce13dc279860708e2384c5ae52e7a24e2dac5b085e5093a12c42a38b5d0af2453c2dd809701823cdc5af819b02b618ba972c70f224e2dac3828d5709662ccc3918b58a5c7228c45e8b5711764b8c5a9912716d6213c42683430b9a3c8c8178b12a5c7228c45e912716d6312c42752e18fb6228a96fc74f10454b7602284f0a5b70af422c52d99fa6214a96bc81b10320af42ba86d31a02222a91cc821103615543c092390d454b565378c7aa5a714ec78b52d187ea0b4418552cf90ba215c35e4e5590d23952966c16d16a94b2e13c82c0a5931a3c5af52c7848a1db2962ce751b06483a961c1f1047d4b062e79236a57f20e45b152bd8a9a1c1295dcd5716a54ae61438390a56f19e444b81730b7d4ad63408b5ea567360c64152b18e9615dc30990d90d7a0db41b580471d9a13dc2358dc6a55f1d2c30984eea24f20e489352ad96aa0b445a952ab8af24aa67fe8878a54f0c7c1998b34a54b18e431792a382aa04c294dc5c30a4e151c94d52a180be19ba94fc0930261448e8918bfaa53b036405e811ea53720dc41986390c5e0554337853b0962424441a8c191816307423e8bc723e2306c2a78776a53314fc31c862f02aa14cc337529787ae18e43178155252b14dc3375293a1b6392a0cec19b033a055c022811aa52305741ee528f8af2173c7118831094a264c65d528d8d224a2e3f088a2a5131a44943c4b10b8503e616485790196028c2ea83231962262c4c88cf91a76277c2c9863b01f132ae6558cb0a50b13d427b853109311a1e45b8686a50747c460d46878c021a1c45192818a9e170a93fc045048549f602282409fc320ac7f049a7875e269a011c2dd0045001e0ff800680832234020400585ba0012899c58522654836194920c9c230b24708527b82a201924d3c3b7134d334e0518cd2804707fc0114007911a001a750c86b1d413af601c8ebc9d4f1754753404185ba0102842c86d210900164468004a267179c8994ff790de3fda815c0372055400e38b9002a3cf14048f34e11864638428a4c075229140d655790349d9f21c47674c8390e2320a67fc33519fd1fd619987f4a2c321b48b0515590da4552820c5e320813f062a88fc09c0b1b24702525390da494a70cc7131c3149e603c911ca4ef00e488e4fb190e23ec2768c8711da111a61368468a11f06cc84752758126037a939c4f50a8213e2938c09301c149be0578094a4db17946d6526b904a224a934c1b908e21b92933c89707be343a7e7c3f51f9d499631f8eb69c870c7c72152638f121e1c64c4e598aba1c4c3e08e591c3149863398e0ea4bf1024189525d81b60d3418b525b803604c292cc60709f140de3909036a4af21b41d291bca4ab028c19182eca4a70e9443d525183660742927c25b0ef149360f78312a497006405e524986c6184405b8efca48f18b41c9524585920c1a921c8b3081549062038ed2a47f0d1442944478592111a91ece57112948ee31f8ea2a473393475152378ce615e431f85b71ea63a8a91ac1d7036d0ad619a82b4a167173c859523394e235d483c5231848609040d881d4a45f0ebc16482eca45b0064098522b912e05cc2dc522990d2278c4f38cef14c6224c42687e91d45489e1d992258c9221f2911c64708f21642910c4710b2d487e1958308a43b1e3415687f8a4371e043bb52198652028c1d782c91956483290bc7c707f63be290ac0a305e5484e06486790b7148465388892a41f21b41cf887aa41b0fac658520b8a2218ba904c04301fd31863988c6093d70ce44f5520789f618ba902c9450315480e0bf86a4a40309cc2104229863608a418a51ff825e0e5a8fec9db0ac1400e2ee90029d431e0c75051fb944629cc75251f98af2400a8fbcd8f084547d631f8e6aa3e704bc31b51f19d7218fc51e8d191cd547be79a81f6a3db209c44951eb823e047404780e4a3d31e0440e51e78f3a121c8f2c7770a9e11ba8f1c40323c6054463e51e39086017c201834905ee0c4c1c88393036a053c0e8821d089d47861cf8b70a3bf0afc40d51af8e6246ba8eecb71174a3a4c5ce51db84b61df28ecc3c3078a01928ebc2930f610ea643c887d0f160ea448051d5877e04b40b151d38a76058403251d1829e04ca8e7c5770c161af24d3c3a5076a0ffc4d38900a3870afc41151b5a36a21f434ac69510a146d653488f710a21a7421151b3912a00bc14a8c6ca35f1cdc3de51ad8aee233436351898e0e1c1425781f5003d45f602c8a370f1d3fd67fa8632a2d70b2418f8302a2a7156c31e8aa0a1d3061432086a4928711748a940138026250a3d7c0130f5d3f5e0098fd69f97) (ReplayFast.packedGroup 6 0x11a7c3c3c71f0d4d1e9a38b1906562c529a3c34306622dca9a2c1970d8d4d0e4398b94940b0ebc18f82c9112a29c45378a771f4a38bc68c88f706060c146ee8c79020e0bb452781490a4a281273ec7c91cfa37f29a0c54f0e1549260bc9248a67f07d40f7875a9027204c360533d877e0ef4032533b8e5e35f21e4c3c9078e019299cc40306254cde59f83411755480613b9200a66b095c1c85333968a1c6460c533184ee0ee2997d32d184220cc60f532d907620d461e532ba24e4ca65b593279086307a65ac57b0afa32d2622c5cd0bd231142f68bc1163e01140ca836923d54c961c8839304b24c8e0968064a6431cd43ec931f89661c2298ec65b0cae019298dc28703a94c661ab9018a62f30ec1f58bb6a62b05841ec531385160a2417b53118e7213cc2778619008d2a162e185cb0c0e037a400c80115094c3e385854f0e0d4c362e68c5b0fce21245d98851066e2134985cc592613210c62453079db61fda982c54b260718e4675862f2603055494f52ff97022df45c38e3f17094b4e04780de8ccb19843328064a4370f7c61c8c4110e22e8c4378c3325f62d3c338840317760abc2a4854d25a61c3461587c50e2a22645398e7924361fe2969ccc903f224dc3bf8705071e1b549698636a5fb175c6f052fb981221a460352f9987221a461d52f584ba1df28f6ca2314e628944ef87c50bae19cc8f68de0a5db078438d86f8952b0dac4648a948a1b0074286825ea5d71cec3834cd58e7a335295ec6c1101a1afa95ac78316cd44c60968396828f09643bc40a7a24e2dac053814725d62c4a0a3d12716d6029c0a3884f0b9a44c45ac92b5250e4bb295ad12716d6029c0a3884f22622d6438785cd0aa23f3495e804516ca1c6459951318e1e1c7438b85dd16d22d946c98b5c828f4b248938b6b25d62c4c0a3840f25ea4b240a3840f224e2dac9758b130b9a36749764147a24e2dac9758b13063a173495a8fd32262051c5ac80450962170c36e8fcc828f449c0a38b6aa56b449c5b592eb16264ad497acb590bde17a42ee8b6116b62d74979c68520614ad68938b6b25d62c4c2e68d9d16ba3c8c2e981950ad62d6c95a86bf0c9e2d7a6cec0db1b394bae2e685f30bc217d45b08b5d16b24b963429286a5771f245b352818e9e49f2898c5cd16d62d7479185dd032a2d646a6c04523d51b763a48b62828f17a489840a7a24e2dac9648b6f07be213436e8b611a9a1efc0538b6918b22d8c420883b16b62db477c863f14de34640a340a79a9a029c5ae912716d6213438788510a9e15446c9854b0b96170c5b2871716b2181c589834306622d5c5a9840301ba4a945af4d4d8dba2d848938b6b109a35345b28c590e2e4bd45ac856d25e5067606d819d023935360538b5d224e2dac426870f1ec51b760538b5d224e2dac426870f1a9a2da436e917b9b262d9236ed12716d6213442880a716ba45ec6a68b690e1e1c5c38c8b6316b22ccc2bb85ff25e61b7427c804516260d0c5ab82bf1dcd45ee6a68b69224e2dac34287d916ca1c5c5ac85ff250135e61988b529a9b449c5b587e70e3a31645ac87258bfe11763428c76814f449c5b592c916de213442883df1a9a1efc22e8b6522f62d8485c8b6d1df229bc68c80a71af2051e73587df16cd029e8938b6b25922dbc1ef87bf16ca45ec5b090b916da3be45378d1914e235d44f3886915e22a1c5b487d116ce2d8c4208d7916b621e47068e1310fa15e43c48787028e241449089bd13c21c9426285bb00fa03ac053472588f61c940068345014d45ee85e92c916de0f7c3df8673113229d45088a6f1a3229c46ba89e715e22a1c43491310af218fc2db88790b261644351887d0a4613143f9856104ee051c8bd445d9a9a1efc8938b6b25922dbc42683df15e22a1c388871716c6210441d8b5b16da15e44348ef914e229bc68c8a2f08ba18fc6bc8b6088bb28844f388790b26164443e852304ee051c480890500b225a44de8a3708f61e3c367907b08ba117c3b986fd06f6335a6bcc63b16be1a046604d4da24e2dac9648b6f10a221341ef92eb1a9a1e046bc8b6125762d945b1884110761e4c3da8b5b16da2d9c2bc886914a21f243648a7114de25ec68c8a2f1d4621ec3b5876d0c7613ec1bd8b5f1be22d5295dc70f224e2dac38292bb119a4b947e992f7857e150441052bb98964aec7ea4d799a9a1e048938b6b25922dbc42692eb0e1e0f7c33992f516ca1c1424e92f716da20f43ca8b5b16ce15e44378d78a5ef12749648b6f246e44c297ac78125922dbc1ef8b63108220ec3c98b5b16da2d9c31f88691b0a29426a6d12716d64b245b7884d10a24bac1ef92f30aaa4bd45b0867316c6210441d8b5b16da18fc43486a31a9a355297ac70f0aee2d6438b872316ca2ccc6ab8b53189623348ef52f3a24e2dac9648851063a21343878819103a10ec5ab8c4b1faa0d0c5a982bb1626355c5b2871716c62d6441d804511a6185427c848d0dc6019411f819106220472975d12716d62da49758c58a5934b2485c92e292a325644a852f18656318a973c32b109d4b8e973840725c61f8c9728b57224e2dac426884f0b9a3f541a18d5716261cf48178b590bba2d72971d2e7080e2d5c9718b69224e2dac5b28c5918c621341a185cd162640bc976cb5d0ba644c2973d2e716a54bae89392f316d54b9e97688a3224e)) (q (ReplayFast.packedGroup 6 0x6438787351c1603948708f3d278634646108f9f24a62e62a1cc01d0db2125250eca1d1d7150de5b28b5d16ce38645ac54238db2508aa1ac6bd087a1afaa19cc29169a2e845dc8c31187a21cc15787c10f063b7a0abc11b023a055c05e54318d921bdaa17c57917d62fd45bc91a316b950b65f0857917e550ae5ef86c917b94d76203935ca8532e4c2bc8b90a84f13a426f85c2a84b21e49ead3d517b5508e11a83d70032007424c8061026218da31ac68f0c6950361eb8636846b1b64a068837046950769a68a71112d4d3651085a598362fb460c8bc70946381211ac2350e1e4d3434586810b4a1d3ca07cc1f189e21322d2d40d1fea4d343878235281e1a2c34085430aa204b41c785a50806307c4229038a83321a44378c328b4b20f400e870f27f2018c24a84eb108a1694a0c534d846a50347fa838b107a503c096838f003a0064387862f0a06151c2a5853f092a019427484eb0e9e507435e88cd269a071ca10cc1f283f3f54427541d80ca007424a883d0b8621142d294190806506e81c8c1ea833103c469819b103e0a040db831121c23cf4a0bd409183d448661f912110995056a098ef89f3b3e74618541398361f2460c540f9fea04b400e870f0d1e31fc28185470a7e125427484eb0e6a1d3c2e1940f282322ec35e540f80321024072801d092a10140cd88450b4a438479e93fd183e2d147e990b4a81b08d400e940b0e961cfc24b540b8db2501aa04cfd510a9501e38783d70c5e501634594038d02500662193daa7ff213461e53fd909a30a29fdc84d187d4fe616088d3103d4eee6068c291b422f7211ad3bb106e08d29f6cbd127da30e28c8d3e7183a308c8c88a711442306c5f68c191c322f1a9fbcc4117ee19cc60a53f5a7b22fb29f9cc0d0ce62fba9f8cc3b17e619cc6084235a77620d411a53ef89462fc29f6cc4117ee30cc60a8c2b23da38629f4cc3b184e39f4617521b984e128c5e64235a77608d400e84710e1e12641eb849700c614c426f87390ea2486c9f153d190de39f29e0cc1b0d92306290dc6810d16476c31b838f243620e40eb521b8ce21f941ef81b703b207ec2018833224e4f046208c331856486c73e53c1a7ce4f0460e8a6f27a246449f2d3e517f14f9e434886b18694eee36c93baa7974f2c61b53e5982e49945f353cb98622f8c9e58c12a7c7476c9e9c7e50aa54eee11a801d1fea4f94281862d0a7e125427493d30d7a1afc21e93baa7a73fd41c7838b27ca151c316801d0a061254096806509d2170c275854b27c61cf49f38f3d27a64fa29f5cbf50ce6304a9f4c28d036e0b1c219843903ea47aa9f3c70f27b54f96317868b0d024f829f1c75503820a3411281b6a7c31c3c9efd3db27bb311c60f5121982e448461f53db909a307a72ec7c31cb94f663398c0aa7af2c949e18cf91a4e2fb29eac63f18154f4e0d8870ca7a3278c6778c2310d2225a9dcc57917d908d600e868f277208d441a801d0d1e4ee411a8837279f1a3c9e6c3d70c5d176e9e693cf163a176c5ec53cf8b9e175459153cd97d62f542f38b1ea79718fc75053b98c5e140c9dc42358db208d29e4cb6516ba2dac9e3ce6516b14f1619b90b4846b08d41c58ff4846b08d4347862f0a96228a9e0cf9f27814f0e4c5884d170e2cb42238bf4a78334649de93bf90d6306a9decc7910f22ea431f8bae846b1a3c2028409003a006446c862f0a06151c29f83d7092a3fd430585c3108a1694275838f025a1afc0728065032e046c1b8823504660a329ddc503003a4ee442b88d0a77320f49dbc6d9093109c61388960a76b01942848fc2a263476489853b3812603929d8c06100c60f6a977c8cd25dd4ebe2f285d3182e19fc5fc43f387e20fcc63653ad945e287a6a1c33d1a854eae0ef87cb0ded246e466891aa5271b2494953a9993e0f3c32f86530806114422a835303314e9e24084f30a5211ba9d2c1c3258536de2bb8db6a6fb07c49be53a38e0a1c3439881f6a743072417b539f897a170a9cec7310e0d407e1a0901ea7370f5c279539981462c529cbc7831bd54e565a1871f18214e4e188870ca7230e94929938fa33e0e029c6c0db27170d4c18c53898bf24a1a9c3c73d263f1f8c98f53858976007a9c1c69126e94e062f685e916354dfe1d78422a6fb1cc4385537b8fb21c329bcc40307254dde0f98737261d4dd606e85caa6e7208440c828505814dc64aa8904a6df1ed440e536d8a224bd2963d2c707214dae1a58ed4a6d30abc76f536782b2065a280c5010aa614c423753658e3e2d1a9b1c241058b08fc14082c4a6c30a04161535f85823b029aec8d911451aee08d8115029e066c35d88a2a6b7210c6114d4f9a9e1a9a9acc5791c454d5e3e6890ca30b44d48c2535586a63562801c7c90d92400a736c5d910d218fc9aa887d001219cc20a841d1cda35529aac63f10d219cc52e8a6719de28440048d5508321a929a8c61526a14d4e4268ead1b4217342f48bed18164b945e3535181b6365a9a7cf3b16494d3603281330a1e4d2c16387b305194d2e40a880b051928161e683cb00c92546319862f025a14240324201875e28e421082eb020e08040f48951037d1bce43483eb0de61b2c5025141875e21a44d98a6314e247242118f011bba09cc8d98145228147361d789b314c6108c6ee8179239932ee717897b0d9632ea9a4c35b06b2) (ReplayFast.packedGroup 6 0x1b12a6dcb9117ce01045ad54d98bda174c58f54d7873e2ee2a6ac2d122b9534e5f18bf5170e2dac07c8b2ca99f2d3461b8b6b272e2ee22fdc5fb046a533c2d08dc7003a3f02a67c2350b42533aa68c3a5073e2d5a9ebcb9912ca2ec22fdc2350b4217ea951cf2327ad0c36a2a830c8bf708d41eb8dc700364a8c2fd863910665056345944c8bf708d429b849b1b8e0f5c31d83df0e1e51dc2fd94d1280a1d2c39c8c2128aa5052a68c235299f0f5c6e3801b299b4a8c31c541590f229746779415184517ee00d92a30d1e18e2186cd1910f2308211ac6d9061a17ec11a430d846a0c341eb877d071e18da11ac235061a3f044c054cb985a318c61d54c996fe0cc4592430d8db20c32a63d493298b38b4528459f9966167c31754c38a9247caa60ca4f0401515e5d08c31187a30dca2b8b6aa97f30fca03884ea97b30cc5c48c2b1d262d3aa5dc87d0c7e2f7c7ac8be0a97330d46208be717a630ec61691f1182d4e461659390a96f172c2e1860924e952865f18c31294230f28eecb9b23ba2cdaa5ad48d177e17745ea54b38bba174c5df54a3a9462f9aa58c52b08da124aa57cba1186230dc5b582cb0f064e42a56cba1187e01045b554ab982230346078b7d29262d0aa54cba116d60b2c1c054a7972652960208b5ca9472f4c2e88bf8a9432f3c6098c2923e230daa4fcc3f18622f3c5fa8c2914a2128c7168e04a93b2e743c18b9ea92f30d43c18c3aa8f32eac5d38bb31c322edaa29c2cb073a0e027edcbe3174230c45fa8c2916d60b2c2bc86c91fb62942a1acbe7177a2fe45b78c3f281b0cdc00453db822e0c3c08f53c382da2e9267bcbe716de2cc4215c583187d0c36215830d0bf708d47fa812f0b3e18bc3878681106e1a2c9ed801f090650ea2cfc46d003d0c36215883d085608d418693c30b3e10442fd86810bf61a2c41b93e08bf717eca0684e919ed5036317853f286917ee387940d0bf620dc9ef4c47988e21322fdd3cf09d217ec3a9540d973218bc889873d108a05b295dd2bb16c9501e5c5832516dd167e2cf868108564f0c2cf88cd239e33de889862e989f0b2c4ce8cf68b3f0c34208830d085608d42cf868b106e1c3c8908c1f109a313c3a7884528863c8a2cfc8370e1e167c8908845014e18bca21874f22254f5e0b6884d1741167e2cf93cf8b8a170c06e93cd896e007a9e1c30d081922867328bb2902b30cc3e48c2a861b1a3c2158ff5287e51dc11a83df0e1e18bc295854b08da14fc2a38495003e098c27484eb012604ac2e18065108a20dc05388a3102a0c3420588bf086e10f408f8f3d28a64f0a186d43f080e4d7435f81970d760c34a3c4815902a1d3c45e81d307aa0a32215c3d7281a4f349e78857281a0f5c9e6862f279e20fc1ef84710e1e501c5ed88a1080610ac462843d014e18dc772868b2766310c9eb811909d2186a450c62f279e228434088d6a80f50341eb93cd0c5e4f3c4508671107e08d446188151182525c31b868b071e0e2c096940709021d3c032949b83a60a32a03cc430e1e501c9e09451109a4ff45f18c31179e2fd43e491f8a8e315e47405451987e505e5fc8c2d1cca2f4aa03c70f0e6e505a9e7d45111154f361ef93cf288a501c9e686710d0251c2558c73b156152662f18beaa92f0f5ca4ac637283b04bc00f5407a80e4f3ca2283d707be1c3c3a587330c5e1a2c338941d1845524e0f0808898af315c5c3831f1771315e6258c56a9232f9c60b8da1187d523e426948d9d5a17a45e0548b909e307a215c4370856222aa06c3d70e1e4f3ca0694670c5e1a04a0294898ea2521e41c9440a90b36945cb548389464d62a40c8c3103d51fe5fc947d9d5a30fa92dd25b10e221bc5ce525b974a21cc61a43d3911620fc1e9815324b61262a1fc091287d51eea318c1ea8f30d5c3868754a8ef3ef45d18873186551d6621884d2797310c5f18c3d17ea15e49e55473812649d4a1f811ea8e3308c44b8a6f1a3230847cf9424a8df3e7c43d546d97ca368460a546b97ca3ab45fb5469979617a45ef5467892e126c00d8f18a8cb1394298849aa8c736846055353a6a62f6aa30c4df08d6125aa2fcbb1075e2d8aa2ec1c10519516e5e88c2b1cca2fdaa2cc2af1761515e3c19252a8ab3e7c61054539a3230847cf887b17320e945b15451871618daa27cb451832306c5bf8a511c5a3a4aa26c70f25c551169f39444a89705b481c8ba0a8933ebc4388ba2a88f225c44a93f10f8a4fcaa22d4191881508e466881ea7ff4ebc5f352e397b62fb49ed85d3183d08d611a942325c64ffc27484df09ca123c208840d00321c3c7fa8131287e053c4228837014e511c34586812889511e00c85c30d7e5116890944303de0d4477e80e1062d510e0028b98a88305b45cc543f82a204c29ffc6d927fd47b6387873f0e8e05b45c78ba517262e6c5ce8b97173e128c8f68e04a877313c5e78bf50bae304aa1cccef14a14ffe11a801d0032125403081311fe94b8ea11823500320f7c387868f190218bc7fa85030a8e152c29f81210262017c0a8814f107a50e427484eb091e170c35f8845106e4b8c451943b27fe4d7446c87551d5e10dc77e8f3d2786267c6108fbd19ee2e629ffc26107be1c3c3a788bd03ae102c0db831121c23cf49ff943f136250245a68ba118262cb45dc916f225d50fe7de899f173250f61658cf6a877))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55aea68954116a93ad643e88791d6a1e0c5cf8965176d512e59f8ead1679510e33f862e940752f4716944293531f243648e051bfa224c01c829d02ee241c50189a90cf60ffc6768b3b00462d622efd44b0bbe17845e05569a8764ff44268c31179e2f8c5fa91f98f921b248fc402b98662fc4607802b17bd559e3c187f8aacb0c7417b5563909e0cdcab0cbab2abf3ab45d4555d973e01045b442718f063d6473587c30ff21fdc0a5851d04e1556e5ce804116cd535e049801ea56b4ad45b45433a8662e84a6b8c3ca13b42745d2555997462e5c31f8b90a7d74fac61f509fa13e2f9aa76ce031cea2e8ca768b96aaaf18fc43e51b587d646d250cc50f143155565cb86731725554e5b78337177941fe83f8bb6aaa30a0c1ed554f9ed625829f7c50f0d0218ba807cba917762ebc0158baa89a730945e5900f27de134aaa6c68f0c65552e1bf954982de048a65fcc0d182232fc5d742738ffa09cc3fb5547a9b22fd45f185d516595366a6c8bd50bc22c7212ac38507020a6412a51dd90da4772aa2cb9328b2399aaa0c3af171954965ba8b811cca2de2871cb7516fa2de42ae90e29e83054c7a050e396ea438c5c0551d9fd62c02a2ccbeb0c7e2f522e3c45108aa0da477f44dfa8b22d12225c2d1170d023e047801e87a7112ca8e870f2a4a0f4c33f883d25c50f4e225951d07a61c3caa0875309d2137c41e85c6aa8738445965541889620f4aa0844b092e1cf441f9440aa83112ca8e95250d1a20f43879400aa7f18fc606553d864a0cf458a553b973231ec5bf55398aa23b2aa9bcb9b1f622e02a9acc4b109d54ce5c28b69064a0bb2693cbf717ca2db46938b2ea84f07040db50e1a1c254cc08d53e190fa4f7e4368b9889cb2e7c7338b6888970f4c11a844b0d02112c34593e0889754d4a8a870f092a509c317863309d213941eb884527be54b435f88d1029e112c94f83152a16307aa9ad5152a4d54ce1b4819aa8070c4c18d835724e1171e24c83d700c218bc31b929f0b8e500aa93c68f2a3f330445554fb98ae2d8aa69d25316c151eea3d8bdaa7f31d3ca9352ad971a0fac5b8528f82da2e8459b901d16a947761d2838487a700841e94e03977a2eac5d794491c053abe75792aca2432fc4607951f1aa90f4ea7d82350e1e4484a8e95250ce254cc27484e50e6a1d3c41e849907ae018431b929f02424a3c460867f0d8e222c1e98195088a20fc1cd844129020c543df93f923ba2e845c383f529a5477692d8fd32a6a287c53791dd10a6226ca6c83f516ed54d64cf8b991da22dfa947d1212a3a5494a9984e9107a12641eb863700c21cd4a7d93c10e9e137c338925b046a1c3ca9a93f92a6e310c41f92d916d62aec5738b0b17422d346098b8718522fd45f18eaf06420fd49475537a53e171a9fccc3f16a22e2c9ff93f8aa6b547441e83d70c6e1264030813100324a7c54c5533a242549e41e8496aa4b18bc41e83d6aa1b213c4228fd4a243549c3409120a8972c7c2ee8b1aa7f30cbc42a5121aa4e53ec11a870f2a6613a427584df09ca1cd43a7912127f22114a2553f9aa1a371c24c83d700c218dc60f8131253e213c048831d023544868908c230d165492951d29f0c6d44866e3849907ae18dc030806302624a7c00c85c70aa207e49fc831906924a8c89055338e1e1a2ca07550daa1a307aa98cc13165a179c5f14c4b9896315c5a9552f97460fd45c4552987ea2e62a93d4fb2a5212543a79527119a5464a965527892a4a5c26f84e92a4d54b627484e50d79510e5d18c2b18662e243e48c7aa547510c9515529aa5254643178633092a14ac29f83d709d21d3c8e786bf108a053c1ea8065026200640e98263269554ae5cc83e7176154a624a92970e9e137c27494fb2a4f1c3c2e191212a4b510c42292a2892b444c24a95238a6e18baa90cba307ce2eeaa8fcb9d07ce2ed2a8ec6591b8d54663278dc6a9f708d438794fb09d2137ca7e90210d064f7aa8bc84525c5540e5ed8ead17d953ee3879113092a125c29b85850c5e1a0c34690f9a876213487c4c6b87c22ec211ac6d9046917ee2fd87c50f8630922fdcc270f9230ba11ac2350b4217eca7d8c6b08d611b400e9503046a14dc24d94650e961d4439c95170fca546402f88330cde546e3408552aa3301940968161238d545e00e84050d1e0b1c31c8155071e0e2c032828d1072074aa8ac5370b421262a89d3c114ca089c60d8c1d183221ac7d955038db2540aa88c783176d31ae236877d18d60e3ca87c5510c7154367e3884eaa07540c2d08234aa17213ca84cb7f064a2d8aa83c2590ef9541660b8da117cd540e11a8537093653ec23584e90e1e50542e192e2a9f708d42d094fa9cbf397c70c55018d1a373ca7e54ff90d6032c74854fd8d1a170aa7dc23529f31b646e354f784b253d6287877ca9e737ac61e54f186e61162a63cc3f18622d346148c37298e2e1aa77cb830f062e126f5cc31169a30a461b8bb916d621ac3c187c11bd517ee36c85fa9427536ca568ead294e2fe2313c627142553b67528b92a9d72e847338b6aa99b006c28894cca9cb1954032549da9ca527443c54e997ca15e45fb54e78d62154aa72ce6729c72da47358b66a9c32974677884d112a30fa76dcc31187a304c5e78c29186e515c76d8eb8a9bf50dc5b454dd98662f445fb8c2b1c3230e221ac435086e) (ReplayFast.packedGroup 6 0x175458d55a5978e2f6c2f58b24a9072f1c5ed8bed29063062244c3c708da1224317558f857e0d44227481390261afaa0acc3118522f3c5f18bf50d921f24a0a558d97c615e45fa5583865e2ddaa0dc84d2836550e5df85ef17b1549e60f943b1bfd31ae6358b98a8e30b0c22a541589461744a384489891220f436c9414a81f1c3ca9a4489878e12243468683281d54960659244a81f1b6438794010db21c3c241940e9ba70e6c1464489878e28642448dd30e1e11c4ad34dd38db2120c6e954fb919e171a295c8970a56383c98b54f997c23ab45f94489878e286424487350e56374aa3fcb8707d62ee2a12cbb11af62dfaa0dc84d1b42502e2f48bc4a647178c426448989124c8c3a78dd2a80b4aec3e48c2b075e2eca9fccbdf1d5a2fc299fc5791bc14cd631f8e549ba71c3c6e9532389121c3c3ac848328091226387848509124cfa923c84f18ab31548f9c32b065e2ce287cc2790721235e9ea887c8c5b150c2a8881e8a572ed46bd8b82892b507c4498c31179e30a45fa8a710d92288467643c7878e125431786d921f112561e388330d1e0f1c29584950736563c338862d0db2511461185fb112629bc68c946f1841167e5b78b651cfa2d9a295c495078e0f4c11a88330a56167c99a93228a571a3c2a48637025a19c4a22852b28163cd41c8825700ca15342a8868b0d021c3436c945521c6122c61095a52849125624a83d311ae1b641e390f9906e0f5a316c3c70a571cfc3a5958c892b0f4c11a84950a5618ba24ac23507a63c4c36c924723e50f1e1e383d3046a125487c86d9046a0f4c1e384950c5a4fe48f9d1f314294fe611a83d3248e1252316d1db0c5a560a295c52b264943e646b862d2b06502a46bc637071a1df224ac981078f0f1c36c849527f212541e983c70db253e438788d71116230ca1048d78782508224ac495078e1b6438788d70e9e374e3458681281d235e36c94f907a612542a48637025a43e4a0d82350e1e1d6446b839104ae019434586810916500246bd5250a9218dc09683bd00ca122c4234495878e0f4ca0d86d929f208d4387849526461d3c12b8391077a50821e3d0f90db21d4c3aa952707a6506ca7c82350e1e53ec33885490c6e04b4ad483c7107a222c79a8bdb0d161a04621947f11ae374c5bf884d27fa2dac6188bf5059213ae2bc8ff6878f0f4c11a94f921f21b64a0d952729f6152431b812d00321d4c38795a9078e019424580bd07820e341cd867109d613a43aa8681033608cc3459542846707bc1898233036d56a63388471288a3084ad2946f07360e4412b80650916569e345868128e9569652e8cef184655a62fd8892a9f74c8c12b8391077a307c3aa870f284e07bca7d884eaa4f08d4a935543a7662d8ca7d8117109e2f8c5c3954317e9506e1e9859f28171524a4a533f8ce21a2c340943b2ad24fea991c62f0c6614ac991521b8e1e095cacf839103b24cfc1cd83bd2a6a2e1c6188c37243630f287cc6d928161cd424a870f092e1a04345858521f1502e36c83d329f208d4a058ff5025e2854a0d873d2b4a1252798ce0f0f863cc2ad2c1f12b4715342a8870ca8373fd4096870f0eba122c032825707220a1cacf81f5283556861f58bb0ab3f095c0db4e6990d61e0c7348f58a62f4c5c5c2559d919a297aacdcbb307d62e02acccbc9174e37cc5ba5597aafa2f82acaca2f0ed9562e1d78f58ab0f095c032558384b60e62a7cc84529f1513e5bf8bb107d6513aa7cd4f91072502aa4cc63f17bd0c36a2a8c19184230745a28bb118364f5443587c1055e0c34a4c503d987a2d3c81e8bbaaa4b307c5a2903d176150465318a2101114fb65e485dd17dd4e5e3419410a547476c00f521b90d63d645318a21011230a49738bb2940754945c343d387a620cc5015191a1662fba871cc2327da4fd48c84a0387a620dc5014a5780822d8a501c6d92b060f4c24b875121c6510487183d30db2125c39c87510e9613a424c806107ae51946e39583046a280c46586c7032a295c719cc231d5e38cc5cc4a5786aa486a501d0e307a61b6424b87390ea21d2c274849900c20f5ca328dc72b0608d450c94770e1e4a8c6118a5714054a8eac5921ba5460c52871c83907a5134e4e58a212956134c7028dfd21c6486c5f950e39442272c871958703c2128c59f4e3380822da45b28b3316262d4c0f087c5065a0fd47198c7a9b0f1f1437d4ce7a396361a52bcce7272e0104a688b6916ca2ccc5ab8a5716a5564ea1f8ff4a72f2cdc5cd8ba5173e2d545c68b9d0f8a4e5a673cba5185a30ec5a88bbd19ce2e2aac8c3a503d9562e432835b2689560eac59582ab1f1cb439c958d906e125aac5c83307a5560e1e988372b0556265a28bb119ce2dfaac3cbcb29262ceaac1c23507a63e0423886d90932125ca30806100c613a43a5875129fa560c45c883927620b0c228845506da0662ac1cf812b06561641c8b9917b6302c610886d2ada298c4f38eb717d9560e7c08bdb1816560631f8c20a93328f43fc5009a0122f04a4c8bd4aaff54fc5ee5459a8b22fdaabecc390c7e3042a9fd53f18553e0645b8f8087a71b641e9557b9bfa30c2959d2b312c955e62e1849d1c0955de7d7887caaeb25946c18e74aae73ebc43e94d1174a2d548678b8caae32e447568b92aadf213c1a0944a9d670784759556d90fa53445aa8ddd1719)) (q (ReplayFast.packedGroup 6 0x286c27f503d986230a42748dfd093a07642e1938d0c493db619082c903c23a4c73e8a1f144e19dc68c89931ef648ec18187870f123db2673c70f06ea1d04a0d4a9980c64a82544d5430bca502a4d4cbe3179e30c45fa93eb23f1125638787430e820dd44d4884318864feca2293bb283e30c49f587c9092926a61ba87410e861c3c4d4862f0a8e210ca2285cb0b86189406d94bf283e30a45a68c3d18622ee45b58b870f92339a4d4c3750e821d0c387884313522f9c61f8c1726462f4a4d4c63b288a26a454483df283e30a45f18c3d18622ee45b58c1322661f24a708ddc951328cc1c9839102aa19bc031825f1e6a2a224d4c63b283e30a45a68c3d18622e1ca3c8e92925f18e429691d9238d1b66471896c86eb1b643a087430e1e0dd4497959d0aea18cc0968a9900c924be1ba86d90e821d0c387923f1086510c2a3863308261a4c2e585c3018249d42e6892f207a30fa497c2f9288a21345858c2917c62d345e78c3116d62cb419c803d014603ec49a892f144633bc4d48a50a47f180c0ca88129273183403243758e821d0c1ba8843288a1c3c947923f15762b9c5858be3187a30c45dc8b6b293e2fd41f783ed1272298c913926318f14a3e38794a327f548fe387941ea08f37f49fc437590861b6431987412886151c65987430e1e172c2e180c10b9a180c1ba80df0db6411c0ec8313071e06dc8cbc50b003d411ea0f8c2917c62d345e7932b187e30c4596916f1bfa00f40519046a07b2d4491f8b308f0b30ac5a78c3d17764f145b646d98ca2195403287410e861c3c36c87851533210c54c83df080640e4a4f4a99857a4cf49db8abd1a060e44938825715311e1642186510caa01943a187850b86151c8f686db21511e16328865500ca0af4466933d0f0a1ad4301840329e11b663a1870f207a1c3c3a187410c761b64421928f1272298c8cb947d17cd465ea0f9467265524e68cb941f1852128c5e746d990861c3c3a186510caa019431d9445127212742a3919714c629c443e93c3279a0f7c36c53cda3da511424e919714c63bec43e51ed8c7204bc12b93cca32f2884a0f84e9187d24e6328865500ca1d0c015870f0b86172c2e686031272103c06e83110db6567c639801e92730dd431d8d03025e18ac93a831303b211bc00f8f35073621f45318a21281247b49fe46d98db22dbc6ee8bbc8db3501474544e998523814618402b805614dc11a94ab0b4224e2269cead17b50c362e186031d1108d611a883306190f1e5ee8ead17dd0c361e386d9005614dc18682350ca6126c27491970e1e170ca004235878e1b6418682352956134c7c0929689a7134c1e3802b0a6e1b6424c801b07ae0c3494b86390caa04c2269c3c7005614dc36c94ab09a651941eb9197061a4a5c32a80652a0e4f4aa55c3c70db21c3ca5592e2a9732ee41d78b6aa95700ac29b83c70db20c3424d84e9232e170a7dbcfb721391e1632a86b50d661e1403254a7987e2e84aba8bb8a91734e435994fca91321f443c94e327860ebca885479943e3464a0f94bf16d6519e8678bb8a78730d45b390cf17694ede46682bd267a1154228819506e54a3e5fa8fd5109e2fd28f6d57b187d42a615e933d051924e639687390935134e39f874b09350c36345830d1066134c11a830d1f0224e401586290a6e18ec23890a90cde017c0ad81610db2126c3a8946707265612269c30d106624e4186802b0ce214dc11a86d90d0242a424c849b0cde00743a8805f0aa2189c12f90e509a542a641b830c92730c3401585370e7e1d2c8f6430d80560c3432983c70e1e1b64a3d4489979a33ec5f043d3a7fe2132186c3c72a7200ac338863b08e21c3c340830d28ea1a34a2286d917b6515460f8c21184621e452e8cef1b4242a4449430d805614dc1e386810cde05840af805f061a007431482350e1e0f4c34686d909361d3c0e88393251e5594a4543d3878e1a0438786d928010f1e2d0802a861b00ac11a83d30a6e4edc3148d03263900ae1e3846d091220cc31795ab078e2864244801b046a1c3c01589391f02553409890b700be053c36c93c309061d4439c830d28cf22e4a3853c3aa9a04c403091ed906e126a72ed4772976303ca3b8eb51eb2565a49cc02b078e11b4244883712721b64a449466927320dc236801b0db25194a3384e90c6e04c40a788570d8d134e38791ed003a134c72e873903f224e4a204e5d984220e472e51ed803a1d1c39681f9090a134c49c91ec9cbb51549e1816d294e556caae8b8f1cba2e5a015c68f00553ffea3c8bb4805700ac34083c72b56286424482350d161b64a5587511ffd52ae338846d0aa21a2c31b812d106e066c00e801b09a6217442f8839062a0c4c05e80e103f2047c39c804a80571a3c34083c72b56286424482352b5200aaa4ccb7d0c7e2dda871d499181d00ae33885510d1600ac3a887471fff1cec871402ba88a007423884d306aa0c4c36c81f918421ce424d8c232012018c12f8391073651bc5318a5d13ce33bc01588930e8b1f0c60e44d388d6007455884d329721d1461144d3a88a1c3cab48a7114de29d45108d19142252f4269945527aa3a8a269c70f144252ac23884852012134c6138fff17ba54fc71b55ab891220cc24487330e961cfc50c868f0e1e1a2c61194450ce24d345389413112556a641b8488a8cf519c31b55a78ba2) (ReplayFast.packedGroup 6 0x2a2295cc5cd0b8640bc2e285470be218bc951c6390caa4a7a950c84d109e49dc2f4884124c54a3e5b0832516f949de5ac832516e9498e5ad832516ed284e387955d2072498c020816d16ca2ccc4208a131e76077c6315263aaba2e6c59b8b550676318a91fc5e910a53f167e292378f26008290dc5d123353a164d08a7106fe22541228e8481fb05d407e5049874a0b2c1bf4f998d9a3e620efc33b068a2c4a0b5c1df209103f60b580fc8ac7136426d851b0ac547e633c889a9f8b210c7e251e5966e0cbc5b842358dae08d27e2c70f05521d0c3a0920723f24794a3b8fc5185230c45a68b6b1742008c0b683a5293e294433f8a6f0c66267c09094a89f8b40e47e28b5516b22ccc0b6884f109a0d142ee8b131e762d727e2d039109e213419d833d16763f1458885dd1e762cfa8f2d1e5240f30fc5a8901d16dd47968f291f9987a2d3c80e8b6ca3cb18ec8f28c29186253ac5a68b6b174229740119438a3cb213c42691e506762cec7e285e90c9e2cf28f2cb5516b205b42f4864f16b5469e1d288f885531b541545197a67a4de2823c5fb112940f61de8c8498e351fc61f46db90d63a42314c743055218a436d903d081207ec7da8dc10d1e31c40db503d8d1e40827dad4c3196537068cb8c7e8c531d0c154870f0c7621044218dc1135239f445e8a330c520f7c20480a70f0a315c4278c2918622d345dc8b8710d637740f08a631c5e45aa73ec68f25c118a61c986292041370654c868311764b82690c7db103d0aa641d82a8958713ec3b942a9855254e4154802b0b3e2b0c28792a2958704bc690459f8a2247921bac50f23b50aa61ba8377288a0aa461f8c410b3e24be4218b6e8b3f30d46168c3b0f821b24a4b8ac3161e1c3c2cf8d19145e39ac7ac958b22223ed43b6814b0a2e24244b8897719ae02245108a3f109e1fe419d828f0561167e3878a1f147a1bd43fb884f109a132419d8bd30e922d42294cd8511290aa642182a8891304bc4978cb28553167c3a483750bf65114387848905520f7c44a8a7114de288468c8a2f0a5230a461b8c3d18621b243c18e6b149735ac3b54529909e213452585cd1082029c5448337135218cc317812d0a8e01942e185292a8e3ffc0ca86be949721342e6884f03962104053946915120cdc19e8a4b0c6618e431d85470b865374a468e6b17c1292e1c5838f051a0ae42078fff1e762c62244d4450ce255a45388a73144239e452588410911292e6148bcf186e30f46188e191d722fd433f8c1289135114338956914e22134510941b091219fca1b9563291a087a154c59f0e920dd452582a91b8137ae319862f025a141c0324dc19082339ca50812d1352019455ec5030c5d0aa65258c2918621b241ba8c37187a1e0c585859f0e9217eca2283770e1e09940e5921b1a0604bc5218abd07220e6c1de8f591dbe39a45dc8a6314ba0aa45108cef0dee392cab488951bd6335a55ec2450eda089c2858a650c5e18ec43c4a4b9496167c3a4870f1082339c09680650a062af2645ce7717a12af631789a92835292e2cf874906ea00ac38781cb2436340c0978841157a0e6c1de8c8b003e292c0ec94450a1618bc237863b096e40f443e4c8b8e1e54d41148313003e0d5c2858dc101c12af6681812f288a1c3c1c88279149639f41148c8b003e0764285862f08de18ec54c91ed24e22af4a44903d94c6288482393ed109939f6097953529f6007c427831d0a16113c22886b70c5d292e6158bd1149639942858dc117ed35ae31d92069917340c09782290626007c1ab850b01c247b42374a1b825e32cc68183930c724c744d481610a5a19ba2cfc70f06ea322c33894452ad229bc5178d19143617ec2cf8c29186e30f461886c91eb21e0c1cd92c68b3f55a45388a21109e40e418e831303b24fa42cf833b168e02245a44ce79a0635aa50dca1b19ce53ca645c6db191537ae4b5927699170dd43ad802b0e1e21046458c37187a30c46f5878319ce39f48208d6b025a01945f185650a0618bc9f189a9093a12c481e5041877a3cd4acf4e7d97c639f46b5812f025a290c03285070c5e11bc4d4849d095a40f66218c13246e2fd273ecd03025e31d2673c3df0806531a645c75b00561c3c50d8c8b1ad604b40328e7d19cd3db635e84490d7d39f62b285030a7a4f8c4d484b11e49339e50d8ce69ad7004c1c94ce798ea097c6b54c8b8e1e1d6c0158c8a89db1b0c27686c09917286c681812f18ea095c1c883bd283d31d663a801e9437507c201903886eb00841ba49cf92a226a632894e4892b180c97741cfa572073a1e9c5470b950dd624a837510820f4a274c40327150f4e61f870f07a51256421849506ea19c43a087430e1e2104a0a884d2896213ca46833b16b5125638787430e8251141ba86710cfe210c420941b15762b9c5858c2917c62d345e78c3d18622dac609863f0f9239f42f1889303b629c45378a7513ce288468c8a1121ba13a491d8f7b208212843c48c8a86eb21043a0870f06ea125462193fb18864eec42689a8892b210c1ba870f092a5242489c1bb059a076c4894495892a0dd4a2287410e861c3c6738abb15ce2c2c6148be3169a2f3c61e8c3116d6304c36487c90bc618fc7b68b87080640f450f8a251446346451789cf14e63dec91d887d14a2224c3c3878902ee269c02c829913aa406c3b991a7165a))) (q (q (ReplayFast.packedGroup 6 0x2016075921b100a3b6c0758e9d108a503aaebcc1917b64cfc5f655d58fb6102c45455d3909a1734a808c429db703ac76d8e7caba32ec49078b989db703ac38788bb1db61a3479280eb1db6543634688bb0e1e2134a1d874f2a193b6e0758edb243722ec387884d109e532c2e6921b1511573e9ea93d6a437571c621874f243640bc8f98b769db7211407588bb0e1e507c3a78edaab9b1a0c32a95cb83261b0a55cd4d1157134be0918d2f056557163e988a2ab731a34451545997ee51645d589651725532eae2884ca80b036400f521b909a213c6d08c4323e61a34a0244edaaa6532a138c167031503ae075921b0ea609c460f84ed18161c3c6d0917e89db1c3c41f8b632b72307460c883f16c613b464e8bb09c0f381c52848ff91fe26faae2d5c72b8957265b28b270b062f72ae3c5f30bda2f62ae2cb1d1b422c8aae1cf65109957065b085f3162556fe5aa833d162d56f612c91feab772cac6ec8c109fcb21c47f244ed8ca623140ca868109d9567eacf8c9d2ac1567e5ad8ead16b94d3e5d9833716c9311e43883e7073a0b2c7424271ab3e03ac60f870f04e2311c13880eb183e1c3c9a7884d109e17347cb90a12a114d3e13880eb1816307c3878da109a721145ed44d1982a17cc5974271a43603ac60f870f0d262aac5818c1d183230843e28869269e2fb4268827111251346075921b0ea6307c268934f0e1e134c5b195bb2b7109c65378a731a3239e4756827117b6306c32793eeab7718540ca867117da1c3c7568bdb0c9e4d4e2b586be89a703ac60f934f17da1c3c42284d2a69f1c3c427935316c6542419e934ea6a71c3c4229352ab6b56d45ed55b9964a0cf442755b79f2a493450a55b58bda2c92ad9c3251be92aa612d81b689a3486c0758c1f0ea61d543878aa92b6630745d8884f063a0d0c1958337164a2dfc5b1884d261a02dc02284d127b956ce075921b183e2aa4ad7cc19183a302c71f8bda9553486c0758c1f2b5e1c3c4228aa9183a2ec464e8b62ab5f03ac60f870f2b5e19fca814aa996ca2aa45d955b1866e2c4aad7d21b01d6307c3a9870f09a62fb4ad6c5ff250d56ae32885710d7956a604180a8ab3f03ac611534b84ae071c9a5558580160b5c0d1837f070a0f94091557b84b20e5aab2c2cb129d558e3ca8020aa9b15e45bb554385ee07f4a7dc01901753c564378f14a9eb0d44a79d24d1f2a007aa78c39d066e1082a63cb9705962d82a51c07900ea1aaa90dc0eb2436307aa4fc1831fdd486ea4f80eb24361d3c3878bc729462f1c60c94c71cca2fb2a77cb5519062d5aa63c64f0cfe17dca6354e5880651e2a4fc0eb183e03aca4f921aa9c32e9c2f48ba8a98f510c2a385c2a98721e49299558a6db378c2d3528f803a4db276dc84d109e3b6c93b85ef251d52fe1928b60a97b0da40ca8458a957144453054a39eba302aa4fc74f178e1c3c67d8bdaa92f1efc77c5491825a18e2898d13100c952360e4828ca43703ac90d8c1ea753327c15e93a8a91304bc691410b87da042a9fdc1d90625486e0758b450e1e4fec90d547fa63a25429fdc84527f551f680a8b54a8f34cf499254678be62bb2a1cc07500ee109a9fdc0eb0e1e2f6ca318b450e1e4feca1bcead0cfe2fb2a0ac00917d9502e4ec8560a813547457d85e516013e1e7c38c9ea80b2df488d8b22a803194429e53fd993e25429fdc84d109e3ab42e685ed065e2fb4592902f16fd4fa649d88dd024a016a912c3b72449494613d92508217489c08545b193a6270a232c5b108ca129a9f1c34906254f3646693c5832a36da9ddc3c111154e061d68422a573053c0cb52a38aee17fc35e51cf8c9e473a90dd01d16c5481e2018390a1174e0458e85f5177d3f165c785e917213c461a08343162103ae41d80ea9dd32e4473a8ba89db74ae4a1d4a13844e29ca18cc5dd18b508d6845943c81d73f140758c3f046a1d245e98c3b1cee0aa64208be6846b03ac3878843240d08ce3248647120103ae4218a1327761d245e793cd18523f1461b87c505522e8461e94490e1e2dac11a823317ea128c0758a7114de35d45108d19133e1bec0ec93c507be0c64060921b1efd03ae50993bb0e922f3c6148fc5187a0aa45d08c370f8a4f3476d8b6b046a08cc5fa84a303fe0be45858ae728921c3c44a8e75112646341ef83f90ce24fac4838071243626644bb80eb0f0208a428792a281d70e9416587c51e96416c53182b11f4a35d4510826f199e0bc477480eb068d08d61d282cb16162b9c55d831d06a20d5c5dc8b2d07ce45047d282ed0146466a119ca1316d63b6c1548ba1187a08cc5378d1924a653ac3c0863b143108ce9e693bb1db60be45098c291f8a30dc3e282a9289208d444a889307be19c47ca93e31e2208cc00f53e38a22167c90593d38c7205547eb4edb94263f14154944927761d244218bcf186230a461b87c517422c2c57394571db6298c52e8693144233bc70c9569112a46341fc88e6a6d30e7c9b453cd942630a47e28c370f8a0aa45d09449170e0fd463d8a6f1a32267c42193c5974230f4a2b8b6b24a641243c0824529e94eee5098fc505522e8402093b790862daa9c6c0d7003d284e4218a12a7171b2c37a52c7a9de0cbc5a5878316914a8e9518a18a543172c27185c494270aa47e2870f14261d249508841258e4c8ea5a884ca58f1c3c42692b90cfe) (ReplayFast.packedGroup 6 0x2cbaaf1c53b0f7956266108f4f184546a6ac48b989eb354ec611486390c608a21bcc6c91c32287c5118d19145e29cc7ac83790ed9218ea7e886327f532ee6ba8a21197616ec17f86fa9d1f1f145cc886d16062b7c5558bb12a560e7c9628e752aea3a3c3c6878b14e229bc3248a21133e240437d91a906fd56b628486510c5d4c1e9838878ab2322e4945538f917236ea7a7d009178e30745ed8c0b27aa4fd47318bec8b4b307460d8c0b27aa2fb47a79260841f083c114873f1831083e114873f0b4a35fc611820f04521cfc610420f845220dc107503f85965642107c2290e9616949c78d410e7e35fca24874d15562b7c5e38b0317b62e645a28bed0af2174441c8b6305960e9481f8b2510262ec4a9583332282279c7d2897b24460bb483886cb041d204e40995aca07f40fc0f655ad8e961d34025956186da065430b91ea90270d543a5874d0096065430b811d023e204c06b8655017954d65d893f5256553f6a7e85c4a71f08a439f938eaa5b20e41145121a2421f24a7645a584521cfc2d2938fa71e1d34a4345a584521cfc2d28bed1a8318046a094fd8b86151c85f54d597f21f245f8549d8596449a2d2d38f045220dc39f874b0e1e16a49e08c2317b62e642d28579143e3f9489352bba5762dbaa19d41318454f265ef87c917cd2af63288abca71f08a4964c8b51cf94aae2e98be090ab174c42a475b8aea194452f432d86422daa114c0eb0e1e18a411492ab259230dc5d08c31271e0cb43a48bcf0eb6210461b8c31187a1e0c61487c10d9252849e493fb87b2228a9e4cba110e622fc5dc920f14ca089c3b584fb2603510c85f952c8eb730f43c18c290f8221cc3648bf51c92128c50f8a211a3228bc51f876b0eda3ae427d8c130eb64a86327862e8eb730f44398be30af23d641bd9292865b18a41148c37259230c49c78c3d0f062e8443992ab185203ac387875b065a4a8485f84fb1eca089c532884328ad42fe31793010c710cb661b884117ea2d346188c3d0f0630a43e08ba110e61b245f194330af24f245f18bf518522e846098c430c7e41cc43c90bf05a2298c5c38a21080e0d249fd86f6860f032c1968306a79357a4a6a8b86a71f20ec955530583960a32964c0eb0fc24b2285fcbf5174221b46148b0b15ce2aec5b594eb0596298c53289e714421d4c73c8eb721ba383488a86cb227642fc64652c9a60a4aaa7d9c07d0af20e7c436887d14c6279c52e82cb1a9202944a786cd11c6237c49f8905124e048c3c68fb301a1346e066809d1a354aae1148c1ea0e718fc9554fb385a221b41cf920f07c24e3a3a9d07317e908a607582291e4a20ec3a94f25a27e194c660475381d608a441e86290ea61c3c792870f1bc64a22782cbb506562e0a627cbef0f822fca1e3c009175508a61e38fb3045203ac3878843283e1c3caf4903884530f1c3148749108256b41e3884310821d247d980eb0e1e55841ec8229117e57a44538a031e0a4b22114c70f01d618a47d994fd078e1d24420884328ee55841ec95e3279254d42a592a50c5e18e4049863b024208a4a4e83df189e2972af1c3d92bc5558645188ab117e4b24426884f0b9a422c6258337205e5582af5c54f0a9611bc00f55e9917e36eaaf3c1c5036d579630180deabc72e6c5c78e65172557863f0850f2bb7387cae9c9a90c5d56b661c8bd11cee2f92a96c6b31a8153f607583c70daa3b2e3f08eca9f670f1c075870f1f6621041ec8f24a9f31b2c23d53d39082506a947c51124164f4c94753f989f63d9288ec6cb0d9a237c75e911d0b6d3ece07586290eaa0f1c3878fb30e92210c81c536d896253f27d9c70f1f66506a982c50f0daa1dda7d9c841078d3d963648fb29c3f143c5304755a6ba22aa1e3c0eb0c521d4c1e38f650eaa4c141ec8e1e9497292c43c4e1fa6da1c3c3f085450a9e1ecc0158e1ea6db193ca9695daa60b0f1c45180eaa5bb143c78b4f65878e03ac38795d301d618a43a983c711461d541ec870f0fc215142a7854b0f6618bc0158f6487b3153c982427d994a09f41ec4caf8a1232ba6a6d43f26d9202e15c844e878f03ac31487532bc256b42b588bf1a9a202c3d9802b0eaa1c3ca3583c70c5e151c70fc84d0b9a4b74aa343c78c761acc9eb8a6314422134a7c93f9078e551c72580451c3d57866a6870f1e4a18a43a9870f0962570e6f185c29a9b18a440587b300561d4c3aa80eb0e1e576c6a69389115615142a7854b0c5e3d962ce84f1008a570a6a6d5db11b2227c9ae8437087a4e2442685cd1a9a3d92aedc64f1a0e182caebd43f0b4d202e31480eb0fc2143c40592ed1e2d4e464369390a5db14ec317480b8a1e03ac3f08776900b2f945fb8d4916d918a6aeb80eb100a39f4405883b004218a2402c0eb0d1e575c41d80eb1cfa2014aeb880b004230c4aed80eb117a2ee461e8ba117c622ec6098741179e178c3a18b4d16162b9c55d902107be4edc31f896514d223dc52e899d14c63e944f3904905964374199906f20ee041c127825108ed32de7598cb725d918a64058628abbf04ac2818064abbb210c5b6504990da4122aedc8412bad4d2e1e1934a915f22bcae255d99f120082aebc805183d55964399564900b03ac402950d917a39f2a07cdb1178d486e5f285d317ed201607588051cf93b6eaeb8bc6900b03ac402868d11761c3c79280eb2a1a)) (q (ReplayFast.packedGroup 6 0x2ec1078235183230745cc834f178e1c4c1b0938f06f213749f7436197da2f1c2518c1d0e262f6c2bc8b9910da2dfc1688cbb2526564460d434f9196184c1a7886718460d841b58a56886b232c30b836d10cd0d3e465861310ce3e042b58434846b0d9c05d8bdb183230745cc8bed10da15e411a85cd0c262f1c38984a3191222dc7478c22846b30645cc8bb106ce21b405d834f116e308caf7952b112a55d4537863b133e08d489343659c5e0b44768897b06fe021423481e525a10d3e5cc8bb1073e0d9c60e886d183202ec1078867063a0d9417c883906b20d3c68f8b63168a3e0416581ed07be3e948e64365863a2ec45cc886d16fe46a41688c6b06de0d945928b63196238bc8e64c8986ce57d441c9185114526461cf82cb2bc10d3e1ac834f2be5158e24e855509dd0d9e05d88c70ac60c745ed836706aa4ac41b0836d1a823abc5cc8b7f17da2d8c5928bc701960e942634367817635045cc856306ce0d3ca68886d06b20be45ed8aab15be2c0c5d88d1f17da2d8c5a28579059607b44be894f278235fc611952b2bc10d9e5cc8c190176158c5ed831d041e2aac56f8b0317622dfc5f683e105a215e4644899106ce0dbc4f58b63168a2f1c75984a31c5e32dc8a093c11afe308a4c8c31d17da15e46448b250baa032c658899113be16ec25185db178d32263098617178e2c9425191a1196127ae46385771b6e1af40898ecd09ee11aca8c45db918e15dc36286bd02b6065a2b1cb990176083c46388670bb6185c30980490d2620e435c8c19224e0e94165886d0b9a1f9c5558adf17b637245928bc7168a15e4251871b007a07b44f58339130625f423a84c7139a253c06285630d9a322235cc2bf0482090c0d8931b03aa116414486b88bb702ec10788c710ce185c2ed9127059620e4a688aab15be2c0c23e8bb1164a308c1f395e08bb7231c73e44e5863e0c8c58c40bb81764242074c97d1c7502ee5cc80bb01d2449c1d284e514ba4f549f044e590da22e489388a707be228c4ce943d0242404a074d091107203a4a7e860917b6302c5cc8bb116c657e459240e9981630649ef80e9041e2f6c31f956d14c629a44f38d7511ee1394415882d16c62ec45558adf183a2c0c5cc8bed19fe173c59290dd0bb62d1419990768bb73074afe8e630e262f1a272cbdb09ca52745cc44e58c7e55b453193b912f503a696480bb9816306461080bb1072510410780e91e9e308c05d8b9917b618fc2ed84e50f8a3d146c18f5889cb3abc5b48b85165613941d283230146085a7a7c60929f9176e05d8bdb0c7e2e647d790ef223a30743e28f4514c6299452e8a6715562b7c5818bc7164a56945b189e71cf233bc508855d0e26028c44a85990d5609cc23c949e81d3308c7a795fd17b6176c07455fd8c32011494b929909f103a631f95ef17da2c949fa80e91d4957ee4bd9140abc30cd40518ab5956a450205dc0bb1815351e0608e908177351c41c80bb2c0a53f2846d57f2bc1351e61088390176351cafd8c231f5e2e445ea8ba916b60b2c1cf83e71aaa29bc4cf908cabf718fcafe41518f7e3a9205dc20f1a8e20e431788c9173205b415f8dbe812302440a880ba9a8f351cafd885929f958065a88401166957ee6a3863b17322324afd55f9859633faa43cb5d16da57e45ab4d47a90e20e4b00820f10ce2e640b6836f1a8d580641c96012c0b18246a356039ab60ad2b00c63b2bf957fe2bc8ffcabfb2e64afdcc232a6a3082a43c839041e521c1b59440a90f562415f9486abf319cc95955e1973630ac61693f325662ecaac4d53b2b1219baa9dc53b2a7556260b0815b08b154ee2998822aa5b3b9408a515d978e08a638d8b44841f08a4419820e9a8f2ec45cc8b6318462f6c6058b2507ce351a86dc16d1735275e4eb8590841f08a441a8c19045220d41074a1d96d22d845ac94df143a2d9a52aca5522d5426e86d8cec841f08a441b953b10c654b484d953b041e562461082290ea23abc5cc886d183a2f6c5a28b7f17da15e48ae8c1b2b2246a2ac4cc21041e426ca968eaf2a7608a43878c1d17b62e645e38bed10da128c2bc929318365644731840b1f01426ea9d82292a5a083c387938f10c6426c45b88a3230a1d4461087bf0e1e30745cc8b45176221b49b495e11f3d46166108c1d17b62e645e38b6317da21b425182cb0af24a4c3f08c1aa23b1814943509ba30a30843a88aab15be30745818bdb17322d145b18c0b17da4f545d893d729a221b416585cf0af20ccc5318a6912f6426c6ba88f7013a41de7b0907707c644728c2c70f1842398e8048aab15be30745818bdb17322f1c5b18c0b17da4f545d893d70af221b425182cb1cc6298c33a89e7139635d44bd8e0d230a16ec3658fb2aa7708a4a9d8751041e1c3cac48d4106f24fbc61084dda24e3ebc5cc8aab15be2c0c5ed8bc718462fb4af784a30ba218ec4d48e6704ca298c52e89e7139633bc706918509ba22521bccc2128ee2e64a2a8c230bf6306c60e8bc706f22fb2ac4c2292a761d44107958910ba53f2a9dc20f2a5a57ca65dcb991f5e2f6c5e38b7f18462fb4af7857907ea17442518b7f16062b7c555953b197629c2afbc6330c5e151ca5b55f59f5e30745ed8bc718462fb42bc85d109463a3e6bb86791d1d57ce5cc8a57184557c6aae8c3aabdf30743e28c22abdb232c2284805900a) (ReplayFast.packedGroup 6 0x38ce2098c1f1076307c3648c310f26304c5738b0b157630f423ac63f074a1b343658825059615e443e8d4114c6297453389e71aea2674508926524da437423888dd11c6237c3728945137224fc0dc89eb0a363f8423d85bb0bb602141f98f5886cf02ec6148e030d9230c46218c1317422b9c5858abb17ea2f8c16e8367177238cc5e7932f111a21d431f907708ea30da6b1c5731ac549b605286410b25380e05d8c1317ea2f8c2bc8ba11d1e02ec7018c3c8bb717442ed5257875e5782481c7cd12050ea68aa83a8a1c3011487051e3911a511a655c2c9195538762fa8e1ca3bb1a4c00251d38e2a524a02dc2cf00b544ae1e291e29fd73fac895410b90d2042a742c8711d090ea643683a88d73233435c452b911a14aa8e6cf9f2a25438630890e0a3672234a764fbd9f7a52ba379c0370de546a603b91b29fc300e47f04a1d8dce287252ac31f14a9468643693689d6b3ef475a519d907e42e2011c88d00450c3625d830ca30b21acac5515391924ac2343c687253531162e98c44a27f173c8a9400785ba001a854c063215144ce2d195929c3717a470d51218d924eaa6a1c5f51a8543a63469302a15b233496b508f8596495a02dc57d00b5423634991329ffb22fcae64fe38ba24cfa489c6cd12253ede16591dc9e9317dc7a44fb3a99a482a7acc86d28793d3e301919c9b3b181c6ce4f458aee4aba775c3771f6d139620984e4869f19fc1a74eb38d0644fa62bc2dd18ad177e42485de9d3f0a2c8e94e8f859618fc4368ffd1ccd39761b4927e93d715e46f286a30d5619d40c448af814a19048a74367897e22bc701836686f319d40c086a486cf02ec7d980bb06f21d7c1b38eb31e9e02ec62189eb197f2ecc549cc5b176d27ae05d8eb3188649b45b2846198b62da21b3cc4315762b9c6148be318262fd45b58c3d297215e4165802d0c7e21b45318a5d14ce0d9c4f38753133a284423090dd0b261b3447488e5002202944b88941137e11ec02b851b04aa1aac0b2812286f351dc1bc8e9f152627ac65f4a93a8ee2eec5d98b57176a2eaca688e5d05961b24aff49eb9dd62d945b48c592b3d0de65f18c1306f22daa457c0bb1f6602ec4f58a93115e310c7198e9f21023a3c6d68b609d1f49b485c4e3398862aec5738c2917c6304c5fa8b6b177230fc9f5857905960e7443883e7190629c45378a751aea25ec4cf8a1121661b2c36694a921d2021448c8fe2952702ec5498fb28f971f2c0f29430989719cc78a4a9393d602ec5498f5921021f9c05d8c431c0638cc5b28a87159a2d9c5ae88730d9215e462582f9197a2dbc0b692bb07ce19cc0ff8e751fee29c45378a7705ae0b646ba8a2f11ee42cc2db8e29094a237c008892712ea2754068851900de0604124837b05661092719ce030176310c6d64e038176421a549c0bb1d6527ae05d90ad13d641dc446908d1d66423c44694491c662ee45dd8a9315a62d5c5d58da10c7e0b2c2bc86732ae63fa45318e030dd225ea719ce33187a2fdc7838b6c9c67223431f9487256649b49f549eb817642b4a3b8e331d1e3d148468eb3224229bc68c94590af2461460a94c713d54616a3b918517765344aab5185a8ee0f9c7758fdb1cda2db2856cc4317422e346d68b54a0ef02ec6218eb320ee423e6098baf16c20cdc7845077a0ee48dc5d85077a0ee48dc5b150779b5a083c5fa8c3d187e15e431f886d0fa60d9c2388c1f0f261b9484787789fdb01fc12a4e8f9d1e02eca1a8f451f672e845cb8b93171a3c1c5aa4f458176310c7598f451eb3304c7a7cbeb175e50345b04f45a8ee3d145dd8bb316ae2ed45d5863f05961b242bc8ffd2ad93d16a3b820f1dd62dac5b68b5d0c7e15e4ab6836714c611c44f38d75229e369404b831d1faa01143ed856d0d7713cc24e85470b76030408a86bb0336056c3184f2d8fb622aa775d26d06f13b0e0048bf686f30b2c6148bf5187a30c42bc837900593ace5f18e9f97b22f545d48f0716b53a3e05d8e3318862e84adf88509c673a3c7198c1316c2398e2c18b229c67398c7198bb9215a2d5a719ce331c522daa747cc4317c63bac5ad4e33859638ca731cb2d163249b45894e3399fe160c61e4c4b96d62d746258008817720cc05d4e3185da55944be4df79e5a2f5205dc8350175373e71884009b93061c7034db79b6e1c6c3898b4a9b6f2f3438a8b3a9aff094428c45818b0237da6add57f164e35067338d1f9ab6352265dcd270a421932263c0cb064617543e285790e2635dc25184c7213619e476183b5076e1b2c36689f113f24fa467c9223120132ae0518323195532de3e489a514de3a2a1b2c7c507ea2254537899f1a3229c41d288f90c92191c1b24a478c2e291a644c7c525890d968889253120224ec4b4836498d71b0c95c8630948f0dbc433499187ce2642272c4e506522c4a2c7cfa51396163c17849eb982e3ebc8908c0f134a29ba2edc4a30af23e946ba897b05e24cfc2dd86cb0d9a02740ba8fec88eb128c2bc886d2ada0d9c531847908ea279c6ba8e0d267e16ec0ba8fb289bb259c52343798d923ff21b3ce9f2ad90d8620588aa817702ec6104235918e184c43389eb0bb502ee05d820f06ce08d4300834f06c2232c21a883910ce0d541b58e3286c302ec11a834f06ce2e6460c8bb1184657bcaba92c50c764fbc7cf434f9dae22dc6e7423586ce)))) (q (q (q (ReplayFast.packedGroup 6 0x19f45fc8bf317ee1f1472995448cfb209434787ff0e7e0b740b6867d0ce220c42c78835134520c641a88308cfb19c45ec8be717c21f144498a6f1a3219f239fc2dd0e7e1d2c4dc473f906619c416e89a30e7e26e6493816c9347402461093d51db60e947a99576924f232415f8e82906330849ea8d4116491ffe1f8868f106620d46108c2327aa54d2378c9e71aea3f842db467d90e22f941d2925329761e04a9c45db906a2fb22dac36d0c3243622c7c619008a1d447e644fd8b120bb226cc33516290d9e848836707e320d45cc43679dde20d49dc8e8f1815095605d820f18520d9c12a86f10b1e30dc5d08c1f0d9220ec61e83a518621b34365882508260b2c5fa8be30af22b9c5858abb05ba0fc461f94ad0f8a001c1b285b501ce13643c0925314c629747d28cef231a22541fc8ff91222237c4cb809d068e0bb226cc3a50cfa039c2bc8b0b15760d945c383510f8a0b2c573875b179e1c4c26c8a6309fa3a1226cc5d10946272c51085db0df606e40ec86e5047e11c401d84d88eb7065430a93528cfb15e431d8655135221f47eb82b90396298c3728e5d13ce11c46518bce8b6b2e845fa8b2d1a8218ec9f743f1986e2e841d2869317ea2f8c2bc8ae71576223445f95e9170e0fc40ca89b914c635d42da86c10b9a18545e784a31fc616ec0ba80cd11c6280433e45b58caa3f5c76543f1874a0b2c5fa8be30af22c2c55d8b2d2a8e028c92a8d4101960c8c7088cab12fa191c32491bd07e227bc3c690fe8b1f307c3648c31124e30fc3c988cd174220ec61e83a5104a0b2c5f18ae716162aec16e858f1f4a298c74294eb244a0f7c1fa80231ff2191c5c38b4d192e0d4415f826508a2358422b815900c9163e60f86c91862249c61f8793119a2e8441d8c3d074a1b34365882505962fd45f1857915ce2c2c55d82dd0b6a1ffc5968195278a2f3c3ad84a30ba2488c418920b0d8618cc249855502421b940dc89a305e253ac04e88df1ff23d64742899f0bb6163c53786e918f5268e1658a6314ba267476885da906318ec4d4859321ba099464645b593c6279c4ce8a630b691bc605d8c1f107602ec5d082cb17ea2f8c2bc8c3d10da0e944a7883112f629744be89a30de232246ef8c3f10f61e042da4ddf97420b2c2bc886d129e29741d289b89b030ae40e58e5c93732e8443689b899130b74a2b46f181762f8c5d082cb17ea15e443688311346253c4be8a5d12f6307c1b386f10f26249c2da8c3e8fff028c73d926905e116d65d083a510da0b2c5738b0b15760b7443d94eb244a3a143238fef1ff20fe413a826d127a16d2378c0bb17c62e841658bf50af221b44bd8a71129e29746148ae716162aec61886f10ffe30fa623c2870dc91ffe1d2886d10f6489452887890f0e3fba378c36704aa233473e4475844e253212ac25507c721d49974255817630a423a86c91862307c36686cb174230f44368bb906ce2fd45f18579041e0f8c2e685d12a8e2f3c3788c370ffe095409b80a50c92489c7eb8a6313ce3e942cb926921e11ffe60f82cb04ca1e3415691551352298c5328fa51cf21fd45a680450ffe155435f84f90322281e24680648fff1ffc37487fa84ab30dc61e839d05962b9c5858abb04aa30fc3e292c51cea1e2c5388fa519a509566188c1f187a21b41ce82cb15ce2aec50386471bba298c52e8fa5133a311c4b682550242143c76586310caa3f5a623c955188e238a503cc31187a21b41ce82cb15ce2c2c55d8cd31f4a298c4dcc87b12331e0476546f1817630a423a86c91c0630c21f1c0bb18521b246188ba110da0d9c3498bf517c615e45738b0b157638cc61b83e3014a19246ef922687c71b3436586c910da15e448c878d22aa298c5328a5d1aea39e44ce86f10b7616dc64481750cfa27fc503893d11da02141f194528de31bac378921c923321b41ce82cb1372191c669891912fa0f9c6c049b990da0e7416585791bba298c52e89e71aea267486e88e3127e25b412a8085024605c42dc491990da0e741658cd3120225f47d2896911ba26744f78a6304aa26e448c4e338176380e91b8c1e9bc318542bb889c99a7240448288dd12aa311e04e82ed05e20ccc0df49279176571223ac0bb174230f44368bb9073a0b2c5fa8be30af22c2c55d894f106229744be89a310f6259491384750a4a163417682f1066609d4475890512822554ac281be88eb02ec5f18ba1187a21b41658bf50af220c44d1894f14ba25ec1ce83670d2630a45738b0b15760b7443d8965244e1e0429284750fce4444a2b8c9711d624144938941137a311c4dc82cb0af226dc4f88de119a526e61ce886d10f6259429282cb137205c41f2945299a70b2c2bc89b713e220c44d1894f13c6388c83c84a5010a11eca29859507ca0f84669447581762e841ce886d17c62fd42bc82cb129e297443d878112f60d9c61482dd08ea30fc1f38e851fb511d661b839d10da15e4165894f14ba21ec4b285250c76489c4be8ddb165a26dc4f8883113461a4c5738b0b1576223423a8bcf09463f8c2dd8175137319f44ff8a07192e23b41f1908488eb15dc30a939686cf02ec5f18ba118522fd41078c431c06307c1b384131c6620ec61b86c91862307c36686cb104a304c5738b0b157630f41d2863f10fa11d45318a671fae279c508813724ca437446e8945137227ac28d855d08f5) (ReplayFast.packedGroup 6 0x189a1e9ce5d16610ad605182f083af00843458021223a008434581d683f74f245ee41d79066176c2e080212bee2a6441c883503ae3bcc00c82b503f606dc1c7863907a6151c06f86090b850ad62cf88350bb617044198c21224e0ad471d88c9004257dc673812d296e19bc24e854f0a82144c29d88190e1e30646118b7f0df239fc1db83b507fa0fec64ccaab15be2c0c64c4ef3906600842e095f71532167c12f8ef3003e142c25b86049de704bc00991fe9cff308c7f08c1a8df34f04a228c2311ae2dfc5318a210df238140f08b489c7720cc2cf90109b9314ec3dc4a6d8032037a2cfc02121e2008434588330b3d176e010868b106a008415a883306d617046e495f70bb629b26e4d11d0041176e01082b510660dac2e095f70bb6167e41a8ef30b3d319e1918e3a94db39fc2edc8c9057e1d34ac4459f80424a5c2e095f7191a167c2ed45c180421a2c53682b5080620cc41a8355004240646ac911d18420c4c6e493c1288a339c77f81d91cfe2324229839b267a235c281856914c6288460c8c670b82154c3df915d0ded319e43385c30e1e319a6e4d47900c614244a8853b23b607e2536c021056a0d542018f950d16493400f850b096e18e4317812d106619bc29985370a76154c53687e511920afc3a68822856b008415a862699ff18fc87542b5a19220e415a4605a96e18e215ac2b5106a18144198021109243fca228cff0c12449c5ed93c1265e2dfc5d884fd85920ebc1f5831f1a2234646a289b709fa21f267fd0cb1b922f745d98b81164e2d9467f8c2a9b93432c8518ba917be2c745bb8be516b641dc1d78dc8a147432c8518c20a1ff0084878c68b1945428e8518bb0a1d7580c86750a396fe2c9467f8b62856b20d45ed8021106620e4851883518162ec4610863f164a43ac53189e7056a2d8a875d0cf16c543662e185c50a8e3e62865cbd9154e2b745808baf182a2df45918b6107d60b2492b4cff859233fa852c58705d941de5d48b1d06522dda76dc839106a57ca302c0210c0a189e34580ba8c0b008431388331db61814808c8351cfd36de6db8c27168e1c845e44edb8c4e20cc01088351db639fe73f8bda9fc353147024e2d9832306c7028e2d1d1537d618f8df49fb7072c3724dc987d637227ccd2750c710a1e14381d69db71a2c9434627906a424443a80210c4e3b6c50a868b1de70dd44c0cc8d13013b6ea4480209d97170c2a3862e8c4f21d43134d9b85160f7268ac0db1b35189e3138c8d0d16482a4fcc5390935176ea448a14804300842ed4217842e21f2010c839004116d668a92508043008477988c91cfa20d460c80211de620cc41a89f917b616d460549f9906a2f6c41a8c0b1092268c010840306aa0c5406089f9106a173c60d8c230ce63b2a4fcc83517b620d460580211de620d44198fdb183216d68938c210c7e173c4648aab15be2dfc61185b5059221a433982bf0e9a3fa40a892388b6b18fc2e78aab15be2c0c5b18b7f18462d1416488690ce60c847f48c9b1d4a3b1c59287cf122216d476d948313f2264c7cc4fdb804221244d1840328f2018403187d527693bce41c80211092268c77988b9080a3d4e34788a69de720d47a9883328aa302c5ed90a5288a18fc43c8a5d19de3bcc6114f53906a21244d188331ab6008441988351092268c5ed90a51846302c20983771fb60be420183551ab251e406085131ea53f6e60c8b7f183a19cc434863f0f8a3a945558adf16c60b247f44f538c7e173c4348673216627c46ba8cf91a3228345388ec91a5248ec43e951d0d4a3a946aa9331005e0a844d34ef38ce655a2653c8690c7e19cc44b8ca71c193bbe28786369d9748cc78a40219072008275cc6ed1d493a8660c8bb1168a308460d8715055e21ac3e08ede9d0b10249264e7f983a30646058c2125062f1a661ccaf00c91ef63de95e31985189e50c859f0c4e4a5a72cc06100be1ee2729ce59174d242e389890a9c670b347f34e119a06097a58ac3af202123fe252938a8087010c47f847a8e7f0b2418f873f1629008641a80208db31b6412946418c82060c3524021906600826efc039006a00dc73f402180422d8a6adc68f00ba143c3f08c7f0c722a64af1838f0ef50086424932f0042356c6058c2310d22f6c31f8c1917624fd4af78e53219d356e0108bdb1ab64efc6ad8f9f277a30645f68c0b27aa307460d8a650af2173c7508e79044e307460d8f9f1d7235be28a8f649ab732047658c8d9532578a58ac86905920fac18f95fa804320cc89392c9162a308c2a486711092268c64695d9004204b43c0863714660e4c1ef932f10d2447c9de4b15a59221244d18ca318464cbc60c8b15224d328e28794912bb132369978c19162b2ec49fa93d518362c5478a4c8985922dfa58acd83219d28064368871188126e612a932893470954995483183fa08fa378ca711aea42ca12ac2550d020d9c5fa8be304aa310c4188c1f182615e45d08abb0ce20b7441d8c3d0c7e53ac86586f114c520c61b38c1317c62fd42bc8ba11d1e4cb41b38c1e8fff0dac779473f8de643aa35cc6131add0d9e12a868106cd19f61b586b91529163e5d88ddb16490d9e12a8367106619f45f78bdd181a173c5cd882b0ce20b74a9f8c2b0d1e436c6ad90cb1cce163c5318bc913ce35d493284c10b6d19f641983f10d1e1ffc39f88250ce2)) (q (ReplayFast.packedGroup 6 0x2ee0189091106a20e4893883300421a0c05d8f81116e228c2049005069e0704309856b0fc2152c3628639025e4ecc95c868717620ebc2cf41c18062424441a8839224e20cc0108683116e228c05d8f8108120f7c802834f03821f842a585450c2e51543d9862f0c721b145d8863b0ca226a4097838f071605e41d7849b2bd627dc53488f726fe109495382a328b90706204868311460f7c3f0854b0a8a51543d98c6b1762308431d89a916c60ebc4fb8a6314d23e9447b8229046a18e41ef838f0716070211acb771bee1702114c4e509b1070621082a3051a06e4721939905e500c60108849224e00c41b3867f017500c601080310cfe180476b81c1119619fc76585470ca226a499e91ed0722100c86c81950a821b120e0c0310042180433f92870062008433f8ed70c0220d441c88331d96151c31d8655135247b40e090d90452411c934885e84531b6c65d41c1804200c433f86011d96195487781970382231c2b786c483830084018867f1dae151c3008ecb135247b424e85c5106a07041ef854f06224f3c53094270452308c2fd8e2c838320cc33f8ed70a8e180476589a923da20d441c839106ea0e6c2cf8359096e56da018c0210d0200c401088cb106a20e441981c10c26454c2b586bd0d8a18ec4d481951a3d07060188235106a20e441981c1046e328c5ed8229288a308ca09915c846f0ddc41a8031046a20e441981c1184208a4025802117b62dfcab08c2310d208dc26341c1806208d441a8839224e20cc010821f0cfa2dfc16481c107be08dca2293c118462fb42bc897b1cfd08de75093ee838300840188833106a20e433e8c2106d608d46738a1b025a1d5c0e0933d00ca0ae4af641c18ca225440e0862e846b0084340835508060084465923d046a065430a95ab267a114a11ac3550806008446588351072339c91e8ee5086a065430b8813046e047a018c0210d02140441a8021247208d4018874d10bf08a4a278c228e9b00c401088350a0208d48238049081e411c3a688c719ce4ae42b78fff0d8a26a443082bb04860a247124031804220d428092391072342c01883df2122321431d885f184532162b788c70c5e4b3c2a5937290bf517ca1990ea806320d461180210a0220d411a8d0b2196217c18a8849106648e4114856f118e3ffc31d932f19ce5114893803117520ebc88e485f918e217c4308c8480630304938835b062607640188bc6846b1d2c11a403184524f045f68c190af217440184d0b8042140446388350e9a411c11a856f24aa04bc95c92710d86342c32889a903de126c15d95eb10414956319863913520aec6df523d99ce49c418a523999461402823c8c70e9a291a313c7bf21d514060108681106620d45ed91270c4e14045bf82c918462dfc9e0944517da15e44bd95a11cff29c482345018c4e20cc41a88390a020f7c92a8c228a03008441988350c4e1f942808ce7143639fc91c8a1524ae151c31789a904ae48f292bc56b0c2620d4a8d83d70c564b3c277523d87220e6c2cf4e7f86b2493492b46db881e0dd64a88ce7143604b499286db1b360dd450a495180c619444a84687808a0dbc0ab4627804220cc41a88392122189c1ef93ef0a1e19444d48f1729ee1efc3c0923d1845189e01088331072339c09693ef0a1e19444d493251b36541a280c0210d0220cc41a8bdb184220e489386870fca308ca2293c128aa2fb42fd86270af22ec41ef83eb075e31e450d8b7f14c635d4510859f06b2140418a8313093a03040ec85bb0dfa17445e44501906a0d649268a150a16140424d846e8d0f00844198835184220e49f789a904b21954328863b1cfe143c3438d9b0ef949a63ea8f890ef532eea228b7f1842308cad08cba9a3f347c3c094f728a9347e68f8b62a4af48e450a4d1f97b630846118bed164a347c75150278d921db270bc7151c2d32ee8238a6f1a324f0c75194e31bba54421d5cbf717ca2afc6208b0d17762e245b68b2f204e111c2ea83ad0756262c67c8cbb10094956a2a85fb184248f6434889514de3464a2f8f4aa04f2eec1f59026a47315ac255850b2a3548ce63a8485003d476e2b7868110420af421c89a90d8508a61148bc6a2bb4f045e38bed0af22fb460c8b6316fe0b2484d4f4d9e9a1ed233ec8c70e9a19f45238048845308a460c511f90d2225c6c18f4aa23b21f49a68a62a1ff56845bf4fff9ffe185c35e50eb90d248f2865c2c104f2428e1418390990b15bc71286bd13523a7c6424deb935237aa83bc27f1b360e5a813cbf717ca2db46558b2ea0230aec7124fff8d864ae43194ef38f063cc23abc8cb086a0db40ca861723d608de3ab823708ad377e12c8fd70ef907060248b7f18462f6ca228377098e1c3c28180650572142c12181c11429131e60c8bed2b4e2c942bc93c11de6377c5e38aab1606307416484c69f2b55345bc4f13a75a1daa779d4df16b22c4c5ae8a250946409a750cc210c7619444d4933d0d0e39fe1ef94f725ba1e043df8c231c7721a42944687935256f478986868df30b2492a46db8a22482c4d48e9f2a0d1a1e50a85112416194424d95eb1e2d189e2fd889514e229bc5108d191ffe537478094de8bb700bc211459fa8aa3a8460e40218042075c34680bb25921a3434388592b72229c204854f0b3d17065d48bdf17ca1b6c5ad459f8a9618120ebc02103ae) (ReplayFast.packedGroup 6 0x1f5c45188ab117622f4420943b108a029c62b8ce090c31a3c42e885890bf1f8c74e485d8c9e216e018862e90b320f4347883710af1f8c75543618fc60d82409c7d719891ef6131949a8eaf4a942858601003d167ea2f859e8e8b21ac3e08edc8dff2edc5da87830dfd1ce6065872c8dff2edc37f8bb48e5b0c144c4937e8e0328745b246ff97662ebc7298baa8bf71a3c6a945a586b200c431c44478fbe4b720e9c73b03e64d04975415780764b2401d8021088e055c2fd85a50d1e074a2fdc40903ea1f8c92f870710ca22922d2c03b0dfe1a3c2d2415780761a3c223803b0042074c0ab88571aa51696010872d088e074c01d80210fc6007c26388ad252d074e010803b003204bc65986390fc6143c28188ad0bf5055e41a88390dfe008401d87e30e0a12f4072930f03e235f445583df115a16940188d5328aa012c893885910b618bc0ab863b1842306c435887914c638bc0e946ff8076008400f86db8fc61a1e25c8704888f00ec01088b70d06354a07ccc9f146500ee010803b088e03e2280c8691cae224a26cca711aea070224dc53709350d5613c825e81f3136401085a5004200ec07c84d906aa0d621c6c55d260d0d56419872d0e76568c2a48551126e387c0fb877f1f1a1ef42018355071a140226cc83300421364396803b0d0e1a2c1a746878d0200ea26cc02106b200ea07cc03b004203e4223c73306b110ce5dd83eb17110eae5bc8f950b6d0d662a685510e09084e708839881f320cc010803b0aa2153438287390e763fccad18839042616940fa840f01f1084e0108839007615342a88ff30e0a15243408213126e3c5c64685391f6a0a1e263801e84271a043d9802b098e007c7da8a991466097c8ff403b86b2008401d8733118e1f642b780311042206414295d2838f071c89841d397da2dfc2238b2481f33cd46e2839b28aa5114610823509b100ee1ac80f9050e008410983590eae20cc01d883528aa511431d865113524cf412b839107be308411a81d281f30d6410988cb004213944198757007620d43d99455224e51149878031086a07d40d881b50c5e18ec32889a9267a410414683df184210cc43386b101f208d42944237846e2f8207ccbe717f22e2c07c8b3084270d641d58213050f18bc29f92ce842700841d5873b058e1ce41ac8833007620d441c8757109218ec4d482570d0e06dc143839107be084a343c7b303ea06c46e986fe875700841ac803b106a20e400e875710662124987803103e207d4317840f2a2a3cd41d5870089cb12f476b43ab8ad6139201dc02106b21d5c419803b07561cb43d9802b098e007c0978a1b0c72100c2a586da87570084018862f0c721944097801f097211bc382854506ce20d424d4367886a232c30984f70ffe011a01dc02106b21d5c419803b0e5a1ecc01584c7003e008439688331092286c65983df0c76084e11a9455288a4cbc0e9c87914ba33bc44a8c2280770d64419802110721d5ca228849261e00c40ec862f0c7218ec32889a9024204bc00f874508b612e4237870508e21efc2a2881306ce0b1c0fb9127106a4cbca2a87b30936074c5ed8879051a184c27b8a6314d20e3c01d9349062a2ec406083af04250d9e31d81f301ca07cc3499127106a126c30984f70d0e0d9ca2f83aa90271c143df84710242076441c94450d2621241cd838b224e20d424d861309ee00ec1b3804703ee2f6c997835b10fa0c545318a690182084e02d8c2321d62ec44f393b90b2e0fbc012896307da2b7c5818c1d168a137c4888333042606ec4714367a88a07cc02283ab10fa298c7d28bdb06ce163a3abc50f0fbe576a3a6c2590f321de23a2d3851dad0eae6208b8917760fac1d5470187361bfe11a8dc528aa511499784d989b24c5c26f8ede89b32d8c5d88c2316fe2d14434870086b3008426c873306b21bfc00c87d91b264c3c6be870503e207d40da85410096103c07288391192208421c8433085a219c1cb952d0c391c068e588948dff008426c87330fb200c43828639097250722fdca990cde097c0b091fe8b4b143c3a644d986b21d5c201883309b24a642fd8835102621746118c210dfe151c2e185a48dff008439d88350e8a1c0437f8552902700840188639069e12f4a5b4757906613641ac8021081e07d4300930f0e761cb43a2474d8fbe33223a2c8390c5e18e454c838f246918062a585471c1513661ac80210c02100c26c854b00621b6e2a38ab089b30084419862f0c722a64096812f00ca007c26c8487097211ba2fdc021106a17ea300c021106620e441a85fb09b204bc6598a991466471a2fdc981126d1706437876b14263a2a1acc3591066286c01087330fb24c3c01887050972150400f81f1036a3cd41cc812d0b82232499e92ed1031170639990cb1d8220e46cd450190ae1142272c4b326211366010801f252e131e25c8c7286b3008441a8359098e20cc50d8c8d252e12f449b85c30b96136430480df10ba382226cca99003e4e14237852d0cde097c87244c7996618bc31984bd06ea152ca5b8e0b003d0d6641a802110660d64263834e86b320cc1ac44c7926e3e1c6464359906a00841ac834e86eb142c317436799122d8a1acccb30fbe482c7e5801e869f308c2d28c20846f1f0c5ef423598361d1461141c197b62fb461193f5210500c62a58fa08043008401888b71cfa))) (q (q (ReplayFast.packedGroup 6 0x30c461b8c3d185252e43e08cc69a9b313442746ff8d06341c115860b0c9e169c42280b90ad612cc35f810f09e11676422822b106e16742478c1f0b3a168473f883d28ee08ac2ce848f28aa1a3c41b862f09f64e2461086ff18924734426946f12a23c8c2ec83a517251bfe347862f0b3a151c115883d0a96123c3d9802b0e091676420859c8cb3072c11d459d906e307c41b8e7f0d1e08ac32c8c49041e167429f85471bc613ba2cec6591a9a39fc3478837217e16742e286fe8cb308ac3478e99106e353432c87e30eaa35f439e93dd2249353641b8c1f0d1e18cc73f88371d4231246a64ea184561a3c319883d0c5e39fc41b8ea100be04c42a58547006200643aa870d0e7a07da750c68f0c6618bcaef822b0d1e18cc3178c751d8249ec2d386011d413b0673f868f1e3218ca750c5cd0c22328a4c6c369131939fe4228e7e9d1b094c3b74e7f908220dc60f868f045620dc73f931d0cae19642d08e8d0812286c45388d9267a324c12b8c749d1b1a3c73f88370cb23aac3f188371892542a73fc68f106e18bc41e854b1d55331e435876b198e51ba72bc78314ca089c7b24771864a2e023b7c76f0ee1394e290851b0d45390e9ee88509c5b12bc2374ca396c654f44284ab1808e13ca37fd3dd14a508ae420822b071b20dc60f422b84560e3437f422b956238b411588370c521bfc65187d31902143c32d931d21d23e242a08a6a9c5b1bfc34787d31c4f1d34a3f4ab19562389c34794fd0dfe1674640485d90ba2e02713c6ff0fc21a3c41e88371d553846aa483849abb210c60c4a6b8ef609e440e4a03a69e214237fc68f0dfe193c31785471e921a3c37f864f0c5e13ec41e822b106e29ac5018bcf186230a461e8bf51aba543461b4a038dfe29ac3478a030fb622fc4514d8d8c1e4662501c6ff0d1e29acaf4822b106e37146c685cd108a38445014e1598b630ba708c7dd1bef21346e9c7110e2e2f326e2c8bf22c529ae34786ff0c9e18bc27d883d045620dc5358bcf186230a461e8bf51aba371461b4d5d8d9221ac3e087831e263862535c84514d533165d98d5d164d29ae37f8cc5045636342e68a6b174e36b45ac4a6b9b324d3c5354d8d8d1e193c3178d07287e3632662c68f0dfe37144228cc49b8b15bc45d8d070c9e4e5c361860f2571363632788412226169a662c68f0dfe193c3178d0b189a08ac5358cc5179a2e9c64e8b58998b1a3c37f864f0c5e342c1158cc49a17152c74e4cc5989a3634535d3ed10a122965b594a9228a29aa37fcd4b108a1bfc662931d0d1e08ac41b88a51a1653f410785cd0bfa0124a86884d10a236dc624831d1a3f0ae47134d0b914a20dc66286ff263a1a3c1158405077a321468585cd0b86151c8f683909a1721045294a138bde3662452ccc50dfe1a3c452859d29f9229666286590dfe1a3c11588a519c23134420885b109e31ac5e485ef1819229641b88d91d56229c204854f2a02152c2e585fd1f311bfe42286fe90bf0aec0e482428e03155470a46ff998a284c115868f041e20dca1d931d0cb61bfc38088bd057a36ec71287b511491c064268851269e1c5c5d3833716b11bfe41b8cc50cb208ac3478a132876516c380885f14061d54428831d066e1bfc203854b14c342fc18a4a13906e08ac3478a13190a2982673c12f202618e429f881d04f20a0c8ff4a13906e50ec509868f19c2211442d4ce18fb63a72509c837198a196446c8f530812284a662c68f0456328c76585cd1082327a65dc8bd114d21864308b6c994708ac41b88412876327e60c8c8998d62132642c8bd22c531ae38b8bc6956308ac41b8a61908250ec529cc491099287660a8bf716da3c1c5dd4a13908a50ec42d48ad8576090c144881c90bf37a438046ff8dfe2eea42ecc5d1765216e62688508fbb37a45b2462388a6554422b422b908208ac3ee86230fae56e445e868d8d1a12f41b093750ead1f76115868d10be12f42e585c30bfa49d452946238fc608ac3ee86231ec51f7625e8f488c47188c115868d097a3a323b7c8250edd188e41b875d04561a3431791130fba1f8c34686331e06188c203943f0b4e12f42fe8857a4ea172a3eec68d106e215a1c6c64f190108ae1158c810fba387c98e422b908208ac347885d071921669a38850871b20dc42d865910b218eca1d88ad0f7e1f5c41b9455183e51dc1c68c1d13131c745e348ad90b6196441b943b04561a3c42c88a3115a22f44c48845227a307a4fbc8ab081607cc2a3870893131a3c455822b10b2355c20548ad91560f7c41b935d006218e40908845114a22b242dc68f0456216a452d50910a108ae420822a871b21345e78c13186e0e3461e46d78dae00aa115c70f0d1e08ac3eb8737114622f441b88a4845720dc115864f2a4d08ae41b875d0d1e216411585fb117e1f8c3114981a8aa3464ae88c208c4718bc455840b03e646ea115c68f0c5e444c31988370eba1c3c42c943b108a20f42fd88d913021efc4558755086e10f49d9943f0b4e188c2a3811504561c324c0d45528ee21345e78c13186e30f45d08b6b0aba0e9476e49639a324f5c6104951a9a62e5a456cfbd187921865d194531775216642c868f10c2408420288370e561cdc38788a5908a508242cc84110c220dc3ae868f10b2193c3178cb310cb37040f887e32375215e41e885690c320dc347885f10c2) (ReplayFast.packedGroup 6 0xde42738be312b6304c5dc8c2918621b2461e886b0c7e1aec994485990d647c43c18d6e8d773774164875314c50de61bc84e7264d0de6347895b14720f7c05c8c4309ce2fd46098bb917c630f431f86bb14160de4618886b0af22c2c5738abb16d637745318a5d13ce267493690dd10b22e84824824f04a209248574a399156229c3eb88d890b302e462184e717c6256c61e8c130c7e2dac5dc8c3110d6377453189e721ba2fd42bc926d1f4a52e434786bb14160de44d8898b16162b9c55d90810fae3a744558b8718ae0f7c164916b020e293c51c90ae8d7730f4618886b01722f8c31f8d191bba4caa273c0b91886139c86f923d1aa63da405c8c4310a2213418e913d24ae1aec714884317611aee42185790d1e083c05c8c492b9e4ccc63593d5164a21643ed8a630ada01144f889e70d75495e6ae913d909a21442bc868f041e4d3c62d8717227a2ebc5da8b8d16ae1b24747513da27a214418e85790d1e38a419b8b1316d22d545b38b6116b201143ed94d10c7e15b45468a6313ce35d435dd14f1c26025c23886baa1bf256c5fb8c1517763c1c6ffd5dd1841354e4ad90df0172310c3478dff1aa61f5c92b91bb108644f292bc7d710a2355c92acbb106822d126a9c8d91aa527de4fb8c7e9ed302e46218ba91b5a3da291ed0df12b61a3c91cce9d0812229c3ed88d8a46b11c40e686e4a333210c5b350df8172310c7e58f80a103256c46c85fa92b702e4621868f2332420441d895b134632f4529501f8fce294a4adc8b322c50dee439894f05b20b5c86f887305b20b5c46f801112b6275428c824f06f6407c0f351eda69e002213dc27b04bd473e4218b64a3331a3c84088b31aa54206843919921014736630854f2375466641d9198a37707cc9ce5199a3320cdc41f8b62a33302e462f4015807200d400a8ad8a31707cc9c34da39b462e128aecead15b1454638e871f167545160f8930ea24b228c892801f03e21c342a39133910618ba892c0b906ea126c263511d983a3eae7d58b44a22730744c4c989183d3fce00d8ff2a1df2f6c2f28c0aa1cb2e442f28b96a0ef2e446e28b96a08330744c4884ca043310c802cc5b17e53ffe1928c589fe712b45424fcb90a23ef64218c4c9f43316c61c4f8190a23d9e5bf8f5386562ec27a4c84316d13cf6606871118213cb60e580648ceb19d48c54c538656314a78cc53f27353c5e3878eac9e272dfc76bc32b1b493b2e19280089d8300d44954ea1981a316c6084dc5973e38fc5cd4d0b9732210c5aa4ce782ce24aa535cc31187a21ac5f18c13186e4f2c3c191f523e229941138d6e82b3114422b933d140a0a2c0ac83da94b7316c50ece77179122965f08c5b17b9216668c88432b9d139e5d58dad09ce2d723abcc0d0e2e2f1239cc843193d16866358c188b3700245dd832b1711139e4218bec89c3210c60e446781723d9a1b8c84d0457374c5e4871d184d065e5ec846717d502e6115819701721a0c45d91ce817302e441b822b032e37141b887d3263a196c7c4856d0a1e29aa1b8cc810173211434788370456065c6e2883d0172123c245837109c2168431744e1917a152c2b68dbd10320af43dd4371832e1f6c1b8822b0172123c41b883d0d1e1ce431d84e11d8222aa270c0b90e72166c32d8371226608ac247868f106e065c6e288ab0336102c9ed84e109ce01142a98d0b0c564c7c3ab831124dd1ce605c8371107a51dc115848f106e1a3c319812127121ce479e951f07be21646bc88a51825216650e8c3c8e7308ac34780b90c5e065c2b68547091e20dc6e2861109ee01146be8d0a86e3065c3ed822b017220dc0cb883d0d1e371474e87390c76196c98e85a314b60dc47508f3d10b222aa52dce9d032e20f411593892766039483b8ce68e731a3c74e822b0172123c41b8197107a37143178547006215b49c48a5b1e7a1ce4a8f4a5b8c2213dc0228c1f189a353205cc68f0172296c3ed819694b7065c42dc8bd114502e6420868f032e3cb442d80b90c76296c41b883d0d1e08ac760c3df27123cf46708d79990a2d8a670cc1316d62e8461e8bb9165a53ac6c7915094b721041158611106e065c6e2856d09f213bc02284b31a15169e2a386388173065c3ed868f0c6608ac41b885b14b602e42d385cd1082048441e947711560f7c0538c85182630f4452cbb9297222945964c859ae22c9252dc6112bad216e34781971082321441b81970d1e338442d8ea114b521661ef8d79014d1ce61ef80a718ae21646098c3d17ea2ee45968b87030e0b2439c4d7990b230c461e8bf517722cb4a7f8b8690b71a3c0cb822b106e37143088ce110b615b49c484f909de3c8c02284b318ae35e242dc85b183d3a869c4822a86e3066c30883708133184404c4e7f808a08f26e2c7350c5135e660f8d4da666213a52dca5b183d342e37f8c1e86e343841b8811894b73cf442c46ffa666507a26fcc1d18162c945a284df14b62ec20cbc1970dfe4c743f08e1f032d341e5fb8b2f16da2e2419e9524998f143c95246ff9902065a2cfcc57189a2daa2ced53d1af22c4a0cbc22b0b3a193c341860b1a0e210441e862f0f661bfc015856b0a8e1af435f84f7117e053c0cb8845008a00c42cf8c208dff1674341864f0456341c30585a7287e167432786830c5e211427d8837108220f4a2a86ff1b8a4f046248d0b1a9a)) (q (ReplayFast.packedGroup 6 0x1d5420384670d1a083c098819b19d643a49c180db062214fc285801f13d608b40db826104f208be3d4881c845b1b8c0e28ab083371a3c1ec8f03080e1a3410780b90962151c25b8541254a18bc31c90bf1532372c09587b5103a1b94160822d043a0c5a098c0df0d1e0de41ec8f0301f2101c441875508ce1a3410780b9252e066c67585c321d24e0c06d830f0b9a140c29f89eb09e6011c098863315324c5433787bb02be08ba098c047287e42dc0988f0d045f207411782f71af10e2e68c899f2b9e21820cdc3d91e06101c34680b90962151c4f592a50c5e18e485f801915324c54a1f812b108e066c92e834d05ee045411081f883a3348c6408cc70256138207cc0f90d1e0de406f83d9114629ac45e80b903a2170c2e6838b14b622921c5c3790d1e07442e185cd01be03e41ec93a30e0a210c9be870f25b1074606f80f90d1e0de41ec88a314d622f4781843b087a10dc05c84b10a8e12f4544886313d64a9431c90bf003250fc0fe838b022a012c6788f6881f31a3c1bc80df07b2228c53588bd01f2170c2e68a5306f2037c34783d9114629ac45e80f921d2142c2e185cd19d63c0c21884370172220c2448607150a49d496980190c662a6465182f71bda0742244c5c319d602e431280d90e1a007c38281f10eb903e61bc80b91165037e05c888306f21a3c06f84091d3a286c47887db0a96153c317863919d6170c09680db0b9a19bc312853714a6210c63a88a501f22cac2c18b6881f310244288c5b063a077c9268b4681bf220c34780df01f2071e3f092371d5503e606f80b911060de434780f90b8617340e384051e06286c47887db150a210c7b4838b97b22f847238bbe838f0de434780df01f2170c2e68fca821b1cac38240f991060de434780b90962153c2a384bd096e15047818eab0c5e18e420286291532372c09680f90f6a1b9440e81c50581037e44183790172037c3f0850f1a4601746ad8cc9025a04bc1c7801f1f12323a06fc88306f21a3c1c585c30b9a037c2028f0314361f6c542895a81bf0de4347838b0b86173467580b911064a5c4238c7301f2006406f8a85021a040c0e385030c5e14cc2a987db12b5071e8ec82f70b6a071a1c5c38b01720de4258854f15123c0c2028c8910b90e2e05c837911061a3c94b88f1097a1f8c2fd84c7080a33ac2e18eab01f200649bd81b101be1c14423810d02064d2c17b838b002503e634780b9003e32cc54c825f091203e48ff48839076220a535c3d908163c0a459c4b1097a2a24529488386f21a3c65e88b31892220c9fd91330a8e570a441c68f110629862048a611d39220e1bc868f11060f649fd92431e05220e1bc868f14d631fc2588ceb150a49d465986391106152cadc4c7f8172189486c4a6b86f229ac303936c94d71a3c65e88b3189202e4a0d4a61914e152c89948b386f223c425e87e319d64e4c1bc868f097a33ac2fd88b306c2298406f88831965298625e85c319d61f8c65e80d90c0e44943ae870494b7210c7b44a39ab8e2c742f28b2293d702e431294fc92b730744c4884c88cf143c3f08cc70c7204ac7e143798d1e0de423387e10a1e387c3bf825d0032331a1d4d00517dd08ce8aa82330751221662e8b8888cf0de434780b908ce1f842878c7f0c722a640968cc28d77102402e44e1995e19ba233c7e11146143c63f93fd110a09643bd43798172310c347895b06f2104c2338c1317c613844d18ba109ce27ac61e863f17ea30c461b91f514c6299c5088a5d133a35d43c1886b0af22b9c55d8b8705a219d4839932b13ce15e493686ba89c3119c1bc895b01721384614950d14d513863478379080a205a233c3790172310c3478467080e22ac2a584e110a20c7453044e186f2119c270868f1b7622f4203895b143628e405c8c43114a294c52d884d18b6374c38c923303de2d2a52dcc2714b648cc42681ef26c928e62038df924bd119e27083790172310c3478a39041e119c5ea8beb16f22fbc81091a316ba210c6de8bee88cf13843478a39041e256c1bc80b9188632ec2338de91bfe3e846078b83234646627d0c57910a221347d086c90e2e42045be8b7110863a3c5a9508190860cc4192831d1fa649dc58982bf250241de72e8fff836207f27d0cc0d1702468c8e74dff983236f645e884d26660afc6de8c6a9bd32e2400483251bfd32eea3b8c43114a41dc2bc8cbb1f42309c5c28a532afa30bc36482d11bd2214495489d70f0248d49634fa198863ffa65dcfa1185528e605c868f18860de42708405147232ec6f4901f9086294a6f4cb851bd22da251cc0b918860de42708a391fff407c42187e71ed321444268fff25fd28e65bb821f167a0cbc42844e186f2256c34784e709c227ae3f187548d77279c86e94a320f61b4451c88dd0ab625144f544e18d761a3c1bc84e70172310c84084e10172310c1bc86bb2102437c4218b7f1c8e21445e3832f168a1cf47b450df9086302a840c68f09ce2144426870f1ade39dc93b8f698fc635f2799cb79064a2d726b7cb85064a2da26a9c9051202238c48680cd093d28e646e88e3120224fc12483a110b7048c1c246bb8d1e0de427380b918862f8423384070d762d6c9b58b3d0e3e3cca35dc0b910a20cec5ed91cd1679119e05c846724c62142273c7d710b50de64ad868f0172139c1bc89a30d7648e45c346bb8172) (ReplayFast.packedGroup 6 0x22ec05c812f075210dc2588301174e2edc73b8ba8860303e406f85a7025e0ea421b84b106c2119c45d80b906022f845e685e9113d0ea606f868310250c0606f80b9086e12742a384b1288618ec7358a6314420c0473b8bc90e22392a1b0c4bd11e2102421b40f981be22ec05c80f917be30bc5f885d306c2316c612436181be02e45ef88bf176a306c2e98c5d17060d841a091cd16910d8605c800917bd03e61d480df117e22ec05c84670d0603e45ea8b9317562fcc1cf87831eb6298c5328a211cf238a473b8b1f17820d84107837907aa2fbc627834d0e22022470b956728960764151927c86c3037c45d8bf301722f5473b8bc1117e2eac1b0832b06822de48c58b3e86c3037c45d8bf3117e1a0c7858b3f17da47341b040f981be22fc45d80b90b562edc5d485d3116602e42d5885d01be22fc5d485d311762edc07c87e31d5a1c3c38f8d57167122d659c8345163103e606f88bf189a2dcc42180f890bb02e406f88bf00122ea231ac2a7121916ae06f88bb017216ac5f08635066e0cac1a08b69170a2d2c45a91cd183918d606f88bb017200245f045ab8752037c45f88bb0172119c31a832b068216ac42e83d5116b4c24756485d81be22fc34187e306c23ab473b870f1aae2d1499d8b3a8b571e0c06f88bb01722a6c57d8ad717222ddc59e920f14c6299452e8a691442089c47b885d114a50ac5ee8c510f820dee0448e4b11fe16ac1bd485d81721f8c6ab918b0e1e36c45df4635801202e44288c6310ba2f721d4c0df117602e431a83a917be30bc5f88c2510cb174c62d48638f1646c21d4c63501be22fc45d8467075221945f78bab17e61c44427831d06562de4204886290cb037c45f88bb0172174c5ee8be118a20c84204884f063a218e92f81d92822218a1d4c63501be22ec1d4863501be22fc45d8865197d22ce62d8bb2913f2144441c337203e2da2432c0b901be22ec31a88a510a20cdc9858eac90c721d406f8683143639ac7ad863b07363cd46e0486198b62e0231ac63510bb1f8c05c885d17aa17a45e0933b17d921763f180b90ba617745df933b17b518d606f86830fc63a7445f88bb0c6a1adc3598851063a4d1c8f5885d176e2dcc72291f3008a2e9a42ec32b18a62e140228e4516e918d606f86830fc63a7445f8851189a31547da8dc10fc6037c34188ab03e2070c0db8865071e18d242cc84316fd166e5ef85d317e1119e06f868308ce166c40bcd391146153c2a5950107b233ac31c8603081249d22cdc46709be17ec73e859a89bf037c3418f2488cf037c34180b9117622fc4588be51872137c61587110b36119c5358f3b1d0e2cba233c0df0d06119c409c4091d3a152c2a7948b2885166e61c8c2b0e2202e4a3544df81be22ec4588c3901722f9434184df01be22c405c8be5117e2eec5fb859b17ee30848e68b4f068202e40048be48f7b0abc0ee902d084d1d7609785a48eab1e0c06f86831a3228bc7358d6b1ec91aee388868f18c63ab4799468fa4c6318a314c55f056225e44ee46018e1e1b922d3c0df0d0618cc2d386b30b8516d662d8c2a89cf0b340df82f286030c045bb44dfa2ca322a244cf0518c63092233cb8918562eec9788c38886f037c3418ceb2bca170a1eac3d50e22567a1eacbdd23da2fba1bcc3790642174c42e83d50863316c5c243d58ba631a21bccbf317562de49788bee86432ddc5d4830198a24b9a130cf81045b2f6c098c5d317d903e67a9885081bf037c41a80b901be1a3c010813101f2204c0e8c50f126e4bb4223413181be20d409841c781820c2a098c13101be066e05c85fb004104c605c80df02ae04c445c840b113e22d407c80210d1e4a5c263819b0c7618bc30081c6833702e406f802101f21a3c94b84c7116a4a640ab81311172102c44f8b990336382c0e38553003e140c315866f02be20e404a831101ae1c2439d8963184226c4a6884de838f1ecc05c81570c6618bc00f8503025601940e8883907aa071a0e8c0b902ae008439d89f6838f0b1c3de419b8172037c0ab80f9116a2e64347945502620f7c2d3812101f2037c8939391184104c606f80b900421a3c40b40f99066037e3478379038e03e406f80b90fc2074206fc0df182602e45f180f9187a18fc0e38ba110da0de43478c3107b23c0c1ef819b19d643a427d850b026230a4107822d186e54345dc8a6b12ca0e7c9c180db061e0c445348a43165a338447b8187225e109419f82a3169a070c11d422d9cae47d2098c379038e066c67580c10d1e0f6478183df01be30c407c8c3d01722e845f18c130d1a139c2038c37170e47d41688a631c5e04c49d1870d26fa07649958b4d06420c020cdc3790d1e071c1ec8f0301be02e407c84b1097a5284a86840b0336307a0e3c0b901be2f8c60983790d1e071c2048e9d211a229c3df8a61187a1aec31f8c3110d61f6c3f1854f186e23646148ceb23ea1e0c36480db14c6299459689e7044e1db41228c9307762dac05188590b31071e34780f90262071c09880df182602e45f180f9187a18fc5c383790d1e30c4435822d2a1a2ee43ed8f0307be210c99594b918ae377453488f708420a8c1308d4719d5098625e85470a8218a431c881d025a1ed2116c0f901be0de434780b91d561f8c2a5854f294218e40978a848263037c60f40f9a10e037e1bc868f1106037c1ec8f0301f2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x66a02ec0df0d0602e407c805d0fc2143c1908eb3157a228c45d836103a209541938b6a83a303e402e83211742037c3f08eb3187a1a0c45188bf17720f5453488f71156102c45d8c3707be07448dd8b4d1ec24eda194c3291659017607c80df0d060174945434b8f323e2c40d405d81f2037c05c88bb117e22c4287832100ba102c1b0834b17c22edc5f985d30752220c00443a981be1a0c3f081d1237636cc5a5434b81f2143c19080df06c202e445888bf11760d2c5d58ba90ba622cc19080df0d061f8402e840b03a246ec99d9151291d0d8606f868326010d2e07c80df116222fc45d834b07520d821eac919241d0ea6388832101be1a0c1078fb3157a02e462d930d2b3e55bca6c8843093252d41bcc56b1e510d8607c80df117622fc458834b17de02e45ee80f901be1a0c45f87e1157a22c445d8009064e4d3a1a5c32101be1a0c3f0805d081602e40e891bb26764544ab7432790864b72190c50f0fc2037c3418cc9139e18e4a55941c8603210c57842d580122fca146cb9100122e4a07cc28d01f20b5473e8c3685ab0a3406f8683102e03e414680b90bf6037c34182d50912268a16ac0f9170e02e407c8be317ea15e414685fb1862137c61e878310d630a43e086c905aa2e84168830085ab03e414680df0d060b548b18bb885ab03e455d80b917c630c414687e709be30f42fd8bf518520c841648b6b05a60b541bb8ae7064e4c241bc432781720a343f384df01f230c45f18c3d0bf60ddc5fa886b18522c2c5738abb064d0a3607c8c3101be22ec45f88b1186e2ee461e878310d60a341a583a917421a349078c2910262994359822727f2510a1a5c28d0b4e03e461880df116230f443588bb186e22fc3418a6b025e10dc1b0849d096230a45e787550e26287c725428d81f230c406f88b1187a21ac45d8c370f0622fc5dc828d18521f041ea8b8706962d3438a82af1c2e468476f8a3d17420e6c5178c93048a409a1a5c0f901720a344dc80f91862037c45d8c37116230f45fa828d185221ac3c187c107aa2e1c1a58a65044e409c1228a63144238645e786830812286c60f923303de579a1a5c0f901be22c461e8c31117630dc3c188bf17724614735920f16d618ec5d0834b1f6a3a146e043d581f202e45f18c3101be22ec61b88b1187a2fd41468c2906420dee164932a86f321ac3c187c114ca089c8138e7914c6288447f87cb243a1b62193cf5b10c6489c1d8890112d2237425293090f8221ac3c18e4b143e28845178a3f204e332cab343218f821b242bc886b0f060c064bd8a3114c60f62146c0f91862037c4588c3d117630dc3c188bf17721a0c3f188ab07be0a342048ba1241e29a447b8301169a3d8499443018fc646ec60f42c782ca04e4816428d81be1a0c3f188ab01f222ec45888bf0172102c5c383010db60c848a287051afa1c1c01882c70a8207640d881b5064e0b245b588430f66125ca00913123b20a32193c0f901be22fc5dc8b87169a0c9c34187e311560f7c181898b1a320de2190c6db01be22fc34187e31156102c07c875d14850c0607c8b8717ea0c841bd82c906010dee07c80df117e2ee45c38b4d064e1a0c3f188ab07be22ec61b80b917c62c2c5738693183e1cbc5e785d106f2298c53489e71c5e23dc18283031962445c06787bc86f303e406f88bf177230c44588c3d117630dc8c2932a864303e43988c1e86034cac07cc0df0d0603e419093fb06022fc405c8bdf0ba603e42fd8c251cfa3852180c32101be1a0c07c85fb041e0c04218837901be1a0c18095e916f203e42fd8bef01722f545f986bb22e22cfc622901e860303e42fd837917de0c845c980df0d06083c233887528ee02e45d5839f1cfa228c5f98c4f06021e0c1ea87111eb626a48d08edf14c6213c59f82a314420c740e48f2b01110de619080df0d0603e42fd820f06f20dec218c7db23b622a21bdc0df0d060de4af480f90bf60c841bd868f0ba610c405c80f906420de42fd837b0d1e174c06f86832bd20024192901f0d762da2347c0df0d0657a42fd820f157a02e45bb8be11cca1a3c8b88bbf140a2cf42b5835d1ffa019415c81c9297a550c11d437b81be1a0caf480b917ba2e042e98d5d0fb90de619080df0d0603e42fd820f08ce21d4a3b80b906f20be44518e7d0f7e15142a7885d0d920c0431d8eb514c6299452e8a6913ce288411388f710ca0dec2bc85d30b2625ec5298c5b05c23d221bdc6c915362bec56b8b9117522f84628837b11492196004890e90bb2f745d98c270ba633144288341168e39dc986889d17910de6aea8378864303e406f868309120c84451854f2a02152c67586031f310c8642e80f90642037c3418e7d22c62eda42ec0b901f20c8406f8683091239f45f08da317e516ae3c3878912090f6643580df0d06292a190c5fb01be1a0c24480b907b2458c3f38321175621945d943d98172037c34185fb07b2122620488a687b3104c3f38321061e0cac5bc85d310c10c3e0048c6317dd0c0606f8683198103e606f88bb117e03e41808c2f061e1a341ec430f81be22ec61785a7117e04bc1b083a909110c0607c8301061d0f669868812861f037c45f88bb0d0616ac10783d914d63c0c79d88130b9a17fc35980492886151c675830f06224d8c6db884c9027037c34194fc8b57037c45f868c860303e42d380df117e) (ReplayFast.packedGroup 6 0x45024b2c7bf1d15258e8a486a492b715dc3a784f692330afc3a78ee6921f225480391c891e3184c47842f587d60c7c16482f491e31d2c6f341478f3e051a2bfc57f0d9e26da46cc5ff1a6d22e63308f1a916f2f9c31f8c4091670d642e148b180ba2f0a455ca232af122963ec90ba913f153c27b47ff9196184c3ff43758a860dd244ec05d16f62eb46018c010fa629e2441caff00ba2c3a432c67310bb2e2c02e8b7a906321a43e287130bae20c4339882b1aed20c68fd8cec902f2ef4409c05d17591f8e3468c22849f093c1bf47e183ea1c1a3eed49917111ef65f5857917b11e663398d5519ba420a3aed09f00ba13d23a8cb7323c22e2236dc3df07221b6235dc5410d751b6684e8eeb25591aee3ec937289eb13d45eb4619a11e55048de45fb9a064a441c945319d9e4ab444a44e3912a2eb41f58b7a89bf07cc66a44a9894231ba24bc685205d1206367878e88ff0b343c7844d8da226da17ac3af1569075668c8f4a839323b44e3857920f216dc495800d095104d66c08a068223090411f82b903a9040e6ab854f18c1040625780e5890a13ca06cc9f1038102de022849702021cf40818065016e0afc2b987550fb214e440e40b7892e040c032804502021cf407280ad0eaa14dc06c80b70c22185425988431e3220fc30383590e0a025431787bf0fc61f7c09a8c0b26b63f44a2a821f266a3082072c497020601940808369008a1cf49d280e5108604442578a14822304041b480450e7a4e944218a15016e0114080873d0c22210c78c8e2c8207040439e8102820320fc05b86190c0e125c30886150b9a03641b480450202025c42185a71e6e05e408882f5089a0afc0e48095184211fc09a8d59039911fe2b9812f134611fc338929709e6140c2a792ed103911fe4268c0b17da306461193d50d4a28345048d7519de3ae40e0444d908602dc30c8c490c2a1844a3d4111816e18642e6811105eb1c3c07590288223040404b811103860da40808097092e169c022801f03af120425586da839303640e4411181b20da479b82f7088a3972080c0b70c0e184430a86190b9a0364080849d09c6210c0eb82bf022207266af81cc82232fb45ed8c0b0af207044f88cf92b02164a080c843016e11fc08880ad092e184430a86190b9a03641b480450392113412081cd1cba06c46af82f50202233c6fd447f892e02dc30386110c2a18642e680d906d2011442185a71e6e072422680630aca09040e68e5d09e6343c9aa81b1087a11fa24bc0d906d202cc0c78f36889b0afc0ebcc4928f507361b4804520ee09020e4c74f01d6137a080c369008a217c03280450ae613cc072c481003d02de07280d91b2a0734072804506d2036408d80b70d7636e4080805d03ae03ac0e482b900ca1594281952309f107260e680d9008a36e41b4811b016e01740eb80eb015a1aec1208e5d0362007c0e484ab274e01920e6c6bb008a1cf425984f70aca0194081c1c905723972080c2dd224e03640228369023602b405b8db90a62040c421810082070da402282bf0ada090472e84f7036212ac00f41019886137a072c0451f9a1d2439e875101d62ff206cc1cd092e17ec06c80e502021d4407581030d7604cc06d80452512104425883bb072e096412d8065003e12042264497820604043a880e50bf61d24422874f0e1e011424b946528c20f5c9448bdb183e1f942a9868528c51aee1b480b30d07063c77e41cd8bf6040c02281cd092f12c42788543250d073642281010ea21d2438781cd032a51ea0e6c5fb108a04043a494610ea21c3c0818369008a3bf405981cd09022f6c60f94630d0a125a2fdc8450bf503ae02e80ea8bf704043a88749289914c63878c43205113d62bc8be8892f15c42788dc70d7d0406072810306d201140808efd0a62210c0c78839096212ac2a0849709f2006406b883103fa07241208065057e122c341410181ca040c1b48045016e02b405981010d76023c2fd84ab09e91aee00e8843092e12c494245fb811e12045028065057217ea072c103008a1cf4259853109ee02b42a28d571aa203920e6ca0510160192081c04506d2073439e86bb0206042430386110c2a186425986d9140a1e643ae82f68f33281439e84b31086375c072801b107e126422c84f30ada233a36cc1cd0e7a011436c87548ebb0874385475589661b6e2b284f28db30734421873d06d201149d28611090214dc00f809307ae18dc5fe46bb80ba1a3e4218bfc8d1b01745fe44df989240a20e6c8430c0e184430c868302120da402282bf0e9e4a0472e81b10bf628140e181cd0c0e184430c868d003e120434180450e9e15cc26f84f28d1b073430386110c320da402280d70d061d3c0e181cd0d060afc0fe82408d0731249714675a246301a2fdc241089e0c440fe453186d2011477e84f709ea063c29885a7940a4e8403244df89620da402284df048239740d881fd01ae12ac24b44df90720afc4218c492a2d125e00f80e50913070c0f7823e88ff11c41eb853925ea208c624947488cf006c072443783e64c3a218c5450aa21b12205c05d17290f6619a83eb241a0f56717914087532dc49298b5286c32e848478b6a864f20dc010432182d2059c18241d19ca611fa0cdcbdb17da542400440f99d8e209c33a40df9756174c5d440b998162ec45bf8ed717b5017602e80df116e)) (q (ReplayFast.packedGroup 6 0xf548b543cd950a30ea1c5c5d10ce618fc93289e319f2279c6778a0b14c6225c150855710fa43dc4d3436f8ce6278c67c89e719de282c7648ec70542258a175cd6705d50dae8a083af1f4d0d3e1e6844e84471b9c193420b96fa21945bc40d9906e00ee01080d900761efc1a7403b8042082c02e90c903a6088c01d88331abe1394823836a869f1cec6be40d980421cec1ec8d5700ba00ec010873b04160dbc111838b069e20e41ec88331abe01746c987050b4a402424e812101b10e2e39d836f0c2e291c34080310b4a18bc85f943f0d6e046206cc6d9071603621ecc0210f7e1f641ec44e5984614c45378d192b9e30821ecc02103a6088c02e803b21920dae4198d5f0a622604537434f80ba20cc46a8609069d088e010873b0446074c30242239066082c11180210e7610d46db422380421cec21a836f11920afc30c420b80421cec41988390446082c1b588c9057e0f6427287ff0c33249cac48dbf0c5d139654a867d0c390f66010873b1b2508a633f84e48417008410582230e76364c010420b9072008439d805d007620cc6af843716c61b646118eaf1842082c5d48a9b15f62b5c5ea8b1d07b22dda105ceaf176208a45928b7f075e028c6ed92190c323e945f8820b172508d602e90c88447088c419945500ba00ec6108c23176208d49628b988447331c00c88390042017401d82231902368c6db4c8186d61cec46587ff0092074c64082429b47331c010873b0d1612f49ba8da28447088c46580210e76017441981d30c0a0d3a6d1c05d1066308c5bf8c2128aa008401d8d5f097a00c438294b70f7e18c431d95290a51088e1b580210e7620cc43381d31b46181430e8359252e4a64259930f044613ca302c68b097a00c43024da38e760d6439d80311b45320698d8c809b470ae4ae94cc78042368c6638db700421cec018805d00761a049524cc7803a1cec9c284bb0e1607cc6634db7906601741a74da380421cec8a2801e897712ec3824d5f9abe017441994449af32ed44378bbc9abf20cc673cfb9180d0ec63c683b120b51a4634892e099ab07c466a4cc78aa23a225a4c6671a01025604a801e898f2e941658b6e86eb4d0c6004257832a233422c413381b6425a044cb4101122ccc19e8b111faa3f4c18e805d02da2cdc201813301ae0c52099c089168601747e98fd5166605b459b8403063a0cf45889019167e17640998b49198e4de41c8812d14b2339c50c8d791abe0af412b87d9003e131c0158375103935e6426884901d62d1c99987170dca2cec24283131e6a007a6afc31303ea097a663c089168601745a88fd31faa2ccc0b68b3708060c7419e8b1120322cfc2ec832507360f045a79105198d339e3da8b44998f21a459f867315de2b2c59e863f10fa298c52e8ce714cd2d260448b4300ba2d447e98fd5166605b459b8403063a0cf45889019167e19cc2ec8133064a2bbc565863b16922d3c4348cc707364cf443e865714c629745338b3d19cf279c6ba8cef1422437483c82a119ce1a92663cfd5011201740b68b371fa6100c663813316922d0c424839114b2357c29b8657167a368438786e5108d357e7ea8fd3011201740b68b3726f204b40998b49220a19ba663c53b1d3e331a5a4c8c3275104ce0448b43063a3f4c7ea8b33067a2c445a0805d1af205b459b9019167e17645a58c5b168e4d5418980d703ea391c59d9233168902265998fd5063a3f4c19e8d5f118a2d3c4668b4b117e2d440208b371af22c440ca82c307360ef499e83bf26aa0c4c06b81d91b4604cc6d98b491eb6298c52e8a2119de383c3388deb003e07d45a38711011136ce4d493ee9b470e640da81f90426007c3ef84b90a0a159c64985530a723eea161c44f21f20b0a6afcb11032a2ccc6af8d791b2b115c04dc09b08a535e6203840316a2010459b4d5f962206546af8d791ad735ac3694d79962206546af8d9508b20af46bc4d95969e2c442b78d5f0c760e6c74f8d9507be101c2168b510c4e508a6cacb11032a115c1418d7993522d026afc1950ade357c3614d6b879e4b6a6afc681168135763448dba9ab7065430a86c69a8f23144454d3996ba2d7c339805d16dd1bc637892609a6f2ebc60b8e75172d34ae14082c0816302c400f4d03a4c2396c81b4cf1803238242a7918899d71f7c4c34ce1875e485266ec40f0721331e1c9903d02aa0192633c2c918cd32ce9058cb3003d331677285fa9987096c1cb4cbf8f9e0fdc44a4cbd919a572a217c42f26cd32ee257848309dd32c6a538c3c995f12ec7764ca3965617b45f04c8b9472551c64585cd1dd928e651c953099271f7c2828776991f1cbc1ac4c8baa8e12d4644d08b165a2f8c2f58bce8cd7019433582b9297932062088451043a4c3a63fcf9718d131d62e585c5096a1892634d4c910a131863e18c3698a71cdc15f823a8bbf177c4264c51832a18544c64c4f83e61cdc55246098c12219a4f9c58510ea305c45b93e513ce27ca626c6850b9531167fc91f918d930be3ef933a97bf30f42808c3e956b114c22b8f412aa12a1602e8c0294f301746024a6b84f20b0a530c34d2031256e30a804512b50676022819c94b700d401b9245159d0a8644982a1112d292e399873b0081290e1b48d2a943717643524a1587be4062503c789076a3d2a4fbc7871d451646729859093d7100c18d49b9866e) (ReplayFast.packedGroup 6 0x480a36fca85172e2dc45b586df152a17946b88b548dbf342c58b8585109221d416e88470bca214442683370e1e2e340818b9b1b8a1c5c15f8b8f1cba011436f86e30ada3afc2794b6b966e521419d8d0a952b210c5cc4a859746291e41d8b989407017492d4a019b4a2e424d3c3571347181c0ce48a78d12229a4c0c17102ee52a21f9d253233e4122127c2d111c6237c48883f3049d25464348fea87ab0c7c1ea472d85921cb246bd41911ad1e662e7879892570b2468d464190e232fa094c33519c103862f3864081bb01749d7401f8252007a05ec0dd003d02ae055801e815f02bc00f40ad815a007a03dc07b003d006e00d80bc8033006407045c98962181c2e44239838a08e411d87490091249e0bc86be91f3318c4278719169523562b584b109dd0d3e1ae834e90cb22fc6ae443388663102294c8b7182d02ee4218841017601743cd812f0f421e042948865106a30f45d08b6b17c62cb41d282cb014646f419c8323169a47345c348818c7e3792432c8650a5201743c9812f106a52b2432c529017644b4996805d21e605cc43288351825219679087810f3604bc02e87a102e61e4ca618a67142229744ce8a651cf2298c4f3879d0f3e46bc0738fd7026e20d461b8ae716162e84432861d179d219631f85e30aba38dc86e86ab0cee21943e383f70ff60a3c824486598da452449e83e70246514a294c0bb0f2614a45b48b5b1cee30bc5ac452982e602ec097852917222e5c8728da51b424094192870f166e040c5b84529817621240b985291512310c3f7c7df228514a605d805d0f3605cc0b685290f3a1e7c8d78851109a1c740818c2f24ed14a63ce879f0f3646bc0b9879318222f848d18437170902ee02e879b0f2605cc09787a11fae1e743c080bb108214a45728b09187230ec6088c27173e2da45f095972be2494c8d185e51b5a36845318a5d0b062e145db8dd313ce35d46778b2b031e0f6402290dd197e455c715892b21662fca294c8490a5228e462d8b271ae22d92294c78101ce14a45cd8bdd185630b45708b052a7e30345b290db247617948d18da114c629745018b810e3a279c6ba8cef031e2f2486e918d22ae011449590b317de181c71545298e2254143f787111092233c3d08781110214a41ef8865063a0da40b6948529b514a63e288950a5229bcaac8d1918b6494c4a885e516b522063e287112ad621ec76e8a5d19de316c449869b1a6d21963c0818f02b2114c151839b20b51fbe388946c81771e4c05d8835186d02ee02e879b0f2605cc09787ef108202ec4d18be3187a30fc5d08c29182652b45b587c50c7e0e9465890eb11f20da41ef9019170d1fbe420805d0f361e4c0b9812f0f3e1e0405d89a317c630f461f8ba11852304ca568b6b165a1f1431f80a3074a140487588f906c219c41ef8b87063a4a3ca79412b8256007a3d1cc63187d1e865008faf174505ce3cf8db2825f20d4097868102e5065e00482a882e701740978fd70f3a1e043d0884102e6304c61f8be3247621a452e8cef0ce204b444b83df264a0584777417390821e8402e879b0f26233c421812f0ce21e7c7eb879d10ca05cc02e86710f02065c3d1940710d2225c5378d191d4648eca5f87dc8f4719c4096805d0f02465caa98eef039321a444b863b1b09065e0968d2318bd05ce7eb812d07be34d43c9879d1fae1e7c421812f0ce21e6c02e88cf0f4221044328781039229745338cef142205cc5b48b6f16c221a431f85e51b42065c44941c990f63d2c44088b70f4505ce3c9879d1fae1e7c421812f0ce21e6c02e88cf0f42210443281370f0205cc0e48c3b182e38fc61641c990d23d2c52e8cef112607244278da51e79072619b832520fe539497f417387be19c40e488691e96298c52e8a671aea33bc50888930f7e05ca0e4c05d27fe2144812831d280e3b545a841738b0621a444982a102e62b9460895970bca36b4352802f229105cea048e7702e618fc2f28da1032f1fbc35141738dce160c56e8bc52286310c7848beb032e0c940b981c890cb01743c08be116b62f9c434886507be23547a58a5d19de224c3e28bdd17b20f7c02e8be71bb22c744938ba9066e0fac783885116ee2f5484c8a88924f4cf410f818f28e123560968d3490cb01745f38b5b223e0ebc5d494e5043e40e438f8b3c8f43210c3cd8fd70f3a305461e906b16da04b48d18b89232e2eec69183371d8504be7eb812d0f3e04bc0098cc2825f1e7c659850f0c720554097806523ce007a1ecc6150c0e30441ec8bf28cfb065430a86be8c3b1f7c6be46198bfe365a304c82f0bca164a049c40322da26b41e0845108a63d04535827900ca3564926809304be47443d08f871431181629d845308a2056c14280648b4b2a149f844e5a6fa4e8a1ecca850d261394308959707b230e42d4942d17c212fc8ad8c370bb2039c5848ae518764fc44678da110a20c742d28b850c0a278c52e8a090b2621f450d809705ce0e6c0bc8b691bf60bdc05b93608c0b33bc4f78ea5112e0a8484190b302e61bb40e445a5a2b630dc1978325169602dc5b444e589ca2f348ad8c3716961c8c6d5428790e2499a06bc0d7050d13968ad8c3709ca16945c285d9109a1c3c08191128287050c0a58a1a8b4b456c61b85d9186e21344289113064a3d22272cbcd22b630dc61387171b550f6654292f887ab))) (q (q (ReplayFast.packedGroup 6 0x3e7c43a873700563642552cf9f10ea343c68d8a81168a00ac6268d1710ea343c5528b450056374c6264de78f0e306a6e9cf9f0e66346c3828f9f10721ccc552868d0d76231c0b68dc787e237065fe8dbd906e055a552cd1b154931368ba8c1e8977382c25d80bd1899348615080d69a371f647cf4d17906e1352687cf9f178e2e7e3ec8fbe966f00245ed4b1788762072552ca811f3d286e5b1833717611d8e45e8d208eb3153c84a470997fa1c2416e869300ba05b2384c0d917f9172643a85818056353226ac41d1f3e1e0468887330829113638791c3266510765fe841980ba20e40ab803b02da0fc220ac8cd0fb228aa169c2d30899070e0e18c5287730d5c12642e5897a22ca13bc7d91039093606d8d1682d3302c077863f17b636bc0b481d1866e06be4228b6282d3302c5388aab01de19142ee93d914ea2844a8e8c1b0b5623f43c48d7520be18fc0e884bf10ea36c46358c1915be1c3c5378a2f139638bc2928daf005607fc18e8f9f0f022ec415f81af01ce00fc12687d9103a155435484d502d2059c24e85b90e1220bc0ec81f306162dfa126c78911d6252c02c89d51202417c434935703121aa426580d70b6e20ac2c0824d0a3106be0248dd518fd03be6d785dd27b2302c43481af14e229bc53a8d751a3228446d8887d2a3a155c3518a1b09962aac13b841d028616f447580ef225106be43a8daf005617749ec8c0b10d23e7c3c0889711261efc0d786a31436155420c8db10e1e2ec40f5c2bf103906be4348c0b0bba4f644498897054221d46d7802b097e28345058a1113ce35d468c8db110fa31ac60d8adf15562c0c20a87630ec22ec40d791611ef6441c5cc8b63108a087a0d7c787082a09dc43a802b03fe21a406b85ab12023fbc1dc83fd1aa225742c082e505be07ac0d740d798361e2464c402ba8aa1e0418e8aa5162e2d1468d8b37183e0cbc5bf85c90fb21d64687831303ea4e3425c870517fa00ac06b47598b922a945a28b37183e0cbc5bf8b9f0f0251542e48b45166e307c3ec875914022f1c3918db39b622fb23accb17166e307c68d85c928aa1f643c088cd087621143ac8db30e6a3cfa6d9cc431b3f2d146cf8bc68eb32a945a28b37183e0cbc5bf8b9f0b93346c5a28b37183e0cbc5bf8b17154a0c74a2a8781266636cc2e488cd108a3674a0d45c9a4ba29840fc81b101b6172415e842d05ee02cc6ce80650eb215a478788188b93389431685c90eb136ce5f68db3166e307c6dcd333109936ce68d8b37183e368e2e984d29b2f18548d64d518cf248aa59bcb371a372d1458b94550f022d8c19d8c1f1192346c39987d91f36206268dcb4516c60cec60f8d11906e342e0108bfc996720e460f4b9f82662ff259bc2dd224d2c5e5a28bb106820ccc9954aa5964a2d1419c8345224e307a54ac2bd00c92a3e34488a894031cd42b6881893df17dc9cf49b985764b7a3e9c73101d5004e68583f11742004c5c787d30e1e1c5c3918b9b166e0fc45d08013171e32cc2f48851064a10dc5b847d387e22e840098b8f19f632ca379c325059246da36fc8bd0fa6228c2a4877689fb1f441a5caa5069642aa205c3eb1371004e009840b17361cf459b870f07e22e84427833b23ca0d145aa8b17108a4264ab8440b87e2004c37380eb1729004e6858a85173235445cd84fd13de1b7c20586f310ea0b745d28b9307e22e844208b9114022e344668a8f14ba004c0048671278a56fa547cd51173613f45c986df081628045c683f1174221045c885d305ba2e94004884d2b7e1854688401399de0fc45d088971d96004a500c3f117420cdc68d46f397260fc45d08b9f17321c444208ead17211b7e27e8b930dbe368c1f88ba11b4e2e5a27ec4fd0dbe368c5cc83f117422e5c4208a0089fb35445cd840b13de17fc6d98a9517322e945c682f9151e2bd4420884310762e445aa8ba31b2e1bcc27e4a959b66368c17c85ff1aa22e6c2058ba507e22e845cc8841108620ec5aa8eaf17462a5468c884f1a230fc45d087110e322e7c59b88cd0aee0afc41187810f6a3a8c0c9863b23592a565c88da30bfe27bc2058ba507e22e84688884f0b062a541ef8719162e2e7c59b8db7832a23345214db396e22e642ff884110862e445aa83f11742160c24b8b169b470fc45d0832b1b662e326a8cda31b6e31de6a8855118ed36de6db8b9f1b461c9436f83f1174217e43038b1706622a526dbc8a51b4536ce17c83f117420c9419891e516aa02dc58b4da39b462e4c5cc83f1174221044218b911d962d526d1ccb316e20fc45d08b930ba610dc6d18b369b571f646be4da387e22e848128d0a87d30fa40be84269a071e0c6814d97974a2dc45478af515a22e3436c83d4948f06541a984569407277c83c49ef948e27ba1baca0306e927be5d187a100ba3e3a07cc9ef19de03e26c2c29512192a564288c63152a2e6a6b3c68522ed357e23d8ef50ac134de2038d3586a21142640c2bf0aee1d3c48c8823156b1e543d287ad1a7e37342a88cbc952b43948b28c8f1731004e1f88ba11902002454a831d07be1b7cadf819508a6115c55a8b9505061a040094d1b9082346a640c3f1171a2e8464083371a1532066408d1b80122e42670c3ef1d89331e3e383ed11291b7e36f8cbf87e22e8236fc6df19672e44640c841173130be017818896d700bc35246e38cee) (ReplayFast.packedGroup 6 0x74602284890aee18546f084f908d602b49c6811a833b00ac5d8819d03a221420cec29f109617340368c1b26661c3c446884902862f1c0158875089a234c7cb93dd07d20d5c0ce43e980562ec40a18bc707d23e7c3c08b7f21fe37cc53b88f71c4a0a8c8e4842724922d8a2e4c89f10311136425806d26661c3c0a18bc70b9a113459285e109aa2fb22d8c2cd037d13563429388889b050c5e38f9f0aee1a4c2c2804509f2120c245884509aa0d5c22680b5015e01940f782bb25011356015945f18361e24036941316062ec45558de721fe43ac06b8960889b3e7c0a18bc71bc201142bb8efd032201942a788ac853f1354427414380da050c60f84bf0b4211346f1829e8ac30fbc2ed444d897e01b40a18c1f0b4236ca14fc29f16fe11345fe44d58286307c01581d11761113625f806d0286307c2d0802b1762213c1a190a116490a7e25f806d0286307c2d0802b25ce2ec20c1d1f710f905fe03085750a6e4d120a1c06d1a2100ae0158d17183d00ae1f4802b18d60a7c07bcc0b1eba2f1a079c05d1801010e28c85b1094d00ae036802b1f3e4ccc15f870f053e010c0e68c7e814302bc08d4099895a120c04c404380da00ac999870f02862fb4226885109a632145b18b2507d200ac60d8f9f00da4ccc15f87190e1e050c5f6868d27ce308c25f829f1816379c3c0856d103a15442a5938917b64f5426a80f3030602840bf89e7126618242cc8bfd20f6010c3ac80c101ed05fe1f48f9f10ea298c53888d714a20e6c1ef891681e70a7c1f493d517b6306c3c48b0315be1a349f38875184612fc60584131556379c2d58901137a1584079817f121a17cc5318a710b9117ce4f386090b3241ec23d4561897e379c7cf87e715560fa460d87891606325c4ed856112020a7c9ea868d00da50cc56f93e710ea308c60584131a9e1aac33b8a0b1412243468c8cef0b93235c320933089ab3bfc832863117f9134e30380451f9a40ba226c02b00da4ccc387814317da0a7c60585cd0bca3e5c5ed8045089900ae0a18bed10ea0a7c6058f9f109e21346d0802b0b9a17cc5ed874f164a21140228b63064a2dfc226cfcd2061050e14f8c0b0bb2213414f868d18464f6460585d9097e0fa45558de71f3e1f9c60d8b030f123c5453a8a11089a21dc0a18aa1192e47f2226c06d053e4ccc1f4868d18464f6460d8f1514de34647cf82bf0e1e4f9c3c0887d0c762ff4226881d0aa23302226c56d1f3d107646682bf08390a7e14f806d0b910a7e7cf88cd07d21e0415f841d178e31ac14f441d8aee4b7a14fc29f1f0a2c921f4c06d18310a7e7cf829f17b6183c1f4856f25dd0fa63c08f9f00da23341f488751a361e047cf88cd057e18b214fcf9f119a01b43c0829f07d31c3c999844d0a8a477a14fc29f286e2ff214fcf9f119a01b49e28bc70b4233ea114c56f0ec506be1648d250df101b60368c1f035e2ec41f484d4835f0a7c0368c1f17fa03645a28f9f035e1f5c6118aa516fe08a48e58b6287d301b41c6429f97fa2a945bf8f9f035e1f5c61187bf00da307c63d8dbd07e108a60368cb2835f01b460f883700da307c7cf81af118e10720d7c06d183e371c7cf806d183e1ccc3c0881b05462a945bf868d18460fd40d78c0b10722d8c1d28229164a10d45d8870703b22952114c06d183e20e45b183a5106e2f6c5528b7f19562fb41148bfc835f01b460f8709257d01b603687e282d322ec077c689114501b60b48c0b01de2ec45528b7f06563e7c3c0886921fe01b462e92e7053e1c3c5e38577114a2fb42e98bdb01ae1efc40e82a3228e26cc4d78e2f19de35ec2d78df5035d035e1d98ef921d629dc0a289b480db03bc55290ff17622dfc1958f9f00da29dc47b92e70e1e0a7c5e380d707d2398450043e980de05a46058f9f0aee2aac0778bb1154a2dfc19594391bce480464b89470f022c940c5842726fe0a8c1528b63103a2d141b18de10e064a0214fc0ef17622a945bf92e70e1e3174138c5cd0bba0b945f640d79f3e035c3ec8aab01de2ec455290ff16fe0cac0368a7711ee50e46f39201192e251c53892e70e1e38bc0b48c0b0f0215dc40e82a307d2109c138921f03b24c8206bcaab01de2ec455290ff16fe0cac0368a7711ee50e46f39201192e25d44a38c5d02d23e7c3f380d7178e22945f685d30bc22f6c0c5937f035d035e2fa917503160acc213406d9bce01b4033806901ad01b60778aa517622dfc62e80ef154a43fc77c87bf17622dfc4348d7b0656379c7cf806d01ae3384017817517da1cb485d8b63178e17a4269406d81de2a9487f8ef90f7e2ec45bf88691af619c45558f9f00da1f3414f83d516c62c5c5e390bb1b462fb258bc169181612fc2ee946913de2fb20b4c0ef17622a945bf8c5d1f3e1f640b440ef81de2ff20b4cf9f0bb217bc5f690bb178d03be3c08f9f189a1054552805d01de2e640b48bed1b263e7a500c8a517d905a643a8c2318162dfc6c485d91a4205a44288b63178e00ac19880b7164903be02e87811f3e313420a87d9154a2dfc6878d9317da03bc5e3856d162e2802687c7811f3e313420a8aa51a1e2d8c6908d9317d934865bf83251b4e302a687c05d0f023e7c62684150fb22a945bf83bb1b262fb40778bc7264215b40f591ee81df308c9ec93e7181603bc0b486451a1d346e015884e9a1f379c7ba8d20989b)) (q (ReplayFast.packedGroup 6 0x18fc5808d45074a0b2c2c18aed04fe15e42c48afd05da3cec1928af284ff09fc57782cb074a160c5768d1924a61e044248aff0c7e2c046a28cf907a6027417682f1064a06e45798b031e761f4c57e86e50ba6415a1e9c86d059626dc68c925300d2019c026899f07a624fc4b6812308d23eda1e9c86d059626dc5778ac714f6013c6a283a512aa06b4754832515e60f4c47186cd07190f4e365838d96064734582427f9a32220c929884900d2019c026899f1a8a21b41d282cb0676008c17690491eb202742c48123136e25044b78468843b017456d40dd984602fe41a821d00ba193c5f38c3f01ba02fc0048bf91e7645e4598421d80ba30fc05f8c17108201746d28be681bb017406e827f043a431213fc05d219203aa10ec05d01ba30b405f821d187620d43d1421d80ba24bc02e8835187e0174154805d043a09fc60b80bf1b4909fe05f805d1352193c46682bd0f522f9c41185771d2a2f4a10ec05d1716037405f863b177a0ebc4208be7004230fc2c18da51662305c4d487a9043a06e4372800917f219fc30185c308d64a1c6e5421d85920174175923727cd037602e80bf106a30fc06e8c171b4a0aa206ec05d106a02fc61f864f17ce03745a88e1b17a60e340f5c00917f1037602e864f17ce20d461f884316de160c5988651135202fc39881cb01ba1b940048bf90e4a180c657849281bb01744218b6f0c9e2f9c0f58b8b106a194c62089a9187e2ef431d80bb1d3e09fca2286db1b5a3a442f480dd0ba603045e988d917f107ae42181ea841f012468f41eb80ba07ac5988b6f108220d42158be683d7017405f820f21922d4461f884117ce08744d181eb00ba02fc4d488cd057a1ea441185771c362f4a10ec05d187e02fc7858c3a841f2104398805d17ce20d461f820f1876235c4d48d811cee2f4a107c8350e6202fc0f589a90f5227ca0f5c05d187e056e5f38da5182d02fe02e8843017e501c87940bf908601745b789db239a02fc421815b043a3b942a89012817f210c02e8b6f13b646ec10e8021187e554c18e815b02be492c05f81eb041d087602e884316de276c1e9815b02be4c742d1864f039608743da86e4817f02fc00d938d062907ae02e884316de276c1e9815b02be1a042a1821d0f6a07aa1e9c74701d5087602e883511ad083e0ad8403287e01744218b6f13b646ec0af831d0c72083c296854700ca0ae40e586590622172c8648c3f067a0f4ca0b415b80ba210c5b789db1076210441a8c3f0fa6554c0ad843d057e27cc10e881d0a6619bc0aa853f0a8618e210ec83b1086017441a8c3f2aa62dbc4ed843d057e0c7442087d3280e056c4f99589182e1f5410e8ebb062e251c2a8854b217d087602e884316de276c41a87d302b621045f3831d187e0cf4598883b2aa6501c21e89f3136a1b940e285510a96153c31c8c730256535c10e831493e70afc36bc8cd1c4910f60ad805d10862dbc41a8c3f067a2cc4a03955313b61f4c4208be710760c7446b89a90dae3f6a0adc05d10862dbc41a8c3f067a2cc4aa989db280e1f4c21b884110760c7405d8e9f0a7630d40ad89a91e9e3604a28415b97ce31044248c1711ae19bc2f282bf02b6113c2018103109a2e9461687170d922f4c74784d30eb9087602e884316de276c18e81cb043a08844d48065022a235c21e953a93b743245a8833b187d1b5e36b884900ba26d44d48f3b0396360415c8bf904762f4c75681f30e2e30b24dac5850a6e11c402e8c4111ae19bc15f816102b6113c2018ba513e6036c269868b20aa372a4d1c72b01d5251e02e8157187e2f9c2f28dad177a0b742f28da11b4a40946ec870f280e2d445988403153a0afc1c88c2d0e2e308c5e98e5d1b02071412f490f8e6e03aa478ccf91a324894413926c91af308c61d8c1715162f9c61f8da11b4a38fc387871f185a2d444218103280d22c64ab81be914707cc11d4817a5f6055c3d046b98ae2123427c45639d6e173c23886a30ac6420a0bfca75142229c46ba89e71d6e173c694913f128643747198fe88227329466140c98192184c3a588c710ce15dc0bf86b90d7a044c7e6417f82fe184c3a588c710ce03242bb88352a2a11ac478811308624dca0bfc0c90c261d2c46388670aee3d1476681130a9a1b12064c577118e1d2c309804711e213e4235817f106a20dc24c40c58192031463747c3815a025211bc8b117a5036606c829f219103668ad82370f86161406c912705ba205caad40d98f8620d406c8c00902f055c40b484b9ab249c49bc47eb8ce62a8435287eb1d4e298c91d4237906e08da40bcc030f8630023acc3a50df11cb63e88778816302c404a4709876a456465447038bba37da346c73d1ba9026e2038353032a026c52345f3897e17a482042a586660a941f687cd121d176e33988168b0302a40058fec89134b2c40e438d896a1cbc836838d191e29b42e5438d8c0e0e32226c607096a0e368a185510b850a7e41a868c833b036c8c08d65009501b65318a711eea240a015c06d17b600ac1c6406d8056307c03685851a1500ae01587e282870fbc7b9402b82862f1c0368f9f10ea16043a7819d02862f1c7cf8bdb053e1794605802b176238a459285d317da0fa62588de0853f00ac5d8819d17b638a45928143178e01b47cf884d10a231743879333063a0cdc5bf8b6303a2302c73689a317d9) (ReplayFast.packedGroup 6 0x15bc71288211d063a7c40040839a8a0b2c1d282f1004a03cc13f899f1a3221b4929887d0a4a052404180a911d645f44a089b70eca10d20d2cd1924a6005c4cf886d059626dc0118765209102a66a282cb074a0bc468c886d10fa05249298ea901de005c4cf826d210a0e140b7807f01520ad4091893f132e069461f83f507ce092a0d2cd4505960e941788d1910da21f40a4899f24a609b41c2807f210a05bc0548123127a0ad431f83df0f1206941148ea901de09fc16e833b1bde022423f8533165248dc590453387be14cc2348bbd15a63fe2299c63f182e2b747fc447f85ba0cec044832508fd02a66a282cb074a0bc4436899f1a32494c136838500fe42140b7887d02923aa4054833d1ff511fe5be8b731b6e54f2234c2bf07cb233452340a9802e02a45f1424b80460d1a054c8410349020e0d28d4505960e941788d1910da21f40a492531d52005c13f899f0b12020c125826d210a0e140b78123127e2484054424b810616240a48525004a23ac49180a981520cf48cd41a59a8a0b2c1d282f11a3221b443e8149004a3aa400b81a50b12020c1f2824b01510f9668c886d074a21f4929852501de09fc4cf82cb123a248c49d88eb04da421461183d9870a0fe4091424b867a307a0d2c86d059626dc68c925300561d7c6a283a505e221f40a485250452009475480f301de005c13f899f05ba307c56f8c2322fa0ceca84826d210a02246278385183201fc36686cb11ca23a44a08971034908a60798c1d01e60e946a28ea9002e30dc19e8b2b064a2e146f78bb705960bc468c886d01de21d443e837705ba57c404b831d1082565c60181951e9e1f4c5f98229179a10dc3818c2684530f6477e40f381e6161468c886d074a03bc43e92530a4a444413f8d4505ba0f941258027045207fc19d816d1ed611ca114c3e50496346443683a510fa44447ad899f04510f9600b90f501e7346413f801708d22aec07787e717c608cc4b4893b10da489461f83a510fa494c4cf8d450596001c1f282f10b12027407989b7034a0e02234cd1901de1f9c4369111074a3d6c43e899f049611a45f3800704530f9409f8fb70452068c833896c87cb009c68c925310da0e9443e852522223d6c13f899f059623ac48482351282255c4b889b7037e08a404583e488d3092c0138d1924a621b41d2887d0a4a44447ad827f133e351416592250466242449d896912ae08a407982ed067606fc00583e58346552a079cd1910da48941d2887d24a6267c1658589013a26dc091816f01e5092e68c886d074a03bc43e92530a4a44447ad827f133e351416582dd1d520bc418e833b067a00940a4808911d624244828941124625c42c08589013a26dc07983df034a2baca038ed5152230b20d2c3f707f211a442d40f3a0923d642d1846881df09fc4cf8d451a3221b41d282cb00ba03bc079925310fa14943a381a519ca333c1768f6b04ea23ac484894112e22eb46018f5b045201fc091806f07ca092c824422990da0e9416583811f6e0a6412541a5866e2eb2079c05d002e301429988bf01de0174114868901e636ec23f81a5180511fe45f928c834b35141658ce510da3464888827f074a21f492985251ed601644fe85330d2601743258b7b1d962fa2079c1a501e508a63448325117e01746dd8b7a834b017407783a51a323d6c60140ef8a66017413f8d451a3221b41d282cb0fce494c43e87810a4a069407787890e8e08a467282ed1ed616ac02c8a370e1211fc56d886d05962f5c2c4809d0faf41f44db447f8f121494436847f0b122f5a384c5331a32494c3c081a501de1d1c384822985ba0cec04482bf04511c2668c92530b0a1e241d2886d10fa1494349827f1a8a0b2c672954e834b017400b8c05102624bc68c886d074a21f492985250a6622ec3f3827f133e351416583371bde26dc67282ed1ed61c240d2890522fa2694367876506fe0e141ef807f11c62b843eb8a8e925f01745d68d1910da0e9443e92530a4a14cc349805d002e09fc6a282cb180a0cdc6f78ce505da3dac13a88d98b1225823d1c451276205623a3c01714f11b6e5738abb18dd03be29988bb00ba03bc60046138e86477a299c05d1a3221b41d2887510fa2a8c33a423584ea4dc40d64017846a005c14f8c08846b005c11a443586fe0e140b79062802f20dc00b434b8646373c7d840179a32005c23e802d21a90cce3e8834b0ef1005e23e83330a4e00846a28533106a0b7400b87330e76295a00bc8cb106a0e94165843510ce2c943098759056a07b40248b7f0372005c5a24533874a0b2c18e836d05da028c8684333a1a614cc3f38d19219e267c1f38f59027e3c0429282cb210a09fc6a2833319ca242451a878f0ebe20d4015458f9a32433c4cf83e71eb204fc7808525000a1a4c32543338a6611f42098d451a320e94165802d06661b6c41a858e8db7411c86a433386664332299cd19219e267c1f38f59027e3c0429290490596421413f8d4510da0e94299802500fe2424482890112ae25c4490893b0db63aa419a80a90b12048c0378469136d1b6e0d181bf219e04fc16e837703fe55748c2824b0b4701bc091453385da0bc419980270346443a13fc051009a01a4027806704fe3262249c90f15fd03be3ea80ee887b1cdc8ef427f84fe10ae4208afa84ff3464733827f07a71fb4585427f95fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1c441c64493863a0e04578833715ee212421a8aef057e2334249822884ab095457b834306560cdc5768af315e2359c12542558a662bf412a8af90bea17a45768afb25e62bcc192884515e1095621a8aef04aa2bcc192833115e202dc57642558a662bf421a8aef04aa2bb4022918084ab0cf42f6825515e114ce2e9910088d3210464c443588d22c2c21a833b09230e0457844878bda0952240d10d15f510d62348b0b00ce01a4027804d00a210d485a903488e7028c2f58dc288d310d441b802115fd10d61c08af10fda2c2c581884115f62c0c19d8f0b161210d470d8af8886b002457e87d92285092e422824a87b3179412a438190862c0a1a5c88d11050aa63c9872c84ff1f443ca87770a7e206212ac84515f5092e57e85d315f506963ef870c827f475c158408b81ba022c50c40f38c6a1fe2077c35f04ad022e05d8c228107351407780730116276c611808320e20aa2041c3a501de01cc61180f3187634644368c09010604fc43f8647055104fe3c392371869020e07780731a8a005c61f808b16a2308c07983a50596276c1768083209e2bac13f8d1910da04fc43f82a9004e242451a89010376410c04e89b70902424a09fc083004e3514077801700e630fc0458b51209e09fc4808c2301e630ec60489a3027e0b740b68693074a0b2c4ed82ed03762bac4368961208602744db9093086a1b2c61a8c2d0176105209fc01705ba03bc0398c3f011605b43498d45074a0b2c4ed82ed01062d440dd904f15d6009c079827f1a3221b45de925310fa14940a488eb22fa27ec1a5864b0d9e334a045c13f03fe020c013827f133e346443683a50596494c43e82750a4a23ac4a083d90116002c0d18e10827f03bc07980731876005c61f899f1a8a346443683a505960b7443e9161027e3dac60b8381067a554ca0383df08d22cc2039cd1910da01cc0ff8473244a092a039c2551a3221b41d2807310fa351416e91dd1faa00140d2848688e7095468c886d074a01cc43e899f1a8a0b2c1bb81ff049604fc7b58381066e2ea4420952a84973464929886d074a21f4292808304ea009c13f899f059623ac4a0824a87b3020c4cf90490346022a12acd19002e01cc929886d074a21f4292808304ea009c079827f133e0b2c5738bb907ce41247ac81a3027e24244758901146a27ec12a89b72086022c0ff858e84ab09d43b2878e846b183c301958c80e7005c079806b15ce01cc041802704fe267c68c886d074a494c43e82750a4a095411a90490346022c0ff917d0eca0d2e04180271a32494c43683a510fa149413a827f120203bc16582dd136e05b48218472846b020c0138d1924a621b41d2887d0a4a09d413f807300d6095447589991246005c07384131a8a0b2c1fa8023046a0d1c17689b70b1256a212ac01701e630dc4cf8d4510da0e9443a82cb05ba0ddc09b8645027e3dac6098381063a23340ca83df0c4501ae0398413010606e400b899f1a8a346443683a505960b7443e825500d6191409f8f6b034a0e0418e808907be0afc23f83e517f6243c80c8e5d0a660ba65f58bc50eae36c2035cd1924a621b41d2887d0a4a020c13a802704fe267c16588eb128201ac00281ff0497022c00581a307b20dfa045c0831a32494c13a886d074a21f4292827f004e443a035c083004e3464929886d074a21f4292827504fe23ac4a0890104aa01cc4cf82cb05ba1a4c4668195034a08d412589b70112290c1ef90491eb2068c0458961024601ac82142559a32494c43683a510fa14940398083004e03cc13f8d4505960b740038c0304aa30441a58585244a092c11a82e9136e54cc79d942c869703cc74d8be084ab03cc43a8d1910da0e9443e86931d36565a039c0f3002e01cc61b8b2b0b060d2a039c07304aa346443683a510fa12442d188410b01124612a8d1910da0e94039887d092216042d1c63f1cc516061a58b1c8923161412a8b2506973464929886d074a21f4292808304ea009c13f8d4505960cf47b78dd912c1095668c801700e6494c43683a510fa14940418781004e06e4077827f05962cb46028c1304aa00b47bd8be309222d3411a82bf136e0d2c5c38351048601243b48c1e8697020c0138d1924a621b41d2887d0a4a09d413f88eb1282005c4cf82dd06ee3b440458123010a26041a5453386a2228a248c2dd03fe05b2243cf6b049721b4165827f0106009c68c83a510fa494c2928235136e09d43498d4511b20bb20d2c0831a32494c13a886d074a21f4292802701e609fc6a282cb06760bb47b5917d11b20692039c693002e092c0398c0504ab268c60f4073802e3464929825500e50c46590858317ad09563c089a301d624dc015424b8ade233434980830372005c68c886d074a0ddc125925310fa1e0431d8e2510320af43ea85510a96153c0158cbd09221b940328487091a297c0398631245a535c2e5407381063464929827510da0e9443e8525004e09fc6a282cb16420cf42c18072849715bc46680830372005c6a283a510ea0b2c16e8377165a092c5f180a303da1d641768b4d170e0c7415f82430476208c02481f30f460c44602861904a9092e00b80830372307c12584918ade23342998e250dca0af42488665197a0192299c7a90f6a199465e4435804a191c2c487d712090e1608a81190c2a012a125c681180908a60ca82570153) (ReplayFast.packedGroup 6 0x2b3c0198add006a0c94223403595be0eac4284033802a2b3c13e8037006a00e421a80330e1e1c645658adf0922124c184898f1c5e288c5388d3315c61e4c41d8819292e2ba2249c3df07d636dc5694491959e118e19283e8806709f401b80350066263c9688ad1109e0c74192832b065e2b345698acb07763432019c27d006e00cc01c88f3144634cc37d8ae315be1efc3c9881f10320a8c3a18acb065e086221ac01504fa15542ba857715aa1c5c21a8acf006e00d44c792d115a24b9c4278ad3064a0cbc0ca933d159a35b456544358e2e00cc01c89cd09b617a421a4015802a2b5438b8463109912061ab8d14802b10ac00a8d9d15b1118e56f846315ba0eae2f283aa88c710ac00a8ad91e762b6a215cac908562b346b88adf0bda0eaa13ec27d088f2b34215c84315bd0fa64218acc84fb08748af8ae7002a2b6413e884f109a0cf419285cd15922b3c81783d38a9a319213ec27d144e264c8af8ae7002a2b6438787110e2e1c645728ad515962b7c4208ad70b060f4c56488cd0bfe2b4c19b849714b509f68af8ae704fa2b9400a8ad907d2213c426833d064a0cec2e68adf15922b3c56587431082125c2698a8887d3457c573827d15ca005456c870f0e2e1c6456a8acb15be210456b858315920fa41e9cae70b062b2456e8da509a60c9e1928ace84fb00dc01c87111b0d088e652825b04f9087610e8aea82e70c9c56d401595b6088c573801515ba176402e8aeb007200d433985bd15be00dc4fa8a231a662b8c6ba8a7107a648dc572401584462b9c02e8aeb0b5200dc01c844715ca399456a842b15ae174c756801510a21c644fa8acb15be288c6998ae302e610744218ad3066e2b32223c22315ce16a4388915d086b0eac56f442b90822b7a1e9c03700721f1493586fc8757210456b430196ee174c5bc42b58256025212ac7c91fc2118c2e0424ba9662f042f48bd480f334e45b0406baac64112033c74f23bd014639d861d00a21cec03387d111924bdc82e406780ce20cc41a8bfd0d0256b4223406780ce20d414f90c927ea1cec14f90c903a60144033806b0f7e1c1424e8837201220d403c824b13e20eac7d883f1043e420c5f6424b90660a7c8648837102e074c033873b00d61efc382849d00f2225c89388351b820fc400b952e80f320dc0339009053e20d426c406b906620dc40b9127106a21245fe815707e201ac5378017265d01ae63d820b1125019e25e806680d3399c1d28a631f4a0ad2033c73b0fbe1c12028c1d3053e1cec3ef870703b220dc893883510922ff40ab83f10db24cbc00b898b176245ac5bf404f89c6055c298404d87a6013c028806700d2013464c807910a201ac58483010e3a2be41258b0504aa2bb4226848115f9092e035824a84ab17b4215406b80d610aa03acd8b0d8d01ae12a843515de1d0c035807900d2019c028804d009e00244288afd0bd217b457c8aed1bc212d481a8075057e073212acb0104aa10aa213c56f1d061af21ffc60305c90d2e330891a860301e442741698fb6246203ac3ff15ee0d2c03c8075136626bc7178cef109e05a403b8b0e82d32c0c0358af307d63be4377916b060101de3ed816880eb01ac579807900ee01d421383df07d62c3c45d88a687ff2c2438883fe871b0afc1c6424b84962c221ffc3ff15ed11a63d58d0087ff01ac9738af2871b0da4940424b80f2318a00fc01f00c901ae03c8851086a2bbc03c884f0e1e01ac21b8b0480d71c3c21a8aef071a2bf42f08aed0bba2be402285d315f617341ff806b15ee092c5788c9d1606337c584438d80d2019c028804d009e0e3457685ed08d22bea1c6c3ff1e762bfa035c06b0719121e0ca83510c2a1d240228efd1b021ae4032815f0ad63f3433e406b80d614cc57e44818ba610aa035c06b07ff0ffc580406b80ce01a4027804d00a2120421a8aef06a2473481a9089161a01ac21a8aef249a092c5788315263202f43428aed096e170c2ff8d4315f101ae240824b15e201e421a8aef07be100c2038af5161e01ac6318a6f161229443a182bf119a38943c98b068903013c028806700d2013464c43ff80f221442ec85ef0bca2bf457c8afb28ce0f6606d8cd10a9a40c2125c24b071b01e4428438183e61cf4987425580f23692125c24b090e2bb2125c24b1ace0f64580407980f22bdc19b849080f301e4584825516020c7421a8aef07022bc419e832515da2bcc1c6884d0b9a17642f785e515fa2be457d80db1a2a319402284ad014101e603c834ba1122c3203cc38115e20c94579833d15da0954580831d06962c3c43480790ce6124c57e8afb1fbe18fc57a83a5090101e612a8b0107022bc419e8aed064a2bcc1a58b0f0b4601d403c83ff0d51168e21a8aef0bde168c3a78af887ff21a412a8b01064a2bcc19e8aed08260c7421a8aef00d2019c028804d009e28345058a091aea01ac6778af5112e224c54e8fdf07fe40d457e89ab0bb224b442686ed2205168e21a8aef0bb217bc57e84d315f1124e33886732219120603a807910fa299c50886ab0d4e17642f286710901095621a8aef04aa124c579832506620cac5788aed15ee06542d182bf1b6e03bc50283bb082215d446686890d8614ec3b145a3886a2bbc05b8af91c8a2c22249c49315da0cf4248458f8f061d122c0c7431ac1124e12a8493161221341c6c43515de)) (q (ReplayFast.packedGroup 6 0xfc402090c880a343240e9805101b2013a1b3c74b0aee454c2a6836688330a7c20c46298c5211ea4a8c58512a125be537801712dd24de53a8a111c6e2f040bf8b58883320d420c4123824624f431144198b0a149c0ab83f1004220e449b841892df25441f8496b8b0a251a4b4c64b12d923a653888e914e925864b0818a83bb1f1c0ee8cda8077014401d4837906e251a4b1c5eb281525862d1894a92af157c02c89dc92a3055c29349478042149a49fcc3d186230dc61486c90f8239a249bc05102d924be4b58622925b027405288e491c302bca02811a8d0702d4341484986b23a62341c3690d05120e4248c4309061764470448b896615b427b448397da21244208c42814301141ab848b00ca49cc241892303de4e340504923847e0a04120448b8916159427c492186ae3bf248fc33b123b210c5af41d18e9e074248dc56f28452446321864501e523a64f38d7511d11ec61fd87b0839f29640e7490f801221045eb48eb8c3a25740f3469f9a02351a34dc9c50c3918a602c89be89932744271441b97821c6c5f7427d8e322cea12ad4ef16dd052e05a816280071c4436487c5029609547078003146228bc5108a3d22cd09563888a7114e6288473c9166829721bc38887c504aa13247078003044e28bc5328a3d109a21e43fb869b04f9000e3888291083605dc30e895d0bb62754311886f0f8a3d94813800314c629945108e791bfa213c3fc82fb034e08140f340039e9621e40a5826b0a2e147400184fe89931c445378a731a3228bc73c884d10f23d943fb85170d3e157a12ac41b0e220a4443787c513b2277412a85eb12f2224c42793d11e620fbc53782051a3228bc1588f4b04d6409a20dc71105221b2443787c5112a38ec7f08c630b8229c45378a730a2e288468c8a2f1cf237f44268f4b204e1fe43fb869f04d6106c10284c90c51095636489c10bd605dc33c8fe104aa129a148c6c910de1f141488a732382475c14c88eb2acd0a463e28e7914461fe41488dfc92070364481490d964e17845f74909964a17845f6490798622d9c1928b82920b00ac43c490398c230c2454c4d9112d101e45e8407115124063c4878709c523b653c93ea91d7565451e432d9fa62d341968b8691d328442b148e78a8a227a09eca0d02791cfe18f87ed1c5e1cfa472c63509c503ce2f584e2809b4cf42284015802a013407946db809a1b6a471c04d22f9237e0268fd888170054026840a82ff00540bf40c5802a013406248dd802a01348df406d802a0134036424f802a013412748db809a00546c248d9802a01346b943d5802a01341ea436b809a00541b5436f802a0dba1c5c04d0715232602680151889229e0268015212512a600a804d09510bd600a804d05e90b1e00a804d058d228e00a804d1aa5220e00a804d215d08ce02682328b5701342d5486d809a3b0242dc015009a334a42cc0151fcd20ce0268c9486cb01341b2473f802a013439f4813802a01344c8464d809a1932400c04d002a239a085c015009a042a3f6c04d002a45023ebc015009a4d5a3e9c04d26611eae0268cb48f5300548d447a3802a49e23c7c04d1d791da6026891e8ecb00548584763802a410a3a3c04d20a11d1600a804d1ff11cee02680151fdd1cb602689608e1b00548a44477802a013423b4709802a3f22381c01512a11a4600a804d1fb919b600a88e8802300540084661802a237a325c01511c518d600a88dc8c4700540268c6c8c3b005402689108bd7013400a890c8bb7005402688ec8b470054026890680e3005402680708a6701344844059809a0162298c04d120914760268c9689c7013448044d9802a3fa2256c04d2055125e00a88da8927013400a890289232ebc2ed8baa88c71c6c676444ba0662d12223c615156110d600c83168857112c5d043e9aa6e30b21d5c74f09dd0e1e39e861c81671c7c38c8c26807302cc3038039016e210c6a68d9118ed0cbe45e8690864f4aac5f943099092390a13ec51d0abd02ce0598039108a08764248c5e827b00541508ec912c502ce01c80b7016623344228172816720fc0598571007202dc6ad866102e620fc0598571032a18543628d5b0a7600e42a881339b222062059c615140a211410e8195007202dc1af81730aee46b4099866d108602cc09e421d8d024f3410e413d85ee046492893b3072d02161bf8387027a021210ec845007202dc0b9c173167e3c2c5f941738012213c59e871f17c100e601c832f10b104ce30a8195119a4bbc2298689082100e605b8843168900de0ca8d9680671a144f7401595be210456f8ad722be2b9c00a8ac90b060fa200ac03315962b5c8af8ae7002a2b8401b8ae51cee2b5478f8ad900122b7c8e68039159d00de0198acb15ae457c573803715aa17a44288adf002a2b848af8ae726ee124201cd15f08c62b9a01bc01515c200cc565873715ae457c5738f1f008a2b64004803715a602dc15f8acd1bae0c9a01bc01515c2457c573832b159e00d60f99320806700cc8af8ae70e462b5456f871f15ca00d400a8ae115ae22940048ad8806b457c573833b07d100ce56b915f15ce45748af8ae7002a2b84019832f068a2b3c564813315b500ce8af884f15cd005600a86e702e50056573821d002a2b3c0198ae518c60c94195832f06622b345698acb159202dc56a88451cee2b5a019c42b002a) (ReplayFast.packedGroup 6 0x1f645ff4151906e4032099c2bf0b0103662bb8741103101d60a88469180601d45fe80d91682149c60281330e461c645e18bff21761f4c5f441338a4e30148298835180d007e00f877680eb414c60388370d1e2d7c2348c0300ea15dc5e181510a4e30143918b411b6e3dc45904075a0a6301c27a8469180623342938c0502663a7c5fe87b5032601d2099c4691806414c60384f5119a149c0998c04803f0964282850d003d13263b6876f0d9e145c26484fe88d3414c6038527180a13d43bd443b9642160c41e8bd682a3149c602868f16be10ec0a8833b067a301c5a08b21118a06542348c03079e22742a1856b10ce1b021e7c8c50cc619a43698667079e19aa44ec527180a06546ad86c710cf2f0c2e68e4488d3231415f856f284611a40be443b8876219c2b78c0290cf149c602877b8fce219a21dc77b0a4e301421d889c8ef7149c60288cd113910ee2938c0508763644410443b8a4e301421d877b113b300c433cbfd0d1e2d7c6318bff10ce46ec5bd884f0e3a2f0c8a1884117d23b2c5eb48398f1603ca3bdc68f16be149c60282bf0aee2d048c18bc28d13112c80e443b97fa403421c843b0a4e30143bd86891d2d1dee41c8c0310ea10e421d83df0d1e2d7c60492fb10ce149c6028c6317fe46ec5bd889d14e238bcad988510ef603042e686850b8922762938c05112e19c474b48678a4e301460188659e162d0241cc8390d0a2fa415f87d317f920e615f8b41087210ec2938c050d1e2d7c89b86c4906f149c602883589ea213a40bc2bf06ba11420c6c3210319203e2938c0509ea21423ffc5711ab51bae73b8bc2846746342f5823289eb1a3c0a841719dfe563a0a8c527180a2d7c19b833b064a0cf45a08b2102a205c45bd8bad09ea1b7c3a48bfc8dbf184434180a089eb149c5fd8b7b180a2f0c27a8bff1c8e1baa27acbfb0a4e30145098bc282e305442938c05067a2c841928b7b06762d0419b8bad063a4bcc5f484f501062e542018ed51b6e2ffc60187110dbe05c2382c29d11d51b7e2938c05066e2eb41928b7b06762d0419e87ff164113d63828a6f09ea4bcc5f48527180a1b7c5ff8e6517861ffe2438bfc8dbf4bcc5f48527180a07cc36f8bc3231e1bae9bb8c028dbf183c0ca80450e7a1a0c45c892300c913d633886891812224c44b83df1b6e300c3e28ed317fd05462938c05067a2c841928b7b06762d045eb81511ace149c6028bfb1b421c3c1dc8bff0e2e134c5e1415197ae149c602832516f60cec5a08337175a2fa42e986df17f613d45ff8a9d172a020c537884d0e1e49046ab815118111b7e2938c0517d2174c19e8b21064a2dec19d8b41066e2eb418e86df1806316c5fe91cd17fd1b7e2938c05057e233478b82288ceb0afc12b44f589ea2fa45eb8527180a0c945bd833b16820cdc5d6887517f619d436f8c0119ce1b244078a6314e239ac43e8c4b18060e6c60482bf117a34da36fc527180a2fa42e98325066e21d43af86df25f6316c44e46df8a4e2fec6028be90ba60cdc5d688171aea203c4268c5b17fa1bac60185b70ffe1b7c7e848178ebe149c60285d3064a0cdc5318a7110fa0b9c16f914f13c6253c4268c5b0dd222747528c08901f279c4bd82e1229d1ffe2938c0510ea1e043c98c0119ce1b2443c92a914c60b844f386088fa7149c6028b41123e149c4878c048f1f1dec2938c05066e24723bdc527180a0a6e4878be882e336c45e1413b819a1e3a091d351007101fe1ce82cb136626c47d2899f05da0dfca29829b02e201fc09d812282cb0e74165833714e229bc53b8fa5133e23dc6f782ed109e0dfca298423020e10841068141051e059403f8d2e8e97414c603473395462f5a382c87510ca4bea381c3690156045235dc1c50e624b0a34ac7d1103918a63c087b51d460ea405a818f0c7647545bd46178e2e39221caca6b0729127e4218c7e893721a45068a6314e23b24351887910fa1c0c28f87d2883330f45c48d3d165d003678888b480030034000862887e306541a683bb0806114c46682c287630cac1f5836d0d2a35ea1b6ca7711ee2144350842286cf20dc614435b883a36dc31043338592127a14fc07112ed074e1b48d6882fb0afca5e4157889e203c22940d9919a1d0c15f8f4d23bd01f632189f680a3143c3bd404f82fa0fbc703404187d60f5201dc2ad0761008603e8304802f20e400b8585083220d4010803b00960104463805101b225ac399815708320a7c02880210082231c30b896b0e66219c1ad8585002e20d401d804b01b2449c43a881721921efc4b7804e82af1aec382411d8ef24b2c40f40d98c2e06541b6811d2356231c2b7956125de1b1c2a4854d0936057c237924b271901462c28051128d03262b786850929006e00d940480a301043998d92808300ec893829f12a2036201dc8350b0a00ea010c8350b0a00ec89388350b0a2c945a280211f4a149c0ab903f07e1008641a8b45083201444658527106a2d148938b250672028c14f90c90b0a00840ab83f11496423c0208781066600aa028c8750b0a0a7c40b912714c648944d989a1106a2aac8648bb1219e3c0429386470056055c3af83f12a560b2c800908511c5005e41a84190b0a005c1b380c90077149c01d8020802f449c43a8585053e25440e983f1102e005c06c8a6f00a2342a0e9c419053e25443ff8eda81b3))) (q (q (ReplayFast.packedGroup 6 0x1cc5374017802e3e721adc01706b5106600b8418918f005c483459f802e167a196c017065922e600b911c916b005c476489d802e24fa44cc01711ad10ae00b842a910b005c63a46db802e1b6a11ac0170469219e00b8cb090cb005c5ef4847802e444a41bc017191520d600b8c88901f005c51c4361802e0d82401c01713111f4e00b8a528f87005c7d54753802e1d4a075c01701d51e1600b87848f53005c63847a1802e52e23ccc0172b391e3e00b93dc8efb005c62b477b802e551a3a5c01719ed1cce00b94ea8dd7005ca56469f802e5142347c0172875196e00b942e8c57005c8b74023802e008a312c0171e4517c600b85f08c37005c30d4621802e234230fc017177117ee00b861e8bc3005c6184373802e0dca2c0c017170d14b600b8c3689c3005c4674491802e234a207c017108d0f1600b8bce8787005c5fa4389802e310a194c0170c410ad600b862484b7005c596423d802e307a118c0171891088e11e83690091073e8788074825f005c9934113802e380c03a40f58af218fc43e8e5114c629740c3818113ce35d467785930b7240ec6bd82a110d903c6428833716c5037600b8a39134e2a2205fc017268e2e1c1948bb88177005ca678c30812b1b9442181ce80a30144673805d2889007e00f8778811702ac04a405180ea01743d0805110d2022c05f80ba80a3014402e87a104b6022c05dc12f1431022e61088690fc5014602e8051081e21a428880dd0c6d014600b805d0f421244028839704b23fd44d4931d1a46310c089805d1fea21a406e405180ba0144434808a80a3005c248805d0f4230f405d8bbb00a20d0c19b832b165e2db45c480f101ea1f0a028c01700ba02ec61e84910f4201441e191d9078a14241119495056a214205dc49100ba1e8499e850919921382028c49100ba1e8405d80f101ea02540ae85fb1b360e2402840f5802e01743d0849101e230f49c680bd165e2fdc77785e1022503c62878cc881772eec5b6839b092201743d08433171214b407880bb249d03c600b80f1187a02540608df51c5e26cc211885101ea2cbca029069243503c600b8c3d00ba1e84414884f05da25f46a28c8713620c0cad98421084621440ec80c1040e05e407885cd169e2cbc08c811704622aa404a452d82ba17ec6cd83890ef11246287950e881f14443478636856b005c61e89a9263a30542f28be484b701743d0825b0b02507212dc62b00ba1e8412d877d017702ec61041138d1e01743d08113283a18ac6644113802e01743d0868f187a044c03081610caa057c32d93251986305415a852d081e2eec9c68e41165d044e02e87a10922096c0894491802e01743478c3d09c22eec2878d230c721a0460a8e41165e124404a938d1109124605784908d1f01743d085811a121544560869e8b03308409685111bbe479c03244e180ba1e842708eef0b0214b600b8be500ba1e8461e869f0a5a100c2878d230d1e2e24071863917ee30e43408009182a0c947238b6d00722f42296c01700ba1e8461e8c7d28f22db429685830c722cbc345938d17ee3b2c5c444e180ba1e847fa85810dd6348c27046eb812a3fd434fcd0900ba1a3c340953901763232270c05d02be124468485510d021382248c017187a486c3d0885128d612440568b2f08320d0c5dd840318f9124600b87a1187a2db419b9025064a2eec0448b89153a1244615871118711a6e241884c8d1f3104a0c8491a5f648dc610447d802e2ecc5db8bb917623ef46314409802e2ee438c8b39008a0f7c30a86070c22173423e8b8d08122ef42b68baf09222eac5d4870f0d1e127437684f3113211c453889e71076403a347cbbd0f3201d491b8d7888fb0ddc333840c84f7020c5378ea4802f424400b847c80db29c40368ea4836706cc13d4253925e094a335c66721ad106e20d8b3e8cd325c4665466780ba01d2331cdf100e9195ea0e80748b03195c98e933d2af5149e606919117b90db644a836d21d5107e06d84bd0b950086040802087070f9c3d4841f127a147413383828a1b0b3c325450591be1aa2042cac5010913d637b86fb0d96129a03acbfd00ea403221dc69b08c901d603a873287ab0a7446c43cf8e1a1aaa188c7770a7e207203ac52700ea13d46028da517f5091e2ad82468537120c42840758a4e01d45bd87330536301418885d30bda2fa48bb8b208623203c3a540758a4e301403a8bad06561ccc1888e9517850c4603a8bad0a4e301419588510e66149c60285cd0ba64b945f4429b80ea1a145d6878f17f905461d783d50592530203ac0750aa2054414d8c0682a3149c602868f16be05440ca843a82a305446018527180a14144328527180a1a3c5af850d0cc60f3c188450d8a0a23142938c051b161b02282c8c50a0a1a3c5af8527180a0cec19e8b4116420f3c34f85670d8514160a88c030a4e30143478b5f0536301c462850506760cf45a08b21032a0f3c6c686c117ae185437545058536301c2938c0510a22ff42e68dd10f5d0a6e0a88c030a4e301427a88370e3a1c445fe8bc317fe459414d4469a9b221420a8c07502a214142348c068a0b200c55a446989ea01d44668527180a21442e6843102a2064c3da8bfc82a301d42938c0502a22f0c20e8b410a0a1c6423445058a4e30143478b5f02a22f0c20e901d168105465fe80750a4e30140a8871708d3) (ReplayFast.packedGroup 6 0x44b44378cd9112a26643df87cd0302138c3be9380933321bc0a187d71129265e46193ba93270ad42e14991881a4daa488c31d0672406412d443d918610f2450c33904b521d606080db21660f0a0c2d43f00e906060c2818101e51df6896877d0c562a041084723a2a22d2c3918bcc90e717843c1852c8fb716746db832c8f8310dc59944078fb6101a340c2dd067a24fc0418b2e8cff0b2c718465f83ea4c3a278c7f90a3e1ff218cc4b312b509365ab805d0b3e0cf458c84f100ba3f545ab833d16320c6418e824d174e1d3c022895b0aee153c2a688ad163215dc30a80450e9e13e42478065091a2ec2247c1910c9e1afa126c24d11410c665ab833d1632167c02e84f1049a2ecc2478ba706322eda247cb57067a2c647ea859f049a017424784f19ace2eaa247c615008a2ecc5db871109e22ec4247955e89e315ac27885470a9a2ecc2d48bb70e22213406f83658a22102215bc86906c904fe09f82b68587100c161401fa49e007a001c783000518de02f8dde80eb18dc03a46338c6601d2095c12b00e9142e28580748cbb197c03a412d825a01d2283c50700e9195632e80748ca71a0403a46518cfe01d2327c65500e918be32980748b1f194403a45118c9e01d2287c50f00e9140e28180748a13144403a42918a1201d2135c7130f061a4c3f388750f8201442ae87f7147a28bc3338899052228ec67788930cee28fc4e5862f204e163c1358911260d21ae43a80511ef51fae43a805110f91e3e43a80511bb9179e2f387ea849f21cc127436d90d20db239fc3eb0e7d0e2e434838a80db21ac03641dd87f60772161c353058507063c781c08277033c09d40a18c220282034c2cb00d108a64668228919321c4464492d9a0e429a45fc5cf194d037606e83888a37146c6af447f804a24b2223c33708fd0d3622384ee818b33a4062409b917e026a0e8c34d03a1134e3a784d289cb46ec27248a7804e229a4c7c8c51ad504d63a4813490b3371465f402980522162341c6110d05122e39a848a863f0c7c91746059d3e181246ac5ff11a926264628c80930322f46ae49798e9236022d3c35d0b4d0406397810089a31344853490d8bfe4b92484c90904790c06486836684eb0c042c041ad84ea06b24b7cca30a591d5e3ab910a92d73cf488549519e660f0a06fc0df0c3d251e8728cbe927f56fc65f492fa436429a48fd5c12259247693b83c4921f542411e4907a4c63bda473cfc5197d235ea0390d68dbb51a42f0468da7da0d9a345d395221518c67cb823c8c5f33d466c44ab98b244b2044c089042112666d48cd881ab121406a424d96ae0cf458c8fd50b3e0c740728ba7063a167c7ea8b57067a2c641268bab26ee463c5db40e583e60114346405d9faa167c18e805d066e0cf45d78b1901ca2ecc24c8bb7058a391c5d342c5808a1cf416244998b3e3f5402e833701ca4ddc5d940e580ba0cdc5d780e514262e9a212c63b081318bc03a40eb8c6201d2072c6e701ca03ac03a40e59faa167c02e8337067a2c644d380e503de10249c684ab09060114549856d09e612145d8440980ba0cdc7ea859f067a2c644d38483152601747ea859f066e0cf458c831d008a43044d38483109a2ec4204831481cb017419b833d16320c742cf8fd5062e1094022823f0ada2ec402281c5271a12ac0724425934e120c549405d9faa167c18e8b5706862c4c345848316ba109424c8b59008a1a3402e934e8d1b1cf499082c48d173f542cf8b5706862c4c05393188c73172c312c68b00e912665b08fd50b3e284c5b28e4716c62da43ec91ba884b3f542cf81f3269e4f1c7ea859f03e64d3c5ab8343162616a4241805d80ba11821bcc63900e9053e24280ab1e6d01767ea874f008a0c7402e8379029e15dc6f088c10a9e153440c9023115a1af43ca8dcc829f2d5c2cf8fd500ba269c312814e86f32d5c2e6814f907603c202ecb5711ae199caa9805d0c2a181c3088b61084a2d7202ec379029e017403a43798cce554c5ab88d70b3e3f541bc8b61134e120c0788b5d108210967368b5a829f053c333955316ae235c7ea80450e9e167c2128b61134e2d747e68e6d1d4a2d6c3df8e2700e910960a78fd50e9e011418e85771bc2239c456854d04ab273c03a405d829e01742cf8fd50e9e011421282550ce240bc03c85771bc213e42558547157a48dc9508498884b235c0288b571faa167c53783791a322d844d3956d090618fc48742c583e60b14346437991ce167c5ab83431626359c5ae934f14e229bc53b89e71a3223dc7328b590cce15ac5ab8343162618547ea80450b3e053c6b38b5d11ae0c74aa986dd1f9a0de427b84710956151c2128cc9271a046c04b80af16b615e42e98594884b2d5c5aa956b2ae60f9c55c863b0f021af435f862102f22074151842491cf167c7ea8b5706862c4c6b38b5d269e39945ac80450c2a1b74473414f80ea2d9c46b934f00ba053caa98b69256a000a0a7cb5711ae0d0c589934f1faa167c18e805d2aa6241c5ae891d278e03ac0228de10aee185427c86810a8e153c45689a90c621afc0a78065091a2d8a48ecb5d0c4a2d84736890f96b6210407849079e76269c5b088ed94262d6246bcb6d214e0cdc5dd48d38a5a442c1b3890b0789234643888968b6b30e42da90a6919f2a2482048cb80a22e24a4c88788117501404540739f62)) (q (ReplayFast.packedGroup 6 0x8f4111826d00221e04090842b8e561052090c121197e160486b83f50bc20f8c853842b196e0d9a23bca050aea1252090c0111a963bdc86b83e3214e088c13687810af20f0c32888cd02420de4319858f0c9e01942a385c30d62152c30641218af20f0c32888cd0b0204840c9864f0d821024301854710ad048665f83f502424caa1f0c49304210dee191825a824332fc090929f1eb217144d086031f4a1d6412d43078da211fa136c12f0b3e44b42c08cbf0c3e0f842f083e3214e020c4d88a6f0cce429c30f858119b2435c3f68a511f4a0542093c3df08aa11440ca8372802319ac008932a80db3bdc885880f0bc60e2422683c48023088c008823d0e5617840938d4b00da08441368cbf1b261f9c77b886f221633641e188b5071215e4291830713c628244be926d06f63adc07084d90d4643dc44982a112c613043b08e2286f71f9c66c87810c7618fc853837b132e1fd430f430790de33bc4a78761112509b6002806d80da088e439932e813f063c381406d847a0044421912d0e62352c77b81272216178466c809f078622d499784370b0215e4437863f00da13644bd87611d4903a615f822318a503868858cd9078622d4454409f8e62364a008cd4b024e08f42f0878100220384074883b214e21cc3c4878722163bdc44680170bc20d9c275823d1076429c18387430c7e12444378e250576097c136839b21d60f7c3d4931904b6203c421809e860f08f431f861f111a210c99587a119fe43ac12d84810f5109b61368c9121d509b630f83af2655068e3a18e2482d70aec11740e9847a20ec11e81271a9600442f08ef706ce13ac0708843225a104c0ff80172216429c074858108060d4418a924d017a1894109850b025a12dc204929508dd03a6364886f19b203a45378a511eea0fec2ed85eb0c4627544809225076e02945318a651f4a41ec4bd822705e21d940d1851881d318fc3c387890f0621bc66c8cf91a32269491289010b5614743b189e101d229447ba83fb0c4503a60f18cd914e229d45108a111e3a34cc39484cd099613142cc86a30d56028c33b88de81c332fc11e8d4b0bc20d9c36480171dee21bc885883b214e18fc421912d0e663a3c1d28a650afa15ec28090eb044e19dc1fb80438bb61b6c4ea8d7e8023352c77b85e110de049c8858211002208f4421932f26561e843c487870c7e2a3431582eb14c6085c0dd907b08fd00462098307197e08442f083670d92005c6a58ef710de049c11e910b08ee0be420184eb0b52405412d880f0a2a15ec0088f1514e229bc53a8a21145e2844070826d27a234cc38d816b01d2010a136ccd903b61d8c480932e82d717841b38f1514ea28445378a2f14e22884364801719b234cc43784a71386271c4e985db0a321b8c136874680233bdc2bd857d05f2104c65f910b19b219dc256801111b2187452889c514e228846fe8d330e361192008cef70afa3364885857b0cee12b433884eb202a096c20180e9002212fc38d803d056a37f42e18a27093a259c4218fe1225a24440b540e9848a0a648b68391214e0e6c31f90ea80230f14338857b0afa1b244378cd901d234cc50f8a2f0ee6146427d89d506f200440cf865711e712c47c840e98af615f466c84651386210c330912d122624440dd80e88a2b1b244378ff712f626dc3388677146229c450f8a5111b2448414c871b0ee613ec28a84090c76275a275c3c3116a13aa23bc581047a049c29283fb07fa352c77b85e110de442c66c8477265e4cac31f8791014a0edc10b4829876e1e462f589008a6f04b4032452584220d9c2c081e1002e17844378cdb08ef210c1964307911a08f4421816c84a729bc0c3c0832655060e0f08306827b0a64129409f8c3e061c66c912d0f420cd47288183042e19dc1f6809f01e5049e33390d7024e096c09e861f22164cbc6a58ef719fe4caa0c0c10b14a1050e32e89b4824f08f41aa8667047a049c2c283892216178c1e2844d027a435c00b8843265e4cac31f87a1059214042c086711351049e997866721ae04f430f882f1052442c2f08cd910e61e243c3863f03020ddc99582cd059e1e3c5318a5d13ce33bc9368143024e0fb423b45238a3e14942918aa113ca3ada1bdc059146e1e4209ec13d030332fc165932a827b0dec6a58ef70302039c2098829221640541a98403116a0e2433390d707c6429c31f831510ea35d45068a7116d604f20c0c18106f70dec2c044938e1e1cac4d94181847a210c1f190a7047a442c1718181075b18fc1aa42e39082203a0c0c18107c644b41658cbf0cce435c20190a704b620bc11e910b0bc20b8c6f2835590823bda171c2cb197e20b4414910b19b2278c67c89e719de28b45058a630dc62a34249839b11260e443388293848a08563b981b389f610220c0c3e3225a0b2c65f866721ae100c853887304b620bc414823d2216178466c87810c76210477b880f1102278c4f48cf913ce33bc4798a0b14c61b8c546922509260e6c16f82e312023a2c9bc83910bd6055477f829d052619bcac781b30a6e0844372870f0429053620183912672114479a8354824f0b7430f886f19b229447458143133226ac1b387cd0302138c49e8747134602941d68127029a26c24d5c86f1d161f344d549b58caa01924d9ce9306cd26ae0a18622935317348178388883f189420f49a38c3e) (ReplayFast.packedGroup 6 0xf142bb86c30d7a18549b34153a14e187c2f082a50e1e18cc0a9835b10860f721adc2831c490cbe283846d188e0192160c6570c650a963648cd90dea28840b08354850345dc9b386c084db1e0400880c3024208f4395826d0fb22a042b78d2b103909b611e872b0242030c3c086e510820a04031826c85031cac3ec810d1afa2042136c72b0fb22a049af810c830f004431780110ade04840618781047a061c0f6c7d90e564cec08691bb103a12e416082810dca21046e541878022144400885e101860484333823d06ce435c00b81870d661adc0f683c519b21784090861f0cce435c85387890f0e0d9c77b816113ce18ec00b823d00221a4c42190a721ae187c66c912d0f42219487583ed07de20042f585d1209a24020f6c5e106ce199c86b8017214e1e1c3c48121047a00442b7863b0c3e030c3498cd910821d0477b886702c2279c421912d0f42219487583df07de33140f683ed100224846a4825a83db21bc30f8cd90f02084415290cb100217ac40e85791202153c052922109dd061e36490a70f0e1e2486b856f0c76187c66c87810a223bdc43381611442061c1e181ed078a1d04712863b079626e486583df21d6210c3d041ed88c633b4108870f20220f2a0c3c63b0d26359c12d81818b52429c86b861f10864cac3d0833510ca43ac027816787da20020b0ca6314e20602090c23d06aa0f8400888cd030e04842b786c2824305843c08011119a061c445823d0b0a0f84061819504b6048465f842b03da10e4712856f0e1e1d0c3a086bd106a0ca40b3932a83db4cac2f083670d92065412d819302f2233444590a70b0a020c1d2893104da1af4197821108e60f140f683c30af210fa197c42f06b509b60ca825b032605e446685770aea0f140328473057a34d41084187802218bc0088781047a10ac853823d02c20f8400888cd01861e0419783c5030e260413683e51c4909b686b826d07cb0af41e5426d8e8608441e2804b2302096c01e8585106a1c3c1b388cd0bc24cac051833902ce32fc201845502f21ad407f88ab1269059e108833901460f1401e90a700a2020c1d2893102cd061e2f083670d9218ec1e1856f024e1d0c10884070f7e201c2318a1f19f209b42018187197d09b646683e508a2096c1a4826c880f233430683cb8b1e193c032432f847a00443a08781024d07b63a088cd0aee10749e6804701b217fc44f416187c2004446680c30f02101c0f6823d085a05842bb87410bfe208c22286c482c3058421782111302435c00b836716920144853839b0b0a0f14025871b2302096c41a803d08820ef41e58cbf225a020c1978339126229bc1fc80fd113511060b086b0885f45dc1a88743083a04cc0248d1f00c910b611e83158e56364a0f6c1ed002223343c08315085a389218ac40707c2030c00887812036048418a41ed847a101c1cd85850022030c387872b0e861d04108804b078a460412d8121106a00f41ba8cbf26560b2c051833903da261469d816788e603ec0b3832f84220b2c0f68983044e288c2f083670d9210fc2be857b065e448486b801700850c56466856f197a1b0c2178441088a0c54a11929f0a07152c075443f81460ce433f44078b0a0f8400887810ade101c21f823c880f1e0400883e10a06030c20390d7078605842918367002e1be4316823c8df3233471282bd0d63163c032462d8af21d0c3a08211078a118c50f858f267a281465f8fe52259148e008856f119a1e043ec88190e5608f2281c5e10d6208f2260cd4b1ded10fe46686c30f32111473943e18ca600420d7c56f0aa22062097c56f1979048600880c30f0204bc9bc812d035e019415e891b0aa204820d7c653036904be201933d025e0e640d792710ca206d62818408835f15d44668315087e110431686c282672334099412fa67a15d41de8403119a097c09781b500320c6a097c3bd04be1a140da86c308824ce2061c23d1086030a093c58f0c9e2a5436b41218a961022061c12f0022048411e883b214e21cc466866721ae13042c085e10f0244b416487470186163c327933d00ca0af436b870f0e561d0c1b3821103c2049c65c40c38b0244b433390d7025e0044090823d1076429c26085e10f1221cc43783771a963bdc66c87810186124c12d86f91306288c11383e1082a0d9c36481af0af20f0c32886330a4649d46798d3287c31d0c1f04493919a0654183c56f0ca61b0a061c66721ae160406183fd07f644b411e883b214e178466c882881871e040088121025e08f441d90a710e61d1c2c0912d0592199c86b84c10bc21e244378d4b1dee3364381830707360edc7458cdb120229c47178a2120f60c14249825b18ce030c0d086348927233433390d70b0217840be82110a4a124c20a4747919a0cb43a182bf1c490c1e16488cd1076429c3c387890cce435c43787810e061be4176825b032a0c1c3a38579046a0f0c32886c08e8f0b248ca43078d9e0c1a381c66721ae21bc1bb8cd9130625f41138cef190e226c18186710a46253c358c6c908560d9a291c82b0afa15ec20484fb0ee6335c0d38968825f08f42c0812f0b3e199c3d485e121ae352c77b932d225a0b2430f886f19b21e243c387a10fda010417a8fa520f6293c052885a84f309e466e45158aee39ca260c873002200ac3c0842b002d12561ef8db684db352489641218cce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x132c8b941618b02094c5c48051065a243c1048b850e86167c15f8b530b3a0c745be8447032a233412b813307be4cf40b08eaf16e2020c53788d11df219c43df86c11b1a184c30187810f263e541d483f3118e298c3b3897a84a720ec48742418796088e28782158ca61022104c581013e24744878e7710822dda103c603195d07f633b888f11221ff413991d7053e04fa0d3c3c10821058e7238d6e82c30e6c31d898f1d3e2e24313881a813f243c2c0859d02c20cb40b18b811e3e082c4a88483013e0e6c0d38d6f16fa199c46b84bf16a60cf42cf84131082241c41d805117121f7491485011ca205fc45787c7005e1c320b1c581034e35bc0b08b7d02c6243a0f3cda1120d027e0d385810b3a0cb404f8f1f02c22df46b78b8116fe058e4208e3f120d027e2cf85810b3a027c0c7832d008a243c4bc8749026a01943aa81e6813f027c5bf401ba496006a04fc163013e16042ce832d008a167c3a4813503ce181c93941e78b02069c6b78b8102c2076e2418c5a82c7027c2c0859d065a01142cf873d121e04064bc81350eaa019204fc90f0b0216740b08b7d0b3e0cb434189070bca069c6b7816310c216042ce859f065a1a0c48381a71ade05845be866711ae011418e8f1f0d7625440858101013e030437888c7036f1f7c0d7c50f0eed058e2c0859d02c22df42cf832d0d06241c2f281a71ade011418e878118b62e0435d85810b3a05845be859f065a1a0c48385e5034e011478f895104163e5408581010156027c06093b30b72058c4f8865d1a32232a0d3c5810b3a0cb4022859f063a0afc3a7838d048606c4487819f0f6a1b840d381d303fa20348dc41a78b0216740b0832d121e210418e859f033e1e943c088cb14c635d43da818f120e1d3c1c68045057e090c0d881a702ba3bf479b86070182196c4a8820b0b7106a63a782bf0fb207320d3cb7d008a16042e684830bca2ddc04c88e0833f1d3c15f856d04ee07320b0c5810ad61674196859f063a05840228615032a067c34291ea833f18540228195023e19f40af819f03fa2dfc420924a833f18540c3c195008a3c7c8f541618c2a01140ca811f02c20ae45bf87490d7213dc11f84f900ca071423580aa8303231436986c682c309043a48b7e821735bc08581539c8e2472085c9071ade38fc487810b0ee22d92085c6930a7e1554196859d008a017418e86bb02a604a408541538bb216a434980c127660584192820b02a505862d493b3018234e40a9d0791aea2834351863b00e904a60228485013e04d2085c0450d7614fc4bc8e2d013e159403240d9808a11c4841849d09e615146be40d18e2a1c4410840c385ba0cec044408780a23464340887916d9013e42684ab1ae2013c59340818bc214b485388b51ea101de1e1833d163d013e19e8c5b165500060008222802318bc2044001802208f44208ef700ee09b486b80170022030c0908187047a20ec00085e1214e1e24328917704b61e1c02883670c3e1a4c66c80811f4a28840278d33286212742e181810bfe21dc32483c50b561c6c4aa8843225a04a42d88dda809f3364043822705f2054c027408794ca29cc0858894809f102427d86c919b2021c3b9897112da0a5c0d3853312ba01c40f383b3067e013a043ccd7042902063c3878919b20582000c23d06aa199c86b83c30af21e0400880c3024209b411e883b214e020433885e10f0e1e2402883670c3e0be466c80171fee082478a8a7114de35d468c8a2f1fc6489c1e289010b561d044ac89d1010e000435681ae810f27841e186c90fce1ca46fe88ff0352079c14b851880030f0c1b38f1514e235d47f183c50e8215dc30f82f919b2094c043849d21061754000408783fe3c545388d751fc60f1430f8a6f1a32489c7d285791fee1e1c3c482f919b213dc02380e700021294421912d0f4218ac166847f059e229c17940019e2a29bc68c9227120224945388d751fc615e47fb85bf0002021c1f780d0810309b42f08011018604840c3823d1076187c17c80d91176435c00b81b710823bdc10890d70786429c3c3878906ce1b2466c82090102118c1e2408180a2429c86b821104a632fc1e187870f120d9c3648cd9097e15dc3a081db093a12941a68161090a1d4c0408a5114de346491385ab033e192c167932a810332fc86b90a70f1233641f683ef0bd62404040819f833e0b020edccd906ce014485387890f0e0f0c86b82090af21b2469981db02c21d4c1038000841328840b04207a1ae0fbc1f690a70f121b2466c87910103435c1f790a700a2489c5328227081204f456140018f0e1e245288fe114e229bc53b89e71442346447b8d33244e081c10481db1202472421082db10ee0204000859684a70f0c1b386c919b20e7c1f38e7514e229bc53b8a211a3223dc4208ef70ea6489c16c82d7120218d447f84a51a66081c1048420836f435c853861f036e054c65f41b78c6610240db850b058106de0f781c5036e0e3ca0140d984da17843c080110242061c11e883b214e1e1c3c480d9197e19ac30f801702a7094c73a40d982a60f0c41d805106ce199c86b801701b217844208633025a10241e284a329620a4c387871b0dca08440e581c500ca141c16042938d921bd47f08a1f07be28bc149839081b315dc06c86c30d7a185495c850282a70f0c41d83670cce435c00b81530946) (ReplayFast.packedGroup 6 0xcb42cf82bf00f21c3c38b81cd123901e6196809f064a01e41cd831d0302167c15f825716c202640f341b18eee1d341488064803f1f5400f41a9813e0c94861407980f202be420890e8133027c192884d0b3e074c196859f057e027c192818116c2120c2f7891d0e9e0e3434180991cba06c4a0280af21c1019e0d4806680f3027c192807916da09de04f83252171081e462862f111501e604f832500f22d84103801b8302167c0ca832d013e0c946b78907063a39dc48e861500362d7475684ab01aa2d8a00dc1950c2a3bf4628801b05262d8a03cc32d013e0c943338b6f10d2081c6b7890703021a4c2f2863f10fa298c4f38d751cee213448e870f09563c7c5ae807901b24992103c09f064a081c1298b6c840f241c04f8325040e2d842f2832d0cce2dbc2cf82bf00be0604434863f10fa29745338cef14222134387826b00f209dc48e88a5039909de04f8325109a1c3c509917a84d7224c38086a2840f027c192859f03a7029c3ed405f80be243a0b0c2bf1a7e230c0b041c7808a1d3c91882890485060604f859d06f644b20a9c685273d053e06780cd0db5016e02d8660820306543d988c502021edc29a818081ab011477e898d0d76023c25780d4829718548f541378c0e2632085c0450e92496202fc66700bd040615c828b2979017e0a5809f065a167c18e88d700be0404896832304b6042c1e28841120e20ec09b40eb808a12c43038efd09ee3f34772853f01d504de3a4804512f21a4c3c08051214e138431f923b14ba33bc09b87b9010214d429c8a4c826f3f5c0c78137112e3ec41ef8cbf077e114a09bc6930ce222d4303850f1dfa057c204410b813e04048968323029614b402f869311ae1e042cf831d02163f5c3cd8051214e138409b86710a1e0de40aa8408826f157409b8413029e1f1c0a98ea314ba299c6778a111eea1c3435341538c76143c331807508223d020a7ce551126143c31d8a6f0106198c65f410b80be052c080852d0aba027c896832319b21a4c46b8781065a07fc2cf8413118e240c437883b214e138413583670e62054c7a886450216053a0a9c32d0e621e0404f805f11ae0404896832304b61a4c2cf831d0ce222d40e980310bfa241c31f8e3b07be1814204414f90de383c7a88a6f14e6190c68c8e79222220cc3fd410b8aba12fc1648cd90d2601bc1fd88951c7629c45378a750c8638bc68c8a110216444445a868f0a09042e25e930f06b207640e385ca8203052c02f8d6f02a6040409b814b1ade027c19883250b3a017c46b87810b3e104c1968683120e1794085879b00a22db431f923b14ba299c6778a11109a485c7ba84ab0e1a3c7c69c86a48217017c2ce859f02020cb434189070bca1d24022818f029635bc04f832511ae0c744638c5b16ca12cc78f86bb16ba1bc408580c1029e13ca080c14b1ade027c192859d00be235c196859f0f5e3f5c5b688c700062d943988e47123a0114080405f90820c742cf832d013e017c1928b610b3a06540a58d6f120e09dc4638fd70526081a152c50f08110a4e02287490ad6185477e8fcd1ebd09de483809f00be0c942cf8b61107616740a58d6f0ebe3964329827700ca37242b3867d040d09de2ce832d0b3e25e4103ce771239017e46b814b013e0cb42cf831d0a5a44b488582c90646096c0ca805f0f5e3f5c02890a7118e240c10387e506ce194c13b80651b92159c297867d0d7e154c1e28235093a1c4c94942778d921e0403182b9041238ec2e0826d8c7606ca103c8d702963f5c48188c70f5e429c028859f013e44b4191825b032a0b242968781065a0c74398826d00c60ae432c828b041207640f8844f112a38ec2088a7114de38bc68c830b1eb60edc420863b013e44b4191825b19b2235c48386530c8e08a41e18207058109b67eb87af029601946e4852f042908a62bc82c9019a0bf444a8a7114de41ec68c82d30c6a4444271420b8af20b247078f5114e229bc3248d7520f63464169907922220334472405fa216052c030805f107609043dc41d38e620b920b0c3d103a5052e3c0809f065a167c18e82bf0e861e943da87a70f26199c0a58161225a442c191822904b50586196859f057e027c18e859d064a08a45b0414b91ae231c028832d0e86167c15f809f02c216741928b6d0296364c0e6820b1239052e2cf818f11ae027c18e8b5d04da29bc68c8ea310f648ec31d839b120e052c227812d082109b66aa8d8907be2d5499e844e8417284c5b2416180a20c7489690a70646096c0c7820902c218946c98367002e29443648e3b14de170431d808309f603ac0968cbe84130f7c1fa844f267a32fa0b0c693116a0f0c44b911f14de0e6c17383a51a3222fc65f8ea31dee04b431d814a813f2174105809f123a16040b0832d121e08245c287430b3e0afc5098b810fb220742a084e4841705842c0832d121e08245c28743013e24745098b810416364c4a8420b8b3e16042ce890f04122e14129816104da297467787b5031e2e24028832d057e0c747528d55041639ba136c7810d262e2431488ca8417167c1968581013e08245c2890f0e86094c0b087b50f26231c3e48b810f9a04dc3c0891d0bde2e240288b53067a104c1cd83bf10f62dc45318a5d14ce35d46778a11109a455c386861d1252364c04f891d0b0205842f7869316a60cf44a8820b0d52)) (q (ReplayFast.packedGroup 6 0x1c4c51f8a4513ce288401f8a1121ba029471b86ab0cee01644a48188807f28844f385e30f8a1c4c86e8593104e20ac8058677007d002e00d83e30cce002a02ccf1d007e1b2c325403f9e3a1bdc37a81e50951002e00d852d00be0cb446b800b0f7e240c3e28367121e1cc47d1400b8016235c00d90a700a20f14296912d19b2017c0c0809f065a167c09c863b007e1c3c389884706ce016442089070c92191c28e81a1036605ec44a41a19082241c00d90a700a20f148968cd9013e29bc53a8083197e01b403088c70ce219441e185d10452280a0bdd0a70c9201442968cd903fe104c1fa83fb197e05ec338889314de29cc68c8e7910c620cc03680010ff505ee31d80618062102202cc71306ce1c3c0ca90a700a20c74888878d14c6299452e8d751cf233bc449889518f619c41ef82fd197e01643fd82a3034208242278061035901662aa84cf09961afc11a86030b760f0a01fc1390c7606042cf800b032a235c00d90a700a20f14296809f225a0b2466c890f007e0ed4888878d1dbe298c52e8edd04de3e946ba8cef0aaa06cc1788893112a31ec33882fd197e1afc2e6860f046a180c483897b0786027410d806d0cc21b44463403f91ae006c853912d007e29bc53980831cf232fc02c81bf0fed016600d90a7225a235c01f8a6f010632fc5398e79145e29c42cf8051013e0cb42ac817b0036336402c89d50d26429c028809f225a0b2419681ff0b3e104c036872d118e000483d956709fe20cc147876e82f707fc20983b7037e05ea01fc63b0302167c0ca801b214e01448968cd9013e0cb43d88893112a31ec3388cbf044a00fc2aa81b30d7e14743078649120d00fe112869319b2039c0ff841303a600fa112c64706a9074e1db8edd037f01b4000403f90661da428e87fd11f628fc01f89cb09b6135c2c5872c83671ec444987a3112905ee43d8edf14ba33bc3d88895027e0ff414f41398016006c1e28139121e006c46b852d0ab2006c04f912d214e469c65f81810b3e06543498051065a07fc209831d00da231c0008e6b1ea238ec5318a650ce20bf41fd83fd1aea39e411385db00e220044ea897702f6559c15182b10412099c2c781b30edd05ee26784cb043616ec27f882b0ed504e600d809f225a429c46b91a7197e06042cf800b032a01441e2852d00be0cb418e81390e1e1c4c423836702f6231c0008e6b1ea238ec532867107be39e43fd82a3089e08241df81a10b1e06b6204832f058106860e281f1047505ee85391a7028301b465f4139a34e32fc983800100da08f203cc2b9077a0964982406d8a1e18dc120400b91ae006c8538051078a14b404f912d0592017c0c0859f08260cb418e910b0aba01e41e1800b028219c433b816300da188c1fd87b114e229d47178a21142204e471d86ab000217340db83670e2607947a1830a80db017c00d912d214e235c885805102c614b41e2855d19b201b4322863f0c86147477b83b50f1a3b74420884680db167c02f801b225a429c46b910b065a027c0c0841300a201e418e800b0282058c29683c50aba33640ff817b0e26211c1b381b7118e39ac5338a1100da1aaa0bdd3070f161e3428e83b710d643ac5328a5d1cf233bc0fe41638f7e06bc48141418a5a0f14885855d214e014466c800f027318fc26040f98f8e188a069c7b11eea188a007c00f0d4e353c5058a090f8e346467791111d463dd441c400f90d61914884400b8786138488590a700a20b2407381ff082605e407c8053076e21ac0bd8145027205045318a6514ba279c7d28e2f1cf233bc4ce82f11da232fc0058865112e1efc48183df08a61ddc148933c801706e42968cef0f620f142ae869d00e225dc09f800b1c021fec38788470f7e240c3728777108252c2005ccef0f6218744aa89290b4606e40d6823d037e253c00581a1001e034c2cc830b08e218040fe40f9a216429c2968cd901ce104c07c86990cee1c343e383fb1c761e2c3c688de81f3138488590a700a20f1429680e70826074c0f38a7114de29d44e58d192222284429683c52216157466c80e703fe03e40b186a283cf1ec411241d382f2429c02880e7082617343508f510bc2074c1b381e710fa219452e87c719de08967ba870c83cf0e6c22c84bd19d6089445941d380a21f144328893073629cc22c8e790546242a07cc52d078a442c2ae8713108e0d9c07c806d908201b207cc3ad0d4501e629683c519b2039c0ff867300f2211c07c83ad1c6903e633981d30bae282c5048d1919de03e488887b11d4a188c3f48ef10a3901e633981d30bae157403c86a91416282468c8cef01f244443d880710c4625dc28e813f0f16190c52041d3a29a393443540798ce6175c2ae807914ba28244e491111c6a058e2ab851d0a6218fc47d89bd007e3df203cc5d719de03e43d8870c8037027c1928079123a006c5b081d302c506a639b8d9281b3463c5ae4079813e0c9419680790302167c18e80451e3e03645b0814b832a052a06cc0d9015e241a06cc09f064a060419680791e3e2d742ec8d390b3e1cf43338b6f04ee2db40288a8701ce104c31f836f0936384c6ba80d88037074c0d4801a81ab065430a80d483a701e42cf832d057e017c39b87d91f36207204cc8c5297a222c15c86d280f3243c04f832500f235bc5b28841120e38fc00d8b6080f3027c1928b650302) (ReplayFast.packedGroup 6 0x198a18dcb770bca2df2189c63d0b210c2e5d78bab18962eca098c83b026208f2140c05d109d04c641d813084ff079c3524131826209fc8bf883f05010b7624c8a9e850301746d2427f907604c4605419b975e3044606896b25ce316c17d819b16f9094e5d485e5175d066e06e8b4282630f8c129819b02620c2c2e690610bd209fc41d883f0f2a230441e862f11162d8c0cf82dd0ca20a0213fc253026220ec460827f0e6a2f1a185c83b176220ec41f80f0826320ec0988c2285ff351485289b6826320ec09842fb868242d2098c19b04a62304317830b17620bec129883f05fe1f9c41e8313026203c2189c37517222d6c0fd83e702ca3ba217dc253107e0bfc460883d05f6286c16e42ff8336094c460862f05fe0c2e32891770c664ae418342ff907e4ddc7ea941522fd0bf69bb8fd485f718bc69f812d0ca618ca0cdc83b047a066c178c62f0ca2004431985471dda172c301927485bb21446a6884f0b9a1dec125870f0aee01142e4419b907620f441f819a85b74ae431942d9907e0b5e005885084a720ec12942c5a26a255a14fc571091a0a7a147c00917dd09de30f83351ace096a129c23d04a60a3c13b883f0583359c10a427784a620fc13b42b982ee0f52129c253051e213c2ff845d04610a3e11e8253176220f45ed8bed1d5a38a40048231051e22e20f4c1ab03d1093677b83c30af21dec12642b7a0de33f488b428989e20a2214fc2910a790a3e1958b2504122dfa145c19f10a10a264ab87fc84a720ec129823c802319440084253907620f4129883f108e0a2473b826716b10a265ad8267833e213a129c83d107e2da40cf8bcd1d2a2f82126d21304b508d6423932282972ec460d8c23183a052c5bf4229859a1432112c291003e01d210dcb590bea2c4a10ac24d068656c2104c3570589078e387865e83a72424428419f866e09320c4c0750a9218ca0c0c50b0429052e1f591c0815f2ef41a08b50813f07bc21a406b832a183c1a5405f99b2187436d84ad138a445437e871b094d00768c78b8e8033100c0fa831306360d4c00c401b803a479c12f400b8296074c00580af0711002e196859f0016017c0c0819f0412006c0a581d3116a199c46b83c30016027c1e281890f7e086c03587d100a2078c1b3421b8312006c005821b0fb20d9a10dc66711ae231c437801b03121efc1e282090296074c45a83c303c6027a0c4c01b078a08240a581d3116a199c46b83c30016017c04f832d0b3e0624463886f04360d9c00b81e3894648446ba8a2103c616f210dc86f0242442c1e1912d059210f48539073098106262cf800b00be062419642098296074c005805f03020cb42cf819f0d1e002c196890f04361d0c104421b83a6199c00d83c5105620940a588b52216235c1e1800b225a336404f87bf112629c45378d751a324bf42dc905f06ce03343e888c7265e1b44503807d10d62392104c00b0b3e017c19682bf103a14fc48782090a861022104c63b00be074c333859f104a006c0a588b52216235c1e1832d00160afc04f912d059233640c080e708264cbc420836f120e383426c82e71c9e09aa0e9c59f00160c7419681810cea06543338db703a64cf420841e385fe1bf20e9c8cd0b1e0c1a0a5c667029506fe3ea891a8297167c196805f0016052c3ea818983121d0c48741a78a121dda0c4c2bf103a0afc29f8e2510121dda0c3c2bf0e6e41742a086948297002c0a587d9065a002c0a587371ec5057e0d38db68297006c99788d70036005c1b3800b0b3e0484463814b078a017c0c080e7013e104c11e815f0e8e442a0afc23d02be29bc68c83ad1d45057e364886f1eea225417d83fb0c4617ac4e98945075a3a8c53282270ed634644378a0b143e50c469984cd099612843558c2f00aa13fa0a5c32d0b3e002c02f819f030104e604192d48017006c335800b121d03ae30881868017006c09c89030002231c12990a70a5a01440c0832d0016011404f859f063a25e43a48841120e03ac7a8863f2216065430a818923d503ae3a4804501d6052c45a40eb897e44b41648cd91e3e181c1b381ad2216065477e80eb02be04da0d6c6c923ea18fc33b8a631c764aa43d58a2107f610ec6994189832a0f2c07541398036094c8538181065a002c022859f063a04e433881890c76243c42089070c7e442c03681950c2a3144a3986328313243c09c82530016006c0c0809f065a167c18e8841120e062478f80d5116906263a48841214e14b44468051008a12fc8968cd9063a0d9c3e291a7197e062444a83df00da138445a86070342063c09a92728343114c1df813683130b245388a6f14423464888922510c621f4271853105ce27044de817b08ca20ac3b181e30df904e600d8253214e14b44468051001612fc04f912d059233640c0832d027216a478f823d06ce21043e28907112629c45378a211a32020c888922510c6138c29889c1137a0504885863f10ca0b9c0bd882b0af61d8c0f184a70df905ee4f3897b29f2165a09cc01b078604e411e800b0302006c12990a70a5a44b466c809f065a167c18e80d510820d9c4838579056e050209cc0af0036442c1e18253214e14b4028912d0302039c04f859f0826241c1c485790c7e0dbc2c9926d05ce394443e8d8303cd04de3038045253a04da04cc8c501322d246ad85711a0101662f1855d0f8a))) (q (q (ReplayFast.packedGroup 6 0x28aa053c7350aee0ecc1e88665050a02863ec882080af199c02b809302ea02846058e471b4e2f1c0538bec814305d402b80a1109e0e1c40140a182ea015c3f38b63109e200c392814b14de346405080668297015c0ba884f10061c9402b87e703a60284104814a82eb015c3e1884e823b0044610405798462d8c184811d183a015c60583f318162ec47838bec80af015c5e388510e6e09c2083ccef00a20fac6bd889502ea16bc348405781260c6430585770ca6144416d86be80a700440288bbb157e2e8ca9082cb073a059473a8c8300fe53c41d68423052a236c4b982b300a6015c08390fb07050476008805106122d8c37380931556308460e8b451762047463c885114c629a42e68fa511ee213c387844b041a0f045bf81890906426431841898aee32ec0c443c187d605420c4c511031108365d88b992a5653c41068dee823b004461083c1092204721e0c011184200ac3c08b4507821a2208ec78100561f443bb853f023906260c486570fb21f821e0c7d107821de2184c3d9183a0f24605830907e722947bc8bc68613307418483c9812600cc1e48bc71b5e2fb21f1c847109d028642781d30e1e028442343e180222e24496849506050f660498c1d07b2213c22588a506110f665a2851107662a0a1e9c8b9109d03ae225884e8143024c1b48683014203aa1e8c8cd0e6a0ecc2bb8fad0cc90f263ec8918878315dc39a848885af1e0416b802a8767182c01b8047091503d61c480f484ff004402890a71dee442c31f88b507120cfc13f43ad80a215821adc00b0702030a07ac01100a2435c88590a7116a03d41e1417182e24de219fc011214e442c31f88b519360f0a191cb23202a2e5a178c80f09a60e2216cc0510c7e0b8416f88f50c110b5e3e881ae840f0b2c1648cbf202a16020e3c41d057e0da40e341f380a20edc32480a5042d06961db8649014a245200fc12d1f12007a0afc58705e9053632885ff0aee4a8c35f8633119a4ae2098c63b060d024e008840e80cf00440288bb1184200ac63c405180a2004641d883d012608f4033815f029a18bc09888c5034a019c00881311112214c38793330fb242b20d2c2071a7e05860c9830682bf0044061919c829b18bc09885cd06b61dec01b824a80cf20fc0334143901e00e45444067907608f441d883d21de0b5c41f8066825f173440783d31351019e0a181f30022199c033812e828707cc3338011064604be0b6801280cf04c446183c1080626b40a6812d06a634fc0cc899708aa0af40a1401190761f8c0f9888d025e05840338131131208f415f88c3002220fc317883d00160ca40af8737084d019e09888c300cd057e125815e82c308f40088483025e0b620afc5a110a504be0f9883d025e04c44c480110c5e15bc3298798825f07cc11e801109064ddc64f813106a20afc461874f1ac63894680816108b23bfc7418dbf06f1019e0af817c802320fc41d883d002204c40f988c3025e0584033823d075a0afc0d280db0c4a172c2a78541290106962d08a890349019e6ce8066825f07cc008812f05e21eb409882bf0e9e230c6b18d0102860cfc63f823c867f0d4422c86251dfe18ca178c131057e1d3c4618e24825f004415a880f075a04bc11e85a1034a0cfc31285c50b86151c20483790cba4a7a097c011056a07cc31285c30a8e1f5480b4011876607cc09888c305e20d44342862f002218cc2a385cb029a04bc94f414d82620f040a6436f86de2d9a1d9c1f302621e5415f87d50ade52021d6c1a903e50dee39b89e313da321c6828fcf18ce07641bd438f86a20ee40248dd486f706e407441f39076024e11e86671076024a0a2c6a30d4a258c02a870c8223051438641018a1e18da049cc1d107e0404049813106f60e3c1d68b9902da04441188c1903b621340f1c5e50bde2f6c1ec8bc682230d4c0f9839f0e1e211c02281e302210eb680a848318b6306454e83a9917221321cfc3b90d350e3e0498c0a86f720f45928b630b062f6a1b7c33d16510cfe09883510782100c4d68eff22da202c926825e85a32c7419e8b5a820320fc049833f107e0b445cc80930202002c0b68c6318320a6c41e8f1f119d0cfe608800b107a36945f042d1907e002c1688093181604c441e8da5043d0a9631282a485a322e481c408590e2412c7e7840105a20fd40424101907e024c41e880f05ad029e39e8848812720ec611883b012502665f085e91799024e08080a7107a02640498d67067d0266098883d0b9a0dec0ca8d6704960264443836e86f71dec19fc90d1069024e0538131118a1dec1a9883f01260cfa1bac1df01110dbe09888c50d82150c3634101820222e441f800b109d0cfea6d80130ba65292080c33f014e20f408085cd06b700442a38eec82031734098824b02021dea053c83b014d0d667228c5b10a22f24243804e81ab0da406a41e9800e07a47e7434d8fbe12ea1a5c8b909be211a19fc62f0445029e05387d28203040404c41a58016214a053c2d9107e18bc428831d014e2d8c061833d03e62c9419f9040814f18bc09888c50fbe06940618089014e077c7c68a46867f04c4462873d0ffe011404c89230f6d06960f981a50a9a0a9219bcb5b0af22d72098c66702610cc623a876c865f000452485e0864b3f8c4a1802886471e5400f83230caa0892191c3c9072e0964032850f0cba) (ReplayFast.packedGroup 6 0x297453389e71aea33bc50892651a92161415084c3028905c64288389114a2a220adc7d10f2606ba02fc5c50036175c428804387122a24226880e803717142eb801b02da010c997912d21ae442c1b38ef7197e18fc02f861f0f42044c3c785e10002005c53286c91c76140411383df0ce214f4159824509f60e44220840880bf3bdc885932f0c7e32fc10883670826056c0b885e10242005c364923b1c76298c5328a5d13ce28841138cef21ba14f46258f15053219dc46c805f059211c20b8d10b265e18fc65f8cd902e229bc53a8d1911e2284491d87eb076a09c20b8ccbf0f26442c99781cf078608ec752415b9dee442c9978389101e173c103901502b629bc68c81cf024248ea0adc581265e18fc1088367087e073c2f08121002e1494364923b07f612a4531857b0afa288402f40438036010c60690b51685010e2eb801b1b4a2f7485a8b3c8037175c0ad932f225a435c8858ef70c7e006c30f87a1022633fc000801704b638ec28083df0f524c6445a401b9dee442c997863f06ce44b42e2841302e2010c1bb801b0bc2048400b86c9247638ec5318a6514ba089c67782db05663c5414c84fb0ce219dc46c862306f2102416489d3025a138423880650a2613fa00dd10b265e18fc1b38cd90f26006c2c082c9039e0f0c45a846d087608ee3df81ae80371e4c885932f0c7e336400d83c3116a15e40e68a7114ea11b44f38d7514220b34167926506260c92021c2bf22164cbc31f8367225a17143a18cbf0e660b2c1d280830d2e298c5328217131627c45058a6f0372089c04e80a322ae096c1b4823b03b23f3c2c0887506da178400b86c914a211c41fb804286db442c3c980810ce222d42e5854f062105c615f8ef722161d0c2f1880f078a0e3472e82f11ffd056e2eb817102b509c63f3875f11c6147c13886a282e3175c0b8836d181a2d844288baf154e32845ec80dd16fa057e0af873e86db175c0b8825390a2179412980dd16b63b8c54d8bdd075e2ddc1f580411a620db2191cee301062e420b8c5d702e20872138c671041907360d7801f0f7e465c21d829104e105c62eb85f5043e17146d28851043e0ddc15f87430bda2a2440783230399006e3c98079080605c4a7a91a500364cf22fbc17129ea34b499e4171880640540b8420d803e08322fac5d70bea30345b08ca1172e213c428875706620bc45be45f58bae452c00985f51b4a3b8a2facda517ba213c428833115120bc45bb45d590d601f42ea45d987e6136c78a842e86170c2c5da45d7908217122eaca0709c50ae65288f15057237f22e4c1ef0426060432b40f181e2024a2e2c06704791156201901526f20e4477f8a6b08a917063eb85eb07f610e2198c083131604e43778fce83ef4de40fb898680a3014419842ff80a20bfa0bdc05102f506ce02881b284d701443d841e780a2079a069c05101a506b602881ac84170144105400f80a2003a040c05104d5010e02880428023004404040878022021a070c05101c116fe00886808b6b00442da44d18022134205dc051017501fe028807e8833004420c43b180a20ec22dec051126d0b4e02882d282cb01440b241dd80a20772264c051099116c602888ee8b5f004444e45ab80a239422cec051120904fe028813e8b2f014487e459180a21bca0bfc05102fd162e02888dc8b0b01446a84529802214a2175c05105d515fe0288ce08ad701446634433802210ca2b3c051201515960088cc48ac30044433455980222192150c0510541155e00894e88a9300443a84545802222da2a1c0510afd056600881588a7f0144431421780a2085a29ec051204d14d60288cda8a570044402452380a2426a28cc051260d1436008892e8a0f01443a9450580221e12281c0510a3113de028922489df014429544e180222a6226dc01127ed1366008881489af0044a9744d5802254fa269c05123c5133e0088d26899b00448d944c18022548225dc051252512ce0289358895f01446a744ad80a24ada254c051255112860289226893301446bb449580a2475a248c0512379122e02891b6805f0144017448980a2444223ac05118f111ce0088f0c88e3014483d446d80a21362235c05112991176028897a889f01444a7444780a226da222c0511dbd11060088a32887f01447ba443d80222afa21dc051112510e60288894886b0044310442f802230ca216c01109c110ae0088490884f00445c4440f80222eea203c011165d0fce0088c2a87bb004462043db80222f421ecc01117ed0f46008866e879300441ed437f80a20dfa1d9c0510ee50e0e00883dc863300443dd430980a221e216dc0510ed90ace028876a850b014443d41c780a221fa033c0571832019c6318c1c80cf199c14281c700ce015c60c8093109e1bfc4288c6b1212256c2a6854706c90a16049806700ae306442784d518d5071e03380571832024c0788bed109e4ccc63581c71cc22c92078c511119a17dc328856f0d79019e0088c21050a517c5d8805716c6019c24180f080cf2ec46118c19109e4ccc63582db1a320acc03342db802201445d88c0b184229bc4288631134e2dfc8da9424856700446108d190f1e0a5631d82a4850b015c60c8093109e1c3c9998c6b050a18c44284285857e1b7c0e642718ce20de2106c50f06f1074e0288f26831318ec01b4175894a08a20a5c8cd0faa)) (q (ReplayFast.packedGroup 6 0x8e00d85c50bae008c1bb8051265e44b486b83671dee00dc30f80fb078601b42f08001002e1b2423a8a6314ca2974283822719de0b3429e857f087204f412283df04ca0e441cc812d070503ee028932f006e1e8430f836721ae008c00d86930b8a16a4328815d0bc2000400b86c900a626c453783ad0872059c21d40378bae014477b836721ae44b4011801b0b8a049c2f08121002e00dc364821101f60f0c2bc815f078a012c25185d108c61c6c7408a1f144a148c3388a2f13be0b2429e85bb0b0209140609207022a0ef499e8329079615d47b6415f9dee084407d83c30af2049c2f086c902424cbc25f85770e82058412d8047029a262c4f88a1f02be16040c184f3093a05aa0c1c48d090a4cf48cb9207025a561c32b416b880605843bd85bb14fa1bf20afc2c9030505362bc86c919f228bc4d28e7b1a920acc16682cf0a42117c01440fb824e04842f08ef70ca209c406483c5106a096c38d80a3007a05344988a1f01f63a4c6fe80c10b0207644f5414d81461b2467c8d45145e14f4159824509f6102431d864f0796164c3da90a9105e38f2029cd19145e0c2413682b280a3175c00d85c500a230b45f3805303d62ef45b7801b064a160c17d8bd3166211045a8405397ce30b401b8b510e32014c42a8bf880a72f9c138832517a501462eb805116b64ba40288b650bae2d6c00d805316ae0c9471482fb16b22c4c2208b3280a72d9400d85c504e20c945ac40518bae006c2e2805300a205341478bdc829b057c42881a30b9a1dec0a6824a82bf2ea45ea885105f617343bd8b3d296605362bb874112b60114329854f0d72123c0b5806480a3014c2eb801b00a22f740a68e95179105365d983f3155e19444288583164e446cacd8b810fda0bd47d2858d0782363c3c74051834a014c2eb814d1dc613640288e9507b50146207801b0ca217142bb87410bfe160c17d840720ea446c24780450866109c35c82c900ca014429a414d803619440d280530bae06c40a6832510a22e9c5e58835075e1b248bb959916ea29bc16482fe829b006c2eb8053034a06c432885a90d2615dc2ff884f10a2160c38c81f9075e057c0a68b290c761f240d7850107da0fbc400415f875e17fc2bb86512236057c3e481af07d6110459a415f9566057c5c141f99632110459c41b1921a1aba0d7c4c321d5069600d85c500da008a0d1c84f00121c6459f415d8f26007c32886330c9e1f540d840538b8a006c01b8053034a068a08ac403119a06541a984e9022a114c0fc815d2495069600d81610bae014c23441618ca64f32093c7930faa06ba029c5d70036171413880c907c900de3a181610c9e1ed409340238bae006c2e28023185a2f9c1ee90d716de2e94263808313160c945e985770e8200dc3a58bbd00120bec30a8bf916a2194488d8045091e2e2c35c80651d6201460e582bb03b239fa01bcbe721ae0f741928bd30e820e9413883e917f21d7461a85d30d92214c227867f0e3225f40518b51199e2cc415f81b91cb9008e2eb801b0d26171401b932f19b244b41b38ef7197e0b2c0418a1f14de062402983c508360f0c2bc85d10946069401185e10242005c3648d3300a2113c14b824913c62324911851c804717143c9912d265e020c5378023047610e2011c0230422017e3a1805e88373bdc32885a9225a32fc99783a505961a4c1fa858122ee096c0518361042e048431d822287eb020c537898b05960fd409c848b1eee162a0c4d32f010629bc4d883a50596336430f81f310260f9c73a83ad08461f3c4b04053a65e0e94165836704e20fa41e185e1024215e436485070cfe298c05181c70312096a01bc5d700a600dc16dc24b10a100de02985d7003617142bb8741006e0b6c771836d80120f6216dc3312ad617141468083136229bc42885cd0ef6037c1f38c831cea108433887bf0546123c9b740378d2617141b6843d217a0fcc7718557150a143416583e909b210bc364956508d6278c4be822720e2214c38c9075083a1e043da82db0566193c12480370a56145c32643e98e82017a1b6c5c5022e09f4198d2e916b5045e466857714de21443bd93cd006e19c432783cb08761ed43df860c80a7175c1b6805316b63a545ac40538fce006c2eb811700a60db4ab585a90d26004c0418a6f109e214441a8d670db20cc420d83e880a742f402981ff0a09130e703863b124d1106258895a8837020c537898b05961b641988b810b2e1644400436d921a006a198c08314de26c4198864116e60eb42c541178bae006c2e28271022e2d6c5b2836d16b1045e2e2801b04e2175c08b83f31dc60f6c192c717247d045e2e2801b04e20c9446686510bae106c025884f10a21c3c2e6883511ce1b7481781950596020c1d286c1131629bc31d864f0796085c15e8097022e0304b0080230f6a259440d441b8036171420d87b50c9e064c6c592bc88370afc2e287430dae006a1f2c83510a109c64668651254609c432787b486db1c5c67d43258b8a006c6c8805e84fb020c0094271919a194495183e50a29068e427885108361a342ee827c82c30afc46681a302c21ed20a5c8cd060d017e3c9814a8037017c997801b0b8a175c138861f0f420c5407ac0f51ded09c602f932f2216175c77b863f21ae44b42e2801b0e561f9c209815b1b2604841e18389116a48ec2bc92c114c6) (ReplayFast.packedGroup 6 0x3a7ca114029806e01a401488b522160d9c86b912d265e006c4208ef70c7e049c2f0801709d60b7c2804037847a00a60148b6116ca23b400d806900522d9401b8b6f16c60dd43a1884116ba2d8469c90bd150e01742098483066e17ec168863f109a126c4748d751d4a1bb42db403796ba4f1c5b78b6316c2006c02e84130906210425f8b5d1a7242f4543801b063a1f9c19b8b5b0c7e213424d871913ce35d45999265229e16e42db89430a36025c06086ed142e12ba014c0690906006c02e833d017a00a458f8b2316622c9c01b8e65163500de339801b067a29fc203803706de312c5388a6f1aea34644358a0700fa14c403f88410af20b4203fcff702ea16da01bc4bf0ce6006c19e8a7f080e104c00587e70f26210416882d90c7e11b415081cd01b624fa014c0bd003601a4241805d00162104014807f006e30b46cc8bd2806f030c19e841305f200dc201821f05d203c426d83d907e60f6c2178557200503c624182d90c7e03c45578bef17924fcc6128da1071611b42628ea525821d8425940f181e229bc089884c81e318fc67c8d19145e03c416e87eb048a0b9c8a785930b322fc45e094d5105615ec23c85d51e5e0eca03fc0bd0f26006c02e80c30e860afc3ea83108053006c03480bd1082120c093802907ba30b460b8be70a521d7461a82d90d9211742278a6313c61fac17385928053006c034805d017a049c061838d03b212fc420848300fe136c1ec8ca107e63b8c2ec84d9085e155c5388a750d923fdc4f38a2114221bf416682e1059e0c4c25280290b2901fe00d80c3001601741c681ef017a25e4093825f03b2011425f88410e8601fc20181118722084c99e81d70cad03c668c8efb0fd501fe00d833d00ba104c03484830fce01fc5578c0d17de2f749f98b9b09aa0b6423682a101b501fe00d833d00ba104c3f380f1143e29bc0888aa7172e303c3de8bd9074a1b24528956514ba13dc503807f0e75044624181110c82455c30e89c5028a19cc62590e301b505165f88bd50d9234cc78a84651d1d04465c98c4b173903c60908083172e55545ce942905b23fda01bc0f1090621343ab8037010627c45058a6f22ae044c5f78bc927e60a8430e89292206132c55081110d51044e38b8bc118962f2a05ec01b018601a4241805d0016024c08980bd1909044e2418c9e81e30f641f98e6507b502f63a786de80d3006c0058069017a44b413b912d0036002c18e8d6704b60ce4108811301e102f6034801b0016359c05e8b65121a086c6cc8b58817b006c18e80690116002c6b38375017a044e3a18133121a012468f868500ca15bc3278cbc817b006c034800b1ace0572045c2c1001501a604581650226006c18e800b225a096c19c8211066a187c15f815f0e86442c9978145127e210477b863f00d206e412180bd0091044e045801b0016442c86b932f063a36d477b863f0226000400b8a151c750596045823c82b712c42fc86250b85022e00d831d0016056c045837500ba0afc0af884102ca0ad431293ce82cb006c005805d06ea0c7415f815f017b12c431c80bd0a1623ca0afc1ef0471051620185f682571f2436484710a060944325408b82b6006c02e800b202a04ac04592cc8257006c005805d02b6022c06140db810629bc50590ed005e0512045c481057e1d0c06d86250b96153c25b8541103a1ed4095808a82b72d8c049815b0036057619e8b2482b7006c6da800a8037199c00d413d96e60c6c6d6412186462d6a055d377119a06541a9872b0fb21c1c086856f03ea12e440c938d0f6a02ac1c241179f4a0bbc428912c81d31d042bb861512b601141ab854f0d7222b40328191052501860de82f2806f2e6c38b8b8e804707ac5f3401b8036171401180e9006e4cbc8968cbf010629bc4d883a50596435c66c85c500461cac00d869300c218ec288864f1dee1ed420a861f0ac207cc1f383ad2392204c9bf88db24090186011801b00c2171201bc5c50046006c074803680c31cac329806081d31f64074872b0ade194c030864f07961ed411781ed050609e2074c8cd0e561f640748193022d03a6466872b0fb203a408bc7b51032206c2ba8a9481d32334067c64f060d00de2e28037019e065c5fc40cf806e1714011872b00361c941ff8bd308862cc203fc6470f0e071a01bc0230036171401b807f10820cc203fc5c50e561c941ff821b10a100de011801b0b8a1f9c01b80cf01d2103c1ec8a8509820e740b28c831cea15fc165807f29e2108c46d8945022e3984203411787b21a4c073884103163b8c28682b681d3033c00d8023006e1714ab580e90b8a0456420846881d303a407dc84105b503a6073872b0d2615dc420815b051a020c4d88a6f10a2037c2cd83e729e2108c73a87cd05460b1c3df91e92721033e07d8022806f1a4c2e280fb022a10f41ec8a850bae3b8c286811707b600dc2038e1d20ea4ddc21384d706f632ac29584cf07460e8423c864c806f04542e280fb0bae3b8c08b83db0aae00dc70d9074806f2a1416585c5006e10bc1ec843d119a1cac0ff937702fa109c26b839b125604844c583e10802076406780e903723aa44be899d2aca1b3c368824e82430b2c6a2899f0a860b4c754837f0cda09a445841178e5636aa08ac0fb0b8a175c13e811705b503ee2e2872b10a201462e682e4806f233439584fd0551)))) (q (q (q (ReplayFast.packedGroup 6 0xb6001811c804f0014000800322d20fcc6b380098016318a001c003000a00240058b6501860cf45938d6700be00040138c190007000c02f802d21862d743888096805b0014001805f0012002c6b3890d0436316a00ec273027e1ff2001c009067a030c00580050cce000c5988d67003a121c34f401d800a0024005801d0186100c18e80930a22036c2e4933880070024005801d067a030c02f8711000a000c027807700fa3ab401640a999de10e203ec06d17e101de002809301b6306a027d015165201ec592401d8cce002419e805f0e22002c002801d1662359c5fc8ead22310076004833b00be1c4400582f9000a000c3e2804f015201dc0788679109a16b400e8a1f14de1bec37a8ef9053a01f200ec0c30016020c2df8487003903c63e28c5b0876174c5378841024101de061800b00ee2fc42438bc11cee2f5406dc511044502a63e2871117322fb40418a1f14de213421d8641010e16b437d86f500fb06ac475404f80160014000865122ee013c2e68eed0962151c1b2883480f70a9408083ca801301f406d800917dd009e05483588013019c004807a804b0094013897e81d3188c153828881b7017c053807d00ce036c42095c881b701f4033805f000a21045ee807f143902f615388d8816b122429f84f70a3902ae0bb89ff0cf502a634684870601029e7858c63168d01f6631805f8002309c5b4807d00be00045b48005014e002c19e8b2b0152121c1b840a98002017c3e940a780be214204cc5a30c3a252c47e818d241101fe1b4819500fd017e0008c2716d2017c03ec0c311f1017e03e800b00022da419e8b2b000a017c60e40878cf20fe4468407d800a0004033807d10820c9a03ec841000201f41b48195013201fe149813680fb21044b7405f890e02645e692f30bba2fca002c0050002017c5b2891f08c101ee4208bdc80bf0004002805f067a2cac5928b2705c6316a02fc05f00f6318c606407b80be00146318f93164d017e00280012b75005e20194f50c4a142c25b88f31fe2264a002c005002e0cb402f807b1e162d1a03dc32d000223e202fc32d000223e461340178cce0014000816d002e030c5b28b6916aa40540ed401780be000444c80052aba318c86d40058cce0014000800b002e30346318c1080d3147441981b30ff9005e0028017001601a4428406b9082019a034c0670bca00b6420821e802f00040058069005a005a034c00b005f00045b28c6316d100b60008899005a41645cb813916f900b600588510002226400580670bca210418d8947218e04e2002c667000200145b08b6516d2076c0008b691b3a2d642f78c5a800b01ac000802d202a120c750806b005a405403480050002226417c848306ee00042098841043e18fc16c884d00f62abc6138bef27e611b491484d30542453c46c82e7005e16aa03dc63f0906000462d8ab70b4a2fcc2368ea50dda1ba4259406b800201ac1ed8d9d090616d2035c00122d2391c650402d80d2000444c82f901ce01ac24188411d42120c4268f5510b218fc041802d13e229bc531915709a6279c1fb90dd10da149c859900480d701a46ce800104564f4a034c001181608c442681e30905001600285c480bf405414d404b8a6e465a00dc001002f0fcc6319168800b0004002822b109d00163a486df1b3a0872000c01b0002001400b801b000a002c17e8000800b000400d800b26ee0224002802983be228489640058036002c000800526ee233418e80ab032a024c053860f00d6012c08f80b50fb201942b782bd0c1a1b1c74f8256800b000400d800500ba005e3ec877c800b199c00b801b0002002c9bb8089225a0ce412d80290e56001465f93550cbe1f649c684b90219001600b801b0002002c9bb912d000a435a014c23d002f199c00d800100164ddc0618375063a05b45aa933926aa1f640fa938d097204345b140018cce006c18e802900be44b4000825b06720cd4108861f057e233403e87431c4a23343da819301521162000c06900be0f0c1b390d7225a4cbc014801b00160be418e80e7002e18ac30f821100fa03a41e284a310823bdc2bc807b0bc200043648f0114c629746ba8a210a0e33bc2568d33059a1c14528407b9dee15e41e285d109460be43c9807f13e229bc25685bb00da030465f8e750f7e1f3c18b81a710da07bc03d407fa65e00de0418140802f01a402f83c300360c74014807d006e01fc02580871dee15e41b38089078a1c6c25190d7225a4cbc09385e10002005c3648e050a46287c16f81d2810f23340ca860f00d6047c05a856f08621ed449c407f82c200a203ec23d00bf00a4034801b00160c7403e8b6f16ca2d7405e8375042a0afc466807f00be04cc3a1836f257601340438a5107be115c228815903260f2420e820e810f006c18e800b042a0dd415f88cd0266013402f836f14e229bc510861716b210743c087b5010e064c09840bd80fa01a45ae8b650052006c00580bd1faa01fc07493c6817b01f40348b5d16ca00a400d803701121c6403f8841012f3ab45ad407f96c601f6014806900360cf4061819f006e2c9c598801b067a030c0cf8037163e233415f800b063a01f402f813306de1f2402685bf143e29bc30b8a5116360f7c0ac841c809b100c026407d80360cf4061819f164a00de46682bf02fa0654054856f0e86024c30784310d8e) (ReplayFast.packedGroup 6 0x44b499786eb197e020c09c8a6f0b0210ec21c8d6706a219c41ef825b29e6028c01983610c7621cc284840880231e7c03c400f8006352a002c0050b8a000421680032216435c296912d19b24cbc20985d71dee18fc00786eb007e0f0c45a801100123a9402685810592034c0f980b51c9a09fa004c3c3265e18fc00090d70a5a44b400484bf0b7901362018003265e18fc000852d225a1efc76c8a6b009a096c6a489e50bcd01361a9804d0f3a324a01fc0010006003c375821122164cbc2eb8ef70c7e00142e290d70a5a44b466c80570b020b240ee81f300b201bc12d880f014600fc1da807710e648ec72a8a630cee279c08b90dd0376220a03bc21122164cbc77b863f0fde0f142ae87210a321e040db406f80064cbc31f80010a5a11341e2855d0e421464034c781036e21ca02cc00100061efc48181631fae0efc0968cc303ed015e0008003001e1bac2eb8ef7085a442c896932f202a096c01f839b08a900fe051863f0fd6085c531882f13ce2202007c00322164cbc2eb8ef70c7e00142e2800121ae14b48968cd9082600fc1e188b5071200742c082c9067e03840f9846d07f60ff40f3800f0b560ed4384403f800a1714398800322164cbc2eb8ef7000210b489691cd0b020b240f9803f00ae016415a82e480b31cc48a18cd50aa200c44428ff329ae0de202bc003265e000486b863f0a5a104c0738f1f078a15742f1805710e648ec72a8e3b14ce19dc1fd8a11079d015e1b482a5036e1e04021c60507be38ea01fc7bf097a139200ed32f153a46ec65f87bf04f500162e280032216000486b852d225a4cbc1b387c5003a000400180050dd605b410890d70a5a0d9c3e2842d221644b4997803f04b6175c77b880f0c7e028c02182f9059207841b982170a6a0e6c1ef845308a23bfc1ca40438146442c997863f0a5a034486b87c5085a104c2c0804308aa0e6c10b40438c7e20b4417888113c633e46778ccd141610e437b86e307a900fe2d4800100060014375852d06ce034410890d70f8a1714885912d19b24cbc20980e7040e40542c081e103ba14d41fe88411dee18fc0f9803f00b244ec12380f2807f07843e2803f14e229bc5108d19222a38e4244853f0d9611fc021403f8f8a034c30e80b5138a298c51084f4800b000c86b80010a5a0d9c3e285c5221644b49978005003b0f0c45a88311d4a0d54004c63f02fd00160ff80030b8a442c896932f0bae3bdc31f801d04b6203c0518033197e001400b8580800b000c89680a322164cbc31f90d7000214b41b387c519b2104c16481f300ae12fc3898567007e001433b8a3f14c6002202bd32f225a442c31f800101460b2410b83b503e6435c29683670f8a336402b878b0a7e395471d8a630cee0fec4f38a21022e176c44090dd092e271c23287ab0df9015e28e853101a626f453889e702f616642bd847a808718fc3e280430f16156c28c40438f8a138c28e853101a626f45388a2102f63c743b1403385960e9410b401d8006442c99785d71dee18fc0ff90d7000214b41b387c5225a336420980e7040e07cc01983c50aba1c4c2b385e30a3219dc3c5878d11be14743558975141e282473c8cef003900ce1b4800322164cbc2eb8ef70c7e435c000852d06ce1f1421685c5225a36744bc8581027232fc01985130f16019471d818f07be0682019c003265e336489680010a5a435c88585c506ce175c77b82071b3a160401987c5027232fc4bc8749097e07cc1b4863f085a010c52e8cef087610e406983df0a3a06843c683b5031e06b41758065026a17840dc8fa8808707cc31f8489016a48ec27187f301a629c471780430bd607941fd8302808719dc190800e806707cc31f81ff0f8a104c0198a3d14de091c13580690f1a0ed482d826f05d500ce25f81f30c7e1f1468c8489016a14fc2718531137a00cc0218a7114423c743b1844702f61b2c23f404384d6188a019c0450e920da40ff841300de10fc1fe883314e229cc29a8e2f1cf2076418287fd047e03042aa81c50252042a002c3670a5a0f14389910b0aba33649978a7114de29cc7178d191cf2010c435848911a6091c419400380ae002c019800100ee2da45ae800301121c7c04b800116d2022438f80c306ea001428886530eb5000e00190c3239a024a061cdb116b101de02b800b0066000c1ad80c3239a2fb40008847281d01861da806080af01dc0018057006621040008172814f0d4c0ca8d5905864ce499e81f50b1e06049c6407780ee00cc001811500ad01f606c8b5880ef00cc0018057000a035407d4033800a000c03b800b0066030c1ba804f16c500ce0018005239a00cc049407780ee000c02b80050e4a21041f2400984d6002203bc0050c06054c001405f96ea17a45bb404fa39a0672021cf771e7100b62688418800b199c00240279a3a2a6a002c001005a2da4013800b000a120c001884d0e1e1c7c3e0402d804e002c00180c3000a120c426870f086d009e14d8005800a05b4013800b018651f41ba40278006015c01382e310a1009e0018057000a0004427844d0e4500160008003000a002c1dc84df239a17c482040058006015c00288508013122405a853f01f201a2002c8410085000e00190bd000a101c19e801a800b00040019169217a001406180a6800b000c016802707b200048b483f3000a0024243918f07b5)) (q (ReplayFast.packedGroup 6 0x14b4896932f21ae10b400483c3003a0844375802908064ce46ac81f5271a365425c818f0212041400b83c51a0617847eb81b6802f1cbc7704009800600540038001000a002c8e68211001200a200ac0030479002680a86ea800f199c001836722160004296932f21ae08f43e288411dee001c1e188b500123a92003c00322164cbc4208ef70c7e000429690d70f8a44b42098015002e32fc1e28083074a001c2ae87130ace28f453781fd21d5005e001910b265e210477b863f000214b486b87c5000a002c18e912d19b2005465f86eb0e660b2c04183a51b3a298c5328a0b14de43ac12d880f13ce089c371918d07be1d1486e861d29e6274c479812b0a12178200ac0050016000c80a8029002e0842002c6670b8a00cc000800321ae14b48968cd9265e00fc2f0890300960ddc01883c300a608442eb8ef700320f142e880050592077402781f30cf20162002c00321ae00641e28031078600042eb8ef70af214b42e8805304221c8400280330b8a00fc481804b06ee178499788730d2644b466c84130b02029c12d80a3007a015c33c805b14e229bc53989e71f4a346473c922300c2005427b84e280b7470446c8495053a1fe426e82188033000c2eb8ef700a6084401883c3000a00cc2e2800121ae00fc481804b06ee1784296912d265e006433c805b0b020b240ee81f300b1016e05380470306100c3978cf102223e0c04a4019800600c41e185d71dee15e402980330b8a000486b803f1206012c1bb85e10a5a44b466c932f1c1e3d445388a6f0c92191c7178d1909123d6c2718531073624ec00c85810592013c16984710b1a192c066808d060a05bc09240198e5e060c9038a5900323e0c3724053800600c41e180050066171400090d7007e240c02583770bc24cbc439852d225a336454e85810592210477b857903e6014c1e285d1009e19e402c826b07f629c45378e3b1c5e11c468c82d30c8e122445140598af20b2466c932f0c4624f405a812514c629a4238845d0da2053c02d4053a65e0b2477b81f303fe0f0c373869319b2104c25f80d504b61dec05180cb09220ed4027867900a629c44998e2f06660262029ccd9265e09ac2e0806f14521c9a027cf510c8e082a018c00500661714001800121ae00fc481804b06ee178499788730d2614b48968cd90b521c9432883c500620844390804f059207744208ef703e601cc02c8a6f14e6346451780531cf2122429f8e6b09921b443fc85330cd1016602c91c080e7383c7a88ef314de18ec32382ab145e014c20485330da213ec4b88e8c809f1c941e287210b520ddc3498cd9265e104c2c0804f1082096c41a8ef7014600f402b807314e229bc4998d1901fe03f427b80b5232501ce39091c102ee02ac05a8a651cf202f43fc40579c1e3d447798a710c92191c15589330a3a461c07f40318ca21cc454e914500620c3432b83788097000400190d7225a4cbc3758cbf027247342c0403f8b8a00140368003007e0f0c2e280330dce000486b852d225a4cbc3758cbf03fe0b2c041898b14de021c8c680710b46257c4a091cd0b0201cc20081e9010a16cc22e89a0807f171401980050d26000400190d7225a4cbc2d4807b0dd632fc8e683f50b0100ce001912d000214b486b800f1dee00cc01f8cbf078615e41b387c5047a0014997841300960f1438985d10946126433c806d10e6178470c80791fc2287c46c8a2f053214f2025c003225a000429690d7001e3bdc019803f07860d9c3e2823d000a4cbc20984bf009621cc2f080790b0201dc02b821101a210ec21c82b90cf2236451082a7147e0cba03cc3670d920f0c2bc8cd9265e0b240f989a50a0e12a47fb8a6f14c6191c33c85c10912138a03bc0030bc200049978873097e3bdc1e1852d06ce1f14349912d19b2104c2c0848704b61dec0a689f1147a29bc126843911b2125414c87fb0b5e14f41db83b51462279c162404b897e000c89680010a5a435c0078ef7006600fc65f83c30af20d9c3e2823d000a1a4c66c932f00220844068804d0096160416481e103ba07cc2d885350d9a0ff403b8a3f14c644ec05a80e880ef38bc510924502761bea025d33d00960964903404d8b1e013202bc001000614b41b380d1042244b486b800f1dee00cc01f8cbf07861f140028cd9265e29c453789e71f4a288468c911511fe122427b853f08fe14c44de822908f60bb473d839b04b60654161401180220902026c79d053d00fe1e1836719b24cbc1658083074a29bc043918d0466298c7d2850705da1b2c366809d0db500ce00080030a5a0d9c01f80d1042200cc86b823d000a0ddc00080030a5a1f1499784130ca201ec43985e10d92014c50f8a6f23a60ae201fc03306ee16a400190d7000214b41b387c5047a0014349912d265e104c026825b00ae21cc2f086c9007e0f14389865100a6287c537843b08720ae4135805987fa200201fc6c90b52435c3e28693265e01642c086510592014c03b898b14de031c01f40578022015a03bc1e507f614d2037c0710c4625dc05a82b114ca39e414440598e92100c46a848529e9015e3288254809b00cc2d48003001e435c000852d06ce1f1411e80050d2644b49978d6700fe081c2c083c50e26194403688730bc21b24029898b143e29bc3e5848b007f200421d40338006003c77b90d7000214b41b387c5000a) (ReplayFast.packedGroup 6 0xf6a008c003033e001c00d80110cce008a008c01b000e00640088003033e0054004801d136229bc428827507d63be43f891c8803b002400d8007002a00640088003033e34646a2878f08ea12243c587e9003a000c145401d804a0ebc13a83eb063e0ec406b858d0e59006e00d801d0042002438e823680430014001819f00ce1cbc25a88510b9a22ca00ec01b000e00640088003033e0014373802100121c745df8b75152e0b241f5801c8043001400380190022000c0cf80670e5e450c25a87bf0e16076401087250279008616483eb0a69006e00083cd111a006400883af0006067c00286e700022adc98b8b850fda0b2417a80411f4a38bc52782011bea008442889af01da041a00cc003033e0004003801902e6002438780050006067c0818066802b000c0cf80148033199c00880050006067c0338001000e002400c871f001e1c8c5a88b3d083e1c945888cff0d15006600480070cce00440028003033e019c0008c3b17c2003c391841f0e4a2cac67f8c108023000c0cf806710822ea41e38003033e019c0028001176e002438e8ba710822ea438f8b391e3e160c58c400fa39a0012004c00304cd001633380010006003c9978cd9225a187c3d0852d06ce435c11e87c50012003c86b80010a5a0d9c3e2823d0006187c896800500320c7431583350422096c008802f078600a43878713078a011430a86b9003629746778e75087232fc1ef8565023e064403281cb048632b4851401ba65e000c30f8ef70f420004296912d19b20a1405a8873003600dc5374029801e00bc1e180111dee006486b80010a5a0d9c3e280030c3e44b466c932f000a1a4c01d802914c6299452e89e71cf233bc2b58aad0872105c2f584f10ffa2764271855f0c920294710402f801e44b4001861f00320cd412d8d670009006600790d7000214b41b387c5265e08f400187a10c3e44b466c80050d26004477b8189197e00641e1802f0e1e1c4c38a80d1078a00c45318a6514ba29a44f38fa51cf233bc47b856b155a10e400d83df0bd615944a289d90066144c02a86471a92096c0c5804506ae1854214811f0546064479682428067157c019878d055a1fea019c9530a3a41bc05284e68063003c86b80050d260d9c89680031dee062465f8001265e1e8411e828500da21ca017c00f0786435c000852d06ce1f1499780030f42187c8968cd90052298c52e8fa5144233bc47f856b155a1874114850705da1b3404e864a8053003c99780030c3e0d9c000852d21ae00ec1e187c50f4244b466c84a10a7e02d4298801b14e23e9451088ff0452141c366885a803715ac556862280334cbc00187a10c3e005c52e8a6919de23dc1d68001000614b43e2843b0c3e15ac2d486931001005e99780030f42187c8968001050a1e3c14a88728023352c007c001000613b400880170032005c00780110006167c00d802f193a2abc5ee8b812b360b2400ec40b05ea160c7d28e2f013a0f046fa8851020e26ba00cc0030b3e318c5d94017801e0044001859f003600bc0008c27156e2edc5f08b850e7e0bd42c388508023003c002800100060044045819f16ba12ac04b4011801e00040088015109e0c3c7aa401580020b545f040118022003c00280010006213c6318f551766359c7148b268023003c002800110a2359c4b7400fa186001e001819f00d500160008003113200149978cd9225a187c3d0852d06ce08f43e28007001316043d4873f05ea43ac2c48354800f000444c80050a5a0d9c3e2910b047a4cbc00187a10c3e44b44208ef701ea33fc31f825b0f1e43ac2ac8a6507be19c473c93192236234c1578210800b000400180070336000444c800300ba001c1298004800f000c02e806a800b000c02e806b000200140598003050100160008b4716962d0c71f8b3c8007000400180050016001c004800f2482084404d8028801f0024002800b000600540078029239a0842007c015000600040048007000a002c8e680a70dd50026333801500060d9c0038005000214b4896932f21ae002412d80170786003c77b877b0af200441e287130946006465f806d10e6178470c84bb143e0b7c0ea40198e261f1416580830a4627c450f8a6f0d961b347bf918d01890046001800904b644b400380050052084400b800f1dee1dec000852d21ae005400582f9097e006465f801100ed00661b383c30af21f1466c932f0596020c6a089f114de191c2c2843904661d1453189bb13ce141ca7c8e7a802f000c0028009005208440008015000e002c18e8017080653cc34284b70b8612dc342807b0302142c3f294e6802f000c1b380010a5a435c3e280070d2644b49978cbf010629bc21c918d07f214b486b87c5087616a440040098002000c86b801506ce001c002800b0a5a4cbc0ca8009078a005c1e180190dd60b0c1cd806d10e6178472f8f4a8033000c1b38009078a005c1e184a3000214b438980e721ae1f14002800b05f244b466c932f082607fc00783471dee26544cd85790ba202d424c8a6314ba19e45108cef00e21bec14e8438802f001c0028d6700150026003819500060d9c000852d002a00140058615090e084406886eb05860e6c99e80070ae2000c1b380010a5a435c3e28015000a4cbc2c7804d0d7e21cc2f08671088a08149e840078cce0054002800b000e000c8858001063a))) (q (q (ReplayFast.packedGroup 6 0x37a012c0bf18aa1104a70832b00bd004e0088f67000d003e0028007002600940068d67000600b40078000805b4cdc2e980df004f0d0459e4025800200140038025108600a2012c001004e000c00981d1002216849914013800a001c0098025081e0d0483a4025800e001400980af004a4cdc001869b005a0d0438c8bb2805b2ce45a18e6d167900960008007004a0032009c00100260004002800301ba009c42688432b9e298c52e8d7519de308c266802d181a2f745f78e6d176500b637681c0804f00140038027002200a65d883431649009e0008005004b1034530400580020014009c8430239002615e83cb092500160048005002a004c00880030ef636e200ecb45068a2c9200ac0010ade23340ca86530d86163c1e58a05057a03ba004c001000a004c9ad8001000e0c7400e8843057e002400180150b42177a00ac8cd123210743df80150c76010a00ac01d0ca6005200ec001032a19d40a5858f1409004e0028007003a004c0648fc6803b004c0028007063a194400e8003004a000441a8738804b0004328801d119a1864951841d25a64c4c1e5401d800211dc33a4015802a06d400085a7012218ca009c0050002000c421800b1ace243441a884c800b000400e80050906210c0098020803b0004421801d000a008e2418db8803b00044218c0b0002210c6118001108600142418c9f00020014421801d000e0c7400185fb0e9e008c5f6802705220092013c673004e298c52e8a6713ce35d46778a111d4a07ec31f8562804b018c3cb809f25e9008e000874f000a210c00e8007063a000c5cc85fb0906008c0138a5d14ce33bc50880250a8e0f5c2b683aa804b000c15f80250c7613841e8815506320de43388080804f4f542ce4025800201d420492710ce20a1a011c0030a1e027c0118fc10811008e27083d102aa09741bc85510efd00760008483016e327a002c005003a008624f8000803b00044218005003a004e01c8c9e800b0004002801d001f210c6dc40058002007442180070026327c0008d9d09621d3c25f8843063a056c31285cb0ada001401087bf0a96003c52e84250b39003e6058cef2782003c53189e71846009c0008a2d199a33bc2d491571df20f7c1fb874529e64f8c30e89d308b607644e284a70dfa30945ee850306fa09443b2844e8043000400282bf103a154c239852f0a16169ca7d808e801f00ac8b0859d050a151431f90e30c860e9c8ab8a9b001d00163ea8004803b00740008003028500760008845025d00662f88db51511001e00880070239003e271873b0031001e008800f000e0f8a00bc0170495001e007800701d500663eb8438800f000c00782db000e214400bc73700a1003e00088430cce003c00c80070e4a226400b8bdb1b4a302a00bc0210056007400b86d90032001c74c8ce30ce20304277911f14e215247178401173100860038019070e0f4a00bc0070006005c00380210006006400e820902e5008600c800709be0f4a00ec021003a001a010c0110002006405b83d2803b000c00b401b8e6a1f6420a8ee708e60af403285390ea900665cf8006802f20dc4284015919a064c0674007800e00464218000800f001c007cbed00062cda003c0070006003c60c8bb117b6318c4278c1d266616840088c0b17b638a42208b2480233c4c5d8400f800e000c5ed800110a2213c2f685a100722c92003c00700062f6c6b391791649002e48685a0801315bc466878100561f5440f40079a9a000c42782310b420bc442840058a1e154a001c8450003000c003912d0002002c3158211001e08f2000c0070cd60004003932f0006187c8968005001229bc68c806908e9002600180070c3e4cbc3d08009111a000400b80110b8a003c42080f51dee14b41088721055e1bac1e1912d19b215fc2b58623016a29a447b842902f2000400180070a5a44b466c932f0c3e15ac2bf8623016a299473c8a6313ce176c4ee8693111a10d40028015087619c400c88730ff615542af86c50b9a44d200ac00700021efc00a8902802f001c00483c3111a000429680030c3e44b466c932f000a1b9c2c087a905ea1fb47d28e2f02a247144d889af1a3233bc23a878f091215ac00b40118006001c30f932f0f42002444685c5001e004400086eb108203d400280198fbe00560a382408013223400180070c3e44b466c932f000a1b9c00a80090b021ea416480410fda0dac0ec8fa51c5e080c6fa8211018200649ce83c10f7e02a44d74019800a00040498ce3108d0026003800100060054296861f225a4cbc0028019001e084439083c52132002412d89b1162a1c948854019800a00041a54015911a0004003852d0006187c8968cd9265e001437380150b021ea416482f50fda3e9471783c1136226bc68c8cef08ea1e3c244856b0916005e3c5814901e500562e2800f0022000c00280091362001c10880010a5a187c896932f083e096c58a910b097a06dc36a834c8023001c99780030002240c05d4009800e346400b4007800a0004001800716d200240058fd5042a08241dc807c8013001c5b1884116b64ba400380050002000c5b18b69109e1c745ac884116b61c7c5998b571e3e38a458940078022001c7718003033e0db400a8001002245a400280090e3e1c7483a83db1e3e1c940164015802200048b4800500121c7c38e907509be) (ReplayFast.packedGroup 6 0x2f6c71480088017000c00580190e1e005c0038049006e00040098005004a003c8e386570fb21a1a007c007002e00140008013153a00940e7801f030e08341cb8f8913f21dd4071854d08de00c2005cb9f000100260038b24800300440048001004e2142004c0030029000600c85a1266608c4002800102d2003a000c019266608c415f8005004a04742d0870f001200ac005801d0042233477380010f7e0f7c2a8854b1846109471d400b80321684005890d0043001c010400b80324ccc00280250462001c01a840300160664019400980324ccc1188007000a0024014801d004100a60028019039e08c2013c0070051006600880188013233401280088033001c00c4023800e00149bc9207005a02449288026803b00140128007005a212a00ac0072b69002601782bf03263e240df4007800e005400480111171002600880091d5a00e45f64009802a000c01c8009000e00740b94015800600e4004801104c200ec00a8011000600e400480e5004500ee0088003007600e4a81403b800e00441184039802200e43018153000e00e46b38b7f04620024973847c80730044001803b0072002400388cf007a3c7c130403d8012001c62a83d28077004401c803b000600f40038483075100f600390990e46506a01dc0030072002400380110412233a01cc0110006001cad74001902e000201bc85f000100d689580008067245c000402f9ada0002016c3490001009e17b8000804b0eec000401786ba000200ac3630001001e3338011000e002400b844b248e001c00b844b002a359c0194017802e001c5cf8db8802f001c01280090006005c452822c804b000c00a80070012359c0168b9f1a99005600380150896000ca0d40158012001c001801518aa05c400bcc551a99005600a870f1b564cca00ac84d1b3a120a003c11d002a00940138001108a00240038f670b42005c428400780022114004884d000e213a013c001002a21141b180450e9e18542bb895b10be13e41e583d70a9a1022012c001002a21146b381d10047092c011401580120054012800315123e02012c01500062a24011c84d0e1e10dc2d04015800200540048845017100560008009108a1d3c4d3803517b62fb49ea8c23085600542ce8a5d19de302c736830a802b001400f801507260f7c3ea856d0a1e20641bc80750f0219c40e44015800200141cd91d90ae6001400f87970522089440c83790c761efc338850080130004421866700020094002802707e200e40048845002a41040008005004a0fc401c8022802b2cf400a9138804f00040048025000a211421680270072233a013c00106be0eec201845114d6481a012c001001202dc8208001000a211410f80b7004717a45e340098002001401288450776008c22580092835008e0008005004a00e480a8b9f07e2008a012c11d000200141dd80b7108a0d7c33a800f2836168460593d50e1e2a2416b830914c6299c6ba8a111846364c9fa8bc71ce20702004c00901dd003e00082bf0776344c20288bd0b8d00163338004800f009401740058022001c007800524a900760138ba8800b00044218007001e00a40008843000e003c7b38001001e001400e83b910860824423803380064c8a00ec0011086000c0028bdb003a359c5f685d30fa5007600180052b5d003e0008843001d0056ac18b3c801f003c003801d00020054001800f000a2f6c01b8bed024600ca01bcbdb11723ab200ac005001e22e400194cb000a003c45c869b0006001446780011b3a00e2007c015006e000c0078837002231a2007c0010006001405b8011046a003c3018153002900de0008015000a210c0018037106e0e0482040378002000c421800f000a02dc6b38234802b00440008003002a001400394c917b602dc019c5f3178d00560008843001e0014118801500332c940018e8717b5005600080b71ace211411a400f8002210c002800f0006233a007c001001e00e4001814318d1003e000800f000a210c1c08847002a17c442640158002001400788430702211c1cf400f8002210c00780050462302c7a38b24801f00044218001000a02dc11580f6800b0004003800f000a210c7b340058002210c0008015001e001c0028fc7007221141258d9e800b001439b82bf003223342b780a080330044003800f299200143ec8037000a00cc0018007063a003c00a861b003214ec29782bf0e6e3d5c01e8467030a00ea01ec001006e00140198003000e0c7400780150c36006429d852f057e1cdc7ab8013015a00ec9d980748077000408c811b08920bdc1108706803300dc15f80050e6e006201bc001000a00440078007063a00dc0098737140a00ec23983190b4e217c087841102ad00ee0008a05057e10441318917031e5234032403780020afc0c38f89031e10441a74033800200440078039000e003ca6440318162000200ac00f000e00547e380c90002210c0008007001e00547e380390896000c0a1884c80331f642b4881c802b06a40024013800207c40e1400f8002210c003800f000a00549bb8003005a004a00ac00f000a001c18e8015001a103480c401593220002007c0011086000c0029377001e20dc009400f802a0044002800f26ee120c009cb9f1b3d003e0028315000a003c5cf80191b3d003e39b84df057e0e3a002c005001e004a017c2750656)) (q (ReplayFast.packedGroup 2 0x240008007000620dc00680090032000c5ed80070002002c22588b9008e00147e38da50036302a002c005004a008a005c0090002001c00188370016003600688508017002400c8003000e000441b88b90896439c00e8fc710a1002600880090032211c00080070702000c41b8c688013004400580031762) (ReplayFast.packedGroup 0 0x8823d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457780 : (runProg 6 (evenMask 217) (s2457780,get4 s2457780 0) p2457780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  intro h45 h50 h58 h59 h64 h79 h103 h122 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u103 (R u71 Z303 71) 103)
  have u67 := (R u103 (R u71 Z310 71) 103)
  have u87 := (R u103 (R u71 Z313 71) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457780 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2887,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z952,Z3753,Z952,Z952⟩,⟨Z1559,(R Z4135 u45 45),Z1559,Z1559⟩,Z2255⟩,⟨⟨(R u1 Z376 1),(R (R Z3184 u58 58) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1095 70),Z3904,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1720,(R u103 Z2410 103)⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨Z1343,Z3999,Z1343,Z1343⟩,(R u103 Z1879 103),Z2630⟩,⟨⟨Z749,Z3566,Z749,Z749⟩,⟨Z1451,Z4071,Z1451,Z1451⟩,(R u57 Z2080 57),Z2753⟩⟩,⟨⟨⟨Z35,Z2910,Z35,Z35⟩,⟨Z980,Z3787,Z980,Z980⟩,⟨(R Z1609 u64 64),(R Z4151 u50 50),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2273⟩,⟨⟨Z434,Z3247,Z434,Z434⟩,⟨(R u7 Z1130 7),Z3920,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1749,Z2448⟩,⟨⟨Z580,Z3415,Z580,Z580⟩,⟨Z1377,(R Z4023 u45 45),Z1377,Z1377⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨(R u1 Z795 1),Z3593,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1486,Z4087,Z1486,Z1486⟩,(R u122 Z2160 122),Z2787⟩⟩,⟨⟨⟨Z163,(R u122 (R u121 Z2980 121) 122),Z163,Z163⟩,⟨Z1002,Z3829,Z1002,Z1002⟩,⟨Z1625,Z4167,Z1625,Z1625⟩,Z2342⟩,⟨⟨Z474,Z3304,Z474,Z474⟩,⟨(R (R Z1210 u72 72) u87 87),Z3936,(R (R Z1210 u72 72) u87 87),(R (R Z1210 u72 72) u87 87)⟩,Z1800,Z2484⟩,⟨⟨(R u6 Z644 6),Z3446,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1393,(R Z4039 u45 45),Z1393,Z1393⟩,(R u103 (R u71 Z1991 71) 103),Z2685⟩,⟨⟨Z872,Z3642,Z872,Z872⟩,⟨Z1511,Z4103,Z1511,Z1511⟩,Z2205,Z2807⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3094 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1054 u69 69) u87 87),Z3875,(R (R Z1054 u69 69) u87 87),(R (R Z1054 u69 69) u87 87)⟩,(R u1 Z1650 1),Z2366⟩,⟨⟨(R (R Z522 u67 67) u79 79),Z3320,(R (R Z522 u67 67) u79 79),(R (R Z522 u67 67) u79 79)⟩,⟨Z1272,Z3967,Z1272,Z1272⟩,Z1829,Z2586⟩,⟨⟨(R u70 Z679 70),Z3509,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1414,Z4055,Z1414,Z1414⟩,(R Z2034 u39 39),Z2701⟩,⟨⟨Z907,Z3703,Z907,Z907⟩,⟨Z1535,Z4119,Z1535,Z1535⟩,Z2233,(R u103 Z2846 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2893,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z960,Z3758,Z960,Z960⟩,⟨Z1573,(R Z4139 u45 45),Z1573,Z1573⟩,Z2259⟩,⟨⟨(R u1 Z383 1),(R u122 Z3202 122),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1102 70),Z3908,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,(R u103 Z2416 103)⟩,⟨⟨Z560,Z3378,Z560,Z560⟩,⟨(R Z1347 u59 59),Z4007,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1886,(R Z2643 u113 113)⟩,⟨⟨Z760,Z3572,Z760,Z760⟩,⟨Z1456,Z4075,Z1456,Z1456⟩,Z2124,Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2925 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,Z3793,Z986,Z986⟩,⟨(R Z1613 u64 64),Z4155,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2306⟩,⟨⟨Z443,(R Z3261 u125 125),Z443,Z443⟩,⟨Z1172,Z3924,Z1172,Z1172⟩,(R Z1769 u39 39),(R Z2460 u64 64)⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨Z1381,Z4027,Z1381,Z1381⟩,(R u70 Z1935 70),(R Z2673 u50 50)⟩,⟨⟨(R u1 Z806 1),Z3610,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1491,Z4091,Z1491,Z1491⟩,Z2170,Z2792⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z3052,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1013,Z3833,Z1013,Z1013⟩,Z1629,Z2348⟩,⟨⟨Z481,Z3308,Z481,Z481⟩,⟨(R u57 Z1220 57),Z3943,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1804,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z651 6),Z3471,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1402,Z4043,Z1402,Z1402⟩,(R u103 (R u71 Z1999 71) 103),Z2689⟩,⟨⟨Z882,Z3652,Z882,Z882⟩,⟨Z1517,Z4107,Z1517,Z1517⟩,(R Z2221 u123 123),Z2817⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3106 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1063 6),Z3879,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1658 1),Z2371⟩,⟨⟨Z528,Z3325,Z528,Z528⟩,⟨Z1283,Z3975,Z1283,Z1283⟩,Z1839,Z2595⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1418,Z4059,Z1418,Z1418⟩,(R u103 Z2040 103),Z2719⟩,⟨⟨Z921,Z3712,Z921,Z921⟩,⟨Z1540,(R Z4123 u45 45),Z1540,Z1540⟩,Z2237,Z2860⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z969,Z3762,Z969,Z969⟩,⟨(R (R Z1586 u79 79) u87 87),Z4143,(R (R Z1586 u79 79) u87 87),(R (R Z1586 u79 79) u87 87)⟩,Z2264⟩,⟨⟨(R u65 Z399 65),Z3231,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z3912,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1736,(R u103 Z2425 103)⟩,⟨⟨Z566,Z3385,Z566,Z566⟩,⟨Z1365,Z4015,Z1365,Z1365⟩,Z1895,Z2652⟩,⟨⟨Z778,Z3578,Z778,Z778⟩,⟨(R (R Z1476 u89 89) u125 125),Z4079,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R Z2138 u58 58),(R Z2779 u50 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z991,Z3805,Z991,Z991⟩,⟨Z1617,Z4159,Z1617,Z1617⟩,(R Z2324 u105 105)⟩,⟨⟨Z453,Z3293,Z453,Z453⟩,⟨Z1184,Z3928,Z1184,Z1184⟩,(R u103 Z1777 103),Z2472⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3433,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,⟨Z1385,Z4031,Z1385,Z1385⟩,(R u70 Z1944 70),Z2677⟩,⟨⟨(R u65 Z821 65),Z3615,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1496,(R Z4095 u50 50),Z1496,Z1496⟩,Z2181,Z2797⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3840,Z1022,Z1022⟩,Z1635,Z2357⟩,⟨⟨Z495,Z3312,Z495,Z495⟩,⟨(R u57 Z1229 57),Z3951,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1819,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3488,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1406,Z4047,Z1406,Z1406⟩,(R u103 (R u71 Z2004 71) 103),Z2693⟩,⟨⟨Z894,Z3661,Z894,Z894⟩,⟨Z1523,Z4111,Z1523,Z1523⟩,Z2225,Z2833⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),(R u57 Z3118 57),(R (R u7 (R Z298 u5 5) 7) u39 39),(R (R u7 (R Z298 u5 5) 7) u39 39)⟩,⟨(R u6 Z1071 6),Z3883,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1693,Z2382⟩,⟨⟨Z534,Z3333,Z534,Z534⟩,⟨(R Z1294 u58 58),Z3983,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1847,Z2606⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1423,Z4063,Z1423,Z1423⟩,Z2048,Z2724⟩,⟨⟨Z928,Z3718,Z928,Z928⟩,⟨Z1545,Z4127,Z1545,Z1545⟩,Z2241,Z2866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z3769,Z976,Z976⟩,⟨Z1593,(R Z4147 u50 50),Z1593,Z1593⟩,Z2269⟩,⟨⟨Z424,(R (R Z3236 u59 59) u64 64),Z424,Z424⟩,⟨(R u7 Z1124 7),Z3916,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1744,Z2439⟩,⟨⟨Z576,Z3403,Z576,Z576⟩,⟨(R Z1373 u123 123),Z4019,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1915 6),Z2656⟩,⟨⟨(R (R Z787 u72 72) u79 79),Z3585,(R (R Z787 u72 72) u79 79),(R (R Z787 u72 72) u79 79)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4083 u50 50),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2143 u58 58),Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R u121 Z2976 121) 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z3823,Z998,Z998⟩,⟨Z1621,Z4163,Z1621,Z1621⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z468,Z3297,Z468,Z468⟩,⟨Z1200,Z3932,Z1200,Z1200⟩,(R u103 Z1784 103),Z2479⟩,⟨⟨(R u6 Z635 6),Z3439,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1389,Z4035,Z1389,Z1389⟩,(R u70 Z1950 70),Z2681⟩,⟨⟨Z845,Z3632,Z845,Z845⟩,⟨Z1502,Z4099,Z1502,Z1502⟩,(R Z2193 u59 59),Z2803⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 Z3090 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z3866,Z1039,Z1039⟩,Z1639,Z2361⟩,⟨⟨Z504,Z3316,Z504,Z504⟩,⟨(R u57 Z1235 57),Z3959,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1823,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z673 70),Z3498,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1410,Z4051,Z1410,Z1410⟩,Z2023,Z2697⟩,⟨⟨Z898,Z3689,Z898,Z898⟩,⟨Z1531,Z4115,Z1531,Z1531⟩,Z2229,(R u103 Z2838 103)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3179 u58 58) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z3897,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,Z2401⟩,⟨⟨Z550,Z3341,Z550,Z550⟩,⟨Z1322,Z3991,Z1322,Z1322⟩,Z1851,(R Z2618 u59 59)⟩,⟨⟨Z739,Z3551,Z739,Z739⟩,⟨Z1430,Z4067,Z1430,Z1430⟩,(R u57 Z2067 57),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z947 u67 67) u87 87),Z3724,(R (R Z947 u67 67) u87 87),(R (R Z947 u67 67) u87 87)⟩,⟨Z1550,Z4131,Z1550,Z1550⟩,Z2251,(R Z2881 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2888,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z955,Z3754,Z955,Z955⟩,⟨Z1561,(R Z4136 u45 45),Z1561,Z1561⟩,Z2256⟩,⟨⟨(R u1 Z377 1),(R u122 Z3196 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1097 70),Z3905,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1721,Z2411⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨(R Z1344 u59 59),(R Z4001 u50 50),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u103 Z1880 103),Z2639⟩,⟨⟨Z752,Z3568,Z752,Z752⟩,⟨Z1452,Z4072,Z1452,Z1452⟩,(R Z2086 u45 45),Z2755⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z983,Z3789,Z983,Z983⟩,⟨(R Z1610 u64 64),(R Z4152 u50 50),(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2274⟩,⟨⟨Z437,(R (R Z3258 u123 123) u125 125),Z437,Z437⟩,⟨Z1163,(R Z3921 u45 45),Z1163,Z1163⟩,Z1754,(R Z2456 u64 64)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3417,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1378,Z4024,Z1378,Z1378⟩,(R u6 Z1924 6),Z2667⟩,⟨⟨(R u1 Z798 1),Z3596,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1487,Z4088,Z1487,Z1487⟩,Z2161,Z2788⟩⟩,⟨⟨⟨Z164,(R u122 (R u121 Z2981 121) 122),Z164,Z164⟩,⟨Z1003,Z3830,Z1003,Z1003⟩,Z1626,Z2343⟩,⟨⟨Z477,Z3305,Z477,Z477⟩,⟨(R (R Z1212 u72 72) u87 87),Z3937,(R (R Z1212 u72 72) u87 87),(R (R Z1212 u72 72) u87 87)⟩,Z1801,Z2485⟩,⟨⟨(R u6 Z647 6),Z3452,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1394,Z4040,Z1394,Z1394⟩,(R u103 (R u71 Z1993 71) 103),Z2686⟩,⟨⟨Z873,Z3644,Z873,Z873⟩,⟨Z1512,(R Z4104 u45 45),Z1512,Z1512⟩,(R (R Z2217 u105 105) u123 123),Z2808⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3095,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1056 u69 69) u87 87),Z3876,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,(R u1 Z1653 1),Z2367⟩,⟨⟨(R (R Z525 u67 67) u79 79),Z3321,(R (R Z525 u67 67) u79 79),(R (R Z525 u67 67) u79 79)⟩,⟨Z1274,Z3969,Z1274,Z1274⟩,Z1833,(R u122 Z2587 122)⟩,⟨⟨Z682,Z3510,Z682,Z682⟩,⟨Z1415,(R Z4056 u50 50),Z1415,Z1415⟩,(R Z2035 u39 39),Z2704⟩,⟨⟨Z913,Z3707,Z913,Z913⟩,⟨Z1536,Z4120,Z1536,Z1536⟩,Z2234,(R u103 Z2849 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2896,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,Z3759,Z962,Z962⟩,⟨(R (R Z1581 u79 79) u87 87),(R Z4140 u50 50),(R (R Z1581 u79 79) u87 87),(R (R Z1581 u79 79) u87 87)⟩,Z2260⟩,⟨⟨(R u1 Z386 1),(R Z3208 u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z3909,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1730,(R u103 Z2419 103)⟩,⟨⟨Z561,Z3380,Z561,Z561⟩,⟨(R Z1348 u59 59),Z4009,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u103 Z1889 103),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z761,Z3574,Z761,Z761⟩,⟨Z1457,Z4076,Z1457,Z1457⟩,Z2128,Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2926 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,Z3795,Z987,Z987⟩,⟨Z1614,Z4156,Z1614,Z1614⟩,Z2311⟩,⟨⟨Z448,(R (R Z3263 u123 123) u125 125),Z448,Z448⟩,⟨Z1176,(R Z3925 u50 50),Z1176,Z1176⟩,(R u103 Z1773 103),(R Z2461 u64 64)⟩,⟨⟨Z613,Z3427,Z613,Z613⟩,⟨Z1382,Z4028,Z1382,Z1382⟩,(R u70 Z1938 70),Z2674⟩,⟨⟨(R u1 Z808 1),Z3611,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1492,Z4092,Z1492,Z1492⟩,Z2172,Z2793⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),Z3072,(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨Z1015,Z3835,Z1015,Z1015⟩,Z1632,(R Z2351 u45 45)⟩,⟨⟨Z484,Z3309,Z484,Z484⟩,⟨(R u57 Z1223 57),Z3945,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1805,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z653 6),Z3472,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1403,Z4044,Z1403,Z1403⟩,(R u103 (R u71 Z2000 71) 103),Z2690⟩,⟨⟨Z884,Z3654,Z884,Z884⟩,⟨Z1518,Z4108,Z1518,Z1518⟩,(R (R Z2222 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z3110 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z3880,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨Z530,Z3327,Z530,Z530⟩,⟨(R Z1291 u58 58),Z3977,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1841,Z2597⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1419,Z4060,Z1419,Z1419⟩,(R u103 Z2042 103),Z2721⟩,⟨⟨Z923,Z3713,Z923,Z923⟩,⟨Z1541,Z4124,Z1541,Z1541⟩,Z2238,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2902,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z3763,Z972,Z972⟩,⟨Z1587,Z4144,Z1587,Z1587⟩,Z2266⟩,⟨⟨(R u65 Z405 65),(R (R Z3232 u59 59) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z3913,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1741,Z2435⟩,⟨⟨Z570,Z3386,Z570,Z570⟩,⟨(R (R Z1370 u89 89) u123 123),Z4016,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1905,Z2653⟩,⟨⟨Z781,Z3579,Z781,Z781⟩,⟨(R (R Z1477 u89 89) u125 125),Z4080,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R Z2140 u58 58),Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2973 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z992,Z3806,Z992,Z992⟩,⟨Z1618,Z4160,Z1618,Z1618⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z459,Z3294,Z459,Z459⟩,⟨Z1186,Z3929,Z1186,Z1186⟩,(R u103 Z1778 103),Z2473⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z3434,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,⟨Z1386,Z4032,Z1386,Z1386⟩,(R u70 Z1946 70),Z2678⟩,⟨⟨(R u65 Z824 65),Z3616,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1497,Z4096,Z1497,Z1497⟩,Z2183,Z2800⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3076 u58 58) u59 59) u188 188),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z1025 u5 5),Z3841,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,Z2358⟩,⟨⟨Z496,Z3313,Z496,Z496⟩,⟨(R u57 Z1231 57),Z3953,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1820,(R Z2511 u50 50)⟩,⟨⟨(R u70 Z667 70),Z3489,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1407,Z4048,Z1407,Z1407⟩,(R u103 Z2005 103),Z2694⟩,⟨⟨Z895,Z3663,Z895,Z895⟩,⟨Z1528,Z4112,Z1528,Z1528⟩,Z2226,Z2834⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3123 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1073 6),Z3884,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1694,Z2388⟩,⟨⟨Z539,Z3335,Z539,Z539⟩,⟨(R Z1295 u58 58),Z3985,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1848,Z2607⟩,⟨⟨(R u7 Z703 7),Z3545,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1425,Z4064,Z1425,Z1425⟩,Z2049,Z2726⟩,⟨⟨Z933,Z3719,Z933,Z933⟩,⟨Z1546,Z4128,Z1546,Z1546⟩,Z2242,Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2907,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z3773,Z977,Z977⟩,⟨Z1598,(R Z4148 u50 50),Z1598,Z1598⟩,Z2270⟩,⟨⟨Z427,(R Z3237 u59 59),Z427,Z427⟩,⟨(R u7 Z1126 7),Z3917,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1745,Z2440⟩,⟨⟨Z577,Z3410,Z577,Z577⟩,⟨(R (R Z1374 u89 89) u123 123),Z4020,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1918 6),Z2657⟩,⟨⟨(R (R Z789 u72 72) u79 79),Z3586,(R (R Z789 u72 72) u79 79),(R (R Z789 u72 72) u79 79)⟩,⟨Z1481,Z4084,Z1481,Z1481⟩,Z2154,Z2784⟩⟩,⟨⟨⟨Z141,(R u122 (R u121 Z2977 121) 122),Z141,Z141⟩,⟨Z999,Z3826,Z999,Z999⟩,⟨Z1622,Z4164,Z1622,Z1622⟩,Z2329⟩,⟨⟨Z469,Z3298,Z469,Z469⟩,⟨Z1202,Z3933,Z1202,Z1202⟩,Z1786,Z2480⟩,⟨⟨(R u6 Z638 6),Z3441,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1390,Z4036,Z1390,Z1390⟩,(R u70 Z1951 70),Z2682⟩,⟨⟨Z847,Z3633,Z847,Z847⟩,⟨Z1508,Z4100,Z1508,Z1508⟩,(R Z2194 u59 59),Z2804⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 Z3091 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,Z3868,Z1048,Z1048⟩,Z1640,Z2362⟩,⟨⟨Z510,Z3317,Z510,Z510⟩,⟨Z1237,(R Z3961 u45 45),Z1237,Z1237⟩,Z1824,(R u122 Z2582 122)⟩,⟨⟨(R u70 Z674 70),Z3500,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1411,Z4052,Z1411,Z1411⟩,Z2025,Z2698⟩,⟨⟨Z902,Z3690,Z902,Z902⟩,⟨Z1532,(R Z4116 u50 50),Z1532,Z1532⟩,Z2230,(R u103 Z2840 103)⟩⟩,⟨⟨⟨Z368,(R (R Z3180 u58 58) u64 64),Z368,Z368⟩,⟨(R u70 Z1089 70),Z3899,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1716 u50 50),(R (R Z2404 u39 39) u45 45)⟩,⟨⟨Z551,Z3352,Z551,Z551⟩,⟨Z1327,Z3993,Z1327,Z1327⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨Z743,Z3553,Z743,Z743⟩,⟨Z1433,(R Z4068 u45 45),Z1433,Z1433⟩,(R u57 Z2072 57),(R Z2750 u125 125)⟩,⟨⟨(R (R Z949 u67 67) u87 87),Z3746,(R (R Z949 u67 67) u87 87),(R (R Z949 u67 67) u87 87)⟩,⟨Z1552,(R Z4132 u45 45),Z1552,Z1552⟩,Z2252,(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2890,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z3756,Z956,Z956⟩,⟨Z1564,(R Z4137 u45 45),Z1564,Z1564⟩,Z2257⟩,⟨⟨(R u1 Z379 1),Z3198,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1099 70),Z3906,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1722,(R u103 Z2413 103)⟩,⟨⟨Z558,Z3375,Z558,Z558⟩,⟨(R Z1345 u59 59),Z4003,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u103 Z1881 103),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z755,Z3569,Z755,Z755⟩,⟨Z1453,Z4073,Z1453,Z1453⟩,Z2117,Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2923 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z984,Z3791,Z984,Z984⟩,⟨(R Z1611 u64 64),Z4153,(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2275⟩,⟨⟨Z440,(R (R Z3259 u123 123) u125 125),Z440,Z440⟩,⟨Z1168,(R Z3922 u45 45),Z1168,Z1168⟩,Z1760,(R Z2458 u64 64)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3422,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,⟨Z1379,(R Z4025 u50 50),Z1379,Z1379⟩,(R u6 Z1925 6),(R Z2670 u50 50)⟩,⟨⟨(R u1 Z802 1),Z3602,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1488,Z4089,Z1488,Z1488⟩,(R u122 Z2163 122),Z2790⟩⟩,⟨⟨⟨Z187,(R u122 (R u121 Z2982 121) 122),Z187,Z187⟩,⟨Z1004,Z3831,Z1004,Z1004⟩,Z1627,Z2345⟩,⟨⟨Z478,Z3306,Z478,Z478⟩,⟨(R (R Z1213 u72 72) u87 87),Z3938,(R (R Z1213 u72 72) u87 87),(R (R Z1213 u72 72) u87 87)⟩,Z1802,Z2486⟩,⟨⟨(R u6 Z648 6),Z3469,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1395,(R Z4041 u50 50),Z1395,Z1395⟩,(R u103 (R u71 Z1994 71) 103),Z2687⟩,⟨⟨Z875,Z3645,Z875,Z875⟩,⟨Z1513,Z4105,Z1513,Z1513⟩,(R (R Z2219 u105 105) u123 123),Z2811⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),Z3096,(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,⟨Z1057,Z3877,Z1057,Z1057⟩,(R u1 Z1655 1),Z2368⟩,⟨⟨(R (R Z526 u67 67) u79 79),Z3323,(R (R Z526 u67 67) u79 79),(R (R Z526 u67 67) u79 79)⟩,⟨Z1280,Z3971,Z1280,Z1280⟩,Z1837,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z688 7),Z3512,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1416,Z4057,Z1416,Z1416⟩,(R u103 Z2038 103),Z2707⟩,⟨⟨Z916,Z3708,Z916,Z916⟩,⟨Z1537,Z4121,Z1537,Z1537⟩,Z2235,(R Z2854 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2899,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z964,Z3760,Z964,Z964⟩,⟨(R (R Z1584 u79 79) u87 87),Z4141,(R (R Z1584 u79 79) u87 87),(R (R Z1584 u79 79) u87 87)⟩,Z2261⟩,⟨⟨Z391,Z3211,Z391,Z391⟩,⟨Z1105,Z3910,Z1105,Z1105⟩,Z1731,Z2420⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,⟨Z1353,Z4011,Z1353,Z1353⟩,(R u103 Z1890 103),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z763,Z3575,Z763,Z763⟩,⟨Z1462,Z4077,Z1462,Z1462⟩,Z2130,Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2927 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z988,Z3801,Z988,Z988⟩,⟨Z1615,Z4157,Z1615,Z1615⟩,Z2317⟩,⟨⟨Z450,Z3291,Z450,Z450⟩,⟨Z1178,(R Z3926 u50 50),Z1178,Z1178⟩,Z1774,Z2467⟩,⟨⟨Z616,Z3428,Z616,Z616⟩,⟨Z1383,Z4029,Z1383,Z1383⟩,(R u70 Z1940 70),Z2675⟩,⟨⟨(R u1 Z811 1),Z3613,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1493,(R Z4093 u45 45),Z1493,Z1493⟩,Z2175,Z2794⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1017,Z3837,Z1017,Z1017⟩,Z1633,(R Z2353 u45 45)⟩,⟨⟨Z490,Z3310,Z490,Z490⟩,⟨(R u57 Z1225 57),Z3947,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1807,(R u57 Z2503 57)⟩,⟨⟨Z656,Z3477,Z656,Z656⟩,⟨Z1404,Z4045,Z1404,Z1404⟩,(R u103 (R u71 Z2002 71) 103),Z2691⟩,⟨⟨Z886,Z3656,Z886,Z886⟩,⟨Z1519,Z4109,Z1519,Z1519⟩,Z2223,Z2821⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u57 Z3112 57),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1067 6),Z3881,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1673 65),Z2380⟩,⟨⟨Z531,Z3328,Z531,Z531⟩,⟨(R Z1292 u58 58),Z3979,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1842,Z2600⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1420,Z4061,Z1420,Z1420⟩,(R u103 Z2043 103),Z2722⟩,⟨⟨Z924,Z3715,Z924,Z924⟩,⟨Z1543,(R Z4125 u50 50),Z1543,Z1543⟩,Z2239,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2903,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z3765,Z973,Z973⟩,⟨Z1588,Z4145,Z1588,Z1588⟩,Z2267⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3233 u59 59) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1120 7),Z3914,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1742,Z2436⟩,⟨⟨Z574,Z3388,Z574,Z574⟩,⟨(R (R Z1371 u89 89) u123 123),Z4017,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1912 6),Z2654⟩,⟨⟨Z784,Z3582,Z784,Z784⟩,⟨(R Z1478 u125 125),(R Z4081 u45 45),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2141 u58 58),Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 (R u121 Z2974 121) 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z995,Z3816,Z995,Z995⟩,⟨Z1619,Z4161,Z1619,Z1619⟩,(R Z2326 u125 125)⟩,⟨⟨Z460,Z3295,Z460,Z460⟩,⟨Z1187,Z3930,Z1187,Z1187⟩,Z1780,Z2474⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z3436,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,⟨Z1387,Z4033,Z1387,Z1387⟩,(R u70 Z1947 70),Z2679⟩,⟨⟨(R u65 Z830 65),Z3619,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1499,Z4097,Z1499,Z1499⟩,Z2188,Z2801⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1027 u5 5),Z3854,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,Z2359⟩,⟨⟨Z500,Z3314,Z500,Z500⟩,⟨(R u57 Z1232 57),Z3955,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1821,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z668 70),Z3491,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1408,Z4049,Z1408,Z1408⟩,Z2011,Z2695⟩,⟨⟨Z896,Z3670,Z896,Z896⟩,⟨Z1529,Z4113,Z1529,Z1529⟩,Z2227,(R u103 Z2835 103)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3158,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z3885,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1695,Z2389⟩,⟨⟨Z540,Z3337,Z540,Z540⟩,⟨Z1312,Z3987,Z1312,Z1312⟩,Z1849,(R Z2615 u59 59)⟩,⟨⟨(R u7 Z704 7),Z3546,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1427,Z4065,Z1427,Z1427⟩,Z2051,Z2736⟩,⟨⟨Z939,Z3721,Z939,Z939⟩,⟨Z1547,Z4129,Z1547,Z1547⟩,Z2243,Z2872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2908,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z978,Z3784,Z978,Z978⟩,⟨Z1599,(R Z4149 u50 50),Z1599,Z1599⟩,Z2271⟩,⟨⟨Z431,Z3245,Z431,Z431⟩,⟨(R u7 Z1127 7),Z3918,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2442⟩,⟨⟨Z578,Z3412,Z578,Z578⟩,⟨Z1375,Z4021,Z1375,Z1375⟩,(R u6 Z1920 6),Z2664⟩,⟨⟨(R (R Z790 u72 72) u79 79),Z3589,(R (R Z790 u72 72) u79 79),(R (R Z790 u72 72) u79 79)⟩,⟨Z1482,Z4085,Z1482,Z1482⟩,(R u122 Z2155 122),Z2785⟩⟩,⟨⟨⟨Z161,(R u122 (R u121 Z2978 121) 122),Z161,Z161⟩,⟨Z1000,Z3827,Z1000,Z1000⟩,⟨Z1623,Z4165,Z1623,Z1623⟩,Z2340⟩,⟨⟨Z472,Z3299,Z472,Z472⟩,⟨Z1204,Z3934,Z1204,Z1204⟩,(R u103 Z1789 103),Z2482⟩,⟨⟨(R u6 Z641 6),Z3443,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1391,Z4037,Z1391,Z1391⟩,Z1952,Z2683⟩,⟨⟨Z856,Z3635,Z856,Z856⟩,⟨Z1509,Z4101,Z1509,Z1509⟩,(R Z2195 u59 59),Z2805⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3092 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1051 u69 69) u87 87),Z3873,(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨Z516,Z3318,Z516,Z516⟩,⟨Z1269,Z3963,Z1269,Z1269⟩,Z1825,(R u122 Z2584 122)⟩,⟨⟨(R u70 Z676 70),Z3501,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1412,Z4053,Z1412,Z1412⟩,Z2028,Z2699⟩,⟨⟨Z903,Z3696,Z903,Z903⟩,⟨Z1533,Z4117,Z1533,Z1533⟩,Z2231,Z2843⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3181 u58 58) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z3901,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1717 u50 50),(R (R Z2406 u39 39) u45 45)⟩,⟨⟨Z552,Z3353,Z552,Z552⟩,⟨Z1328,Z3995,Z1328,Z1328⟩,Z1858,(R Z2620 u59 59)⟩,⟨⟨Z745,Z3563,Z745,Z745⟩,⟨Z1439,Z4069,Z1439,Z1439⟩,(R u57 Z2074 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R (R Z950 u67 67) u87 87),Z3749,(R (R Z950 u67 67) u87 87),(R (R Z950 u67 67) u87 87)⟩,⟨Z1553,(R (R Z4133 u45 45) u50 50),Z1553,Z1553⟩,Z2253,(R Z2884 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2892,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z958,Z3757,Z958,Z958⟩,⟨Z1567,(R Z4138 u45 45),Z1567,Z1567⟩,Z2258⟩,⟨⟨(R u1 Z382 1),(R u122 Z3201 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1100 70),Z3907,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,Z2414⟩,⟨⟨Z559,Z3376,Z559,Z559⟩,⟨(R Z1346 u59 59),Z4005,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z758,Z3570,Z758,Z758⟩,⟨Z1454,Z4074,Z1454,Z1454⟩,Z2121,Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2924 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z985,Z3792,Z985,Z985⟩,⟨(R Z1612 u64 64),Z4154,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2304⟩,⟨⟨Z442,(R (R Z3260 u123 123) u125 125),Z442,Z442⟩,⟨Z1170,Z3923,Z1170,Z1170⟩,(R Z1768 u39 39),(R Z2459 u64 64)⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3424,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,⟨Z1380,Z4026,Z1380,Z1380⟩,Z1926,(R Z2671 u50 50)⟩,⟨⟨(R u1 Z804 1),Z3606,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1490,Z4090,Z1490,Z1490⟩,(R Z2165 u105 105),Z2791⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R u122 Z2998 122),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨Z1009,Z3832,Z1009,Z1009⟩,Z1628,Z2346⟩,⟨⟨Z480,Z3307,Z480,Z480⟩,⟨(R (R Z1214 u72 72) u87 87),Z3939,(R (R Z1214 u72 72) u87 87),(R (R Z1214 u72 72) u87 87)⟩,Z1803,Z2487⟩,⟨⟨(R u6 Z650 6),Z3470,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1400,Z4042,Z1400,Z1400⟩,(R u103 (R u71 Z1997 71) 103),Z2688⟩,⟨⟨Z876,Z3651,Z876,Z876⟩,⟨Z1516,(R Z4106 u50 50),Z1516,Z1516⟩,(R (R Z2220 u105 105) u123 123),Z2815⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3103 u123 123),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1060 6),Z3878,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1656 1),Z2369⟩,⟨⟨Z527,Z3324,Z527,Z527⟩,⟨Z1281,Z3973,Z1281,Z1281⟩,Z1838,Z2594⟩,⟨⟨(R u7 Z691 7),Z3515,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1417,Z4058,Z1417,Z1417⟩,(R u103 Z2039 103),Z2713⟩,⟨⟨Z919,Z3710,Z919,Z919⟩,⟨Z1538,Z4122,Z1538,Z1538⟩,Z2236,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2900,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z966,Z3761,Z966,Z966⟩,⟨(R (R Z1585 u79 79) u87 87),Z4142,(R (R Z1585 u79 79) u87 87),(R (R Z1585 u79 79) u87 87)⟩,Z2262⟩,⟨⟨(R u65 Z396 65),Z3227,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z3911,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1733,(R u103 Z2422 103)⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,⟨Z1354,Z4013,Z1354,Z1354⟩,(R u103 Z1892 103),Z2647⟩,⟨⟨Z777,Z3577,Z777,Z777⟩,⟨Z1468,Z4078,Z1468,Z1468⟩,Z2135,(R Z2776 u50 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z989,Z3803,Z989,Z989⟩,⟨Z1616,Z4158,Z1616,Z1616⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z451,Z3292,Z451,Z451⟩,⟨Z1181,Z3927,Z1181,Z1181⟩,Z1775,Z2471⟩,⟨⟨Z625,Z3432,Z625,Z625⟩,⟨Z1384,Z4030,Z1384,Z1384⟩,(R u70 Z1941 70),Z2676⟩,⟨⟨Z814,Z3614,Z814,Z814⟩,⟨Z1494,Z4094,Z1494,Z1494⟩,Z2177,Z2796⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3839,Z1019,Z1019⟩,Z1634,Z2356⟩,⟨⟨Z493,Z3311,Z493,Z493⟩,⟨(R u57 Z1226 57),Z3949,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1816,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3485,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1405,Z4046,Z1405,Z1405⟩,(R u103 (R u71 Z2003 71) 103),Z2692⟩,⟨⟨Z892,Z3658,Z892,Z892⟩,⟨Z1522,Z4110,Z1522,Z1522⟩,Z2224,Z2824⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z3116 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1069 6),Z3882,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),Z2381⟩,⟨⟨Z533,Z3331,Z533,Z533⟩,⟨(R Z1293 u58 58),Z3981,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1846,Z2601⟩,⟨⟨(R u7 Z700 7),Z3522,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1421,Z4062,Z1421,Z1421⟩,(R u103 Z2045 103),Z2723⟩,⟨⟨Z926,Z3716,Z926,Z926⟩,⟨Z1544,Z4126,Z1544,Z1544⟩,Z2240,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2904,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z3767,Z974,Z974⟩,⟨Z1592,Z4146,Z1592,Z1592⟩,Z2268⟩,⟨⟨Z421,(R (R Z3234 u59 59) u64 64),Z421,Z421⟩,⟨(R u7 Z1122 7),Z3915,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1743,Z2437⟩,⟨⟨Z575,Z3390,Z575,Z575⟩,⟨(R (R Z1372 u89 89) u123 123),Z4018,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1914 6),Z2655⟩,⟨⟨(R (R Z786 u72 72) u79 79),Z3583,(R (R Z786 u72 72) u79 79),(R (R Z786 u72 72) u79 79)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4082,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2142 u58 58),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 (R u121 Z2975 121) 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z996,Z3817,Z996,Z996⟩,⟨Z1620,Z4162,Z1620,Z1620⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z463,Z3296,Z463,Z463⟩,⟨Z1189,Z3931,Z1189,Z1189⟩,(R u103 Z1783 103),Z2477⟩,⟨⟨Z633,Z3437,Z633,Z633⟩,⟨Z1388,Z4034,Z1388,Z1388⟩,(R u70 Z1949 70),Z2680⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3620,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1500,Z4098,Z1500,Z1500⟩,(R Z2191 u59 59),Z2802⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u122 Z3089 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1035,Z3861,Z1035,Z1035⟩,Z1638,Z2360⟩,⟨⟨Z503,Z3315,Z503,Z503⟩,⟨(R u57 Z1234 57),Z3957,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1822,Z2579⟩,⟨⟨(R u70 Z670 70),Z3495,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1409,Z4050,Z1409,Z1409⟩,Z2022,Z2696⟩,⟨⟨Z897,Z3675,Z897,Z897⟩,⟨Z1530,(R Z4114 u45 45),Z1530,Z1530⟩,Z2228,Z2837⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3178,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z3886,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,Z2392⟩,⟨⟨Z549,Z3339,Z549,Z549⟩,⟨(R Z1316 u89 89),Z3989,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1850,(R Z2616 u59 59)⟩,⟨⟨(R u7 Z706 7),Z3550,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4066,Z1428,Z1428⟩,Z2054,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z945 u67 67) u87 87),Z3722,(R (R Z945 u67 67) u87 87),(R (R Z945 u67 67) u87 87)⟩,⟨Z1549,Z4130,Z1549,Z1549⟩,Z2250,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2909,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z979,Z3786,Z979,Z979⟩,⟨Z1601,(R Z4150 u50 50),Z1601,Z1601⟩,Z2272⟩,⟨⟨Z433,Z3246,Z433,Z433⟩,⟨(R u7 Z1129 7),Z3919,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1748,Z2446⟩,⟨⟨Z579,Z3413,Z579,Z579⟩,⟨Z1376,Z4022,Z1376,Z1376⟩,(R u6 Z1921 6),Z2665⟩,⟨⟨Z792,Z3591,Z792,Z792⟩,⟨Z1485,Z4086,Z1485,Z1485⟩,(R u122 Z2157 122),Z2786⟩⟩,⟨⟨⟨Z162,(R u122 (R u121 Z2979 121) 122),Z162,Z162⟩,⟨Z1001,Z3828,Z1001,Z1001⟩,⟨Z1624,Z4166,Z1624,Z1624⟩,Z2341⟩,⟨⟨Z473,Z3300,Z473,Z473⟩,⟨Z1207,Z3935,Z1207,Z1207⟩,Z1799,Z2483⟩,⟨⟨(R u6 Z642 6),Z3445,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1392,Z4038,Z1392,Z1392⟩,(R u103 (R u71 Z1988 71) 103),Z2684⟩,⟨⟨(R Z868 u50 50),Z3641,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1510,Z4102,Z1510,Z1510⟩,(R Z2196 u59 59),Z2806⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3093 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1053 u69 69) u87 87),Z3874,(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨(R (R Z521 u67 67) u79 79),Z3319,(R (R Z521 u67 67) u79 79),(R (R Z521 u67 67) u79 79)⟩,⟨Z1270,(R Z3965 u50 50),Z1270,Z1270⟩,Z1828,(R u122 Z2585 122)⟩,⟨⟨(R u70 Z677 70),Z3505,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1413,(R Z4054 u45 45),Z1413,Z1413⟩,(R Z2033 u39 39),Z2700⟩,⟨⟨Z905,Z3701,Z905,Z905⟩,⟨Z1534,Z4118,Z1534,Z1534⟩,Z2232,(R u103 Z2844 103)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3183 u58 58),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z3903,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1718 u50 50),Z2409⟩,⟨⟨Z553,Z3359,Z553,Z553⟩,⟨Z1330,(R Z3997 u45 45),Z1330,Z1330⟩,(R (R (R Z1874 u5 5) u39 39) u45 45),Z2627⟩,⟨⟨Z746,Z3564,Z746,Z746⟩,⟨Z1450,(R Z4070 u50 50),Z1450,Z1450⟩,(R u57 Z2078 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z951,Z3752,Z951,Z951⟩,⟨Z1555,(R Z4134 u45 45),Z1555,Z1555⟩,Z2254,(R Z2885 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457780 ok2457780)
