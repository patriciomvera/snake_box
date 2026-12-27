import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1957999) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 3539285) (lf 2886000675) (lf 2886000675)) (node (lf 94905178124558541550665754) (lf 138552827412566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8265082710607389065360)) (node (node (lf 647185) (lf 136904768684216) (lf 647185) (lf 647185)) (node (lf 128104984289417) (lf 3506557) (lf 128104984289417) (lf 128104984289417)) (lf 69823216705591) (lf 1794139)) (node (node (lf 100615582834835) (lf 3227907) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 14362001415) (lf 16040452267) (lf 16040452267)) (lf 5167947843) (lf 123710025195727)) (node (node (lf 981871590655615122) (lf 3195179) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642742935) (lf 109962437656616) (lf 105015642742935) (lf 105015642742935)) (lf 120410416439491) (lf 8121098345))) (node (node (node (lf 873787397950718084) (lf 132507192090799) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3557138469) (lf 3440993) (lf 3557138469) (lf 3557138469)) (node (lf 35738222026781) (lf 139653681234026) (lf 35738222026781) (lf 35738222026781)) (lf 1540282755513507910)) (node (node (lf 139273) (lf 8389501021) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 1187973) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866551) (lf 120960977551514)) (node (node (lf 48932092846103) (lf 3195149) (lf 48932092846103) (lf 48932092846103)) (node (lf 132504104607919) (lf 10200743953) (lf 132504104607919) (lf 132504104607919)) (lf 5839069255) (lf 9371954918371161129118)) (node (node (lf 14832378013) (lf 3359031) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 128654940913716) (lf 66524279136281) (lf 66524279136281)) (lf 14027432139) (lf 132506789159081))) (node (node (node (lf 1237127) (lf 111225344864161882050265136) (lf 1237127) (lf 1237127)) (node (lf 3691307043) (lf 3391851) (lf 3691307043) (lf 3691307043)) (lf 95509714830349899516968988) (lf 8120901719)) (node (node (lf 10403094675) (lf 140203773386943) (lf 10403094675) (lf 10403094675)) (node (lf 4094042157) (lf 14362386518) (lf 4094042157) (lf 4094042157)) (lf 35738221944865) (lf 123709890977997)) (node (node (lf 101715631349909) (lf 3162391) (lf 101715631349909) (lf 101715631349909)) (node (lf 3959840787) (lf 14630469649) (lf 3959840787) (lf 3959840787)) (lf 99135164195684672269221896) (lf 123709890961617)) (node (node (lf 10805829783) (lf 3277119) (lf 10805829783) (lf 10805829783)) (node (lf 106115288719513) (lf 105565599039546) (lf 106115288719513) (lf 106115288719513)) (lf 6375989323) (lf 130307900137643))) (node (node (node (lf 368645) (lf 1085497268139327664) (lf 368645) (lf 368645)) (node (lf 31338833174537) (lf 3539315) (lf 31338833174537) (lf 31338833174537)) (lf 139100905971869) (lf 66526963769369)) (node (node (lf 702645114753925252) (lf 8389599345) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8707709976289488486564) (lf 1105937) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 869299194305118368) (lf 53332690034719)) (node (node (lf 50029725442067) (lf 3211553) (lf 50029725442067) (lf 50029725442067)) (node (lf 103915996881045) (lf 100065759117336) (lf 103915996881045) (lf 103915996881045)) (lf 8560262138234951729288) (lf 195720049623076)) (node (node (lf 123705863954589) (lf 3162443) (lf 123705863954589) (lf 123705863954589)) (node (lf 9150449853405433594024) (lf 136352327729216) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 1712209) (lf 7584194605)))) (node (node (node (node (lf 548883) (lf 8523751535) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3473751) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559979) (lf 131956025983066) (lf 105016045559979) (lf 105016045559979)) (lf 6241853461)) (node (node (lf 9961593105864873607174) (lf 8389615675) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 3441023) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96114251527134608856825886) (lf 12765696389844770185242)) (node (node (lf 118209782161559) (lf 3326211) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 15033171975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 598085) (lf 140202833862871)) (node (node (lf 4093878299) (lf 3457325) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552431766) (lf 128654135607336) (lf 855785096552431766) (lf 855785096552431766)) (lf 981897982156300482) (lf 8121032745))) (node (node (node (lf 303109) (lf 140203773485231) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 3391845) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755446259734)) (node (node (lf 1187977) (lf 16980484317) (lf 1187977) (lf 1187977)) (node (lf 129204361715875) (lf 11275378728) (lf 129204361715875) (lf 129204361715875)) (lf 140200551833759) (lf 68725987057755)) (node (node (lf 84628054252196339615170568) (lf 3326221) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132504104607913) (lf 12080021521) (lf 132504104607913) (lf 132504104607913)) (lf 98530627489893313900199942) (lf 6510338141)) (node (node (lf 8117414157133615939732) (lf 3506487) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 139650057355316) (lf 31339638497305) (lf 31339638497305)) (lf 14027432133) (lf 131957033337000))) (node (node (node (lf 40134926082057) (lf 132507192074449) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 3178861) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472891) (lf 53332287348761)) (node (node (lf 29138736029715) (lf 140203706269886) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 15033475168) (lf 7315365933) (lf 7315365933)) (lf 106115691421881) (lf 139103053766813)) (node (node (lf 101715631349897) (lf 3375385) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638579221) (lf 15704342545) (lf 31339638579221) (lf 31339638579221)) (lf 128106595147973) (lf 1013431976714764496)) (node (node (lf 12819095707) (lf 3440961) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297241) (lf 123157785346106) (lf 136901614297241) (lf 136901614297241)) (lf 100949364644900102929465414) (lf 1071986469458493610))) (node (node (node (lf 1286289) (lf 2039989) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582280) (lf 3424633) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1564735) (lf 123709622509721)) (node (node (lf 30238247673875) (lf 8389533761) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 11274616839) (lf 7449485359) (lf 7449485359)) (lf 1597507) (lf 69825498701903)) (node (node (lf 50031738707987) (lf 3178789) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772796951) (lf 117657945423896) (lf 31339772796951) (lf 31339772796951)) (lf 58829979623499) (lf 7047012391)) (node (node (lf 106113677893785) (lf 3293515) (lf 106113677893785) (lf 106113677893785)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 139104396091627)))) (node (node (node (node (lf 1335429) (lf 7449960527) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3391835) (lf 1351717) (lf 1351717)) (node (lf 104466222637226) (lf 128657893703776) (lf 104466222637226) (lf 104466222637226)) (lf 186923151458324)) (node (node (lf 1302663) (lf 8255266907) (lf 1302663) (lf 1302663)) (node (lf 58827026571307) (lf 3277185) (lf 58827026571307) (lf 58827026571307)) (lf 140200686117051) (lf 122610379350219)) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91880723694654925561987088) (lf 16107044871) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 109964384813188) (lf 122610245099727)) (node (node (lf 6241624093) (lf 3195187) (lf 6241624093) (lf 6241624093)) (node (lf 31339772813353) (lf 139649252048936) (lf 31339772813353) (lf 31339772813353)) (lf 5436448843) (lf 7584161833))) (node (node (node (lf 1351813) (lf 9372026984762365821102) (lf 1351813) (lf 1351813)) (node (lf 810742502202318980) (lf 3539301) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738221977629) (lf 122060287959238)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 1053937981860438178) (lf 12214902838) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371806279240076607646) (lf 6241869853)) (node (node (lf 84122774184073) (lf 3260687) (lf 84122774184073) (lf 84122774184073)) (node (lf 3691421747) (lf 12482723857) (lf 3691421747) (lf 3691421747)) (lf 118211393151171) (lf 6510321745)) (node (node (lf 2080595991) (lf 3440955) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 117659958689846) (lf 66524816023593) (lf 66524816023593)) (lf 15906480325) (lf 61030211084331))) (node (node (node (lf 110512261243017) (lf 132507057856689) (lf 110512261243017) (lf 110512261243017)) (node (lf 819747502366670982) (lf 3441009) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100906021037) (lf 6510288969)) (node (node (lf 29139004497941) (lf 8523849825) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 16107217008) (lf 12684992683) (lf 12684992683)) (lf 106115691389089) (lf 1008927827197264028)) (node (node (lf 7969714099905612644488) (lf 3522841) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638464533) (lf 16643981329) (lf 31339638464533) (lf 31339638464533)) (lf 128106595147913) (lf 1013431976446263456)) (node (node (lf 14966841503) (lf 3211591) (lf 14966841503) (lf 14966841503)) (node (lf 101716973658265) (lf 138550948364346) (lf 101716973658265) (lf 101716973658265)) (lf 16040730831) (lf 7584194667))) (node (node (node (lf 1417349) (lf 8121032793) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 3539321) (lf 101716705222823) (lf 101716705222823)) (lf 69823350956091) (lf 136904298930377)) (node (node (lf 47832447000599) (lf 8120967233) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 12214255623) (lf 7449468967) (lf 7449468967)) (lf 1450199766641705027) (lf 52232909938719)) (node (node (lf 120407194837147) (lf 3227943) (lf 120407194837147) (lf 120407194837147)) (node (lf 30239992635415) (lf 131951596797976) (lf 30239992635415) (lf 30239992635415)) (lf 12175328513094859710530) (lf 196819561267238)) (node (node (lf 7084274890716363292816) (lf 3211601) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064487963) (lf 136352864600136) (lf 33539064487963) (lf 33539064487963)) (lf 132505178595533) (lf 139104127639725)))) (node (node (node (node (lf 1597575) (lf 8523735119) (lf 1597575) (lf 1597575)) (node (lf 3557072931) (lf 3342685) (lf 3557072931) (lf 3557072931)) (node (lf 104466155389082) (lf 139653010145376) (lf 104466155389082) (lf 104466155389082)) (lf 1761367)) (node (node (lf 1695903) (lf 8389615725) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 1106053) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200686117039) (lf 122060556427466)) (node (node (lf 13745439023113) (lf 3178761) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783085) (lf 16912449543) (lf 106114751783085) (lf 106114751783085)) (lf 47833655337027) (lf 140202699612319)) (node (node (lf 12684861595) (lf 3424565) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 109963242962996) (lf 35737953558553) (lf 35737953558553)) (lf 6241787981) (lf 66528037642281))) (node (node (node (lf 188423) (lf 62129856946257) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 3457383) (lf 3154452519) (lf 3154452519)) (lf 68723570810925) (lf 122060220711062)) (node (node (lf 1812127763) (lf 8523735103) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 12885991488) (lf 3020251173) (lf 3020251173)) (lf 4362592313) (lf 6510321693)) (node (node (lf 119307817394327) (lf 3522835) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959873587) (lf 13422362641) (lf 3959873587) (lf 3959873587)) (lf 1646665) (lf 123710025212113)) (node (node (lf 6375596055) (lf 3244349) (lf 6375596055) (lf 6375596055)) (node (lf 101717107974313) (lf 131953610063926) (lf 101717107974313) (lf 101717107974313)) (lf 5436465227) (lf 13355992207901063725098))) (node (node (node (lf 237585) (lf 1085498367919587504) (lf 237585) (lf 237585)) (node (lf 31338833174565) (lf 3391859) (lf 31338833174565) (lf 31338833174565)) (lf 139101174472885) (lf 5973286937)) (node (node (lf 83417800140907063963435012) (lf 8523817025) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906250925) (lf 16912523388) (lf 15906250925) (lf 15906250925)) (lf 106115557105825) (lf 1826911)) (node (node (lf 7969822190145161560200) (lf 3277083) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782356) (lf 17046683665) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 128107668971721) (lf 7046996005)) (node (node (lf 35736342732825) (lf 3408201) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184553) (lf 119859653066816) (lf 136902151184553) (lf 136902151184553)) (lf 14966972615) (lf 7315742765))) (node (node (node (lf 1679533) (lf 16712016089) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 3391869) (lf 128104984289445) (lf 128104984289445)) (lf 69823350956079) (lf 1008925627905540248)) (node (node (lf 47832447049751) (lf 3162371) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819243183) (lf 12885426183) (lf 12819243183) (lf 12819243183)) (lf 111063963566275) (lf 69825364418591)) (node (node (lf 102815008776339) (lf 3408169) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437233557518980268054) (lf 98967321215016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129206509478091) (lf 925801)) (node (node (lf 1335331) (lf 3391829) (lf 1335331) (lf 1335331)) (node (lf 34638576050203) (lf 123159664394326) (lf 34638576050203) (lf 34638576050203)) (lf 123709085556937) (lf 1135039063399415980))))) (node (node (node (node (node (lf 286725) (lf 7584211051) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 3359063) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124558541550600218) (lf 139652339056726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 8855378520966094717072)) (node (node (lf 253959) (lf 8523849851) (lf 253959) (lf 253959)) (node (lf 6789194545579406164104) (lf 3359103) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705583) (lf 52233044189259)) (node (node (lf 118207768879251) (lf 3252619) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 14362402902) (lf 12819226791) (lf 12819226791)) (lf 565315) (lf 140202833862875)) (node (node (lf 981886983818403986) (lf 3244331) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465954168998) (lf 117659019165736) (lf 104465954168998) (lf 104465954168998)) (lf 129206509461699) (lf 7584161865))) (node (node (node (lf 1089541) (lf 140203907735759) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3490145) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311931) (lf 136355548954736) (lf 68723839311931) (lf 68723839311931)) (lf 1540282755513507862)) (node (node (lf 270353) (lf 8389500989) (lf 270353) (lf 270353)) (node (lf 129204227498147) (lf 10200743941) (lf 129204227498147) (lf 129204227498147)) (lf 140200551866543) (lf 122060489179290)) (node (node (lf 84626873552489231146975240) (lf 3244301) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751766697) (lf 10201735192) (lf 106114751766697) (lf 106114751766697)) (lf 5302181955) (lf 9371954918370892693662)) (node (node (lf 12684861589) (lf 3408183) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542185) (lf 131953475846196) (lf 35737953542185) (lf 35737953542185)) (lf 13758980293) (lf 136904835670185))) (node (node (node (lf 1368199) (lf 132507192107241) (lf 1368199) (lf 1368199)) (node (lf 3691372583) (lf 3441003) (lf 3691372583) (lf 3691372583)) (lf 106115557187765) (lf 5973401625)) (node (node (lf 10403111059) (lf 17114710238) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 14630469637) (lf 7315267629) (lf 7315267629)) (lf 4362575905) (lf 139103322218715)) (node (node (lf 119307817394325) (lf 3211543) (lf 119307817394325) (lf 119307817394325)) (node (lf 92484965266054652776169490) (lf 14630920282) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 99135754527523827993837576) (lf 123709890961569)) (node (node (lf 12819112095) (lf 3350935) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 6375989319) (lf 131407411765419))) (node (node (node (lf 630789) (lf 1007667) (lf 630789) (lf 630789)) (node (lf 31338833158153) (lf 3252619) (lf 31338833158153) (lf 31338833158153)) (lf 7084401006900703232156) (lf 66526426767385)) (node (node (lf 810733704834072708) (lf 8389599329) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1433647) (lf 1187975) (lf 1433647) (lf 1433647)) (lf 869299194305052832) (lf 53332690001999)) (node (node (lf 50031738724379) (lf 3359011) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058197) (lf 102264782405656) (lf 12685058197) (lf 12685058197)) (lf 8560262142083443769480) (lf 195720318058532)) (node (node (lf 106113677910169) (lf 3195211) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405433594008) (lf 138551351017536) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 62128917192783) (lf 8389501005)))) (node (node (node (node (lf 548899) (lf 7584211023) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3490135) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559963) (lf 136354072559706) (lf 105016045559963) (lf 105016045559963)) (lf 5973254165)) (node (node (lf 1302673) (lf 8523833451) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 3473791) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691405495) (lf 104576584825608357357895706)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 15033491552) (lf 1450033) (lf 1450033)) (lf 630853) (lf 123710025162911)) (node (node (lf 6241394717) (lf 3178801) (lf 6241394717) (lf 6241394717)) (node (lf 104465886920854) (lf 131952670539816) (lf 104465886920854) (lf 104465886920854)) (lf 1053955576194228418) (lf 7047028777))) (node (node (node (lf 565253) (lf 1144046262788374734) (lf 565253) (lf 565253)) (node (lf 774711505958748292) (lf 3424613) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 68723570860077) (lf 139654620758136) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881943)) (node (node (lf 1319057) (lf 16980484285) (lf 1319057) (lf 1319057)) (node (lf 129205167055019) (lf 12080021509) (lf 129205167055019) (lf 129205167055019)) (lf 7084410014100092207262) (lf 53332555816989)) (node (node (lf 84628054252200188107210760) (lf 3162383) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7084346957107568115856) (lf 12080783412) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113812943986883) (lf 6510338137)) (node (node (lf 1302559) (lf 3522871) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 102266795671606) (lf 66524279119913) (lf 66524279119913)) (lf 14832771277) (lf 136355079848104))) (node (node (node (lf 79790579942186610048679940) (lf 132507192074417) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 3309933) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665325) (lf 66526426882121)) (node (node (lf 1677893651) (lf 140203706269886) (lf 1677893651) (lf 1677893651)) (node (lf 90673421238059478307651620) (lf 15704342533) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115691421873) (lf 139103322218701)) (node (node (lf 119307817394313) (lf 3408153) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661834789) (lf 15704662122) (lf 33538661834789) (lf 33538661834789)) (lf 119311039013063) (lf 8302034753247350751392)) (node (node (lf 14966579355) (lf 3522881) (lf 14966579355) (lf 14966579355)) (node (lf 106115288703145) (lf 128655343566906) (lf 106115288703145) (lf 106115288703145)) (lf 14027448523) (lf 129758144315562))) (node (node (node (lf 1417361) (lf 2072757) (lf 1417361) (lf 1417361)) (node (lf 89464347826477860678565896) (lf 3449251) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356244535) (lf 136903762043081)) (node (node (lf 47830433718291) (lf 8389402689) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 11275395112) (lf 3154468903) (lf 3154468903)) (lf 4765294659) (lf 69825498701855)) (node (node (lf 10404224882845128286226) (lf 3195173) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638441930775) (lf 119856968712216) (lf 34638441930775) (lf 34638441930775)) (lf 58829979639883) (lf 7449665575)) (node (node (lf 123705863938201) (lf 3342667) (lf 123705863938201) (lf 123705863938201)) (node (lf 34638710399019) (lf 123158724870216) (lf 34638710399019) (lf 34638710399019)) (lf 101553901350691461298487312) (lf 132507057873101)))) (node (node (node (node (lf 1597573) (lf 7449960495) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3440987) (lf 29139809902627) (lf 29139809902627)) (node (lf 104466222637210) (lf 131956428636256) (lf 104466222637210) (lf 104466222637210)) (lf 186922882859028)) (node (node (lf 1433735) (lf 8255266875) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 57349) (lf 58827831877675) (lf 58827831877675)) (lf 106115691372719) (lf 122610379350171)) (node (node (lf 7896026205551489900678) (lf 3514795) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494582086001678942224) (lf 16107233392) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 112163408068740) (lf 140202699612375)) (node (node (lf 85837127663781805736280084) (lf 3309875) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339772813337) (lf 100067638165556) (lf 31339772813337) (lf 31339772813337)) (lf 5167996997) (lf 8121032777))) (node (node (node (lf 1613957) (lf 1144046262788145326) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 3359079) (lf 1368103) (lf 1368103)) (lf 68723839311925) (lf 122060287959190)) (node (node (lf 1543675923) (lf 2089087) (lf 1543675923) (lf 1543675923)) (node (lf 1053944579064422562) (lf 12482723845) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1581121) (lf 68725718605853)) (node (node (lf 119307280507029) (lf 3293455) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 12483436602) (lf 3959857203) (lf 3959857203)) (lf 927851487757353094) (lf 53332555735073)) (node (node (lf 4228112411) (lf 3522875) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023577) (lf 119858981978166) (lf 66524816023577) (lf 66524816023577)) (lf 15906611405) (lf 59930564976683))) (node (node (node (lf 6198790635083801870468) (lf 132507057660081) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 819750800968704134) (lf 3457393) (lf 819750800968704134) (lf 819750800968704134)) (lf 139100906021021) (lf 8120967257)) (node (node (lf 1946361877) (lf 8523849793) (lf 1946361877) (lf 1946361877)) (node (lf 15906218155) (lf 16643981317) (lf 15906218155) (lf 15906218155)) (lf 106115691323553) (lf 1135030266232520860)) (node (node (lf 7969822190145161576596) (lf 3162395) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 16644186232) (lf 33538661720085) (lf 33538661720085)) (lf 128107132035269) (lf 1013430876934635680)) (node (node (lf 8191210140627843104918) (lf 3227975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614280873) (lf 139650460008506) (lf 136901614280873) (lf 136901614280873)) (lf 13893198023) (lf 68727060930667))) (node (node (node (lf 1679493) (lf 8121032761) (lf 1679493) (lf 1679493)) (node (lf 97318121824393) (lf 3187075) (lf 97318121824393) (lf 97318121824393)) (lf 35738356211759) (lf 123709622395033)) (node (node (lf 30238650327059) (lf 7584096321) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449600047) (lf 12214919222) (lf 7449600047) (lf 7449600047)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 102814874558611) (lf 3260711) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 136349643374616) (lf 34638307581975) (lf 34638307581975)) (lf 12175328519692063703115) (lf 1612349146718060582)) (node (node (lf 8264866511433774596240) (lf 3244369) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064422427) (lf 138551887888456) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573321) (lf 139104396091597)))) (node (node (node (node (lf 1335443) (lf 8523735087) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3318163) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 52232775721031)) (node (node (lf 1695919) (lf 68727732019293) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 139269) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200686117023) (lf 999920078253801626)) (node (node (lf 31337759301653) (lf 3211529) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849709) (lf 16912539772) (lf 132503030849709) (lf 132503030849709)) (lf 4899528771) (lf 140202699579599)) (node (node (lf 14832345243) (lf 3473717) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 117659824472116) (lf 66524816023607) (lf 66524816023607)) (lf 6241755205) (lf 66527500509225))) (node (node (node (lf 319495) (lf 62129856946225) (lf 319495) (lf 319495)) (node (lf 3691323431) (lf 3506535) (lf 3691323431) (lf 3691323431)) (lf 68723570810909) (lf 1777753)) (node (node (lf 3422740499) (lf 8523604031) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 13422362629) (lf 4094009387) (lf 4094009387)) (lf 35738356162593) (lf 8389369933)) (node (node (lf 101715094462601) (lf 3178773) (lf 101715094462601) (lf 101715094462601)) (node (lf 3691405347) (lf 13422960712) (lf 3691405347) (lf 3691405347)) (lf 44535120453701) (lf 123710025212065)) (node (node (lf 6375858207) (lf 3277117) (lf 6375858207) (lf 6375858207)) (node (lf 101717107974297) (lf 136351656640566) (lf 101717107974297) (lf 101717107974297)) (lf 5436465223) (lf 13355992209000575352874))) (node (node (node (lf 368657) (lf 8892402629997261095088) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 3424627) (lf 22542605918217) (lf 22542605918217)) (lf 139101174472877) (lf 8120901657)) (node (node (lf 86321931657363) (lf 8523751521) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992677) (lf 17046683653) (lf 12684992677) (lf 12684992677)) (lf 106115288670369) (lf 53332690034775)) (node (node (lf 1269787) (lf 3375389) (lf 1269787) (lf 1269787)) (node (lf 11363446580124630417428) (lf 17046839422) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262142083443769540) (lf 7315431461)) (node (node (lf 53330676293657) (lf 3424585) (lf 53330676293657) (lf 53330676293657)) (node (lf 136902151184537) (lf 123158187999296) (lf 136902151184537) (lf 136902151184537)) (lf 16040714439) (lf 68726792478765))) (node (node (node (lf 918828892453732484) (lf 16712016057) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160357) (lf 3416479) (lf 128105521160357) (lf 128105521160357)) (lf 69823350956063) (lf 1117015867454570648)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040468655) (lf 12886007872) (lf 16040468655) (lf 16040468655)) (lf 1613893) (lf 105784551419033653416149022)) (node (node (lf 120409073901723) (lf 3457321) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835849238) (lf 100066832859176) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410282221763) (lf 991337)) (node (node (lf 2617548835) (lf 3424597) (lf 2617548835) (lf 2617548835)) (node (lf 32439015923739) (lf 128657222615126) (lf 32439015923739) (lf 32439015923739)) (lf 132505178579145) (lf 1080994218401956012))))) (node (node (node (node (node (lf 548869) (lf 69826572574827) (lf 548869) (lf 548869)) (node (lf 3422904355) (lf 3408215) (lf 3422904355) (lf 3422904355)) (node (lf 94905178115550791936065562) (lf 123159932829786) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8855446076609906966672)) (node (node (lf 385031) (lf 8389615723) (lf 385031) (lf 385031)) (node (lf 8560118009301034123428) (lf 3383707) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823216705567) (lf 51133398212635)) (node (node (lf 100615985504407) (lf 3260675) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 14630469639) (lf 16040452263) (lf 16040452263)) (lf 5167980613) (lf 123710025195679)) (node (node (lf 1286173) (lf 3260715) (lf 1286173) (lf 1286173)) (node (lf 104465954168982) (lf 119858042454056) (lf 104465954168982) (lf 104465954168982)) (lf 129207314800843) (lf 7584161833))) (node (node (node (lf 73733) (lf 140203907735727) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 3514795) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504365) (lf 138554572243056) (lf 33539064504365) (lf 33539064504365)) (lf 1540279456911376406)) (node (node (lf 401425) (lf 8389369917) (lf 401425) (lf 401425)) (node (lf 129205167038635) (lf 10201636888) (lf 129205167038635) (lf 129205167038635)) (lf 140200551866527) (lf 1810525)) (node (node (lf 84628054144109948558278664) (lf 3260685) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030833321) (lf 11274616849) (lf 132503030833321) (lf 132503030833321)) (lf 5839052867) (lf 9371950412022486253726)) (node (node (lf 14832345237) (lf 3424567) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542169) (lf 136351522422836) (lf 35737953542169) (lf 35737953542169)) (lf 14832738507) (lf 136355549880520))) (node (node (node (lf 1630343) (lf 132507192107217) (lf 1630343) (lf 1630343)) (node (lf 88858040197222780681601030) (lf 3457387) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557187757) (lf 53332287348809)) (node (node (lf 84672462880915) (lf 17114710206) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094009381) (lf 14630821978) (lf 4094009381) (lf 4094009381)) (lf 4362477601) (lf 123709890977949)) (node (node (lf 101715094446217) (lf 3227927) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 15033171985) (lf 1482805) (lf 1482805)) (lf 99135754527527676485877768) (lf 123709890896033)) (node (node (lf 14966595743) (lf 3375425) (lf 14966595743) (lf 14966595743)) (node (lf 101717107875993) (lf 117660227125306) (lf 101717107875993) (lf 101717107875993)) (lf 7449731143) (lf 130857723322570))) (node (node (node (lf 368669) (lf 24831279154) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582308) (lf 3375481) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9298010295745849426076) (lf 123709622509769)) (node (node (lf 810733705035423876) (lf 8389599297) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3288719403) (lf 10200743943) (lf 3288719403) (lf 3288719403)) (lf 869299194036617376) (lf 69825498701911)) (node (node (lf 32437673615379) (lf 3424547) (lf 32437673615379) (lf 32437673615379)) (node (lf 846777897163456660) (lf 105563317338136) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443753096) (lf 1603340847951675428)) (node (node (lf 123705863954585) (lf 3244363) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150418326558640242840) (lf 139650862661696) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 62128917192777) (lf 8389500973)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584210991) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3539287) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 138553095848026) (lf 103916399583387) (lf 103916399583387)) (lf 6241689621)) (node (node (lf 1433745) (lf 8523833435) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 3178881) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691405487) (lf 12765696388745191309338)) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737416605737) (lf 15704342535) (lf 35737416605737) (lf 35737416605737)) (lf 112713432342723) (lf 140202833862863)) (node (node (lf 4093878293) (lf 3211569) (lf 4093878293) (lf 4093878293)) (node (lf 1515577) (lf 136350717116456) (lf 1515577) (lf 1515577)) (lf 1053962173398221003) (lf 8121098345))) (node (node (node (lf 1122437) (lf 1144046262788374702) (lf 1122437) (lf 1122437)) (node (lf 810740302977712260) (lf 3457381) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 119311441649815)) (node (node (lf 1450129) (lf 16980353213) (lf 1450129) (lf 1450129)) (node (lf 129205167022243) (lf 12080685108) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751483038) (lf 6241869901)) (node (node (lf 84628054252200188107194376) (lf 3211535) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855234388183685070992) (lf 12214255633) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118210990497987) (lf 53332690018337)) (node (node (lf 2214846487) (lf 3359035) (lf 2214846487) (lf 2214846487)) (node (lf 66524279119897) (lf 105565330604086) (lf 66524279119897) (lf 66524279119897)) (lf 15906513101) (lf 1925227))) (node (node (node (lf 79791760533807327459983364) (lf 132507191877809) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360931) (lf 3342701) (lf 100617059360931) (lf 100617059360931)) (lf 103916399665309) (lf 48934106505241)) (node (node (lf 1946329107) (lf 8523849849) (lf 1946329107) (lf 1946329107)) (node (lf 11879686315) (lf 15704563818) (lf 11879686315) (lf 11879686315)) (lf 106115691421857) (lf 139103322218653)) (node (node (lf 119309428072601) (lf 3473689) (lf 119309428072601) (lf 119309428072601)) (node (lf 33538661834773) (lf 16107044881) (lf 33538661834773) (lf 33538661834773)) (lf 128107132035271) (lf 1013431976714764448)) (node (node (lf 12819095703) (lf 3547567) (lf 12819095703) (lf 12819095703)) (node (lf 106115288703129) (lf 131953878499386) (lf 106115288703129) (lf 106115288703129)) (lf 14027448519) (lf 130857655943338))) (node (node (node (lf 1679505) (lf 16913465524) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 3473785) (lf 97318121824421) (lf 97318121824421)) (lf 35738356244527) (lf 119311441666201)) (node (node (lf 30238650343447) (lf 8121098337) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 12080021511) (lf 4228243499) (lf 4228243499)) (lf 5033730115) (lf 52232909938767)) (node (node (lf 10404368998033204142098) (lf 3227941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772698647) (lf 123155503644696) (lf 31339772698647) (lf 31339772698647)) (lf 58829979607107) (lf 196819964198982)) (node (node (lf 123708011454621) (lf 3359055) (lf 123708011454621) (lf 123708011454621)) (node (lf 34638710399003) (lf 128656283091016) (lf 34638710399003) (lf 34638710399003)) (lf 114912858317001) (lf 132507057873069)))) (node (node (node (node (lf 1204359) (lf 69826438324303) (lf 1204359) (lf 1204359)) (node (lf 2751766563) (lf 3490139) (lf 2751766563) (lf 2751766563)) (node (lf 855787295844155546) (lf 136354475212896) (lf 855787295844155546) (lf 855787295844155546)) (lf 186923151294484)) (node (node (lf 1695879) (lf 8255135803) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 1105925) (lf 58827831894059) (lf 58827831894059)) (lf 106115691372703) (lf 121510733373595)) (node (node (lf 7896026205551422750854) (lf 3547567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494649641645491191824) (lf 16643981319) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 112163609419908) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3375413) (lf 10805813403) (lf 10805813403)) (node (lf 66524279136309) (lf 102266661453876) (lf 66524279136309) (lf 66524279136309)) (lf 7315497035) (lf 8121032745))) (node (node (node (lf 1105927) (lf 1144045712696787118) (lf 1105927) (lf 1105927)) (node (lf 30239321546787) (lf 3408231) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311917) (lf 118761685827734)) (node (node (lf 1812111379) (lf 8523833455) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 12483338298) (lf 1417261) (lf 1417261)) (lf 35738356260913) (lf 6510321741)) (node (node (lf 88520954929289) (lf 3326223) (lf 88520954929289) (lf 88520954929289)) (node (lf 3557187619) (lf 12885426193) (lf 3557187619) (lf 3557187619)) (lf 963883583378350214) (lf 106389051217826615441096736)) (node (node (lf 6375596059) (lf 3178813) (lf 6375596059) (lf 6375596059)) (node (lf 66524279021593) (lf 123157516910646) (lf 66524279021593) (lf 66524279021593)) (lf 8707854109071898132676) (lf 13355992209000642732106))) (node (node (node (lf 7379382255801213173892) (lf 132506789224625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819750800901554310) (lf 3482023) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115557138605) (lf 6510288921)) (node (node (lf 3556974613) (lf 8523817073) (lf 3556974613) (lf 3556974613)) (node (lf 11879686309) (lf 16644087928) (lf 11879686309) (lf 11879686309)) (lf 106115557171377) (lf 1135028616763637916)) (node (node (lf 7969822186296669536392) (lf 3195163) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 93089501971846011145191444) (lf 16912449553) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 128107668906181) (lf 7315726405)) (node (node (lf 1318945) (lf 3342663) (lf 1318945) (lf 1318945)) (node (lf 136901614280857) (lf 109964048269376) (lf 136901614280857) (lf 136901614280857)) (lf 14966972619) (lf 8389501035))) (node (node (node (lf 1417373) (lf 8120901689) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 3219847) (lf 128104984289447) (lf 128104984289447)) (lf 35738356211743) (lf 136904298930329)) (node (node (lf 47830836371475) (lf 14167666970339759226944) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 12482723847) (lf 11879702699) (lf 11879702699)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 120407060603027) (lf 3309863) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437260579666835947558) (lf 138548666662936) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12175328519691929477186) (lf 196819963920422)) (node (node (lf 8265006124671624773776) (lf 3342673) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 34638576115755) (lf 139651399532616) (lf 34638576115755) (lf 34638576115755)) (lf 132505178595529) (lf 139104396091565)))) (node (node (node (node (lf 1597587) (lf 140203907735787) (lf 1597587) (lf 1597587)) (node (lf 3020234789) (lf 3342687) (lf 3020234789) (lf 3020234789)) (node (lf 35738222026805) (lf 136355146301546) (lf 35738222026805) (lf 35738222026805)) (lf 48934106488855)) (node (node (lf 927837191354318982) (lf 68727732019261) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 1187845) (lf 102816082665643) (lf 102816082665643)) (lf 105015911309487) (lf 122060556427418)) (node (node (lf 31338296188951) (lf 3227913) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783081) (lf 17046683655) (lf 106114751783081) (lf 106114751783081)) (lf 47834058006599) (lf 140202699579551)) (node (node (lf 10805813397) (lf 3506485) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 119858847760436) (lf 31339772715033) (lf 31339772715033)) (lf 7315497029) (lf 136905372803273))) (node (node (node (lf 581639) (lf 7584210993) (lf 581639) (lf 581639)) (node (lf 30239724199971) (lf 3539303) (lf 30239724199971) (lf 30239724199971)) (lf 95507501207548606221221916) (lf 6510288983)) (node (node (lf 10109040946669330530323) (lf 69827243663423) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7315234859) (lf 13422862408) (lf 7315234859) (lf 7315234859)) (lf 4362592305) (lf 8389369885)) (node (node (lf 119309428007063) (lf 3227925) (lf 119309428007063) (lf 119309428007063)) (node (lf 3691405331) (lf 14362001425) (lf 3691405331) (lf 3691405331)) (lf 48933166964745) (lf 123710025179297)) (node (node (lf 86441664369572614550798358) (lf 3309885) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (lf 6376005711) (lf 131407546245323))) (node (node (node (lf 630801) (lf 1085498367919390896) (lf 630801) (lf 630801)) (node (lf 57727112241189) (lf 3473779) (lf 57727112241189) (lf 57727112241189)) (lf 139101174472861) (lf 66526963769417)) (node (node (lf 99516071190675) (lf 8523751489) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 17046741118) (lf 15906218149) (lf 15906218149)) (lf 7121298999747529801888) (lf 53332690034767)) (node (node (lf 32437673631771) (lf 3522847) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464594523139899412) (lf 92369177608216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7969930299079227113608) (lf 195720318353476)) (node (node (lf 87046200935750735069642768) (lf 3457353) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614182553) (lf 128655746220096) (lf 136901614182553) (lf 136901614182553)) (lf 16040845519) (lf 8389533805))) (node (node (node (lf 253969) (lf 16711884985) (lf 253969) (lf 253969)) (node (lf 101716705222793) (lf 3441021) (lf 101716705222793) (lf 101716705222793)) (lf 34638576148527) (lf 1117012018962432152)) (node (node (lf 84023517438318590189256710) (lf 3195139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11745452199) (lf 13422362631) (lf 11745452199) (lf 11745452199)) (lf 4899512387) (lf 105785658228184424664121374)) (node (node (lf 120409073868947) (lf 3522857) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579116744491030) (lf 102265856147496) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 129206375243971) (lf 860233)) (node (node (lf 2885984291) (lf 3473749) (lf 2885984291) (lf 2885984291)) (node (lf 67623924883483) (lf 131955757547606) (lf 67623924883483) (lf 67623924883483)) (lf 132506252353741) (lf 1135037413930401964))))) (node (node (node (node (node (lf 286739) (lf 62129856929839) (lf 286739) (lf 286739)) (node (lf 10699336765825203077155) (lf 3424599) (lf 10699336765825203077155) (lf 10699336765825203077155)) (node (lf 94905178124557991190806554) (lf 128657491050586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6241853509)) (node (node (lf 385055) (lf 8389615707) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 3408255) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216672799) (lf 12765696389844770185290)) (node (node (lf 118208171548823) (lf 3285391) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 14630838362) (lf 16040583343) (lf 16040583343)) (lf 5167980613) (lf 123710025162959)) (node (node (lf 1946378261) (lf 3309867) (lf 1946378261) (lf 1946378261)) (node (lf 101167352037526) (lf 123156577386536) (lf 101167352037526) (lf 101167352037526)) (lf 129207314768067) (lf 8121032777))) (node (node (node (lf 172037) (lf 140203773485263) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 3375461) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504349) (lf 139654083887216) (lf 33539064504349) (lf 33539064504349)) (lf 12617996333166656798742)) (node (node (lf 663569) (lf 14020088513050138345532) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 11274616837) (lf 102816082649251) (lf 102816082649251)) (lf 140200551833775) (lf 6510321755)) (node (node (lf 84628054252200188107210772) (lf 3293453) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607917) (lf 11275477032) (lf 132504104607917) (lf 132504104607917)) (lf 5839118407) (lf 1843297)) (node (node (lf 14832607389) (lf 3473719) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023605) (lf 138550545711156) (lf 66524816023605) (lf 66524816023605)) (lf 15906480331) (lf 136355549880488))) (node (node (node (lf 1122313) (lf 132507192107185) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 3506539) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187741) (lf 66526963769431)) (node (node (lf 1220629) (lf 17114579134) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 15033171973) (lf 7315234853) (lf 7315234853)) (lf 96716463925156082222497824) (lf 139103053766861)) (node (node (lf 119309428007061) (lf 3277079) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339638579237) (lf 15033573472) (lf 31339638579237) (lf 31339638579237)) (lf 99135754527527676485861384) (lf 123709622460577)) (node (node (lf 10671579287) (lf 3408193) (lf 10671579287) (lf 10671579287)) (node (lf 136901614297257) (lf 119859250413626) (lf 136901614297257) (lf 136901614297257)) (lf 7449862223) (lf 130857723322538))) (node (node (node (lf 9887797121271134814212) (lf 2072825) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826474012186542088) (lf 3408249) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9298023808193998979228) (lf 136904298930391)) (node (node (lf 1237015) (lf 8389533793) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 10201653272) (lf 3288719399) (lf 3288719399)) (lf 869298094524989600) (lf 53332690001951)) (node (node (lf 50031738740763) (lf 3522851) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 109961363914776) (lf 1499191) (lf 1499191)) (lf 1663051) (lf 7449944135)) (node (node (lf 123708011454623) (lf 3260747) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405299277976) (lf 117661166649416) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 101553310987325458780586000) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1204357) (lf 8523735147) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 3359067) (lf 93469629776035) (lf 93469629776035)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (lf 186923151458372)) (node (node (lf 1695889) (lf 8523833403) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 3211649) (lf 1400875) (lf 1400875)) (lf 106115691405471) (lf 12765696389844702937114)) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446953) (lf 15704580202) (lf 62126769446953) (lf 62126769446953)) (lf 918844288368394372) (lf 140202833862815)) (node (node (lf 6241361941) (lf 3326257) (lf 6241361941) (lf 6241361941)) (node (lf 35737953558581) (lf 138549740404776) (lf 35737953558581) (lf 35737953558581)) (lf 1679437) (lf 7584161865))) (node (node (node (lf 1220741) (lf 1080995317913600174) (lf 1220741) (lf 1220741)) (node (lf 810742502000967812) (lf 3506533) (lf 810742502000967812) (lf 810742502000967812)) (lf 35738221977645) (lf 122609976533143)) (node (node (lf 1712273) (lf 139104127525053) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 12214255621) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588483047582) (lf 8389369947)) (node (node (lf 88520954929301) (lf 3244303) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 12215001142) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 118211393167559) (lf 6510338129)) (node (node (lf 6375612447) (lf 3391803) (lf 6375612447) (lf 6375612447)) (node (lf 35737953443865) (lf 109963377180726) (lf 35737953443865) (lf 35737953443865)) (lf 14832738501) (lf 61030211084363))) (node (node (node (lf 79791760605864921497911300) (lf 132507057856721) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783718705347707014) (lf 3285391) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100906021045) (lf 66526426882073)) (node (node (lf 3556941843) (lf 8523849841) (lf 3556941843) (lf 3556941843)) (node (lf 11611234469) (lf 16107044869) (lf 11611234469) (lf 11611234469)) (lf 106115691389105) (lf 1135030266232520908)) (node (node (lf 6789122479188201341064) (lf 3490073) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 29140480991253) (lf 16107315312) (lf 29140480991253) (lf 29140480991253)) (lf 128107668906183) (lf 1013431976714698912)) (node (node (lf 14966579351) (lf 3490115) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184565) (lf 136351925076026) (lf 136902151184565) (lf 136902151184565)) (lf 14966989007) (lf 1941613))) (node (node (node (lf 1286277) (lf 2039929) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 3506553) (lf 128104447402149) (lf 128104447402149)) (lf 35738356244511) (lf 136903762043033)) (node (node (lf 47830836387863) (lf 8121098305) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 12080701492) (lf 4228243495) (lf 4228243495)) (lf 5033746499) (lf 69825364451415)) (node (node (lf 102815008792731) (lf 3326245) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307680279) (lf 128653061865496) (lf 34638307680279) (lf 34638307680279)) (lf 12175256455500821782594) (lf 196819964198950)) (node (node (lf 123708011454617) (lf 3178833) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064487979) (lf 131954818023496) (lf 33539064487979) (lf 33539064487979)) (lf 123709085573325) (lf 139104127639757)))) (node (node (node (node (lf 1335431) (lf 69826438324271) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 3539291) (lf 29140078338083) (lf 29140078338083)) (node (lf 103366643761306) (lf 138553498501216) (lf 103366643761306) (lf 103366643761306)) (lf 1531274456746983444)) (node (node (lf 1433759) (lf 2072701) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 1089543) (lf 58827831861283) (lf 58827831861283)) (lf 140200686117047) (lf 122610245001371)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 16644104312) (lf 97318524526761) (lf 97318524526761)) (lf 1630279) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3391797) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 105565196386356) (lf 35737953558569) (lf 35737953558569)) (lf 5436448837) (lf 7047028777))) (node (node (node (lf 73735) (lf 1974385) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 3424615) (lf 2751782947) (lf 2751782947)) (lf 68723839311901) (lf 999917878962077846)) (node (node (lf 3422724115) (lf 8523735135) (lf 3422724115) (lf 3422724115)) (node (lf 3288703019) (lf 12885426181) (lf 3288703019) (lf 3288703019)) (lf 4362592317) (lf 8389402717)) (node (node (lf 101715631349911) (lf 3490067) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187603) (lf 12886089792) (lf 3557187603) (lf 3557187603)) (lf 963883583311200390) (lf 123710025212121)) (node (node (lf 4228112407) (lf 3195197) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719541) (lf 128655075131446) (lf 106115288719541) (lf 106115288719541)) (lf 1695823) (lf 13355992209000642732074))) (node (node (node (lf 7379454313395251101828) (lf 1085498367919587536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 3359091) (lf 1384489) (lf 1384489)) (lf 106115557138589) (lf 8120901705)) (node (node (lf 3557007381) (lf 8523817057) (lf 3557007381) (lf 3557007381)) (node (lf 12685025453) (lf 16912449541) (lf 12685025453) (lf 12685025453)) (lf 106115557171361) (lf 1135030266232406172)) (node (node (lf 7969822190145161576584) (lf 3244315) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11363464596172608782372) (lf 16912621692) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128106595131529) (lf 7315726373)) (node (node (lf 35736342749209) (lf 3375433) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115288604825) (lf 117660629778496) (lf 106115288604825) (lf 106115288604825)) (lf 16040714443) (lf 7315742797))) (node (node (node (lf 1679517) (lf 1693419987324829752) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 3375485) (lf 128105521160359) (lf 128105521160359)) (lf 69823350956087) (lf 136903761928345)) (node (node (lf 47832446984211) (lf 14167657960940944228416) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879702695) (lf 12483354682) (lf 11879702695) (lf 11879702695)) (lf 13624729795) (lf 69825364418639)) (node (node (lf 120409073885339) (lf 3375401) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835947542) (lf 139648178307096) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 120410416455883) (lf 1908841)) (node (node (lf 8265006124671624741008) (lf 3375445) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 34638576115739) (lf 119861129461846) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353743) (lf 1135039063399416012)))) (node (node (node (node (lf 1597603) (lf 132507192090831) (lf 1597603) (lf 1597603)) (node (lf 3557105701) (lf 3408225) (lf 3557105701) (lf 3557105701)) (node (lf 35738222026797) (lf 138554169589866) (lf 35738222026797) (lf 35738222026797)) (lf 52232641372183)) (node (node (lf 1187857) (lf 68727731888189) (lf 1187857) (lf 1187857)) (node (lf 129204361732267) (lf 1089553) (lf 129204361732267) (lf 129204361732267)) (lf 105015911309471) (lf 999920078253801626)) (node (node (lf 48930482233367) (lf 3178765) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030849705) (lf 17046757502) (lf 132503030849705) (lf 132503030849705)) (lf 5302198343) (lf 8265145767599913156766)) (node (node (lf 12684894365) (lf 3522869) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 123157382692916) (lf 66524279136297) (lf 66524279136297)) (lf 7315628109) (lf 136905372803241))) (node (node (node (lf 1122439) (lf 7584161873) (lf 1122439) (lf 1122439)) (node (lf 3154436131) (lf 3359083) (lf 3154436131) (lf 3154436131)) (lf 95509714830349899919622172) (lf 5973401673)) (node (node (lf 10134659219) (lf 14093884496544365527102) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 14362001413) (lf 3288703013) (lf 3288703013)) (lf 4362592289) (lf 105181121531399715726917660)) (node (node (lf 88520954912905) (lf 3277077) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840803) (lf 14362484822) (lf 3959840803) (lf 3959840803)) (lf 99135754527527676485877828) (lf 123710025113761)) (node (node (lf 10805829787) (lf 3162431) (lf 10805829787) (lf 10805829787)) (node (lf 106115288719529) (lf 139650191573046) (lf 106115288719529) (lf 106115288719529)) (lf 5302214727) (lf 131407546245291))) (node (node (node (lf 237573) (lf 1085498367650955440) (lf 237573) (lf 237573)) (node (lf 57727649128487) (lf 3506547) (lf 57727649128487) (lf 57727649128487)) (lf 139100905971885) (lf 53332287234073)) (node (node (lf 99516339658901) (lf 8523620417) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 1187847) (lf 15906349229) (lf 15906349229)) (lf 869299194305118384) (lf 69825498701915)) (node (node (lf 32437539397651) (lf 3178785) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608667668) (lf 98966247473176) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560226109437932765320) (lf 195720318353444)) (node (node (lf 87046201075363972919820304) (lf 3490121) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 7084382990303170461848) (lf 131954281152576) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8781650092566125297862) (lf 7584194637))) (node (node (node (lf 385041) (lf 136904835801273) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 3473789) (lf 128105521225897) (lf 128105521225897)) (lf 34638576148511) (lf 1117015867454455960)) (node (node (lf 84023517546408279781031942) (lf 3219847) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 13422878792) (lf 12819226795) (lf 12819226795)) (lf 4899512387) (lf 123710025195735)) (node (node (lf 837756402579759250) (lf 3162411) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091735) (lf 105564391079976) (lf 105015777091735) (lf 105015777091735)) (lf 129207314784459) (lf 860201)) (node (node (lf 3422855203) (lf 3490133) (lf 3422855203) (lf 3422855203)) (node (lf 94905178124558541550665770) (lf 136353804124246) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506252353737) (lf 1135039063399170220))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x277e4bd891107e729b443b43559226277a12fc23305d6097c11d877f155e06c466c83f307f6047c08e80e70052009c012826b12f225ec4868911132e29b41aa4cf98a4e18842e3876c99ef22fc67aca0719e729ac54449d3925e0ff653189d284bf06c41758cd907fa0fcc1fd8233023e0474073825f04762abc6768cf1922e295c4324cef8dda149c3104ced8052009c4ca8a6506ab0d545558ce110ee2b4a675c3b719c533a633287090ea1339e43b8ce59976265a671c45909cd33861de838699bf262c4af806100be2a6c26281df11da0c5266ec001152603fc66dc52710221db266cc06100be000c000816b053225644c2ca4f1309335e199842906ad3356198839104760d6c3b88cd3932a33465428a32999f14243b04ccd91222192661c5db1985332e15687cc99931f443db4cc78faa1ed251fca85147d330e183809c98ef169c169807a98a331dc608888b183231444618c771822222c60c8b0b168e22446028c9d094631444624cbf871e1de4187823b043e1dbc64cc26514662a144bb4c5198ee30444428c171116306462888c116162d1c4488c05193a0c04208844917b6209464c4c5198a231dc608888b183222446028b471616330c65f8cc58bae1a62661cc771822222c4638c18997f1294251809c98a331dc6088885182e224460286c7168e2b24364807b08a22c2c65f841108260a740bd8c51013932fe63b8c11112230145a3888b18322c2c24884a509462f6c04e8c9d197d330641188c2997f221460b888b1832230c4118c98997b28a465dca7b14cd32e607c80f7189d32de5b680d5173d32d61ba876f1967269c657ca55147132a62eb88c29903031c3084c7798ee32a460c4c7d894a1c744654c77995e305c6408c7705560ab41528b4716162b244468c7d180a161c2c2857f0042027403d817d0d9232c2654cc7719021f0c1558b47161632a463b8c810f862312657cc8118ee0aac15682a5168e2c2c5648883110e306460285870b0a15fc010809d00f632bc0be84a5034e104a654c8c3094a32a2658c41303a21a72657cc8118ee0aac1568b4716162b244418887183230142c38c9d004232b60be869c9957123c2094ca98baa0272653c5030eb932964888a2c9947087c5c34ca181e20dda64fc23b06e9324e5b6867717d5323e06a8c8d8c461844643cc8f1405320663b82ab054a2d1c5858ac9190e320460c8883111a305c602817b02ee027462f807b0f8a1b1c2ee86989903321c63b82ab054a2d1c5858ac91902305c4438c0502f605dc64e8c7b00f61a642d987c4990331dc643840f118a320463b8c8d0f7e22c2640cc77190e103c5a38b0b1926320463d4c93968e2b240cd8c5f0f89321e64386a3180a223460c88c316162d1c6468c870d4630144468c1918f612942094c87991a31dc15582a5190e301444688871832305c64d87c50fd2304c64f849119262f6a64fcc8d0825326e4608412990f2d1c5858ac90d42327460c8883182e321c364807a991b31dc1558b47161610346468c191936305c4438c050d46327638c87170139326e6468c1918ee10242248bdb192a32666098c9390ce324a64bc90d132e0d6264ac81d1189324e4778c14992324344fc8610991f245c4fb4c69801a08846344c8d98ee10341528b471592220c4468c17180a114c03d8c878d8e1a82641c6c700f531de63b841716162d1c6418c19190e31ec3e687c718ee2b246428c17110e30142c2809d1913128c20c4c879906306463b84a5083132162298c5e990731dc5a38ac91106305c641841718fb220c60b845318f9320e3e58c5f08a6105a63bcb4716162b24641819918ee05ec63f8c7b1832220c63e8c1718be1f2a63fc7c70f9a0b7c2d3807a98ef320c0cc8b471592301463f888718ed320e5a38ac9190a05f40b98c050822221c6418c1718be1f1a642cb4716162b24643817b02ee104464187c70f9a317c2c28c17013a220c6424c87990e3054602888d110e306460b8411190612443e38bdb0fd223bc6094c8795922c2c5a384110392320c3e387cd0b4e321c0108c8902ee161403d809d05ba322e181820e991330144438867182d321e5a38b0b0b0e160c602809d111a32162518c18990707245a38b0b15920c1c04e88270bae30643e58883111a305c602817718bd31fe6028887182e223460c87cb168e2b24205819908a201ec2bc8c7f1903072c4634c7f980a223460c8b471616027441487c698fb2d1c5648883111a305c60284510afe01ea63dc829104e027263cc92d1243019c47f892098ef317c60b4c7590061dba639c8fb019e23e647c800c98e3161c3e54c6f91de2f6a636c0d718d70034634c06711f229cc48f4c6794ca319654289a098c71e343af4c61922e1484519876c98bf1fc43f7807a98bb161462dc7170d313166221841298af14245f54c55919e235460b88671829314e295858109f1314644588911832301438b88c30bae1a8c20788c6989f09041218c4d801a022447e8a751259312e49680889893243c53e4c4789ea1f12622c5170ee1178e08486348b93149c37185e30b91310e1d38bac98832eb461fc3b116f530f661e8bf90cba2f9a61ec6470c962faa61dcbaf0c962ec261ccc37175a0e9c5c94c37872a0e6c5cb4c358ef61de46114c31986230ce329864117f130c65ff863d182930be0bf800f00f5) (ReplayFast.packedGroup 6 0x225456d8acb1586231446388291939279e02f800113cd33b655b8aaf03aa352c5638ced092e2b6c46b8ad310ce234456b4d718fba1de43af4d6f8f3e2b3a676cab7155e33b46bf8ad299db2b1c55b8aaf19da056c6c08aab1ada0ccc6ad8ab29adb00a40138d3a9a972adc55781d500be2a6c000872703be257c47d895302d6352c6b68d6f15a535b624b8adb1ae200a4013886b1b2d352e55b8aaf0052009c6a58ad3078636142708aab083635b41af4d4b956e352c5574d8188b20edc2704d4b9b022b6c6a48aa711aa0efc6a54d9795560ccc69d4d95889e104a6c4c11f023a00a40138d8915a6219c56b88691556364e6b6843306bd36461338aa69b1336240ed8ac71a5e03c45578a9d152a236456d84a70952342e685809c9b1f208c6c6c5f710b9342e3868cc11a15362e5368caf0edd362669780e701e22abc0ed8ac71b022b6c46c8ad31b0f219c4698ad69b0b0ef41c24d839336099c4bdc91112f5360654e8a95118e2314386870f013a0c141c54d7d8e2216143514c7b953a2a54248849909362acc04e88930e362b2c63d88c29ab711242094d598e12231a697cd5908d2039c6978d5b156e35f45578d7f87860e126bec11f023a0dbc6904d7b8056009c4338ad71af31adc30b4d5b957e039c0ed8ac71af2356c56d4d798362017c0008a9308e211dc0b580ff12aa29d44a14d2f9ab22afc569846904be047c08e80e7097e2adc6a48aa71a5e2abc6bbc3bf070934be08e811f04be2b4c6a48aa701ce06c425f836f1a5d35c64668ad69a5f2b4c6b88aab0ef634ba6b8cab7079635c423483cb03aa1394270832908b22b3c4738ad69aeb299c6b9ca7b14f135c655b846903aa056c54e8a9500be2a6c0008a93158e077c4af88fb1256254c0b5848108fa2b6c04487090b6e074c272831d013935666ac8ad304be047c08e81b100be00045498d6101fe250c47f895502d635be014802710d22aac199835b1adb267448989ff1ad135ae1e18d4c9ad300ac01386129acf31944ca4d65892231626b0cd61066235726b1c90d14693586014802706ea268448b89951abf0d6c6aec8691555356e3338d509ab3047c08e8d469aaf0edc1c24d558cca354e2ff87509aa31c243194d4f95b6353624b83849a972b3c686c32909c933fe0ea81db158e33fc3c08787159e343455d4d498f1200a401289df93be099a6a3c77b19fd351601580271a87299c6a0c90d13f2184a69ec3751342345648b8d0f94ca241a66cc32909cd241e3bd887684bf047c08e80e704be241c0788d0f10c62abc5538233005600a40138d2b19b1343e073825f120e03c45578aa704663454073825f120e03c45578aa71a7a08cc695838b070e2aac1df8333156e2acc2508d0e9a7b047412f890701e234f269fc41b09cd34f65578aa70466039c01480271a562aac69dc35b1a7333c44ca4d1595a6267e1e3838692e7161c351492d922a267a483c25f154e08cc08e81b101ce017c00180011526345469c8aaf01fe250c4a38d2b11fe241c555895512e605ac0b682450666225417782eb0ef624b269ccd15023e04741b8877b1a422b4a69bc3d91a6b0ca41454d33904a0272698c45b00f534363328d0c9a2b097c5538233023e04740d880e700be000c0008a931a2a2abc07f8943128e23fc483895512e605ac0b68245112a0bbc1758d2b15560ccc697892d95a634144ca8917135a0ffc20e892d156d34be014802710ee299c696ca7b132e0d6a695c3b9070d345608f811d06e233fc68a8ad29a53244c4ff4d278a2e18d2692c6131a4728b452a89fc9a4300ac014802710d2336666c8aaa9a3f0d6c68ec9ff1a3728944ce4d1993b2345e53d89f89a2b00ac014802710d22aac1ad87611a2732944cd4d11911e2b6a687c8d915b534362ff88d90ea21c2456d4d0b91de2b3a684ca651a0f2a145414d0199a2299267fc02b00521d8467eccbd10ed33ee389863899db238c56b4cdf8a3e1db266ec9dd14aa29b266cc35b133a27b648989ff0c2525c656d888315ad2566559888915ad24b61e18386898b298c4b8425f8efe097a260c86715ad097e12f8233023e04740d880e70052009c0128cfb01e22abc2628ad319c22aac260826b12f224344cb838707862adc261c4c306bd1306557823300be2a6c0008a9305ce25642608089125a23fc4aa89e782d622540b6495984662abc68082e719c22aac02f8a9b00022a4c2608089125a23fc4aa816b066633f467683ff0aeb245c4d644c199c22aac2db8959156e13042ba8ab3066633b448b8a03146633e22bac5750715256654e8a9507860e2424a84930139131608f811d005200942628cd88aeb2a7454a849f093a0272262c2e719f603c408f811d03622a6c54984c5011224ac47d8cde898b13142ba85c9922e299443b457585ce06c4031806100be2a6c002800113da280c5198cef02da254c4aa895911f623fc483895f1316250c4f381df062a337440585750b9133ee12f8233023e04740d880e700be00a40128001152608ec55780ff1282250c47d88ff12aa05ac0b6889519f62b4c6708aab1a0a265c486897919fe09aa682c3331a0700a4013835a99ff08cc6708aab066633f4676891719fe340623484bb07120f0c55b4cfd8616075467e4cff861607544d683ff19fb106c2608ab70786139a67dc029004a08e466f8cd984d6)) (q (ReplayFast.packedGroup 6 0x351443b88ef0f0e2b3c6aa8aba87db0dcc6ce4003823a0dcc5698aab000616e456d83ed12862adc1d08abf004e0094452812d11c625c4563497d879634324b8c1d50742351443b88e10f0e2b3c55d85ff19d1229601580271292252c48b890d135a27e412f846909222acc19c8401114a185a2dcc37315a616e4555494f879633624a1c3a1157e009c0128d4b025a0e8467f49358056009c6bc490b943a1506044890b12690dce08e80e706e603c4557894f10d22aac4a1838d074a15024a7c0e700060dcc0788aaf129e0e3408e8d89156e36dc5598db9122e26b44348aab10ce0ccc1c28ad708d22566214840092ab28cc54289d6929f0dcc078811d01ce250a4a6c6db0d11250e55788691556250c55b83c31b6e2acc1998d20928721a45558029004e219c6c98ad691ff24b41af4541956e219c6db895886e72afc08e80e706e61504333866b158e2aec6bd89fd122228b43be8dc88a830e346d38d5d155d0dce55f811d01ce23fc3358abb0cce2b1c0148027004a0dcc55b886910ce21f46bd8aab15ae27e44ff890d1226252c4ce812d1abe0d7c66b81d508360cc455984e109162aba1b9c02b004e00940ed812d11be252c4a68adb121a24444fc89dd0c2e1a9c3988ac30a821c4c1b948ff957e047407388ff156e21a45558943155e0cc469048ff81ce2afc6c38adb1aa22b1c260c8eb09810dce28b8638823b190c08e8da4824324544be411d957e048431d80e7023a2adc4348aab12862abc19888ff06e634b24a1c3c31b4d23fe0908d971ac10b966838a26823b2afc0738cec80c7289c3b0400381ce00a4013802502b60474001886300c603c45578c9d156e23fc4a18ad3076604b44a5894f121a244c4cb8a6f06b621dc55588d915b6342c172494382b6327455b8d8912e123fe32180638362000c4f3895511fe250c08e802b004e00940008a9301fe018c6c08ad3074204b46a0894a9b372b6c63d825e9b03018c0d8800313ce255447f89431526000407f811d12e235761c98d5c92e3009c012812d10c636d2031cda50006039c55f8d9b10ce25c2001c11d01ce000c0788aaf0c86018c6c08ad29b9300ac01487609207240c5554dc78fe621826e2ca6f120d368e3f98da29b87125c6ab4d0b953a2a5469583b904960e1447884a91a162b1a6e0cc4913f5018e073811d000603c4557864300c60e346c48ab71b6e2acc6dc891714ae21a45558dbf866621926dec8090ed936ee29087709b7327dc6b44d3390121de43b7406382b6009c012812d129624344cb88691556018c20d8db91a662b6a6dcc025004e04b44348aab00c6252c48689970052361c55b83c31b6e2acc1f8835a9b6f122c1c24d339a662acc1f88d5e9a67128420940059b5225e2001c11d01ce34cc00180051b0336046a7c3ad07662aac55b89039aae125c56d85b9919a0fb64358ad685cb1e2455340058cb6000e02f81b100022a4c699836701fe250c47f895502d604740738ad3000611a41f68d8515560014031838d0709018e0148027004a04b41af8db1129500160738d3315a6000c2348d851556000402f81b115260d9c07f894311fe25540b583ed157e00a401380250c7604841af8997121a25e46d383c7154e1dfc13382330715000e569805f036200045498d3306ce03fc4a188ff12aa05b40b58945120624bc4f18abf023a039c015802700060b941c68d89156e369c3338ac70d4e185c4fb89f9122e24345078a83143e353c0318a9b000a2a4c36f86870e6a16e40448571102e22fa6d3ca9d152a18cc31a8387070a07442ec8d91860602726c4c3a51ab90b960138025025a252c48689971a0a3572001cad300be06c40008a931a660d9c07f894311fe25540b6816b13022afc08e80e7153a2a5431d812100060f0c3198635070e0e142ec8303092a0272001cad300c2000c55b886915563414199841d132a265c48b890d135a295c4e383ff098e0b94666829a9a672afc08e815b004e00945578d89156e369c234836b06e60dbc6c88ad30cb604b44a5890d132e36dc56d825f9a66097a6dbc46909022acc014802706b631645554d33953a2a544768acf118e231438e871b1a65364601380251b2204b46dac94b121a265c6af4d91956e34b6014802710d22aac6c88d2d12f126d64da843e9b2318ec6c886591575364601480251b2222041ec8aa70efe099a6c8c029004a1ddc3d18d909b6329ec4cb4da7823a009c0128da706da0dc46cb812d1296253c4868913132e29bc6d84db38cca18ca6d8cd5f120e2b4a6d7c78710ed36b637f86329abf00a40138d5e9b2f365c6d24d998bfe1e84194885e9b2f18ec32c8abb1b3222041ec8d969b4f04746d38d8107260e84555886915a536ae4ec8da994f628a26d3c1211ac2369632d8ad29b471fd403d4da194de367e512894e9b3b23645694d89957e3624073865b15a633b64338ad719da366e31d86551aa22b1a534c90f14d1254e53989529b331e8c6cbc23b154d36265578399023a360601380251a9604b26bfc6670c65352e4a5890d13f235a2697c6a50d3933b64698ada84bf3564563411f94ea255208ec1b102b6039c08e811f04be34bc0788aaf1b122adc6768c9d993a125c2458adb111e2aca64eca9d152a352c56b88871112220c5618ab315b61064463838b05fa32726a5ca9d152a356c559888f1126) (ReplayFast.packedGroup 6 0x2c9a6ecc8c10d3a33345a14d97969629e44358b2b10ce2d4c05680ab1bb211a46cb84e71bba245c52b8a831b7e2d2c4338b53015e02b4055808f011a2d6c46a88d7169e2d1c41a880f10ba22fc4548ddf8db21d3a6eec38d0c76343a6cbc88b1126365c5ad4dbf892236fc5994dd9815a02ac2714a7994f22d1c5ab80af015a01b403587fd1bb22d4c43c886111ce2d3a6edc0d50c2137665ab8a791baf238c5a34dd58f26374e284875c9ba30cdc47c4a7996ae18ec5a580ad14f22d4c43488790ce219d45958d4516762c8c5a787d50a121e3c06a8db99a4a1d726c0c6210c26145c27d855e94f336e453c48fb8f0e2cea47cc8fb11f129e66c080af01561d3c5a58b5714f21abc5a187031b1323345ad4a798db218ec53c8b3f0cca362253cc63b14f22c8c3398d899b122cea6e7ca651b4b245c5018d9d8a42188253cc8851b4a36745958a6514ce245c4868a0313f228a453c87d50c4618443af88a701e2031c10888e508362cbc59b8d87876e0d926c0cb4b16ae221431d8adf153a027c03680690d4a1b5c6c08b531b4e2cec3398b231b721f546c3860f0c22142c28180d3019636745328a67122e243452b8a2914f221943af88a703fe0b146354d9d815a02ac43b88e5119a0e341d08d9c9b9b366c5974d87815a02ac4fc8d8713f536966d280d51b6b36d45374dcb90c22d3a6dcc777015a35143c68b4e9b6b34a43084da78f0e2d2c31d8d889b0301b40348d809b4b02b40558877071a0e9c1ca88cd1b3b2cdc5978b5b1b37125c2724d9789222cca6c9c0d506b1362644280ad01561f54284875d145228ac6c3c90d121e299c53e88a711ca106c59b8877071a139a6c0c63b169602b4352886710f21b5c5ab8d450ce21f545a78b3b0f1e35ee2848d798eba348c3074d6f85260a5c344868702c605a42b6856918d5278653989e09adb13d42d185129a7f0d6c1ae838d1a7d34c622e8d309ac30efc1c14d5d83da1b343a64d579186231c24d8cc29aab16cc03d86cd0ff935466a78beb0cce2f9a6a7c66b0ce22fe26a5c5af0a25352605580af167e2d1c33387509a8b01ac03680af0ffa2182696c79717e934861d48049025934463be877f1701342e319854b0c7134160e081cd09c5320e3648c8299ff175c2e5885e99db229c66cccf114ed32ee41185f510bd327624b88c698f70f5c0f78156953719cc3a84a93997621da516c7070e9127760f78cd8913b21dc44e89dc93cf0ca426f49dd8c8235a24e0c86105f6215a4dbc247051124461248386914b29544ee489f8e0e14bc31b489d9a2e299a44dc91314dd130656984c1114a0e34431802b0052009c44e88691556219c02f889b15ae28b41ae889f122227f430a489d90c600ac014802710d222045558867113618ec56b835d0c2622744ff8763122628ba452c4c115a6218c014802710d22aac1ad889b933a244c4ff899b122228b40158029004e219c56b876311361852260cad3114a13024d6cd170c2d24d65138809122e2a0c45f48a5926a1ddc1c680e710d2017c5558a27145a245c4888a3313fa229455f8d690c3a18fc55d87a3154e0e44557877112e308cc1c348a581ce24d4452838d12e22b1c4338ad710d22aac6d38d51155e2b6c1c88aa7119e35ba4b8c05f145a24444fe886915560e346bd863d0ca22afc55d8da70f462abc1c88aa6914b18ec4528d68926b0e340008aa3110221a4433867515562b5c563893511ce2b3a49ac001154618ec33a8ac711d62adc49a89ff122626741c680e711a22b6c4b88d4d155d25c61c68029004e0cc41c8835d154e106c21483291566124426f44c189822b4a481c91714661dc2260c001154621a455589ad01ce130455b89710052219c56b805f145a24444cd89031abd25c60738029004e2204433897115ae27fc489899d06b6240e66b8331156636dc55744c1935a240c26048a5914a27f2481c029004e219c56b843312060d7a260c881098219d456349ad87922abc1988d6c92e318ec6b44943903a230a481c99b114b2444516805e8b732a1451344c394d6281a1b9cc870c41097e5428a02823b3344513405f8eee3722000c0e706e62b4c00080f1155e353c02f40619262293c4e0405f800203c4557837315a603bc08e80e704be2adc02f8adb092e240c1c2405f80c2017c54d8029004e009446b88cd15ae21ac5558d6913f227fc486891312962674096835f1a0a077c21f896107db29d44db425f86e62b4c08e8029004e00944728ad710d62aac6b489f913fe2434489894b133a130c09640ff8a421db2000c37315a6039c55f800101fe0e341d683a107662aac5578ab71b6e355c5598c7b1a2103fe000811d06e62b4c55f85b9156e366c4478883111a222c46a88d715662b5c5618acb159e2b1c22480038fd21b0c4584001957e0dcc569811d00060fb455788a5156e000456d849704bd0006073811d06e62b4c55f800307da2abc4528ab7075a017c54d8027004a00045498943121a252c09681ad11ae03fa4a1c9971a0a2acc6db848b12070efc1c58aa704663522452c3ad0b73009c01288d90b710fb61b98ad3075a0474014802706620d6c4cb890d14ce21dc1b9877b15a5000e1b98ad300062abc1f68ab701ce240a07fc0ff03be2504539895e87db0dcc56983b3157e0474013802507da16e656d8d4b025a07540ed8ac70e12))) (q (q (ReplayFast.packedGroup 6 0x2d5c4668b528f3301b403487990dae1c0c36a47998f322d1c718813d10ce38ac5a98e4991da2d3a721c38d1b2d37ce5058a251351379e5028a7b14b1244e11d8b26921b148428488fb8c42321c3074799967e1b6435280af01521cdc47d806b0f322d4c59b86411226241c5328a67122e243450189f90c42183c28b84fb191b15742908b3a922702ac054838d0766055c59147999c622cfc0358b530c8223ec36c86a5015a02ac03680691be62c8c7208e430e06373436a88770f322cac06a8c8d0c2203c44ff8b2f1226125c4ce84e3083611246f383588f331ddc05780ad0156116427384e307962304593885f0f31390e047808b16b61c943618e3e9c83190405680ab14ca299c48b890d140627e47198611165e035459583b71b86139c5ad84591c7f23345ab4e31967e01ac5a9864111f61b64352808f011601b40348b470e461b5c4788b371be62c8c6e68e3114ca299c48b890d140627e47198611165e03546e18b2a9b9b02b4055838d07423732718c0af015a02ac43b877711da2d3c42f8861118222bc2714df38c8202bc05580a902ae05441eb838d018e2c9c30889f713f2245c4868a0314ce188443b85170eee1e6c718406b967e02a447d80ab1be6055c59186430db21a94056806d00d601a4434886716562d5c36b86d501aa1c0c3088b5b13ee245c5018e33165e234c59b84e71b6e119271ec443096137ce47d8b3f0db21a9405580a900d22a841c68869165637cc591815107920f7406380e3165e2c9c00e8331167e02bc054808f15c601b45508513043e0d6c4ce891313fe184431f8e4116750dce1b986109be721a4595838d0c86035430889f713fe245c4898a03133a38cc59783c3078e2cdc593886716ae10cc10f835e991f145c2ae48fb81ce2cfc36c86a5015e02ac0548e3d1656323c5a986410c46323450180c701aa245c59189f714ca0564307838d09f621dc3bb856511f5323e35286d91c7a2cac0738b3f1be62c8c3218c8e9be72cac05580a900d22a846f981010792038c0ac4df381ce2cfc05780ab0152022c571806d15422cbc08a8331003a02fc0ac838d07ba2c9c6f989a91226282c31186290c7e145c59d85130ab938f671e8e3f10d22d4a71fc0e7167e19043118a03122e27dc30784fb1c7e00747218e478a122cea722c3b51c6d390e05780a9011e2b8c720c5370ab938fe05580a901162b8c08881150776056271ec0e7167e031c4348b530c82323271dc8770c4638e612f8a649c6f1e6c43b4e3590be2d3a3ccc799169d38ce07886229c63158c59d489b9416226c43b4e2f93ee03c4716c9171406188a6c0cd8106b138ae05780ad103a1fa442e4e298c7602bc05586710e9e2cec3528e278a12183a712c41b06ad388e381874e9c4320043b64d8184be2652487c0af01522a0c5448917121e27dc5038d809c3f145c2af4e1d9002230a70dcdd716a538665338876923f019c2b789e1123d385e65e875e9c2b1dec6ee4e138b161a624e5c885114d245648a89ca9c23203c3b64e0f8d6e18446e0cdc1114d38360788e0b86720dda624c8a7189228aa704c795164d381e407876e9c0b0edc27345078a0e1d72701c7d5114d38060788dff88d60dda6fecdf90c1e18442818df49bf708ec3b84df98fae142c3ae4df793422a144a44dcb815e02b43e787d11b9537d656f8a9d013e032c0698c6a9be708ec1bc4df191260ce44324ded8fa21e343ae48fd94ea23f263ccc79011137a619883769bcb1eec3db85950add365e05680ab074e0e546e68b369a2b03441ac4a7981aa184a4cbc8f1166d04f631d8b4b015e02b40548a7910ce21ac5a98b2b1a2a2cdc1d3813d0ef621dc5328a67122e2434519899713f228a46cb8b5b1bd22c9c4778b4f1bca08446f68dd516761e8442f8287100237be119876e9bdb1f3c3ad88b11bd71a943074de5815e02b43af8ccf1bca1f3c59d854f10c137a63bd80af015a022c034821f0ebe1f3c3e88b4f10ba22c4400876f046608ec5978de91666128420988c70716030c34981809bd30e9c199841d06ad379e1998b329bcb02bc054875f0ec2333c3e884fb16762d3c3d0855e9bc720044624d9794f2219c5a98d1511b22cda09eca7910ce2d4c68a8b37027a23645ad413d94f2219c5a9886b1656345459b83a7083601ac03484630c7622ac6f08d9714ce24344cb8a65122e295c5198a03134222b45a58adf153a027c5718aa1027a11a4204840b09422cbc198837706ea0d641ab8ccd01ce08cc063821116860314107869d00421c4c2748b3f19f232e209eca7910ce2d4c4358b2b1a2a2cdc1d3841b0c7622ac6f08d9714ce24344cb89f914ca245c51980af015a023c04688c7118a2004417876f0eda21841198de316761e84593821f04760d7c59780d507060e2c09e8b229bc714242908b3f0e261c245a18b470d4e183a6cbc3a710ed345653c886b1656219c5a9863b169602bc056808f011a365c20d88ad115611245998de11a2a2d6c46a8b4f106a21726eec8771bb333c45324dbf923e019a68ac8931bb2231424b8dbf165e295c1ca8d149bb30ccc05680ab1bc6299c48689971bb211a46ee4de39bc6125c4838395165d378e05680ab09ca0e3443b4de1815e02b43bb878d1b9537661998893015a02ac4cb89af14b210040ad8dd91bbb13941c6835906ae035410f8b2307ae) (ReplayFast.packedGroup 6 0x379e6f88de71c653a5600282669ac714843be88651ac61db2495ca73125539be68983569ccf13d42c54dd78eda04743ae4c8d90ca379c310490f9342044c30c8a330d8630c45a38b5300d61a94646890e9263022407d8931149e251a646cb5311ae23b45ad8b4f1c5604f2571c33306ad280e1c68ae31cde2cba4fcc60f1a461d82487c77b015a02ac054808b00d22a8403688d716b623c459b890f164627e45018c8d0a2635b400e86a302fe124422484e29407375c073862493f328145018a7b150a27e453286111cce21da6ebc0ab015205440ab80c707820f341eb8b2f1656375c5934e9389420e2a71fccb306e934663bc85090a7e34643074e35885238a653e88a6991b02bc0548517191937f63bc875c94672684035806900da1a9443386d71bfa2d6c4348b2b015e02b405587510c7621e433a867116462cec06a85210efa18444fb8a8514661db46de88011c6937f605780ab0ea2230c09e86711c52200440e8b3b13ee2d3c3c78c6093f729ac4fd4da79a461d72515ca6b145526864d08b5310ce369a6ebc21f19a9369e03580af015601a40368da70ea21b5a6d3c9a116a62cfc034806d0cce1b5a51cc77f1cd5276e53e8a6b13b5268659f89a116b628e471f4d1b901e397251ccb3f13422d6c08986c31d0926ae4e689aa9343044c0358da70d861dec5a38653132e230c40088c7092e2cbc571887714da299452a8a85147226843b68d1b0a2e039c31c4da796ae375c6fe8b4f00d602bc05586a50ea2230c332881d1b4e2cea748c8e316ad3a3e3ee8dd29bfb37f44708b569cf30f5c26e4dfd82261b0c6fe4d1b918e2b8c23484911cf1044e03580af015601a403681131a353a362908e8b8c421db4744ccaf1411244e3bb879f122533ce6798a5a9ccf031c1c681589bfb23b45a34a5394aa294a489c9130edd352629085e50a7d346e3a886d0822701ac034806d0d4a3a243938113167e3524332866916a61b5459d8b231d0e37f24ffc9ff1a360d6272ac8d5169d37f631d8e549b2f183c549ca9313f128a63e8875e822701b4034811316a6219c36a411396863a24035806900da1a9408986ef0dda1bc45ad86d51452230a671c37719720dd2571c38d1b2e338c5954a298c7602ac0548ae30ce62cec3c38e67071a28a451a8a390a4229ec52a89f9141218446fe86249ccf2cec72ac7871c8321dc706ca6719d729ec4fc8e26925f24bc0444ae3900221bc30c863b15be02bc054809f153a2c8c33e8e8715c62cdc4778907169e299c5368e2b0ef629ec52a8b4b13f2296451c86110c1e33343b6876f019613ec2758517040600342af89010f42298c593892f04720222487ce87015a02ac4874ae39d0e18ec05680ab0ef6243e6da88771656299422c8a8509c626844874a29900203fa487c469092e12445978e0d166522be290862482273a245a18a2916b6223474586190c76022c57186a511aa23644668b4f166e2d5c72a8673164622bc3bb88771b6a39045958ceb022522be05780ad0156218473388af1002138c23488bf1512243c53580d5140e2cac7198ceb165d395643786190c762cec33e8dcf1ca93a2e5148b5b1d1218ec3528e3f1d0e2c8c339890d16753a1e1d983a1075a2cdc5978ceb165537f606380e7029d28a66fe877b145137f6744863b00d60e346cb8b2b1bfa338c5978e6f11862cdc1d98b230ce63a1c59d4dfd80d201b436a4a299d122d0c31d887714ca2a14501862301ce18845338a7b14b2290450889f9145201ac56f809f153a1a942908b3b0ce62c8c7198e41165e2cdc47788c3118e2d3c400881d09422d2c6668b33112235bc19f8dfd0fb21eda744c06900da1b42743c8010a4218845048a5514721df43b64e8591ae2d1a741c80110b917262e489a0944728945114e81815a02ac24b8e7f8786139273ec0e70c4539ee25088c49cf3382c5994e779696207442e4e75841a0ac2739ccd114ed39c649683569cdf02b40558d9a9cdb200c3b64e6986620d5a710c46911891e6628b8e208e6f087c3af45b98b722682035c06d00d201ac39b87090e261b4239bc7990e6e39a45a34e6b843e1d82734cb5b11ae395a733c0af015a217a732c8330f89398e3e7875c9cc3183c66889f693a7274c0444e5f81aa0d6a72ec23b0edd1cde3cc87371caf219c5a94e538662393611d88650ede358e6b18a589c132a244d2ca6b13492a0e5448a3794d628da52bc21f06ae344c667473796b601ac37f8b43111a1cdc3cc86d91c9a2cac46c8b3715062cbc1988dd90d4a1e645ad806b0dfe2d0c4468e4d16561b6439b88d9166e2a0c59783950662394c5918e550cae2cec70488d5169e395c3d08b27043e245e4328a57122e396e4ca8a271cb30d6c30587609caf02bc056808f011a218442f87e91069382605780a90eee158c3178c7b1c11395605780ad015621dc3bb88d5169e218445784e707ae3822729c65b1ca303543088e4b99e227da541c6a5015e02b40558e4b1ca22c8c32d80d51b6a18443bb89f7122e2a0c46a8b4f10c2217c457880109c611a445f4e51815602a4727c1090782055a6dac65b01aa36d443b4e4b815602a41c683ad1c953936435879899c702b4055838d0736338c59b4e4b964638c6084815699d702b40558cea8f3301ac03680690dae1bfc36a406b811e022c3cc8b5b0e461c9439b86c300d6)) (q (ReplayFast.packedGroup 6 0x239c5b84f338bb214da798c887110a301a774c47109022eb2737c75d1c1f1f546104dbd90061ed26adc1cb02fd2c7e3ea875c96371f743ea8c1a962f2e446fd8bbe9627025c3914b0f812a02443914b0b9112220c5e94b07839e0442581c8031821015e054805695ff2b145c94afb96d603c45d94af782160e12579c88711122f1a577c32d05b20b343e34aeb949e191c52f4ae7939e1aa45274ae180ee05fa56cc7c5150a1ffa562c21f19ad2a6619983a3043e0d5a54ac58709f12a163e282d30f9929ee10e875e94eb1dfc7374a738c7a383a486c63f121929ae3bc8dbc80432b440104a5f9582297a52ecab914b9296e5588a5a94ab2b6452a4a4f9592293a512cad51449286e56e8a1a942b2b3450a4a11957a2842507caad141d282e5528a0a93d32aa44f449e3956a278a4e7cac5139d298e2458d5a813b2a8404e49cd953e273201fc02d007d00d654b80349387008c4e14a6180623ba202bc02d00ad014e016805280ab00b402a404d81420132025c0a10095013e050804e809b00dc026404b806e012a027c037009d027654c809c8033006404e4017802e027200ac01501390086589802094bf2c0c0104a5d95f6008252dcaf30041295658d8020949f2c2c0104a25962e008250dcb1f00412856587802094232bfc0104a0f95de0082505cae7004127a6575802093c72bdc01049cf960e00824e6cae10041024e0498020812302440104045808a0082021c043004100fe01f8020806b00d401049c3952a008204ac09500410106020802080cf270c033400d938600324c7c9c3131d25be4e1896e8113286c04449bf943627a2484ca4f1211241652789049203298c480496d94c625b24a2ca63128924f6531893c923b298c48e434394ea0d0a4d9ca7513c5260653a898092d729d44b549af94e626fa4bfca7312fd2506539894092b729ac4ad420794d6081a4c9ca7b1421264653d89ae92532a144944989950a283a499c9cd126506f64e681bc817b273405e4967939a26ca4a8c9cd12a113c651284f0924b28944924965944a28524b1ca2514150b2e52a82ca90cb2984432495d94be21924adca5b10c924e652e886489e3273c278434393220d0a49bc99306850b2e4c482ca840f2594103493392ce081a494c963040d06f64ae81bc8327256c0c940bd927202f2492c93701790226499808880cf24a403349239246019a484c92500cd0036484800c920b2414006490192020032797c88519d935be4498d6e80c320240304a578f2e295a796c77d1af532e601c8cb8989f00ec6274e8f8f063a3a6dac3ad1b69355e0228d569a8b02b46a24eed87ba3bb2771c3dd1dc53cae1e08eb68e6f1dfc39b489d8c82227207ec03901f90c5605283148627029418941df8146077a0eec0a303b90c460528310844700a411140fb807203ea122c03b048914a601e85288bcf029c2f3404d804a0132025c025009517ae05385ea8bd3029c2f4404f804a013a06cc02701b1331e4428cc69dd30b3c7744eb5815e3ad26a5c0331a9514de02285368a6b011429a4533808a14ca288c0330a21015e01f80568c0302bc3004605815e1812301c0af0c05038601780e081c700bc071432d815a0cb2195c0ad06550cbe056832e98ab236c62a41f1815607c20fbc0ab03ed014e01f805280ab00fc02a41f3815607ca661c0451985043e020810e8223010408842538086094a08ac0410229039601780e4846300c411841f5815607d2128c04304a109560218254849f010c12745138066144a287c0330a1d14560198514845f00c4117422b806208aa116c03104593b5e0558ed69dd700bc7754e678b46399a6b6c0331ad93ca63278e329e4f069c36b8f2580f2119a679c86519e622fa791c05102ad3c862c286989e3f17b42ae4f1d8e9e1d240f7867c9e3707b42734f1983d2139a78bc5dd0b9e217a78ac8590ba22182789c0510ac53c462c285de9e1f011c1454f0d87263282522ca5514893c2e02881589e131f04350499994d62662520ca7b14813c1e0ca84e09e0b072c2094f038bfa1d3a780c7eb0fda01ea77fc2a5082124ae49580889dfb0b4c15842f385e60bc41ba4efb81a210ec1ac492780ce286c4934ef98dde18823a3c74710c13bde42c85ad10bd3bd60e284e49de707b427148fd91fa0032778c2ab08213bbe0f484e0940f29ac50386229ddb1e8c33b88809dd703040cb80e29dd3082c1174ee780a2053a772c20d08213b8e028867702ad3b86108823305093b7e02885649dbb09043b7406190162034044806109113b6e15684109db314b431a4ed7837e06540f94ed5832a104a769c7a30cd62202768c7a311013b3e38d88c69d9b17fc42f4ecb8652112426f4ec9846631fe07383888ff31064208819918fd187e30f83788fef1fdc03c87f89ce739cc3b74ec7867212042004ec580ee01d43fd4ec381e219343124ec186020ac275fcce506ad3af636586cd00f53aee03b807908c53ae631e860e9d6f125408283849d6b16b43004eb3872e3ac619c8eaf88d60dd252cca7b14b221926d5cdab0a853ab611d8e3f0ed936460218d909d57209425188c49d530c7c753c82510bd3a963288e269d47087c750c50913f13a7e25488c69d3b0ccc1988baa999b1424666875d194a297274dc4a91d331c744634e6f843e39bc39b4e97962e02726f8c1cd0c71) (q (ReplayFast.packedGroup 6 0x436652a90d791c62b22741c23b1eb6268c4d38da912f62294657875d04d2151c3b787cf061617847414733843e1ccc1ad50d5935a28d2869c0130022003c3cf8a3913d1422611d9088a1a3231438e871b093202727f0c02f005a3f82867c6ff0d3a41a46d650cd92ba258c76150cb8a4239b26c0c64301aa360471950c98fd21f12863c491118d43163ee8020a187233c01050c180260044007879f0f3a27a452b8abca17f3f5c1108219217b035c85dc50b0a0631aa85cc8e7004142de31e8e33190e3e4285ac105029d42ce2998638a16308843af50af80ee01d43fe50ad8c4a42ae7448770a15325542a244bb847603c4290878b00923b0c5048a0d12f625444d58269025612ec1bd50a78f3a1592230c5250a4e313222fc45f08c201ea852c377214726ac43250a18d4e3e4284fc64314f1427632180d513fe184a84dc5ff0ac542662798536a12f17fc3a950959346221c52c5093946a1dba848c19b082d423e3218ddaa11b0ddc64bcc971345422e20982d10831018619887790e6e29d411d8a2708663344632876f06f20dd40db8060a11333443b7508785d6080414c50858826105c17f8efc945340ec514508386ee0bbc23a892aa10307140f8507f8942104283ecc51112a2f2283dc50920f340ec3ae5077911241d66288bc8a0e72d1c00b8015149d41c634e86a3034e169403d4c69843231a2837c33514b1419e01e892120cd41b66ab8630a0d710a43578fc2a0d3071c08750678b8606ec62542ef86ee0bbc1bc506581920cdc1ac5063802e0064020506183de0562516c5f71459417e331864d17fd41766898ff0a0b717f43a95059864e138a82bc32710b941560f784e0a0671bfc819505399ca0d62828c6410c4507f60fe82b9053536866d08126a09f130c312504d85ee0b5c196504b8172188a4edc9db1f4918260f78f9281f7033c30480faa0931af435d830c9f270f047c950479c96184a822c1ef0e99364e1d28d92a087172c30150418a9213cc287490b8f2228a237dc90b0df540fe20d8ae29453087c514503d8e161c1c7d3483b9076099281dcca5127140e601b803b206f087c13349a1815602bc4d0874e9f77087c7dd503583de0f0427050318a0a14fa035d031015602bc03587529c9f07bc3348e4ea0673574361902b0d3a079c0bf80c31b5940c605580af0ea140be01e80390c4940b6135826705ce0c52815c6c30dfe1d327edc333084e3f6a639c3331f063eb41ad8c731b7d40a628587df1f45409e3e8875ca04b1ab4307502387560e8c5f0502185d20bc413440fb81f6188a80fc23b1eb5407611b876ea03713d42d1850ea033148429f5017923a248a808d0110a7d405605980fca0270ea46c9501184be275a68ac3a91a2a3e0c490500f8ba6162a805d00b0d311aae35581630d1140360248542a017072c3505009849a0e0a633cc671eb5401e7ce8c4aa00b13dc2e98532a007084c1ad4d158666109c68a50018c76194c6188f8916e53ffe242848318953ff60e287229ff71f9453d4f7b86723dea7fcc5a10c013fde28285469feb2cac00a8019002e283a7f9c647180505b61e08f84817306c405c816c9fe31dfc3b04fef933226c27f6c01713d13fae00b8a249fd302cc3114fe7864e21827f2c80f18393f8e0138025000204a27f0c10902a93f7e1098c6a9fbb02e43114fdb81ae0d727ecc66f1f113f5e06786109fab32bc49c4fd38b8a1882280c92b0a02312a7e8c0d3025914066df850111f93f3e4d98c4a9f9b1b943114d21901e3042399c99d1b3e34a44cd88a501aa195402485091c4e348439985469f9708341574fc987b619bc79581090c660e141c387110926005c1274fc7809a099a7e2cbe508d62efa7e1c9ff0c213f066788a270ebd3efe652875e9f7b0d446674fbb814202941354fb985d20bc41324fb791621a747dac41b02b61002280c5010c1d3ece1ed83c316c13ec628486169f5f19ac2b24fad8666109c7d5c0d706b13ea60e284e29f4f006400a80429f4b01242a34fa3843e1d927d0c5d51ccd3e7e2848b989f3b1ae435a89209f370eac7c1c3331f053e666b38a989f2f27ec3074d1f81aa347c7c84f958f2e333a7c9c10902a53e4632a8dda9f1f1f9c7c6c06714993e2e2ec8f2b0e413e2608486329f0f08e411b8c4c9f0b04241c24f83884a086c1ab4f819362284c6b783fe9eff178429f4f7d8c7a18fc5f54f7b89020dda7bcc3db00a50c36242848318f10b2e10e841f061a0a4c1654f7781ce0e127bac16918d53db64c98f6d0d112d0e5a18019002a005c4e74f7393560dd27b8c33314b13dbe4c48a3f1ade1eda7b6c623036229640b583351202255a165c7d905953dae4478895181d3da635a8f678a16183a7b2c61113f6284a7b1cf6307620e9c5bc4f6396fe0eac5cb4f619ec20e7c1d58b929ec32de41ca8b7a9533107454c4f5f911e22345e34f5d9eba3d7c60286ef17f13d7e36f86e517ed3d7660c8c030db6303a7adc33906e93d6614f87c89eaf30543548c0a9eab1c6c38e80189ea7173c2ec85629ea30ab43fc4f4f90061eda7a6cf4d16f60ed45b04f4d87420e7c5ae4f4b8faa2eda7a4c1cb03013d1e3ca8b909e8b07140f94f4386020c141074f41855a3c043e34f3f9e021f1279ec09b0baa1f3454282ae9e7722244428bca9e7317642ea84f89e6f011402086349e6b) (ReplayFast.packedGroup 6 0x28c4496915313d20e4410f835b01aa2a9489f8aeaa2a7004c008800f07b2455a86cc011001e004c69e8ad510d2283c5738add21b22a941ed9153157a45545549157a1ba430a89fc675227d455610f8f94a2a70f6c0098011001e19dc86190f58f3a220286ccab10022003c0098d3d15aa21a45078ae715ba233c56890d915520f6486ec79f21bd436606a83930662087c11d877f06b6266c4ca8caf18ca1dbc45c83749a7b2b9c56e80130022003c69e8aad10d6437269ecab115ce2b7469e90d921e9454610d8920a29f205449550f58026004400789e907d223341ca8331043e1e5446b88d515922b4487a887714ce36a46d8915106b6453c1ab50f58cb62a940f790f4a2a3087c6d4875ea29f06342598a9f00460b2421f89bd124e16743b0514d816a05aa86ccae715ba233486c514b890e03b41bb50f3806600b42ff86650ac943665588395066234f45738add002600440078a550892436450588d515a2452c8a686c321e5453606a865b11621fa4566888b2291452e06a865b0026004400789cf111a45264ae886514b234a44968a670c260d6c3ac8876a28f056c209514581aa196c54f80231b6a184c0c8859b228710fc895c909137543665738add07ae43cc69e8449005e00b400781ef20c213840a78669091e045269ecab115ce2b74017802d002600440078ab50672120486c8a55228628944358a0f1a7a0e5455288d7159207bc8958aa907ae41840a7863b0ce6039c55e83770f261722895c00f0022004c52a8d3d154a2b74512886b141e0e5446b8ac903de223c19c87952256377487ac033005e00b40098011001e18ec320865702a2297c50885ff21ea157269ec0130022003c5128a551a7a2b72895c0130022003c5128add1a8323540104d3d87420044007801310d6283c24083390cb6035446a8ad11a7a00b401882331a820d6c6d88a6710ee1ddc3ca912a9a8308cc0168031043e2aa419482870eee1e8443b8abd14ce14246a05143801e004400990d92283219c52a513f87b64182898c0130022003c33386750ce22b045058abd213b142484e50d9956a2b9c55890d922622ab489f886915a944fe57388cd15b944c656e80130022003c8989137919a2892898d13108522b7424083390026004400791370cce19d45608a0b227b03c406a908ca26f44c456e8481067244dc0098011001e0f644f49131067244ee562899518ca327a89bc4291102430456e80130022003c8615061805e00b48305131805e00b41c68393072a2a9456a912f8cea418286ccae715ba2bae4688ac895cf2ac40098011001e2bac897913114aa44dc23484910932126c04e87170e1a273c573800f0022004c52a8ab511120ce436c8a9f152e008c79e8acd21b22b544348a0f085244e64ad8f80a26f2bac462513589da15ba899c9ab06f14366007801100264362898cab12262004c008800f10d6219c5078395144944c65588aeb225e434456086d900260044007886b10ce23145078a2508d2124424c849b0662190455a809d0e2e273c44a8a59191a268c53383750ed31da443b512f95d6230a896c8e100414486268874c985f03e43114aeb956230bc24d8aeb21ae2ab40098011001e44845128ac910d6238c52a4e99921226ec21e4aeb802600440078c2f09362bac74c8a5ea24f05ec89386a2a2572aa41948286a2531c6446351278f861062575cab115d630ba891c5211d85435e38788c695d718640098011001e448451283950662126c037802f005a01cc8918aa503c6231c3878719039e2bac0a783d713d2435c52a86d10f2a087c43b8a671b5236c43af83570f9e449620d88b0a247004c008800f2242289424d88c70c9e0e5436c8f291b8b258c6e251218936004c008800f118e1b6438787190e3a073c0e28ac915824484505886710d229545078ae7216d28a63c88a28a24300bc01683db029d446e06a906aa233126c46351138f0a444a617cab1185e209418082fb060a20a456691212232200488d51218026004400788851126295488f89e2a2372ac40098011001e00843bc802d0062446c8898a59144a2aa45338283071a0f5c43b865b1415447e248911d8892104288cc0130022003c19c91190922278a617c09d104e2b3400882550026003c41180210bba20045588c2f15aa231c2488ab50672224c88dc7d10ef200b4018911312b6296483c8aa914a228d41ec876d05121e8c1418abd061614ec4204c2f813a177461788c6a233004c008800f06720cc44f18aad2207110c2084c2f813a209c411807300e2004c0088acd001e00842e885d70bb617745588aa100de124455a8c2f0672224c88187d10ef200cc01680130022003c43586a3141e273c1ca8ccd19e22844532855d222f18ec43b511586a221da889c8031c99444617d832ca21f1a94308510d8c821842885c5970b32183a884c191031a1842883c66d0c6544161eb8f44a207238452a504383de1d343a786732085440638188c6a1ff092c2498388a1fb08842178356a1f7239452a50f988ee0dd287bc7951f8143d63178750a1e7235c5644fc1843e3f02878c1ef09c9437e016803121bd43be2ff8564a1db07440e58414a1d71c3466050e9805e00b40f281cd029d439e46288c7104a208c872c70f0139438e46c8a24a1c33f8452f50df86520a3286ec8cd14a9436e41288230139))))) (q (q (q (ReplayFast.packedGroup 6 0x45fe0098011001e008425988dd15ba1c246ac88c322fe209c8c151c7a3162972870c63b00e6004c008800f0cb218fc8708aa4a38b01247d285bb0a85470e0e38110a38321143a74d258f2e142469291a8a37f10bc110835ea37b14848ddc6db0c4146e607791b8837b059c23781bca3731bc431151b3806600b48d951b78efe1484284900ca36b17fc85351b38aba15842ff87a6a33f01248cf51b1883a46be1998a74a35b01cc0088097021a45d2068c43b01a20d7a8bdd17b118946ae3d090dea2af004c008800f22ad436686c824e813b01cc24b8c9d013a073c1c2409d80e6125c64e8383118a0c1404e50d9860a4362869c011001e004c4348a0f157a44fc505850901aa3494009800f002221a4507850921a600847479140a353087c66751a789fe1d8254bca9700460cdc19a88f8a307460c03951a58dde188a8d1c1db024d468648c804aa33f146c2a150cf80e612844628383118e0c14867519d904e230a8cdc6db0c454666039866f1fc1465e29090aca2f700448bd409d8bba02728cac50923271adc30751918d3217743e2518f904e1c5c465518d892e439a8c5cadd2313125c6ac5187878204246db5185821219a46d65183894e12a404e518180e6004c008800f11de23544768a5d15ba2b2464e8497219e1c3c38488c5060a0e0c1c583c1022145fe039806f1186231c183882f095217440f88750a2fb0c0c127517b860a093a8bcc3c103de13728bbc0e71b6d45d6127838aa2e7079c3a55171892e23128b7c0d5141545b619e8a588b7716ec2f5516b89fa31aa8b4c5090c2543ee43590faa2cf433c4644ddf83aa377a8b1c5030c1d45863528748a1cb221452c50cf8e1a4392573c6431c652ab60098011001e196c3208aa514be4584384916280e701cc5568ae71572004c008800f10d621a48678a54a2cb1abc30850ef819e02f2852c331071e11ac44a90a495430aac20c4073801e004c008807315922b9c55c88eb14aa267647890e880e726745528ae71572004c008800f00e6297c5508a5521de2b74384916111d22b448b1d0db11854586334802f005a07940838150a1df2b9c55c800f0022004c55090eea1d3219c56a4f7390ca08ec7b94aa195ce2ae455090e395ba003c009801110ce438a86cc2fd0f8d322615587cc959b0c1c2574aa1933a2a940078013002201cc52f86690e12230c463830710ce28945668aa1026e041c86c8750954319a4550802f005a054431b81e519852b364ce8aa5001e004c0088ae7157243a486d821791de0082039c07310ce085a558c2ab1911085e10b8add002600440078a5515622224442888713c628544e787031186231c4138829094a0272558cae7157210cc03980130022003c4ce8aa50c3219d456683dd13d22ac48acc331071e087c8a8cd3906ad085e0098011001e2b9c55c821721df234c52a421790ce01ce558899d154a0cc45738ab9071e004c008800f144a1904039867321de21dc5328c650a3a085c2dec47304860dd228ec331071e11d407c8376842f2b9c55c8ab1071e004c008800f144a19044ce8aa500e619cc877887714ca097c53688a5157a2a7c54b82171896147431085bd1fbf142429f43e184363f7a10bcae715722ac41c78331002600440078a250c82267455280730ce643bc43b8a671b623eac532825f14da229455e8a9f152e008c1f08919123a24ac28e86210c4a16f407b853f0a0a13f449188fd085e085c1ab4fab88623eaa1f0c64110ee299c68b8da9153e008c1f0842f1242141430983530ec143be3c38abc87c3190443b8a6714da36c4452835906ae033c54f8a97004643bc47e8213042e012c1f050ef953e008c27e85190c1e14fc2a1859922a2012a7fbc6f70a3a18821f0c92122163fda039c34515ce26745528619159a0f840098011001e28943208ab106622ae41c7807100de21b4877887711de23645338ad115ba456455a846300e6273c8afc89514b143be0098011001e1e043c98ad1142200cc01687a121dd433e4728a249c2723a40104acd805e00b4007815502b2070408a499d95ce2ae4558838f0662004c008800f133a28948678ac91c261a94566515d8a062402566c345157201c403780130022003c47788d911ca2b4456e8a55159a4564231515ba0a621da8acd0eb1d56027425290d6959b004c008800f00e622c44e787e9159a035432d88912291384e0098011001e26745128ab1068a2b9c08b83e306622ae41c7802d0062035432d8db50c221ddc4fb8a0118ca24b41ac835b096e0dd4119825d05122aa2039c7030d86004c03988b111861fa44118e12a2a7119c20950f39122257286cc5d10139433e0098011001e26745128ae711e22ae24cecae71572003c008801310ce29544ce88eb159127fe06a864313fe376a4cecab1219e2b04078833115ce2ae41c780130022003c4338a550866035432191311b020d6436c899d1a52367c6ed81270d4a07543a650cf822e004c008800f0cce4364352886714aa1abc86789cea1b32b9c55c800f0022004c4338a5508662ac4198838f01aa0d644ce8d29002600440078d3d142223a45688fb18f3a43ca69ec6591f612b9e0098011001e34f456a8ae7228138be3218ddb0dde38ba399c0d50e65424e0948df706f12bae11d909295cf004400780131a7a2b544348a0f15ce2b74558833121b2) (ReplayFast.packedGroup 6 0x2f127a0c5091b71003e007907088bf003c22f4f3f801e40f279bc00f20c53c060078fa69d7b003c7a04e23801e3d42049c00f01252c3e0078b0e9c3f003c79f4091801e0242020c00f0081025600780948087003c0214ddf801e3cda022c00f0089376e0078ebc8ff3003c3fc4da3801e3c026aac00f1aa936860078da29a63003c6984c83801e320a63bc00f18ed01ee007807a98bf003c62f4c85801e321256ec06b14de367c532825f14ce345c3208e43015e02ac054808d0116023c3398b2301aa376c30986a509f631a43a7899d16861b64075862115ba387a634c0af0156388a56ec0d51c862b7c04f8a9d0eee21dc6da8a670d6236a468b8db10c262b7420d88b10f9e2ae43af4add95be027c54e8ab906bd01861c8806095ab42fc3084ad1833205fa564c2cf055d2b060ce84e2957b06840f94ab98a16140c634457399f214942b984f0955b02740398a9f15592ad631285c30c4501ce3af8a7b00e52ab67c38c4b04ca0b0c4904a9f84723ee43b74a9781de188c0d78126933b188c6ef8126813b0874039c21518d500ce309821f005a140c1ad835f066e44243af89010592248a018c00f00860104198833314b63a4c4f1402d84320cd41ad4023892e004e1df8388802303c4093400f801e00440098073005a00c456e809d144a460446c8ad114ba008c1df91aa804700440078013006600c456e809d144a21ac507802d11ae2b243bd899d155a27a41d5887714da2994657825f004646cc28b876d00df22dc31040238022003c009803300622b7404e8a2510d6283c3bd8aad075621dc5338da90e6e087c7f8859d1b62345c46b8ac9005a2a7c011867314160354281835b06be2a5c88482c91b7d00c6019806f21d201cc0098011001e46040188ad1231a2972037c073133a18640098011001e2b2404e8a25230223c40378ad114ba0f041df8c9d092e2c1c462838b104a093a552d17d070900b655e80130022003c04e8a250f2614240198aad00e600b41c6887714ce345c309803114ba21ac1e0916f141d00c68c08ad111b223c456e8031159100b60098011001e0274512918115a201bc564802d1572236456e8031a1d6460c873402d80260044007809d144a01bc3c9850900662ab44358a0f005a282c1d680d5005f350c43b402d8022003c009803310d6283c564809d144a46045688793155a00bc01681ef029e00c44f483ab19fa2a92018c073005a00c4194828307021392552c0130022003c04e8a250f2646a2037c0130022003c47888d700dd0276433803280df297404e8adc8067004c008800f14aa01bc55c88e511d62b5456480330ce22a92019c033154b2af40098011001e01cc52a806f1572239456a8aa5078e27a41de8a0f0792282c5568aa981aa3492019c00f0022004c52a806f157223ac56488e515aa23a45688033005a46d2552c00f0022004c52a806f157223ac56488e515aa23a45688869141e2ad41d283a3154a2aa433a90e0956b0044007801314aa01bc55c88e515aa21a450788eb1592234c56e90cf156a0ccc21988e915a24304898888080df003c008801314aa2ab4039806f15ba233446788d115aa2b4456483c322ae44fc43489e91416283c06a8d25142201c633890f480df01cc0098011001e01c4010918115aa0f0c434806e80e32b04564918d00e501be5608ac900e6125c4ce861900e201bc0078385219e1194270903503820442560c073092e003c008801314aa238c4738ad515a20f0c86e917b0705267603980130022003c52f8ac115923684568899d14aa238c47588d115aa297456e83c3092e3f8486d88c4933b003c009801114be2b045648fb1133a2ae27d8c00f0026004452f8da115a22b04564807310ce289446b8add193a1c7486d90d09b432b0456480730026004400788ed11e6236c56a8a5d15ba0f0c04e4ac180e6004c008800f158200848c08ad510ce295447488cf238d2b065568073005a004c008800f158229747278a0b1f622aa41df90dd21be28943bb8da10916125c55a8add111e233452a886b141e0eb4869c877066637626d0c0110026003c5608a5d00e63ec455483bf1fc200b401883290506092c86e8a251b4229544668add21b6459a6d0c0110026003c5608a5d00e63ec455483bf065213940ea838501ce00b486e8a2521be1ddc7278a0b155a21ac50783ad10ee03546d04fe180e6125408683849f63004c00780111582095c7d88a2521a63f8456e50d38022004c0078ac114ba01cc3848497235a436c4644fe18026003c008802d00e629747278a0b076a1e5455688cd14aa21dc4358a67141e36a468b8db1043e03541ad835f06661d7c16491449f63004c007801100e62b0452e8aad0cce3ec41e190d311012b0603980130022003c5608a5511ca234c56a8add0cce3ec44348abd141e10cc87089e90746295c7f0833301aa278c55283c9219d438603983c720c31e7c4404fe1955a3492560d0e31ab243ac8c14aad80e6004c008800f0c7645fc5528ac1144a418452f8fe107822ae447788f111b22b445648aad15b941860098011001e2b043208a24958345fc552863b00e6004c008800f0792466444088671582295431e90e115922844830879d1c262ae28bfc63b00e6004c008800f022e190c32c865b0caa297c5088ad515923ec4010917f14ba219c52a88cf2315)) (q (ReplayFast.packedGroup 6 0xe0a056c01b01c502a62358e0a80db01ac5a3865305d2299c5368a651b5232bc12f891316763a145ad8e2b121e02bc05680a9011a022c047806d10d604f47fa89970a2e2cfc296876d0a2620042b2885d0f421f3c8e54997815e02a42b1855d0f4213ec7358b2692270ba45338da91d0a2d6c715809f164601ac5a3808d0116023c435813d1fea01a4667821f164e0f5c4cb42e99d0a2d6c0358b4710ee280c4cb409f9c36027c3bb87791a8a2d3a04fce8516b601ac5a38b2b1c362d5c4718b53146204845138c6519a2239c4758b4f166e3514740879f0f3a2cbc5938b3b073a460c48980490ee220042e2826904ce146c1748215013e38841bd4e479d0a2d6c3ee8e77169d01863ee80609c372cac6528a6d00d62d1c4338b530cc21dec74388769b9720745a5c49111892cae70d890f00d62d1c32a91d7169e3a145ad8e1b10ce2d4c743877b10ee299c6d88e2b015e02a47238b3b16961d7409e84fb0aca1e84593873710d62caa5a5ce8516b638ac5a5808d0116023c3e78dcb11621e84435841b164e3fd410f8e569c8f01ac5a386551c36219c5a98e870ef621dc5338d17011a022c047850910d629e47fa4e1ba3ae2d3c7428b5b16ae386c73b8d450eee1e74723875c9a8b3a145ad80af015a351442f4e1b80d6386a8e5c737164d2cfe28b806b168e0234045808f167e14dc31084f723952b7e00f8512953b0cc41bc409f95be027c54e80ed01d231328ebc06b168e23b447391d516a5473e24b8d609d0b473c5a9806b1d093c361988f0ca39f473c8eac86716ad473e03588d1168d42660888aa49f9b429c84c85629c8736c41af4df58462083a6e9c63d1f9937363f08dbe87db0fb46254d89851a0a2c634c209045d2b761788c4a94671bbc6ce4113803605fa035cadd16ae28cc0898b5b119a01ac33a8b52934306dc31140ab8d7614143074069815602a4034815902ae02fc071493787360dea089ca3315ba2d5c035867516a6044c4708b4e82272684519806b0ce62cec31d8113126d268656e8b57015e02ac35291cf0e9d24de05680af10ba0da63e78f2c822728cc03586731676268429081130eee19d45a9863b015e02ac05488011d161db436c8a35147632bc3a78d1712c629b4352862510ee1844073838d018e053a089c9a1146601ac33a8b530ce62cec31d8add16ae02bc05680ab10c2217c3e78801103a2d2c2908787110a3a2c3b686d9146a28ec657874f1a2e35cc52090e512c629b435281130c1e1edc3da862510ee184445386810a0a13f410283ef0b8215bc0598e4306d226fc49b4a3396462b745ab8a3316a623345ad88e5166e37344708b4f1b1201ac30c867d0c860234045808f1ba61ddc3d08877164e299c73b8da91a2e1d7c3ae8a7b042a140c2858df522ca18445a186a518d1374e56e8b5714662d4c4668b5b11c22d3c0358d890c3219f40568ecd1a8b20746a24a3380d63624591864315ba2d5c05780ad015628cc338874f16761b648eb8b5b119e2d3c8ea88610f9e36745028da90efa374a8ebc6d9239e24328eacd891646190c338879f16762c9c8db85212357439c4eb4fd3841a106250ec39901aa10cc1988c971c591bf62a08a1d0df9395e06a835e9cab03bc37c86228b8f171c7e94d89967e36248d58b529b132b745ab89a11b1138b623b8ca09bc3161c34c4b339c5a289a56ecadd16b6219c5a98b3300d604f43f48e5495bb219c5a98b330f9e01ac31d808d0116023c4d0886b1fea1dec721887715ba299c59d8da91ba92cce72b808f011a022c8ea88b11bc22d6c46c8b3708b23fd42248b330666223c05680af11aa2d3c430877710ba200405780ab23aa1d3c36c806b0c76475c37f8b3f14b247345338b3b10ee19cc7438b22a3af02bc05591d50e9e01ac045808f0e4a19a43328b2316763a1c8684de1815e02ac8ea874f0db201ac31d808d0116023c4d0886b1fea3784721887714ca2b7412f8d9d16754756361811284ef0e2c13b8384a3a705f420b51d18faa1d7a0a3c14701c9473e046808b011e1adc3578b470e062d0a8e6c64b1d19472e36c86db2395437e3c790dea3971a645a151c982fa1a8273bc0af015a1f3c3ea8e76a38f0e4453a51b58a421424310875d236736a450251ad86660ea453a51ab8cce01aa8ccccbd1ba9268659f87091341463619c918b94b2268c6505183815a02a4119823b164e0f643cf828aa0070cd4801518182b2055c05f8114a2ff1f3c42d517b8ac642642b2516f891645bc0cb8c58a2df01d424583b706ca0e0c2088413041a0654115826d09b945a61948858a2cf117462f51578fa21ed27e3ca6518ca218c1bc80f701e20dd40db8a6d195e25ec3b7852105e61184495821512323f1a8a2c6571c4d2a965528386a27f00740705131855a1f2a874c44b089a01ea645c7bd05ba322c3fc50e784be1882871c67900a6157a7d9c3cf1f66423c5c94f4983323d22870c64d1d19437e3e88dd2a1bb16cc0d3807aa1b706540c050d18cae3772867c7e30a0d430638e91189edf22447b750bf965e005c00a801914b541c61948860a0c740f45f188d9185940f646688e517c93abe5f18bd11d5e2ef281ac65722d11d9601580290ec9407e8b6833b12013f865918017003200545054fb9866232327d8c331071e0dd27d3cb9917462e6c3c185211d16200c5d04f51a03e) (ReplayFast.packedGroup 6 0x2254432895b12ce3e041ff8c1f051e1f320edc8671dc6305c4348ba7184a076c41d8bbd23ae479c65f8497094246da65fc8671dc6305c61281db10762ef48eb91e70836479488d8869174e23144638801104e43848d8824f039e3b941c28bd1078632fa8ebc3c723ae23144638383070a209c8f4c1cf20d1475e43391d6a3cf219c7718c17184a076c41d8bbd23ae219c4348ba7171e087c0ed8ee3182e309441d8bbd23ca446c3bc88c5118e200441390e1236208cc12781cf03961dbc1068385146a10641c68db115c62f428f2c4a72149446e8f0911b118a20a48ef51e3893612948dbcbe3083a2f4265fc41d17c520ee4338869174e20ec60091e1197e20a44628499236d32fe4338cbf23bd478638d919ca3bf219c4638ecf0e3a46c2852c829118920ee41d88c711860c1c4138cbfa362126c8db483b8c7a0cc43bc86d9165e2fcc85285270a4a20ec4cd89a7141237dc719862308d20dac5ba88c51dda20044148827171e46c410f8cbf038a0d5c5f1841b23ab0f6c270483b8db22cbc5f9863d0ef22d5456b8ca512f632bc8ea8e330c462dd465c8eed0ede2e3c1c8821f10761cda8eac63d16aa2b5c5028a0d1a2e26ac6fb8469118a200441488270ede46c40d58719189e30343538fd69bef0cc45aa8b1915ae338c78683911bed429674586211002282450688c5195e26ac2348dfb1e1a37de8528b8e965f18f43bc85210a12179459741db90ce30943bc8ee3182e21a45d3886f183e200c3e881db118a231c36c85dd105e0c0418282fb1bee3004870863d1c363a2c8ea852123bb3d245f951d590ce21a45d3841b08222f4420e8de717c62dd41ed84de9e930cc44168b751dda471c5c74df7918e1c4c6068df706620ccc5de8bd1071641fc20c810b1e9137de44886a7127225746528d2923aa3e445ba41db90ce309460f87d10ef23b8c60b8869174e21bc8eb8e1b0662076c6008df7236d476e183882ea3b31c6c836c52f0c6137de034849b093246c438d88c31aae41b42eb86390cde19ac7238bf30d46333460641db866211a44798be309222f444498865127226ac6528f0d23aa2dd2093c38f0c7a0cc407880d503b632846fb8126a3af125c8dbc8f317c542967768b749dc701a44338869174e460c60091b708d242944618801060e3b8c66191b10b6e209c41185d1183e30943e8877923ae2ef424b84a117c62f4419988931d8e41e45c784fb0a122fcc33887a30ab5475e3bc8b5516322b5c198913d16ea19d43a881ef17c60e3c8ea8a2719a231943b6852519c5475648590df239b2e3c7768bf2a27b0cc407880d50c860e4c65089a31352345c6cf89630c221a944ce4ee3a14a230c400846910ce460c6008869174e21bc24d84a9039a070c2528be31c362f4474e838f083a3b8c89e8b74992f325c6504ee38cea1d343a886a51dc62fcc290863f0efa14248e5ce610ed93b8e2ff8ee3184a32fc5c751c39a722a62852c867230630045aa8ad710d22e9c43786d90e1a074438191b1181a0b8c24c84a709462f8c70d8bd11d3a0e3c44a90a5083a219452c80f101f203dc4968a0516ea2a645718b8f04323bb42308bf30c7e18828dbc867230630045aa8ad710d22e9c43788c5118e200436c870d0e1e1c0c8348c0d21c2386c19891b1104a20a46128c1f0ef21f444488ccd20f224e452c8bf30a0632946578a050eda1cdc3b78b8f0a4e32e477686230c862dd28d8c069002e006400a8a54a1c301a436c886718020e0c1c583c710fa21ec1e48b8f00a62dd4583877f21c200745f991ab8a6e46562b085630b52144a8c1cd5900d2199c3848633118618c4899c1cd1985446e03484a9094e364400b8019002a377c79b887d070d43fe028828ca0d701441455069860a382a814c10d0c65382e0348e0aa00f1f543ee8bfb103a2ff2800c0690e3a3d5400b8015217e010c020838a9c5b056c20c473387521cca25dc64d097536061cc8e2c905b0cc46c0482b8fb242c2369c82b013620b2367c6cf00ee1b4a07dc0d501f51cce3cb8732813b00a404e4ab980522ae225dc3970975118601e84609ff70ccc8354fcb8caa40027c3c03b1f0d3e8e3c391cc9e7b190c8db4f018666446a6c0c3931b013b1e1d191b09d23190c8dc4e878f2240a2355c8950d5529ee3bf8a7a9d0b177479e4e818efe3fea73bc783219539a64478ec69caf0efc87f4e4985fa3f2a564c20b1591391e06190689c5701a400b801500322972710c0c32385386e5de8867177536460348d909c17005c7804d83985a374c6004d4592a228025adca671b622b8a5abc33906f12d4e1db849707052d3e2408f5a968f042c5524b3f8d6e3ae259dc38f1cd12cde3728521165f46ac29f40c981920d6a595c4a107052c9e08483bb070d2c8e0248d831cbd280e4069006813f00740bf408f81aa0e4c1ac408d88d20dda045c4771f6101b616282c104c901ae8998a3c80d3280c036806b168e0234045808f16562d5c5978ff5167e35143cf879d164e2cec39b8a2f1a5201a431d919480d301b45958b2f16ae027c591806b168e01a41ed88eb166d2cfe8eb8b4e965f21a40364b2b90ce01b2501c06d1c8e47524cbc391043e3e8c6898ae28c8f191c8cd4913841608aa487c1091b850ba615687c680db2d4c3bd8b5300d62d1c7488b5300d62d1c0368e48827b345c30740af8492))) (q (q (ReplayFast.packedGroup 6 0x491491986d910d248ec5d18867174e1f54442809711a623445cb8b9f064248945cc85090efa3cb43ae8659144e2d7c68383db03de22fc23484e4a48b21a44338ba7248a491e4688b9ea48b177440092330db221a44338ba70faa2214739923d17363fd437f82fb06020c1c5ce88d3172e38b453b88a70836104426f8b9507862e4c19c9243890233ca920ca87117d38b643492330db2219c5d387d5110a2ca45558aed13123dbc7168688a46721a44338ba70d6e48ca91ec8691ce61c2c5cd523b8f5a20dc91d86d310d248e491e523f8ace331a91ecb9f10d2219c4738ba6a47721a44338ba7119e2ea4461886910ce2e9c4679237175148e643491831ce62e6a91bc86910ce2e9c47488e7118a2e5c5cf81d1246b12643868ff4a4672e7c3578e73173a1bfc5cd52318bb23642917c86910ce2e9c35286af0d322e72916c339172948ae290880f1bad48a603485870afe05dc0be807b1916024a913c80f1741487e43d84de87ef0fdc2098b94a36b217c42e87770f3a1f3c5cc863f236948361e183829c5b38b45ca4f798bba1c3c4128ff49ce718644348867174e477c90f8b99241a39cc91285dd1fea485c3bc8ba9104a2e8a739c86910ce2e9c8ef921f1732483433886d90c323de440085dd20d23fd417d8307242e2ea4381882510522e745d18b1b1e621abc4748b97244222041c184df0f462e4c20d8b79047639cc453522187860f6c1ec8b9316be2de411d86431c663a243b7521780d219c446988cf172e2e8c3ce85ff21ea0f6c1ec80531f99483603486710e1e071490b8ba911a6233c5cb8ba3212e1e742ff90f507b648327bcc06910d2487c5cc867123be219c5d392250e1e485c9108ba90a2e234c4678b9717461e742ff90f51ef2158a912c86910ce2e9c9118ba90e1a23147fa82f909322e5c4748ba30f3a3b32911c0690ce2234c4678b9717461e7487a8ecd07b60f6419080531ea63fd2910c6710e1e485c5d48b7911a6233c5cb8ba321ea0f0c1ed8b9316be08ec32180f12159487e8ef86d910d2219c5d3921d8efa486e284863f1b3a484c50252199746233c5d452178e1e07440e28ba911a6233c5cb8ba307b234328efc86910ce2e9c8ef8ba911a6233c5cb8ba3241e2e6490ac5090c7e14843be9213140a28d46ce88b70ed9484e6d48d170eba228430752118faa375a907c0690f3a17fc33890f50e920f6c1ec920d80a6482e8538563241313cc6a552078a121484902c77d1bad480e31f8f2ca4031e7490051df80d221a44338ba7118e230c18391ff17461f744748b970936125c2488d571fea2e4c5ca85d1104e222419c8ba11272444c3bc8ca516f241e48ef87a309f64806338855aa3ff0c1c400846910d2219c5d3894310462e847fa88850faa126c25281c909522e5c5ca8b930672108c49c8cf112b6291453b89b1198e229c20085670d0a1a8c5ce51fd972a0ce45c951fb8b4a162a6ffc38f1bfd47e65e68b7d16622eac57a8060a3ef087c5be4aff95fe2dea8fac6a30d32066c0bf51f38c6247c68998632a3df01d436b51ed8fba2f328f5c0c302fd44ce03488c72266230a8f3c8eb172d478e3be877917dd477e5d18e8f1731477603480151e6d475e3b691b78efe1de45c551a38d6e1abc60251398206038c0ac511ba1c21a8c34c819b0b561b5a870c5cb0b4218127d9cd6d0d461a640cd85af0dad338e2818ce29dc7224475ccfd51cd937de1258382907703541d291a283ef07d40fb819d00a205520edc06905561fe2093c8671dc6305c5aa8b1910d22e9c0ed8127118a231c40085dd103a209436c8c1f23be46c460081cf038a1c640e5863d181a1a9c448890d17e620ec6fb886512ba24b46948f910c223ae47eb8b75018e035c55c867706ae0e340a94df790ce46c40e581cf10d22e9c1988333177a2f448708385197f0f1c20c820d049d20ee20d841317a210741998be314b225742708a051a520f0c1ed8fb31c662dd2093c867182e21a45d3886f08d220ec70d8331197e478c0938be3092212645e891b10b6e208c46186d90e361c5c6008c0d0c7a1a9c44a8df6824f478c198846916aa2c6456b84b3071e10745e884a32362208c46186d90e361c5c2ea8c01181a049c7a486a716ea22444868c1f17e62a143ce8eed06563c5a65fc86910ce2e9c4378c171076386c1988469197e307c88d88c310020c1c41191b10356126c0e684a503922f8c5e8838f112644e460086330c7219bc335851716ea2fcc06a877d06b2334c3b65139871e0cc45aa8b1915ae18f47a4886512ba1b6c371892d135634a46068b3b1f560d641ba869d0432088406782430d4a140288dc33108d21b640e8911b236216dc38d87171802303431e86a7112237de4328fb9121a26ac2928df717e5446e36c833108d22d5458c8ad71d5612645e88be311260e3c7a48c010e26303435391389e9318f464688650a4e14944d58ce2997f21bc4338c171076386c4348ba7128620740e88f4923623aac24c8cbf17c53d2636c886910ce2e9c8f087170baa300460687c50d4e1f3c48691dc997f2f444a181d10db2207419884b3071e12ac04d82ff0f8e1f3c53a8b8f0f3e3aa475a8f491dda30045ba871301aa30341ac88951a7120ee234886716aa2c6456b8869174e12a424b84a7094246c45f18bd11046107419988c30db21c5c2ea8c0d0d4e) (ReplayFast.packedGroup 6 0x472a534c0691a12000c8da838d057222c43618b9d1bb60c9c3528369174a1dec5948aab10ee299c5368a651a2e29646578d071bd618442848503016e2e642ff8fcd10c220043d0876f117e2de437a86f31f0d0ae60348369174a1dec5948aab15da1f3c3f48da111522e840c281ed101e29a452187b50f6e48cc43b8a6714da29946d48caf04be37e46ea875f0ede1db45cc82b905d616fc84b86730cca24845af8b9b1caa312a919c63b0cae425c5cc4a69945629a46ea8877173218ec84b51b580d234240018369174a1dec8da86d9246622c43e787e91b422e840f6880f09ce1384194885308d22de43a988bf0c762a245158a3714d21d7c3b7825910ed48ce0348ddb0e7648be19384e68007222c4468ba100062e728dacd09245e22c48da86c3111a2e72917c0691b4222a40f6874f10a6139a8dac0691a120da45d2877b16522aac45886a50d86376c5ce832709ce48cc26f81ef0e861d142348b5f1f9a218432d880119860c1c3188ff5173616dc3778fa3117e3a2c5cc8a890a4a1e844fd84c3146e256c5bc86111d221dbc05b8f869a1301a41b48ba50ef62ca45558aed089222b44558d31172a163c2fe888f236a07bc0f384cd09b2135c5af886110ba196c4008d090e9248bc5c98383046641a43b785d7146a16d46d48d1709f615543ae87610a220b1c2748a590c1e184c19f8341031e31aa917c369174a196c447877b0742491a684c801111e0da45d286d90bba41a41c18b930742120443b8d09117d46d60348449172a223c69885fd115622b41b48ba50ef61d3c3a986d90c76492c42e88010bba49441c684c910ee29b45328caf1a0e097c3b788bf236a08cc917525189ca48cc1838ff4a49701a469885fd115a1d4c31d874f08922e544558369174a1dec190832909aa49249108ff50bba17547bf85b50aaa1eaa924cb931ec2491e19c8ddca48b0ce46ec523380d2079c27384e5115a34c40e88f02a45f0e2c92251cb8e0e1c2c7fa51b58db2039c315862317353f3603488a920ae376a7bfc06910b2215c19385fd1bb634c44584e73839a03124edc7cf0bc2215a1b4c86913b60da45cd4e2d9f9a354e034827d00a50da64348d5317420da47398ba312862ea44338e2d174d276e03488691aa62e841b48e731746250c5d48867174e220c46888d3173e2e5c333920f0c6618c47bf8b990a2e40143e78da3245e48140f688010ea21d343e685f710a6069c4ed8d0523693fe62e58ff89eff21a45cc8f7f173e19444338ba70d6e1df42848d5317420da43188517200a1f1440091ca9eff21a45cc877d0a12354c5d083691ce62e8c4338ba70cce18cc3188517200a1f144009233103e1db47fa8a3b020e07041aa8b5f0ea219647bf4e7390d2219c5d38e731736233c5d4918311ce2e7a739c86910ce2e9c4738e73173d49162408b92a47b120419c837ca47321e43a4436990d2354c5d08867174e0da49199249173e48e44738ba2a4770f0c910523990d20da44338ba71aa62e849199249173e207491bc8d1175148ce4148821243148b64678ba2a443073c0e88384a3ff234c5d4436990d2219c5d392210fba2e8c3e791ff1aa62e843e383691752234c4688b97173e492417a91e710b2489643d84e4a44321a44338ba706d22ea444192331aa62e8446988d1119e2e5c5cf8ba3247a492491283211732479c4ed849317261df483d848d2459276e434850910ce2e9c27284e310f60f641ed841b10be2de45af88a70bc21e5c32c89daa3cf01a439f81ed1b462172871c24b1ac138b6739924686d321a46a98ba110ce2e9c91c8b9f1c5a23141b48b9923fe1fac91091e700d21e740e8923910d2354c5d0849109323fd42ec85cf1e2e3a142678329003e2204289867721c5488643481d124722e7c4338ba70e3649128ffc1d110d2354c5d087c50f8e17548dac2ff1fe90da643488c503a248e45cf92330db2354c5d08651121a2e6c38d8ff505fe0da43e34e2d90d248dc5d14d5390d2354c8ff9239173e48cc36c923b1746219c5d387d5110a492c5cd91b51002177441288c11fea071471688a711d6106c5cb84e3065213845bc877f244138b643491ff1aa6177491d8ba3104a3fd438c8b9d118220044338ba70faa221453f8a77148a38b4926c28f0f6d46d6434924b1736354c8ff9239173e219c5d388c503a246d4922d2451fe946d603488691aa647fc91c8b9f24661b6491d8ba30f5a219c5d385d90b9e24348da8b990f3a215c16c90af00f616c42ad855f0cee014c19491e6a49721a46a991ff24722e7c91d8ba310ce2e9c38d871d1fea209446292458932479a8ffc86924762e8c6a988c323fe231a8efc66b2009354e4348867174e2ea492388691aa62e6c92291de9aa74934925924510d248ec5d1866b0c6618c42978ff5038249446a98b9ea4a321a45d4886711a22e9a926d24510d22ea44338ba70faa2e6440792050a2e14845cd86310cce491a925c8691752219c5d39247248a21a44338ba70faa492c400924d1732481428b85211736493e3338630a49b21a491d8ba3248a2ea44338ba7241e234c5cb524b90d248ec5d192451752219c5d387d50f5a39cc5cd86670c62145c4079205173217fc3a4879d00d2217c42b831b1aa948162849204a48b21a45d4880f10d2219c5d39245248e49264348e73247a2e6c3838ff4a48b)) (q (ReplayFast.packedGroup 6 0x4a7e40f882100294a763ca8b8ea2cf30543538c0a80d301a48b34c8b80d2322a86ec06921b9003e034800e88bf01a422f4f3f80d23cfa79bc0691e6d3f260348fc89d7b01a475e4e2380d2388a70fc0691c3d005e0348016802b01a400a401980d200626edc0691bb51fe603487f89b4701a46d14d5580d235526d0c0691b41355e0348d569a6301a46984c8380d2320a63bc06918ed014e034805280ab01a402a4cc380d2330a03dc06900f5317e0348c5e990b01a4642529b90ce30945ba8bf317c62e3c33b9060a53301a424888c51162104420988c7060217744da8693002a060294bc77b04421d7c1648356a52b1dec3ae4e31878a38c2457c64b115d4a4e16d822ea5230f147c24feb80d200647f54e9780d21c5c38c8e969eab01a47aa871d0e360052947c6d9118d3d56034871d0e36005c7aa8a24a51b2314834838aa517334492a528984762ed2943c74d0ea216ac30152859cda32cc1bb52838a9a1d42940c0690e12356446184a5198618c2874c06921d149fe16f82dd06c949f60348c5f0f8d49ee31886390cda043a93cc06900f6320c2bd86988d3f01a42298451081601ec641857f0d3d3fb603480191fd949de2eb86a319f61a6493ac19b23d53c1678288e111c6304a782cc1511ce308a74ac8e111ca2f7a4dac1d11e0912d674a8ff085830e4411d877f043e1d845138a3119a23194090892d0ede1dc41ba8379153e09941ab835b0b8a06dc16084b5031a24ac4da5011a0221892939c01d0036144c03c822ea03f218c80f52718e2e1c04937cc2d24db236c60b526b91ba2f8a934d269185a221c6075269910622346065267984a220c613526598162234615526391da2f3a930c7cb0f8a0c04157525f80d2005c00a801913c549765e688951811496e5ee88d9183949668318c28a4af2f0446c8bcea4ab08ec3c58770a0c30f6483052538a42193473b8e890c4d49462e984f70b11057e00f858305610336034857f00f61b140b8869c817b248447e80cd02be02f2925c10b071547ae0e391eaa49307449244fdf8cae1e4c7ef524983921a7291ac177082d41ae3d0906aa46701448c0515f87422e4a8a6c3291e2d44ae25484a71fe937be19c915e9bd708ec120822294d307bc3a844418d1a1a1c0da914c85730da45d2800317520ae45d388e511c2238c5cb8ba3173e37bc24d849921d63fd215cc00317520da45d282b914d2110446183071bd62e8c40e8cc117423fd43bd849b094a070c2548b97172a2e4c478839b0672224c5cf874d14b218ec70c4deb94d2000c5d4844111860c1c15c8369174a23bc476878d172e2e7c24b849b09222e4c7fa8b950ba2209c19c874f0e922e840f7863b11262d7c1d08ddc888329a40018ba906d22e940e88deb08822e8c47788ed172e48d45cf4deb86d21dec5d2444180d20da45d28003175229a49198b9303a21b64234889716522aac57692490966124424c8b951fea0ce4386871b0e2e2e7c6198b9d1bd61a9c44a87cf0fd236845d0818519e2256c83c8a271f02142c3af82c522561102924c369174a000c5d48a6924662e4c0e88b97186e23c45cf90eb0e061c247fa8b9d17363aac3208b9510ee0ce4923c8951bb148ce0e88497094e2e5c7fa88f10e1a2e7a534c2b900062ea41b48ba5118e231436c85dd100229a45cf88f10ca623b45cb8ba3104a20747fa8ba10e32073c38e81c50ef62e745cd88911f462e64919922107160e341198d8b9b1621da919c369174a1dec9198329108e49244588449172948ce0348369174a1dec2718449115634c45ca85fb2492472e3d0886094d301a40018ba9118a200446385dd0db20da45d28def1ab21c3c3818ba3173641a47fa8b9d186a23bc320882905f60c045cb8fa71742447c74587d111222e5428b8a691a6217e471d8b9324920ce46f3907916be13ec33980510ab938ee1c1838b071a039c71d4a6986d22e9427184df03de0e345af88771bce29945c9825f1cfa0e2a15cc00317520da45d288ad14d22e8c47788ed172e2e7c8e588c7118a0ae438785dd05f63fd28e5c06906d22e945348ba311da2e7c3618b9d1bb623bc5cb878d115a22a40018ba9092e126c248849917262e547fa8339112a1c344618801104e2e843e8911319e224e45bc8a27148a0c8c3af8cc904220a3c1704a6980d222a40018ba906d22e945348b9711e22e7c87586c31bb62e746f784692396230c4008825103a3fd45d0877b094a12a44488b95172630dc19c8a59134628d453383770eda21dc28b861d0c7618c45cd51cb8e1e1ce44608ff51ef30c6c42e4def80062ea44638f79118929a645688a900062ea41b48ba514d22e7c3298deb118e23142ee8801104a20747fa8ba10e32073c0e581c50ef62e7420984e109c622445ca838d065221dc9248a6d071632bc6f74deb80062ea41b48ba5092e126c248849917262e547fa83391046330438b85cf173a217442b889506521ddc684cf611bb929a603488ad00062ea48758ddb064e0ae41fbc49b09323fd215cc8c70e76138a001c369174a233446a88d711b22e9c5d18b9f172e1dec6848003236a0e3415c88b10d4a1b0c5ce8deb03de13445af865b10ee29a453388bb13262964344815b07ed37ae0348d09000646d41c682b91162376c1938369174a138c2348a690c76195c3208b99173617fc7e68751060e) (q (ReplayFast.packedGroup 6 0x35b4350869927aa025c9e084fb0eee4d3c92c53d59e76025c9e08469094e126438193430f464d2c0ad836923f23a744acc95927a7259c43253d191d22f5a79dcf3b17a2224c60f53cf8672444a9e6cbf52797486c601534f8f464ec49da5027983e409c61252efa69e4bbc61593c9919e308a9e3c30705f24efc42e53c58cae2fb29e1ce6f18594f062888515003a2b829dfc5530b5214529dec5a910b949ae9cc926b18594e669d79398a7772ea45df8b9117ca383c1988391086629d29dccbf3183e30046128b7527722ef29dbd3b725df233497753b981e2494a9dbcc2d11aa30929dad39b09264e929d6cb1b27594eae153820ea6ff128c2528016a4e34dfc938801f09f61ddc2898d6d0a2201e4898869903a2005c6c882a7091a128c24e93ab0f461e749d9886b1be94ece9d293b1a75e49ae9358c24a75f233c9ac53ad983e1f4461253ab83a2005c251848d24b24ea635093a7881622c29d2cb91185a30846138bbf1cde08ec5138cd118e94e8e6168e0f1b714dc69ab9370a7432c2c4478bd0a73f0c1c17f87c6a73b1c0c9a1537f803e144c6b6807726fd4e6e616939997ca23a46135371a6e230b29cbc85d0f4d4e5683c8339175a23cc5da537fa6fe4e4e0e881c90d354dfe00d937ea72312a42538016a71f2f4c9c6c8cf17994e2e0cb817e987b30f45f88bff0c8a30529c4cc031b762fd291bd237173d4e1e1998958932f306c5e68c2517162ee43ea8429132d4e165cd8ba11cee2e620cec15502ae06740715289a5122e1a9c1cba314f22dc2937d35b24dd4e062aa85490c6149c693880991ada006c00f851300ee4dfe0bf86a0a6fb35b4350537b97ea2e446108c2d18062efc2908b1f2516289a9bcca2b26ef1d8458f93759742087c5c453738e024da29b8c8831116307a9b3c717198149c6938801f26ce4dbe3ce8510a4b34c6492c5367a4e2007c2898d6d0a2201e42d487a126cd4db66148c1711e22f8a9b3c09b0d421a6420787010e2e17749b3820f04624dae4359369a6d24d969b28c2911ae305a9b4cc191856238c616536784a6122c9b05365919a234460a5363963e30729b0c32b10b94d7e58c8b55171e2ef45d382c186620b029aecc2d18021b9460b535596b22c745c88ba900c22efa9a8c52117dd49c69a88ca9003e144c6b6851100f216a42a487a326aa1c04350840f26ba08c4435935b24e230929aec09b26b94d6e9ad8c2711a2304a9aec20f04a6122c433935d24df49bc612535da6b24d6e62a88e718314d6661388d317bd2cfe59f8c02a6af220c4428c20967f2cfc60c5355a2621b4c2ef535397fe1b9460a4ff398323fcc61542e585ca1d729a8cd6d0d321a84380840b11624d0a9a7cc25185a23546144ca98e2e32a434c534d9ada1a629a5cc2517c623cc60b534991d2239c5ed5347a68e18f43218b6ca68f2fe432a8b68a68b0cc41ba53439e0a309461488ed182d4d0635b8bdaa67f0e341ca8387217d4cf66278374a67716bc27c533980f615fc70f53378f8e1fac6d190e924694cd60e681c708314cce18184aea663071c0618114a65f148429f835512b9119603b807908c94cb610f83a304cd4cae329864118321bfc6015063871a21dc831865b079a2dda23fc47d08fe312a994c3ad1b5d4c9e11c88130edd4c96385870725d7005c97553238b5216bc3a95321863a4c7e24984e4a63b22c403c886718562fd4284879310d62ea460c86510d4a178430085cf0b9a33ac4ec8a670a7e1e4c43b92c90a420eb45df8c0316ee3f1e084863893a7320c22d86c90d86298c245817b09be138c1e081f285e708ec5368caf0ede17145328c6510c63f1c1bc837505e614a40db89d2a637207c41091dca63340f45f088d318554c5e04b8099105d4c566808876953717fc54d531380a219cc0ac5311868233c2987c22906c93dd60b18f74a61b1c7438d8e0aa617072c20c89b505a20ac2984c1090cd218dc6ac88c30952330a983c10907820e22982cca50ec14c0e41288c4a603015414152ff894e12a400c52fd8e1a230a97dc31d05054be606a8bc11ff62f8a97bc65b0cae2d9a97ac10d092a0e2a979c48b08254bc669888b0a5df238461352ed85f22172975c0150032286a7e8c5dd03a20c1c00b41d983b23f42974c4fb1bd94b9e24a8d91076e124c972d1dd070d4b8e5f288ef184d4b8642f885705b20caa4b6c96d12454b7e0cf81f0a5bb006400a801714bd4b6e4788e2aa5b341cc00a801725af23b401052d597ae23c45fc445788ae07ca969c919009d16ee2a185bb0a8d4b4641388caa59f0ee46fb42d585aa0cb2966c4a11195033638280cca597208418f885a907742dc0788e5f105a1adc35c86b5107608848a152c98ef60e5443b514f85ee0cb2885c817229d40c68859030a58f203c7d152c59d56231441191dca58719cc59381091f0a3cac44f8d90a5831abc34652bf88ae115403d52bd8d3a1a640bb857f00f54aee1e483c700a53bfe2288efea5734ae45b2839b16c14ae61d983a1175942063a990810e914ade4498891178d4ad60f284a9020a074a7a8cbb11ea22e0a959c49b21ad4ac660092af91ca2f5a956c0530ab90aa61548016a5571334460874ea553111c222807aa54f114c228807aa54b15a463c52a389160e0a87ccb8307622f5a11ac397067608d487c52a1918a231c18085dd0029) (ReplayFast.packedGroup 6 0x4dcc49a8ae11906114436486c30b5e14543d085570aaa4efca2c84f309ea007c8139099091a415c00c886b0bba08b4351840f28454266a3192ed28c212bc00f801d093e07d443580e328060f9c84c537395c216bc28a893528b213d427993bf28c61e842aa86a509f61ddc9b98fb30d461b140bd840f081601ec63886312846084492c848b14d2519c6158c1d171a2eec3b09469823a346aa33cf4d28cb50dc6cb542385c24bb442585df00314dce49a945909ea13cc9df946303a24dcca118018a8c7128c25280190e2e208c2ef502783a2409aa30d461095e07340e88636a8c3127c318871127b7005c9ed545d8e26516c66188c2a6db51749b6545f98022e9c5de8f0d16e95176a2e8be111d63052a2ec8e311ca2f6aa2dc7130c6151666a58ae0a8af4e7c15287c70f9616144195455839a4772a29c8e32361514696b8a4ea85300742c39428a89f513ca288c1311ba2f6aa28c8db11be2f7aa27cc19184e23cc5f2544d97222ea48098b76a897236446a8bdea8931b1403d544797fe2fc431f9445979e2e94a21c60f0666392a829c8cd17a62ddc5d48bf501aa0eb48299328a76b02649da5441978a03c45b1543fa70a2e8aa1ecc1f17e6300473b8c24a8770c1c461543989a21d42a1bc65b0c822da2a15cc15184623cc5f04e959d2a50aaa1acc01177a2e9c89e8b74a86723845b88db5174550c65ff8bbb174a44f45b9542fa84a30a4a15cc2311d22f82a12ce9517c623bc6124e858bba006249ac93515c250ac348942103a2352c00f8e850031504e2148423172d4bb618392eca7cf4f9c60b88df17c54f9e46988d117b54ed604d84b0a6974d249a55395a362504c74b50278132072473386a2926b2b8427d8d6d277e352c00e9425126a1a8c4338777204e07443618c83272a006425685dd20ae31529cac6c3060e0be442e8c54a04f07443618c830d4a1c4c38b801905fe0be445682e10422219c61889f8926b2b842d785151a964efc6b684fb272a50ac0e8893527ce006249ac6d91e7611a43bb94230f3a1e8c9da942f184a24d4813542fa75a3cec9cc88cf09262f345dc942d867241e2a15cae11ada352c00e9429a84a1a8aa13cded18214e5679d801d284a1ddc35181d111821c5c381801925fe0be424c885d275a4d245e89395184950960cd81c902fd4d5647591b0a4e34d546134ae1a4e22b846b687cb081e1a829c9c79d10653c867908014a4e32b849389392a8270064a0950538666414aa11c2f9060e217497753c998564f2461453939ada4e4ca1094231d0a1a62a11cd6d27c1508618387c49c27384c8d853f7995a4fdc34c541f802a17548e4541d9436297c50a92c71421506e82b807aa01b2fb45c48bfb201a2dbaa0ccc1f177a346c5c74ead87223ab2a0bc6390c6219bc7235415919a307c60092c717e5504e4719072a823392c307540f979e2e941998400a81b2fd431f8c02a81730845fa8c27180614844018e8aa01b14848064fe39fc62a8aa04c4bb16c5501e5eb8bd51cee2f7aa02c333083a1002301c6030e9d500e0a8837f02b150064688a4ea7ff203c45f53fd91d6293a9fdd2eb23624fe64698e2aa7ef399c27a8094a3ef47dc5ca53f594561d729f9cc1d18522fc45ff922b8faa48aa704cc1f177a2e9c6008b75101e3c3470488bea7e32efc1ca8ba8a7df30b46018bf51c1e4f962908dd6a7b71c4400c93b3802a377a088c0c302214d8e4669362a763203c60f5349a6924ea65ef88eb18254df65d188e9172d4dee2a985a90c012b866b68ae127524df45708d6d272649c49d893b326f64d349ed93e507d213ec3bb85110f4621a49d2926f26be1c0446793e9802a00829edd3b127664d346b6939327b64f9600c870124dd4f8e3288bf8a7b735b428887a30d4205f443d804115494f5e52a90c314354dee9388ae126fa4ecc9d883e91ada4e4c9df84fb0eee1e743cf85110a2a006403c86990e221c042ee86d910ba0cac245886926be4f649bd53b3a76235b49c9934d26e64bac00a91b1119a3faa89bca55226e286a9d8cd6d272613ec3bb84a10922316c85f8e2b003200548d88511142a1f543ae8a2719a223947f5879d0f4600847f69397847631d29becae11ada0c1c24684a305f212743508699081622c49be4c4398862eec1c78be0988730dc621537da77e13ec3bb937d272e49643d193b2a72f1e743d09396a6fb1ddc42e93d72762488e6108c272786300c5fa8a2719a239da570cd6d27264efc91193e527c612b49be93c115c215549ed86990bba4fa44338c55a7d6315461193ed91ae304a9f5cc27183223b461553e990ba132c45853e39ada4e4c9f153e59ada4e4c9f2937d27822b8434c93e78e024dcc3ce926ea7cb35b49f1cc5b27c31a84570c019002a2b8428953df86664f762908c8ca7b323445f5921b17f14f569b98019002a4bac89b91b0a4474efc6b69271012e0c1c18182f90d424f042ab922327aa217443393d8a7b722c42668752a7b31e9c43588b12526132414153d5812e35b4350809f24454f1e9e3888f11162f2a9e3cbd3112630829a7cc21184e37b4615409f916221ac75d8199013e144a911c0971ada1a849e08699060e13ec3bb93c71e764f549a7849325de1e8c9da926f10d2265c5e88c1f184a2ef45c78ba7067228a24cbc8cf132e488a9c5c0c127154f5e37f926ea69f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f8c93554e391d22f02732d49d23223992a70c42920254f8e9f18867000547e68fc8b94a9bf2f24a6ec8eb1781417610f905d15314f8e49a80032202144c288807700f21e743d193e310d2231c46284650e32444426f84e307b607caa6dc63d13f14f8e880934a9efb3df49f18be69cd739ac6004c3d984a1adc6094b37982a2fc461e8b3717fd536630e860e9d6708ec7594d499802309460b8d4917e551cea099473172950cea1994a0a9af1bfc34c54d581e23deaa69c87714da32bca68c8cd2831533e5e78c1d171a2eeca66c33929973f5468d538997a62e445df833904764e2449c54c98136093aa45c85509c9417ea45905f0c9e2f9a8c9cc1f23263042a0ec017002a5072a63ce0b23ba0e226d2cbf5281a300c3098da513ed531666e8fa4a7031bfc9c054c3818601027e2cfc517a54e266579388a9832f4435b8bc8a97f4d4c61554bd91a22f22a5cc70529721a6aa5dc73f09c552e60df874ea96f0c8c27151918b0a4642a5ac29f29670c6417042a98552083aa58c0410086004aa57cba9074e2f92a56c5850e021a628b9c70522e5399e34e86a10e2e399aa55c0ff17d552a602a83e3050531be6378c12a94f2fbc5b88bb926a23b0aa52cb9f14f22db2a1bd43717fe190c5b9429b880a1004176829aa9471c6449a88c6a8e710cc5e05427903a2322681cd0315553c1e0cc8f069ea32f145d88bd708d63d429a6cd9d175d406680c8baea4e70ce46464ac183462b02735c6b717f1317626f84e307ae3b5a4b6c96d0445027e19c8bba8007352c0018d6d2015000e04f8002817f02fc020409f9a96144c6b6807700f21a840bf801b24c1000e62e8d4b112e000c49a8777269a49cc38187010dfe4f1c73386a10a224efc2aa87a710d6521c28782b90ea6027c0f78a5914ce509ca388e6aa84f2f3c70d9473185549ce62e8d4b269a000c49a87770f4a1e9c2ab85131ada01dc3508c5502fe1b6444b84fb0e2e1c4c9b9886b290e49cc15c88b1013e231420d831d060a0a0c1c683d72706386ca518bfea70730c443b8a671b52345c9c188ed284d528e4168b72a93303540194c5d80065264a518c5d25dd52763e283010f9551c61ca83ad16c131766a5870318ba51c434c869d0aaa154c2bf874b037e06549b9949d00f5528e0019342a18700548d8801721864baaa50cba714f22dd2a4fc38d09c95276414829f0f8d52660018935293a4bbaa43d499290d52766a5949ba73a523aa4cc24b07060e2c1e28110a91f232ca478698a92f233c5dc5495863a137aa49c31d09c952464678c12a91f175c73340039a96000c2898d6d00ee1a64350900b0f8a4a7c6ad5489978211dc5d55485919a2f4aa3dc2a90f8d51a615187caa7c32bfc1bb846b16fe2b145cb51fd980236745f9450f9d3a47f212dc3850706010412691dc80074f849e3893509f61ddc12d8d4b269a14442aa85530f42144c6b680770d4247ac0ad81cb00061bfc3a988b1013e07bc435841b09ae0e14a3491b50a1e2f3c5dd9473890250c2287cf610a1e299c735d43710ed143e6d48db1132251cc5718e69043e2dea001c25b1a964d3428885550a2635b4350807727c21e842a486d9278e24d427d87770a1e51a4a3d8c3110d6000c5d28ad3162a2d445e78b8d182a2eec5ff8e9d072212047a440039ec221dc5338da911ae000c7358b86a8f747ac31a546997a630ac5c88bbf26563a1619c839f1bb9143e6a58d6d0d42144c03b8d5b0036072c8f586350e46026c8ba425ba7c21ddca3d94850a1e15542a987a104b5318660e8b8d18522eeca348b1e84b71bfc6a586d9278e13ec63092590ea607540f7825b179e307461493630faa203c5138d07147e22fc3db83f520f1096e4668bd115ae2d5460f8b8f18022dd440783b50c9e21dc5338a6d14ca29bc6d48caf1a0e097c8738d9f0ec21dbc45f85250a4e096c2428f871fd204b2630cc2b18064f0c5c88ca514da49643a981ef16ee0ed432788768a1f4f84a3d94850dfe1c043828d4b0db24f1c27d87770a1e01dc2d494890f563a1492c832910ba2004a4788cd26c62fc45ff8c61144d523e5f98c0128fa03fca46ca83117d522e5b4864b16cd3a169f792eb10023a12a44c7011cce1c143d586a123d64dcc72b9258a90f005479b8e0b071552169f09368a907305432a8b72a90330dc6218b92a8ff12045dd547d97a212045de547ba7c251c49b48d4b28e951e65e88c29177a30045ba833909023d342e48ca0a8ef30ac5df93c316ee0fce65283a107e551d62aa85530e9151ce8fb8760a8e3406c28785af0d3151be10f8ba6a7c324d46a588c7260635b438c871727c151ae4129459864221729cac7170e324e529b9c01502fd42666a58748a04f45c4412906923ba0e2a742c31f10b92b86404880f183524d649a94591d0a409c27984f521322b842d78515277e1e743d193730da651ac03a88670dae49ac246801928db1c042ef546b990601ec362926ea6e7007c251849126e60cbc351819b081e102c03d82e110d208b2a31c79d0a1d518617f82f905c13a1627a87cb273e311c20786a303a23a1284ccae10b5e14542aa909928b213cc49a86a509f61ddca3086c318aa1284248945b186221ac15c8c431b2e50aaa30c93521324bbca11c491285d4dce251871700314266a2c84f5126a2b849b98c832132500e15287caa133) (ReplayFast.packedGroup 6 0x1f5435b921b194a300c53f8711114e006420d8321243d483613d879f0006007c3ce8869277e13d480593c102a20fa41b7893509f61ddc906871100320c8443d885d20d20e0c9b0520d87d21b64391809b049e4f64906935ea7831c5c755801886df09ec433800309ea1c1413d879d06de4f04350436f800613d438287010032527437f893504f644043cf879d0db2007427d8777289e0dbc9f793cd18594fbe9bc8c1f17e64fdc600537991a62f5c90d8bd486df1cfc1f493710db20c840f7886910ba2c1c400906927de0e2c9af9379151222fca479377144e28bc668825f06aa0dbca43d00d17ce19645b4500d8c7e190c5b3436fa01a0dbca43548fa0764ddaa43cb831a362ec2a31c391066229d2a27d3bf10f21d4aa25c8d327ab2f5c90a8bd486df188c1b7934c84f7000c27a827b0d312d6e466887717a22e9ca378b5a84f7000c27a801d04f64f54350900b15a222c2a0ad415183a2fc45ff93f7901e4dba9ead39d04f6000c27a801d126a1a848058d5b15a247240ca93690aae49627d1ce3316d9155e38084e30642006213dc00309ea24d4350900b02ee054413d93bf11621144224807b0a1a3e8c2ab93bda5c630ac61188dd17c14b8ea2592e28aaf4e943bb85570f554e969d28c2b17c2237c60a53a5a74a236446b8bdaa74b30644788be48aaf1b6438086ff00320c7c42e88010aae2fc45ff936f8a4218fc74545578aae485e92d88d917aa4b1c5eb4fa38e2e006498187a50a1a01ec22888b08aaf2fd47d18c0284f7000c27a81510d4205dc80591c926d21bfc00f93d5273a496419086d909f61ddc9df885d100209ec286855684f74e749ea9259064209ec49a92a9082147269ce87170e0600649b6937b28d546462198a56a26f0bdc17050b9888a406e14e94b29f432eec23b8be09883195c5f54a5f853a53ac1704553988214461cd839f16fd09ee14e8301277a01ea0a8d00b2322527400c4003926a054443380030d32168ca3188c724de51d480d4003800605444339137126a13ec13d8fa12392402c2a991010e2e1c4c52f8017054e3aac2888410987b2e8c6098bfd187a2ee485b8b7094bf285452a8a4f14be239c9fb80208aa7000c0a8886704f63e8480591c907d244dc49a84fb0eee4dc485c936f24d649bc36987010dfe005c153841125524eb42a987a90aaa4c8c26c8309049a4d7c9d29217119e2ee4a05c33120f1154e18e8552a7075034a05536fa6de05429b0d35f26c204749bb536191a248ae60892891c0d42e63bb8a1514aa286c46788d10042293c3ce86ff142248ac52f427b926a000c9b09383220209ec4628a4f14aa207485c538382a24dbc9c14511a9da0b6c28887a30461507e5db8bfb105a2dba9fbc7770f3a284446287d50a4220046eb4b0f9bbe2c3a9c1c93500064d846b691c927ad0546001893502a24e0c9fb941ea73b4e74977541f916253a49775383926a000c0a8938327ef35b46fa53839db622c49c18cad144a2954466942714354e0e76d93832392402c5128a550126238c9ea8703149d4e0e34b8412a6c344c434b94a29beb1a8420687ca84f71c640be8ab1283d0546001913727ee09eca7b8fa1201605444588451089214449df87a104624e0404d85dd26c1054600194f71f421a840bb900b0db209ec0a893f7226e24d427d877726d2496438086ff002e0a9c1908411088a01ec2d4885d100241a46fa87a10aaf4fbca0a93f28aa7091c1844549901e2e2213dc15100064fdc49a87a70f4a1b4c2a992ef1162114422494f9289e35b4a5c87010d42005c2068247061209e410741f584920e0c13d820e82a34fdc0018e6702f605440fa87171d56005a0fac935291d05460018e6702ee05ec9fb801b226e24d427d87770f4e1e942aa85570a92516ca4787170e06005c153949b223e07d407194872662054415c8c43270650aa9fbc00327ee3e848e4900b144a024ca728a1b27aa2364458844914b95396001893527ee3e848e49137141e1a840bb8095012600fc020900b0db21c4c3818a5f272a22c4946841b089214440718a5b105a07d42aa94e4a9f7173c2ee885ca9f31a6434e85a302ee01eaa7bc6990b46144aa7ac2a1041d53ce4168a5aa9e30cc45dc890b16f553be6a48955287953b646388c50e2e3d0c41754eb84de0c22a37d46f171d53a68809342a9cb054450554a3855a10629f1c7d517b944de6a591370aaa144289bc86910d644dc9f19368a703005c9c08f4305ee21729f1c935000635b443591c9226e4f8c62d94a3002e0a9c208844326d94f8e5128a5511c6293a9d5c86b268544de2898079000621ac9df8511126a4eac3d08997226e08ac10584110886496289bc003126a35b443591c90a264eac28893bf132e44dc03b93e3212e110c0f7947508220384380836509b621741808834a7c7265c92c5137a26244da9d5c86b277e265c9775381a756005a8b9c7c5293a20ca4cbc7030e91000e0018867132d382657a8b3116fa0b045d54b1381362c4a4cbd3e3000614443ce926f29d6000c28887a30f3a155428980771ada4efc6a593e3126a13ec3bb94e5270245cca3a875303de53b4a748e6527421b64369899728fa3822a76c3c329d9539600185110f3a5392a76c38523d61a82a75c869000553a65e98c2d184e2efc3ee8b0b28594ee646793b8a9cf2de472e8b92a9cb)) (q (ReplayFast.packedGroup 6 0x549e4668bd08b2f15044fa8596835f06e40d75525977a51f464f552388520ccc1ff552187560ed45af41af835e04aa2cbc5430a8a165c2f5551f84660e0aa68cb8f17a253445de947d147a0e7c11d89ab1eb5547637c88beaa373ceca674ec988d23b22a8ccb7d073e2eaa71fc50f183a2e345d28bbb179e0e4468d823b090238faa8bc44505a61042a8ad44926d13e867d08c2aaa2354445f955139a0203faa88c6b717d5543e4128321061154365f985211801542e411885caa13127c24e8016aa0f1064184817b002d54169cf81d11fd5540e2c384f90f8a176c8b94833a2620ab410785850f8e0c1441955018a5a13e2a7fd449164553f634e869902ee15ec03d54f9871a0e0aa7bc17d195a422c20986a32892069c2d286d6a9d7422ca7554f5a89252daa77c4451dca53d2629c07900ea422c80d817d18a63faaa75c00f082552de3a785590e99314e62980949fd700547f5548f9bc22952a33c38b14b551969cf8ef0a8931b04a2454338cd229a28f7d39f03b544de802863883b720840ed50b38032477485950458b0a207c3e25041891a4d82630c92b13160c52494c80f1d15084e1098335046e24a2623c5810031310603c91ee9647194c6204a5f87220cc411d8b22939719a4822493585b6119a1b7c6a302fa0a8414e80450a6209ea18bce11183909ee00c817b0d45000e13d8935118e318418b80030b5e44dca32431784f624d44638d6d000616bc289827b18c21a8c36186c91906007449a831702fe06fc1b787a7274a34c4a5b436f9ada000c2d7851304f63184351801d0d920c5c0bf81bf012e02643618c83126a272c6238c7110960b441b749cba77e20d482b93a4862f35b400185af0a2609ec63086a319064efc820893508a2500c0bd89cb0f4e1b4c2ef8019062e297a4e5c0030b5e09ec6308c8308a20fa436188970a2a155482086a5126a13ec3bb87a110d618c42088c31059a4e944e984df071a0ae46cb8b1516a2272c5c6540b971a28e45d24c6184f624d463091011f65318663080030b5e1454289801d0aaa4efc6b6827b1f661a8c362946698c3000c2d7851518c21e8c89b8513277e35b4820827b126a3ecc35186c502f601eca0186d30bbe523c00c4c61800616bc289801d0a2a15549df8d6d04f63ecc35186c528ce24d400185af0a2609ec7d98c611ab21b1403d8d6d0d4614542aa93bf0d4a13ec3bb817b280653ac3d393ad285e4aa45348323193a137ca1b838d079650cc6148c1d17762e94442940aa8672a4ca1954eba7da006441288c898c3000c2d7851304f63ecc3628d6d0d46007428a8555277e3184a33c17f037e1d42630d2ef29d6000c2d78d6d04f63ecc362807b280614542aa93bf0d4a24d427d87770f4249649548a69064e50dc26f838d09ea53bc1db946718c153be6cb8b8d174a53b610f89f8a9d7000c2d7827b0a2a155482086309ccf399c12754e59dd23f1282cc6c50e86416403d54b9970639745d854658d864722a27c74509c54fbe61088d317b94fb641188c8a6f701140208636a6eb0c9c63882d118b9489695482a51db64836116832725520b8213dc0030b5e09ec89b8935241a440428a87a310ce1b5c9a580750342069c9f7520d800616bc13d9137126a472436186c50e7649ac03d851323260c6491251c990ce49ba89bc79d0a29356e954841498df4dd44fc455797862e045d78eb317a909ee6ad80030aae1b0c3648c8304f616bc49a87a718de305461188f317c20c8c8824c6f9ffa4fac38b871900320c5c63791059a62138c88284de9ffb23549f64f79a85631be63788f11e8b23b45ef4e6785fa44da6adc0030aae1b0c3648c8304f613cc2d789351ab6399c9c1831b274a3d142aa85149e8b34c427184df1e8a04dc31a4e679ab6000c2ab86c3190616bc49a93a51a620c9c27194fb1ff9356e00185570d86320c13d87170e324dec00c88251ef1272e1608bba8aaf155c4e5827a8aaf4e7438180030b5e1cec13d8705126a49642ab92bf10d9272e9b48719239113d6a328c2a86df138c9d2427b9a96000e00184f504f6219c1b7869890ff52cc5d3436f86de000c27a815104f6007449a89cb10fe440473387191ab62b4403a8195241a1e8c9a593ef89c64444462520d9cce356c03b851490ff272c1b7800304f624d493784f5003a4efc93586a11ab648340ca887f0ea54e0e3888715003120c62ee8830a3271c04382801893970dbc00184f502a209ec49a84fb0eee1a848058177270649bc9a588c50e2e1c4c400801927de0bec9d6944f18ba1e8c20d8f7d29de1d745138a2f194a33446948a7f2326272c73586b7295552ce5f98b8f182e1ccc5ba5407a80e2f72a27c01f289d4ee635b8c10a707000c27a86a102ee402c1b786d902a209ec00e89350eee440438086ff003249aca4787a307b20c749c184e509be07bc20d8369160e395c9dc93f6a93707bc5bb548fa4d6007c9f7944f845a406c28687a8a7ef2ff45dc882d16e14fbe22183cf27b3104417a84dea79b2fb45c48bfb17422dbc9e0d00d1551406e954901b00f50dbe1b7827b0f3a000c27a801d0a2a01dc6ad86a0a6c30c84271520d9e0e356a1b7c27b10ce000c27a900b27820dbc906921fa7ce30b460c88eb17c9483613d800309ea054480593c126e20dbc3ce86d9126a13ec3bb920d184230b45fa8c191cde) (ReplayFast.packedGroup 6 0x1fd443593a5173e000c1938d3129f64354adf8d270f42441430081d125da4162693d075170e0eac52c8a3514ce21dc31d8c310cb61c545b69185182248ac70881091a4d4616a4e82a320e5435620989b5091a416600c90729eb3074c34886d90d4a23343bb936924b21bfc36287010e0a1b04a24873b064e30048d88641121a2fcc3d08fc71eb2534424984e309ca106c95f838d16b53d666d188211eb13f1e954848d09c5074e35288d70eee074c82c87ab21aa1b1c64186c3064a21ac9d28b2317d62e7c6988509135a2db41eb84df09ce070c8c28c11101e33ac51a8a6701fe1db49648bf90a2e3f1c5da51858d8e34c464183250fea1b0cae1822528524a7c52750d5a0b21eac0e986a5119a1ddc9b4925917e64e8436094490652195c2849443183e4ec486a92bf174e26b45ba8ceb146a299c07f92c9180246145de50d597e6568402a8b75135a2e9c1e58229244a0d9411980c721aa381aa21cbf30cae2f44352957928862e9aae9c66914d2574642487c6aaf31b146d1832928921b04ad892bf129e50a411295a314a941660e988d70eee1e8482c86c719061b0c3fa886b274a2e1c83a8b9f2b7e000c1938d310756296451a8a6710ee18ec618865b2af218cc5b68109245555e631d8c310cb618ccabc8b6d02063414ad28040a0b31e840e986a5119a1ddc9b492590d8251241939059183e534464786730e862dd46da8ba7257e381282cc6c10bfe1e8435288cd0eee559c40f88212362079c54d875116ea18ec3329479092a41646da92bf0571074e35288d7119a074c3d595d119061b0c192886b274a2c8c5f58b9f13a62ed4706ce0d259157463d586a526d249645f986c50d825124194865725521424ad0805516ea26b45d395b1079608a4912848b091a0d9412a95cf803603824d6d32901aa26b45335225879608a414141d3919a235c0e987770f42489464186c310d64e9483a8b9f064e274c9158bb529a70d0c51a52258f42233446b81d30eee2e3c9b49259183e1b049548c8f0c7619cc82c8b7509160ed4a694c8f8bfe1e845c7877714d2014c5ba83b50cb621dc5338a6d1b5232bc7318c8f1c21074e0e987ab244a1b1c64186c30fd24a9c19282a52b2208948e98a4ea44b4da492c955d0d8a512419492a91b460a94112959123a629520e9c7a103a61b1c64186c30fd24a9c43582a5274a564491291d3149e105c0e495a483a74da492c85ff2aba1b14a24941b054a207c41091b102f6123c0f3933503a557369a9890d17fd571636392a719060c9436184692b8a3e8462e94eaab8b4a4484584110cfe1a541b78630ab775714aac5145a28a375466786b92b75572e3f4955d2b934a9c45855c7ab7e2962adcc46908e212045f095b91775570e3618c830d8e1fa4ae155c5864a1fa4ac884512b59570e82b90450c0157065e28333173556fe5e48333173d56f614f927cab770b1c7c755b99a620efc4f34545814e028459e85210a8956de2459571a55255c2adac24b1c150d3e1a78612ab675574ad855af864a56baad8c32907964afc26f555d8bfa5572ad7c3cb08aa137aad6c2a523a6089451255ab81c20d924f8ccad00f2112c11482e105420a74ad545bb923627c402585baab571a7434c817b188e02542c555a9a892569e3a781950d39569682294b5802e2084a3d42a38b0e13e43cc8e1e844b089415182e09e4308a4192807500f20f2c95f959b2b4252d41b28f2101c1568e0f38745253e2172ad0c3d72b3f07bc273559d8b0e2a12acdc1e7129d56666ea8bf2ab2f067c3a755958afe44c2ac9c6b7149d39cea7b8e73002956462c3904523de09eaac7c1a506c956360bb86a2ab1705dc34e51ad974a10a48d655898d8617fc3a788b10e92067c339869d02f607c2ac3ca43198d55260be94f71afa106438a82ab00293c462ff86ff0cca552478887511042079c7f54c6d866e31b2ac2d1311db615fc9545583aafa4892ac0c8190a4e1db2abfd42103923faaabec48d091e3faa788c81f0bea14bc788557b893e12747f555798b0e5402abbccbd1cc53fb600a8fec9bf70bcc6fd45e993de17a2a0dcda3283555d69d0888317c646c4954957390420c8424691e709c555c6209841102ee558283ac88f20e955763f580032ab955be1db852f0a5a4b9c57b825aaadb1ddc95f95671002212c40f88211cba46c45de81e71c0908e611c956b90361dbaab4c59f0eb9559e2ff95632acb1fb482b556380f607b4a7a5561854a01eaaafc7cf0ebd55763f5857f0d8216d2aadc03d00761dc2aaccc832579555e3f486c30bfe22c4a5b8749033e19cc34e8699037e15fc69881f0aaab15fc2da4e638eee13ec731800292270b3c48955538a161f8c3ae55518b8244d2004c9b313020022801c5b1000537460f78a9a949711244584a4987561f9c5248a4b124e035c8018dd106b5553e339954d837e06540f8554b8bfe19943a4434386622962004c343001215bc3da87bb0fb2421aaa4c5ff0cca1bfc82b94490e91551e10f91d0aa8b0cdc2305543821655062968044aa7f381c60d553da5ce0e12a7fc63b29fe1d343a481ed2a7717f403d55398cae2f0aa9bc3b107662d72a9ac80f179554ce382869caa63159c3da552f8202010237dcb3d16021beaa96c6390a9e18caa95cb99072a2ebaa94ca6916ed05d69b488cd28921bfc52a81750d39))) (q (q (ReplayFast.packedGroup 6 0x74c3bb886b0dfe1c043828c6d14ba0ae490b919308361124698845d115617f400185b50af651e40a387ab283a0ca4976885d20d23584287953103de135c02a94710506084475f8876aa630ca482d84e507ae19f20a3c6ff0bfa000c2da857b1e661a5c38287010db21e8411894d1028d53ce6738ae2828f416c33987a128f217f400185b50af6106c0a3841b0642132c26a8015002e3f8496e94c729e5051e2fe80030b6a15ec3bb885d241a20d47a181470125534639e81ef2559051e82d84e5071a051c43b80c514ce29940738db104be188c5c18bc5043e2b8aa3cc63b286e07bc82d519383a6118c636921700121bfc4358777116221444278da103da1d4c27384e30c760e3443b8a651a0e464ca3c87ab2b4219f2a3cc7a10ce60f928c9c4690e0a1c0436c848b09264f1c8c98015002e22fc4078a14a42f55743f492f098db002438287010dfe118c43586d903a623643bb8af9166a2adc5cb8bd71c561904a3c925b242e222c40787a11d163d8c5bf852510ee299c6d48d171b6229648378df918d951e643588d9172e1ddc3f495cb104222c49cf87c724ae0b44724888f066638ec52c8bad16b7299c964446380121b64466877726d2496437f87010e0a30048d886410642118c9b88c1f2762505474587a10bfe145c2928b8f28f2461420d953129a2400c5d383ab16b5400e1db92bf09ca1cf40f7805320061572a98c64116aa2c6456b92a90886163c5d383ab10ee299c6d48d171b6229648378c6d905631b40195479919a124c24694d0a30b1ddc27184df0e7a07bc1c6805310ee55dc2ae4463a4b200249b48701119a1c148d883210dfe300432086d903a62364aae95751042479c7e38bd108c61eac5f98521191a0ccc15c92bf129d118e1908fc7119a1ddc3d09097171e19cc5ba9479076a124c271841b257e2d6a004c1d311ae1ddc0048463274a41d443582b90d3a1a642b38c8f1822203c8c28beb200a52643e788b108921174adf91eb0c722fe4a7fcfd5295552666ea948f8f6a28fc51351858d3a21ac3bb87a1170e0eac68488b108921174adf91eb14b254b45338c3110ed34263e78da121ee05dcadf4c8f8fd215fc97844638012074c231869d0d322974647948f200a22c42248d3108ba47ac2fe86391e39323e52e8d270d3a21ac3bb87a10bfe52dcab1874903de079c3f9863b0cca22c4088844909ae13349e383850a1e342252ec7f508b622c2231c00910d6074c46c8c8f1a4e496c44591850f562974a4788b108c60664007548f909e56a46d04a5d97aa195c4358b97195a562c6d092790d3a22c452e840d081607d4a21cbad066248ae6ec92c8a30b2e5c55b8b3515f21ddc3d085ff1ec62dfc3a4863b0ce621dc5b28a6701aa36a468b8db11bf200ca693d55d0fd201ec69388b0991f21ac5cb877700ea1fd445884510d3a1a6492b91eb111e0ccc0ba925b101e0acc5ea90050c722f5c4f8cfd501fd0ace2ff94b70e9206fc33981f082eb1fd4458845100ea1a748f582d11bc2555c82287c70a66212441086390e9e1d249b981e50cf900260e988cd26d2496400493a117a20acc0ba8c1f191e1e845f994ff13e2461423285fd1e3a1d3c4e581e7099a01545ba922b079617f43d08bf306521ddc00185b510ba15dc2bd9069050608441138ccf14aa329457b8a6d177a0e8443b51858a121ddc03d92bf03da2e9c3a783331eb217849978b75139630024f8c7a129fe0ca45e895a116ea46140f6807b0bfa3c744f8929f86520f2c26f920d2457169ca6b520d8bfa000c2da885d25da15dc41a5185865256845ba8bd1129e27c67ac8ba682eb0acc466925926d2074caae8de113e201ec3d581ed2b521d34427884902ea349e0cc869c82eb496419493692b4219f43e28175019a5692159c8cd00122f449d0925926d2074c3bb80791a4e307c64787a117e6195c28482b3257e2e9c1998f5916ea272c60090d59e3a178499742b3983e0c9c5e893a12b4201545ba8f59174e566c91282b304661f3c703811d2b313d6619980d51c870eb48a442b3864e01e4ad88229244a518425882e104920aca647c8cd00122f449d08b5515ae49649b481d30eee1eac5c794b7191e07bc31d866516ea30041da887714ce29b45328a59195e097c19f83410472384472a84609a4f01e45e887ed13e21eac5f98f210cae2e9c1998d2705a2390c0f395d10e9d390e6f087ed2b4a295494f87c69a4f0c9cad08b751bb24ca24f8d4b72ace079c40f882123610026466925926d2074c65680090f420ca45f9865713e2349c2fe8f1d0e9e535c0f394fd0b4e15dc52a885d23620a9c18390690822272c20d844309ae01545ba8ba70506035499483ad0422390c5334d27ab1601ea4f8d259119a4da400487a117e6195c19481d3195a1114ad08d2726e2307c9d889f10f9e213cacc8f1d144e535c51f953093e332b419484451a4e2dd428489f1174e4ca45338d172941349e03a8da3044a523a004c3e9119a2d5458c925926d2074c3bb86810f562e3c2ff94b70e9207bc0f681e70c7619945ba8c01076a21dc5338a6d14ca32bc12f82392b02395462580092aba349cab14009ab0229046d88d171b522d5458c8ad726e2307c9d88a591c0e346c6fc901d29320022693c079171e368c15295a52ada48320e9c8d70eee074c34886931eb21b1c64186c90d86) (ReplayFast.packedGroup 6 0x12a824c3311116532a801c86b0fd231b482295592b761b1cac142d38d8622c442782d31b413fbe9d28be10d8621ac4588ba5109e1fa46d0925b1116203c16986d90e021c147f588ff179e11c46fac33319e523fe91a817708ab0bfc20942d38d86569a0a3c0090eee4da492c8c29028e0b4c36c86ff17fe115490d8bf088ab1c143808feb0dfe1b6420d88830eee1e842ff8b8d08aa30743ea88ff179e37d47f781ef16e6203c3ea8bff11062d4458a8ad3286e3c447458a4314fa2a2429387b7114e22fc14990489fdf1c043828feb0bfe1e845c68455183a23fc5e7832108361ddc84b854f299e124c2729003071a46bc5d24df588361a9436088a7257e29dc5d28c8f866633c247fc80f06421ddc22292a9088655f4a248ba50e6e289c6688a3f1c0e1ed43db82330ace0a3c1848843000616d222ac7a1171a17fc38287011fd60c8420d955d10420a8c95492bf283621745e78ba50d8a1f3c199909714ea19cc1d48b7285a7051c20d8009185249649b48b5115a61ddc34082d317e2115460e88ff183a203c3ea8bf11106111495494490bfa3c7428494d726c6159ca4748ff91fe2f3a48fc5670d3523fe40787d51106142490293630a3e146c5138ca5147e29fc3da87b7114e0a4c35e86bb123d1156004936924b2051c1698bf1185248545ff955d25521154a6b869d200a06646fa445580124da492c814705a62fc4614921517fe55749548bcf257e2e9419988830d4a1b14a248da305a2574c5b980d51c9634f2169c41b1852220c5a88ad30eee1e845c68c8f183a1f5440788ff179e0b4c5ff845503de2dcca1b8f11148629f466388a70ace1a9434c4f119456130c51b895b0eba33e472a8e070682140c7c344558f422e3420d94b729ea2a6c352845516e62e941d4833313fd23fe20d8445088653d45d281ef043e1cdc5b98a3101aa0ea447f4c8faaba4aa495f9567179e2e94421881f10420ccc7888feb17fe079ca5b8a9b19e21a945b98c5393ee423a30bc49309bd0a8e190882123cd051e0048c29110649649b48777028e30743ea880f05461b6437f87010e0a50547f587a10bfe0c845c68617179e533c24984df071a0edc62946178dfe2ffc38086d90eee55f427181ef03da50dc745851729a2000c2d8951700f50a8e0048147183a203c614925926d21ddc15187ab17e20ca4ad0850900aa2dcc9b193f30cb2289c5178cd1147e34a47038cc70466159ca6b86a52892185c91280d517490a8e0048c29028e30743ea888324b24da43bb87a1171a0a8c5e782d3299e323ca5b81ef16e646b4004925926d217fc614814705462f3c3bb87a105a6220ca678c8f296e07b40f387490a9e46341db8fef09bd46364258321064e3fac03d85770bbd3fbe9b485ff00124964614814705462f3c3bb87a105a6220ca678c8f0e92153ca5b81e703da134c2498feb231a01ec90685771fdd46361db8f738d32175c42e927f27161a72647c7a1171a30743ea86a528920c9c647874303de079c0298b73286e46b419385ff0eee0edc26f84931fd63dcc2ae80031ada3fbe42185de9ee70c9c28b85db062e217451a927f1b0f345c6404c8f89ce38141c68c53974a10a48d742d3979e2e342ff8c29183a1f54332875114d2079c5b991ad0cca546cab7863085471e845c685ff183a203c61487d511062d445698777054652dc656874903de07b4070863b0cca2dcc5ff82d318a62e9439b8a2719a2097c67883170472407472a954498a7203c3ea888308220a3c3db8a43145628dc8e88d1b0422361c5dd42a38f422e346148c1d0faa1ddca24832705462ffc64781ef03ce2dcc1698c529d7f348c39b4c538822545c15082cf0006314a169c46909162eec1ce82d2991f139c2718a9b071a11a42458b7317760b4e68d823b01e228f44d5837a8547512436287a1171a17fc3bb86650ea229a40f382a3174a1cdc5138cd1062e145c31842a38f42014c15182d32a2e0b748e984d12b550a8e00190570aba14bc6618feb044b0a742084147801230a4441925926d21ddcaae81470db21bfc380870517fe3fac90d832110422fc48f387a109ce138c7e38b8d071a11a42498bcf17760ce47b941d393460dd20a3d3692aba0024614888324b2051c3d58bf10a2a0ca4ad08509242a01545b98bff0cb2074c5e7822529ae52b434e900502b60a8c5d280d5191e07b46fad1eb0c71323e199842909ce138c1c6846906b23fbc9c342a386525574ad9894f2b3636440f6922500f5089619481d3179e56845b987770d4a1b14a248da3044a118c5d2842901aa0ccc30b89f71402334449682a306b228941c695a309cd118ea2483290d8a368c11295b3129e4894a1495a30085074e0e98de1257a1fb4ad641d38d8a51246d195912b59051eaae95671086212c40f88211e223fac5ff81e709ce138c54d838d08d255f424a8b73179e46345dd400991ae074c00486d908c6051c9d2907510d60ae46368c11101e323c20d8449115656fc5e48d09170e1e841948b2329f63d645b683d71bea11a424084e5176a07147c287229beb41d445f95c7150d342610f83ab22a1323e6368c1110d641d445887cf10a2323c5c387a117d63754a4c8a270ace341c35088bf08d23172647c7cf21ee3424adf833125e62ed2636c7e9208a323c45886a1201637d4a4e845d26e5051e23180090db2)) (q (ReplayFast.packedGroup 6 0x29bc6d48d1714b232bc12f95531d020cfc2b984f5221a140c06981471b7d15ce52c833f068236a4aa986bd1b7e278442788f9163e15ca059c00900222f4c6168b0b18561a940598ba908520ccc6848b910f422fd432b84638a125042059c0b326d1051e98888f88167002400881f518561ddc3609449257e0c9c05987a1079608a4ad08bf506ca015497b8509018e118c9d140b383ea512419386c1257e1a94004801117a630b45858c2b0eee1eac5c885ff056602cc0f781e70e862ddc02983b510ee299c5368da91a2e32bc731855d0a2e2c5c3b683b72ade2004601885d221a031c93f40b39c0a139c5df924520c500460048c2d03ea051c0598e0f26d230ac3bb801117522cdc3d0832917ea195c6ea8ca514da21dc994838d27e22ddc24590f08023002461681f5028e02cc7079357195a4da41f48c2b0eee110c00887a106520f2cad08bf515a2137a008c00903ea30ac3bb87ab172252dc2ff81d503de07b43a482b316ee038433283b5180621dc5338a6f1b52484c6cf875f1d02084439783650c1a0edc0088bbe828f4da40048c2d03ea30ac35286c128924aa419381471c1e28945d48b370f4256845fa8b7725ee14244d64b3798561ddc3d58b910bfe1cdc1d582b319f928960048c2d03ea4da43609449028e383c9ab8327056a4aa435283e918561ddc51287a12b5e56845fa8ad189164bdc2849476944b07d40048c2b0f562e442ff82b30e5e0e341da949b09cd1cbe1a284b315b62d643bb887714ce36a468b8d732aa6229c8848e98816732b40598de12552286c227c7eb2b29051e22287ed054a56440a38416856718ec32d952883eb0024615877724b21cbc0fa8bd3089e4e944358ba9295e0ccc34e817503320acc9e390d117e9213e2818a5906820cfc47c444f8d864e920fac72f083649640048be518561ddc22892a708a6113c64192790fe62ea4a578cad0006286c9d285fd2b12003c3a485b50f561034205817b0c7615dc0fa938110ee2efc1088a671b622cea397d25905a64e92172c2a5082d051e34a817d28d2286a059ccad1bc2286c1568edb082e07240bb8da32b490026004814705ca02cc3978d31115a22ac001884f0baa173c2da484f8012051c05982e50e5e22b42248bcf08b20ae46368c1d101e223c36c884f0f56289445f846909022eec1df8d61244256d2512cf71150d213e0048147112e02cc172872f1a6222b42248bcf08b20ae41998c6d183a203c42788ab0006116c3bb87a10bf608c471f85b50af628945898723106a488426a885c944b1c547f5832125da21748348f432496024a427c88f09661b645a88b15106e1c9c37f87010e0a23dc5ff94791fd62a3464682e314b2149c543892b090a22fa397c6d908361ddc9d28be110d61bfc3808705174a2ffc7f584d7179e223c23883330d2e496c40788bf1512266451b8a9901fe2e343d08bf08d2f1fa441087c7051e4f4c1ff44d78d864a9c45585fd00064bb42da869708320c0417a885c81670b9420d814700121ddc3978459089234c422d845d057222b44558bcf001e1a64636888f23d615dc2d08c1d09ae30540598bf1200a142431c94470e622cda059c80f0666223c5a88ad30eee1e84a968b8d26a62ffc618821f191a296467885270a4a281451a8a87132a188c70388bf06ba02cc8c944d78eee1d3c0f781e709ae133426c8ad11fd60e1442e801b1c7e0c1494987a126011cbe172814700124e945f086c30e5e2f3c4478471109e05d492d880f1449213e42795971b4128964358ba5179e0ccc36187770d3a1a647db8199056647ac80289b117e218e451b80ff17fd05d60ba8d268e5f21ac5d286c317c2106c3bb8451254e114c65688ab24f2003c34c9589144a1034205817b0aee1eac5f88017048e07d410785091776084418bc7611a262cea172c14700121ddc7f7886b05720c5c36c8fcb116231b43e787f31b423074445880f0e5e2f3c8d68b8d0f4256e45f888bf0a120b928d6c333183a4636445903ba0761cda882c6d903da138c2348cf28e5f05dc35085d50e5d3f2e43587770d8e320c36486c30d221a4c454832729f61cbc7e58fa91fd6463471f87a1220a18049764fa983a23ea28c6cfeb0926138c26f83c115793f2ea4e95051f523faa397d57d08250c5e0a380091fde21ac15c872f179e223c1998317116231b434c87cf183a159c40787b51f1b256c52143178e5e00240a38fef05a6305443582b90eee1a9464183271f1a3f2c3d58bf10ca257346758a35062e145c31886390cfe04e41eb84e69f97307440786a5179e0ccc4478c1516a22b4c3bb87a1171a38fc7e5918d26a62ffca228c8d0a06149c52c8cf1146a2a1c4fb8e07117e3f5c8c9c4851f0d4636a968d0502122af4273837f09c53e360a38c83056a00247f788a90d921a9443582b90e5e2f3c199888f05a6225c3d69045231a3e343d58bf12b9a18e480285330d4655fc9ba4f8d982a2d4456988370eee1e845c6821f2a5a2ffc61894db0a1624e46788ca513ee1cdc30887e701ae3e328c6c3271a0a4c6cade91dc8e5f051c39790039162562c6d0472f8012051c7f79003183a203c44582d3182a21ac15c8b51162a1ddc3528c83064e274c5dd9049171a1e845f885090ca2573467595c513b228d454383171c0e22fc28b851f04861bac3978631125e151c33f891d022e) (q (ReplayFast.packedGroup 6 0x22c44358ebb0d324924623858a9eb31c4c2b79367118e209471190b29d334d9c74c4f2197962f0c3ea8dd49e13129c4624ec58c7630c4a2d871323e13a6646188c7104a38fe25491b09c471c4c0e681c90d4654b489b4e0d8e061b146dcc1ed0e9d31de1eb84e4944b128c711809293a7320c36383250c0221720a8c58702a1272e24c950e8adf1c4c461421389361c64464418b82060102004c7770d0200243d387a504ae14e44e5889700062d6456d8b1d1856309c9f592e311da28944358b7704262ea41d68c030c9e21dc5338a6f1b52345c6d88d9f01aa29e4847802d0a16140c2b78c2110561afc0c8818b20ca04b447c92d28adf225c3bb868113a61f3c62f875f030a088435f455980a20f5c336819c85d715640ac41ad819e2ae2088c1ad03b9000e4e580090f4a1e9c2b78c2311ba236c4048be1182a38340018ec5144a084c5ff880910d62e947068c1d0fa2222c5b98b51162a1ddc34080d5286e36e42858111179e0ccc568895b1d72281451a8a430a4e39546999157199244d41758fce822328941098bff286e1b0c4358b73089238fc2088413051e31dc0bd8cc90d32044452186d904ee130c7198bba9c7f11a4abe848b0be650c2001c0090f4e1e944e5856f1846202446e8be111b63054361886b174a383460e888b000622c469884490bf22f3c2da83330ace38ee7c691569c1b1b0c4358ba513a622ac3f78c5f0fe22864a569563179e1c1444783331fd60c74882456f8eee23549718ffd144a1b0c5b8886b1746383471d87cf1836222c57083ad16222d34340865b10ee299c5368a651b522904657825f252a37e43db87b52a7e384428182eb0ace16fc2b794d713d62ff472a85409c771b0c4358ba3075a1ddc458841b08922f3406a865b0666456a706c86b17460eb44e98a19179a035432d888f066645224e9c6c30006274c97842138d8619941094c858c2227dc4fe8cf1194a0cdc6e74a1998be1b246428a189b9f1d7c55c875c84271bfc1094da5972a0eb45b14d27854a474a684cc8319fb0c8c26f4c7385fa083412a4b37872a2ee2568c88f1ee128961eb80510d8607bc3398c7b296e40ac380870523024c848ee4a1982ee3c2491a49d38bf255524e5c00925dd198660b866116e91cbe12392fa8d7f019c50c86be85670e546f442138e92153431841f5874e2d7a0bac6650c6102ce36085f90e9100465fe88cf180100263bb80091856004436c80b302ea1e845fa8213065221ac9958ba905661bfc388871525d6135c5e981f514ce21dc994838d27e22ddc2498f8483eb30645fa889715b62d6441b8da91baa1f3c397858f1bf218040fa8c208e5f36a468b8f711126451226bc449091a317420942b397ea14246018da51b3a28144b18da914de44546674213801205d43d08bf5016600446158777274a4cac36c886b0dfe52bc6018dcf10ed05d60598897002200246158b1d15b62d6441b87770f562e4429c817510d64cac1098ba882eb0024615801101661eac9d2853917221b643bb886b0dfe1c0438285ff1752300c97583ab265621dc5338da905661cdc5f287cf0642217497690691c7605d2159c7010e0a4bac4358ba90d8636a46d8873715321f3c5e984d7116102ce9b4800901661e845fa8c2d00221b643bb86ff279502ce0048c2d002230ac3d58b9101662c2c5e9925926d21ddc37f87010e0a17fc975832105661cbc6018b1d15b62d64340932b0ae621da397c3b5073e2ddc5df81ef0926527a2b9ca6714da29945378da91ae62964657825f1d02554c94a83410ae6140c453842d00e502ce9b4925900121eac616801118561c0438285ff25d60c841598b910eee4cac0598ba909eb0eac67e873685670c843e78e0f03eb208442e40b3a6561c0438292eb091a1ddc22193d9230a418c1db851714da32bc58b4011801230ac3bb81f5002221ac5d480b31832194c15987a106522fd428484f517a60ccc39786990d3a31b480293c71eb22ddc1eb884f1a62117445585a123d6217431c88011806504429087291d15213e45884e703d23682397c86b17522f4c1998bf50652306432986a5190622b445489ad263a2ddc82b83d713ce139c97681e325d6207c9e3941089eb21ac5d4844920061a944e98e0d177d0ace0048c2b002207d40598c190ca621ac5d48897163a2b6c5ac88370eee1eac5c885390427087c1d5887714ce29946d48db10e6e1d843e7850b0a0605d41598bd31f0631cc524829704250ace224848b1162104464182cd13a505d65c8821f14ce36a43b0850314da32bc58e8adb16b22efc58b833105e62962059c009002207d44358ba918561b0c1698175089234c49e38bd30bfa1d3c15981ef1eb22dda008d369016600240088bd3185a2c2c0fa8c2b0eee1a0427a87a117ea195c284872f17520ccc42789cb21aa300a427cbd3175210a45fa865720a51cbe004868103ea30b40088b0b17a602cc27a87a117ea142461586570eee1cbc6528a6d10ee213c95f955d0bfa1d3c0f781e7099a51dc34c8d61259e15dc705484f83ea0f2c19487a1001230acacd894f2b42137c0f68b7707422efc24992eb0bee3c74a56929f1ee601ea397c7a117ea14243bb8dd527861f3caae8f21257e01ec0f6894e89eb30ac58e8adb16b21ddc3d58b91296e17fc0f7874905662ddc33283b5180621dc5338a6d14ca) (ReplayFast.packedGroup 6 0x2eec19c893914b23ae483c8caf148a281429385250a1631d46de8243197244d431189eb0dce1502557c9d3282a3a147a28aaf19c53d1647788f11825338e7a28bda955f37ac4498c9d1ee62abc67188ed17f13dce5dc8f2191da2ed2742cbcd11da2f22557cdeb11262aba6f5cc1b11da3042557c68119c623b460887d1155d338e9a98a67259221ac5d14aaf8672304c6088803127233c483c8eb9194a32bc5228a650a16149c3af8c751b7a33249649135052637aa398c7310f49274e461948f118d1cc60ae80090e6224964638ce3258a126c6608fea8e6300240ae82d316461cc4421d29f279e330446388f109524bfc8394731801205741698f590e62210c96a4731a58a1cc466088c7093642fa421c00902ba0b4c3bb88431ee6274c4358801290221dc5368caf295603fc4788bd48e633d643bb886b057233041ca88771a023f2a169c2d3200515ce60088e317f114465de88e317690576004815d124a3c843988f590eee1a04a16949b11ca238c79d851118622e1c61d8e85176914462b98bcb17f614445db45738ae62f145d88bd7067237446ec94ca8ae715cc5598b3116fa54645d58bc1047619046e8887716c6299c5368a6501e229648b68caf18ca097c82890ad06764c9c1bd81bb08c115ce2888f4b155e2cb45788b7b175a19042b98dd12995144692294cb1ba21444a67c64110ed532e7a6943710ed526e79d8bd121aa2ef47428b8ea85b1cc43d54f219d3223949e74c3b97a225be4718bc88e63057449287a100123d6479d877712de1cc45e28bd11e422f0c4728a270a424f3c668825f19e22eac3b88371115d25be3d08f590eee307c5fd93c517da23942908509279e484c5db8a05146a299c4b788ae8e63057449287a100123d6479d87770d0230ec6008ad716aa3a6486a8bbd26222fcc2848339144e27dc99787610c1e184c83c8df9058e1cc49c0c18f0d7d30ee0ae89250f42002479d877711c623949e78c3b17d64e045da53cf993a4a7c4639367095238aa61dc15d11ca24943d08f3b0eee30ec5d68bd527031f5480cc509285930ee0ae89250f4200247ac8777270230ec7a58bb1175e37549018509145e1a941aa8f1d0bc240629c0c33900123d643d090e526ce28d47e552338bfa4afa492c15d1e7600243bb9343285e249464e8213293652dc919938111c22ef49e78b8ea7032ff45dc9381171619041cf8876a96f2f344708bd0a937306c4708c1ea4671ddca4d94b711c243545de931114ca21dc1c683a124662dd2a5bcbfd17724d4c3208a6710ee0e341d08b71246719cc0f7923284274c5c109549ba93623846008bbd17e60ce4a4fc5211d71526e5fe8bb926a64d443208a05146a299c312896fa3e221da0aecf3b183a25bc0ae52ab87222e924b7c96f171a00247ac8bff18522f3c3bb949b1002208c9558bbb06723932a4dc7d516a22b4c96988c9177611a419c823b21ca24e44d18a35194a0df499387710ebe03e407b821508c1526619c93b99faa49524b7c0091eb22ffc6148bcf0eee1e845f887d50a421424902907910020ce49698bba82bb30a460e8bcf1e7600243408e952686308c64e8bbb067224940ae9113171924969dc88c282bb2ffc12b833918521f4c4018b51162a2b4c3bb895b10ca257475c90e51272290c2938525146a32943da87b71dba1dbc149829519721d743af8df9226a02f44f58c4b12de019c006822301ae0574492548fa4ee476a93ac69924ea1a8aa3cc0f1073a0de2a3bc3331d7137ae4f5896f1bd5247e449833310ca24e44b38a45280a36f40ad891e835b035c0d6508d81ee033c846546993621002a2dc49909363faaa23cc1b22b62e8aa22cb971cbe2d92a14c5d70b1550765ef8bb91d662e2aa0dcbdd176e3acc5c450cb979a2f0c5e590cb1789505646186c30d32175c8ed88c6a7e72f741cd8bb6a7971b0ca5b88c3104e20a493c869ca787166cab453b9a4ee476c6ac53a38bb6175c27c8094950b209c2c28a8528921a6293bc5db24ed4e2e2b38dbca70349145dc4a858b0a2a12980c3070936497c85f8889260138fe46383071c7d4dd62c28ad8a6e7531c0828276a6c7070c0e68156a18b005400b90c4a6af0f2c1138364a6a745145dc532b8932126c8d8531d86461372988cbd1177a4c0619c8cf0a5f730048478ba6a5a7461446252c5904a126446452aba53e231c2548feaa53f129c463527f894a53dc0485279837e06549b9524b909220943a7921b838612aa7dbc4a9094e4d9c46192dd002a005c00c88011f6d485e4449522a41b1a4c84551f186da1dc28f3c8932289471e3f4939e99c700248c28bbb08d23d643bb894310861a944358ba51886338c3618c3099c72ffc5e78339183a224c52c8a35140a268c5a88b1515a6511467c8ce2a35b0ce421491c6a08b368c82251939d662eea8c2c4a9094e4d9c7f5515b9126323a169c70305a61b0c69888c3118e17f4955515789324c0a7e5c777118e230c24d8fcaa28b0ce452c50d58c823002832c5451671418e25092c525193ff625088c69eb31c4c7fe8f5894f71f6453d50538ee20dc4678502ba772307a801c6c310853ff62b7952d26ce231c41294549fdf323c5cc4fcf978a36745e149d399061fd44e94fcb9002209400b801500324b747dbc0ff14213dce04c809b104612ac4644843a6ce230c4638843104a))))) (q (q (q (ReplayFast.packedGroup 6 0x231c461882726552bae5c58bb926a62baa7f7cbcd11ce2f220dac15d036a250c7f78c2d16162f4c3ce8bf50f3e2e443bb886927962ea27f7cfef02ba1e745f98bd1036a250c9d0879f0eee400c5d3946f06664e22801c86902b93fbe0ae81b512864e843ce900325ce234c9ea815d0f3a4b9c7f78bc5242a2f0a7f7c79f0f3a4b544349381279e2e047f78b9916ce265419994e0a79f48549e752d58f3e1e743bb93f525aa4ff690a93fca8a34e049fa542d97062f5c5cd83a328370ccc52b50cd86724332a04c96312b94ff65c18bb116d2142432c8d84a7eb1e743cf805707b607bc33a81570ea246040e6948aa79f2e0c5b48b9b066610a41d48a56a7970ccc10f938999e2289c667538187861e743cf805703de19d40ab81590e9a040436280e2a5ab2d9c5c08be7175e492e07883390476428c91e523f8412010a801c15d036a250c3cf879d11a22e1c5f58bc9242a2fe44348a93246e56fc33784291d07295c1d48b6c95274b5431942018786487a0dac1b51526487c0da8a9302ba1e7c3ce877704022f446168c1f17e6305c9d886511d064d747468c009d072e3c6168e83177a41241b44e839f9221a45d38333296508060ae8a93036a1e7479e877702ba1e7c54981b50f3a400c284923f1e7620dc10088d1182136160248481073a3a0a100c5090faa203c58f9205144e28bc01e85170a3e146c6688a3f06aa18c47038cc70f6e234431d866f04022e1c5638bc91b0a2db291fc15d15263cec3bb8bd31c1e39bc60c8ca50d6e29fc453902b88520da2801cdd71e7b2fd44688bea9baf14246eb8f3d17f6304481586e512193cf63ea880f27ca23445fc4dd7967e348c73741b582ba06d4549879f0f3a1ddc34092e70e4e3cf46008c2d183e2b5c5aa8bf30c7e14849d885091bae1db43eb87d9146a3c4668b8f109e7b400c79e8c21242a2fea79ecf3d17ae41ce4698c029e7b142458f8a2f06aa18fc290853f0bc23cf2801cbf51eef234c5ea4f598a124dda6c2cfa5028e16462c889ef0bd51bee00e810e836b2a4c0ae879f0f3a1ddc97381b50df6300c5f38c0117f648442848b1f144e3344a5c8e070786547a37dcf3b247e0f0c37d8bd1185a2fcc9d880ff0c7e148451a83ef15a2039c6c28ba68df71bec5c08bed178644b43ea8cf1144e400a37dc3c30a4218fc7bb83efaa3e42b20daca9302ba1e7497387271e761e7c3bb868108d2492c2db8f5910020fbc6018bc517062f9c6008bfb0faa142458f93f5144e26c45448cd1117e08e437d81b5270e0da21f7c77702ba1e743cf8a9325ce492c7ac88010bee1c9c79d868107de307c56b8b5517e603fc31f8509146a4f9468b87d70fb23c4630793810c250fbe0ae879d0f3e1ddc79e8b8117da2fd45e187d51e221a948398a27194a28fc6788a7f0f6e0fbc453524ba4962f9c6008bfb24221f54284875d144e3344a5c8493092a4b72973c6671b5a4b56318900524e9492e91f8f3b09261254973925f2362005c00a80191fea284450a83330a121f5483c523f8c323cec9c4923f249603fc90a8a3517a245145de524b97022fb45e194cd175d48fe7a29535101e14845c49499176d3d66549815d0f3a1ddc2fb8f5924962f9c6008bfb0faa14249fa8a4317f61f5490892050a2e48fc2ef524b8cce36b431885d324e94846601880f17f544b619983689eb32a4c0ae8f3b0f3a1ddc7ac8bd1185a2fcc9d8921101fd3d660ae93b50bee1e7c3ce87771eb244b2908ca3515a20da2896c3c31e7a2e045f68bf517863c44a24832720ae0b7c27381ef16ce21a45cc8fef13ee1a948474f118faa2f0c59c8abb0e9218ec33a8b670d323c442b39586a0e71f54801c73706d13d660ae85f70f3e1e743bb8f3d1e8b2fb44078bf49e7b18fc28492151e8a484c5c886a513b21d2479e867516ed3d1690192151c1d3a6636085770d312abe4758bd495273d140ae88c3104a231c9b38f590f3e1e743bb900315263a649e784a927224bfc00a93fc95273df44008a931cd62aba549cf7d1e762a4c6718bcb17a22f0ca6087d51e59400e24d932b25ba005c00a80192b26284450a87d524053d160ae88c3104a20049b38f59118e1e743bb85411e8a3a64254939125fe4b7400a8a11142a148428492109e8b212441288011e761e7c3ce8777249612ac35281c30ea218ec33a8aaf1526338c5be8bc3175650245e04ce386722ef45d78f4b0a124f92557c80117ce52e42848e60952724e44328caf135603fc2ab454189364cac96e8017002a00645088a150a421f54902415d801205742a0894310864f2c3d248439286210c6118c1511e62f84542c8c3118e209ca2d484392863d1467188c3118e20a4413849b002e005400c94508a8300242a09343285e0574542884328b653a2492c3391272219483c8caf0a16140c3b6876f1dba149c1218cb9017a312a421c00902ba15049a18a85285e53a4398c49909364cac00b8015003244b22a0c15d12860022169c641152644320aec5410f4e0574004892502ba00241698f59186215043bb88430e6221ac7b1850f10ee2abc7e5cbc911e22f02557ca6518ca299ca0d889314b11cc6962886b1982231c7b0849b10ee42fc00b80150032497c9228893142915060ae80090eee1a0439887a1282a274c7628aaf15a62c545a88bcf183a2ffc6118c1511261f444798be1193a) (ReplayFast.packedGroup 6 0x276e49c8ca50a121df407f932f0eba20044ed4c93973e423c90a8c9281c321fc0708d3f82ba2204335869d0d3254148028639021a47ac03b80751e0e124c8ee85850bae172c3fe8856832f0e4c7a440e182ba220431d887f10d20da434e80e1298239ac19981970cee3b5c35b8b1916aa30b45ba86b9274203545688cf1140a27dc4ca8d8314f203ac55c8e5f1a7e0ea41948b8e832f39aca8885210d6e30b49ae93a1191903861b4888101c2065c5e88c2d29a20ccca55419786d22c2c4688bd318062ddc1998e4b211d03861b4863b0cee3a0c58588d117a62fd41998462818303040cb80e0a97b1dfc8e8487f90fe487a741cc0126ba24345f9487f86d221a4352815d10fe0e341ec83c307b621f474186310a2e52f45c38b6d1d5e2ed2a5ec50f297a4e844688b8f2997428ca9254bd97222ddc5df8eaf8efe532a741c50f1d5a305c7578bc890ff22049f2832929c21864335866f297a0da4434833310fe10a4a718d511d062e1aa71c33310fe48dc4688b9107522ddaa70c6a529c252f65e994bd17a153861b4833329c2305c60c907717f22e1c214921510ca2fac496867720262db2a70c86906d20ccc31d94e1185a2e44585842910ca1dfc49689250cee5132a70c86927422344600935d121a25745f98d290cee5342a47cc19173e2e1c6088bb5283b1dfc82453e5a7964f9436b53cb8b664f2a9f2c1a70342139a9e5c5ab10c14e4e2148a56a46f21fc763900391a22f4a763c8d11c3a48dc5c88a5717e93abe5fc8b6d085227fa756c50f1c463ab45ca91f71a3e2d8a711cc2d180251f47114eada46e234470e8bbf17220e449c94e238a1e2b5c58c8b55185a2ef45c7935d174e4e841c88f489c3b10a491b4d09a6ba47f2575cb9b24062e620dacb8b179a2e8c5ef8f99283905760ae886703692a4e64186c90d8e0f1c69883231a12139c24a81f2945356fc5c38b9f14523042492cba917ea3a8c5c845e587220ea45b0425ba3ba00540ce41b5836a057412d85e5291e388a2f2d0031526143c12d81b502ba17943d1892517a230945c78bbd174e0e4411d8aeb25aa2f8c7cc8eae95d73cec5148c1e924b05743d191f90a1e1ddc57588c7118611a4400937d0fba1e8c3bb88891d5a387483c895b19e2296433880b3005626c453e8a27146a558c6b8955b056a539c21493870e6e229c5928b7b0d7a24940b28ab89d5b2e6c5c191ad1761387652c8a350ede239c9444aeb979a222470e8aea8bcb096c0da87770d023ab456b8b55184a2fcc60085e50e4e38747884ead84b6400c0da87771d8e3ab470e93ca9d5b38747564ec784b6400c0da87771186200475687dd1d8e49e45e24ec78eee06d4801825b1186200475687dd118e1264549850f111235242eb86990d4a38d45cd8be7085231266248e8e9c6b2224901895b1c6a2e6271fc8e717f12a4e12d815d200606d43bb8681193a2a4c9a5872711863cdc3d1937d17a22e3c5d38be31c7e3b1c41393aca6fb4f94a71903b8fba2224474937d16fe0ccc81d53e5979a2e2c5d18bdf1112470e19991c29e6f2004a7088011e6e3ab293cd20717853cde40093ca9d5b2f345fe8bef1746222407f83331fa92a4e0ae948f13a6231c8f291e1095242ca12dc1b502ba1ddc340825b0f4621e4549926f0e4e535c585938f1a330da4199950f1a312bbe00888cf17de4d44902425ba00606d40ae87770f5249ac9f2867104b6143c577924f0a2e15343a881ef06d253346d68b8f185a2ef4a3e94e91d5936b69c788cf172252cc5df4aef84b6400c28793e502ba06d493587a90ce202ccab182b50eee0da47318b0b271e540c6138b8b17720e4411d848115a2074a12dc15d036a1ea49f2867124d60f0c577817520da36b4296810b021a3cdc249825a95df05740da87a9200649ac9f292790d4a0da433880b32ac60ad43bb8aef1cc549e61e186710166558c03a92390e9a1a742f9927923d6124c1c24e6397a22b5c58c8b55184a2e3c6168c0128de53a419993a115a221946788a35150e24b451382392b023f6c743830d1b7e22fc37c892a95df05741b481b5200649ac1e193e516164e3c21483332a0624e4a8d8ca51cc62bbaa8dd3ad288e29dc45355038666233c3ee903b17212bbe3d486710166558c5c5886512b624b453e9013114e2dc43e781ef2a061d442f98aeeaa2f2c2ca87c8cf0fba41ec5fa55058d3a1a648029416a9eb2ff49018beea9d330944048c2ca9c32b5c5aa8c2517e63c4460054d795ae2d546128bf3185a30044048f10a9a34bec5ba47ff8b661ffaa66cb8b17722dc45d194cb843e035466a54b38fba46b2a55d3a11c954e4e60189ff16ed2bbe5778319273e1392577c7a927262bbc86187c703ce0b44273549b95c2200c61054999aae231c4618a950936126441393e9802e4fa2854d0a90ed9388e46389d31186388c8f083072165523e335952d291744cc31854818a122fd29f2c1b524dd3c46284863f01fe4f9451a87e10fbe3c42911cbf50a12488a9e5d3cb27ab23a45ea53cb8fba14249f293d0a7032f345fe8bef26a22dc45dc88891d864d4c5024d49a2324c0400c8017002a289c0108e8f142134665fe8c27242a2fba501c57f0d821a622f2cc17180218f46128b5516322b5c5f985090a4217945978d491a321b8c37389d913ae36a46688ccf0eba03fc1638a02a5ab)) (q (ReplayFast.packedGroup 6 0x34546248cd910d222041b483c307b236b45c5877f2999345633386332266493a624c1b501c212ec8c1926a836b03840da84bb02ba31248f6938f178a230c2a0880124f1336633a83db1101312644480e1036a12ec0ae8c49078622043388c9d23c63462624c0e1036a12ec0ae8cd923c6312444083cf07b6143c9c095172202230c24c94390ba23522624c8890e4e19d49c088cf0fba360488088c3093235242eb86990d4a21a42878aeb1c6a10a46248d5099b3222407081b5097605743388881071a0f3c1ec850f0a8248644328dad125a2b145c545418ce222041ed83d900a644046ab911909324484a1c85610be600646a541b5897603840ae81b523da4e3c5e28bc12202230c4008307240e2f0c3388cd9243622043a6838d10d20da435291f90a1e10cc4ff83dd16c506d60da84bb23c612ec935886901c21c9c3408f37118506d6070867119b2150407086710976057444083dd07aa40ec0da4ce386720e64700454181c219c42a08cd9897605744408869078e4df22a0c541071a12ec43488892826143c678899506d20d6406a8b6511d22dc22a0c0e10ce2057444044bb81c205742a0838d09760f0c90783cf07b20f6c973850f13b62f145ca8b7d16c64f045e149db93b62f9c5cd93931705276e4448d11201a33c452c8fef144e26544eb8a05146a3364aa98dc915fe41948178cf913b611fc5c08d15173112ee2a080e102ba12ec333863325ce17fc669d09d0ea21d240d081c103e112ee070854102ba12ec1de83c70792338c5e28b9516fa2d8c3218aa9178619c46698e2c99c7150425d83bd079203841c6815d19c60da46698e2d1c45338e2a084bb078e038433883bd07920e346718e2323fe2e5a671cd112202250c9b384a709524e447db93cd25fe44ac00a8a350062439225dc0e10a820e340ae8ce317822eac25d867507aa0f7484e8b950a1e2df48c88bc289772f045e2815d16c612ec5e186710bfe38b43a8910111864d9c0e18a79904a497a25dc6430a12148425d8ec316fa28141e98d1714f22e52671c0e10a8205746718ee917ae108c80383d507ba4274a168be6a00f2f5c0ae90cd17ce401c83950cd8bfe38b43a8910111864d9c0e1882525b93ba6444815d1dd20f541ee850f14b2268c51a909d0aae18fc4ed509d8bfe2a6c3a4814924153ba6444838d02ba4334716900d213a36047748cd9067248545d74e2d8bfe1d443a481a1289207c404c80971c5a218442f87ed1069433644491011186209443483690956504c28781c30e9a1d4435285ff13fe403484e4ce3911203842a0872702ba19c433a8ce317ae354480388d31b01401e5d883390efa142444488c3200e41e2671c63b0ce2222433a909d071a1c9c6718d811dd2336428783d32199338e1c691011286230c234880119b2143c1e98d1119c5336652c89a3146a32844ed8bae8a8303840ae88810c7619c433a80550a822d8c5e18cd9178221a41b4874715522df266cc8810ce22f0c3338bc50cea2d8c02a863b19b22eac66988d317a533663be852101e23b0c25d90ad140a2df41198da9246e0a222a0c0e102ba220433a867100aa199c3938cd90a8221a41b48747223710a419988890c763fbc88d8c03279e354288dccf114b2265451a901313b62e02866c8891a2236049fe8d5116ce2ebc9258b808e8f0ca4145828d04124a4c11784e705ba1d1a3b5c76b0c4942765b083391fdd150633386712202250c4619367258a20042a04cd981c2057484e8889110219d4333867119b2512c6c0cbf518062ddc5df85212199336644488810cea199c338863b2202250c461882510d20da466c84ab0a1e504c0e48fef0d3a1a946c088a7074a27fc803509d82ba220433a86670ce218ec434836919a60ccc4448e231fde0e945eb8fb317a93fbe5b38b691f673f544ed4e238666504c7118bd716ca42745ea4e238666222471180d51a720d62711c8d316ed334e880894311864d9c25384a91acd15d61c7839316c90386070812701c2446c4618801193a388c2ba838d079e0f648fc8cd311ce1f745cf8fb31769334e5d18bb917162b143bf8cd31cb93ece8d68b868aeb388c7f78e2302ba038488d8881265e19dc7d98369111210a42ba8a2714ee4c046098e8f17d54cbe7118fef1c46038488d8c9d10d2143c7d98369111210a42ba8a77132a4c045da808f16d94c0647386b729324eb4453457591120da44638469118632742ba938702b61a8c2eb9300a46f0844667511b9c464d2a756c33921463aca741c66b216607240e691370d4539ae79d88eb0d6e360266cc50f19b1388e07088c3104a250c79d9367118e21a41b481271ace072424d84a90d3a143c3528cd91b0223ac2198e03182136065e08bdd2826380a6b3c015003247d4a1480770b4a05fc34e4d3f982e524460c40e181c249ba649c67700a23ecc88d856481c3038490f487f867229644d18d8081c321fc43480e1071a0f641e183db1926305c5e48c19173e2e1c5da9289158a12046b38f5a9927143c6498d3f0c66391c34e4d3f8cd648da649ce230d6e3ab2070c87f10d212cc0ae88810c7634fc0708c17158e2c245a28bc9183241dc5cf8bf92b7e10a45688cf11296281451a89f7132a324c35e86bb13b6544433b8b6d294a035472a901306ba2e1c108822115720ca4146892101d6011c4b081df0249) (q (ReplayFast.packedGroup 6 0x39c01c80c5251227347a44aaf955e2faa56ec34528260ccc6c99341211d265e3cf885882cb1b640b2491f96da23ac5b247598a4a32320b2c8890666225c1a2847f19e2296453b899502ca281473592e717b62fac54c8eed170d11fe5fc88eb17ad05961a294130666225c53b89951cd6388a092c91f1bfe1c9c0708bcf06662ffc5a88ad302ba1a0409288970d8647e451389f702ca308c61a87e10d32159c23f8a031a62410c4588b7318be427c84781851b5911fe6119415183a4f1c8b78e3a82cb1b0c8c291df18da256c68c8c2b183a1a645218bf1101e159c2ff87b50e9e1f3c45884d910c104961998bff162a2d445698c29111210a46788865127229645138a771356259c6578a05024a308c9e48c350fba554c3f0875d114e327435e8607177624846e78cf908fe03dc1be824325aa0594625412597fe29645028939195e33c44a4899513ee34645f88dd10bfe2dcca1b80d52026427c847835906ba2e3428586a50d7a0e34108875915ba0ca43a780eb051a07540238124923f37fc4cb80e117c22ffc0ae86c3112e2f3c20e872706662d4456986812412308c48f88dd183a30ac91b88011052209c3b28feb17e24cfc5b98d93132a31946718e9f17754cfe33981e50e99247e61186c3179e1eb43e89415123e11c461552098d86107419991851a3233c45f889950bfe364c3a4867316e546464a1942e9e2719cc2ff8f12932f03845e78dff17fe05741998c29111233c44ca8be124b250bc199841d1b262dcc54c8d19171a2fc402885ff0ce6265c2b192090ac942c62379404932f17fc33989969bff03846188c1517fe2f3c5a88ad302ba37fc8c8883711b64fac64e91f92162210c5dd8a2713ee281451a8c35183a293467c8e6d18ea42742928cb91fae1ca43115191982a0ccc5ff8c23267e47e4858918523be289c4fb8a05150e30aca5f8f691a3232346e98bf10a4e29343f387670efe22fc5c695b90652371e2fd8dc68fcf225c6118b1516a22b4c8c887e6949b035c35c86108fcf0c344908067117e2934407881b0fce312c07a8dcea67f30541998c2926d2222421486b7258a33c4a088c9d13ee29dc4ca8bbb211e229c5b987cf267e1d6c66b533f871a0e445c683291e2a3faca2d81e309c93e767b487e112423e74866c0d70c2142c61998a5915a2224c6158a8518391f863f090b09bff0d1486680e1179e4e945f08c31182a250c6ff483b8c7a20ea99ec8892a050bce3bf82f280e71dfc0394ad58c822b5243fc88f10fd2a4e3618a92935b195c4d65329a59e4ca2990d1dd2641325e1988c96968f006c5a3522983a248a2997c77d01fd1e163c29396a1df0cdc877516f906e526a226c44d22dd3c461bb80f901ee4cf2556c77f155900ce6b4803290770e4c41d47658f1e3c42039c76500e53e064488f8095ab00ac56a4e7382fa39ca26bc31d09ad4ca61e89372a64b4d1ca5250318c7e40c2990ce0b267d12d63bf84b4a36b21ac8da530ba7ea3362630c0a518c14c2624693d89b2f19046cb50c38032430a914c09726151f063e09228a0031c6c8004c8b855a322a8cfc78b233d431600c90c48e631cc4a1242398efe08e2980c6c92b152aa632c8aa89c6f195c71b52ff8cc64ca2961c3bb25854b0644392c0a533112494c52e78c7e3672512c829144948961919224a0af1fd482b52d591124e1a95ac70f256949e61df93208c1319a430451bd8e124c22322c645237948062ff9200a4970fa4a7244bb896612ea68ac6ff1a2948de38188c2a433164caa84c43868a310a82fc86f20bd482e45993aea3ff1c24992415f8136057a89ac5932269436e45993a0837f06fc86d50dd85be43728fcc33322b633c460e888f150a30aa11fc9211b7e312c11f88f8a3bf4d9ca2d88c6a3230ad44158c8318da30728c2c893111e30744a18c2a95bb33e45a88b1515a6084410c821f04422e344908dbf065223e4899852516e61dc43b6862501de2b72899c3d721fd44ae06b86b9221944864798c22847f203411f876ea19b0384a15509d98462d4458a8c350fa2373a839c77b1ed24a5c67c8dbf125640ee409900784861dba6ffc0e1174a3074449833317fe256c4d88a591346456c4ca89f7083a2d4458a8ad3200e310c5dd8fab08d614747d88dff1e9203dc1ff824304821b8c39482930a01401e8c288c69fdf11a44634fb79f1e373a7d9c63323be18e27c1c66b0c66550c3184f3790c23c5430040e190ce0382774c35922b62652759c8c3118e4d9c4128e829c6b2ed47598b869c5b41a41454e2397b6364c5b64e01a94236b62cd86be992f03541c98c969b03400c5e44d6393463c326a8c6751591334e33a83d511012b261ee8880897715d41cc8b5e836b527456487ca81c3057407081b50976493c333851719a63364434888116ea0da41e183d901aa2ef45c7946f19ab1dfc66a4cd39a2a199c319815d24d64b9c2a0c5ff19a6220225dc1b517a20384393815d0d02300425d8541185a4e846a88bf30efa535c8968d189aa330b49d08bd1241e19c461288810ef20e341e183cf07b24c445d38e63171e26547c145419186150496a8869193a20045f98f3b0a1e358a25dc1b517a203840ae84bb185a4e849358c0118922fcc68c83331a9321a45d34d198c7e3eca624c6711102427471644bb824e06d6070815d097606d492786670a2e) (ReplayFast.packedGroup 6 0x4db21fbc7170e320fdc8528ff491bb23445fa47e7946a49523b3c00306d11a5e7198df319c5097649d80d8824b0ce4a048e3281f71f3c42c40f5894e4c0a001c12500be2f3c07a80030d2d02f6410885880071c0c615888f00060ccc5ff8b1516a22b4c36c834515a2256c6788865140a28d45438a4314fa289c9738bf101f609746118c35101234cc53587e12b0222fc11985251ffe11a42408bbb1ac20e2ca058b8d01ce142c80e80bc84bb1c0c61587050e023fac19085ff1d9a21844008da11156441207dc70318561c143808feb0db230a49ce842915a228149738bf10666223c6788995150e28d41718b1516a22b4c19085ff1d9a218440088210f9e22fc60e88a70f6e120424286bb0d7a0a4c14b892712460c344ba89450a4e560407d877506ba0974122469780be049407a87030e0a1c047f58bcf0db230ac5f08471083a223c1998ad1150e22fc92c88dd101e308c34b8c1c81eb017c6188c15179e0ccc5ff81250db2412c07a8c2b111e2b444ae8cf1191a28145438d29144e374c9b2876711b6308a3b3c0e7149a149c44788371ed21f9c3b3877f117e2e3423484811aee2eea07ac33317fe1b6438b8e9728b64c0c07a8893214a307207acc3518460b8c58a8b5115a625746788c8d1a52258c5138527149a188c7ce8c4b01f203d45dd909d23ca3072825c05f182a2ffc5e78be1024a4e944758c2922423a5c5f08333162a2d4456986d9104a4b4c5dd8c4308d63d244498c1d1da3471c9814ac987b23b421f7ccf525cd05963cf8ac880bf04940b287030e021c1436c805f17a6412c433925f178a0d1486d911b1786148431f8c8d0a1e0f0c24983850706039c12583ef0f162df288dcbd1068a276c9c6504b97a6219c79acbc111a62f4202fc86700bd398e338909680bf0ccc09281650e061c0438286d9068a3cd402f8c01185a223c4ae8cf114b2258c5138a8725ce2fcc33889db184a53a445f947d078622043bb87a30fc2398a4edcac10f3a473202fc7050e021c0c36c8f3506661a0444489db241225744b192e700be47e45f7405f91120ccc9048939195e21944b38cf1132a289c4ae8963085219c488d87770f46017caad933d169a309c5c59581043e3a04aa9876106ba3f6c6df830d0c16254c8258400a237336488d8880a413300c4678bfca3f3233c5fa511b868a0f641e193f7119e47e24edc3451e6a2b044ed879f0f3a22242148333068a446c60193cf17cd446e90e8cf116ce2e044ca901293b7473402a83330e4e0d143a3911b11020e341e189daa3f334e4a2651cd8ce217fc830918580a645ea560ccd903de0f6c33a914d0f3e015c8c0815902ae04048ee80e30642124c560474787b21d1c8304f359e6a300c79ecbd711a6300279ad26b06663cf479a8be3185a223c5688cf1140a26549738a9923993cd633a83330852222490e8f3519e226548c288d317aa1e744e08eed11021f3c5bf838d14e946165f28bf515323bb45c84f3da4d60ccc79e8be3185a2dd420e888f200734e46c94f3d866610a4444921d19e2265479e88d317aa2d9433880d506b20e3487a4f3d97ca364c5bb4f35a7f24baa4e0c79d0bfe27024cbc31f132d3ad66f98f0c9b5b0f641948f170e46074477a4aaf979638ec92f4a2990be3ad442c41979c564d5482c4165824a05945148197239128a60cb8a29179a219c5e488e717a128a60cb87170e321b645578a2910ce36b2514c86706660d1479a8c13182e4164444849914b22314502882925ce2fac7768a289e6b049c199842911121adc6788a77114e431458d8e3b89324292557c7190e2e1b644339347155e36b65fc8c7f9802239c5fe4aaf86662abc8d8932b16ea231483488291e76307c52c8de7140a2ef431183c318fd2abe1998429111229644328a05125a188c0738aaf16da41647199013176a395c5c34aaf8666222467889f70d6e423c79a419790ce065c5e88bc920061c5c38c915724bd065e1a288670db20ccc0cb8dad229a3df471d83331e7a30b45578bf29e7b0ccc4448c8d0a423cf28a6c3db0cee43d26d6c3db10ce1b6438b871922ae00548ee801920b24b7400b91b1007e18f4444819d191a19dc2908d5e832f219c36c8dad032e38ec9a383330db245345848b4516da306460b80d5111e2b44214886519e2281449689f70c460d7484f908f01d61af455c514da68e0ccc1a286d9230a2d5458c8c2d16ea223c6468ad110ca33c42908a05125a27dc5f98d83294229343ce80eb1572397c91d83a90e4645345c7518586661adc4448cf111a227dc735d08f16ed065e9a381971c77300c5fc8e2391a230020cbc19716da305c5da84291059065e1998e2315ae2d5458c8c2d16ea51f45de888f032d388e199888914b223445028dff96ee38cc5df4dada68e1b6438b871922ae416496e8fe11b5a42fc1e18497298d36b600b8019002a20b485b8de708521a9450a8c6d2361357e00a8019002e284257fc86717a105960b28add90ce487a557c521111e32320b2c125024e05949a4491f9fae373a0b2d4df112e059490f447f91a62f5a0b2c165068a504c44483330db2207438b8719118a11a46c8847f19e2219452c89f7132a259c502921725aa4b9c147815b15ba247c557879d0cee3bb4440838d0792357c66b83590f9a08440638587041e222443289ab19e2265457f93e106ea)))) (q (q (ReplayFast.packedGroup 6 0x430a072c0c5088e0392684c3931cbd2bdea82926f06521e7c9f24a938132025c0bd809104f60ac42d28d5a8be355240be848f091a35f485945df8dae05dc3518fb30b0e01022c0c86915ba122c0cb83c31b6e04341c18f850b021c4454994c68b032b74245858110ce0da41e183830466065c6db810d1f0a53ac76b8af726e2342494d926f09ca1384190841b2552382c2bb85f10d321a943168a350bbd18b66d48d73114e383c468933c8bbf3e0c31685df100234443b74f83910218c43bb8c449a1319ac7c1906d2012005a57bd57100f215fc95e85b322624362549c2f705fa106476b84e48b03065c56e83c31b6e04342458af707063e146848c7f015e382ca5885810a621a8c34c817715261b5c2d585af0b66177c54a86d306521e7c43048dd82120f2446e8f84a7030c7c9a0c24b051538d65e48e3517b5446e88d8c2c88ab115420b4c898b0e4e0c4108c88a237446c975533d970e30443ea8736a64b12740ed52fb90c2215c17d832a8e670cc4399529b96ea2e9c5c78aa917e547ee5f9850926bd449e3ea8ba0a0cf04348ee4ed99bbe043c76c4fa3a82e1a8a697c77d199d34261e38c7f1a5e342208ecbf3183e1df4667811d1c0d34be1e38c7f1a5d37a63188633162614bc6f44efb8ca219545b34e8d8c6218cc8028ab09c47158c2b085a90c0937de6098beb21be30426f4ce471baf1a8c8fd869c9b5b0f1c7694d2f8e221c543158e0b133d3426388871527b531fe24e8df698c30e3c1cb8b7898b70e3c6f44c51976e1f445dc4b138c6218cc27b8ab19c8e1a8a539c2db0461289631890050d31119e16f84669223042448848dd9b220e1a41dc04100860e1a1fbd3812805065e4378767032e2fe41fb939110ce31fa243c4e509be067c0f943f7832e2fe460188671c450bbe7258f90832f21a40cb83f710ce20dc437876705de12448ab9367118e4cf499591b10db23a4c82c86b7121a42dc6af914d26810bbe243819707ee219c437876707d223749b8883b173e2b1c5a28c191822305ca478bb5101e1f548308331240e18ec872893910ca33c45f589a3140a291449689f7229a331c9928b6d0b260e4c0788e33011e328477d82ef0c4a10e4833483ba6e218f441d86b711a22ea45df8e0f06623cb46788bf513ee453473548dd90de1d9c0cb83f7090e289443388dd182e375c5f54a2589160f0c1c28383229a3884a75841921162c4c73a48dd90de1d9c0cb848b07860e14073838304660fdc433848726e218f446e8369144a1adc4688e0f1e5a2fd48a68b771c420354979841b14e528960cb83f710de1d9c24583c3070a039c1c18233090e219c41b84b3185a360c9d88a051412345c657876f265e1dfc5f9929b171e453497d8dad1c4234ba46ec63d0eee1e74856852111ba2fca243c86f0ece065c1fb883710ce289462d836909662ac46288b091832305c5da8b8725120cc410f877f0722296449c8979134628d46528486956321bc3b3819707ee219c5128c5b06d20fa431e883b0d6e23445584c5b90ce0ca43cf83d91b5a4f948e392bd0d3a01e403a87ed088a05ec8f7886109ce382c300906b03e5121e11c8e8104ca0dd4ac0848718c12ac65c88bbf043e1dfc1c88331124a347c8a68b76907718f45d38ad726ba20ec8a68bf31a1214243be8a0526be3a346d483290f3e200407d875c944b065c437876709160f0c1c183852ae201dc03c87eb2b2a4ce486c931b0f3e36b489343f790d2065c437876707d20fdc8e48491118e084c46286d90e2e2004834939310ce4eb45128b9f16122d146098c11182e2ed4903806106622fac5c390e51dda28149a38fa2944b4eb424888c51002231c36c8369024e1adc4738bb9187a53d460d83311dda43945c58a350efe397241dcb55177a20ec5ba43f7832e21bc3b38867239212444638c5b144a2ac499586d907ee4e3400c905923ba3a4c35b8015121a42dc01f8d5f1fc20f6c33b819c90770cc45738a05141a36c44a8883aa7270f0c59553919d564d9c99592dca2bb27ec4ad860f067a0cec8ae5337867a2402227c2ad27224cdc40f801702f6105c22790e8a72320841559336a71b289400b937f23f14e1e17e8284a7031a5420a4e939c16477474990bea2533aac9b391df225238aa9bed08b05614dce292876c843724646df804d043609aa9b2c897243d4d565f6878b17114d065b88eab26ce4cac7f0533d97463aac9b38ff526571c6496ac4a5118d4b4e198895a832f219c0cb527f807a00e401d90ac832f065c9a54ab198b628948d884a523f12896512817d156147e60bd94a3012e1c648c7927ea3bf128c2528e2aa31f161c13d4a2590520aac51285870f99316e38b918f0b0a209c62d86a318821ffc20787c8997f0e1465f838aa39b06b41ab419790ce065c90f51c78b0a56348224dd78efa375a890c8df20b1446e5f28bbf071e0cc42198b91277629d43e791ee9e4f025c0bd869d0d4616947938c410dae105c0d28e732236162c00f82b0a237161c1568090832f219c43787671d56049c9b3911b0e32065a88dceab118e129471588eb20b1441627382f909c14296a4b8bbca13b368c42e504b8cea46027cec889111e30b26bbd21d17e91d9e0018767174a4dac6bb876700062e9443593431be7477c9b38e9728b64c0a6e9c28d05120bdc12a4d778ece000c5d2897590d6) (ReplayFast.packedGroup 6 0x2bbc008882d10662dd2642c46724e220cc4419209119e190c4ff80d5169a2c4421d8c8488cf2e3c75f94d084fb1e74776827d143a217c4308301215e119c2084af7959a2bdc2574eb38f3a3bb413e8a1d1042217a700cc0317ca2efc5d48b77192f10cc64b4b0f98022b5c6168b5517c62ef45d38b75161e3c343218431085e268c68b8e0129a12c3e5f18477161d311e2f9852b188e51b2691cd231bf93a0e5eb8bad15ce2d92739c5f70e02217c19384d328921d3a716cfe125ba357c7fa90bf1fda3876078864301aa0e4c02483310476424a701ce031eb2289c66880ff297118b66018bf5175214843164e0397322ebc5f69049170137a6985870514211d1e3cf87471aa201526bbcd77180537866008c2d17e64ec49b74d27a3f6295c6888d269afb388420c4d2791a632b65bf8b9717ba41245d64925a81a2492630ce0327dd295e5fa8be5177e2ea45c8843318c20cc452b4acb959619d43a44c938e021c149fd4c8b97ae481c5ea4b139fc23fb46af8aa91fe911fe56c8b0f08fe4034589888311a634645ea4c8985ba08ba63ed44929f931062338224926b025c04d830120d21064208828702ee24d2589c33116be2e6407885210a121df48084b0f98022e9c64b8b7495b32b645de4af785f2217a577cc03177e2ea44168b7695b3234c5d64acb8e9e553434e4a1d9c5646c496e92eb217e3f8450e8ff4952b2f4c5e688cf17a12a4e18c8fc6949f33641ed81ef0cea4604514c7a90502139250dc3d9292928461ed81ef2095282e601940d17ea309c6ce91b31d1d27a61e3899f1b220e12227c44f11bb2b849d68aee8b030f6c0f7867502a515be340872706121a94360944925521604247848d2186515c9ba87cf100253d4467856e8b0351246938edb0b0121e66568de127ae0ab4340800f0e4e0c24ac287f90f9e2004577856e811f0cc40474833919e2dc2399ccad0d3252b495e8581002e322ca3282db10651b5ea2492bc8b034f5c2c38de10d82145456c8a95274614d22b7cc03240e2fd2243cc0117e61e0c4f8444fa3c6488a184d1e329ad065e8528bbe81f703ec0bd94f72946024207dc0970132463a05ec17b093e422ca249532801f065c007871301c2431c4338869017a03ec759945d118d02f6389886723e60c242b788c70946128466180bd1d050c2604c8c7d094a47e498b40fb81323c9a05ec5d71f45003e0cb8add001e0384388871510ce0da4434844f0cd647243ce830920c203ec5e98b91185a2efc97591ad06421f3c05e8e0e81f7121c4688bc9291e2ed45c39059104246b419080fa889f21a41b48867032e003c07087150e222b748e48309089e3a742c08bd318322e446168bbf07223b1a2c0ce9d090e23445e48bb5170e2fac70e839114ad121e86d8e9d177a2e3c1c894ca889f0f6483083290f3e19bc51480551c590c261e188dd021e094670592e4848f2ea49168ba6821f0c84249848681cb0c143e6400f95ba065c2c0824710ce003c335810f0e221c54434926f229a1e7402980e51db2005c153848d06421044954844513d23bda072c7150e2200740be8015232a115431780e4821f065c007866b10ce113c2c08add1bd24534937400f889e219c123858107d22b740cb8057001e1c4438a926f06d221a48fd948f14160944087801d2706123419086d7061228a443c887b261213949548447081a07cc2bd80e302aa1a84317933a8daf0c04399410f8a661b5c0874a0ba91e0fa48fd8017091a0a9c399c411083623445c88bbf1c1e518a36bc17d002a11542468321088e10641808a2910f221ec31a84e5020607ca087ca1b28022952007c867048e160456e81972a0a31044348231001e006c36b848f091a094c107840f0d463ecc802810f0cde18c236bc00f003e113c1f482470b02219c43491fb06d247240cb950529d605dca0b86d70a2e14cc2ed85cd0b66215c3bb948f26e22344316cbbf29a62c5a2f8cacb161a2d2463c400f90ce065c2c095051882113c56e85f1091e123485982b1001e177c62385311f45003e0be800f23a517c622782470b0221a41f4886723f60da456e91c9032e541462086a529ee2a4ca7585df02ee505c36b85170a6216cc2d5801906424f2c42e877710f62004984841b26e21db43168a348bbf01140208638889f219c2c08add032e113c33591c9229a177c3888715191217c43998dde8bbf18cc8368b131c8e177ca75801b091e043a4f4c2311e85177e9bd80bf2a921234739444f90ce091c2c08add032e472422787110e2a32242f888690bbe1cce00b848d03b5177e587866f0bbd17c638a87112a92123400a45df93d2284452d8a4f14161ccc507444f832e541462085f10bbe007c156844f238e08c4299820f282e094c00784548bbf065c2ef857f0fd63e8cac880448bbf065c2ef9504848f21a40cb8add10ce0f642c08af70e221c546498f830cd61e8c87a86d32186123418e8d7d22620a9c1239506a2633b640be908b083208bc9c34d7d80a244cc1458a61041235f27c1c3d924de4184194879f0cde0154145828d1b22382c17e82471afb4a4c2084c93832e2b741ec8ed3032e2bdc38a871115ba219c1ec926f20c20ca43cf8c890cde0154145828d1b22552491f4af7832e2b7443383d90b022bdc0cb8add10ce0f642c0866b0f4641b487a86331926391ca75848f091a)) (q (ReplayFast.packedGroup 6 0x44622b7cbc1179a23a45e84541978a2eac5738b628a2b025c227447f8b5e145223bc2cd0561119e5f184771779113e9be8418881f2dc45c58aa917dd0fde66c86710ac62b2402943df9cd6300a1c7c3311c950dbe15287ed0f8d0cbe03b8f2484fb305c31e8c00845b2e0c4858bfa823b0064070c0170bbd02f65fa827d175102ce36392a719061b2462f82a507ed004600780111a2a1c0c88080e1218e128c252886706d221a4093805f22524d9c4a1843326fe3a4c00c8015017a2854198838f1f461f5453a8fec80bf0044093886906d2219c007870301c20fa488084a51186330c40084a10946431c68a811d0ce202cc02f85f3104e175c3a487510fee1a8ca24817d081e4cc4205954d1d8e0cbc1708211045a007c289855b0eee0dbc57c8b3516fe2eb40308bde86df4eb43af88e9144e2e2c8448bb8823b00440938867001e1c0c461880101c244048638d1506de209c2eb93ad0d320474645436f894a128c6af937f003200548d892dd00421f74903411d8d4a23a4a7a40bd894a128c2348ff523be3a4c8d892dd192e3f8202fc4a509464dfc8ef8019002a384a008c00f10de0da4008805f0dfe0382008c86910ce003c00886ff0cce493c319811d017a0dbc836920f0166477424683de86df1bfc319811d144a4014360944925520dbc208848b091a3a3485981ef061317343a840bd801e004437f86670c6602f475f879d0a8104760bd81cd29d502f6008800f0dfe493c28b86670c660fa4434836910ce289480286a50d8a5124351836f02f602f4746926b1f46321468891fb26e24eec08e8433195902f600780110dfe493c80286a302f6199c512944906de1b1435285170c6621a44338fd903e23afc642875126e217842fb90b301f6127468884110836047405e427d97222aa45bb411d9a22318453e8a2b146e3d647a2876c817b2fcc61693b1171e2dd4024865921510046434836910ce003c34080bd023a09f436c87010e0a004433889db032e430c47f8a9310f64c2420d92a90d821d4c0f78aee802321a41b488670022123486192dd25d642fc6af91b11582403444185211f7100461f4886906d2219c0088747158247ec58981db08fd00463938309032e282c8618a4f002220cc416841b0822286c155847e84fb02f408e800f07d221a4433827d0ce22b2490780b307be123c24690c30be650e43a4875111021a94a2481ef08cd0f7e95494eb29ee113c208817b02ee1b4c3fb8c4684fb02f408e83e910d2219c007827d00ae47ec1ef8de908fe471c36b87ed089e47bc2478e2c88ff34449b8862d1c06203c9e6444f9db255c21efc3e9017a0474434886704fa47ec007927111ba15bc1ef848f10f109f605e886910ce003c39386810e8e0c2413e848f089e0f7e2b7873284fb1a040078727017a219c434874706120f64a75817704fa4aa467e807a84fb3b64227411d801e122c1e18db7070609f408e87010e0a531a08ec3c30916003c52b811d03de19cc05992a909c109f617e82f7083213940f78e20823b0f0c245800f10d253ac52b8eeb19b207bc33a94511452056205ec86910ce003c75f80bd0e021c1408e847f0ce21e742ff888122f62bdc13e83df0292398c906944884fb1e7457b8eb304f911fe08e800f017a1c1438086d91d7e0fa4434836910ce11fc68891fb26f2446a23fc11d001e02f438287011d7e21a443387270f3e3e8c02a8a1d063e11fc49a8af726662b342fe8287132e0b743fe4935863e1e7c4348867126a3104857899688ff1a040ed91ef055611a457b8da3161e38042f09235083611fa08ec00f017a1c0475f811d0ce21e742ff8881257645ea08ec00f017a1c0438280fb0db23afc4338c931a224c946f08d7710ce34449bc8de081f73c9c4f440bd9d7e0fa44348867001e03ec08e80bd1a4e02f40078ebf023a219c07d937110d20da4437879f1f4601544cf8acb08d23e0a565cfa30f3e21a443394eb02f605dcaa68c41143a17dc5658751289221f4192828d05ba3c52620c31f126a216477b8c410ff9267e70d8bf318020cc468c40bd801e3afc08e8869133e344405e85f7189231c4352944b124931c62fb809b0d3248e42eb92e0989321a4433929b189219d48b04c4997e63004a3785358a12093631f89f8823b1e7462440bd90ce003c05e93fb093a53dca758ebf0a6a047452b954d1c4221f43a8874d071617f434a824d0a2a13e4021411d933e344443380fb001e02f49fd849d07924024552838301ce08cc08e8c03281a465c5fa411d90ce21a408e8f771a223d645138cd10ee21dbc2909210823b51bc08e499f801e02f475f879f1e4e3e8c62489e90bee31c40be954d1c421d3c4cf86c12892092428a83252746217a638c69d0d4651241928cfe94af53ac710838493d347744f440fb9d7e0fa44348867001e471c76c8f430dae0a943f6940318e247bc6b68537240203ec7d191fb2896295a7d1c79f1aa103ee8e38a1d0e4e1a0407d8469161e3e0ea258e009e8721a40079325017a00648ee8e0b0a6e144c4f4838724020f245894f27878e31fa76cc0790d824af2763c05107ba067275fc86724d5321698d8da30f91119e3bb84670f9e515c9d64467832e091c1988c8508ce0e4c4199270952719c45648cd9230923fe2fc873f25522a4c47f807a988f298403d94ef21724f5c62390c295df) (q (ReplayFast.packedGroup 6 0xce45d2895b22264afc5218b8d0f6e0a3c654944904520c8c3fb82e08c5b20dc0bf85d318c230a22e9c58b0e065052109c17f0e2e162c3818feb0426174c6ac421382fe084c3168df317c118b6109817f0e2e3fac9958bcf132e2eec19c899f1e762ffc60e8c2921ca268c2c5870302ba338c5b981e5153634645f8421382fe1c5c7f5899f042505fe2c58703189218b40bf9277118505fe624858b0e0618b40ae8ca1198a1b4c0bf88e117f9328636992af02fd1b4e624858b0e0618b40ae86d3194233164118e73119132862c587030da63274624862d1d3205fc44b8f3b11c252dc5dc935314ce32841ca839f07422e8c5c58b71257e56846548323289132863208c3510ed1b4e3168cc502fd18b638b858b0e0618b46ac85d3023918b60bf87170da630e43168a14987323945ee46d38e2e162c61c8cfb1892162c381815d0e2e30e467e817f112e3cec46188c7100220bc23486411bae4acc92f8e0b002e42fc19c86d321ca268c5338ca1071a0e7c69a4ca1994221dc7f087871ba2357a6ebc4691c562f045d681c3067229644d18a3514ce378443992b901fe375a6f0cca110ee2d943c38dd795362f5269acd351fd933f62c58703193a265c7154cfba5ba4acc5eb4ab199f619a45584cc5a6ce3a5263bd2b9120d312638b8c3918924d9c0bf8c618b161c0c8638e9498934cac2c58703218e38aa61cc8e502fd285600c8015002e2852243c64117f505fe38b858b0e0605fc6ac88c30ba6047466185d728ba49dc67d86a30cd21284723417f82fe307c61c8f3b18924d9c2c587031d322f4486a8c25285e1e044018c9d177a4c4419c8a6514b2444c2438877146a2e3c2f98395074231d47068ba716ea08cc03d8051244931260bf8c3917a23cec38b858b0e06300486a91b1132e2ef4988833914ca29644d1821318924acc5f14c498736338c43b8b750f0e079454d8bf28427084ca174c3982fe1c5c99591b126ce162c38190c7285d05fe4cf87170b161c0c61c941521d6006400b817e9873267c2c58703118e1b0c91b8c39105e00649808da1274e375a61cc58b0e061b0c6629236941f19cc3a4499f8b161c0c46388438d86492238cc82511851c5e2c58703246e0c1c46347138932137a36bd43b1ab1162e00887130b161b5c9a1939512851b5e2c588430e2e1c6474b8f270dae1fa4636881d0d221f12389c58b0e2631823b3c3952592299c5328da91a2e36c412f929722563da437186e718f11c4e2c58e3b1da23de22c5c58b0e26230c46383070ba6047493b9367002212447bc458b8022162c9a1936d0ece265c07a936718911d9e2c5888326da3b149a18a0f272a267c0ae87671e7630ec28883391872238c9888a651a32241c5f9838d073e0e845c78e6b16e930e661d851106723cec60b8c111c02299c6788a270ef6346448391d117d60e341cf83a104222e1c5b6832921fd2d6e0f18c76933f4e544cf4a0f8b164db48ab9342910715cc5ff458b8022162c4cb8a0f193a125c38b886b204e162c5078c9d0e2e125c462882f19fa1d9c7428c35132e41a47628383071a220c43b88ed288e2992507c9971ef24d9c07a8f26932f1c6474f458b8022162c5078c3916b64b144cb4c39941e3b142c587170e321d9c5ad886b0572455c9908de11a1d2d6e2c587671d8a21ac7428deb11263dcc61c88ed17464d4c5ad4c39973e0e5444146d78e321c5c36b92d8941f3b142c5886b0ece30e444188f117ba241c6568a64910730445cf8de91a1d162e0088ec50b16431c22487170e3233f444186d71fd63a4c00a905925ba27344e1803510d62854507839500624b245338a6d14ca36a468b8db1195e097c89586e720e5162e0088f791e864cac9b3858b118d3d0e0088f790e2e1c647558f279fd64b6c82c458b8946477c7f588f120b105fe00a8dd723ea00540bf858a9e4b258c3124f238cb6194c5b64eeb820e441a2e9c1cd0392174c67d4d67976a359c1bb411d802a047276ccd171b6247343074ec7818e3b9a406c80d200d3ace6ea8bd49d1b08ec1344e79984a1e043b74e6b865241ac716d1330412095270dcbb1072a2e6a709cbb9072a2e8a167c2cf05611b8e29386e29c0700f401c862516011b8e37186209c032f248f38bb49bd3456c5e44de1802a006400b925f1fea456c50a4dbb8f221e345c6478f8f1a1e3c5f84d778a122fc2617c01d185d35b63298bc89acf2f245da846b17b530be296927a8dcf1b9c6174c3f873630fa20fc41f1241349e7fa8d2b1fd9345601c893099fb1264224841106022312656cbc122b62e5a64bc78717d5324e0928b72990b30445cf890b170d31c65f592e717f1318671d936c8283138c0a084de989323fc6f94c47957a138a2e9c5d30d4531060288286961f0f14028938095df2ca47dd8b24959701448bd43e387c60a12560cc4318722e9252bd47122be2d7a2e9c5d309ee375a527d3170392232a2bdc3d71e4505fe03b857b012205fa514c0530abd287624c88291191286e1c88bba94172fcc6dd8c0093d34cbc5fc49db84661dc24cfd0c726d9265e46188232232359a49ac32504520a3247fd45320b12376192828d05ba216a441c017054e4dfc208487b99ba151a43cc1e31cf120ce60e87d5185120b63c9879517011ff6710838a8e670e8c5ae46d78e2e1c6400c46d3802a006401f462d8e32) (ReplayFast.packedGroup 6 0x105c20881c9159937367e2924b291135fe7a58bbc9a8b3d6ca20837a9a6b383c6164d27981a1f546034afb95f62fda67ed1650c2633162848bf2995317f497d4ca18d5e2f8a64cc70b1afd31866a2812c9433092c8e7493591162234603464981e219248cd48798fbe373242dc0d50cb2184a397c645181d1c8e12f86448e3f087c6b845a98a36147c626458d89d614a22b0d1a3181a1a9c60b454f9df62fac32c8b6c8a9b3e241c383850e161c1c6c8454b872a0cc4295c79321a110c66d88a5920de0d7c19b838191f210c46df40e59c92039213cc1cf017d05768b38610808321ac020414384f2139a080c49b09c1010e3b7875f100245fa020c1010ce619dc02080430a9e152c9a1832926d2370c7548140808704042a681430a560e04021809b0ce619dc654815d028244cc1b08e048a9b14ac1c0804301360404339867700820f5c0288c49195205742f681410abe370c50c452b80820f5c06f81e91dcd0e06020805107ae078c0a78097020219cc33b8ca902ba44cc0a08361092a21e20aec329268505061eb80511c5a0a2a021c1010ce619dc1eb80510086037400a8c49063a32a41459069268617ec42d85b10abd010e08086730cee32a402883d702ba0404339867726860f5c028893500f60f5c02883290bf641ac2af850d0085040602083d700a2055463d858d0af603740f1886b020214ac0ae854d02820e048bd85611c4616a449a807a82830104028886b18f60e04020857b00a20f5c0aa80dd0a56078c0ae80450032395c18e8dd305160d846c881408a9b18dc296937a8a573bb4435804100a20f5c0aa80dd18f632a49a183d700a20ca42fa828b2266158c104852b00850406435804100a231ec08083811ea509ee4678c08820301042bd81e300a20f5c0aa80dd18f602fc0ae954100a201042bd81e318f604020aec2270e5e005a080c635017f1c7c0bf8722808321ac05f8107020604043d187a119420f5c028815d00821fdc2a6934325de09ec38493bf14d1010605f8107020604043d18009194216340c0810907ae01446308c99063a0c0c1419225044e01ec020850d0afa540264cd1dd096214bc2218417054a0ab403d80410a1a3c7a630c49923c247722e5c71b0c611536650858d017e042408087a30012014400f852d0a9a157428692bf00f608a4912946104a916361eb80df03d23c2a2a6d3bf09f216842e5858c82bb04043d180bf020e040c3d08ca107ae01440ae827b0a5a15742a685f926852ac66118c751839153665083d70a9a3c2c0f48c488a9b0f5c06f812f198909ee02082270e5e4774297855d0b9e41b20aec1010f461e8413d815c8a6f489403d415d817e04049df87a30f424bbc6749342817f0f5c05f810502ba037c097886b0a6e15342f985f923ba124c662454d9942040405f886b0a6e1e8c3d092ef14d2125c38693288a6f04041c0c7a31951057608087a30f4232841eb815d1e1509ee0f79342817f04043d187a119420f5c02880bf230205760f793aa801305fc00440bf82021e8c99887a119420f5c0288099012e07340f181cf1e16037c05f854d0a6e13dc5588a6902ba09ec6ca86ce82bb05741c086ce956307340e7874b26860e0622c84e0817f073466287a30f420e0405f850d0aba17e49d54381839a33140e787a30f42007c43583812685280e64c8610870317e42ae8d4b0e9504066508051020202640838381003e46aa1c0cca107ae04040f18f0b020a01440e68dd306c21382080cca107ae01441c08f0b18c207bc4348a0323ba14bc7a9852b0bb62ac400d810110d6095414584d311924da2501cca118c20f5c028831d22660a2c113824b1406040c296862f0bbd0e0665083d700a2037406f812f19f602fc1c085610a5614b48ee8115063a4d0267dc01f044e26dc00b8ab10a5e46521c0c0bf0a1a4afc03d83230701331695f931d00f5328633b8673027232844a793aa994332841eb81390ce619dc22c8ca926860ca465d906b12fa126c6c84ca98f424d0a650c6730cee4daa64cd1a30d4e30321c0cc99051613741c082549933026c04b831d0516364426e4c6187ae014478585630ac207a42d48c49a57e4c3c03d4a0384aa026c04b8a029563010408a8a85844e09241444a198b6221849774a038a6e007408a49d389321392064c3ad066e03224cfc5d10bba1d424cbc0b7031a31aa442c34506d1210e1cb823b1932397208ec633020e0472398c01107a62ea41e38bbf06620f745bb83d917ca219c61692690866400a381cab90c251b4e1d284330d5e27fa34fd10906b1162e3208bd682ff00442c5870302fe467434f858b0e0605fc54288c3118e20a440e8feb0da650ba1ccc39916e51a7e0bf858b0e0646742c5870302fe1cc434f89430b161c0c50e92b30ba51a7e0bf858b0e061a7c8c847318b161c0c0bf869f106e1cc446347bd85b20b7c271471791c246c234fc58b0e0648dc36189430e2e231c34f86d3002a174c4778e2b23ea280c3de92f08da7210c2c5469f94321a7c458462d8be63b7a2e9c01927d1084e8ee8e0b1a4d05fe109817f0ba64d9c61141d3a1ca074a2e9c2130132162c38188370ba6356446189d328ba175c2ed8ffd1561174e0bf88370ba630a42c587030c5a327474a462d82fe084c60e88370ba630a43e988851006162c3818bbb1d2a18b45e78e990006))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c6368e648043038482c80170032005401f8e0b02fe2d0c01087771b8a174c194828b050e0e341e583d704223fd47f080310d4e347a010d1dd1c16008c85f80e104a23fac12d802110ee0e543df402181c223fc7f08019002e00541b08d5f00823fd40188a6d195e47747058023217e038482c82511fd6096c4e689c3006a177c2ac87a125ba1d9c406802091ff299c68b817f168641641288feb21421efe7fa886b11fd177e8ee8e0b0046038482c82511fd6006400b801502820ca496b436194ce345c0bf8b4301c2416412d86a71c4d038600c8017002a0d8496e85df00321efc1b092dd002a03823dfc36125ba22cc6a085d30f7e357c12b82511fd6096c70e86690e7a3f842848d431fea084c4a78e3d12f938761b08e9f25b9350e97f80d51a8535061b092dd0032005c00a8ec50bbf47fc2ef47bf84a23fac00b8019002a011401f91dd0cca18dc8ff8d410e2f17fc3d0856286c309447f5825b0032005c00a91dd1c1638749758023217e0d8401087171fea00c41ca87bf1bba371612887811fd51efe0bf8b430032005c00a8895110e22444f18a55142a124422488c5223e3bfc3df8ddb11611c5e00b8015003200841288feb10d61c5a1b0ce1d25d647747058023217e09447f5825b0032005c00a803f065238e43d08d5f0a423b447fa83cb05060d847f083a11b8a3b0a1b0c3cb03de56841b0814e9da338e400c8017002a09447f587a11abe14843bb83291c3a4bac0bf8b4323ba382c01190bf04b600c41ca887714ce299452c825f112a221c76189e314aa3f8422495a09c730ca470e92eb23ba382c01190bf04a23fac00b8019002a00fc145828707960f5c7fa8fe101e23b4471c8d5e9da317fc64488609c7322bc71c92fe9c3b09447f5825b0032005c00a803f1c1638746af8ed10f0e14841948f1f05160e341df83d710ee42fc7f08a6501e2097c3124f1f9c3a357c1288feb0f0e3b4412d8019002e00540048b431466258c5378877119a0e3499091b514a9387600b8019002a011401f8ed1065217fc3d0855f1c3a2182768c019002e00540108ec584a223547f54e1d8b62144a670c251119a3faa128c019002e0054128802119c24bac467914099c321a47fa8019002e0054018817f16860944010825b139a00d43bc8ce112ba33c46948a27024e43146b89165035a41e2670c17f19c22d0a41ec979146a099441e876e9a6f258c3114d2593f6428246fce9f0cce416400b8019002a094401088e722810f5624b838884a334dc12890bf25ba005c00c8015008a00fc70e8d5f1cb202fc1ea8e2b1a4a3fb41cb90591d8a19dc7f080f111be4bac0bf8b430c9208ec50689ab1fde0dea762c01700320054022803f1c3a357c3ce91949a4b38746af8d3725ba34947768fe09a6f38746af879d002e006400a8045007e34da692c01700320054022803f1c3a357c72c905907aa38ac12890bf11be4bac0bf8869168634947fa4e979d860cc4a044e1d8a12094485f825b00222d0c4348ff50662219c8d888870d5e5042670c887024d2c4e2d8807925f50f5612890bf04b6005c00c8015008a00fc1ea817f168633844348ff506622c4c96e886723621abc4438d3708c6357a69bc66b23292c4e1ea88691fea05fc5a18251217e005c00c8015008a00fc5898d5f1cb2453482c8fe11a4b1a9c36d90b6962718641ea88691fea094485f817f1686382c00c8017002a00fc41d8fed0a7238747f08a1120b21b6c5894ce187aa006400b80150f3a357c0bf8b4304b6219c8d888870d5e1424a08803110d23fd21eace0b0032005c00a803f10760f541b4483b8f3e34da1ead2eb00222d0c1ea883b25ba1bbc589d2dd1abe005c00c801504a20d1401f8b1314224164421c6a7121920ee1ea8d5f002e006400a8fed068a00fc8ee8aa91fc20f6c337819c87ab4bac0088b43002e006400a8251217e011401f8e59229a41643908fe10d4e38bc96e866b26f5094600c8017002a09441e1883a84a3005c00c8015108609441e391dd1c1633847fa83d51fc20354022803f1d2e4b740088d251cb219ac39086309a4b3fb48ee8e0b19c23fd412d8d251abd3a5e42183d51fc238ac8ee8e0b19c23fd49758017003200540088b430dde3a5c35791409d2f035412d801700320054022803f06e614846af91211cb319c47684843a3ba382c6708ff51c560f547f083a504b6006400b801502fe418c5a189e31e02049a1eac019002e00541e4883a861f087c421425b9bbe18ec00b8019002a00fc76292dd0c863f84187886904b50c3e00b8015003200fc022863b1bbe3b1496e863d20b218fc6af8ed10042190c7f08e97071a0f6c1e483d507ba38ac85f8ff51fda0cc4187821f047609944bc8da91b62396276fc60b06b53b463ce909a9d8b18ec74fc019002e4eca6efcfeb0c76005c00c80150c82377a74cc5ff0ab9377e6ef92dc9d2f1ddc31d801700320054022803f0efa46546af43cf879e220274ac075054a49f267dc1a70da9040e336805107a2041c0818cfb008939ce35b8c2c9cd72a2445f4e498c861a5a716d17b01323d4c0f8c7490ea206840f84e0f8ad620443da4e0d8ce22b22700c79510ee32f48e84df382fe2ecc5ec8c09180e20748b84deb968205fc5ac4de98dca1b6c6f0cbbf02fe2eca6ebc7a919b1107e210841e9ba730b436f8c0c959b) (ReplayFast.packedGroup 6 0x208400b40cd819a402a218c3a3043e1dfc6d48db10e6e1d848df835b0b3a140c4318430a137070c0e0838aa1272efc2dc8b90a113234c5ec45b9872216e21f1c7a107c516e619887370b72327a839c6a51b71416619c90a31eb5412e60288d1181d41263e385d70f95409e0e88016a03f0efc6db4aa1893a2a82808c6a7181d403620b8411039212ba48fcda91a2e247a643cb9f17f22db48478c8715cd401e25284a3002d3fbe5b58b611fde2dba7facc091772306c7f7c33121e5342619882ee98e30cc46844a03898627ec7be8a0318e102ae32c91650c1e02ac06980cb22d53fb61568416802b126c24c80148d0b1f4c6de8685114d3fae26692de9fc32dc43278bfc9fb3417c5ff8b730c9a2fc27e2c65b16e13c8e79194829f6f4bdc5b9865917e137068b286af1b813ece0e791809f17123c00b4f8380f61b4419195a09be32ddc1d08bbe900b2ee41d08b70812b07446f84093900a308a048c091012a024c00b4b3fa9022cfa7bbc6af0c1d3dce954848f09c53d660f786730af5344e10f83910662397c68991549e970f6c33788809e871f7479dc86718593c9e33781090c6a3e2c31943df98060f7c6438dfe9e3f1abc6054ed18e9e1d342ff867c9d8b1bbc6064e9f9ffe54746254e939a621382732c88f112a300c0bf8bf68f231e445c74c418bfe3aa21f1cc4107c53926166832c9c7b2f1419c8bb09c730eec7c24e318e12232238bc67300a21c5a715c0170e0e07c2081c52d0205388e68d8cb3042d387644788951b8b2f940bf8bd883ef01447c481091c6207140fb4d5f83a23baa6a0c71d0e36005a686c03900762a745784ce187ae343214dc98111fa05a414d4b43a56638ec52dc01714ab1c348ce4a158dde4dba494c6ef1251278e5f78b711dda2e2a4e7cb21164a2d447768b38939b364c0478bac938712a400b48bd97b22a645c246d7868a087c69c94448d2f14245b345df9ea6388a2acd0df176d10265e18be716ce39245d743618e121b5a12dc35b06ae06341649142807f01242cb401784a23fac00a8e2b00622364975401580624bac01f8fed04a23fac3c4825b0032005c00a836114aa21ac7fa83ab10ee29b45328caf18ca15644318409217e397445e8c9e8813005400b801900624bac2ac888d139e177c1b08a550812278c01195b68ab3005c00c801506c2295420489e304a23fac01f8fed0f12096c4358ff5075621dc5328c6523ba382c34b855911ff08ec9a2469784a23fac01f8fed0f12096c00a8019002e0d8452a886b1fea0eac43b8a6723ba382c2348a590662519a2efc019002a005c20489e304a23fac01f8fed0f12096c1b08a5510d63fd41d5887714da32bc01892eb23ba382c50a8d1b0ab3011452d440984a23fac01f8fed0f12096c00a8019002e0d8452a886b1fea0eac43b8a6700622b449754361806233849754217873e08ec5a74213866a0cdc4808f872ad624ba022c48b071500c601f8fed04a23fac3c4825b006a21dc0188a66806b00fc7f682511fd6477400c80171c1600541d880451c5500c600c8017002a09447f5817f168600c48d8888714b236a401f8fed1d0235cc68b878904b627344e180350d5e4594aa9860f0a06084c10a875b132e229a109c17f1686096c00c8017002a09447f588e10ba636a401f8fed0f12554c68b91651d02264c4e689c3006a52f43af8a150f9e20743e287c70ace16249608079030e0abc491901f1d2500c66d48019002e00541288feb02fe2d0c01f8fed0f12096c4e689c3006a21ac7fa83ab006221dc10f8a5914da3fc46678895195e140c4f18dfb1d25038611d8a6d195e1e243b74045871a0e7c1ea8a5a807f0384975817f1686008471582511fd6096c00c8017002a10247fa83a7006200fc74989e3112a385201fc0e125d6006400b8015004205fc5a182130d5e29542048ff5006238ac1288feb074e23bc35886ad0d4a096c4e689c3006a00fc458841b0ef64b245338da91b6229641ac92971122033c7db403f804203849758017003200540bf8b4304261abc52a84091fea38ac1288feb11de174c3539059008a00fc3f487f3142a144c448854b1abe1e842ff855e842700847158019002a005c07092eb042e3a4c4f18a5b04ae084c20e803104a23fac1d391dd1c1634ac12d803f1e4e23bc2e985df23fe4b747e189ff018e3f841e2819d0e7a053a10bc36101c24bac1288feb004238ac12d80170032005402289cd006a0d9c1cd821713c612ac19c88e51e4e23bc52a8d590ba64b7443586971fea3f8420e8fc31db2299c43b87770f263c4c6af4217804203849758019002e005410b80311fea102671582511fd6006400b801521f5085e0108e2b04a23fac00c8017002a085c87d8ff4842f008471582511fd60384975817f1686005c00c80150ab2221c4488a55142a085c0bf87e9103a23143e387c5081216242d288b086c30384975817f168609447f580211c56096c00c8017002a1b641b08a5511de174c4358ff50062177c461881d2592285453387bf912229622efc0e125d6006400b80150062008471582511fd60e9c0bf8b43007e382c52d8e9313c6230c44a841d1a72364c1ab8fe104220f14144884b050515661288feb04b648aa1b0c0211c5609444728fea81c30084715825111b23faa010c0e120b209447f5802111ae4baa011c57f0fde)) (q (ReplayFast.packedGroup 6 0x345c02f8c09184a1abc1878e2717dd023602f8c09184a1abc1878bef022e2d345888777011a2ff431f87a919d624c631f8521140a28d49738cef0c4a03fc3b886f101760dc417889308f530c3c5f7808d17fa18fc02f8c09184a1abc4f18462811b023402f8c09184a1abc4f1830f17de1ea45dc9183182619441b48b478662118a3d4c08d23060234635934a833b04241e48057168e21a40ce408da4d60f6c2c0808c8a9b04241ed854c8b03309c612830f17de49bc90a8bfd050304242a6408da4d62ee493781ef07b61ddc02f8c09184a1abc4f1830f17de21a45d183310f5214246788a59144e27dc4d18ccf0c2a0d44063912f0b020a04073808d09c931e69ac8c248fcf1efc3f349e3984a221c933817f18110c3e187805f181112f611d83910efe40da187c4bd17720da4198830f07b619dc29c811713c622041c88777043e219c61288871f8221944518e70897b0c3c63584bd06d131ae1ed84970706231c4628f2b0bba41a225ec867184a4d6c33b830f1dda12f45fe8c2717160f6c4338c25169a2c4456781ef18d64e3c245915f07061394222914e98d71abc377821f0efe221c1998ad1247e21946788a3512ca24b451382392b021a247ed8e812aa6059c63c44bd87b6219c084854d24dd0c3e7768bdf171631ac5dc93211f621dfc23484bd10d223145d18801061d3ec698d8b8b18d62ee411d8bdf10d22e8c2198fb1134636c410f8b3aa6434e6498d4c6ba6424c6c1e48c6b27322cae59584a1264b231c462870f0e1a41a2635d349263513b63448687030e13b4635532197162f3498d888917be21a48e18ba2a63f21a45d1531b90ce3092988c0e723493f061988fc0a61f124427052d3a5a62ee2986c4a11f091c7e3d18c27048e1c7c5c84d219a423062117cc89045e01e479b44bb89762d845c983a5175937a65da8de9176119e683087470cf12af627384df03862af22acc559175d4be697c817f10ce4dc2985cbdd11162f92980c4a5002d4a9679892a5183d4be649a8f31024d4bae2508ffd118a177498b882f251a0c0483f841908a6030c0c04935926a30844488c0ea5bb2e5c19892dc84a70c0c12952e59002393296ecb7f22262f7296dc70911854b661988d1ea5af2aa45c352bd96c62f0c5548b7c9df73bec7c886970c1d0b4619382d11f51324604c81e70e164a1a4a5c1c3250d07660ec86b11922252a399d2bd16ca1ccc5af52bda57a0ea41d28b7ea57b2e5c1d78b78a5771c6c66052af96ea3e4460b52a591223032949cb65172e4be45ec527b904e20a400b527798221f446094a5f96d62fa45ce8bb314be2e122bace4b214112ee25d8575172d492e5e38b6321422e52418d30d106149262b592a4a47f0ccc4ae5239a1d6270c8e351318902416242dcb5d0a12216a583c385070644c458352378e86450a91ac6cb1a6148be09c83889d6f3adc00b522d88d64162911c07900ea1b4452e521189b2078c906d00b10b947ee4df8a589ed72ea45e98be517223dac8e151f9978a2e6c5eb91c3170547d65cc8bc31702470c5ea51e797262dec5b08aa9175d344e6898bb2a3bf0c9c79b4d1397d22e145ce8d1316d5474e6528cce8daf2e5c5bf8bc106661b5a8e7c099012e20d28e6d0eb238e03d44e151c996fa0ccc5bc40c5818a02428e3d303235742a4463519d918a07444614719802e02fc38c51978936138a8c7c19b082544867968bc2a20f2f4c1998ba8937f4adc5e58895180d261e24093fe8b83143c4ad40898b820a644c389bf01121bd490c410f812e043a880c38d22422d747a6953707422dfc8838b872202235c4768b91171632748ab84972001441e1ea918f224254dc5bf8f4d07aa0e3424b912b171623845c78459220e137a895c0f5218544861ea912116fe2394895512187aa44848c7cb91119a44aa890c3d5231e2e1c439838d22422dec8cb8b8b11c244aa8cbc1ef13a642a48ce849b002e17dc411874f232e217486e84e6a32f132c8cb519d83de274c8548a9b170205fc5c2886b171e221c27084e51192110c400884d16fa29a419c89f10cd22e0a4e9c32113a5465e0f784e1232b12648c8c49b21d6005a8c7c8e3225721ac5c743d5871a2de47b08f63075a2d748958b872202235c476810917222e2c1ea8c9d22ae4c328c2c7d5171145fe64e8f2b22d742cc4625161841a0bf4127515f89ba45541668410a2ab453c1c15143a2aa376a898c01b049d44ae5bc83ad16ba3d8c0f78f61071a21cc8908b91119a23545c78b8b225244ac00b85f72262122c5be833322aa376c8a1874ea2ab116c91751438bee1c042ee8b8520ae376c87f8b8122821f3c3f48ccd1711450645884cb29f544c61c68f611ec62de41d68b5d22422e4446a8b8b03de44a44668b8f2256005c2fb8e930d961fcc82d90ff0e9e19a45c086d90baa17745c187c5258e2e22895c1ef092a3a4c36585fd24421d3a894c321263d44860f7911b892e441c27250c3993a4acc8615107892e327495988c50e1a0bec00b5101970e235c4768b911716327424b9171104609e41c250ff83de43ee3398752a1e729641018770870300b48df838106bd291e4b28a46a1b7298c5dd50c588b222c2861c70d002d42fe8f091e51d373a6c00b50b983a202fa854c70d215142ce2ee80be865b138427382f9065942a638780169e4b3c944ae500b903e) (ReplayFast.packedGroup 6 0xe9c2958361178a432c4b78641066216044778b7d179a15062ff92628a570fcc4338bcf10d642a446388c30a820d9c254856f19862f140ba852a8a8342a44638b9517820e9c0668bab0956143c2a581c3178623bc5e68a9b0a810fce4338bcf10d62abc5e68b33218642a498d88c707e6230a599caaf179a2e540668361178a4d9c50c8b3316f94d9e3208b951756143c915535983de0f0427243f38ef216dc04c8bab02fe2f2c66185d107e62f149b38a6916c6193c9ac536797961f4431d935916c607bc339874f0d4a44829accbc70ef22f2c4018ab316620e8443b8a6714da29948fd8caf04be0cf463a93731e521bc462743f3975618c431d86650cd22f0c5b183f321bd2abe4338aaf179d4c6e8549313802a231a931c7a11d5114ae5e18bc1261a2f045ca83a7019a4734287852aa1972f045ca83a717862f1432580cd0f0e434443b8e9d14da473465790ca819b492c06689bfa6b226fa925cbd1161605fc57940cda496498c5e980cd24764c6a931d33d019b498c52a8bd31ebe1b0ca5688b11a62116c2bf80cd293a497a52ac7ad14a9498e3d687e924c6219c5e7931317a629569598a54a62723545e6526397821fa45e688ef2497219c5e7523ba39a325640e87e9192a4e7c8ce84aa8d3f218c06b869e9e7f2c9c975824b1e7d115e19484971b863cd44be81c108ad400638d871d24bd3cd624b83bf09bd008619485ff0f42366443087e90fea36846aa8db903da17747d484e3060e00826c0d539178623545e688cd11ae2f445e48daf17560e54a8c83a1172a0ca45b184592b412abe43591cd0a1e2eac5ca817f1b022d8c55792b71e6a54e43208dd10e122f12557cbcb103a4bf48ce8aae9e6b07bc1ca85812292152c5be80c717863ad61eb93129b0347345d5886b172a0e5428781170a832d8c06a865b239a2eac8e384691b021b643848bc51d6a15026c0c17f118620744df914892df14d42b7925717a515be5e08535179e4c3443e896f175514d643e8bab10ce14d433c856f12df03d485488c7118612a4411925e8cf30f0c86184971e120c141c1453590ce2f4429a86af249514d65e9861910ce2f441b4886910fa2eac29a88d3271e2f041e180710cf24af229ac86717a22f4c434887d1e6a4e3c66c8777229a3e8c5e191f70a6921f6800896f179e2f245d58d8110fa537c767cc9d092e231491d90b290fb21f424b94dc90fb3b3c931838510fa18cc38e928ca4c7043492f80f511ce2f326c0cd812001492e0088bc6a2ff0f2433781091f0a004431a8f890bb20744390496f92de40065e48bab17a2219c4358bcf172a194c8bf8bcd24c62df43ca83ab10ee299c68b8fcb11ae2f4c0bf80f5092e3274800924aa6b305fc9e35263979a2f444338bcf24c62f4c7e5935381ea45c41df8497193a208c1c281cf0041498e5e88bc910ce235c5e741f7878a19b40fb517f97a22f244339262a00340048bf534d866e033c1ad534594b647948d54b33906e23bc46a8e8517822f4c9598c9d092e430c8c491e50db21c349468bc51796039c3208b331215295652a8aae9aa30d9c5e0934117a605fc5e3886717a2221c4758bc923062f1443483690a1e51cc3698b631aa245645be534189664cf679a886724ad4bae3348f889b0b27dc3084c6198c2184211fd55b047d13b601384ec8ecf19043b347338efa361236bc7330dad4b560bf92ea83b3034c0ec508d912651da41ec7791079265e0138996804705fc011415d986205726a1c65b1a85261e4458986949f072c5274e2386624232406c8672b711f8696a93428dc71e2471145158c7a1b8a0c1c1790a2905f63bc87e082e71de4406409182e602420bcc1790121042e085809081b7036c04840dd81ba0242071c17d012102c60588090803b00740714181803a060200dc01b03054cee00d8180822b006c08a533389523642995c6af17094ca66508bd8a64330444788bdca6372f04986c8ef17994b5697792a1a3ca430a945c6f101f24142933cc09181a233c607515f91d62f620cfc8e7181106560cf81951fd934de0468b70935330345de945f16ea30044d480f10c861bbc69b514f8d5e38ba233c467185909466a092d504a140de71d8fd123c21c741284fd19c76230c4638827093609427d8c0c701ce05527ced34d0c4636740788b6694b747942548a5a9ce723a45fe4e719c4e12942518a5a9c4f231c462882921510b5627382d509c131e67398c1898b31adc7c840cda8920332585cf9d16162f4244fc6330c72199429947efa9463f44665474b83de19cc3a541bf8cca227a061c0c318b22e8a061c33306622f345dc80b38916447453184492612137c2708f071c920b3403d8db7015e030c04882b1037e1fbc059815098b321ac611934325de05fc63c8e2717720ce419894b71746316422184e10822079c95081be9c4f4bbc63c93430706231418290c299d70e0c17b90c298f3125c2488bb906722f323d4c5b309c2137c0d082d900f516063ca8ddc85ab0be416a430fa5162992046c30f011a19bc33a8bfd18262fbc02f8c090db6210a046c867011a017c604830f17de1ea45028a350b022ff49738a330db2309c4f1c8c310024cba2c0c8691746023402f8c09184a1abc4f1830f17de118c198833317722f341e4930d0b010236046830f17de194431f8c1317fa33648c18c788f53))) (q (q (ReplayFast.packedGroup 6 0x221413182612a7a04148d8912903de4da24b8c493092a005a130c26304c23a141d1888510664a744b8826104c63a141d1888510664a7407381091c1125c69d685f51a6a0e344428833183e25c41c68e07146a4da443a8d1703de43fc33986a51902054a704cc01275a17d469a9371071a221441987cf2172215c70493b1001208cc69383830dde11a445f8a890986414285cc5dd1ba24da2704d3ad0bea20cc60f87cf10ae00246938e071476258c43a91a484c74eb41c68e8507461f3c24b8dc31e560e0c71c82631b57208c4624263a0d246c446489d328d61cfc13c426180ae3a141d1888504c238e4727849726d109864428bf310664a745c78c010c962fcc6008521198a098c505825904c236ac6974263946a28ec6d483551fe2098c2a143a3a1722e3c5f183b107463822865c561121942e68c287d517ba0ec41d188331f9f21a48934e859f9e37ec74291849f9f2e3c5ba8e8587520ed4704c369106537ee3ea8b6e9b034afc27084df03da0c9c03d4d51a152232264ac339073e16025becb7d038e4cea5bed4c3038e060254ac1e7232d29e6534946b2151295619291ca859301845e78a5517a6235c5e480cd05922f0c53c85090f2621ac5ca8657152a27dc4fe8d17194a299c43b8761068e33c254aca95175601845e78a5517a623545e688d71792495c1648bc314f214243c9886b172a195c30786130d4a031c06a8b631e560f040f786092252497c2fb8f1d0db22df4504896314de21dc1a8930496fb018452a8bd324ae2f3c46b8bc90c120b245e186571f9d2a560308bcf14aa2f4c46b8bc9019a495c1648a7910d62e541b383311bb2360252ac2c9178629e42848061179e1e4c4358b950cae05fc54a8bc706ce0e5443b8a671a2e183c3538bc907e629545e08c9526192bfe3349000944b1b0c37f8a24956719a42f149b99032337a43ec81d118a230c3e285d50029166e4728bc0871f0f04acf42c9871e1ddc29c8061179e2acc5988af514f2225c4358b9505922f2443e8e851ada235c1b38aff25921e845e98e0914da2df46a88503195e37ea164c0cd14f221ac5ca838f0eee01845e78009178e35445e99257268223545e687a10bfe2df48fb83ab0b362f1433282c914ce21dc32d8b63200243fc5d5850f25ca3f32164c86b172a01845e783ab019a225c5598af51b5236c452c906f0e6e1d849a6850f0a0640044808b63137203546da835f0d620b2421f459b94f221ac5ca8061179e0e3c0668d5117a623545e687a116fa0eac2ff92570eee2acc5988af50c82166a6a8c06110d62e545e78d51152a2f141988641245529e60308bcf17a230eca5b88e5119a2f0453c8bd2871f01845e790b917a60e3c5e88c3b296e23945e08a79a56629e485ec8c511861c3400a4a79904629e21c7c38f178a42e45e9817f178e01845e78ab316622bd444b886b152a2e5457f83310ef6190443b8a671b52345c6d88a590f7e4a5c066869f179223b43538f691f1e247a85cc38f178a01845e78ab316622bd492b88cd11aa235c5e88bcd179221ac2ff80cd172a1dec32090b916fa0eac2cdc59b10ee43fc53386a51bb6345c83782b5155d42e62ff9071004322ac01050339432430a1c7c061179e35445e9838f11ae2f221c7cd5117a601841c792568a5707bc670438f871e2bfc1b380cd1aa22f4c0308bcf0ef614ac28790b917a22964533887711aa196c5e68b630bfe43fc6ed88a91fcd14ae0308bcf20662f4a1c7c6651aa22f4c0308bcf0a560e341c78da5206721aca93452b975619940668061179e2cc457a852b20022d8c3bd90b917a221ac8198b95178e035432d89071b6a452453386a50d620cdc6d48d171b62373c38187cf224a0d7a85cc061179e3544a42500187820a02295c52b1aa340046a88fcb8e1247ca6a8d00123b2354257fc061179e0e6c57f8bc09aa301845e78fcb1aa23a12800c061179e19947e58e851ebf4aec6a8d157166700546a088c695ff0d9c0308bcf072a0e84a8c8b9500822d8a557d10d0c1e3f5c85e4a9590fa2eac9a283f28b372d8c0308bcf16622bd44358b951b4a03543ca88771b6a299c6d48d171b62427c2cd803292df0f0c440464d8baa42e22b7c66f033914d6326852113b228143128cef01de165a030c0610ade21f2030c56f175614d40308a9512de21a44338b9517a24af43a3938e952b0184295496f8786219c0388a948adf14d4008806117a63d7c5e38b6317a64d045e0896f06ce219c5e886af10d22e54287856f19e218ec4ca906123ee31c22b7cb950a1e394229ac01100c22f4c2b7933c871f2eac140887c80c300445e38b3115ea2abc1b481270d5e0e3c5b18aff23063bb45e28b7d0a6a01845e6914d0f3a354257fcbc911ce23ac5e6914d17810e3e433924b06d20e3c5e291831792342443e438f90ce492c1b48535071e423a557c011178e2abc57f812723da1abc8904aff95fe2f0a557cbc3155e2bfe328863f1792460c5e24aaf80222f1c4338bd10d5e492c5e185091e5a183c3e787d513ee2f2c12f89891286207436c88c50d0e3f3c2b39421200115be5e383db17a63d7c5578bc30efa14242b78bc50cde219c5e8938f0d5e418443491f7199e27e4513865119e22f24140850e955f45344b7d38f15fd15be377890d0d5e2bfa295d33d17a50fce066886b10ce2e545e783f31782) (ReplayFast.packedGroup 6 0x1b4a629c2270d5e480a36bc25700c219d443483690cf2470c36b46d390ce01840ce86710cea015431d817f0da6314c3cf93812355314e4338b8f16ba4cac1b4915b18a51b4e1c683bd07860f1c9498b79171e47245c286d316b935fe31d8d7f10d2143a6bfc95d12c64a3c7ce461f8476187c3ba419d9c4e199c338817f17ce2fdc09386af0339349e11d922c96373aac8d5419d8c760674796465f9d56497c854834990460bc698088c6844f225c113883305e20d246938dfb0cee2c6c3ce92f90cbe4f8c0b2888106d246141e4843322b235fa693c65f27c6225c71c811705e20d2458d8897044e20cc3ce865f27c61f3c47591f30bfe19c48c18861110226de6a98e2c844f197c47293e282ab3bac00b41038a5a14bc028863b020605540ab80dd03ca089c4db8dde950b014454285ff0ce63c4c2b284f301ba54bc0aa43178e1640a2178c65f27c6225c0ce88e5106509363b882f10ed906760ce824d10d2225c6bf91270cbe4f8c2198dfb25f24af2128ceab25760942126cfcf0a12197c9f184330efa09347e4866f112e06746bf8b1b062e087c0b29184833b349c0ce4de380ee17f42d790809a4f09347e4865f27c6199c890419d849a3f2429c8b1b1a4e05940ce4d2790d2449c44b8de31a4e09347e4865f27c637ec1d280d50cb23fec03088eb11a647cc69a87091ff9378e32f93e3112e378a126c897049a35fc29092f91f8e461492a91cb14693f1e7e391f3112e09346bf852125f22c6c7d18dfb1d8628148e5c8690686449a126c3690cbe4f8c126912191d647ca126c24d078e2c6c31f865f27c6225c7d180111bf6349c1d288d31e0201845958d34a18342a47fe4fc78cbe48aa126c6190a7234448c28897049938264b192e69bc705fc71c4c6fa152431a450ce0d0e8d226619488858bfe472a32fcb1b112e226432f8833119a47dc69a8c6f224e378c01a877b110a0d2486883312241221644b865f1066233469a91f71636221419090a90ef631bc89388a11ba23822442c8970cbe20cc6f1877b18de449c4668d3523ee228458d87cf1b1e3f1c854801703ce221443087ab153638266da8dfa910b225c32f883323ee1f3c58d88cd1a6a378c7e38d8f002e126c6a8877b006a31bc89388991c1217fc442834906664304972c64b1bb93f1ea3588250bfe1eac42c4de3912e197c41988cd1a6a47dc44c8b1b0f9e0ca46f1849928d64b142fe85ff0db21c2439f8fc706923f2493c8ce1110a192c6bf81251bf5378e3e78b1b112e197c41991f7119a34d41948d8f18de449c44c801703ce126c5ad84e51bf60e341df8d7f0662378c2ff83490cc63852860cd591f91378e6379127112e2c6c194865f106647dc3e788cd1a6a363c00b81e7093613941df8d7f06620e3444c877b10c21e84868834898df225c32f8833119a34d48fb8b1b0f9e31bc8c283291bc6126424d8d8f002d378e194897d2b62079c2fe946b2a16005a637c8970cbe20cc4668d3523ee2c6c89088970cbe20cc4668d3523ee22646378a590476095c3bd8897006a268c51a8a6706f2327c72e877110ee11a4400861d1c623f22637c8970cbe20cc12b8035119a34d48fb8339110a12446ac8fc90c82241c6f180e091bf1dfc198821f06ae266c4ca8caf18ca397445c8c9e8cbf228458d88970022349c32f914d06921f54284877d11be47cc3289213140a21a43228c6f1f921e7c7a548df8efa14248a683db1f46015c89780c70c2a27f4652886926ed197e32f8dfa9147455c95d90c111bd197e44b80111a4e228c44c88a116364b948f988d11a6a21a4893865f1f2201844fb8a0116963aac24890c7131224b42ee928f0d12023c00b815b1afe073c65f52e59f9e225c451889916360d1495e8d7f078601c41a487471552461295ec3311a72023a94ec75b0c29497e75591eda152230a704c1e7109a17f47b948858faa2f2a32fc8970e4e197c8fb88328e47216478a88348cbf2c6c32f879d0692225c8f68035230a10a4a0d465f91d64f8c44b91ed006a0d1439387231bf622140bf8d2724be0d2432f8f00910b1c9c7044723912e00d48c288851e963f2444b817f0e46349a8f6c89723da2c6c3cf8333112e1f3c1f489bf02fe349c35488eb27c60ca478a9157002e126c1778b5b1bf5497e58d914d1bf6495e32a8f008e4747cc354912708520ccc58d92570e460d248a689ff1bf51c8e56287231329495e8f9922b91d64f8a8f6c8d11a69465e32186af01e23b0c7928a050676345c0555121a25635fa742c0d518c138e64698d349c13225c442cd3511a247ca300c3c31b6d0e8e19d8a5884c316ac30040359c1209848c2888510660e7c6bf83a31d0a00d471c8497224100d67428261230a2214419839f1afe0e8c1c68f2b275a465c24b91ed225200d44118d5123ef238c8f9c7d5182147b624b81ef236323148598c9ca32f098444288332243233469a50b98ce6425a7e4c7d517f522164428e0984c23a141d193ad230a449c1d58833072235fc8a6834900ae098c688824d8022349c35787d5043e14241268bfa86931f545f642639c9e3f246358f2684c30e8c74293ad171e09845d3946f07220eac6bf883325f2453402b8bf30f2e33146678a2f194a34a41318e4f1f92049c7934263980218fc3098349127109865c782611afe0e7c434883284c34eb41c68e850746)) (q (ReplayFast.packedGroup 6 0x89c2ab84c114fa229c3ed86790ba613941ed83d90d5e344a260d2f9095628ac4ad833306620184260855925a5174e0938409215220a411392f9104a1b648c18369095620040bf867903de4fdca0f88bd19a2174c67848bd944e29dc86f8e39114d012e8c1812706d212ac20488010096231c18388bd123a005c41385d125f2089c3a486a529ea23a464590c7193a0184287842919d9247604c894a917b1024183804b1046250c8ca801725f2089c0e184a9094a1d3428794730d4a33b22e9c331175e4cbc5d844ab8ba6102425590a910524be4180882511821b640bf886706d2049c9d685570fb629f453b895b13120ccc1988061098210645d9815b16351f6e45393290d5e23a460445d3881212ac854882925f20c0441288c1009605fc564886706d219e409393ad0aae174c53e88a726561dfc7e086af1765174e515895b29e20cc45db4557883610a4208806089571024255804b159205fc43388c72566355c18380170be6267c3a48a6903da014c36a85af0ab912ae204804b118e0c1c43484ab1ce21284252812725f2005c2f9882303e23bb404688e925ba2eb2255c4ab25f20da4030833310ce21a420488c7060e012c0bf8127044e51cc6788a77114e1a94994874d0e9223a40e185f30bfe174a255c36900c20ccc8c188690812231c183804b02fe4d1440e84ab024e070c57994730e9a1a943ed8eed097622f453e88a70aae1f744ff8d36917b0ccc4ad47dba8e61f6c2e087dd1c511f9e18394548ecb070c6ac440990d2128c3b286d306d2460c09388c511861b648548499081212640bf8af300c210a44ad923f19e2284c53e8963132a1f9c45e86af0d0e229c2b387cf2842089a3f3c4290f463bb474188e9139a310469b4557976247e495e8eed16d110260bf8af300c210a40258a59134610243f38bd7176247e447492bd1a6e05945b444098aae2f5420488e91f4602323f3c06115e6382491f47db97be470c5c5476589461d9428744a3918a230c25190a88ecb130489680608da74bf48ce8f09002d1a161c8836880d708ec0358e5c8d07079c00b44c189422cac7fe88c51ab20f2438790a90e1a0c04369419d8a122e02025c19d00c2199c33886750c76012c5f38b691cca21a45cd820581aa02ae28489ed247d012e43380ab0096129c254801721524d1424b819d0cce19c431d87270b6e05fc66084c1140a28d4102943d280e23a46ce8bee8983018489691fa840b27645028a35280e50f44598e51205e148431281b90efa41941268c530df9012e333819d00c202ac23486710cea18ec0bf8727040a219c0258d170d0a13045d98bbd0a123dda260c7270c76199c33a8671015611a40ce8061040a012c0bf833909821a0c8fd468597d237bc5d7404b90ce20dc0bf89a313b2281451a8f9d0db2250c6bf804b16ce2ebc7868368809740bc7ce85210efa1894126906519f22bec0dc892f0b2e24740258d791779012e29083390fce3b0c025468392861b647ce420582fe199c33a8671033a0184102863b0e4e478c3418f9d0db21a1419c87db1b5229646e48af3112a230c5a08be910021d923edc19d00c205fc31d86670cea19c410291e30d061a1419c8f9d0db202ac23489a313b228d48328cf913c62aec5f48b67112a1bc4078895d1e4a0df4694852510ce313c0658cfc8d0b2ebc5d98b610a12148444a86250d0a276451a853f0a864cbc08c88391e811a166d48a591d1e143c4358bbc8d0719c431d8a05141236a44528caf09822ebc2848521265e14fc41c875c898328344d58a05033a018433a817f067229648fd889516862dac6718bd8840b49745dc87db067250220cec19d0156128c85488c3094a005c2e884a108d2199c33a886710d250d20cec0ab094a128c00b90a91186208c4008e7125f2128424886670ce219d431d817f10de06743428a3514760d544b187db27a235cc3ed8a411a2e35fc3e990e51b7a1edc9ea82050fb61f4c81787830a42419431284c101762bec341856d0ad2229c48091090576248a3edd4a717f91a1605584a50946005c85488c3104617442508e7108d219c433a86670d0a2ff45b88bb9227a21a4a1f46858ce2199c0558491094a128c00b90a91186208c73887da833b18ec34294071ca218ec342940725f2067421a88e917fa4d446048b7116222b3c5a6919717711a1651d89631f3a39cc741419da5f2067451a8a3b1ae6264c52089631f3a2fdc5fd8bfd0d0a2c6e3578688833b501c47493f7263d02ae33386710cea18ec713819d0156231458d88c7262e42a438683010da621a46be4e5191d22fba6bec8c70db2049c7ce8a051a2e258c0bf8fa71fea3fbc84786af15f6301c9298be88da735f494640ab833a389c33386710cea18ec0bf80610da6049c43492f91f8e39445768ba1270a2aac5948b5f01562e62728cfc725f20ccc7e48b670d5e39427e4cc531f8f4be45ce8be906661e0c7e340ab815628d27e3d49f180d38e63578be88bcb17945af839d172538b65bc8b851e022d726bcc6af1af137ee19c8ccc9aff2fb45b79123176d1f6e47494068da71b4c3ed4d798a121f546bc47db8ce22fbc0ce877d118a231c40086d926dd02ae3578d171ae61efc19f80ab08561f6c45346d3833a389c338817f10ce1b4c60f8c0718a62fb236bc0d516d51b4e0ce86750ce2389c97c8d7f0dae) (q (ReplayFast.packedGroup 6 0x334e4e990a899574b1441186832381313658a8ad3189931e660588e517b130e661c8c1c98a7302c4718c04833f067c6024c458fba4ea2398c79f0e622202593ce3f17f917961a285e516f60e4c5ae488991a62d6402588eb16891b3e5a6860991ce233c5ac804b16891706959900b1c7647b22cac3ab072a0eb45928b2d16420ca424b935887db22247b84353864207bcacf84e521ba4bb2099c07900ea1b5208cc9191236254c49085950b3a110430a406d80da49a405e8c2d1856046481e81ef08862f4c19c8b91047602f4615878914b2268c51a8a6706f21dc443b80e70c3a18ec601813302a5046603686a50232300c21e81338d4a069406e807b0b5e1694099950117e904ce05e8c2b172238dc32b8d8714cd046605e8c2b17221e2416980c7087901b605e9369071a2e4405e8c2b07562ea41cf8bbf076a2ddc1a98c0307622f9408c92bf0b4a16bc03686a502650d4e593917d1f0904ce05e8c2b177e2ddc1a98443083649a46168aa524c2039ca978d3509f217044534119972202f4615839f177e0eac5d483b516ee0ec45f2838d0d9e07bc08c81a501ba01ec2d785ab09c225c455281331e721d421a9c6570c822fd49618c0282332e4405e8119185501b605e8c2b172243742d9807b034a01b408cc38d07563112036c1190b6601ec0d081a5030a43743e79269017a30b46158b910f121a949b4903d25de01b4185885306420fb43048bbf04760d4c31d86410ea247fc6014353a07a21dc5338a6d1a2e35cc4bd8611114e0994108835317520f341b24609817a30ac81e86090782300c2708641091621dc5e98a671ae6229c2148c45887a2ea21f6c0bd18562e443c48b7700a6196c6da88771752299c5368d1712f632bc30784fb07da2efc1db843d84560d921f6c23b04d201245fa8c450abd04662d9807b03420614629806da1ba02f46158c2d0d4a2e443c492690f9e31e481e84e308d223945ac8b1d0d9e32ac5bb865b1b6a21dc5d48a6714da29947028d171ae625ec6578c65177e18444538c9f047601b419c837b0ede1dc421e80ed023240842e283ec99571f3cacf83cd0782424c5d44c79817a30ac5c8838d0762139c5f24c53817a21449774c4182fe4da259fc65b16ed2c4e4379368958b02f45c883ab185524965df839f17211cbe0bd8caa8b8714a42df85c30d0d1c7e19f8cf08ba725c48bc42db85b6068c03d414990421f1c14f933881cb2f5c0a48e8281a334dc6048bb9229e2ff205ecb910efe21a45d4821f01ca02f460c8b5915b62c740088c0f20222b744338c2d24de45345bb83a90ba619548508337066a27e44fe8a010a16140c652892d12023a040688922879f219c6168c0317ea306459f89f704be004439740e5817a219c63c8c1917ea19445c88d2d290221a4a768ba8817b219c61680e50022303c3578869017a2fd45c8878b124902f64348ba90022219c93483cf01ca2e44a4080bd043e3fc451385350ac70f24140453599da2efa1e7c3cf01ca2fd43938b910cce19d46018b770022303c1b48867185a1abc290878b00922d6458e908f13ee345c668824d0a690f3e79d80e510d202f441b86ed01ca375a154c1e71ee503961b480e50f3a0aa4433939a85530d14072879d184e19c44338c2d0e3e0aa43ee8ca5078629fc0089269181e1abc453841b0852314c03081ed1b6e2df497942a9977e309c5c88c2d2966158a072c67101ca0f3c66c896f05522ea22e0c517209e29f2154cb7700a62efc5c882a907d2219c2b18e590a2e3aba2b1cc2d068a49c2154cf3b112e0aa4062926a855301845df8b91055246b4a5987cf184e27048ff920e85532efc1c8823b068a441c0308c41134636c4562423190ce49a20a4c6ef17b10516208849f093a005a09dc6710aca04ec2b140e5818a012c75f40c58f3a17fc0628b13018a35e4338879d1102039473181491cb204ee279851281cb0314338879d110235e41e48cd30bfe219c0258d4b09e6004472c926919f604ec0a486350ea2170404d899f25c103163ce85ff0ce222046bc90a702921d4c6be92010ea2176409d81450792334c433804b002249a49288cfb0daa01d40cd92fb046242bc2e0852d0e16031400b8af72946039415445c18db21c9404b89b525c23dac40085c09afb01e42d992fa8b8337342e08e6a9af317fc3ce867100a639642b284f31bc6144a689c01124d133b61988cf0996303bc0758c4c9917309c60c88e71e752cae32c8b2a98a7139c270832d05f201e403a86d50e9a1d4c8ff81d10be61c9258dcbf9176a2e7c58d8b6c9883300ca3c8bbe965703547a04acf965645bc0938acf16572b844008c2710ce3094595917111792cae5708c2710d220044338c25174634dc5dc8393117a012c609817f181234dc5a5925700c12c6e1c98331231506f607781bc959f2b3c8b74afb80964d2a567c04b11ce2c0a4ffcc251006307a4f6d16f184d003e333800f2345278e4f184550d3a1a842ea801693c705ec65849cd8e0e005a4a5c789123b1efc70c4911892e0f040f7935909c20b5c8aa48bd8dda50ba3edc6db0dca3712376c89724d6012c9a446798dda1bc449745d38d6e347a2acc52117a913065cf88f1172d12ae4888f3e86131c243188309250d1026432892d2025012e43484ab081205fc4338369024e012c85488c11052209417d830125f2) (ReplayFast.packedGroup 6 0x288a4edc005164a35e451144ab80860ee45a28005164a125c4b88b5911aa2d342fb84ab0e0e177459e8d990c962ce2255c63b14d2288a021c595120e12ac5ac83b9168a299c4ed80431652122c59883ed16aa001459283bf11aa2d3419489df0fe636846988f1a93bf0014592889904de2ce24edca6f1b3e010c59485951532001459280a1014635e4590890381aa04b2372c3bf1d9602ca255c3b9168a00148198b248773165432989070ca6165405080a314ca29bc12f8d9f0772039c0958b2102122cf48cd88d71bd50ee60028b25077e235c6a68b588087001459283b90086240c56e426d8db61b946f5404395ba12ac136826f16721994021810d13be21ee383906c84df165405080a70a121e4c43d887684db377c59084ab0b2a0284051804301ce04ac6cf8a6f10ee39943c68b3516922d32021cb210956001459283b90b2a028405189070ef6299c5368a6f1b5232bc6cf812d018e276c1b2886b042234ac5aa88e1046609b41378b4d0bfe010a4edcc8b169a2d244ed4ddf967212ac2ca878720ca2294536890693bf00144ef8b24895712ac511c65b1641277e00b92cf094e25c44ef8b58895712ac3208b3c8957001459283b90956194c5a245959bbe2cd42ca8a229bbf16545a28ddf11da2d326efc595168a001459283291bbe2ca41d6839516422cb446b8b59193a125c8ab88c516b635048594ddf8b2a2b765a2886b11c62d522cac38d000a2c942ca8b2d072a0e841cd8b2916422cd40f78add065214ac39892bf08b22d546af88cd16b1357e2fe89d3093642a400b874f0b66542a56ecb4d11c239622cac38d0b2a2c841d683b316522cd45a48b4d000a2c9454c8b59092e2b746758f34969344ac4358e268b2b0e344818b29074e2cd40f78005164a2bbc5a683290a56567c2ca897116b217dc4668b551a621fcc8a191410e9d240e7328b3503de240c5a68aef91aa446c5ac49039cca2cd40028b25129e44ac22c8e268d9f1b646e840058d9e2d4448183ab165200144358e08920700143678b511206382254cc8d51699277e46c8b34920738e43678b51068a00143c4825715de087c4bc897b1b5236c453688d911ae1d8443b8b35168a182c31d865b0c820d6c5908b3d0662400459640058d9e2d443c4825716b200145a68903166a0ec44ef8b2915de087c4bc897b1b5236c453688f1199e2a6443b8b4516722cc432d864121d6471c7558b21167a357c6ef4a2391e22d124efc6cf16a2240c4edce651669240e4818b550d9e2d4471f8b591bd6276c5a286a70d9e2d443298789014a028405180a710ee29b4537897b144609a439a823b0db2327459649db92062d540028b4d16b21b3c5a8878904ae028443591cd16522cb47b08aef04760cc410f897913be12d46d88ede92071b3c5a8878913b62ca41d5890310ee2d247428b209207276c59486cf16a2238c5a288e5166a00145a68b590f1229b44bd890322562cb2742c6cf16a2276c59483ab11c62d144728b3516b21e2474283c1165a08ec481897912ee0fb46688c6516622a742488d59167a187630e87709d0b18ec3678b5111c62d144728b3503de00145a68b5904ae274c8548dd114d22ce402b85f70c96055c6ef81071679276e3678b5111c62d144728b35000a2d345ac8789014a02848958b2d073e08ec134897b14da21dc5a48b21079a276a5a4c65b16a1276e3678b5116b200145a688e5166a238c5a2912b165a0e7c3c480a504760284134897b14da21dc0f789d32152374432b8b38800b1b3c5a889db10d63a145ac86cf16a21e2412b8b29075623bc59a800515de2d244bd8a1d14da533c59e4e858d9e2d444768b4498c3028405186a70caa3a12367c6cf1683219c5aa46cf8d9e095c05080a311122cd41b488690022087c3bf8b410d5e3a3459c914d16420ea406a8aef18c225e431d8db121ea31c41e18b2c9d1b1dfc10f82570a7214245548ccf1d46015c5908a2f0ca20f6c6948b450c2a031c8974903814a02841c88e8c8a8b2cf42a285211206275a739c6a5116100167dd8005121539ae3ca88769ccb239472cc86b16a939467838b7c9c7f0eac71cc86b165138a605280a308d6131a713cb591c1323345aa4c8b91de2cd456ec45913b723845aa45c5985a4ec43b64529a03a08dc3b885c50a5120ee0f3874524191cc61e6959e8a6b194c60c43cf864601ea05ec535017a0f3c70688670ce21cc4935453597ea0f3c3be883b1806199c3988c2713b6219c1b48c2d1a261f747478b2b144e2ddc140853493b72fd405e83d307ba2ea45bb8f4316551cc639880bc907700446078bf50efa52041e780bd0c7e148456e88671f461e7c4348c2d1a262ddc02a8ba90d5e20ec84f89f913ee084466889db05112b765fa8011181e309c79d86af0fba480a41dc0bd07ba0f1c5bb8e97177d0f3e64583cf017a418456e43cf95ba0f3c4338d13185a19dc5bb866b0c7630644348ba918b227dc694825f017a0f646018011247e303c29a8bd322ee466a1e7c83b0cde0f3a41dc86700aa2b7405e926f045f0f64194879f107621a41468209045d378e33194c51c89375e38580169b8b203c3da4d87829e054c3398056853f0a7c00b4d7f8bee3c5442f8f1721ba47026bec34507560f541ca8bb5175a14aca384d7986524d6269ad00b0f8d28763848a1d23c24c6a696c6af1811))))) (q (q (q (ReplayFast.packedGroup 6 0x19044b18620831b004458a817f119a2c720a4cb0910ce234458c405f807600f43bb8149162a1dc451d896300be2c443ce826d15f9017e0a48b1500be2c240258b1d119e063202fc837007a00ec3bb87711476258c0a48b15007218a436d805f160909b630c863f1c0505e60bc8b1115d21cdc3ee818d90ce2c620bcc7770f3a1e7c57e91a915d10526320877724fd046619d9336812b19045d84063819a008e57988951819006e320865717cd002615682a502f205bc2be807a80071fa4433886b174a002403188b110fa1a94615800300ee01e401185a50d9616bc06892650f8a1f2ca4e8c151002207c80586df00360ab4abe841302b605e434484f90a5a284c28b8bff1862130c8dd401b979e0abc199801b19e60464a3f40038fd2219c4358ba50012018c45880950f8a1f2c8058149190609b439782d1000649d468541498fd2219c4358ba50012018c04a87c5201620043e5887d185622c4068926502920c9c91182d11076139c2718899153612541f241498d4a376c03d8c1503361b7c08c8bbb066233cc234848108262f3a08cca631e562f3c5b9833305dd025643387e910d62e94004806310fa30ac45886a50ace0464068925124ca02546ed807b182a066c36f8687142625944ad923f0662436c5e740958fd2219c4358ba50012018c4588327244620ec2ff885d09c6402c23481d1012a125454d943082331fa4433886b174a002403188b119061b24822814904da1a4419380171a0a1cbc68580028013219c5f887e9023222c40c680090d8e320c36191de831b219c3f48bf1023221f4458886b174a49940c6833106662eec5e792f323de122c0cd8edb0dca2df48ba426d90ce00247f38c82831b1a945f8877d0a1233c4a088a270c763edc31f86510ec22ffc60a821f144a1b2c3668f8317190466433850910d62e942248d31179e09b419980d1112a063408c832919e22e345138a38831b219c2248bcf1a6209b4068889510d62e9419985090bfa30548b3865128210466002886708922f3c698826d01a222543f4886b174a0ccc2c7841b0efa14243d68ad3162a063442e8c2b10022b446788865146a289c4b389b90eda1dbc3b0851b03f608847ba829b1ffe1002031cd310fd2219c2fd8063171a1e84838406390ce34c40c68c2b08922f3c13680d1112a0ccc10f877f023233c4031418d8fd221f208cc21f0a72219c6988449179e0ccc2c7841b0f5a223c08c8bff19e226541ab818d143509b63638c6c831b34c42fd886708922f3c199841b0fd2404c1ae8b73018e19b49088f92823300144338bcf111e1dfc10f833315a620dc44b861912b6000c6788ad1136203445138995140a28d437781190ebe3f6c809835d047256047c7860b019e0af431183ff036e345208cc00504761bbc446877f06620e4410f8fc112ba29646788d2912c625944bc89a3132a2b9c25e8265169e0d5c1ad804d05860634306811882831e848b440d190ce302a053c8cf01a1028e7628c0081431d1c11740818096225c86388c7118622f403ec4a510461c6202ec6bb1ecd0166078837b037638ca021c005004a405c027400580862d445a0804316a2001459288890c122cd45a68059168a23445ac8deb10d2228c3548b29167a4d4c1368b2d243a42dc4e7405980862d440028b2511122cd43048b4d20c2012c706866716b22ce490a8b3c80871dec02c807d169a235447788ed16b22cd45a2804309224c92021c08100ba2ce403e8b4d11da2d144778b3511c22d5446a8b5900b200145928b310086028459083d703de028c27081010be63642050c07d169a23845aa80a11c71028e0bf90ff0d9a3e0a050c5950142028c32d84aa808701f45a688d51bd622540218b2d0672017459c88ed168a23bc59a88e116aa165443585f90d962ca487f8b21014b196c06a91488103017459c807d169a23b45a288ef166a23845aa8043165a165420d8d3108b217e43658b2921fe2c8432d8ce7011d01f60408b3511e22d144e2807c810301640028b25065202045ac8deb02fe02945a288e316aa488c435805d0d4e2ca459c8db50f422c846349132814b02045ac8059014a0c0c8c840a5800a2c940408b5915ba2ce402c82330a56356482f854481032a6403e407f860a050202cc05900fb2ce402ec65704dd016e0f2875280b3010c59680a5010201fc03e805d00b2029c02d8a9916b237ac4818b45138a2d3447088ef0f022d5459a90bd10022bbc71d83010be222443e8884114a2256c19c911f16612bbe5ac90bd10024acc0218b2d014a020403f807d00ba0164053805b2152005c8638827166217c44df83390fa221044ad8a50938b2a645ac8043165a16540028b25010201fc03e805d00b2016c32f8b3115ba2cd473288e516522d5420e923b1c5217c48ad89c495bb1e842ff8ea92152366444c83291046005c0f38a9521ba1d3a481ca991bd616540028b2511e223b44718b35169a2d5443589df12062ca24efc32913bd2a660028b2511ae236446688d5168a2cd45aa8b4d0043008444c4a238fe634c24efc3d720d50246048807a93b70f5c82a404393b6010c59a88d911de2d648e68b4c93b72d1402188f11669240e6308b20895721dc5378d9f12050ee68ab8d411939010e0028b25077e0ee45a280430956276c5a689df167a193c59081ef15dd277e0028b252522) (ReplayFast.packedGroup 6 0x14bc01e431583d201ec1e68d4106321c4a097c365025e18d217ac29b0cda0f3417a852f0aa2055c0ac810701be005c03d831909cd0bd6435829b0cda0f344379369268618c44e98d4085e721ac4378c4085b301ec06f843c857f03740c58152853721ac036426d82fe0f342218d6509220bcc78384df03c60c9c0c0933b01ba10f2134c2f51c9101b6036817f04d20a6c1e682bf05b207bc13682f300c64514a5b42f388864c3a16cc0410a7215cc16c818d0f2a22740028037031a1e545368caf047603843b888010a4a0bcc9228b4b18750b664378c3100820b6215fc269008221bc53382bf18620b6643b8789031b06345c742bf879a0104134806d14ce09b415790d511c20af63208bfc855f21bc43b8dbb1cd62e2a0c6c8e3170d01b6036811590de4daa036c86b10de4bbc15e886b031a17e415790ff0b4a16cc33981ef26461d4403c806d10ae156c4cf8725239e3ccc00f926080db0abc1e682bd10d606342fc90ff03de19cc3a886a500f249a414d826900821ddc16c80c702a6039c0e7811500da0b2419c90a31ef50abe1e682af10d606342fc81ef0ce61d4487f85b30d4a09a4020844309c2123c00b85dd10ae1ddc15f80c705b30b4c60188cd1801063633992bf057a07bc02083cd276e17fc84b818d0daa037c15f42bd90de0af46e8886b25dd0afe1b2815312264cc420b42bd879a21bc3808705002e0abc435939c855f19cc0f785ff06a6425a14dc3cd10d62ef414d851084d309a41cf82af10d61442157c269073e21ac5de83cd053509b60f7826c853707bc46688e1177e2ee4136ccd31ba109a6020910084cf139c16c832c831b19cc0f7909714d20d4c270808521524ed40e8872482f31f3c2b387c8829307bc1e6874d055e43fc38385f9002e4afc88241218e121d32042c5ff14d20d4c041c7071bad017e0f790b8807b4b1400b4039a256244201bc03900be2c0401b8011160a1df43bf8afd15d236b4776866b15923b4c1e9886706d22bc425d8d0d16320cc484a403b918a230c9cf8d40806f00e402f8b01007600dcaad8a35147a36a40908083007a2ba40bc9039265a0ea457c8f4b15c900f6041955b147a26ac51d8355146a36a401c805f160200dc01e80851da62bf4284854310ce18ec58c88811d1e1e7c5884085871a0f1c686408386d200e658a805f160200ec01e8149163a063441b829b15ca0d6c25982bd06062bc40418ae907ae00e44d38caf0ef61dc201ccaf100be2c0401d80391a1a0de4576833904da2bd2041c085007600dc04180390f12556c51e8121135609a413382bf062a262c4d7837b06f20ce424443038782125c7c242bd80be2c0415e8ae9073e0eac578890f15d90af61c6805f16020af4586817f160a22441818af1072a2bb4136804110d62bd457e8b19044e1dec80c430382120c0c64e435b95f22c542558af905362b9458a818d00be2c040a48b1d007600e401e8709237a197c5788af508d624dc4d38caf06f90a6e58a818d02922c741ad8af911e22c2432f854515ea2bc4235829a8a8b2c540a48b1d239a063214dcb1506b62be414d84ab91e22c2214dc039162a052458e818d053600ec1bd89a7195e017c580803d0e120df646188010ee90d6e02f8b0102922c740c6835b06fa455c6a0437d8292231c58e435d8e364fb21adc18d00be2c040a48b1d2576005215ec81d05790a6e08b83a1075a0ecc1da8af115da2be4574826fa256115a0c6c149163a017c5808b11031a2b944778af904de1e0402f8b01007200f42348497002a124457891e115ea0e845868339250906360a48b1d1622017c580818d15fa19b414d43039cae350214dc05f160223b44778b0915f21c246ac88c303de267c00a418d96221e040a48b1d00be2c044768b09237a2bc414d818d0cae21da14dc38d16221e0402f8b0102922c7401d803d072a0e6c5768af904da2bd419c829b1cda1dcc5868801057b478400a88c485372c440a48b1d00be2c0401d8039147a26ac1be846904df23b46ac8b0884db110c86393091a810526136829b15e2052457283a1007600f43bd8771147a26ac15e414984de0a6c578877b007600e40a489a7247a2bd415e838d072a0e6c1cf8aed15f22ba422189dc857b00e401d88cd153a2c644358aec85370af402f8b01053609bc168c70725d50af6137805f16020a6c3348317002e235446c8b1115f225c41909358855f1c2c99f429b95ca0a6c57483b50cb61e2401d803d055e21da14dcae505362bb401d803d11aa233446b88d916222c645848af900422bf43c392ff055f0af4536429b919a21ac58c418d94da0526657955a80bf06345828039007a05241578629140a345c02f8b1d00962c2414d877d0efe2bf4574886710d23bb458c8aed18b22b920a4c1490535017e14d805f02931dec58a405f829200f401d818d160a00e43778629141232bc3ba829b00be1864400880916221df43bf8afd15d219c42ff8fa3159222044db885e85370634582803b007200f414d8b15055e42ac31442bd995e1dc2157c6ef0db602f40258b088537190493f418d82fe2c740088b15031a09be46b8b08831b004458a877b031a18ec93f418d80222c5401d8039007a1dec0c68afd0c9642b20c6c011162a05fc58e818d04db2354588418d80222c540c68b190ef61b0c01d803d0bfe1d243b886d91476)) (q (ReplayFast.packedGroup 6 0x303405e9089163230340078b85135e551c5138cd1017a346c7038bb304660f0c95149af801e1f563bf8b8484f7303413d80bc829726bc05e400f90ce052c2b0804b017a30344678c090faa2fdc007906121111f560a58561009602f460687d517d2383484447d58296158402580bd242a303232ac86b1819052e588865516d63bb45f485090faa30143288867181a0f741a28a1b017a2c345ec819f0f3e059411783290296183c27284e713f6124420d846514fa008c45387cf1e6d2c363ea8b131809286e3ea8c05135f219c50d47d590ce19545b58fa30fa9195632a83688fab012c93346558faa196432a8be9180a012c7068867135e02f23eac345022e219c6068b210faa106c2148061161a012c706874724cd2c361ec8b0d0922138476b84129143123c80547d590ce303459083d901aa0d14450839317662c743ea8a7d13f6423c69e8bf71b5a2fa258ec86725f249a4011804b1696431c85f922121651f5625987d49143219c6068b2101aa2c7453e8fc309660d1443183310fab229c3ea87dd181237cc450904a96432f6446980bd009623ac6024b1d93f61842584c4f716112c6643780d086930184755834911852c5625088c50bba03d483181cf039632fa589c86711d63032326c8c50c9a1f12588c86917392c368258c0c961314c48b9492f8136025c05f480791222b4c5d2923f1272259452286870d560df434487b702ce201c49744c582fe302c5e788950932125c7aa8a511862289c4fb8fd711f109162ca84c5048918964318cd104be1892582c39d193d2c06894801695fb1fcc4584afb852a0a4c4974af996d61b6c5b64af583820e1212ac099012e14cc00f825495e307449184aa582162a92577c9130f992b7e56f857095db2fa436d8bea95d3107c2004ae595f649aa56fc9b30bf52b5649e85429387129c4e14ab984662d4a2dfc5bf1b79024e5678092955f43a422a4aad983a2e841ca8bb68127024c60e49c5870e0e1411989c493ab0ab4107416193aa27440be821900ce05843144a9d81c61a8254cc4971191294604f8cf0949330545ff94bf0db605fc6054a398d5624ba514cf61171a4aac5dd4a2594ca097c5368caf0c4b414c31248d191a202f250dc8d11819273e3048594939736745f449c588d225b24d7c9af17b126de30284aa935f234c60649978a12333c3ae82c7121d262e2be84aa92db52343b741199716233c5c74037806e0462002c005189919e601b80050cf124de01b8005196124c60028037155d24be0028037249124ae01b8005126113b601b800509d9022601b80050111107e002841e90f3001443c491f806e001448f4927800a00dc74f4381800a00dc1c043e1800a00dc1f04431806e001421845a9806e00142d44923806e00144cb4213800a00dc1094921806e001485d4703800a00dc381425b800a096a01fc037000a00fa487c00512d91bf601b80050df9242600280371db11d9e01b80050ecd24160028f109207001468a423f800a08fa480c0051f1d086e002821a91fb00dc8ae4147806e051a0d6c005006e06b235fc0050d7d23e600280371b9d232e01b80051491165e00280370b2d227601b80051ee9222601b8005221521f600280371e910b06002803705811f6e01b80051edd00ce01b80050065027601b800501391dd601b800515711cbe002803715a91c860028037155901ce002803700e51c4e00280372105118600284608dcb00dc0028ffe861b001401b830c8a0300dc0028500801b00dc0064691806e2412314c03711f9182e00280371f01182601b89008c0b00dc47c45fb806e00146254595806e0014497457d800a00dc4954551800a24222a2c005124d019e00280668a87001449144bb800a2482255c0051b7d122601b8f6c87a700147c3437d806e00146b74363800a32e21adc005189d0bd65ed87db17ad0bce7d1914d01890afe0f2867502ae220442481cf0ea10a6e8e88cc50ec108ae88083b52a6e2d920a4c673145104fe44d8f9c826b20748f28a5b1aa104c65da8bad11d6219c5de412f979e2f845c68ead1775027e04f8bce822b1e842ad403d879a0a6c01e808510d621bc08a817f25dd045614d803d10de0452042c1ef0cda021484b411590d607bc3368041079a0524099808525de0cb467485f9257d008e011924a807b00f495f829b10d60bcc33683cd10de0d8c0a9835b022a056409784cd002e4c0c9b441158cda17ec0978017022a0c8409a86350c6615447538720825f21bc8ec9368822b21bc00b89d326d100f6179886b053619b41e6886f022a0d9401e852f025e04fc098863306b608ac38e93688457005c4e98720825f21bc9a1812f0c66055c0f18721002e0c84389412f90de041c3178017258a4da201ec3cd022a0d9401e829b10d619b4020886f025e18c431a813104560afc2708253041e0bfc6a09368845714342ae85a109f1045601e8079008208ac1058209022a21ac14d8b1305ea35021adc86f26850bd643789cb2685054e0f1810702a5045614d886b0cda21bc08a86311dd614bc00b92c5268500f614d803d022a0f3417a8d4109320d6c0f4807b0632137a1adcd4109320f34270431595be08aa17ac66d00820f343188eeb185e18cc2978017258a126428986050aca04d426e83192222232a01ec29b0cda010443782f503c6045418a86310f4e) (q (ReplayFast.packedGroup 6 0xbba019c12724de049c01980a1002219ac6128d1324d62b2443494e9171e1e44a378ba700d62ef41e1854d16ea03541d480a3146a20f43b682330a2e0e0c927870712e1028e0938c2d1b622b441af8bd108362c42035c23b0d0a0cc452c883c806700440938c2d184a028457280331c1a49b2019cae5024e30b40518071180230946898b8f10d21e445d3883916ea190c06a83a929d201ac5de83c3138a039c8d28a051b52345c6d88e87006501ae1d480f1066201aa41cc12715ca30b4051883911060f6c6128791024e30b468994e912da49bc23481ef161a4134272488390722b941ed812710d22e9c6128791185a028c68994e91a6625b451a846914b20e0c437c331177920e61198ae507b6049c4348ba7171e30b40518d1329d208ec5de8383254611a46fa80608583142c8124281950e264c54489fb0d6218440c38688814321a416080a107920a0402b946f107219bc0848f850bc63e241c39363246120e60088bf3024e30b460080a321962fcc31f82c101420f24093801100e2331461686751a5e289c4378a2e85030b0405083c9024e00440388bf3185a1df441c94e924de285433a8281180120e6050801105822fcc0938fa3182e15846e9890d22fe3002050c127058233145f98d13185a2b5c5ba80550cb221a45d3929b1552035430989f713fa28046688ca5122a20e4697877d01560cd419b821104420d2c1a38bd1110608cc69987710ede309428d881b014218a42d48be3131a075c23d8313098d220e1e3828925461e7c572424984922752437c25f1a5246947d88612858321bc1608bf3024e19d43378c0126ba004486542c1977a33140938d13185a220c5c78d4904760e4489882c091072fcc441863f1802194460b812710de30b45de8d1307ba3e8c61294e906d20cc44ad8a59151228d49358a6b03de145c64886310db21c1c45f801708d2524a441c86f177a220c5c78369024e00440388c2d198a2fcc6898ad7066220e452c846319e228d42b086ad144e3e8c6978c2504420864535851b06f1220e0938c2d177a33146898257047621a45d3935f072244c2437ccc5177a2dd45f986591a9203541988839824e344c82347eb8afa17a2035d4e900d51e162ec838703a2364203ec04b162a01f2252c097094a113a3b4c9810bf5187e0cc8b7c86f3033c06b89b680fb231c03e88c28103225c36c818d06f20bd445e921f11d6250c0408061084630440bf8869234656fc1138f2e86f306341bc80111eb90de636c8379164e115e46388c3104600521bcc6d9118e063436c808100c2125c6f483390932126c00b84691fa205fc00786db1822225c01190e519e2281451a89f706f22bb422b914d23464d1c4348cb70c21115e6098785170e3bb44348b1a86f33f4460885211cee3b0c6608d36831b225c36c8a491e0a220c9b693691866238c0bf8c0520ee0de457c86d9193a14440bf8c05258a30cc0c68457072a0e7c5cf910100da0ca45f584a30a42005c41188c9092230ec19c827b0b733c9451a91f088af1b64962818d193a14440bf8c050de22b1c43b8a6d195e16e4a1384571822289419e833b0c3b40ec23045b98922376419c8c3a8947126c5ad418d8f12128c0c68015002e13561948b5a89471ddc64b878919760ca40c644578db2327428892c5119220044118a59002e268c51a81e319c206341cf861e86f3238c83e889706f2144454c90c7100230ec22b8b9f07da0eb4533890688af045c22b8b53031a08cc3c483b51b150de608b83a106f20ce41988c3b173e359424884431dae23244a78801031a03863c480e110ed0de607883a114b23c944d18a670ed20de21a4cfdf10723752185c9e917d50afe5ea88d917e909ee83e8a5884cb18741bc42319ea609e405f81c502ad067e6058bd911b24734607414b8f422a12068c4a324d1003e00788671819003e00780710096067a007c071009630144338c0d22be21a45ce8867181a01c441b84b301a22dac0a58bf7001e301c6f98dcb103a018446283ed08d2358a007c869173a003c5c280d116d60ea410f8867181a01c44d79547144e28c4668892d19ae01841a48b4b162a200472e8bb28297228c03840d180e2228c8a68be900e2142402588670ac2003c5c28869173a087c4d78c0529b62fda038c9af017a21bc0688c0d21120da4132806110de09ec0688c0d08520ccc0078b85043e30240a58c05046202f43f58bb3078601c49c48be884f720dc13d4265817a2c6460690891632499c13284472552052c602841b10d22e7450d80bd001e2e1418585b909aa0afc75e87eb0642093c9518bb28fd70e4446f42bf801e01c402b8be9170a402c15f8aa916d516e63f585fd135e003c5c28b9d043e2174430900b0f3a079c73f84e507b6297a185d2a90fd6123c24684cb20160aa2132c869173a003c5c28b1317660c2c3e7826508d216e2132c0bd16323034844827b0296301450d830b1b4607b4132430b817a2c64606908914362c74185848d1de12c7605e8b19181a42240a58c0504f6286c805848f03ce099613284e2861709ec05e8b19181a42240a58c05055209961858869173a003c5c28b1317660e4419889af043e08c411d826514b225e2154c85d0bee17f4154801696272c6460680bd21122c461e18db709163944979427b963209ea586c1ef23a9286e1b48b19180e) (ReplayFast.packedGroup 6 0xd2c12e8bb117362f5c1988cf1229a27dc7528be684bb0d2c109808d02ca0204117817f001e221c03e86b706d2243431e83911dda45345bf8bad156e09721c8cbaf15762f541bf8b810f3e0ca425184571e2e1c621bfc63d04bb0e4412e421386d20dfc9a38165010208bc0bf800f110e01f435b80d5214227dc5008cd104be26244a8868911d63a0c10985e51e023f8c0308b4b218e200485981ab077a2b9c1b985151fba2dec1e4c52507a61dfc3b743bd9a122ec2109c22f02fe003c1bf807d214227dc12f808102ca1adc44388eb1d060f6444b821305de30f474e832908ae2d2c2488ef521650dfe0b28081045e05fc007888700fa225c5b08b5f06620dfc2a687a314b2281447388eb187a3a0c19483d91976115c00a8ef5017d0dfe5b48165268e0204117817f001e221c03e86b716c22a8c5af8b5d0bca097619887591f72087c52c893910ca33c4a08852712f2281451a8ca5125a27dc28586e7269a2934390416587920ef40b2838d045e0dfc12e8ecf0c7605fc03e8897096a20e44759292879308bc1bf8ecf02fe003c443807d0d6e0f24250806110d20da4a39833312b629f4453855718890f26117837f0a7909760b2822f079219dc2b7825d083610cc5ea849709c204e46b5443390d210cc5cc425d80fa239c0b286770ade2aec1bf8be7022e18ec040822f02fe003c443807d0d6e225c046883900c2180450286210a4a190c53e8a771406256c4c4871f1fd20ccc355814704b9190e453822711d620748b88bd48c0335cc2ab456f86fe08bc03e86b71d4a27ec53e88e7011a20e4030902b0aaf05fc0078887114e1f3c113854f92862074326416582ca225c117837f1d9e22f229ec8c7244245aa0b2c37f045e059424b83c326a631ac0878b07118d0596117883900c221a41bf817f001e221c44b836902ca1e74440838d07920f1c9a38e2d23864a4a0b2c22f00c20ccc0bf800f110e01f435b8e4b1df63a940b291f4896b225c45e437f896a08bc0bf800f110e01f435b889706d20dfc3358efb13ee33c419980610c8620e49a5437f845e14f4a45837f045e14f4086871b1a82270c1c190691e110dfe117853d112e0f0c1bf88c71a8203d49a5453d8c661c6c38e89c3251912d611783c90cde04247c48f85070e1c6c999434b91d601f2131cb9901aa2d9a0c3c0b5030e05aa117c8d100f908061ce821f25b104c667a8ae680fb01f460987dd026241dc44b80111a7e468c3bc8201176a08bc4348b9f1f82084c5c38eed15922db48478d4e845f01f43764201a34621a403e8c130fba04c483b8b9f045e098c53e88e9114e2f6c214820084c72e7c51587371b5a2e1a117c07d182641dc44b8bf90426423c5b68c6b15c9084e3ee89f713fa27ec6788ca514fa35c41a588a68403190c030407d826201f4335907706d2084c5b68201176a0cc495e8cf1086626545ed8c711592328a100c13100fa08bc3ce866b112e0804440422f8cd6476407a8e9a84271e743358369229a2f6c1098bb507922202109c43320ee45640b28b8680fb04c43ce9077010200448d18213183221a41b4807d0cee4534776888117b62e1c1e4843322b22ed203ecbf916da321c8478bb51a5201f491f8060842700448d1886906d2084c0408bf920ee2db49a38c87211e2ed44fb825f19e2188cadf88d301ce18045ed42138262225c10941318022098c098856f18ae08bc5f590772346155c3378f2720c20da45da8b870d0a0cc4944821f096a118c29e93b884c7098c098854f17d515be131813117d6304c4678c190a9f40dc2a7426384c6155e5f5854f8022468c3c84263982208bc098866f0a9e21a48308b9f170e015c1318bb51146507405e454fa3e63044098907718262b3c6fb8a27194a28fc53f8cc9051e524460c817f10d2468c5cf88a70852155c2488060845f0da4098822f16da03541a2854f026241dc9ad817f001e468c8b289f7140227ec4c4892d14fa15bc0308b4b0c8612448638bb50db2023c6438689083635040ad83010829190e5a583c31ffa4a8c6db85dd23d115be609907708521f74453422f80aa2db45f5822f25ad04c644b8bdb10d22e7c3218c130ade2db42a78cb7243e0e94219817f001e468c7808fc300c20cc40988839962a3ff22b7c869173e190c60993650ade05fc8d1879117d515be33781650ade09440308e3507da268a3c8cbf901022432321c8e917b515362a78b6716da119e353846283b7216c5c04127911e0d041fa8629117e1bd42fd40a3947e33c43da87b7067e02862b68569052626da038c6290dca22fa019c867006501ae304898280670284019879d00d60bcc2ff867116ea21a41b480d500e241844b783f7171e51bc5de851719a901c6035803301420da443486710f3a22041798b750bfe049c0088d13185a2f8c06283c7177a119c19892bd1352296420e89a317a2316c07381bf0c66326436c801715ee33cc0ed93b080d73524035827d180200440938c171ba6158405080331a2630b41a28071171e51bc3bf89f90a06028c109d14d27cd028e60b8ad716ea4abc06a82ef13ee0dcc668825f0a4e3954109407180d630040088561182e049c03880a11a2630b490f8eed16ea4abc71782ef13ee2ef4199825f17a2360c073901e80d70da4050866b0022158460b812700661e74689921f1e9622045ba83c310de)))) (q (q (ReplayFast.packedGroup 6 0x290c30582010d121a1c1be8341067e059c2b5856d113a00143ec88130f6d0da69b68be1083a0d364358ba485ff23cc25f846d0fd61cd2179c89108020ffc305816302ce05a41498295052e1b74395850084d7229c98c817f1e3d09765c2817f1721034644b92691e62207406840c9875a035472f80c906be0cd430284390955094e2fb85fd2b624afc4a781c303da364429b425196d60eb436b85ff17d217f412492f10d4a4bfc5338be91a2e34f2124c6570f9e1e4c8cc8876804b0094014826a824319a40f78120848f07bc1dd844309161382109c4990936005c26590dd2a15083e44c852b0cf908062b486ad0d0d076e1eb8f18838b0edc2fe85f712e23602046cae1011a08040ed81ef00fa450c2a4838d038908064338fe5116634c4365804a811b0804458808d1a61080657088671fca368422e81db00fa21ac2a4922707560712046cae110ce3f9445988d71a4207bc046905a83b7219c7f288b30095071657088671fca200445981ef011a03ec7a28e3714ce29946d48c65038a416c97887cf1ba907160f78ae1101e1b2c6ed91431a620c9c1e683c109c6489c5db846911fd03ee2ff8fcd212d02365708801011a376c3a09056811b18ec57088671fca200404687f30bfa22c47bf90c510ba11243bb9227065254d42a483ab01cb21dc053cad114cd023631d8ae110ce3f9469892f10f9e1dec435922700fa13d42a4407d86525682025c8d71a41004644b807d009602f468980a711a603ec113808d17aa14240728b7f10d203143cb8b97145e32946948a7f00224ca483d8615069a229a072c07d009602f446980a7011a2f5407d920b044e225c0088fa326520714796408d81f6089c03e804b017a233c053808d01ca004443487471a5a53d20cbc4812315039604680fb044e01f402580bd119e029c44b8d1310d2065c008800f0d5e0394575408d80220da403e80a701f6089c02580bd119e225c434866703b60f643a38881011a2dc45f787771655076e434804b1a26065c072c0e503b60cc48f38333042601820edccf1144e27dc39b81da82672e8406a8b6e824718244f240fb90d203ec03e804b017a234c46780a7112e344c0cb8d11040219d41b480e517aa2dfc90a821f17ae333c5138cf10662158c56c40e58cea004402b83db225e07bc0ab8133039e048c07289cc84030da403e804b017a029c07d88970022003c35788d31a26083c5b38bd517020ea410f8201045f34e472f420180220802107c0110a12083c5b28b5d043e3fc45138cf104030ccc100420f8a12004406a8aa90cb202ac5bf941104030184198825123cd065e5d1808d081d03ee434807d009602f446980a7112e344c008800f0d5e03ec1e383dd07b22eb45cb8bd5038a2d1a07dc86900fa012c05e88d3014e225c07d87470f3e2f5444092150cce3cf207dc011001e1abc434807d009602f446780a7112e344c5d1920b011a2dc45f780d5242a1964284877d0156118c796920913f2018419887cf0cce3244108819701f609246db870702162c2431841c596ca19645ea418b80f232a2099c1590e9a1d4409981a52a7504ee0f2810502ad048e33a8cd903de0f6c0ab812302764d8c0e784e510aa29a209dc3db03de2c0450841238cea07bc1ed8157225e02642fb8a1114d21d4c2ea85d908fe069427c80ad2a5d046600b85f70e0e50ca072c1ef02120c84acf84e514e6068c12982ff041e00740c540c58a121e5c3ae40a780fa19c402580bd014e018408c82f30f3a22041b483ed140a04ec06283c70246004446980e4824701f408c813b0022048c007413b8f3a17fc1798e0d241e08bc02987070e1604ec7d74119814e018403e88970096344c05e88690dda383412383330852233c08c808d08122dc2053c07d009602f444b801104020714434825d048e029c70682510425091e0258246865f087c638425d912e01f40258201038a482c05e41c5802219c417985ff10d208bc0e287490ea207c4099954d0342070c8a941c58ce20bcc3ce888104ba21a4008804b0e4a26d40e2832f19f6398a12ec5ff013207c478b8d531ea508be3ce85ff241e0fdc2ec8a9284030044007807d0ce2080417985ff0f3a21ec0918ac9241e014c38590a7027704ec00b85b11381048e03e804b045e19c43ce8881071a0da4179889710d21abc29c8d13017a1c9c062825711a62eb455b8b650662035495e8cf114b210e421d89f7132a25244d18615288a452c28587750976010c074896103be048a117c6710f3a22046d683c30189080603e804b017a0804706920a840301f402580bd241601f41b48011112e012c68980bd045e0804128c3c309162c441c28383088e2df4a518aa1049d08be03e83690022225c0258d13017a0804109c3c309162c441c28383088a111c5be841905fa39d2100c197119e0cc40468b711716087c69c8c7082cb058c06c8691127d01f6434825106d20594117817f001e01f410088870d6e239c5dc8bef06620972100c2010426094444b866b15922b921c8c9890d1108061b4825102ca01f435b88e7177202345c5820116e109461b4821302ca08bc128839085e33aac95d8d4105e109461288e9c872308bc0bf800f110e01f435b895b14fa09440308429114e1f3c113834b903a00ea12ec65108c5084e03e88e704260594117817f001e221c03e86b7011a) (ReplayFast.packedGroup 6 0x39ac3ca821f1c2d126e1288c09001e302c0688b9d083611246988bc70d9617f43f9885710ba1ddc19484d9170a1d4c1d5821f0c7653ca236c46d1a621b2c2fe87f30e9e136442e446d82be10cc6d088531de510ce2fe8f7f25e22154a27415f9f9a22c46dc8da0812336a4485400985560a9400480170af2057c04843cf9a623a4c26f81ed079d094e46a8c0e8493003c60580d1173a0924219839507560eb46068bb3170a2dac24b8971181e094c236446f8d9a376c365845b1f05094e19485f710ba288c03e4249801e302c85e8c0f093642f4607825308d2003c605824904a2302442e885f1f9a1fa46d08777180e24d40f68db90ea61b6431d887714ca341c9ff4251a17a11bc6074249a17a303c234800f1816133c4b88bb3049234c42fe846c849311bc60480d1173a0cc40078c0b0bfe2fa412486571efe1ddc43b8a6518ca327c5c2807d04a1134e2468f8a899f003c60585f708d9094e85e8c0f04a6003c60584bf10aa214c7bf849a84a7094c25f84cba17a303a25fc46f1811094e26984cb05f20ca45c282532152303c0078c0b01a22e7410f8795119a30347e688b10ea61f3c31d8e171cd5126e4668c0c84a70ca45c284d3099e003c60580d1173a1d443a79237181a094c1e3c8cd181d094e2348a9909222ecc5e38e9d2275034625f8c09001e302c32a88cd181e44ac5d9843b01a2200441288232152005400b81e712fa2e143c48e5d195e29b443b863b0ea217f442692bf1529034625f8c09001e302c32a88cd181e44ac5d9843b0a02126c24c84eb2152034427a89ab14e2094c19484d3170a1d443c4911684a7003c6058655119a303c25f8c09225610ec12983c710ed034625f8c09001e302c32a88cd181e140424d84eb22562ecc11d8b850652094c42e87cf097e30240078c0b0caa2334607912b176608ec5c28add17d212445e3833901a241ea29bc64b0a42289443b4501897e30240078c0b0caa2334607912b087623246a88e310db20c845fb82530a6e2dac327887714ca097c2804537879a07bc4e9450197ee2ecc0078c0b1e522daa27ac46909223d6c5e344eb8bee17f400b92bf258a126419094ba89b70ca41e584de898b1f8c25d42538eee12fc604800f1816217c77b8ecd257e2fa4398879b00aa094c5c244bf801e302c470865488df003c46a8c0a88db235460444458bf243fa21dc42908660e340078c0b11c2233463c8c09181e44ac5d983a1073e2dac5c281ef0a560ca44a784399abe4afa219cb9d0852003c60583ad16d60e545d983ab170a0e9c5ec81ef001e302c46692792186303a214c00f18a510961788c0e881311d42fd43f7a58600f21eed34525a90f6e4638cc113850bfe2508823216609e40e582fe87b3136426d836481a3034457943c7801e302c32b865b17d200f45b542038556005a01fc25f0b8e33443c385210ee233c410182451c8a337401f43c380220ef61a68bba86d31e1c07f434d91ca2eb21a5c011177608f64708bbc806700442888bba80230044019417982fe302c08f8491179e2254a2d8c15047a30748f0882702f24d0c43582b922ce30c461a88c3247e193469487cf149a13120bcc11f047a3074001817f18523d5c605811f28b608f460e91e1092e29244138491179e027c5dd846902ba2254432895d12b6259c4b28a7d07fe1a1c453828f02f105767ab8c0b17fe292444a8c1515a610b4214842b14b225745028d2912ca1924343868902d230c40ae860f01b2164c56a423d823e516c1a58837257605fc6058bff023e125c5248491179e225404f8bbb28b616dc2348c1515a6459c6188a5910ca25744ad8c8d282228144b2860b09d6188c37382010d560df407b834d127624fc2be86050aa208f41628932869b047c24b8bbb17fe30c40bf8c0b1492124404f8bcf112a2964502862301ee30544ae89650d5634a40ae846915a6459c4ad860b1bce22cc259834d01b22a4421488f4869b30c48b38c0b17fe292444a8c1515a629644ae895b1bce281469489650c16188c0ae82010d5603dc2a8842501b10d2e0bf8c0b023e124424b8c15268621ac15c916718461f445e78895013e294461a8a2713ee41e40be875f035a201c395861085e73e648c9411fa74a05fc7bc936d182a459c17982f1149230c408f84a1069a21ac0bf8c0b183a2eec5f08ba515820cc41a5434d85e20da21a5cbff11e62b4c44887bf10fa256c6468a1f097e11cc23a8a130a42149c39a857d040217a208fc2f31ef24e941788c3114920fa40bf916726da305446288c7103a208c85982790356072c6ca811f05ff48a47e9838a823f2e94462881d183a05fc605889117fe2f845dd8ac106620d344ad8c8d096e11cc50985271f8617ec344811f030d0bce9d28f7926da0bfc4ba83bd05e61fa41a542f3a74a0bfc4ba8be1179e2e9420e8bbb08d6027c0bf8c0b112a459c60a8ad3183a2944432895b13ee259c17943bd82fe302c5e78895013e29245ff8be1177611ac60a8ad3158221f21b4c7e90a9d0d369478bbb15a6231c9818d4110fa2ffa17fd3a51ef203d417f92bb1d350bfe5e78369274a05fc60588951862459c5ff8a491ef24db45f08c15121a0d3450986870ace0bfc60e87e9103a1f1217fc89514261a1c51083bd040211bc2b582fe869b4e940bf8c0b112a4db44ad833306990ef644a8ad31426)) (q (ReplayFast.packedGroup 6 0x2ef41ae92bb13850d76718835d0b27209400b457980a21e840bf85ff0ce642a43a887490aca06842d786d48adf1b4c5de403f9802193c5f9950d0f0e21dc5368a65195e097c1b4824d237200fa2b1c65b0c1e184406989208aaf00445698bcf183a05a40b184288a9f00445f08b652572193c48340a98672428c054454d957a22c22a4c7590d4e135452c895d10fa504407c836d146a2594285817318ea2b7c343453d892e14ee29e88c70a020e0c1828d408a03230c7848d4089eb05fc00742d58f6e2bec3da42cf82ce100a105c20b059d050e0a182d489d71da414c44d5a812188a267cb9f170e2fac5548b6c89970ccc0b3895b28d111be2b384fb0b6901860308bce817b02f461544298ada15a44db4425a8ca1f2c3e3900d0bae05121f0c3a721f90f1e19282e0862314bc00b4091866e1822007c00f1816024460283c70622003c6058091180a10a4606842507c2115e2248491218e231485981cb193510960078c0b01223014476800f1816115c5ce8bc7066602446028653062210946078bf708de12cc5618df3072a1d9c96484c988fa090c63344bfa3c238ec599446f8f5a003c6058457173a2f1c1998091180a194c8fd8a6711ae23b418892c9120e303c6048bb307560eb424b8b8516d613548d84429812210a222bc091001e314c32a431186220244602800f1816235c2378c0f1a82115a237c091180a003c60588d711da303c8ab8c08884b003c605809111ae30121f0c8d7181d0f1e4788bd886230244602800f181623b460440c983324cea048c00f181602445ec88ef019106de74a8dda833f06dc0dd90508193003c0488c090192067c5d9425394b6231a07fc5ff0cca07c2064c0c901fe2e72064c00f181602445ec83671812032447288d9181a303c32f923b137e094412986410cb6195c5fb8b6b17d20bee6ac836124362a6a129c00f2592302a128c3311bb103462be91a10b2d03260488bd9001e302c068825117ee02445ec800f1816094c5d9839b01922fa43258daf14ca097c0078c0b04a22fdc0648be90c961b644e540c984a62ecc0078c0b01222f641cd80c9215217fc9318b8504760bec5328c651d62197c5e342fb801e302c85480c90bfe498c5c2878901222f641298bb307360944a678bf681ff003c04880fe84a70324048800f033d09460488bd9001e302c38480d08493187c20c40c9801e302c04880c917b103fe4358c791819034646c8c0e819323bc6044091801e302c0648c0904a603fc36c80c918120924400800f181603445ce872711821c248548bf705c60c044148c070f0209440488b6b0c9e21dc5338a6d14ca36a4873852705f610448ad8bc685f7003c60584b311c2303422492b712160c42048c24901fe42a44148c07019230240078c0b0f020bec460880101a22e740f7935909ca2ecc1eb8b851cba024451a4251849203fc85482fb118203445ce800f18160e341d6825109c903fe07f8c0f0492446493d83c7049203fc60780c91812446493d8c0701a22e7464e8bb30662200425987271faa1f44198800f18161e040b9876d1cba24e452285bf06231f443c08ca514a629140be8ded1b7a44d42c989eb13c2263c4f78311108214ec2f343c7a18e26fa07fc4bf01930924064838f01fe30321c7c845108e1fcc6d08d310d9a07b4271874f060e07442ee801681ff09240648847001e302c4668c0f104a208c85480171956437454a40c9801e302c07f8be911322e143c480c90d4a03445ce83e1071e30340078c0b01fe2fa42ff867314f20f1a1f0c00f181636d45b540c9801e302c0688b9d01fe2fa444c8b85075617fc87f8b6b08de032432d8876819311bc07f8be90bfe43fc1c78c0d11322e140688b9d14ce0fb45e383e116d603445ce86d701910f861c78c0d001e109460540c9801e302c32d8a6f1b3e299412f8a6d195e299c6d880d1173a0eac124880115862fdc9b982d3133a1aec35e80eb07c20322237c0ff17d222643ea438f801e302c0688b9d01fe2fa444c8b85075617fc1c788b121fe106c2248b6b178e0ccc32d9013087736c45338e6a871f003c60580d1173a03fc5f48899170a0eac2ff82490d4a376c22d832710c21ddc1c788770cb619045b58bf703de374421d84e2871f03445ce800f181609244008a6d195e36d472e8b6b071e2eca07fc0d1173a003c605879301fe3034267846f170a087c6678cbd1c6d11be07f8c0d099e003c60580d1173a11bc458841b08922f1c26483330a562dac97f8a671b621b5c1ac44c981fe303423788b108924bc41948249060e13ac265849b0992357c0e884b088df03445ce800f18161a942378b6b0a1226b2265c0ff181a133c26684cb116113ae07f8c0d099e09244b885dd099622c4266849a899f03445ce800f18160e541d583ad17662e145b58d7903de11bc4b891410935132e0078c0b0f261a9432b8e4089373c0c97840ff801e302c3c980fe88770c1c04144339ef6452c074835a81ff10ec124800f181603fc43b88cd0c96303c5fb870910464c4a07fc2491002003c60580d1173a299c53683ed195e2f1c07f8bf7084b23342124249849230340078c0b119a132a128c1ef16d509261248251181211b424d84cf08661cfc42984e2899f126c1288c090492003c60580d1173a3f3445887cf1b4207b427084e30ea60e34194863b170a) (q (ReplayFast.packedGroup 6 0x44081472180221f82061c01101851c6e0088ed08e3300447db46ed80223c8a1f1c01107c51b9e0088ab08daf00446bb46bb80221e3a35bc0111ef11aae00888328d230044abd46858022516a33fc0111f4119f6008942e8cf700449d2467780223c7233ac01125dd19c600893c88cdf00449b4466b8022503a333c01118a91966008934e8cab0044a1b464d802250c2324c0112951190e0088ff28c3f0044782460b80224962300c01124b517a6008902287cf00441f345e780222e322f2c0111829171e0088ad28b7f00445f045b9802219ea2cbc01118390f9600883e48ae700445dd456f8022308a2a7c01110d915060088c288a2300445f8447d80222ffa227c01118611056008867e878700445d243bd80222dca13dc0110f49099600887a6831b00443d5415d802230d209ac4fb252900ee00881350076018c259936c825f0d6c239837a824b15c434640bb8c4602ec7ee895d12ca1a22036c011025d018e008803b003204d440e817f00c62f8461491711ebe01b43e78dcb00222eec7ab809f179e294453b815d114d01b603680110076018c6e58be080db004401d806317c23d7c40e9171003204d404f895d12ca082c2b387c480771fa409a881d118600ec3264063802204d49b68dcb0022006409a881d02fe003c13291711ebe30cc0318c17176a2fe45e4877b067209ec1b88a0514ce2fac0c68f2925922db40368b9e80c7099409a8c3b026a3d7c40e917102fe003c092942708d215cc36d8062824b3d7c09a8c33103a45c400c86d90ae6144447180630672049456b847d24e62dd43b3950d007a2e9a031cc33003215cc28888e30672049456b927316ea21f4a86803d00c5099609a836e83bb140c2158922826b004440e813525b617041e18019077a197c6a881dd17c22f045d68bd706721dec52c8371134628d45338bd50bfe498c2a98b7f120e08ec13241dd903a04d42e083c3077a197c6a88019082a113c5e88bbd08d60e6c0ee8d270bfe498c5c7444f91ca1056008881d026a17041e183bd0cbe354400c8bbb179e11ac0ee8541025d0f0e2e0865f24750ef600884690b82207496d8135089e401c91d801903ba17fc1e18bbb013e2ffc5f08bcf14b204bc4d18ce3077a2dca1e1c5c1089e401c91d83c30b362f421e1c81d0b82113c803923b25b64ac440e81350b8211a422790072476077496d85ff0032105419c83c314b2268c533854f0ce615842a98c9f16fd15863d08aca87870ce42ff801907362394693918b171e2dd41dec7a100a219cc8bd41dda5b61eb40ee43718ade4b9215bc16309550776008817f001e0dc408b80190e4e0ef41e1856115a6027c5ff8bf117c22f3c614877d084641640548a5919e2256c121824101f203dc4e38a271362433c1ff840102c6165c4af84ab03ba0adc263459792fe18140fe91a68ac30f0c00c877b0ac22f045ea8bd706724b922b0c77b0032158429b88e517e515864728c00877b00442b083bd1779158600c85610ef60e6c5e08bd517ae0ce42b7c5210c9629642dc45618022310c0bf800f00322b4c04f8bff17e22f845e78c290a421df4211839714b233c44ad8a35144e26c43b890cf080209040b1899686e30dc41ccc01125722eec1cc8be086e300641b883c387862ef21b8c0111fb20dc45328c77013e2ffc8c58b7286e30044632825f19e229446a28e3d06720dc44578bc2895f00445dd8bff19262f3a227c81d25f910561a68bbc881b299c153c50f14b109260088bff24062fc2105c01102fe003c524801918523d5c34341cf802230a436c8d411866188c60040238022008c83f84a1039e0e2c17e8ee50416197c124824e84170044011907f0942073c1c58ee505fa0ac41058efd082a399a011c4a1039e0e2c011820d05fa1034227402380220a9c0e78023082b407ca174023854e128420c81cf071605fc52780232992128494642a7839e0a9c178865f09420e2c20a824f060a24bc9664415894210640bf802303963ff2153c0110cbe092680f936c839f12840bf81cf049210420e7c1cf094205fc15383011cf50a9e22782b100ea2df20e7c4a102fe105415381ce882b4cd401141cfa1823ff40e78d41216639ea064c17f001e00642b0868880471044064841880330064952817f26e10066008801924d2008c40e927b082a004400c926900462074a174415a5664d0a1b7c01126d9018e1ca8ba6804700640318023118a49a2174cd5102a300449a1402380220064011942324d1018e00c802324d2004492f8dcb26d900660bf8b0b003205ec0a880e3055a018c3e687f905d21f042c284d32a1212ba031c01102fe2c2c031801882a305fc585801902f60544008817f26d24bbc63e900b06dd0546008817f161600640bb869302a2368c977401982fe2c2c20a856f12e6161c00c456f802205fc20a85872a2a1a8220ac01102fe2c2c20a8417054a54544f14415802205fc585841524b200440bf92a90afe4da466586c115391056008817f161610542c287c30832134c92c44158d4600440bf8b0b082a1fbca8a8a9c882b0a9420b82df0f950066ace85dd054a500c16f841521da0c1c00c406382f6402c977403f911a1a3a018c01126da00440bf800f18520d9c41b8b7517c60ecc393865f00c600fc2ff85970ade498c41180308b2f12a486b435d977a0d742548d5886bb) (ReplayFast.packedGroup 6 0x27c92141f99116205440b87af0d1605e60b3815582c6262a036c88b0f620b3c44440138b2e13d444887b90bca1f3c009844f0dda194407a8f5f05e214440aa88c3118a350417c88590f4201b20aad2bb104a35040aa40138bca13d4353859711221aac3dc87d90fae171c0bc8801104a208c009801708fa1c7407a8f5f05e2231c2b985bf00c2027c2348a59282221944ad8463146a1d54281896714261db476e85c3113a2ba44e8417982f21b64461417982f211f47af811e82f3179427a86a711221f643eb85c70f9e186446288c3233a24bc00b85cf10ae1ddc43583c3121a14443d085e706fe05e42b9885b09420182009c5e509ea1a9c31e859711221ee43ec87d70c321da42e38801104a208c00b81ab03f2281451a80130c4202ec67783c90bcd07e627a85971122171c68b899314b2216c308860f0d12018405b84ed02b607e425240138f72179427a86a70c7a165c44886ab0fb218643b480130eaa183ca0889f713121a1c34483630e22047a1b1c061067e155a009c4f50bca18f430c8769140a1884292862301ce33bc51a88231002171c3b7823306c615cc4e18013023d05e627a86190ed22814310852519de22442f286a7017628d42e38179100242cc3b781ab07a505e60bc88c490b722444c9884d0ada1a1a42ac5250a0623ea426c99314b21a2419f889c8fa7032c01547b98b2e1f442b7468d8b2e1f4c2b743fb9482264c43187b907f61a3207ac3db01ea3502423c81119bd211652b852b0ef1210633483088ee71de424c831d0ee51fe640090bc8ee70e348788a568bd3125c6d54397987e15cc1cb85e68af30234679413b86663ba2082c7c7002d001e5cb80630f1e3d8c1d68b65000e1e7c5eb400780c61e3c7b18b97075a2d94082838d000e2f54339813b0af2182a003c0630f1e04148e68006895b06e42ac400780c62e5c1d68b65020a1e3c7b182530c961e1c5f280071df21fe4504400780c61e3c61b8b970bd20eb40828f6316ca094c3058be50c961e1c41b8727071a1b043fc8a091b3a22bc7fb86d9037222dc073800705c6102c0f2874f0bc24cbc4aa8fde88171b0400b85f70e9e07ac6d088b10d3a0e1420584ac800f034448189d7000e334412287728ff32f946528caf265e333c45b88b5068e32322acc771049a0914003890284a7145c55987170ab22f5a082cb97075a2d943c780630e7e04143878253149e4ad23b3c08325d51c9670e8c8e8e2b0cc43b3400b8efe002a187c3b719d5075e290830e837b075c0de420191220802388cf5f0ff11a0634087248dab1a0436a46d18d021b42350c6812675060634081808b131a042c4400f8d42003a34cc699001d1a7634e800e81c7038c00746c98d92003a34ac695001d05c60b8800e8d271a4c007417782ee003a0bdc17b001d1b1e363800e8e0b1c5400747018e0a003a37fc701001d1b1637f800e8d871b1400746c18d86003a2c3c6c1001d16162c2800e8aff1c4400745778aee003a294c587001d10662bf800e87a3124480f838b22c210621b8c83702b9086e3be8370804b009410d42d591220b52005c00b0a51040e1e88102907b24247e140e1873e03821efc65507bd20e624b91b0837b1bc40de483391263252418c3c11d6d20a60d3918e904f223c493481d9cf215021bcc387162d009e01383788f371e6c6f143bb874e35f20a4c1490ab50006000893682970eec0a5402b80562482014c029121d18b6339862c900f124c87147f98cbe115a1eec65f07b91fbe3318e448fd70edca9e47a9a1ba1ea23f0c30510611f764488e0e8fab0f2c62447cd8d4e3a92330c6610a811f1e332887a80130ab400442bf857e144204ac0950ae51f0e3bd80bc8e431c8433e47c19f8a15ba3d5ce1b08f9162e2c585be8f4f35b403047a59b4a01823d1d0d50a811a6e61d80608beb4fcc2cb44c1aa561442253d3f101790f569e28596871352bc05e43879e8e02f217acd470b8d08c688085e68387070c7f5417f87aa179a082cbdf0f022e5c1d68b6500c63d8c3c7838d10ea5094971934502fe003c8de86d317ba4b544df83f317ae20041998ee313e232b449c895d0a2e2f545138caf12c601443398c7504660414253929f07121b6473e410597be005c2f992e90ab9018e26083a717b61e3c0828bd50cba19ec35b80f502fe003c03183db1a822f7436c8bd7112214841188c8d21660ccc73d8bc083ef1a6c00741059ec604143d086b6820b04147b184c1074e0eb45b280510f1e19ec35b887302fe003c031882307b617d45ee8e7b0bb2215c2af889117821f3c27d833320f104167b1878f020a092c26082311c15041626083a7075a2d941c6878f1ec60e1c35b8b0f00a20a2410881f71866039c08291dd0bea0bd45028da90ef61d7c33d87cf1046215a17ac2f50c462f5a351c6a3001d08c63c783a7075a2d940828099071a19ec4e18384827708c433d87a1161e014409d85ff1e26005c2ed85d910ae23743a487e91aa908c63d08b0f00a248e40fb823107b51e7e9758083049609aa2bcc7a1161e15e23cec6390b9a342c299426b82120f141c34011802209aa3cbc0111fc905e60088178823f004408f42f380220bca107c011041d1e460088aac8f1f00445604779802228a23b4c01114911d660088a50813f004404f4005802200123a3c01118711cfe00893bc8207)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c3e7820f0bee0d8c33b874f0d5637440e184d91a62371c23694750bae16d21b1c01305f348d4355420f841e0f0c22c86aa841f083c03084490d55083e0458971046a004c2cb87cf0666456c4ca86ab083634c42fe86cb0e9e1d240f7820f077a404c2f342358026022c2cb85c70f9e1aac8e687d70fb202f4445886b0786124c20d844900c20ccc91f886512b625944b3823505f2005c7959221077a0e3406a813a85f3222c36c85b70dfe0d8c20083f905f1124e4588ddb0e761ce47e683270bba25c4271423590d60f0c249832126b20ef406a841b089234c403085fd046a53e409d44c7a6de11f21f1c5f70bba215a189c5f71b710b9e2bb8698846b0c84182885c82230c84180885c817305ec380869c811f17dc37f874e8117023c04580b900261f3c35586c11495023e2cb808b09ea02f4445857300261f3c2df867f02220f0c3c783310d561b043e887d70fb222c420d808f1a723eaa047c3310e4e171c25d8961131a256c52c8cf11392268c4ca8375011e0dda088c08b09ea21ac30540b585c60a62045c7b90dd216fc05c82270a82165c448857300261c9c2e388370cbe21ac05e867f07861e3c3eb87d90662296467889a3138e26540458c5b1f5612ec4b0898d016a106c047c08f02220b9a05ac65f0cfe15cc43583c30b7e22441988a591346316c4ae896519e22654513878f017a0fa42e387cf11621a946ed8313046a179c05a8885042229842888ccf159a1ddc42c40b58b8e15cc2df83c30f1e22441988a59134633c44ca895d12ca08d42f387d70fb23eac255894112a6022c11989f707c6144436b86490c1e185408b863f019e02d437a80fc846b1f5c3ec83311f5612ac4a98891043e08d469d934d0d150c4e166831b20190b9e8ac84c705ce0c4a374c0b9044e15042cb88910ae6004c3e7844910d622c43dc83c30d4a376c365871106620c9c05e8cf113ee265437481ef077a035494e8c708dd30cc452c89a32082138c7b98017055211a466194fb100233cc20386ef08f91a2e21484408a4711a429540b981721aaa27bd2bf0bfa50ca1c9c3930779101e31886390cd2039c1de839306ed066627b900e83131b1434c869d033247ac6d99136817302e400987b9013e01844df85730b2e1f3c203818909ea1b0405e88b1083621944b383ff1cd21ec40ad8cf30db21a720c4c189080f11a424091c70179062643289670fb21f5c44b883709661c9c2e38523080e0ffc0c484bb151e23da291c865135624e46578897106e12cc39387cf0f62148c05e886b1ebe0f0c23e932f1e1a14441de85ff0ce629e2291c7b119e61bd437982950afa2a3447b440193622a2420040b980c216fc34583c3083a1e3c2b9809f137e165c29187d70fb202e4349c3c30276018205cc0610786107423585c701ae12ac4ad8953136202a405c866a8a4701842df868b078610743c7857308d6027c4df85970b8e1efc3ac84cb0276256c82c8a35132a035c4d8824304822cec1ff82c70f621f5c3ab802709561db4291857c8d1721ac355440188020ffc0b381630f620a5425588bf0de615f22e7cfb50d3915fe2908f248a03327424b85010fc24c1a298c7690a2211f47be93dc89d7086434e439186021042176c2ed09d50c36364853085ff0f6c17f8e7a840f1014030419b872227da009c5e50b2e1f3c3558013017a222c1038061061a047c435844914960f0c35283310ae6298c245815b0336104423b83c1077a3b5c7c884e313ee0b344c4807b0d8e1b7c344447789161044951930909be3b9423b45318d8e01ea06ec1810d42037228ac63b1f12113a252c86b0892292c88e84130d921b1c530817b0d2601ec80d94ef064e005c07184df09c614c40f981370c71128619484d70e450c3600980bd0f2e1aac10380610b2e222c3dc85e50b8e1f3c52c8cf1146a27dc18686d90ed21bac374811f0e5621ac39484a1282218441e1848b0eaa140c067857306b61dba250c597017a1e5c0b5888b0bca21ac2248a4b223a0f0c20986a50d921b1c53082ef02f601ec80d83bd064e0a848c3872318ba038c617818c861b05ac44585e519e611a408f886b0892292c1e184130d4a1b2436382ef00f60ef419384df18ba0f042f381b3a83a15ca0b5c88b0bca1b7c3538cf312b611a408f8a130892451c34440b59116256c5098a890d0e1a243d780b502d606cc45f423781aa0e9472f875b0c25081e2cb80130d561f643eb8405040e21ac1e185e5017a165c2e38797046e26c452188bb0dd21bac36f86d911161cac18682950bf612ec67889f714990c3620387bb02b6159c35142378b2e02f4445895a84331c142bf8016840f165c3558013080a02f43cb82070ae6222c92142078d56171c2cb85e50fb2004c05e87d70f7210143cb84a1111621ac1e1811f247e21948ad893919e634a44b1892d144e32bc2348219040e173c2f3877f043e3fc43b78fdb046600ac983934d07520ef210cc5e50b8e11f42278515149a0c32103c2970432081c2f3877f046e40744998a3c840f0a5c44583290b9e22fc5448a87040e264452082330f76159c25245cf877e0ca4234880d09ca01dc9488385021a07ca252c3bf080e0ffc0ad841b001e09ac55e44a191161a9c4ad8cf31426120c2428a390d0d101619983c990d60f0a1b1c40507fe058c18642f9911610143d9803e859f) (ReplayFast.packedGroup 6 0x1e3c090827391aa129a023c01d098215cc3c98a570f1e1de41c6832904e60a1c698845b0bc217f477b8d89176a2004023865d0a12151c4ec89d71b5233446678ee10edd09ce3bc878f065215cc5c98a57177a09cc5da83bb03de35fc00a88cd094d09ce5de88e30ae508260ab8fb30e9900762b98a57003a2ed410488d7094d01fe4ef87a1065201fa104c57314ae1de4028878f071a09cc19487a113be128c65d828d20d20824644916884e715cc52b801d02b309cc5da401d8ef21e3c2b98159071a0a7400e85f9079e08f4709415994ae0a7400e87790f1e19cc1c6828b02b2129a145ca570f1e1dcc8548a6882b319cc0f784e5064642940a1cddb0ea50076339838d0ef201443c781ef02b231ec0e6918105420a2c2ae801d0e0e020c6c8831d2646050a145c7790f1e0e342fc85f3002e0c746c8814385160a0c16d8142803b19cc028874b0aba069400e8d4a85431de40288673071a1e3c0f78c7b039a4604297862f002e364418e928305150a7652b87790f1e21146e8871715e2277a143c32920e209fe3f98da11a62076a13ac177001d09ce15c88ed166d08d61a283ab02fd083e26984128027004c3dc42058c1227ca0f0c6b102c6066c307414d875e0ea42df90c5078504e64e18d5881b3145c28f8631012f1994288408b918e1b4c41189c280db4bac18b92df0e99004e03680450116004c3e786ab239a22c405e8797012e026c06c86ff0bba1c1c1f181a308fa1ddc50a851081b317dc04d8099239a02f43a7874925be04e40a682d10ce6102c23e85110efa285204bc6ab10d61f3c00980450d5601b445880970116473441a80d9034717fc42e885705ae1e8419540d98116004c35591cd012e20d400b80bd0f2e1f3c0368597116201142df85110dae1df410780d9034617f475d8857093e09fc13a838283470b5c20d92a700f60a1c15081e103460ef41388273216903663e78013008a1aac03688b10a221df41e1808b239a025c41a80bd0f2e165c445841b0b7e21742fe92a700c20a1c19983bd0ece0a7204bc08b00261aac8e680bd0f2e1f3c03688b1008a165c09b86d7041e21ac18f824b0f9e04dc2888205012e473405e888b1162106c2df83c3046a0a8495384530d2217f413b80d907061b641e2936f210218ac23e42a18786222c0308333050e0ef4135829d93e211f2143c3c301aa0e94349423584961444102841b10c221642fe8307254e01841998d1908fa4a441de80551b260a1c4cd821123a5083e2df85e7031a062c953845f00c241741e141378bfe4bb4107888510ba0c1409b420f8bfe4bb418f82f7026f17fc435838b07060f9c09b90fa840b1dfc3be85e70a220c7c44241c7838e0e2a06cc74f0e924b7c0a6922e80db1f3c009808b00da0a742cb831b041e02f436080450b7e1a946ed86cb0f2e08d4377847d01b20a84030888b0a2221ac16883c3077a1c6410242a18a221b2c6ed85f70d4a4a9c435847f05a20f0c3be83bd0e322aa475085e704220c941e3885d0542175c2ed863909f2042a11ac2b5111617dc2db85c70f9e08d41008061254e21ac1e187d7066e0cd415b88bf08d211e423d8413000a0bb40ad856d0f76291c34442b7856a171c5448a8713f6264c15b8687059a15b4214885d004e0a042ed8615086218ec27d86d7022a179a100c88b08e222fc54389930402216a18dc597041e02f43cb8013053a1b046ed82b5111601b435280450b7e1f3c36c94fb059a0b5c3eb82b7150e22fc23484710822018215bc5c71326216c344806102b6105a14ec20f0539060e37792e681b302640df810901fd01b600980d90e721b6435280450b7e165c2e387cf00da1b143848083112202f414e8ddb056a0c6c42e8801046a1f5c0c1429d808a182a0c1c18300c211c442d9240841f022c8e6801283f31c7c0a341bd80f201d436a40d9841e01b623e86a5008a16fc04580130b2e171c35591cd0d82376c3eb87d9017a2244377823503060184238885b06660d0419f8a87117e1ec440b881503f2284c50b89fb12ce0364201806d056d0366210841f0a8600ac2fd893d0c2a06f406c41838b2e22443ec87d7008a16fc04585c70d221144435908b08220f0c0ad82a1053a0cdc19a8689002e284c0c181c713f626642748385004e0e3494e8380846b22444ad8a130d121a1c0ad87af19e611a4238908b00c1083e022808b00261f3c35591cd017a1b043cb85971122376c1078317239e1d04332885710ba0c940c6420fa5d61a942df801701fe144438c877d08c63a8410881ff041e1b5c730420f8a221df46ed831b05c6473405e86cb0d820d9c3b6876f1372145c318874125da21744308301031a0b8412b92cf08364a9c12283c300c211ec2654045841e1f3c02288b10d55011610782350026022c2cb86ab0d82376c3668891064e0fe40f381ef0e861d141de815f0802137c1c683bf076e179c1e180d5043e34ec199806114c644743508181053a093ca6180448803079c8e68801017a11a424584d1198601848da8891066633cc377863108f90fe600986ab1bb60c9c04586a5041e08d42cb84e31c0a139c245897107860f0403085f7077a1d4406a863b22b6361217cc5870d8601ea107c01305f2083c11a80130f9e1aac22484591a62126c4df8061078617f40f78749077a18ec33280d506c702ac288420f846a)) (q (ReplayFast.packedGroup 6 0x225426a416ba0920ba20b0c66d00a244e4143407980f21b1c03b82a10f1e1de408080db02860c242f2856f003a0f0c19885c702c205ac0308895032612fc1b8847d0ed2113c26a8fb906d6149c2a441938f1e1de408080db02860c24333416b8f1e1de408080db02860c2494c866682c30a8436386a50b1e01dc2f2801d07860cc406d878f0f22004c401889112b633c45098a431b7a02b494c816b094d02b62b6889100261edc4fb85c700c20a5c149837d0aae009c370861105aa1cb4213819280f31e3c06d88b1089201e403b87790202050c02882a10ade0e340b084fb0b460dc417581b50f96498463980ad05120a0c2aa84d91e150bae150801d07860cc400989bf20f1058606d81610b6a159c150878f1162112403087790202050c184856f003a0f0c19882eb0f22004c4df8f8d1b790bae2b385e508322254353923f12ca1a1c36f8769097e02f20b0c78f0ef2040406d8143061243842f682eb03c6005ca4e82a10f1e036c3bc810102860c2429c83c302c20072175c1430bda1e3c3bc810101b60c2487082a10a720f0c00e838d05d605863c8856f002617941b888db017a13d43428161118e231430c9317017d0bae458844900f201dc02881b50f96498463980ad05d60a22184c2df246a43fc2fc8d3085d30a94a0184d30d2a356a0d3c6b90d6a10fc2a889ba82870a8417484a7034e00741e1833101b604043bc878f071a0c24698845b089201842408667246a0184447856f101214443c181430b4217bc18e847d0a423ae48b98596863b07bc030888f0cd24a1c36c8083063a1394a108578828707bc3a781430db219a445f83ef08f90c2617481a701b604043bc878f05be199a174c1a701b604043c7838d05d2124494c84491ddd0ba627a82a100c222540d3856f05d2179435385110ca200745a383c285d313d406d878f0542144400e83c3066204043bc82df0d76112491a8061024242f444a847d100227c20d3c2a10a2215bc00e83c306621e3c2a0867509ea187c1a58791034e0cac3df8a34834f0d2c3c881010f1e0a842a0861f03de19d4288856f07861de41c6806107da28d418484e109ca1194191831d00f60ba485481a70c061c342e8838086130a842a0861f0cea1e3c1a58791020214442b783930cea0a842a0861f0f1e0f0c1f68a3506961e4408081ef0a2215bc184812106490c261e183ed146a14442b7874106120c921c9c6850e1a15041e183ed146a0e06a19832486971e3c15085410c3e2d0c33a432b89223564192ce7708f90c6e76e876f0eda090c2d443058cd2047216ec2dd0f890b7ead088b10646376a16ec41900f50476041811c853b09cc5d4407f80fe0502146c6c1116109ce46b8b9e81b7007414e8101071a1e3c3bc80db003a0f0c198828d065209cc288827f00321f3c16bc77d20f10a361c687790202036c3c7832904e61b5a13fc32904fd09ce02887a11b120b741464101803a295c1c983c281b70404253827323c60a8400e83c306621f3c3c7867101b60b4636b9078859b03e407b800482031e3c08087f716860542080c78f059a13d413991e30542144400e83c306621f3c1c68ccd0b2e317c03481e9020249ec12490bd0d4e1792166c4f504e6478c1508511003a0f0c19887cf0f1e333425f859684e70a841e187cf003a1de43c7838d0a720b3427a82730bca0b443c882d70c3205740b0c56f1006224419885c70d4e1efc678895d10ca41e47718a35144e259428585030b861b9c76e875f13a20db40b090ef0c510b5e16684f505a21e4444882a1071a1e3c3bc82730bca00741e183310ade1f3c23e876912b624e46788a59144232944fb8a0505ae075422786a70c221cd41a8883f0ebd0b5e27a86a70c7a188c30880e71d8d0b46150838d0f1e1de416682730bca13d400e83c3066215bc2e382d118be01a40f484e102ba11a43428491097e16dc030847d0ed2113c44a854885a30e343c78779059a0544139c05103de19cc13981a9143a0adc3ff8208859b1de402882a10f1e0e343338673035219c415bc1ef18be01a40ed88a91aba0c740418208835307bc0d487f68247048c89a40db9116223c446859700c2317c03481e90d92036a0d4c2730ff616b40a140db82ee3fb40d480db0a52003a150c01d053b0e5415c428b820e0a1e336857a84e70c8c16f95a082b30ca48b48f150b25011e2c286ff0d3100762b9828b1c2609cc2b9828b02b21e3c14e8bbd0ae60a2c7098047003a130452b8779071a07bcad084e10646124432b8ddb0a1e0a1c5d5429d8ae60a2c709889706950a2e023857314ae1de43c7838d0652567c1458bbf0946076c26f8499002e208c01984f52b3e213c6d0885d0b561b42145c57314ae0e34023878f0ef20ca4acf823d91ae2ed2109c4190d31011e2b98b9314ae1e3c0238bb9047a2ed41dd81ef0426129c13d88cd177909ee698845d0892368491a85fd276a4bb4813849a8427295c3c781ef0ee642a400a85f704261d3a11ec01d098215cc3c7872711ae2efc27a8f5f0f5637a44214047808e007441b827a808f15cc0238e13047a15cc3c784490a1e2eac14592351e410a2e00e84c10ae6195c143c28b003a13042b98793053a1eac2b988ed050e2ed214ec01d098215cc5c983ad0ef2095c2908a5913e232347928a35101612b2145c895111e3782143c57314ae) (ReplayFast.packedGroup 6 0x46fc015435b8bf615f425d88790a1637f21a5c59d0b3e183a1a4c6ff002d0cae35f872e81c71b0417e831d0d8a1a740ac852908a20a940bd801701c61044183947a864b36a468b8a59069e333a191d32f0a420d2218ecddb0d8a0bf434e841902ee01ea18dc701002d033644780cc85bb317c16e430b94821efc6de856705fb1b14360869885d739541de42e989fa15b428c84f085c7573c060908481230cd404842e1912a059c85842db82e632cc2de42d78fbe141a168c419001e01e603c817b20150b3e5d08b9917361bbc96342ad8f264b92150cb8323924b920fac007076607d214fc3a7000d0a2e44a80cc85130d041fa87bb0ada15ac4e74287982241f47a78c12850b402c70f927d0b060a7a13dc6db0dbe300a130cd21061509563c98bf484130bf477e4201872e154c2df41bb837626820f4d1cd184104ce2398408805f2dbc09983ad005d028644887ad0026171c3da80a10f6d072644887ad0026171c49c895b19e6291450984850f6e0b54358837c836b15cc1678060836701ac0938987032b1b64aa5418188e2222c45f8201150e0a4c52087b680d7376c3fa82b5030217fc52a85e7032a081c3bf880f11161eb400985c707d221ac1e18335066e1cdc5138cd1147e08e470887b50f6e0a64277806a832b06046ed87f50bfe29542f3888b0f5a004c6788a2710d61cdc1e141818d821eb400985110302064e3be8ccc8303144440786a50f5a004c43582490786481479683310a2e1c645598572824304842888193077a1eb4009877d16560f220a6c33300c1049e288877d11161eb400982d08243064c1de84b3112e1c9c41b888b101e1eb400980210bfe179c093814d1b420e3c0f68db901f61dfc36c863b0cca11f474585270242296447b8a05146a2a3472a82390af904863d6801303260ef40a68da103da0e3c07d86650c7617fc6dc845d0042179c445880f040e410443589b5002e0f0c37f87370242289c2088a3f2499053601085e7218a22c4525814d0786106c8d78060824f064c01080530bce17fc445880f11661eb400985c70d4a1b046ed92351f9a1b3415a83270fea473c4308777032a1d0c0c0883505c60c1c18082e104221d7c5138d0719a228fc6788e11203a1ed43db87dd09de049c88e80608303222c40787ad0026171c2db85db0aba13ec6a5875d20f213a40c08a271a0e334451f82391a3640743db8573024e298c03041958bfe222c3d680130b8e138c23492ed002e267c31d866508fa04843778061117e33cc1a0833f150e0a0421483fa8327222c40781951a6201f42f381930a22017c2ff8ddb036a0c9c3fa877710c1064e44581951a6201f42f381ef101e1e2c0da88b10326214c2fb886b0ba606cc1e141b583de450c1e083cd0ae6394c1e141938e9e064c3a9419583de1fcc2fe86cb20b6126c86290ff149618ec33486d90786144403093df08f9064e36c8669098d05662c28698824311f41de85ff08d2122c248864d0ae602f4221894f01e2179c8d2839d141a26ac11d837a820317dc75e8ccb055a065422385d521221d3a00fc01f1d7a332c03b858881b7161c17c92bf064e1fb441d84e681a30a0c14287a100a901e60bb81e91d7a038a00ec7790f1e01e406d810100fe056427a8193003a056427a82a10f1e082403c401d82b213d409082a108fa01e400e83c30662036c08087790f1e0e340f7889913ba14ac288827b00320344352863f0dae5042068c2a10f1e01e41c68779020227740f7815909ea14ac13d8541078606d4954806107da28d450289d901b622642888727094e048423e8837022e007412b81c922d21ddc2908771049a0db44dc863f01a21be431341c985421e3c03c838d0ef204044ee81ef02b213d4295827b0a820f0c0da92a900c20fb454393b5003211a42538801060e22fc00b86d903921a720dac58708ca023c26941598ef21e3c03c83290542036c080838d02b2150403f81b503de27742958d311abe09ea0dac2a102421e3c03c81590a82000c3c88891003a0f0c198853082b30a841e1801d06620484443878f0ef2040406d807902a6129c44b8159113219ba0acc47d07860cc452c8a05030614420a9c329094605643d085311b1e1a1429541218f1e01e47af81210ef21e3c03c8329003a0a841e1833101b604041c684a7036a000c00c854104c22774295841b08d2054c42e85fd0bee4aa403083ed134609540f486c50a66101a12ac5110efa0f0c03084690c320cc408b825527a60f0c03083ed146a26e44d185c70cd6485c0b3828f06361f2440d85890b2a13a44a2835b01fa48f212ac16912b1054e334852b13ba0ca4805881f0fce1c2c24781530c6e50cc23282db04aa2124142426185421e3c03c81b50413000c33741e98a521f120dac1210325069613d852a83270a8403c878f0f22129c44580450a2200741e183310dae0b5a0a1c4cd276a12c4458826125d904863bc878f00f2036c03f810080f30a8408087790f1e0e340a18079032602f4090815082c3078c145412189ea01440f786731e1604841049181034a1b5438785f914d1048633981ef1e1604840d2816083270a8403c8541119e15ba03cc0db0f1e01e469888b100f21e3c3bc810101b6050c184801d05420f0c198838d0cce34c418484f50da207a40d284e11e163b9c248863b0cda039c030847d0ed2))) (q (q (ReplayFast.packedGroup 6 0x141427e810383f212aa06bc8470a420ba497387710de20f4a026c04d17ca02a439f80d70c76190432b8c0317ea04dc4df8bd310d60e24883810317510d268e18b9081af013406b89bf10d60d220c7ca7b0ef637e41b687610c26183c0c7809d08521494278436d8a0600ac304889d0d6219e434443498712441c70a40d7809a1dec610886b07122ea44838a671b52345c6fc882b01ae22443df824320de0cdc015834f0ec1035e39f886b17522b6c0548727112e049ca40860f0d7e035c3094253843e224443b858114ce0cd419b8da91a2e20ac3b082430055062643b8d9714ce1a946d8903f11610136054873f106e0624446834911b22adc5ee8bc10ef621ac5cb8007195a2b441998a2712ee26545328a3521a237e44158fad10ee384425d865b123626345b2804d04a62dfc10f902c80e31dec407888d0dde24a429385250512241c1c689c501ce469426a84c3067e0d045448070851322345338a6514822964683871f117e120c242828886930624054873f07d221ac46c8ab717ba2e5c003834905e618ec32b813717a90bce407877b111a21dc5338a6d1b52345c5208a5920de32bc415824305e60cdc703842912fe421c3dd43498ef62adc4468bd70b1624a443b852514ce36a468b8a59105637e412180910a8508963328137862e17fc3e38017093a08943a981371b4222ac76a42259bb622b411242f384860b0415fc82b0955090e35890cc83eb1a946ed910f0c1e0ad4281802683171f3c6d0875f0eba06143ba418981521cfc43586c103161b1417e869d2a964bac2b381f50e3255343a785fd046e26fc0c488b10f9e1dec43b8a67148223646e28bdc846f1b0407e95c8831721ac0c589bf11b22e5c5e080070b1606563bd90d283171cfc43580a9024e006c46c8bdd000e2f5c5ea880f0ef6544c4834169831a062a093c6c101fa22c495385fd07020e5437f8137002d03f61c086c11b4222ac0bb845506921a72054c73f057e02f433f81270ae621ac1e18331003a1fa43d685bf032a0184066841d05e6179c11b923f12b6219491680a9257a132c4b189b1151224b4121866b07fe060c571816901fa07f44c28946846f01842b9886b07860cc43f4895b13620ffc1d7828f03671c0469a419590d60f0c19887e9074e47bc446895b10ca29646788a89125a26ac50289f7193e0ddc2f380e7030611f40418db30c66144431d86690efa41ec11b83bc830722343778183117e144440085ff0f42215a093c2bf0b2e15cc05e85bf0e7e1e5c0ca8061013e049c23e83970f7e2a1c0d94127813e0184445806b0ae621fc0da8127077a1b642ff8a0e832b0afc05e888b0e7e01ac2b9867f10d60f0c198836d08fa049c0ca8cf286db0afc2b980bd10d60f0ca0e85e70662222c33f812719e61bbc1c842bf8e7e0db415f886b003a0e5c1dd8be5177e2ea419883c717a62254081d1c314b22e445338102878f21ac5d483310ef62b6c3f487ad106e225c8f78083078e039c1e48a6714ca36a46d88c65252e3eac62d84691dfe376caa588b117ea4a9c6ea858f12010f2643b83b30cb62fd418f8b76878f36cc3198bf5290219a41e2cd4316ed0eee39f836d072e223415f886b003a1fa446c8bad172e1dec198854b14b22f544d18a670bfe21dc32d8b65063e373464f8b7f0f4229549658ddb0106552a18fc6650fd247bc3e3811c82071cfc1d9890717ea18ec32d85ff0f422ddc38b80510a5a040c2b285131a960c7a1d9c6571b5d0c7e75d8afc857f0db439f886b003a0afc56d8be5177e30845d48331072e22443bd87bf19e2152c4bc8a67144e26545fa92c9252e37e47d585ff0cca1f1c32d84bb16ee246c08e804d097a2e443d080510e2e0c7c2b2852d1b8e144a15fc73f10d600741b68397111a180415c88d9175a0cc42a5880f0ef6507452c82bf16fe28d4533876d10ee145c32d871716c90e5e36086c505fa1a74aa5900505d618e43348e4686db1cfc1b6886b003a1eb441b889707663734287839715b62f946018bbf17a62ea420e87c30c82388c43b8a671b5236c441e8fab07c223e49e18900872f0ecc066839687671cfc1b6886b003a0e9c15c83b315b62f946018bbf0f861904198890714ce29b45328da91a2e36c46578c6504be4a5c1608fab19f214742de898a87672364446858b28850ebe3f486c11162173c16443a78fd21b0416895c886db0db44df839717ca300c5df8bd30c820e6c19c8e14872f236499e858b175a0ce4435877b14b2007470c436d90d60ae400e836d15b62f946018bbf18421904198877b120e299c5368a651b5236c46578c6504be4a5c6fc8fab19f240ec28e898a86db1cfc435801d05720db446c86010b162eb4a0e839707222dfa1cbc8d9111a2f5c5d686ef06622574646858112c6145c5bf87171d050e4639f87a10bfe1b041c08af7072a1bfc00b831f1b8e217c9538390872b1d243a7954f0d390e4e31d865503ca1d443a988ad13690e0636080b886db1c9c44b886b003a006c15f838115b62f94a408c03177e30845d487931b2e0cc443b8a671b5236c452c882b1bf23eac1b64381803a23649858bad172e1e4c1b8c3311bb90db644886be86d736d45bb431da52212743b342eb8d8a18c2071c31d0fe2038a140c47d0caa0baa075c47d0dde223454484c3133227ec32a83bd234a0a0406a909f01d6) (ReplayFast.packedGroup 6 0x15cc00e833101e61eb401d8e710ade0574030828b05b633c44ad846b083a289c4ca89b106b22b8c1ff8fab019e07f447c897f10f103ce003886b057206cc2b98331003a13d42df80130b2e2244079863b0f7e064c6788939134614445138995148a16f439b8fab03821f742f38fcb0c7616fc2e3886b057211f432a851d06b615bc11285ff0ac103ce00384f50366165c448801310d60ae42b98331003a16fc2e387bf19e2257449c89a313ee26544b28a450b7a090c16087dd038212ac25d87130afa04cc0d880f303720dd4347824108510706110842f167506ce003886b05720a7c0fa91cd02ba084c43b81c10365084e003886b057207d49a283dd07e60ccc4df8dd883eb001c0fa863b042600ec7e581b2842707d431d80071f9607d410989bf10d6143c31d82b9053e006c32a81b30bfe29644d182250ac219047a84225a1d6001a109c63b000e197c94081b38366162a0fac86b000e0ae414f84f503ea00ec0ae887714ce39c4287828b14b107d6435800705720a7c27a81f50cbe082628789bf1c2907d614f815d10ee299c5328da91a2e090c0f58cf11122306c4778bdc83d70574198833718a223e20f2ccc90c0e186c1be41d98e1a42a44e192ce838318ec0038d59237a04e41b084a90e3217cc71541b38c8223bc5fe40bf936a02fa0d1c0f50d6d061e6088bb51792060e19c87be824b00ec35b41039a2e183c28186111ad20b044c98a590672040c4ab89e5030e04920c0c0d30fa5001e003867a82d31fa403c81690d8e0b420b4caa1254e104c20b849f054a005c03d85850d9209d209bc05b0d3a1b2403d41278ca62ed2081d163006d03ae36486c72ac102a63298c10812314942308609052a204c4f28de480db299c52c8a6d195e2994312916d07461872035cdf9057d016e3638212809b3a5416e86c908a605dc34e8455043100963298bda800f1cfc05480070b7e02f4026886b0786009403080cd0666107402d91c310ca179c496879f1b260ef202dc86b0786018420e833308e203343f4847d12b626c45448ad123860ffc50285e7051e060c0d983ae804b1cfc00380bd009a1fa405491ef00b622c495385fd00d611f4012863f072604dc288406b91624a9c2fe822501064bac0b4874f25be070c84d81c104ee0e14138886080b71cfc02687e903b1009623e87e923de0e9c43583c30f5a16fc41b88971162106c953858f0bfa00940d18801201606ac035867300b501ae44683bd20060ef406a83a508fa1bbc44685c7066e0cd407588bf08f2118477c8373140a1ac468b8db10e060d7a012c6ef111a171c28886d7146624343be8a050d6236a4012876104422402026c007017a16fc054873f0b2e01ac036863b0f2e01340488061024e1b64377874908fa17fc97587188123001c05e879700da004c054873f02060894288871901224812081c73f0152001c05e804d00da18ec2cb806b08fa195431f85110bfe1d243a9839303d61a046d0809b0bba068c458404d8f2e165c03580130b7e040c026806080db001c05e859711161cfc03580130b7e171c03680610f2e040c09386d90dde11f4aa58511028b1df40c985091e5a1d741a086b10146289a093c59708e2222c00985c7030233cc45f86b1067e0d045438a410141040e2cb879700d6004c43583c3066611c4445895b1362290c67994050f6a1b640ad856703ed01b600380bd0e7e165c03580130b7e02a443583c30f2e013403682250a221df45959205077a024628b8ab280db21ac1e18597111601ac00985c708fa1bbc90385110bfe01b4458841b254e040c5028a35150e3be48d28cef117e1494073846908f611e425c83850716165411980911c0e29d43bb85e704e2371a081ca41004a11bc3da406d88fa1bbc43583c30b2e222c6d088ab030a01b45028a87234a22fc073846907161044106820880db004c23e92070a221bbc2cb888b0b8e36a452087bf20de009439b87b70fba0cdc27d85030056179c14782910c521e840a284110bf618b42348cf70501013609380fd046e0e0428888b10bfa05a4903847d0d8a0c7496f874e804b36a468b8a59069e1d8a003c0a90e7e01343f4886b000e2f945d480250c76190432d810318062ddc5e9806d0f3e22541a44025809a001c39f87c310d62ea41c48be515b61fa43d68837112e21dc5338d171b6207945e991071f5a0f84012834b1201079639f804d10d6001c1c487c310ee299c4c98db11a2e36a45d48be515b61fa43d68837112e0fa41d382c10486009448082b507c246fc1108ddb10c6333c3b088b117ea13ec281860d254e17fc04885b512ae159c22040259b6236a43af875d11f2247c0d683370d4a44941ac400790d602a4012865b020623645e08b97000e162c5b2877b06661e7c5bf821f0e4a396a036c6c10d8a01b445841038e7e01343f4810303b3376c45682a50849040e3f491ef0c76040a09bd00b0345009639f804d10d6009406688d917822e5c0038194804b21ac3f487ad106e225c1d391ef111a236455b8b97000e1dec4838a6714da36a468b8db120de29644bd82c1048607d419b88b111f2106c953890105860b1c2fe8ccf0ec20d7c5ea850301aa068c3028b65004a207c18f86730ac22dfa081c8b1254e114c2fe90810ea61d240f280832016068c00d40498092076409b879b0c1e467c2cc8102826f)) (q (ReplayFast.packedGroup 6 0x19b42f1416b875a2dba0acc0c70fa901d6003844900e904ce5da8b6d1e522fe203ac16b026651940ac8219136a42cc03a8e9505b905660ac869d02f6005a0cccdd5178504de3188633200a391c35140bf97262d845d780d5206901d6003844900ea05dc13a81370b0a02fa099c16b000e317c26b813304ea161400b416b800e1b243638c5f00f60a940b54097833e025c003865b0c822ddc6018aff033e025c3208c03000e196c5bb865717ea0fdc5d481ef184e1e3431d8bbf035206643e3811d036e48d46ed88a906324e7c27141b7800e07bc0db8b91088a1d3497886c50f9e0a2c7e04199833e025c31d865b16ee195c5fa81a917221904601800707ee2ea45df8331184e30843e890f7112206644df41a9800e0f5c0288309056e06a20d9c65717dd067e0f28097000e067c57f81b2842f18ec32a871904270c5c082420383fa001c1df81f10e921b2c1e7906d12e107f60038807010507c600383bf0be617e40f841f5aa4205fa0f8c971079d079604b819f03ca07c446a81f4836f05c4383899f036e1d320fac0e310d62ee45c58ba30cae0cc45f788650f8e26ac0b88217059107c60f2809711aa001c31d87c10cae0f5c5f78051056e0c220f2c1e510d623545dc8c1b171650745d141e5812e23540dcc63b000e1f0432b81a906122fba0d9c8d50f81067e04b88d505790666003844903de1b04146844521fe1fec2f984d30f7905c600384d31dfe44746ed81e48277001c31d801b0caa014418483d7056d04e636082fd0d8a0bac3a485a10331033e31d8007003606cc32a40c398362f345d18b8b066608d44a54097800e025c067886b02ba05c45d480c315fe067c5bb887701aa299c68b910f0346441c09d40c382e2001c067886b1752309c56d809702ba12cc44b801d02722efc43b80250662299c52c8da91a2e36c4145889502fa090c2248545137a030c21f88f9107a06b63e78e7282e3025c06781b911aa05c20d1c0070892122c059911d11620efc13481a282e3001c4358ba315fe2dc406a815d035a21dc5338d17221e038c5688171179a1f1c245911d03cb04cc10141b981c60574435801d10ee299c46a8bb906862e8a09cc0070d820bf436281c10d3a10642949043023f391c44f40e3911a038c06640cf812e001c067811f184221ac5d4819f0272241a0cfcac5075a067c5bb411f91aa033c04b80071836222c4358ba3023e06b61d6823516e2067e0f792790ecd033e3938897019e2b6c6138c21177e1e343e8886b003a2ea4483833114ce36a46d886591bf2318c41581ad06b2345c3df86110323064435f40cf91aa2ee460d888b10d600745d18251120d030e00384b3112e033c9a68359058a10fa04bc00702ba025c43580c3184e300c5d4819f0372441c09d8ac5075a201c5bb8f2b002e07041458a5919e2276451a8a2706462fd418485f3115243fa09dc00710ee299c6d48db114b20a2c36081250382005c403825d043e1cdc09d8760833f2ea456d8bbf003a0cc49648a6714da29946d48d171b6229646578c6504be05f434f817319f20d6c07c819f0565030e04b88d5000e030c0dc886b17fa2e8c5e68ad1140a299c4838235075a201c5b88f2b002e070477c91a526a2039c7ac41c18d82011a0dcc0070892122c53180b3223a3b6c1e083bf0556093c3fe40c390d623540ae801d10ee299c6d48dc91b62345c5328727000e225c5dc8ba3066233c494b888d019a1a7c224828d0f9e1d7448f850b0d7d025e0ae80070e4e225c04b8c27180627b461087d1240e2fd44358ba9018604e44838ac5075a06e45bb4139984e001c5338a651b52456c4858bd317220efc05940c39752309c61087d115b62efc00e83312592299c6d48d171b621efc52c86591bf2318c0be8138812f025c43588d515c205740038bfd1746306c445811f071a08d41d680c316e227c45f781b98ce606ce0d48308812f0574435801d10ee299c46a80971745068e7798c5e823f001c5d18c1b034605c4352811f01860f041df8b71236e36d20d1c007111605c408f80c306660efc5e691b7055e2e2c2248a67043e22c46d4955e82e3478c5f788770a120c945334125824a001a09dc7cf0eb6389445841398d3e0caa099c0070892123c458841302de317a092c70100b61a74978817118bd047e44585811716452406380d516e207bc75a40f386623e7c3ae4097984e306c5dc888b068501ae7c687b6800f025c003811e80c715cc19887be804b1f7c2858d230581001e04b8007004a018c0d1844e80c7025c4358063120e299412f8a67004a1adc003886b0572345c27a82431ad200ec07a83db05fe1b644df8a59066656fc19b95c10d4e21542444025812e001c092800710d60ae404b80f3024e0cc4227861909ea02a4448865b004a018c52c8cf112b6268c51389951362340c3298fab10e21adc03582f112821e9c6b3841d05c2405409d40f3800e13d443582b9012e04cc031890714ce296419880f28267224499040f3975a23c45da4097800e21ac15c84f50366171c2df80f307ba4734369934500c226fc2b7815d1002004c2cb8333012e11f44ad81331d7241e45098a4303c9025e003934500264734369931710d60ae438491bd02720ef42e88b2b012e07c2099c3330b8e256c67889b1148627dc170824305a903ce00384f5036616fc2e3886b0572) (q (ReplayFast.packedGroup 6 0x2be04480f3021e1e8405f86ed111a03a444680bf0112038c0b980af0387235c5cf95bf16da32dc72141738ef6053600e888d000e21dc5338da914b2143c2508273026f0cdc0c540e9811203cc08780bf01c60f0c2f283bd01d215d4057814c821f001c19487a11b8e34c43f4814120e2402c6828fa91a1503ce04480e301e606fc05e40f3817e10543768089000e070c0798203026e001c1df80af021e08643198631200a1a6435186c923d504de3bd801d10ee299c05f8007026e086426b823681e7070c05f8089000e080c07980af02e5080e1e18511008a0ef43be8b2a838702fc20a8089038607f410c86330c6204dc0869005201643220fec7e9000e2084a4e8ff928b1070e044800700061fa405f832901e60efc2a6844902e709cc44686ed11ae2f245f58cb7015503ce3bd86ed003a21dc5338d1702e62e7c3e68b98817f022405f800703de09fc1eb86692286416c97840bf8112001c01080e3017e06fc06740e39ebe001a067c0cf017902fe0718089000e008419480bf077e07f409480f30d820bf434e90050c72201c11091eb0626005a079c0bf03fa0224071800706520efc094812100421c64393816b100e03cc00b846d0bee3f340af81c30e9d03ce00383bf0442223401081210ef6015419482571002080c07987a506660d0419f8aab173214240a287d70fb208b451a8da91a2e265c358860e845b3844703851b0466181414184ab04221ac47504221800e112423b4203800e0efc090877b10ee299c6d48dc9024221dc5368caf14ce36a40038021065200bc101821390ee29948ad82f2805f2e840178bec82d722343bd871914b233c44ec8a3514ce289c4fb88771b9203cc41b825702d6080e5cc8ccf1c0e07ae108823301a105ae38c82c11056090c1d684bb16ce1a5c2dd40f382d62e8205fc089000e008407181210ef61c641cb801d111a21dc5338da91a2e07ac52c87cf01e602fa0f5cd17000e29642878a4b0d4a443c307850904c5048600381210b2d038e044800700420ca400185c103720e5c07181bf97522fd4a4083c48373001c3f48329077e201c094900b1b1a005a094c1e7092a1392071c00700061dec3f480e3201621743e285fd0bee162480292f10df61d0431a40e38e32001c001801d10ee299c071809902e20a9a074c3c3017a15cc2f283bd111a0cc42ba404381aa0cc44ae886505de34a46cf892d0d6a1ae43098c7104421dd402180e9025106de46b8c1082e7223400e823d0662152c1319148815b001c22484d309c500be284802e811321ac00380ad0112030c06780bd01c60f0c0b983bf0f3e201c05983bd042e018406a83630cca084a0b9c0c30ade02b406780bd1012001c044815d01c60f0c00e8573066229644ae893910ca28d46948ca5125a29ac76e817d0a2e05cc28886d720f60b5c28d87cf004e184c1ac871908360b7a0b9c0e302ea1f1c36c81710369022606180ad019e02f42cb888b0026001c1e1856f01120efc0598061066606dc288866504050226061815d015a033c05e85971116024c00983c30ade171c00e857306620c2c4d18a3502e629ac6998edd0a2e06dc288866503520ef48a581b900d6256c83c92bd1486140c15d87dd1b7a10cc04482ed19e506e63628174836f437c0c98a2705fa28fc9c540cf800e0f0c27a81e5231235640098597003a15cc234868500c60cc40c989a30a220ddc07381be815b030c2b780070cce12fc2cb880309ea22441e181b90ae60cc400985e502ba1a9c035895b19e241e41478a131486142c6de911f015902be00383bf0892122c5318c7f015e447476b931d0561030e4358097812e001c15c80cf046a06dc0f592d5137e030c8c4891107e60ccc32a8a5914ce0aba061c1eb000e025c0db92d5092e231498b8c9d019e0ae427a90b30a021bb406182350dda09c20f5c0cf04ca001c04b81b7193a125c46285dd10020ae411a92a1217e47946198831055e014c2dc8a6d195e475c0f585170bbe103a0f5c5b900a609948eb85170bbe23b426741b7812e0ae40678235236e13d40db81e503d62ee45c58c1b066208ec448822d057a1602116cd5925b611a44008cb483d7025c0db81e5019e0ae427a824103d602541988487112233c451386410459090604b81b703ca001c6ac870925b607ac6ab91db0c76172a0dbc0970572033c11a91b709ea09040db8b8b1826306c13bc65304a509c61578a671b5223b46424241812e0ae40678235236e001c25f8457036e143c12040cf800e025c067825da06606e600383bf0a79033e04b82b909ea00740678bb9066205741208c1b112209740dc8ddc84bb025c27a80cf003a0ae45dc833102ba090460d88911826194c6ee4241812e001c27a84bf03ca30cc22b8877248e2f32067c097036e07940f5863b1f96033a0f5c097036e07940ae801d057213d443b8a6714da29946d48d17195e097c120824303d629644488bb717f60b04677928b02fa05cc2f8424194ce07940038d59092208de2878225937e29620f2cb43000d06de476815d003a025c00382b909ea2ed4563907d066206dc2a58a5919e2256c30c84bf146a289c4ca8a4324ee304458181731bfa05f43ee82871bf239b476e858d13a2260425d8fad053106de6198bb520fa1e341b84097812e199a0cfc007091644720b0c109033e058472b8310833f) (ReplayFast.packedGroup 6 0x1c8a055c00707b6125c77a883880b7001c194800310d600ec07b8ba91832402c35387c3092a2d6c1b5404b804a03cc016804309ea21ac05e864317a62ea43bd804b184226fc09b915b17ea289c5328ccf222a02aa025c007077e0ca407b900b092a488426f805b1a6100b60128043000e22cc016804b015a02fc01080b3290e21ac00e814107d203f4167813f157e0bcc5fd413f8dde0074a43877b027d03f6003844901fa0a320a0c0ad137e009402580bf000e0084016804310d60074287813a816702cc003413b8036385205fc86b017e02b401680431866012c4598025003a241c5368caf0ef6235c0a687a104c102fe056802d008630cc02588b3004a21ac00e890714ce29b4657823702761e8405f413b800e112419484a11b4222a413a817719fe083a05fc8d704c102b60258007004a21ac00e87e9005a010c056813b0ef621dc05780bf01f305c452585f7103e3f3205fc88d081902be00387e90d820a3452e812508ba402c16e40ad800e00943f4886b009600b41948043186603e405f8a4b015e1e846e38f150da2068405640bf911a007405f40f980ea0b24447804b10d6143c0168043011b007404640bf881a241a046cc331c29012e01680f9004a010c003804b0042006c3bd80bf011a203c435802e817f00b407c80250086001c025802100c6006c3bd80f3137e0efc05f8abf17f62f145f391b522b6084c0558a271f7902fe01680f9004a010c003804b0042018c3bd80f3137e0efc3778a15178621ac3938329059e0ccc0b5852319e5018e0038329077e04a401080430d82201c00b85f70dfe19da025c02d01f222cc025802d01f2009405f80f9004a03cc016804300c502fe02180f3137e22cc43582c9026e02fc3bd82730666235ca7f4137800e201c1df83290f42371c3918d3104fe279c27389711dae3c5c087ccff0d4503e60128007077e0ca407b900b092a2bd427240f783721fa4003832910ba05047fc90c881e7001c1df84490916279a031cc3300c602fe46b8bf880c706dc46b8ac700e22f22016c063005902ce0f781a500f900b6021847d004a001c001859711160114459880f240e048428887690f4206d4250886b04fe00b2031c007077e010c23e80250006165c44580450652203c90381210a221da43d08dc71a62279c234848b040e33ca012c0c3000e0094031825d0179018e45986670186010c23e856f1012018c00992070a22165c4458007004a0efc1b3815d04ae07c40598061017e1b0443590ff07860ccc568908d00d6281451a8527052e0a5414082450dcd02fe021847d0dde10140e440639166199c02180c308fa15bc4048007004a0efc0ae886b01660f0c03080cd15a228d4543876f046635842348971117e1bbc0e0402581860574021847d004a004c2cb80bf017a009e061857310d60f0c198801d09ea22442b788030b8e001c0318eb9127221940359079134628d42938525194a24b4147850b1dba2414415802706b20fac88f8060817f22cc33380c3008611f401280130ade165c40192070a2202fc2cb8013008621ac016c573078600740164025818615cc0ae804308fa171c2b7800701d203cc05e84f503ca115c2f28769089e018404f80250d4e22549398855095e1d6452c84d50a4e010451389f7146a03e407b83c302fa090c11f40f39166199c02180c302ba03a42b9886b003a02fc43583c3066211f41de865501e202240e0817100c203340cb4089911a0222074c0c308fa15bc28880e9017a07942f28769165d03a631f8521000e202446d92071d1628542f287cf0db21b0402d92f0817f19cc0d4402d911611f41de80f10662195406a8a5910ca462c0358a05125a06ec2408ab5005a0d6415d82ec81131bbc26a404390d602fc04480e3000e0ca4021827f01e604dc0748c19017a2fd4a408b230ef6043c08491871cae26fc883846702c1043e5d480bd000e00745df88770662299c68b860f0d4a292c11240e9817e001c044804304fe04dc0878b2301e6050c8c389bf01d1058610c86391e564a4466180170b9a2172074c77b01d1050e3bd8b23000e023444b801d10ee299c5368caf015e235c6d48dc91b62345c00e8b9f182241d45f58c57176a1db44158df920de0cc428d80270c1e06441ac410f81e6010c003808904fe04dc1e18045021e165a09bc16100fd043e44585110dae1df43ae8a2719a2381c119826b19da15ca079c043017e022407180070006043c591877b026e03cc60c8ba917ea1a9c3e68ea11a2e299c43b801d068e461c231889517a503ce04480bf008604dc087800701e6000a09bc10f000e0f5c13f80e3065201d40fe821900b634c442781db09ce279c18681e302860a1480581090f3a2172079c77b16462234057918701d3235c5cf8beb2b7e2f2405590d112720d448e940af911a235c5cf8beb0a962ed2021c0bf0112038c00384b3112e1bb4079810f01d21f3c6d081850086308460c80bd15b62ea45bb83ad01aa1dec4838a6714ca36a46d8891f026e20ac1ac915b034d010e04480e3017e03cc08780e91b421fd400383290f42371c69885390dda02bc18681730406010c4df81c280871bb402183bc84070efc40384e704323b5c34e40438786165c44585e504ae0074021857282e7001c0bb84d709d503a600383290f42371c69881410e4622c48e78307188d))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe45da8b9f183241d410f8e6b0662299c68b8db120de0d5c20d88b10d4a0c3415a893080970114619805a808b025c01684f50012007401080450a6a049c025804d0a1e1e9c447848111ae4a2485183748097008405488d7170e50745cf4045812e00b427a883700120074010889700b61eb4022804d05920ae446b8adb00950136003804d1142018a022c02d09ea002400e80210089016e01684f50012007401080070966225c02d8adb177e2ea45c8838718420cc410f8e6b14ce29946d48db122b637e403a405b8042002401684f511ae016a031c0070892129420981771b41016e00e8045970e2ed45cf8c191cd60cc483a8dd8805b025c004801d000e00b461980450e2200ec104404580b600b461980070012007401084b3112e018c6018adb177e2ea45c883871cd60cc410f86a714ce365c0228da91b62142c1f4807584b61d7a031c8d700b700b46198009003a00845c38bb520fa2e7c1288e6a805b00b404b80e300b6235c29a405b8012007404b80e3005a016c3d680210ef620dc44b887714ce36a468b8db11b92018c5df8ba917220cc412182c10e6e4a5c480406391ae00b202dc0210ef6235c6108ba904ee2e42021c21f0f2a245c129402d973e00245da833100422e1c10f8795012e038c83e8ac7003a001c259889719e23f040558a27132a0fa43b0850b04b500264358008804b165c3cb81c88013001c0128021005a018c07a8009008611242458a63033e461c02d8ed70dda07d482084e3064e0ac477292f50d4220a452587cf0ef621dc5338da9053a01d446b8737172101d639b8b86808700244df802500c603d40168021000e0b2403f82b9008608d419980748013018c0128021000e0234224848b14c6067c76d800905564324805824f25e902ae11a80ab18322e445e98535112a1a9c7358a671a2e36c4837813d04863f5c7cd802a815708d444688d7170e2f24adf821f008633c451389951dbe3fc2046c007004a1eb403180f5005a20dc010889705920ae411a807f00862b6c60c804b97220e1c10f8e6b14ce36a468b8db11ed2012a021c333046a010a03fc63b0dda14542f1810907821e140b64063800e0094031807f0892122c531819f04420f047108ed707164104271820d064e0ac203fc063005a30cc0038021137e01fc8b882b91072200411a81ab0ef621dc5338a6d14ca0bd452c8caf04be57048e4833726e61dbc67c83d280ff008403f89bf1866235c5d48ac51722441c2c0407f937e30cc5c38b9f2b7e0eac2c040758b022e42031c02d000e0094010803b0fd2018c02284490916298c0cf8edb0012432480590d9038d01166198021008a2ea45628b9117a6441c9238e6a808b235c5e48045173d018e01287e900761eb40168c33106e008444b816905920ae411a804518062b6c60c8b91070e087c735818914ce142c6d48d171b62012e5268f9b12021d7a022c333004208d4619804391ae223c2c08b86805b001c01280210bce000c1e180450b2e012c05e80f5193a11f401680428097009400380030b2e179444580750dbe012c031806114c6461c0ad83bd21421a9c0cd4063800e000c022802100c6179a025c075004a001c00185971116179423e804b00c2298c0ad82210d4e0f044a683bd1a4a284a025c0250096001a03ac025000e000c02280210bce016c0308063866646342cb405b800e11242458a63044205dc0bd83c11b4207cc52584e3064e0c32025c0210bce000c2cb804522b6010e5138736804b030c2f280210bce001c8db866709ea327443583c3043e009400985970ebe289c5178d29005a11f428090a1077900b624b88c50bba186441c827922b6072c1e88060804b001c64e8497118a177427a85e50042179c8f284bf1062115c1de86a700c20ea41998d1e804300940218007005a012c010805b10d60074031847d18062ec45cd87110b820cc44df813a80c7016c0128007009600840168043003a018c03a807f0e2226fc287813b008a165c0c9851080ff007405e8bbf18422fd45d4833111220ab203ac0070042000c2e080b3037d018e02d801d004a001c0258021005a13d405780fd017a2fd45d4864b00e9016e01280070096008401691cd037202f45fa877b00c621ac0218c03004a148405e864b184203cc4df836704ae441c5d487bf25ca27c4056857f146a0eb440886f10ab1012e0168007004a010c025886b00b611f46018bf917622e6c27a871100760cc44df85750a962da403f8be680b70094016804b00b602ac00380f70e2226fc2878043011a02fa03fc27f00fd03de02180bf1866012c00e8025005a016c055800718322efc6108ba904f60cc4448895d14b2258c5338dff10ee09fc03f8254817f0094016804b00b602ac0218007017a1da42cb83c30ae61c444488331089e12bc13f81528157001c021886b00761fa45d48c190d4e09ec1ef890d00fe2fd202dc04b005a010c27a886b017a190c56d8c19177e00745d4805b18421c543bd92c91a0240ea03acc21017a2f4c8ad8d0e80b713d44358ba918322b6c0218643017a01d43e18bd310ee132438a404b805a001c012832900860efc0558c03005a010c012800706520efc05580bd0ef6012c60c827b0c86016c43580ad804a03cc4df80bd000e0ca48838ba914b213546468a6701ce148443b8e5717ea0eb43d08b7704fe) (ReplayFast.packedGroup 6 0xbdc1c1404380120704061817100c20ccc0f280bd019a00842f3821f008500be00480270006030c0f280bd111a00bc0308171008a376c45482a52091011606181e5017a0f0c01085e7236e15bc0d18573066200b2017c0030186002401381e5017a22341e180210bce46dc2b78333005e018c02280091bb6001c91a80c303ca02f444680210bce087c026821700960c6430b406380120ccc01080c303ca02f444685e7043e15bc03183bd009a0112031c0d51cbe3474887404d800e22a491a802103de0f0427384e104d241244b8404b8782010e11783bc805f001c0048027005e317c0f680690042000c3f8832d0f9e030c1e1833303ca02f444685e7236e15bc0218045805a15ca021c333043e0f041de8e5f1336329439b402f8006030c1e183330012009c0f280bd111a00842f3821f1162106c8a840278006030c1e180210bce46dc2b780090026165c4858a27005e02f4067847d004e456c96a8060805f030c2b780210bce165c4858a27147e004c445809319920a3c01085e71216289c7e0915b0ae6067c0304003800e0024010802f0b821fa40018063008a01d40268b9116f2010c35292351bb6012c6da832716ba20ec271939f096201fc7d48b831ba206746cb40438012001c03182c90006010c31d80e4809b001c004802f0b82000c022804c80eb001c3bd8002808b008411a804517510136003802f00061e54004806305921fa42e0804d0572087c03a86a5246a376c0258db5064e2ddc41d84e3273e12c403f8fa9180637443209481031101360048063009a0b22025c0071bb60c9c91a87e91076138c0258493092a1d04805815e80eb001c03182c90666087c00187e91162010c20d863b08760d5a031c0070fd203e2026c009000e000c15c87e90b8200841f480750c76010c91a8ddb064e20ec27384e3273e012c9da84b107ca0c147d48dd10035012e00384930ea217dc4b840438fd2001c45892f10bfa416c3a481e705461364a7d8016805f0024017804309ea012a021c59700260f0c00488910086012e09080bc808700842f38009239a01342b9402f801200bc02180fd137e008415c8235001203f40ca82c8808b0084003838d046a46d2021c6c1000e18ec09c865500be006a017c021000e00bc15c823500862e445c480e30e2222445c191c900c5010e010802f057208d40048007008a0cc40218c2101c61c44243828b1c29010e1988021046a2244021404580420ae411a8009008a07a45db404591221e5415c8009000e094c32d8641008a012c32f8bbf15fe300a022cb61239a2dda017c00700120084459888d005e0d9c00e804516f20cc42a58b810bfe02945ae81ef00be19cc91a86cd1bb63f346d08327133e20d497684e280c7190470a405b89a6005c0f384e0808b00bc1b3801d111a001c004805b03de0114224904105720cc403f8063090e160203fc00703de19a418280830bee267c0af40458012001c017805b03de0d9c00e888d0a1e01145d08bcb090201d431d83d51ba203ec36c880119e501d60538e6a808b0d9c287801d111a008402183670089016e1b3801d111a001c004802107ca016c8da80638662010a02dc367003a2e845b7832f0cb610ea017c88d00120084003802f03de016c5bd817f16f20f048a1805f00ae20b45c08e4f076643441508a67066e292c6d4818a80b70024003802f03de00843ca805b08924104031823500ea01fc1298bb680ff18ec32b8095023a1f1c5d74075878211da031c00717260f048da405b8f2a0024003802f03de2234010805b17422edc5e5823507820ccc8a1805f21a22fb202dc009000e00bc0f7888d0042012c1c6801d046a450c02f80571c9e0b3a025c009000e012c02d80430cae19042878333178657041e0808480b7001c0f78b930782195c8a1805f1731012e3ca82531cd6299c68b8da914de1e5400381ef00422e4c5ca83c11bf2450c2c0805f0682015c5cc8e4f0a123e545cd860f05d21ac404e402f911a00840fa802f17122a9c5bc8b5d0cb603548a4833305e500be01081f5001200bc0258ba117962dbc3ca865b043e0ccc43b8ce51cbd012e004802f004207d4446804b16be2d8c1998042809700840fa865b009500be01081f500a6001c02d8ba1176e2dbc3ca865b0916298c03a802e80b7001c224802103ea016c5af8b610f2a067c12992f7042e17fc031405b804207d402d8b930f2a196c12940758bfe196c06a8007089236d443b86a514ce292c68b838f1b42184c23681ed02de13ec82084e3002e21442ec855e80b7067c0038449004207d402d85ff0096085c031d041022207b46d0404b80960ae202dc007089200840fa87191cd6299c6d48d1700962e640628509035a183a025c79504a500b64048e4c801321ac01683c30bca00842f380090ae6171c003804b09ea1a9c02d84bf08ae11f43b48061112a0dfa02dc4f5005a0f0c00485730042179c0098597112201363bf8fc0809700b4003804b0006199a025c02d017a0f0c00485730042179ca0e8596808b2e845c98b790dc62e52016c097106e002400e8021005a13d40228c3300961eb43f4804d00b60b2415c88d718062b6c5c883871cd6299c6d88f9b1b52087c44b81890a06142c465875e80b71fa4003844900f2292c0758416809b025c02587e9008a30cc01684f5001200740108ac7170e)) (q (ReplayFast.packedGroup 6 0x3a41db815110ee299c5368a651a2e264c52080f3195e341c12f81a106825604022813b038a01bc00686090c5227ac37280870dde0b0406a881b101e16542b88167007d021e00c80a92b0203a431486e5001a27ac3048151027e036c0438213027104fe09e80e3104e0a5409f4087ab0203a402f80bf1caa165440d8239049a035404980910db222640718db91b4501be292806f26e5013e00c802f119a300c5e9877b009e2efc0328b77007a06ec5fa40658672193c105404f803223343bd8bd3005e300c471813b008a0edc0e2864110ee299c5328da91a2e35cc90980f30342554c2819481009e1a948868065010e1f94096c42b0129021e07983411a2e2b6c2b181c90d9e2dda032c0190d4a0be406d82b5044e248c04a404f8ef6190443b8a6503422b6c281814712be246453380f3068218a412f8a6d195e33e42848da92aa629bc6cf8d731a2e12cc02f8b77035e021c11080651d021f9421581df009e0254306812c844312ac35e8562835f14242818641000217ec828899d035e034c0278e810055084e36c8676805f00bc0218213011a0884112c019120e0ecc32d80ab007a02fa110c205019d084e021802f119a084c10fc019120e0ecc32d8bf5007a2dda109c8cd17a600bc5df8205867206920fdc215233e08148e2417580321b140f783cd0cd2036c3a6402f80320114109808d015a1dec021813b11aa0edc00e81c5017e196c43b8a671b5205d494a875f09f605c4108866503f200bcab792ac82eb00645368caf114a299c68b8da914ca0edc00e80bf015a03a4393819d05820684079834102ea02ac0bb8d2f1372034c163802682eb00645338d1705821f3c6d483b7003a02fc0e280e90cca07e444c956f00a6157427d87610c260b1c069817512021b644078288833b006410687cf076e007405f80ad01d21c9c10b80ab02e234bc163810b027a0674071876f0a361f5c0fd814712d227bc8e282228217006410b83b70215084e0218019008a1dec1db813b119a007456d8bd316ee196c43b8a6714da29946d48d17195e087c5c88e810436085c10994812529087e1948219252a13eca40866500d1086e32d86af22ca06840658562843300640e283b702521f3c9068226842f006433283172ade0baa109c019044e0edc10980db0011084e00c83b70f9e089c085c0db0215083e0e584aa80170ff4005420d868a0062105c1a510ed08269508022840f12446ac40b98172011c00b41bb8f0e06ea0fac5ff01fe1d940fa42038c761c6418b80fe832b1e1c0ca40d7975e035c5bd401583de17fc339805f1ba229e486e870d215200549b041d797f62edc5f693551712192c0eb8876821b043424f838483fb37440f79041010507e60f385ff03eb1c2c332875082171b140238699200a14a431c810d296a042a0f9c0ab015204f41b441f1811e25c427241e980421a8c2c2820e8137026c40f82a883cb122c20841e19f7e03ea003c0071c29076e003846680d7001c0354103800e040a048c007012101b6003806c828b001c0a24049800e01220c7c007031d073e003836c8397001c0fc41b5800e06d20dec00703c1000e00181bc8393001c42641c7800e25320e1c0030da902ee00380ba8383000c33041bf800e086a0ddc0070a6d06e600384ae836f000c10541ad8006073a011c0030045032600180c88063000c01841ab80060d72008c007002106a6003918a834f001c72640a3800e028a0d2c0071bb1068e00387588343001c38f419f800654320cec0030b89066e001829a832f001c7564035800600d20cac00725c9064e00189fe8323001c276418b80061c820c4c00720b106160038cf282ff001c792417d800e43ca0bdc003194105de0018cfc82e7001c2314171800633120b7c003103905b6001827c82d7000c5054169800e50420b0c00711f9057e0038d1882a7001c4f84147800e051a0a8c0030f4500ce0018032829b000c34d4143800e36f20a0c0030cf904fe0038de4827b000c9d8413b800619d209cc00323f904de0019418826b000c9d6412780060dba092c00302a10486003916c823b001c8894115800e41ea088c00720f103f600190ae81f7001c49c40f9800e256a07bc00710c903d60038cf081e7001c52c40eb800e3232074c00315ad0396003868881c7000c60f40d5800e22fa067c0031779033600185408187000c5f140bf80062dd2059c003184902be0018c16815b000c61640ab80062fca054c0031801029e0038cc8814b001c3db4097800e1ed204ac007114d024e0018b8e811b000c5e8407f8fca131203cc0210826115426982190b0a1a8a03ac64b146501a62ff8d990f320452033c5ff113204543e781348097402c42b88590bee012a031c6ef1e510136ab9808280970c8400b4045800619ba021c0030c1500be1948d99077e04a4068824b20d2020c836402d800e3702013c067095627d430285eb09fe146c29f402182ee368c03c401d83de44a43b340198006153a004c6650bfe552c3a982a30105001e00c800390d6001c00480210006030c2f383c3004e00b41c6801d07520ef40f7802f00d2099a017c00715fe013401091b725e21114074402d804e000c06183c3004246dc01780430ae6030c00481c102e2018419981e5017a033401085e7005a15ba021c00903821b040928017000e25c402183c126b2) (q (ReplayFast.packedGroup 6 0xca40cc8045005e0e3410c812900d2043c4668adb17a6300c5bb877b0c9e1abc7968bf51b322264400900b184203f405187d50b1e075c5028a3523721db43b7823301a208440f0875f06820cfc5138461147e0a5405240a3818e44fcae79165005a02c44fb842d0145043e00c8069008a0ca410c81990082006c466819717e901a6022832904320664017838d038223346018b770ef6193c0348bf529023d04909811b140a22ba034c019005e0e3402281c1065200fc3d0889900d2161c86e87a90faa253c4b880c10e76043a034c04503322334194802f071a04a46cc900b1842200444c8219180607045bb864f0ef62f4c56d81f10326163c2d885a703ae28d4034873d0d31075e68b8a41242603cc052850306820cfc1498605044107465338a6d1b5232bc3af81eb0ee1064e00c803f2b62064c37f89708383006419481ef13ba07c42c392be833300bc0cc81c1039b233449241c1833201140178aff036723340d641af80322bfc029866503f255bc74c81af000616bc95f81c3062a563a0d7c0190cca07e4ab78aff00a63a64aa58a2d010625c48048d810a1a2a920d6cb91076a2dda0ccc045005e0e340cc81ab034b006433481ef0a5627740d281d109624afc2fe835320b506ae4668df0834b006427b89dc83330ca4022802f071a2bfc10c81290ef6201c0828719119a52045bb8bf50eba28bc6948159032f1abc79641598032201c0b7808315fe00fc0ca86a50b0e056469e4195807e0b9c0c9c0190faa030434e40478032036c023418f970e0e7c5da4187976a0e845b64183970e0ed45b6416f8032419c3f5414f83de053c0638176826b23945ea8dfb175904b67af801a810f1acc043408f80320f3439881ef06420c9c04784e1002e0734380814f0cee037ca9d4065a90239ba024d4811eed00c60f387010e3500be0968065030602a40178031011a01240a080bf0c9e02cc3c0816f026a033a0b7c01901661e045a992a10466064c98a816e830704b403280bf00620234024802f02820064059878109ea28740c980e30cb621dc48e8a6d067232bc0678ab902dd0196018812d011a01240178141013204fc09c80ab019e0194054413983de2102096c031096a00c40ae8049005e04b409c8031009200bc27a813f02f723845e68bb917de06cc357816d867205ca09fc01903de0f3424b830f1b3504e6018815d009200bc04c812d825a2384018815d179a1f045dc8135840a21da096c01909ea0edc24b92a1061e04d426f841b11c21f0435788771aea025204cc019007a010401c406586720652024c1250063026409f80bf0062024c09c812d018600bc01d80e3011a03a427a80650156198c3f78a6714da299468b88a505960122032c0bf01261e2401d80e301d213d40bd80a90c9e019209fc0990062024c09c812d018600bc046813f032e033a09fc7890076038c07484f5237a05440548065920e252c5338a6d14de0cfc1a08da91a2e264c6578156806304e404c812d005e023409f80bf0076038c27a877b006205ec0d580ab067205b2018c77b017e02a40188065019d04fe09c8099005e023406b80cf0672014405581a5076501462ff87a10ce61c5c02892630aca13cc85490988273049c096c099005e0234096818301261e2489580cf067204fc05f80650271060e89580cf067204fc05f803b01c613d456e877b015605b6331891c827f00ec07184f502263d7c0498151129504b604c802f011a04b405580af0cba1e1c27a887714ca097c32281399ebe02a2096c12d038200ec071890714ce04e4049813f1066033a09fc019076e14f209cc0190076038c27a826f0306033a096c019008200f40498dc3060632743c480e702da24bc44d81ac81331dec017803b0132049c11384f5027204b40c3817b0e3221dc5338da9033237bc09f417b8e1207d2096c02f09ea195443b8a6714ca36a468b8d731b92166c4728b6502f604b410d41878076089c384820310ee299c6d480ff11ca3aca07fc0ff0cca0c5a09cc02f0132049c09c8a6710ee23942c583b3237a063c5ea4139805e00ec04c8127030e04e20c7c70905f5061e6b98d171b52089c27a91bd01e6166c19f88e502f6162c94a955322ca077404a4157a64e063a09cc0f30b360ce41a640d78032022e0ec808a81331dec017809901ae21dc7af8655002a006a06bc02f0076089c04c8139225613d45338a6d14ca29bc6d48d17195e372406b81570caa03d471e818706722d845bd8e810435061e532825f17562f2c945806c82af3d7c017413f9baa2eba06bc25f005e44ac01d84f5002a3d7c0eb80f51c7a04fc19c834101ad04fe5d581bb178504e60178add02261c6443b801902260ca41e58a6714da36a4657875f0422034411987f90edd044e00c8329079607bc295843913b9026600c802f0076089c27a8099022621dc6198b230dda0ee401e411394ce29946d48d731b92238c0a692950ebe2e1c281850b043a1abc0e580870955026600c802f0132299c43b8b2300821bb204cc0190076089c27a8da911c64a5462b804104de061a043c42d012901be00c81ef079a19a40ab404f81321bfc08981f6807f00641db807703da1b0c6c0808f12e100be0218019005e013c04680ad01521dec01f80cf00de02fc01e81bb015501be32785c929a900fe00c804f0ef600bc05480ad011a) (ReplayFast.packedGroup 6 0x62034c229003101261e58018807b0f3400c40398072009c32f801b024d00d617c80348073006c02140358032008400780b908322aba019c6c50d31006e013801b006604ec00c83cd088613d46b284912206244c134836509ba037c0f180dc80670064013801b088600cc24889db024900ce09d801b8032009c00d803304da00e401a80ea80730064013803304da006c02282470399006e00c8027079a110c019826d007a02b401c80570156006c1d9804503de1cc482084e1091e046405480bb011d00e600c8039004d00f600c8027006609b41e68443007a015c416801b10ee299c68b804503de1cc482084e1091e046404788cd0091006e00c802708862c8c00d81ef00de41040838118807b00640138033007309b401e8035848e0112019c019004e0f3422189dd008a00be00c8329088635942488c5c805b00642218078804f00cc0a08027005e00cc01683990456035c093402d80660504017803300d200e42a98027237a01c487c84f5007600d4016838d0ef6239411887470b362adc0398a7d14ee2a0451589fb146e03e44c481a10682055a039c6af010e025420d842b00ea0d0419f807300563e5c50940758032078407a821113ee32041b2407388560d0419f83f108524b02034c033028200bc034803300ea1dec039802709ea00ec2fa8227026a166a03ac0330282009c028803880d300cc0a080190072022c0134039824e00ce0138033005e00e47a68075011a44ac034408d805e00cc01c807511c6060a034c8e1028900e600c81170066009c27a802f013203a404680eb1b8600e40738109015e054405486a70c8e1b6c5028d170c1e140c03440998066009c0178113007202644708148813300bc0198027022600e404c814f0cae13d4357882d007600d46bd4113806600bc0898027092e00bc1c6853a8227238c0c74033805e04fc01980c302a6009c089802f006604fc27a80c30d5e00ec56e812d044e3cb40918b66822700bc019813f0186238c0c34033803200cc020813f004e044c04680cf01560ce40928139037e02a2089c019008200cc09f802702f613d2019c019008204fc01384f502262c8c019808d019e02ac057833903b500ce591802709ea053435788e3006605b45f5415391c2201209fc019004e04fc1378497024a0764463413f804e054c09f812482a7286479585e9002d053e5c0839f175d05265dc839f171505165b883b51715009e013813a82470e845d740eb81260e7c06740c3819e0e8405f40bb94ce299468b825f2622053a03ac093076a02fa013c027008501ce061839b019d01c632090f8805b030c1d88092804f0834017838d005a03a404680ad00e602fc1da83a10126033c3bd80710156198c0228171004e02a40cf80bb00ea1bbc502890d01d606f46d486ad067e265a05dc01901520ca409481c5017e02ac331877b01d200fc04180e3027a07cc04892c702a628d43ec86d906820cfc68b86770d4a158a041d00b2139009e00c80ad015605c41948129038a1c9c05f808d01d220dc403808302de16dc05d812301c604f40a287d90fae009c3b68e070a3608cc06882111a5e3a8451386b1041d009e51a8a3b1a2e03cc1aa817706820cfc06980268247402c42e87cf1b4641cc79640bb817e023441b815913ee27f46688ca5114a06743ae4071805a00bc03980bf076a024c3bd83a1019e0ca4056808d01d20e340228129113236643e788012016038c32d80bb015201c4048c10f0dee1be40638a350eda1dbc11980d1042207843af8341067e289c51f8090818f36a465380c6821f3a2c2938525018e281451a8a870c461dbc76480d4818f36a452080f30eba025c1a0833f024502ee403810480e700b4056808d005e0e3403980ab0f0e02ec067839f0672024c0228657034a02a40cf80eb116e054a05dc02d005e0e34046807301561e1c056804515fe03f432b80a9033e01d43778a05141236a468b88a5195e40c40be80bb012602ac697825902d502ee10680ab01d2095c0b881bd132d01ce00c8117015a03a401e804106ce024c02281ef07ee374402f80fd0152054436c86a510aa01a45028a3519de02ec8d2823901ce240c6c381b1018e3d940724069841a345c4c980f3221a03941a0833f02c900b60178069039a01a401781b3021e01a40cc8117005a006c416818d119a300c5fa804902be345c495402d821e066402281ef00d200bc1c68a9b00be1b643bd86a5119a2b6c5e98b911806190442a8149032e163c016842d085607242558a05039602ec5138072805b190404a802d14fa29dc51584c3131206847409295017606420cbc01903de4afc0e180df1b0e0d9407382110c4646cc3af4149803200bc1c681970c82017c35281ef15361b6433981c50f9e00d43f287e30236072499185a5140a188428b814910961f120cbc05f03de2a6c89481292b3e005c86e94fa8237006495f8d81038625c406f904912260d92087c069005e043c0e6408f80320c8419380b105f2023c9198676821f01a4022802f071a03f40d9404f803203f401f8321064e02c417c807b0e3600c426c80170aee07dc02780c1087903f600c81c503de44a4058874f0b0e0be495f83270e6102c637f831a80d300bc03481ab003201a40cc803d119a2f4c5df8c0317ea0ce40df40a380324afcad8894f276a0c1c34140698032)))) (q (q (ReplayFast.packedGroup 6 0x165c01287db06820cfc4fb8a770c12017404a80870856150a00cc00b000e012435780bd0032027c0d280210db200b46cc88992a9616cc051402d800e144438c81728043001c005801b013e03e450986af00c206d407288011032206c0b181671b3217ec288807f0efa045200cc00b000e0ca4024821902522bfc4038105001f144438c8f2c801b001c005801b017a011400780210b2e004c3cb80190ae600b42f3877f1a3628d46578da91482048454594bd163e025c05282150a060a3c006812313d611a490c80d4805b001c01087970026165c03880490652026403e8139261207b426980b1005a11f490385110f42226467f82e30d32161c06f402d800e002c3e385110dae01543be8b1f144e334451f8e07012e08cc2b380d705f200ca00cc02100e2023c23b400f800e011405e8061001e15cc04f8481005a179c3bf823b006211f407981a7031228d43cb838d073a1dc400c83bd0a42017c2884031800e08ec3bf84810062165c00987971a3632d451a838d073a36a41de80c5010a1442018c0070efe12040ba83bd160a269c6578e5d100200c428886d70e321cca018c5ff0012559417c402d800e02f4030800f0ae6120404f8257005a165c0098797006211f407c8a431512068c0358185012e289c1498297052a1bdc413896b1366022c89a87628063001c0168013001e027c02280310a221b5c3be811080631b146cc954b0b0e028a016c0070092003c04f8573008a02f400c802d08fa00d41de8655006203c4805817f1b3214842884035800e002c02092150a2100b60248019034a1b1401980470d3a14a408f400f8036001c0058061008a02f441b808f01fa00b42cb80130f2e003c2f3877f006a11f432a810f0df21bdc0638a35150e08e47039373104e0f4c4d9834101f204445219219198d00d6003800b00361dfc1de8727042e1b1428886d70e32481406280d90a36289c5178cd1147e0d5480e8cc71f4a051c2c8400f8036001c04780fd00c20ca401a847d0caa481c04885110eee226401f81930b4e013c72b8e21001d013e0478329025203f40588195002d00fe44c8d99011e0ca409480fd026a00fc2c387a921ba037c6618099227e352c3a1855a806b001c04780fd077a085c28886d70efa369c0ac402d811e03f409a803f0032368c085803101060ca40274027851e029200dc0070b8d002e06680078ef6006c0138007017e196c005802d0166050409282090186241c5338a41004e01c42488411051e00d440180a6806b006c013810702b6124405f865b01c600e48d580e3132613d405780c90d4e1b6436e86db0dc24b4408180a902de033a016c00b000e009c016801b000e02fc32d8027001600ec01180c310ee299412f80cf01c613d40748e9100d9002e0058042804300d403a8020801704ec00580070276018c07180ad027a011400d80c3044a299c5368da9195e1dbc09b823300920ca4068821103361d7c3e7889880c7009c0038071015a006c05f80e9008a008400580cf018608945338a6d14ca03cc0908caf18ca097c19d80630152013402c8093047208ec72e87711172145c1bd80e701da18dc2d486650155016601c80710092026a005c02700e2002c2458138804300841728034805b0bc4054401f8202007a005c01b004e4bcc0f2808f0182244c03c4007804e0164003800b005a12d40928491024642f446385dd060220ba016c01b00b2009c003800b00463d34178865510ee299412f865f11c6006c04081328017238400d8027007612d40c581251716124401c8207177235447f0880101c1001e09d802d00ca002c02c801b0d5e23345c88adb16ee06b46108e6b000e380453381ff043a345c2b180b722c9019602180590016089c016801b00a6238c466804517222ddc0d68c211cd638045338a6d14ca29bc10e82151b5232bc12f8d9f0eba019499384fb0a0601a46018cf90002414437e8181152d01a633282171d32145c1bc402d919a006c59f400b8276002c01688cd0036195402c8b9115b62ddc0d68c030d5e365c1698e6b0a16140c06980cb14ce29b4532809d1b5225ec657825f0ebe2a7c7488cef00fe17ea016c043004e01c401c81e901620112005c0430c32016400d8027005a23345c88adb16ee06b432d887714ce29b46d48d17242603cc6578e812aa6459428480d3016e00ac005854280b30164034814100b201a4013865f024d01a6013801b00e2012408384910182048c06e807900d2036c76088c481b700ec033cb4302490166021801b004e01c402480670caa036c466813b013204e456d8b771806308419481d509162efc6f880f1043e06ec5328a6f00da2fd4632825f1b3e01643d0812b04663c3a033c027009201c400d80db044e233409d804502722ddc194848b0cb637c443b8a6703a236a428b80650cca019a06dc049004e01c401c813b008a026e04c832900b607b46d1809a8073123415581228037006c01c81408033036c00c413f87b2006209cc4db003104d60e28018825b091c00c4123a206006208ccb530031045e16c8018822709b400c410982960062083cd65003103ae13780188083010400c40df8faa0062014c20d005103769ab801881af489400c40bb889a006205ccdc3003102664a78018811f0edc00c408d81be0062045c20d044501e61b2801880eb112c00c40718886) (ReplayFast.packedGroup 5 0x8c08981070ae60ef40ad803515cd0026003800b00361da423e80130b2e13d40308009011e02e403980e7140e29f2006c00b000e000427a85e50d52000c01d80130492113c3b4802f008203ac0dc40098016001c27a85e50d5211f4009809f01f20784509821d042a071c2ab81b680073d7c000c043000e02f400680450002003c2f3877f001211f437780030b2e1e5c00c83bd002e15cc68d8e8915cd006600385e700e200f40f7812d09c215cc23480471a35000e003800b08fa1bbc357890d0a22179c3bf80170ae6000c1de865515ce03c40448a0506760cf46d48d171326484c740955303221842001c0390bfe01c401e90ff1ba2016c00185dd0baa007c70f8077022d005e038808f091604b40f292f309be138448980c1027d00260058007001a1abc0228001001e179c3bf80bd0012144400b8597002603140028a27007a00746688d1b0ae5005e003800b0036063436b85110d5e179c3bf8727106e005c2b98019077a1c64002802d1d42183c3f1833d004227f200cc071009a00e401e94330bee016a00bc08f017604346d1804a8013001c005801b0bce1dfc03883e90bfe07e40fe866500a600242cb80130f2e00642b98d1b034e28d419d8da914823a0458f80a509f6140c2ae80370a5e260c05a80168033023c0d740098cca07e42ff80710072013400480170ea2000c29781ed00f616bc74c400f8016001c03880bd00b201f409c80130f2e0ef4234848b09a615cc35780050f8e11f4377813101a90016003800e8003001c005801b008a003405e80610d5e00642f3877f006211f4377890d0a2200940008033013e068c0da80f9144e206440d8a131d02554c0bc80e48003002c00380bd08fa1bbc3bf86af077a195442a803f1d16149c027800501f60224657901d0001013e2418239008f2a0c06a403f800e002c00d847d017a1bbc35788551032206c00280f901ea02240b48a13144e03bc28580e51d020552002c00b000e1bbc3578341067e000400291a502ce00d6502899301c900ce2ff90ff00663742012c0070036002c3bf86af017a165c00980250f2e1f6c1a0833f144e29dc7408b1f010e00aa019c0331e56402a019c08f0066368c3d490dd011a25c403c85d515dd00ce047811b0b4a1f12018c0070032179c0068061008a02f40188573013e120411d80f30312268c1c6839d247a0ef4073808500ae01ba018c0070016006c2f3877f0d5e1c9c41b808f035e2bfc28886d70e320ef40168ea10c1e3cb41a089fd0fc6008645281fa8033001c00d800b001a1abc0308045017a0124194801908fa1bbc48680210a22086409481091b321954400900b10aa)) (q (ReplayFast.packedGroup 4 0x18411986e7146a35cc52087bf010e0d0419f80a0801b000409240098002019c002c0010275000e00080070add000600580070036000427a800508fa002400185bf0076165c00986af0492003402883bd0caa003c2b9839901e2005419e833b002229f44fd89a5098605843078ae71d2233bc33c8503025d0046003801b00161abc2df8011086a10dc25b84290056183c4fb8a3f18ca097c663876b06f50056003800b08fa16fc07c81a914fa12dc008400f800e002c0008009000a00ec00984f50d5e0924001847d001a1e842ff8ea9247100360058007003613d435785bf0b2e004c2f3877f001a01840118573040208ec0078a7d1456269451b80f90eba40ec66d8771067a0cec28182cd08c211d41bd400f800e002c2df8011086a10dc25b81d3067a0cec0158b1f144e28bc6688c651a521dc4a6c837a801b002c00d877f0d5e108c04a8a7d14fe29dc5158a3701f20b2c4c481a10eba37e49938341039d00160058007000616fc000800905e2018421187090076004c27a80110d5e29dc0d191bd01fe0012004c1270007002c00380010076004c27a800308fa002489585730d5e092400a8add077a179c078823b073a197c003857300c2027c5ab89ab01ed00260058007000611f4000803b09ea17943b486a9089e00342f3877f0012) (q (ReplayFast.packedGroup 2 0x179a001c003000e15cc401811d1cba027c51a849102462904013400d800a003412b8049002201c49848c6e80230004003800b0006003c00284f502ba00242cb88030d1a018404f81a301f201ac0f08a7714860a5c1498087028615a4014400f800600040058007000a13d40ae80090b2e200c34680230232) (ReplayFast.packedGroup 0 0x205040058007000200242cb868d000a05740078003001a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h41 h42 h50 h51 h58 h59 h64 h115 h122
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3715,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1451,Z4130,Z1451,Z1451⟩,Z2059⟩,⟨⟨(R u7 Z287 7),(R (R Z3103 u123 123) u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z996,Z3878,Z996,Z996⟩,Z1547,Z2276⟩,⟨⟨Z503,Z3321,Z503,Z503⟩,⟨(R u71 Z1152 71),Z3959,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u42 Z1698 42),Z2410⟩,⟨⟨(R Z628 u69 69),Z3519,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1365,Z4036,Z1365,Z1365⟩,Z1889,(R u51 Z2652 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2836,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u50 Z863 50),Z3760,(R u50 Z863 50),(R u50 Z863 50)⟩,⟨Z1484,Z4161,Z1484,Z1484⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u64 Z3172 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3902,Z1035,Z1035⟩,Z1573,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z537,Z3373,Z537,Z537⟩,⟨Z1198,Z3979,Z1198,Z1198⟩,(R u51 Z1754 51),Z2432⟩,⟨⟨(R u70 Z674 70),Z3572,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z4058,Z1385,Z1385⟩,(R u70 Z1935 70),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z913 51),Z3803,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1507,(R u42 Z2226 42)⟩,⟨⟨(R u65 Z399 65),Z3257,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1071 6),Z3920,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1601,Z2357⟩,⟨⟨Z565,Z3422,Z565,Z565⟩,⟨(R u57 Z1235 57),Z3997,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1821,Z2472⟩,⟨⟨(R u71 Z717 71),Z3610,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1407,Z4077,Z1407,Z1407⟩,(R u7 Z1973 7),Z2736⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2911 u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z959,Z3841,Z959,Z959⟩,Z1526,Z2242⟩,⟨⟨(R Z469 u106 106),(R u64 Z3275 64),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1105,Z3941,Z1105,Z1105⟩,(R Z1636 u128 128),Z2386⟩,⟨⟨Z587,Z3470,Z587,Z587⟩,⟨Z1312,Z4017,Z1312,Z1312⟩,Z1849,(R (R u50 (R Z2565 u49 49) 50) u58 58)⟩,⟨⟨Z769,Z3661,Z769,Z769⟩,⟨Z1423,Z4099,Z1423,Z1423⟩,Z2011,(R u50 Z2766 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u51 Z2811 51),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3721,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1456,Z4136,Z1456,Z1456⟩,(R u42 Z2130 42)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3112 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z3883,Z1001,Z1001⟩,Z1558,(R Z2299 u41 41)⟩,⟨⟨Z510,Z3327,Z510,Z510⟩,⟨Z1158,Z3963,Z1158,Z1158⟩,(R u50 (R u42 Z1707 42) 50),Z2414⟩,⟨⟨(R u6 Z641 6),Z3531,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1373 u123 123),Z4043,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1900 u69 69),(R u51 Z2656 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2847,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3776,Z882,Z882⟩,⟨Z1488,Z4165,Z1488,Z1488⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 Z3201 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1043,Z3906,Z1043,Z1043⟩,Z1579,Z2332⟩,⟨⟨Z551,Z3380,Z551,Z551⟩,⟨Z1207,Z3983,Z1207,Z1207⟩,Z1768,(R u64 Z2438 64)⟩,⟨⟨Z682,Z3578,Z682,Z682⟩,⟨Z1389,Z4062,Z1389,Z1389⟩,(R u70 Z1944 70),(R (R Z2696 u114 114) u115 115)⟩⟩,⟨⟨⟨Z161,Z2891,Z161,Z161⟩,⟨Z926,Z3810,Z926,Z926⟩,Z1511,Z2230⟩,⟨⟨Z424,(R (R Z3261 u125 125) u128 128),Z424,Z424⟩,⟨(R u6 Z1077 6),Z3924,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1614,Z2365⟩,⟨⟨Z570,Z3432,Z570,Z570⟩,⟨Z1272,Z4005,Z1272,Z1272⟩,Z1828,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z726 71),Z3616,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1411,Z4082,Z1411,Z1411⟩,Z1979,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z976,Z3860,Z976,Z976⟩,Z1534,Z2256⟩,⟨⟨Z477,(R u64 Z3279 64),Z477,Z477⟩,⟨(R u7 Z1120 7),Z3945,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1640,Z2390⟩,⟨⟨Z599,Z3488,Z599,Z599⟩,⟨Z1325,Z4022,Z1325,Z1325⟩,Z1860,(R u51 Z2604 51)⟩,⟨⟨Z777,Z3668,Z777,Z777⟩,⟨Z1428,Z4104,Z1428,Z1428⟩,Z2034,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u51 Z2818 51),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3735,Z845,Z845⟩,⟨(R (R Z1476 u89 89) u125 125),Z4142,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R u42 (R Z2140 u41 41) 42) u58 58)⟩,⟨⟨(R u71 Z308 71),(R u57 Z3122 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1008,Z3890,Z1008,Z1008⟩,Z1564,Z2304⟩,⟨⟨Z522,Z3335,Z522,Z522⟩,⟨Z1184,Z3971,Z1184,Z1184⟩,(R (R Z1743 u106 106) u114 114),Z2419⟩,⟨⟨(R u6 Z653 6),Z3555,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1377,Z4047,Z1377,Z1377⟩,(R u6 Z1909 6),(R u50 Z2660 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2856,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z897 u114 114),Z3783,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1493,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z368,(R (R Z3208 u125 125) u128 128),Z368,Z368⟩,⟨(R Z1053 u69 69),Z3910,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1586,(R u42 Z2336 42)⟩,⟨⟨Z555,Z3386,Z555,Z555⟩,⟨(R u57 Z1220 57),Z3987,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1783,(R u64 Z2449 64)⟩,⟨⟨(R u7 Z697 7),Z3593,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z4067,Z1393,Z1393⟩,(R u70 Z1950 70),Z2704⟩⟩,⟨⟨⟨Z187,Z2898,Z187,Z187⟩,⟨(R Z948 u115 115),Z3828,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1516,(R u42 Z2234 42)⟩,⟨⟨Z433,(R u64 Z3267 64),Z433,Z433⟩,⟨(R u70 Z1091 70),Z3932,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1619,(R Z2377 u106 106)⟩,⟨⟨Z575,Z3439,Z575,Z575⟩,⟨Z1283,Z4009,Z1283,Z1283⟩,Z1835,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z732 71),Z3644,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1415,Z4088,Z1415,Z1415⟩,(R u71 Z1994 71),(R u50 Z2754 50)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 Z3069 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z3864,Z982,Z982⟩,Z1538,Z2266⟩,⟨⟨Z484,(R u64 Z3283 64),Z484,Z484⟩,⟨(R u7 Z1129 7),Z3949,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1661 u41 41) u49 49),Z2395⟩,⟨⟨Z610,Z3501,Z610,Z610⟩,⟨Z1336,Z4028,Z1336,Z1336⟩,(R Z1875 u5 5),(R (R u51 (R Z2618 u49 49) 51) u59 59)⟩,⟨⟨Z786,Z3690,Z786,Z786⟩,⟨Z1434,Z4110,Z1434,Z1434⟩,Z2040,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u51 Z2823 51),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 Z854 50),Z3749,(R u50 Z854 50),(R u50 Z854 50)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4146,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2170⟩,⟨⟨(R u71 Z312 71),(R u64 Z3160 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z3898,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1569,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z529,Z3351,Z529,Z529⟩,⟨Z1191,Z3975,Z1191,Z1191⟩,Z1748,Z2424⟩,⟨⟨(R u70 Z667 70),Z3566,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4051,Z1381,Z1381⟩,(R u6 Z1920 6),Z2665⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u51 Z905 51),Z3789,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1499,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),(R u64 Z3220 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z3914,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u64 Z1594 64),(R u42 Z2342 42)⟩,⟨⟨Z560,Z3410,Z560,Z560⟩,⟨(R u57 Z1229 57),Z3991,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1799,Z2463⟩,⟨⟨(R u7 Z704 7),Z3601,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1403,Z4073,Z1403,Z1403⟩,(R u7 Z1962 7),(R Z2725 u49 49)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2907 u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z953,Z3835,Z953,Z953⟩,Z1520,(R u42 Z2238 42)⟩,⟨⟨Z442,(R u64 Z3271 64),Z442,Z442⟩,⟨(R u70 Z1099 70),Z3936,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1627,Z2382⟩,⟨⟨Z579,Z3446,Z579,Z579⟩,⟨(R Z1292 u58 58),Z4013,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1842,(R u50 Z2557 50)⟩,⟨⟨Z751,Z3653,Z751,Z751⟩,⟨Z1419,Z4093,Z1419,Z1419⟩,(R u71 Z2002 71),(R u50 Z2760 50)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3092 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3874,Z990,Z990⟩,Z1543,(R Z2271 u106 106)⟩,⟨⟨Z493,Z3317,Z493,Z493⟩,⟨(R u71 Z1144 71),Z3953,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1687 u105 105) u113 113),Z2401⟩,⟨⟨Z618,Z3509,Z618,Z618⟩,⟨(R Z1346 u59 59),Z4032,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1881,(R u51 (R u50 Z2648 50) 51)⟩,⟨⟨Z792,Z3708,Z792,Z792⟩,⟨Z1442,Z4124,Z1442,Z1442⟩,Z2048,(R Z2801 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u51 Z2807 51),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3716,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1452,Z4131,Z1452,Z1452⟩,Z2060⟩,⟨⟨(R u7 Z292 7),(R u57 Z3106 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z998,Z3880,Z998,Z998⟩,Z1549,Z2278⟩,⟨⟨Z504,Z3322,Z504,Z504⟩,⟨(R u71 Z1153 71),Z3960,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u50 (R u42 Z1701 42) 50),Z2411⟩,⟨⟨(R Z631 u69 69),Z3521,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4038,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1890,(R u51 Z2653 51)⟩⟩,⟨⟨⟨Z35,Z2840,Z35,Z35⟩,⟨Z866,Z3762,Z866,Z866⟩,⟨Z1485,Z4162,Z1485,Z1485⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u64 Z3173 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1037,Z3903,Z1037,Z1037⟩,Z1575,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z548,Z3375,Z548,Z548⟩,⟨Z1200,Z3980,Z1200,Z1200⟩,(R u51 Z1758 51),Z2433⟩,⟨⟨(R u70 Z676 70),Z3574,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1386,Z4059,Z1386,Z1386⟩,(R u70 Z1938 70),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2886,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z916 51),Z3805,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1508,(R u42 Z2227 42)⟩,⟨⟨(R u65 Z405 65),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z3921,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u64 Z1603 64),Z2358⟩,⟨⟨Z566,Z3424,Z566,Z566⟩,⟨Z1237,Z3998,Z1237,Z1237⟩,Z1823,Z2474⟩,⟨⟨(R u71 Z720 71),Z3613,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u7 Z1976 7),Z2742⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2925 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z965,Z3854,Z965,Z965⟩,Z1528,Z2243⟩,⟨⟨(R Z472 u106 106),(R u64 Z3276 64),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1110,Z3942,Z1110,Z1110⟩,(R Z1637 u128 128),Z2387⟩,⟨⟨Z590,Z3477,Z590,Z590⟩,⟨(R u122 Z1314 122),Z4018,(R u122 Z1314 122),(R u122 Z1314 122)⟩,Z1850,(R (R u50 (R Z2566 u49 49) 50) u58 58)⟩,⟨⟨Z771,Z3663,Z771,Z771⟩,⟨Z1424,Z4100,Z1424,Z1424⟩,Z2019,(R u50 Z2770 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u51 Z2812 51),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3722,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1457,Z4137,Z1457,Z1457⟩,(R u42 Z2132 42)⟩,⟨⟨(R u71 Z301 71),(R u57 Z3116 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z3884,Z1002,Z1002⟩,Z1561,Z2300⟩,⟨⟨Z516,Z3328,Z516,Z516⟩,⟨Z1163,Z3964,Z1163,Z1163⟩,(R u50 (R u42 Z1710 42) 50),Z2415⟩,⟨⟨(R u6 Z648 6),Z3545,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4044,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R Z1901 u69 69),(R u51 Z2657 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2853 u115 115),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z894 u114 114),Z3778,(R Z894 u114 114),(R Z894 u114 114)⟩,⟨Z1490,Z4166,Z1490,Z1490⟩,Z2203⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 Z3202 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1045,Z3907,Z1045,Z1045⟩,Z1581,Z2333⟩,⟨⟨Z552,Z3382,Z552,Z552⟩,⟨Z1210,Z3984,Z1210,Z1210⟩,Z1773,(R u64 Z2441 64)⟩,⟨⟨Z686,Z3579,Z686,Z686⟩,⟨Z1390,Z4063,Z1390,Z1390⟩,(R u70 Z1946 70),(R (R Z2697 u114 114) u115 115)⟩⟩,⟨⟨⟨Z162,Z2892,Z162,Z162⟩,⟨Z929,Z3816,Z929,Z929⟩,Z1512,Z2231⟩,⟨⟨(R u42 Z425 42),(R (R Z3263 u123 123) u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨Z1079,Z3929,Z1079,Z1079⟩,Z1615,Z2369⟩,⟨⟨Z571,Z3433,Z571,Z571⟩,⟨Z1274,Z4006,Z1274,Z1274⟩,Z1830,Z2483⟩,⟨⟨(R u71 Z727 71),Z3619,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1412,Z4085,Z1412,Z1412⟩,(R u71 Z1988 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z977,Z3861,Z977,Z977⟩,Z1535,Z2257⟩,⟨⟨Z478,(R u64 Z3280 64),Z478,Z478⟩,⟨(R u7 Z1122 7),Z3946,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u1 Z1644 1),Z2392⟩,⟨⟨(R Z601 u5 5),Z3489,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1328,Z4023,Z1328,Z1328⟩,Z1866,(R u51 Z2613 51)⟩,⟨⟨Z778,Z3670,Z778,Z778⟩,⟨Z1430,Z4105,Z1430,Z1430⟩,Z2035,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u51 Z2819 51),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3737,Z847,Z847⟩,⟨(R (R Z1477 u89 89) u125 125),Z4143,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R u42 (R Z2141 u41 41) 42) u58 58)⟩,⟨⟨(R u71 Z309 71),(R u57 Z3123 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1013,Z3895,Z1013,Z1013⟩,Z1565,Z2306⟩,⟨⟨Z525,Z3337,Z525,Z525⟩,⟨Z1186,Z3972,Z1186,Z1186⟩,(R (R Z1744 u106 106) u114 114),Z2420⟩,⟨⟨Z656,Z3560,Z656,Z656⟩,⟨Z1378,Z4048,Z1378,Z1378⟩,(R u6 Z1912 6),(R u50 Z2661 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z2857 u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3784,Z898,Z898⟩,Z1494,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z370 1),Z3211,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1056 u69 69),Z3911,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1587,Z2339⟩,⟨⟨Z557,Z3388,Z557,Z557⟩,⟨(R u57 Z1223 57),Z3988,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1795 u115 115),Z2450⟩,⟨⟨(R u7 Z700 7),Z3596,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1394,Z4068,Z1394,Z1394⟩,(R u70 Z1951 70),Z2710⟩⟩,⟨⟨⟨Z188,Z2901,Z188,Z188⟩,⟨(R Z949 u115 115),Z3829,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1517,(R u42 Z2235 42)⟩,⟨⟨(R u42 Z434 42),(R u64 Z3268 64),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1093 70),Z3933,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1621,(R Z2378 u106 106)⟩,⟨⟨Z576,Z3441,Z576,Z576⟩,⟨Z1286,Z4010,Z1286,Z1286⟩,Z1837,(R Z2487 u128 128)⟩,⟨⟨Z735,Z3645,Z735,Z735⟩,⟨Z1416,Z4089,Z1416,Z1416⟩,(R u71 Z1997 71),Z2755⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u64 Z3070 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z983,Z3866,Z983,Z983⟩,Z1539,Z2267⟩,⟨⟨Z486,(R u64 Z3284 64),Z486,Z486⟩,⟨(R u7 Z1130 7),Z3950,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z612,Z3503,Z612,Z612⟩,⟨Z1339,Z4029,Z1339,Z1339⟩,(R Z1876 u5 5),(R (R u51 Z2619 51) u59 59)⟩,⟨⟨Z787,Z3691,Z787,Z787⟩,⟨Z1436,Z4111,Z1436,Z1436⟩,Z2042,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u51 Z2824 51),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3756,Z856,Z856⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,Z2175⟩,⟨⟨(R u71 Z313 71),Z3166,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z3899,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1570,(R Z2324 u105 105)⟩,⟨⟨Z530,Z3352,Z530,Z530⟩,⟨Z1193,Z3976,Z1193,Z1193⟩,(R u51 Z1749 51),Z2425⟩,⟨⟨(R u70 Z668 70),Z3568,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z4053,Z1382,Z1382⟩,(R u6 Z1923 6),Z2667⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z907 51),Z3791,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1500,Z2223⟩,⟨⟨(R u1 Z382 1),(R u64 Z3221 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z3915,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1595,(R u42 Z2346 42)⟩,⟨⟨Z561,Z3412,Z561,Z561⟩,⟨(R u57 Z1231 57),Z3992,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1800,Z2465⟩,⟨⟨(R u7 Z706 7),Z3602,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1404,Z4074,Z1404,Z1404⟩,(R u7 Z1965 7),(R Z2726 u49 49)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2908,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z3837,Z954,Z954⟩,Z1522,(R u42 Z2239 42)⟩,⟨⟨Z448,(R u64 Z3272 64),Z448,Z448⟩,⟨(R u70 Z1100 70),Z3937,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1630,Z2383⟩,⟨⟨Z580,Z3451,Z580,Z580⟩,⟨(R Z1293 u58 58),Z4014,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1846,(R u50 Z2560 50)⟩,⟨⟨Z758,Z3654,Z758,Z758⟩,⟨Z1420,Z4094,Z1420,Z1420⟩,(R u71 Z2003 71),Z2762⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3093 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z992,Z3875,Z992,Z992⟩,Z1544,(R Z2272 u106 106)⟩,⟨⟨Z495,Z3318,Z495,Z495⟩,⟨(R u71 Z1146 71),Z3954,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1693,Z2404⟩,⟨⟨Z622,Z3512,Z622,Z622⟩,⟨(R Z1347 u59 59),Z4033,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1883,(R u51 (R u50 Z2649 50) 51)⟩,⟨⟨(R u1 Z795 1),Z3710,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1445,Z4127,Z1445,Z1445⟩,Z2049,(R Z2802 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z809 1),Z3718,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1453,Z4132,Z1453,Z1453⟩,Z2061⟩,⟨⟨(R u7 Z293 7),(R u57 Z3110 57),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z999,Z3881,Z999,Z999⟩,Z1550,Z2285⟩,⟨⟨Z506,Z3323,Z506,Z506⟩,⟨(R u71 Z1155 71),Z3961,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u42 Z1704 42),Z2412⟩,⟨⟨Z633,Z3522,Z633,Z633⟩,⟨(R (R Z1371 u89 89) u123 123),Z4039,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1892,(R u51 Z2654 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2841,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3763,Z872,Z872⟩,⟨Z1486,Z4163,Z1486,Z1486⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 Z3174 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1039,Z3904,Z1039,Z1039⟩,Z1576,Z2329⟩,⟨⟨Z549,Z3376,Z549,Z549⟩,⟨Z1202,Z3981,Z1202,Z1202⟩,(R u51 Z1760 51),Z2434⟩,⟨⟨(R u70 Z677 70),Z3575,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1387,Z4060,Z1387,Z1387⟩,(R u70 Z1940 70),(R (R Z2694 u114 114) u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2888,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z919,Z3806,Z919,Z919⟩,Z1509,Z2228⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1074 6),Z3922,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u64 Z1607 64),Z2359⟩,⟨⟨Z567,Z3425,Z567,Z567⟩,⟨Z1269,Z3999,Z1269,Z1269⟩,Z1824,Z2476⟩,⟨⟨(R u71 Z721 71),Z3614,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1409,Z4080,Z1409,Z1409⟩,(R u7 Z1977 7),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z973,Z3858,Z973,Z973⟩,Z1532,Z2254⟩,⟨⟨(R Z473 u106 106),(R u64 Z3277 64),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1113 7),Z3943,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1638 u128 128),Z2388⟩,⟨⟨Z592,Z3481,Z592,Z592⟩,⟨(R Z1316 u89 89),Z4019,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1851,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z772,Z3665,Z772,Z772⟩,⟨Z1425,Z4101,Z1425,Z1425⟩,Z2028,(R u50 Z2771 50)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u51 Z2813 51),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3724,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1462,Z4138,Z1462,Z1462⟩,(R u42 Z2135 42)⟩,⟨⟨(R u71 Z302 71),(R u57 Z3117 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z3887,Z1003,Z1003⟩,Z1562,(R Z2301 u41 41)⟩,⟨⟨Z519,Z3331,Z519,Z519⟩,⟨Z1174,Z3969,Z1174,Z1174⟩,Z1720,Z2416⟩,⟨⟨(R u6 Z650 6),Z3546,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1375,Z4045,Z1375,Z1375⟩,(R Z1902 u69 69),(R u50 Z2658 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2854 u115 115),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z895 u114 114),Z3780,(R Z895 u114 114),(R Z895 u114 114)⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,Z2205⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 Z3203 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1048,Z3908,Z1048,Z1048⟩,Z1584,(R u42 Z2334 42)⟩,⟨⟨Z553,Z3384,Z553,Z553⟩,⟨Z1212,Z3985,Z1212,Z1212⟩,Z1774,Z2442⟩,⟨⟨(R u7 Z691 7),Z3589,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1391,Z4064,Z1391,Z1391⟩,(R u70 Z1947 70),Z2700⟩⟩,⟨⟨⟨Z163,Z2895,Z163,Z163⟩,⟨Z935,Z3817,Z935,Z935⟩,Z1513,Z2232⟩,⟨⟨(R u42 Z428 42),(R u64 Z3265 64),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1086 70),Z3930,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1616,Z2371⟩,⟨⟨Z572,Z3436,Z572,Z572⟩,⟨Z1275,Z4007,Z1275,Z1275⟩,Z1831,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z729 71),Z3620,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1413,Z4086,Z1413,Z1413⟩,(R u71 Z1991 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R (R Z2998 u106 106) u114 114) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z3862,Z978,Z978⟩,Z1536,Z2258⟩,⟨⟨Z480,(R u64 Z3281 64),Z480,Z480⟩,⟨(R u7 Z1124 7),Z3947,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u1 Z1647 1),Z2393⟩,⟨⟨(R Z602 u5 5),Z3491,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1330,Z4024,Z1330,Z1330⟩,Z1869,(R (R u51 (R Z2615 u49 49) 51) u59 59)⟩,⟨⟨Z781,Z3680,Z781,Z781⟩,⟨Z1431,Z4108,Z1431,Z1431⟩,Z2038,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2820,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u50 Z849 50),Z3739,(R u50 Z849 50),(R u50 Z849 50)⟩,⟨(R Z1478 u125 125),Z4144,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R u42 (R Z2142 u41 41) 42) u58 58)⟩,⟨⟨(R u71 Z310 71),(R u57 Z3124 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z3896,Z1019,Z1019⟩,Z1566,Z2311⟩,⟨⟨Z526,Z3339,Z526,Z526⟩,⟨Z1187,Z3973,Z1187,Z1187⟩,(R (R Z1745 u106 106) u114 114),Z2421⟩,⟨⟨(R u70 Z661 70),Z3563,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1379,Z4049,Z1379,Z1379⟩,(R u6 Z1915 6),(R u50 Z2662 50)⟩⟩,⟨⟨⟨Z88,(R Z2858 u115 115),Z88,Z88⟩,⟨Z900,Z3786,Z900,Z900⟩,Z1496,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z373 1),(R u64 Z3213 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1057,Z3912,Z1057,Z1057⟩,Z1589,(R u42 Z2340 42)⟩,⟨⟨Z558,Z3390,Z558,Z558⟩,⟨(R u57 Z1225 57),Z3989,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1797 u115 115),Z2457⟩,⟨⟨(R u7 Z701 7),Z3598,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1395,Z4069,Z1395,Z1395⟩,Z1952,(R Z2721 u49 49)⟩⟩,⟨⟨⟨Z189,Z2904,Z189,Z189⟩,⟨(R Z950 u115 115),Z3830,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1518,(R u42 Z2236 42)⟩,⟨⟨(R u42 Z437 42),(R u64 Z3269 64),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u70 Z1095 70),Z3934,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1624,(R Z2380 u106 106)⟩,⟨⟨Z577,Z3443,Z577,Z577⟩,⟨Z1290,Z4011,Z1290,Z1290⟩,Z1839,(R u50 Z2553 50)⟩,⟨⟨Z739,Z3651,Z739,Z739⟩,⟨Z1417,Z4090,Z1417,Z1417⟩,(R u71 Z1999 71),(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u64 Z3071 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3868,Z984,Z984⟩,Z1540,Z2268⟩,⟨⟨Z487,(R u64 Z3286 64),Z487,Z487⟩,⟨(R u71 Z1139 71),Z3951,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z613,Z3505,Z613,Z613⟩,⟨(R Z1344 u59 59),Z4030,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z1877 u5 5),(R (R u51 (R Z2620 u49 49) 51) u59 59)⟩,⟨⟨Z789,Z3696,Z789,Z789⟩,⟨Z1439,Z4112,Z1439,Z1439⟩,Z2043,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2834,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z858 50),Z3757,(R u50 Z858 50),(R u50 Z858 50)⟩,⟨Z1482,Z4159,Z1482,Z1482⟩,Z2179⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3167,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3900,Z1032,Z1032⟩,Z1571,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z533,Z3353,Z533,Z533⟩,⟨Z1194,Z3977,Z1194,Z1194⟩,Z1751,Z2427⟩,⟨⟨(R u70 Z670 70),Z3569,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4054,Z1383,Z1383⟩,(R u6 Z1924 6),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u64 Z2868 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z3792,Z909,Z909⟩,Z1502,(R u42 Z2224 42)⟩,⟨⟨(R Z391 u41 41),Z3226,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u6 Z1067 6),Z3916,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u64 Z1596 64),(R u42 Z2348 42)⟩,⟨⟨Z563,Z3415,Z563,Z563⟩,⟨(R u57 Z1232 57),Z3995,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1808,Z2468⟩,⟨⟨Z709,Z3603,Z709,Z709⟩,⟨Z1405,Z4075,Z1405,Z1405⟩,(R u7 Z1967 7),Z2729⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2909 u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z955,Z3839,Z955,Z955⟩,Z1523,Z2240⟩,⟨⟨Z450,(R u64 Z3273 64),Z450,Z450⟩,⟨(R u70 Z1102 70),Z3938,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1634,Z2384⟩,⟨⟨Z583,Z3467,Z583,Z583⟩,⟨(R Z1294 u58 58),Z4015,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1847,(R (R u50 (R Z2562 u49 49) 50) u58 58)⟩,⟨⟨Z761,Z3656,Z761,Z761⟩,⟨Z1421,Z4097,Z1421,Z1421⟩,(R u71 Z2004 71),(R u50 Z2764 50)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3094 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z994,Z3876,Z994,Z994⟩,Z1545,(R Z2273 u106 106)⟩,⟨⟨Z496,Z3319,Z496,Z496⟩,⟨(R u71 Z1148 71),Z3955,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u42 Z1695 42),Z2406⟩,⟨⟨Z625,Z3515,Z625,Z625⟩,⟨(R Z1348 u59 59),Z4034,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z1884,(R u51 (R u50 Z2650 50) 51)⟩,⟨⟨(R u1 Z798 1),Z3712,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1448,Z4128,Z1448,Z1448⟩,Z2051,(R Z2804 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2810,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z814 u49 49),Z3719,(R Z814 u49 49),(R Z814 u49 49)⟩,⟨Z1454,Z4135,Z1454,Z1454⟩,(R u42 Z2128 42)⟩,⟨⟨(R u7 Z295 7),(R u57 Z3111 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z3882,Z1000,Z1000⟩,Z1553,(R Z2297 u41 41)⟩,⟨⟨Z507,Z3324,Z507,Z507⟩,⟨(R u71 Z1156 71),Z3962,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u50 Z1705 50),Z2413⟩,⟨⟨(R u6 Z638 6),Z3524,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4040,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1895,(R u51 Z2655 51)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2846,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3775,Z873,Z873⟩,⟨Z1487,Z4164,Z1487,Z1487⟩,(R Z2195 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3183 u58 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3905,Z1041,Z1041⟩,Z1578,(R u42 Z2330 42)⟩,⟨⟨Z550,Z3378,Z550,Z550⟩,⟨Z1204,Z3982,Z1204,Z1204⟩,(R u51 Z1763 51),Z2435⟩,⟨⟨(R u70 Z679 70),Z3577,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1388,Z4061,Z1388,Z1388⟩,(R u70 Z1941 70),(R (R Z2695 u114 114) u115 115)⟩⟩,⟨⟨⟨Z141,Z2889,Z141,Z141⟩,⟨Z925,Z3808,Z925,Z925⟩,Z1510,Z2229⟩,⟨⟨Z421,(R (R (R Z3260 u123 123) u125 125) u128 128),Z421,Z421⟩,⟨(R u6 Z1076 6),Z3923,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1608,Z2363⟩,⟨⟨Z569,Z3427,Z569,Z569⟩,⟨Z1271,Z4000,Z1271,Z1271⟩,Z1825,Z2479⟩,⟨⟨(R u71 Z723 71),Z3615,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1410,Z4081,Z1410,Z1410⟩,(R u7 Z1978 7),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u122 (R u121 Z2973 121) 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z975,Z3859,Z975,Z975⟩,Z1533,Z2255⟩,⟨⟨Z474,(R u64 Z3278 64),Z474,Z474⟩,⟨(R u7 Z1116 7),Z3944,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1639 u128 128),Z2389⟩,⟨⟨Z596,Z3486,Z596,Z596⟩,⟨Z1322,Z4020,Z1322,Z1322⟩,Z1852,(R u51 Z2600 51)⟩,⟨⟨Z775,Z3666,Z775,Z775⟩,⟨Z1427,Z4103,Z1427,Z1427⟩,Z2033,Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u51 Z2817 51),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3733,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1468,Z4139,Z1468,Z1468⟩,(R (R u42 (R Z2138 u41 41) 42) u58 58)⟩,⟨⟨(R u71 Z303 71),(R u57 Z3118 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z3888,Z1004,Z1004⟩,Z1563,(R Z2302 u41 41)⟩,⟨⟨Z521,Z3333,Z521,Z521⟩,⟨Z1181,Z3970,Z1181,Z1181⟩,(R Z1742 u114 114),Z2418⟩,⟨⟨(R u6 Z651 6),Z3551,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1376,Z4046,Z1376,Z1376⟩,Z1905,(R u50 Z2659 50)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2855 u115 115),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z896 u114 114),Z3782,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1492,Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3204,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z3909,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1585,(R u42 Z2335 42)⟩,⟨⟨Z554,Z3385,Z554,Z554⟩,⟨Z1214,Z3986,Z1214,Z1214⟩,Z1777,(R u64 Z2443 64)⟩,⟨⟨(R u7 Z695 7),Z3591,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1392,Z4065,Z1392,Z1392⟩,(R u70 Z1949 70),Z2703⟩⟩,⟨⟨⟨Z164,Z2897,Z164,Z164⟩,⟨(R Z947 u115 115),Z3823,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1514,Z2233⟩,⟨⟨(R u42 Z431 42),(R u64 Z3266 64),(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u70 Z1089 70),Z3931,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1618,(R Z2376 u106 106)⟩,⟨⟨Z574,Z3437,Z574,Z574⟩,⟨Z1277,Z4008,Z1277,Z1277⟩,Z1833,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z730 71),Z3629,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1414,Z4087,Z1414,Z1414⟩,(R u71 Z1993 71),Z2753⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3052,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3863,Z981,Z981⟩,Z1537,Z2259⟩,⟨⟨Z481,(R u64 Z3282 64),Z481,Z481⟩,⟨(R u7 Z1127 7),Z3948,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u1 Z1653 1),Z2394⟩,⟨⟨Z609,Z3496,Z609,Z609⟩,⟨Z1334,Z4027,Z1334,Z1334⟩,(R Z1874 u5 5),(R (R u51 (R Z2616 u49 49) 51) u59 59)⟩,⟨⟨Z784,Z3689,Z784,Z784⟩,⟨Z1433,Z4109,Z1433,Z1433⟩,Z2039,Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z850,Z3741,Z850,Z850⟩,⟨(R (R Z1479 u89 89) u125 125),Z4145,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R u42 Z2143 42) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3158,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z3897,Z1022,Z1022⟩,Z1567,Z2317⟩,⟨⟨Z527,Z3341,Z527,Z527⟩,⟨Z1190,Z3974,Z1190,Z1190⟩,Z1746,Z2422⟩,⟨⟨(R u70 Z664 70),Z3564,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4050,Z1380,Z1380⟩,(R u6 Z1918 6),(R u50 Z2663 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u51 Z902 51),Z3787,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1497,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z376 1),(R u64 Z3219 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1060 6),Z3913,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u64 Z1591 64),(R u42 Z2341 42)⟩,⟨⟨Z559,Z3408,Z559,Z559⟩,⟨(R u57 Z1226 57),Z3990,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1798 u115 115),Z2462⟩,⟨⟨(R u7 Z703 7),Z3599,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1402,Z4072,Z1402,Z1402⟩,Z1958,(R Z2722 u49 49)⟩⟩,⟨⟨⟨Z190,(R Z2906 u128 128),Z190,Z190⟩,⟨Z951,Z3833,Z951,Z951⟩,Z1519,(R u42 Z2237 42)⟩,⟨⟨(R u42 Z440 42),(R u64 Z3270 64),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u70 Z1097 70),Z3935,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1625,(R Z2381 u106 106)⟩,⟨⟨Z578,Z3445,Z578,Z578⟩,⟨(R Z1291 u58 58),Z4012,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1841,(R u50 Z2554 50)⟩,⟨⟨Z745,Z3652,Z745,Z745⟩,⟨Z1418,Z4092,Z1418,Z1418⟩,(R u71 Z2000 71),(R u50 Z2759 50)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3076 u58 58) u59 59),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3873,Z986,Z986⟩,Z1541,Z2269⟩,⟨⟨Z490,(R u64 Z3290 64),Z490,Z490⟩,⟨(R u71 Z1142 71),Z3952,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u65 Z1679 65),Z2399⟩,⟨⟨Z616,Z3508,Z616,Z616⟩,⟨(R Z1345 u59 59),Z4031,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1880,Z2647⟩,⟨⟨Z790,Z3707,Z790,Z790⟩,⟨Z1440,Z4123,Z1440,Z1440⟩,Z2045,(R Z2800 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 Z860 50),Z3759,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨Z1483,Z4160,Z1483,Z1483⟩,Z2188⟩,⟨⟨Z315,Z3168,Z315,Z315⟩,⟨Z1034,Z3901,Z1034,Z1034⟩,Z1572,(R Z2326 u125 125)⟩,⟨⟨Z534,Z3372,Z534,Z534⟩,⟨Z1196,Z3978,Z1196,Z1196⟩,(R u51 Z1752 51),Z2430⟩,⟨⟨(R u70 Z673 70),Z3570,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z4055,Z1384,Z1384⟩,(R u6 Z1925 6),Z2691⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u64 Z2876 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z911 51),Z3801,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1505,(R u42 Z2225 42)⟩,⟨⟨(R u65 Z396 65),(R Z3237 u59 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z3919,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u64 Z1597 64),Z2353⟩,⟨⟨Z564,Z3417,Z564,Z564⟩,⟨(R u57 Z1234 57),Z3996,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1820,Z2470⟩,⟨⟨(R u71 Z714 71),Z3606,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1406,Z4076,Z1406,Z1406⟩,(R u7 Z1971 7),Z2730⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2910 u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z958,Z3840,Z958,Z958⟩,Z1525,Z2241⟩,⟨⟨Z459,(R u64 Z3274 64),Z459,Z459⟩,⟨(R u70 Z1103 70),Z3940,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1635 u128 128),Z2385⟩,⟨⟨Z586,Z3469,Z586,Z586⟩,⟨(R Z1295 u58 58),Z4016,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1848,(R (R u50 (R Z2563 u49 49) 50) u58 58)⟩,⟨⟨Z763,Z3658,Z763,Z763⟩,⟨Z1422,Z4098,Z1422,Z1422⟩,Z2005,(R u50 Z2765 50)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3098,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,Z3877,Z995,Z995⟩,Z1546,(R Z2275 u106 106)⟩,⟨⟨Z500,Z3320,Z500,Z500⟩,⟨(R u71 Z1150 71),Z3956,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u50 Z1696 50),Z2409⟩,⟨⟨(R Z627 u69 69),Z3517,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1354,Z4035,Z1354,Z1354⟩,Z1886,(R u51 (R u50 Z2651 50) 51)⟩,⟨⟨(R u1 Z800 1),Z3713,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1450,Z4129,Z1450,Z1450⟩,Z2054,(R Z2805 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
