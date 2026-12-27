import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12819226791) (lf 8120967253) (lf 3342701)) (node (lf 1712273) (lf 104466222637226) (lf 1603340847951945764) (lf 14630838362)) (node (lf 10805813397) (lf 141300197728417) (lf 139104396091597) (lf 105564391079976)) (node (lf 56628003282983) (lf 1679437) (lf 3219847) (lf 131955623329876))) (node (node (lf 1220741) (lf 8855234388183685070992) (lf 120960977551514) (lf 3391869)) (node (lf 117108525703317) (lf 106115557187765) (lf 62129454243941) (lf 10201735192)) (node (lf 14966595743) (lf 55531042086981) (lf 13577312605488510992464) (lf 125356405981236)) (node (lf 101716168335497) (lf 8707854109071898132676) (lf 3195173) (lf 15033417824))) (node (node (lf 368645) (lf 1515577) (lf 123709890928797) (lf 14227767301)) (node (lf 2214797335) (lf 7084401006900703232156) (lf 128108474212521) (lf 15033171985)) (node (lf 123708011454621) (lf 8412670172896167501956) (lf 1040509) (lf 105565599039546)) (node (lf 102816082649251) (lf 16040845519) (lf 3391803) (lf 102816082649251))) (node (node (lf 1433745) (lf 66524279021593) (lf 15101321375) (lf 10201653272)) (node (lf 102815008776339) (lf 105565935583390) (lf 68727060930661) (lf 10200989720)) (node (lf 95119098552483) (lf 128107132035269) (lf 1153060608667254972) (lf 12885884992)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 3391829) (lf 12685025453)))) (node (node (node (lf 1204359) (lf 62126769446959) (lf 8120967241) (lf 3457393)) (node (lf 84672462880915) (lf 104466155389082) (lf 130307766132901) (lf 15301927012)) (node (lf 14832345237) (lf 9445602264933595545776) (lf 9298240007367613317292) (lf 125355600674856)) (node (lf 96218610196643) (lf 6241755205) (lf 3482023) (lf 123159932829786))) (node (node (lf 319495) (lf 1387139475112755220) (lf 105180088500219139439820828) (lf 3383707)) (node (lf 7822122132367603810436) (lf 103916399665325) (lf 66527500755017) (lf 12080783412)) (node (lf 12819095703) (lf 125907571876035) (lf 141303419363561) (lf 138550545711156)) (node (lf 128104447385737) (lf 7449747535) (lf 3178801) (lf 138553766936676))) (node (node (lf 1286289) (lf 66524279136309) (lf 139103053717661) (lf 15301640197)) (node (lf 88520954912905) (lf 9298023808193998979228) (lf 128108407095464) (lf 835601)) (node (lf 8265006124671624773776) (lf 13490512067) (lf 1040443) (lf 123157785346106)) (node (lf 837765199746654370) (lf 62128917192777) (lf 3350935) (lf 837765199746654370))) (node (node (lf 1695879) (lf 106115288604825) (lf 1843297) (lf 12080701492)) (node (lf 837756402579759250) (lf 35738356260913) (lf 16175177957) (lf 116558433779736)) (node (lf 125905692565667) (lf 1044945627757707400) (lf 1720444884026638398) (lf 119860189937736)) (node (lf 15906349229) (lf 121510330671253) (lf 3375461) (lf 15906349229)))) (node (node (node (lf 1597587) (lf 97318524526761) (lf 1794139) (lf 3408249)) (node (lf 46732801187861) (lf 35738222026781) (lf 127558718357668) (lf 16107233392)) (node (lf 2214846487) (lf 9445602263833815416992) (lf 62129856897071) (lf 11275321384)) (node (lf 26940786663461) (lf 14832738507) (lf 3244301) (lf 14630715482))) (node (node (lf 1368199) (lf 101167217803412) (lf 123709890977949) (lf 1187973)) (node (lf 30238650327059) (lf 139100906021021) (lf 62129454227529) (lf 12483436602)) (node (lf 1318945) (lf 117111747322053) (lf 132507057856721) (lf 13422362678)) (node (lf 8560081976655523119240) (lf 14027448523) (lf 3391797) (lf 16912449638))) (node (node (lf 1679517) (lf 66524279136297) (lf 69825498701915) (lf 16107217008)) (node (lf 828750302635278472) (lf 35738356211759) (lf 15906463915) (lf 983057)) (node (lf 11476983971) (lf 1646665) (lf 1711436585126035516) (lf 12483231802)) (node (lf 7315267629) (lf 132505178595529) (lf 3522881) (lf 7315267629))) (node (node (lf 927837191354318982) (lf 105565532782744) (lf 1153045214564942032) (lf 12483354682)) (node (lf 1286173) (lf 11806208974138999439392) (lf 16980484325) (lf 10201382936)) (node (lf 125906229469349) (lf 13893214411) (lf 141303419248833) (lf 131954818023496)) (node (lf 7449600047) (lf 120960574849172) (lf 3539301) (lf 7449600047)))) (node (node (node (lf 172037) (lf 106114751766697) (lf 122610245001371) (lf 3539321)) (node (lf 99516339626131) (lf 35738221977645) (lf 1612349146718330918) (lf 16912539772)) (node (lf 6375858207) (lf 13624729795) (lf 16175194287) (lf 109963242962996)) (node (lf 89464347826474012186542088) (lf 15906513101) (lf 3162383) (lf 15033221216))) (node (node (lf 7379382255801213173892) (lf 1396149973103861782) (lf 139103053766861) (lf 1089590)) (node (lf 10671546515) (lf 139101174472877) (lf 66528037642281) (lf 13422960712)) (node (lf 123705863954585) (lf 7822338331541218279556) (lf 9445818464107209818288) (lf 15301640246)) (node (lf 11745468587) (lf 14966972619) (lf 3408183) (lf 16107159664))) (node (node (lf 385041) (lf 66524279119913) (lf 15101321435) (lf 1032197)) (node (lf 120407194837147) (lf 69823216705591) (lf 130857723052202) (lf 1032209)) (node (lf 29140078370853) (lf 110514274869385) (lf 139104127525053) (lf 116561118134336)) (node (lf 11611234469) (lf 132506252353741) (lf 3162439) (lf 11611234469))) (node (node (lf 663569) (lf 105016045559979) (lf 1153045214430625952) (lf 13422878792)) (node (lf 10805813403) (lf 141300197744825) (lf 16980484269) (lf 10201579544)) (node (lf 8412526037914533249156) (lf 13893198019) (lf 141303352131776) (lf 119860995244116)) (node (lf 16040468655) (lf 1826967) (lf 3457383) (lf 16040468655))))) (node (node (node (node (lf 1204357) (lf 16040452263) (lf 6510256153) (lf 3285391)) (node (lf 10134659219) (lf 104466222637210) (lf 1603338648727093284) (lf 15033171975)) (node (lf 12684894365) (lf 141300197695665) (lf 139104396091565) (lf 116559507521576)) (node (lf 56628540153895) (lf 5436448837) (lf 3227907) (lf 14228062292))) (node (node (lf 1351813) (lf 1482805) (lf 122060489179290) (lf 3416479)) (node (lf 117110136316053) (lf 106115557187757) (lf 66527500755045) (lf 11274616849)) (node (lf 10671579287) (lf 97926090784102505085681668) (lf 13577312605488510992432) (lf 12080431156)) (node (lf 101716705222821) (lf 1695823) (lf 3227941) (lf 15301656676))) (node (node (lf 368669) (lf 35737953558581) (lf 139103322218701) (lf 14228168788)) (node (lf 2214797333) (lf 9298023808194401697964) (lf 132506789159081) (lf 15033573472)) (node (lf 123708011454617) (lf 1630279) (lf 1024091) (lf 109963645616186)) (node (lf 11745452195) (lf 1712209) (lf 3178813) (lf 11745452195))) (node (node (lf 1695889) (lf 106115288703145) (lf 14967070927) (lf 11274616839)) (node (lf 120407194820755) (lf 105565935485086) (lf 62129722662989) (lf 102264782405656)) (node (lf 99517145063587) (lf 128106595131529) (lf 139104060407996) (lf 138551351017536)) (node (lf 15906250925) (lf 5704818709) (lf 3277149) (lf 15906250925)))) (node (node (node (lf 1335431) (lf 62126769446957) (lf 6510157849) (lf 3482023)) (node (lf 1220629) (lf 1548349) (lf 128108474179749) (lf 835591)) (node (lf 14832607389) (lf 9445602264933595545760) (lf 1957999) (lf 11275124776)) (node (lf 95668787273862) (lf 7315497029) (lf 3547567) (lf 125358956118106))) (node (node (lf 581639) (lf 103915996881045) (lf 123709890978005) (lf 3441023)) (node (lf 7822230220957683957892) (lf 103916399665309) (lf 66527500754985) (lf 442385)) (node (lf 14966579351) (lf 117111747289283) (lf 132507192074449) (lf 12080627764)) (node (lf 128104984289417) (lf 6375989319) (lf 3244337) (lf 15301853284))) (node (node (lf 1417361) (lf 35737953558569) (lf 8265136760400524181660) (lf 15301910628)) (node (lf 720660063086346376) (lf 1564735) (lf 131957033337000) (lf 1187942)) (node (lf 2617548835) (lf 13893181639) (lf 745531) (lf 125356808634426)) (node (lf 3288703019) (lf 101553310987325458780586000) (lf 3375425) (lf 3288703019))) (node (node (lf 1433759) (lf 105565532881064) (lf 53332689952801) (lf 442375)) (node (lf 981871590655615122) (lf 11806208975238779568176) (lf 16980517101) (lf 119856968712216)) (node (lf 125906229436579) (lf 1044949476249747592) (lf 141304224686305) (lf 123158724870216)) (node (lf 8707709976289488486564) (lf 14765695172) (lf 3391845) (lf 8707709976289488486564)))) (node (node (node (lf 1597603) (lf 106114751783085) (lf 122610379350219) (lf 3424633)) (node (lf 86321931657363) (lf 68723839311931) (lf 129757741613220) (lf 983047)) (node (lf 4228128799) (lf 4765294659) (lf 69826572574799) (lf 12080037940)) (node (lf 31339370061863) (lf 15906480331) (lf 3260685) (lf 138553095848026))) (node (node (lf 1630343) (lf 103366241058964) (lf 121510733455565) (lf 10201636888)) (node (lf 87421443301523) (lf 106115557138605) (lf 66527500738633) (lf 12885426193)) (node (lf 53330676293661) (lf 125907840344261) (lf 141303419314385) (lf 14227767350)) (node (lf 8560118005452542083208) (lf 14966989007) (lf 3473717) (lf 1032294))) (node (node (lf 1679533) (lf 66524279136281) (lf 69825498701903) (lf 1089656)) (node (lf 828750302635262088) (lf 35738356211743) (lf 16040681643) (lf 1187960)) (node (lf 93469629776035) (lf 5436416069) (lf 141304224653533) (lf 138550948364346)) (node (lf 4094009381) (lf 132506252353743) (lf 3547567) (lf 4094009381))) (node (node (lf 139273) (lf 1531963) (lf 1013431976714698912) (lf 12885426183)) (node (lf 2214830101) (lf 106115691421881) (lf 15906676941) (lf 131951596797976)) (node (lf 125906229502117) (lf 120410282221763) (lf 141304157569248) (lf 13422755912)) (node (lf 11879702699) (lf 120960574849172) (lf 3359079) (lf 11879702699)))) (node (node (node (lf 303109) (lf 132503030833321) (lf 122060556427466) (lf 3187075)) (node (lf 117108525670547) (lf 35738221977629) (lf 1612345848116068390) (lf 1032199)) (node (lf 10805829787) (lf 111063963566275) (lf 131957436039342) (lf 116560312827956)) (node (lf 89464347826477860678582280) (lf 14832738501) (lf 3211535) (lf 131956428636256))) (node (node (lf 237585) (lf 1396146674501730326) (lf 139103053766813) (lf 12483338298)) (node (lf 711652314142883974) (lf 139101174472861) (lf 62129453998121) (lf 14227767313)) (node (lf 123708011454623) (lf 8412634141899923931268) (lf 9445818464106941382832) (lf 983094)) (node (lf 102815948431523) (lf 16040714443) (lf 3424567) (lf 16912449656))) (node (node (lf 647185) (lf 66524279119897) (lf 123710025195727) (lf 1089662)) (node (lf 102814874558611) (lf 106115691405487) (lf 15839346858) (lf 1187966)) (node (lf 55528894308389) (lf 128107132035271) (lf 140754468831452) (lf 119859653066816)) (node (lf 12684992683) (lf 132506252353737) (lf 3342663) (lf 12684992683))) (node (node (lf 1187977) (lf 105016045559963) (lf 1876069) (lf 14227767303)) (node (lf 10537361557) (lf 141300197744801) (lf 139104396091621) (lf 98967321215016)) (node (lf 8412526040113556504708) (lf 14698537163) (lf 3162371) (lf 123159530176596)) (node (lf 11745452199) (lf 1630359) (lf 3539303) (lf 11745452199))))) (node (node (node (node (lf 1335429) (lf 16040583343) (lf 8120868937) (lf 3408241)) (node (lf 10403094675) (lf 855787295844155546) (lf 13134568226422339960868) (lf 15033491552)) (node (lf 14832378013) (lf 141300197630113) (lf 139104127590605) (lf 119858042454056)) (node (lf 56628540137507) (lf 6241787981) (lf 3350935) (lf 138552693194836))) (node (node (lf 1613957) (lf 1387141674337476644) (lf 1810525) (lf 3441021)) (node (lf 117110136348821) (lf 106115557187741) (lf 57731273498665) (lf 11275477032)) (node (lf 12819095707) (lf 112713432342723) (lf 13577312605488242360368) (lf 131953475846196)) (node (lf 128104984289445) (lf 5436465223) (lf 3457321) (lf 131956697071716))) (node (node (lf 630829) (lf 31339772813353) (lf 139103322218653) (lf 14630821978)) (node (lf 88520954929301) (lf 9298023808194401697948) (lf 131957033566408) (lf 15301640209)) (node (lf 7084274890716363292816) (lf 56630151012419) (lf 1024059) (lf 116560715481146)) (node (lf 12550791339) (lf 62128917192783) (lf 3277117) (lf 12550791339))) (node (node (lf 1302663) (lf 106115288703129) (lf 14967070879) (lf 11275395112)) (node (lf 120409073901723) (lf 105015844126878) (lf 62129722662957) (lf 105563317338136)) (node (lf 125905424130211) (lf 1044949476249747652) (lf 1153060608667254972) (lf 12885934144)) (node (lf 12684992677) (lf 51132995510293) (lf 3318163) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 62126769446953) (lf 8120967193) (lf 3252619)) (node (lf 46732801122323) (lf 35738222026805) (lf 129757943210180) (lf 1106022)) (node (lf 8117414157133615939732) (lf 9445602264933595480224) (lf 69826572574823) (lf 11275272232)) (node (lf 95668720124038) (lf 14027432139) (lf 3178765) (lf 14630568026))) (node (node (lf 1122439) (lf 103366442524836) (lf 123709890977997) (lf 1106053)) (node (lf 1237015) (lf 139100906021045) (lf 57731273269289) (lf 1187894)) (node (lf 14966841503) (lf 125907840311491) (lf 132507192074417) (lf 12482723894)) (node (lf 6789194545579406164104) (lf 7449731143) (lf 3309873) (lf 16107044966))) (node (node (lf 1286277) (lf 35737953558553) (lf 9298167940976408625308) (lf 835589)) (node (lf 828750302635278484) (lf 35738356244535) (lf 16040960203) (lf 16107044881)) (node (lf 11208532131) (lf 13893165251) (lf 1702429936700833850) (lf 12483084346)) (node (lf 3288703013) (lf 114912858317001) (lf 3408193) (lf 3288703013))) (node (node (lf 1695903) (lf 105565532881048) (lf 141302345474257) (lf 1105974)) (node (lf 981886983952629915) (lf 11806208975238779568160) (lf 16175177933) (lf 123155503644696)) (node (lf 99517413531813) (lf 1044949476249731208) (lf 141304224686273) (lf 125357748158536)) (node (lf 7449485359) (lf 14765695124) (lf 3424613) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 106114751783081) (lf 122610379350171) (lf 3449251)) (node (lf 99516071190675) (lf 33539064504349) (lf 1062977070777794724) (lf 1106040)) (node (lf 4228112407) (lf 13356277955) (lf 69826438291535) (lf 102266661453876)) (node (lf 57727649128487) (lf 14027432133) (lf 3293453) (lf 14630764634))) (node (node (lf 1122313) (lf 846777897163456660) (lf 139103053766869) (lf 11275378728)) (node (lf 10268893331) (lf 106115557138589) (lf 66527500738601) (lf 12886089792)) (node (lf 87046200935750735069642768) (lf 125908377215173) (lf 141303419314353) (lf 14630469686)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 3522869) (lf 16107110512))) (node (node (lf 918828892453732484) (lf 35737953542185) (lf 69825498701855) (lf 16912449541)) (node (lf 1269787) (lf 69823350956087) (lf 15973843146) (lf 16912449553)) (node (lf 1351717) (lf 44535120437257) (lf 141304224653501) (lf 12483280954)) (node (lf 7315365933) (lf 123709085556937) (lf 3227973) (lf 7315365933))) (node (node (lf 270353) (lf 4228358203) (lf 1153045214564941984) (lf 12886007872)) (node (lf 4093878293) (lf 141300197744829) (lf 15906676909) (lf 10201530392)) (node (lf 6641602578041397330052) (lf 13758980291) (lf 141304157569216) (lf 138551887888456)) (node (lf 11879702695) (lf 1827015) (lf 3408231) (lf 11879702695)))) (node (node (node (lf 565253) (lf 132504104607917) (lf 122060556427418) (lf 3219847)) (node (lf 117110136283283) (lf 68723839311925) (lf 13208364209916567142438) (lf 1106046)) (node (lf 10805829783) (lf 1613893) (lf 1974385) (lf 119858847760436)) (node (lf 89464347826477860678565896) (lf 15906480325) (lf 3326223) (lf 15033368672))) (node (node (lf 368657) (lf 11437260579666835849238) (lf 123709890928845) (lf 12885991488)) (node (lf 1253401) (lf 139100905971885) (lf 132506789388489) (lf 14228267092)) (node (lf 106113677893785) (lf 8412670170696942895236) (lf 9445818463007429755056) (lf 16912449590)) (node (lf 11611234467) (lf 14966972615) (lf 3473719) (lf 1032312))) (node (node (lf 9961593105864873607174) (lf 66524816023593) (lf 123710025195679) (lf 1187975)) (node (lf 120407060603027) (lf 106115691405471) (lf 15973564586) (lf 92369177608216)) (node (lf 55528894341157) (lf 114912455614601) (lf 140754468831420) (lf 123158187999296)) (node (lf 15906218155) (lf 8265082710607389065360) (lf 3178833) (lf 15906218155))) (node (node (lf 1319057) (lf 103916399583387) (lf 59930162274341) (lf 14228185172)) (node (lf 12684861595) (lf 106115557105825) (lf 132507057823949) (lf 11274731560)) (node (lf 1368103) (lf 14698504387) (lf 3187075) (lf 125358553464916)) (node (lf 12819226795) (lf 14899789974) (lf 3178861) (lf 12819226795))))) (node (node (node (node (lf 1597573) (lf 1450033) (lf 8120868889) (lf 3441009)) (node (lf 10403111059) (lf 103366643761306) (lf 130307766132933) (lf 15301640199)) (node (lf 12684861589) (lf 7121298999747529801888) (lf 139104127590573) (lf 123156577386536)) (node (lf 56628540203047) (lf 7315529805) (lf 3449251) (lf 14228111444))) (node (node (lf 188423) (lf 1387141674337476628) (lf 68725987057749) (lf 3359103)) (node (lf 6641530511650192507012) (lf 139101174472891) (lf 66528037642343) (lf 12080021521)) (node (lf 14966579355) (lf 117111478853827) (lf 13577312604388730732592) (lf 12080578612)) (node (lf 101716168319113) (lf 6376005711) (lf 3522857) (lf 15301804132))) (node (node (lf 9887797121271134814212) (lf 31339772813337) (lf 139103053717709) (lf 15033475168)) (node (lf 84122774184073) (lf 9298023808194401632412) (lf 131957033566376) (lf 15302008932)) (node (lf 8264866511433774596240) (lf 12027628456416746422278) (lf 1040475) (lf 119859250413626)) (node (lf 12550758563) (lf 62128917192781) (lf 3309885) (lf 12550758563))) (node (node (lf 1433735) (lf 101716973658265) (lf 1008928926708908190) (lf 12080021511)) (node (lf 120409073868947) (lf 1581121) (lf 13429788193594314162220) (lf 109961363914776)) (node (lf 99517413499043) (lf 936859236700815496) (lf 8523604031) (lf 116561655005256)) (node (lf 15906218149) (lf 1531274456545656852) (lf 3342687) (lf 15906218149)))) (node (node (node (lf 1335443) (lf 91880723694654925561987088) (lf 8120770585) (lf 3375481)) (node (lf 46732801155093) (lf 35738222026797) (lf 129757943210148) (lf 16107044871)) (node (lf 1302559) (lf 9445602264933327044768) (lf 62129856897103) (lf 138549740404776)) (node (lf 1384489) (lf 13758980293) (lf 3195149) (lf 131956025983066))) (node (node (lf 1237127) (lf 103366442524820) (lf 139103322218715) (lf 1089553)) (node (lf 30238247673875) (lf 139100906021037) (lf 66528037642341) (lf 12482723857)) (node (lf 8191210140627843104918) (lf 125908377182403) (lf 141303419347177) (lf 12885426230)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 3375413) (lf 983142))) (node (node (lf 1417373) (lf 66524816023607) (lf 1826911) (lf 1089638)) (node (lf 828746454143238280) (lf 69823350956091) (lf 16040960171) (lf 16107315312)) (node (lf 11476967587) (lf 927851487757353094) (lf 2072701) (lf 131953878499386)) (node (lf 4094042157) (lf 123709085573321) (lf 3440961) (lf 4094042157))) (node (node (lf 1695919) (lf 101716906541208) (lf 141302345474209) (lf 12482723847)) (node (lf 981886983818403986) (lf 11806208975238511067168) (lf 16175177901) (lf 125354526933016)) (node (lf 125905692598437) (lf 113813212455107) (lf 141304224555201) (lf 13422608456)) (node (lf 7449468967) (lf 14295793812) (lf 3457381) (lf 7449468967)))) (node (node (node (lf 1089541) (lf 132504104607919) (lf 121510733373595) (lf 3473785)) (node (lf 117108257235091) (lf 68723570860085) (lf 1612349146718330950) (lf 16912449543)) (node (lf 6375596055) (lf 13624713411) (lf 16175194319) (lf 105565196386356)) (node (lf 89464347826477860678582308) (lf 14832771277) (lf 3326221) (lf 125359358771296))) (node (node (lf 110512261243017) (lf 1396149973103861798) (lf 121510733455517) (lf 12080685108)) (node (lf 10671562903) (lf 139101174472885) (lf 66528037642313) (lf 13422362641)) (node (lf 106113677910169) (lf 125908377247941) (lf 9445818464107210014896) (lf 15033172022)) (node (lf 8560118009301034107016) (lf 13893198023) (lf 3359031) (lf 138554572243056))) (node (node (lf 253969) (lf 66524816023605) (lf 12913153249393756454942) (lf 16912523388)) (node (lf 102815008792731) (lf 69823350956063) (lf 15973843114) (lf 16912621692)) (node (lf 55528894275619) (lf 128106595147973) (lf 141304224522429) (lf 109964048269376)) (node (lf 11879686315) (lf 132505178579145) (lf 3293509) (lf 11879686315))) (node (node (lf 401425) (lf 11584834534455803985946) (lf 1153045214564843680) (lf 13422362631)) (node (lf 6241361941) (lf 106115691389089) (lf 16980484301) (lf 138548666662936)) (node (lf 8412490009117514285188) (lf 14698520779) (lf 141304157438144) (lf 13422805064)) (node (lf 12819243183) (lf 14966907031) (lf 3424615) (lf 12819243183)))) (node (node (node (lf 1122437) (lf 132504104607913) (lf 999920078253801626) (lf 3342715)) (node (lf 99516339658901) (lf 95509714830349899919622172) (lf 1908841) (lf 10200743953)) (node (lf 12819112095) (lf 55531042021443) (lf 62129856946225) (lf 123157382692916)) (node (lf 97318121824421) (lf 15906611405) (lf 3211553) (lf 138553498501216))) (node (node (lf 630801) (lf 1396149973036613654) (lf 139103322218709) (lf 13422862408)) (node (lf 18143619768341) (lf 139100905971869) (lf 132506789388457) (lf 14630920282)) (node (lf 123705863938201) (lf 8412670172895966150788) (lf 206716307046456) (lf 1032246)) (node (lf 12550774955) (lf 16040714439) (lf 3522871) (lf 16912466044))) (node (node (lf 1302673) (lf 66524816023577) (lf 15101321423) (lf 10200743943)) (node (lf 120409073885339) (lf 105565935583406) (lf 1941613) (lf 98966247473176)) (node (lf 88253503491431971867082756) (lf 128106595147913) (lf 140754468700348) (lf 131954281152576)) (node (lf 11879686309) (lf 8855378520966094717072) (lf 3342673) (lf 11879686309))) (node (node (lf 1450129) (lf 105015911211163) (lf 1603340847951945796) (lf 14630469639)) (node (lf 14832345243) (lf 141300197728433) (lf 132507057823917) (lf 102265856147496)) (node (lf 56627600613411) (lf 981897982156300482) (lf 3195139) (lf 14227914836)) (node (lf 16040452267) (lf 6510256201) (lf 3309933) (lf 16040452267))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c2b985ab0f9e092438d87d7012a0a04075859d029e07643fc801500aa158c1a4832507320d9a2d5c50d06a2063c308861711c6188c30584e309ca17ac30485f911aa21440be8187068606b40aa8483063a0c4c19183670baa0f0c30685250b56083a477c28b02aa0892476c1710b39239e01b867d0d7a190c15383090616085410c813d00e201541a583cd06ce0c94439839d0ac1200e473880291d71e042b888e9881a1dea401c787100622ee2a0878490070a9c45d85470ef219f405d84650246200c14248e7816a1e1c1fc88e50f0a0a9c14088038cfa1af432185470ef206fc3fc8803083523962a0878691c7184430b86230c1617ac30485f90902148c24c8155040e05f40d648e187b6050446c48df823603e40a34861806e218246ec3790635236e2b883db0a75236627e853c91af0ccc246461b85120a0407e87f489fb13fc27e45d984921cca2d4c3470b52186c2ec48d58a1a1262170c4350abe107420d81e901fa0e4c02a42df85c201ac16f48d38892111c02a48d18886111402a48cf80a2014c16048cd894614fc40b849a9197092c464c2cd046d231e0b2848e909b00c442648c5804200941f745998c361662461c021004a0fc2460c20d0a4d22fe250847e8bdb18542f6489191221b4a2e9c5410dad16fe2e985be914b09a41834891914a224421784350d8622f620086bc9177021c14148b989461b2a450c8a10d5922de20486c286ab182c304419d86aa067245ac4bd10ad22ce05682389163071c14448af89c211fa456c155090122ae26f848e91531a84051826501a5229e28d84d4914b1b5c2a086da91470b2c1458306914301f403d82410492094c35486a10146034a44fc3e906cd227620686a09137137c2ae488d868622323f9c08b0fe5226626f847e912f060c24c45bb8c2a16ea44ac62b0bef18542fb48938a1a1b2a448c6bf0a8e1b6a447c4eb0ab92236285849691170a2c2b148898fde1202443c42f0abd174603f807b093e12d40db86a48b17162c2e84885884a0fc2441c2cd047122060c1849a8b1f163c02e487f83a607341784853851a0bb2414c17d0931163612b828d044915f62c680468af715f42bd42c5862e0e3c19f42c3858a013c16145018ada214c40f85011051214e2af855d089221121ecc3d910a5207e15d881e90f721ec22185050ab521ee415887a90fb0504222847490f7156c2ae8445103d21e61c9837e90ef0e6c19c487387360cfa437c86f0a0a141c439487590de140c28088738ff20154438c2bb0abd21be2ad855d05721fe208ec11d02520c323fcc43b0ff121b61348861828603422d2c2b7045d16262d285890c2e14fa413c143104d16d62da88610a7d21ae10f830890d306240d9486783ca0152432c55f0aba08bc08487d890c713ac2ad48618b1618622cec2a10459161602e85850b39217e073842290bb0ab42b144fd89fa015242dc2b70abd169e2c585a688a7114c2b44859803a006c2414857866a123242ac5010a79214e27e853c908b140442248518a1a125a427c50d09421262426c20100e1212e1a184968b87170c14f48498c4616c2423c6230bd52116281805490870cc41f545cb8b6e18a42e545878b0e184a420c6130c2a173a41fc12d05c520f627084a1090120ee10f830e90730ab414148378c2e1fa424c4835866e0152419c5890b4920c6231837b084520be22c841c905b0cac1f5482b8a0e0152414c4470ab518863118620904f087c188482586fa108a411c42b083920862c585b4903f0ae402a481d8c22188c2d882288bc3188c2f0481b8bde16ca40cc60f0c4f18a431348178be6183a40ac5251027184c30a8606902313c42ae47eb8fd616c22f9c6290be5203e1cd8054901b02741f6480b856601521c9c39107252026248848f073a13fc02a4805877e2012403c1c709b92016102807090070df40e3801487270e4c2ad47ef8bd61fae31186108fd3182c2fc459b8f421fbc3cf87e90fd607140e381bf0d861a1432385470b361e241be837b06ee0054038805501ce10ec400c283025a10723ffc0e708391ff616e82828ff7185c23f85ef8b1217ba3f4c7eb038a06fc36186850c8e1fa43d085410a8e1e7c3c480e501be01c43ec805509aa10e41e0841a8fd31fac0df87e90d86191c21087a10a821e7c3fd843b00a91f86000815d0fc11fee21c84208ff310e402a47eb8fd61e823fbc2b10fb11fae3f586c30c8e15043cf87f7050e166e2a0879f0562166a3fbc4db0fb20ac414347eb8d86191c3f580fd0f4215042cd879f0fb2136a3fac4d709ba07a41c980548fe70c741f747eb8d86191c3f480df05021fac26b87d90fe31e7c3f7c5410f411fb610081528fd7049436186850c8e081403883bb0f42136c2a085470f3e1e2406f87d88fd31e243f3c5470f41166e36186470a82151c3cf8789055e0ddc02a458f8b36160602385810b1d15ee2bd80008fcb0df426d47e380021f86023857b0c3616323efc2370c1e1f7631485b68fb712bc24047d989f213dc02a47d785420a0a2bfc185030e000402e857f0c3a166a3eac59b00b91f4e18b84d48fa3129c29f47cf895e14fa3e6c0a307dd1f2e12b872e8f931cbc3e3c25d0df91f163bf84a70f011f0e3e0872f04ae1c4a3e0c249049e1c5a3d6c7ad0f4e1ebc25087b48f5b1eb43d184a70f491eb625184af0f59) (ReplayFast.packedGroup 6 0xe600f803880e318b4038400d801a01c2005c00b00e100260048070802b1a4400a461f8cfa005230ec6750029185633680148c271a6400a460d8d0a0052305c6950029182634e80148c0719e400a45f98cd200522f5c6610029179634680148b931a2400a45c18cca00522dbc671002916a634080148b47197400a406780ce0052032c065002900ce0198014806300c400a402d805a0052034c069002900be0178014808f172402345838c06160a000c60d0001168630685a28b2f18742d045938c4617022a6c61f0a99011e2cb80468b23164402345838b26011a000c583000115fe2b6887487c315bc43e413580ea04d20afc01b02bd0d1e0158346879701e41e543df83b2239a1eec02510ed0f460128872869f00cc1a7433d804a0cf21d1c08107b90d0604083e0867f02041ef40a78042029a054c021015102ae01080aa844301fc110414580fa051201cc02d0071051e03e8146867700cc40240bb805e02ea0c5c03103150ce60128338829301f40a4418d8062063217ac025067d0bce012833a858b00941a0417b804605ea0bbc02302ed05e6011817882eb008c0ba41a3804a0b120c7c053059102be0d180af0cfa1af416d82dd00e20bcc443818e85e7068c057867d0d7a0b6c16e80710ae2063e1e8877a815f1e0c0d187330f0e19f435e82db05ba01c4165818f05ea090413482f30dd223943c2855d09be1e041d186bb0c8219ec3bf87c50bca14343e8877d0c22185c309860f0c46182c30a86290bd617e431585b708fe214446a856904720c4c05742f5831e1e0c39987870d7a190c4728785054e15fc2af855d0e36092426f87810efe1f1428687d10b0e22aa0c7c18f0ef615bc2ea418f834611a42b9878305ea1e0439987870cfa1af416d82dd00e20b9c0c786bb0cf61dfc3e287670a1a1df420488e90e3609243e886110c2e188c30585eb0c1217e42d484df0a8e237c3bc81bf11d70dec26d48e98cfa1af40d182db05ba01c43c382f90b3a05b446f48e1879a0d9a46fc6bd0c86151c3bc837b0ff22366231841a90cb050c23c457f854e2192057c117015e15fa1e8c78308d20f4229bc537076a14f2443c78711ca1e141538886915b22b42ce48878a8e221c3bc48ab8d7a190c3038523040e0c4408287d88ecf068c3c3867d0d7a0b6c16e80710bcb1af432185410a8e1e143bc84f106f6136c2b181bf0ff10f462f2877b0f06130c1e8840d06961ba401b836a8347068c3b34323806e034a0d1c1a3093e1af4321877f11560c8c15282a300aa1e0c3e284a3043e0f5c46c877c864722ac3bf81a3093e1af432187830f8a128c10f877d061a23841848269064522ae0d187830f8a15b42ea47678ece1dfc0d184a90f05218626884208baf05bc247420f89da13bc02a41a38f06068c3b385d7041d16b63ec855c8b3306fc140420f8f0e083c47888610ef61e0c3c3820f0e661af432185ad0e36092429f86170c1618242cc88ab040e086429184df0a8223b43c248ab8f0e083c475459990061e1a02ec59900b921ee1cd849290c31e0c0d185e588121d9a2d6c783041e068c3b382a1061610243bd81430b5907c60f881ef046d175e13485ad881e1ba22d5c1bf03d5083e3c181a30ece23943c2856f041d165602385e50b2914ee3b3820f88121dea0d5c537073214ea0d1c77f035609a42d5878703461e0410f84c30d7a237c140832307b6236c267853c834716b40c7873306a206ac120878304d2098c38d85ab0f0e1af429f86110c2e188c30585eb0c1217e446f820f0efa13040d1830d0bae0c8a0d1c207034622aa2ebc6bd0c86050443d88ba841f214446a88f3030e11fc189820e8b5b06ac3c182690dd21e1c3bf850b0a1a1e0410f84c311b623a2191c8610619083e17386bb0c8223cc240847f02ba148c290820f070616b419185e50bad16ae0d582690dd216ac3c145a991aa061c2d4885091f3071414045a9890211fc291852102ba0c4c10783c50b5123de145828091eb0a2c045822691e7137c2708785054e1572476c2a711a21582455c8ab0a45239e0a7817a913700dc06848038a1a1dfa182c1d9050106ae3bf8733100606ac476871b0f06092418287870a7e185c305860911be0c24103821f0f02143429184df0a8215743c245b1830a1262182c4c10f061ccc476871b049214fc30886230b620c1437485ab91ce1752182c037019e03440458305045205540db41ab8b5606ac3c18787113623c63c0821f11d70c2446fc2a71175226e374873304a6143429f86170c1618242a08785054e0c24103889b0a45218646f8282835716ac401878303561e1c43088eb0dd1218639986e904a614fc30b860b0bf2182430886230bd61df428688d502fa2184103852309c21e14473c56f11d121863be86bd035e055424084e10f0a0a9c2b7886083571e0c39986e904a614fc30b860b0bf2130c3c087870a1a21441a181aa91c7071c14041ab8f0e130c3c087830dd21ccc129853f0c2e182c304867d0d7a190c2a08785054e15bc4308283040e08540d585230a4a137c1e18367058a0ff409384d5078201c2430c28311be0c1a2d5c77d100600dc06881370b56239c2eac8e50f0916ae01b80d10cfa0c1418085ab098606d40db814d031a07ec14045ab8c8600dc06780d102020c043c18305026e218439982e70cfa1aec32086bd0f02)) (q (ReplayFast.packedGroup 6 0x1c00280030c1601364628070802f194c31d80210046005c31b82a10465005e31c865b0c76001c0028003009a005c14fc5410c250096255864e802f001c00280030b82005c3258905004a008c249401784e6001c00280030a82184c153815b096a092429f861110922604114822501ea000c00280070c260b9c317801709be075414f85c70b2a138c328856d0ab9013602685410cb5013631d8007000a000c309804d0b8a17aa321c56d111d17160018005000e184c15385c5081a191a2e2c003000a001c309856f0c85160e14f85830b89190e2af843f00e3101c321404d8c7209240038005000609a40388015009a20dc29f404d84d2008400f804d019d01c631d82a7003e0014011821f00e206b416d818c80e315b4435404d8c1e1f7413489590c8e18ec15386390492013400f8003004602b411c823b059605f41418281035a048c0f980eb00e2118c1bd841b086a1004321463b8c76152432d49598042007c4ac498b8c1609944c4c40d0bd520de253864e8c8b0094011849f0946124432545138306094441b864488a7144c229498393060bb24c3c20903e2148a4c2c1c509ad260e09880ad0042007c06080cb0c65260625a897f82b62226444853e92fb04b4093828492f7231430f497980da0d3a3f1c321063e1f8a4bbc3b9084125d627a84f300a925ce051822e92e30af415f8054901f15742ad82bd057e203a433c55d0ab6123c085886692df037c210496d8506076c14448138a42204c29f496b823611ca4b4c171091d259e090814492cb166c3a447e18d86002c004860c82af055c3f0496384ca16724b0c123017520d61f683ef021620d2405c6e71015257e01b836892bb12d429f495b8016003401749598286034a4abc4050e6123ee12c88fa92ab12ac3d149538ad6156a4a8c21d0a7115862b5842f09d615824a7c7eb044d00060468000929b0d5c18a82f2928b10ac1f6487390e611144a2419982b606624a5c07900ee1492415c505105525262028780928f10fc1f6494590e616b415c88d0928710bc22c847492830f2c02385de927f101c3c0493d880a1d6248fc25904aa1d8213ac275123d05fe0bf849892770fac48cc317071e0bca43dc92907e109d62a282748bc710d41f542758a921e843de8275097310043c342e190f60b821e3c3c707161482170c493091e14a425e87d3067109d62a487a10e221ef412c87bf05c209d42b689190c22212438887bd04b21d9414685e284eb09d42a487bd0e2209643dc84b90a7e183c3ee873f046e060c3d9493981160fc249bc335126b10243bb42758a921ef413a87b89187056c461822884eb15243888259097214fc30888490f4209d42f14933881a1e82498c343063524ae495841a925f13a4246492d892618a426d492b824e1082494c0fb010a029a493c2d91239249627885629247185c3f4849c9243103436f491f8e561c9c37d87130dfa0b64391891d8956060c3ef853e92371aa4004800d001617e248cc53f09561eca48bc4ab0f1924563bf850d0f01178e47d85e30f5521f625284828bc7089c045840910fa0fba214c4290b06178a489c00b0b812446005860a892b0cd424a490f866a0faa486c32f07d5242e47487a085c30b8413986708bcf157c2ae85070ff11616200871e85c30b8448544578b0a179c22b490b8a921e82170c2e10a9223a2484c4f1091d07be3b282cd0e7d07b60f681ef032d241e200873a920b13c4325490389e2156a480c1bd09ad0a5614a88ff8122089a170c87504e6152436d82e10f7d00c60068009006123f627183c70a4123ee0ad84b50b6b16d411248f382b61212461c08b07d90b863c384350abe156c0f488c305c223c4083805507261084042868091e310d41f648ed8f0e23a620087bc91cf13c424948e588021de2300c4e7008e180246fc6c90d16163a3f9c8471092120c3f9822891ab1bf429f48ab841a0baa443c159044921e6278887911a6156a43cc5070aba07940ed849309ae136c19783bb10f1220616c823890fb0cd43bb487790e6112422387d9103e157235fc6bf001a002400585a88b9708342e548758a92152c3ca48738ab6157c15d87d890a3214412e82570df5214638082590e2d1bf637e825104b21c4a37ec6fb04921bf2402c5490a8e1d1a3e2c3b3077a0daa3b3c1c70c351b9e05282b5045d1b7636e86fd04c21b8236ec25304a21b7234ec121028d13f627e8055066e124a34cc1ff0406054a34ac1c7041e135a348c20f09a91a3603783b909ba18b40e44689877a0ee418d4685859e0b643974681824e03a233ec7110f66220439f46798046008411846758a5214bc26a46718a8a15043aa440b881619c4204840f0dd919c63b5840d0dcd102e3ce86f508161dca336c7970cd31034377466587de04241f546618442078c32ec1d709ad142626a862d0a11195e2498629829e18a2322c4b90a7d18fe118822f03ca05da31ac15b044918c61be831a8c5b13540ee84dc8c5307640ba45cb859a092c0c182370b960baa311c4a110a1005632880148c3f190c30f461d8c7a187230ac6390c29184e32b86128c1b191c306460b8ca6182a304c65b0c11180e31f86028bf318dc2fc45eb8c6617aa2f2c64f0bc9172632585c88b8318d42e045b78c7616da2d4c6450b5101c631880708b4718c42d1402d803e00b21efc02307bd) (q (ReplayFast.packedGroup 6 0x3fc1cd844c8daf041c16446d38092002c00680090c251b3e1b4836b072a0bd2363c037036d1b0e01b81b48a27080c018c0490061055e02480fb00a9006e00d815686df12ac28942e189d20b82196c36f0659193612c898088df193446f425584aa11ba346c3c10d191af61db88288c7b053c31e46b9810e258235ac0490016002400685e48c3b01240058009001a1872040c049109900c600580308093020436186d3009222f202fc17509250126448805f0d72012448786c68d5b0b6411b46a9853a1a9612182248d4315e42ad40a7801e029a2e8c62909ad168e131822c8297074c0e781968093012436d407f829e05da03ec84b06cd01ee0e384d680c7028c1194061801e02aa02fc081116d012e0a5848080931b4c04086c3113a012c30787dd0c222124031806100be1b3c48d86d300921ad404086c30802224435e88a10d5a01ec13488c30d4901ee03f807d00f6034406980ad0d52228c11c404b8da60204361840d0d42012c200853f11421af2025c6cf0da6012435a847b0096127c25a86a504d2168c2e846cf8da6012435a898b0d7a0204361807d00f6103445445a38b4605ea365c25d12b91ac6272857c8ba713ac2b1404980921b4a2d1c07f00f606dc0a681b480931ab444986cf0d96142c12786d70c1e1f7430888490ba6017c03080630d5a151c35f82d505ce0b8c27584d509ae0df4024854904721ac405681c71072168c48d808911ea0a0a024c05f009222e400781c701d122e6030804b0b46039c0e4482986320d3a365c6ad0da6093c365862b0b0e1b5e45c853e8d971ab412782d500c2017c17382e300c615042b485490a8e1b5c22786b10d7e224420d841d06fa039c2d181c712b20a0448d828b0d96128c29f85350c2e05543f4882902a5224e35688930da6147416a80810d860b9c12787cf095e15e430786190c4e162c2a085690dae22442ad855f09be0a2c409846b05d9262e369808113151aa6045822701461aa24c8c29d044d0ebe0e4851b09ad08f6127823c8417082410543a7874e0ebc290498f86fa106a040c6db1122020403e806100be018c239898d88b2151c35f498b88021b0a0e8c1d105d5260e26f851f12f7158c14582ea92ef039c14348b7916e1b4a4bac0e7084125c605183ec865b13cc19684d5077e0c6a4adc2bb0ca52566156828092a7071c26d48d1846208b408388d0920b08b447fc2a905560152469c231045a123c2488107073a23460f480548fdb13340f387ed0c352316143841909b522b614182890216076c02a489f873e042c02a488f911e111440487f7055e1572447c55f0ab60ac43fb48878ca60afc2af48798d5a002c004800d0c2921de1ed857108f1121600e801b090921ce4bb841c8bd71a84005800d001217aa407c243046d082e105858e8007000c407480b8006202a437c00312e121ae001895a9057000c4154867800625d22d6c0030b59214e0018876908b000c4334835800620d22f3c0030bcd00c6001803089fb000c27e4837800621e234ac0030d291d9e001876680cf000c033469180061a42032c00300c900be001802e80d3000c0344033800600ca40fc00311a5202600188d08c37000c30d47f9800621ba107c003041d1fde00188448a03000c28047f58006207a2bfc0030afd1f6600187f88cf3000c40440558006015232dc0030fe9194e00187d88ca3000c3fb464f821603fc142464b873a0bca322c38f06fd18ee07e80e88c73076c26d4637887e254a0f6c0030c6e15bc30682b700ce18e40f6863b0c7a1912323c109113e112a322c0030ac6182c03484db072219141bf463d83b2072231dc2b70c7608b231cc63b0c6e182c2b7860d056e16741178639000601942d181090c8a03ac14381d911a618f2322c4350c7b100430f463b8c6e15bc4c5860c8c7307b42b14637856e07b42ae45b5820a051a29ac2490b6907b6001860909be13c427c85a30fb213ac00a853500ca019c17185490b6e151c0f688388c67187c200860c8a6b182430585a3004a172425786330a6a1832319c5c9095e184442386330a9216da319c2bf0c66098c0bb8233021203ec2af82f9107118ce45685c88a6b14fc20082410dce187a012c003004907b606f85a883030a742a8415786420c7c0ab404d830207b424c40258ade21ca011c42f0ab5008618583070a6a15ca00fc41b002f0f0426a400781ca1072002c2ad0465000e00b863d0c72000c16a865a8007000c00f8637048219e2001c0030b7e186401086528007001c00280030c76173c2c3860b0043007c31b8021000e001400180230462013431982670b82009429f463b8c7208e400f8637002e18f4010802304660a2c4c1446f8532221a14fc1cd05d5007e0038005000625ec0018005000e007c32384010c1501c61fb8366803f196c0018005000e0a7c0018007000a196c00f84590a8e16a200fc0170c7a18e432d82d500e218cc0018007000a090c010801f0c7615ac3058015106e14fc30b860f0c321fa43ee858b047202b4065813108de0bb41458007000a000c1fe83430ac6179431189048c77005c31e86390cb60b5403886330006001c00282430042007c30585e50c8a14fc30b860f0c321fa43ee858b047202b406583fd02620d0c176828b0aba2044275864b0c460052317c20505c5171e14d88fe8b8b090c166885280e3) (ReplayFast.packedGroup 6 0x292e49282af056209e44d48054918b230c0fe8a3d13d6292c0968a4d06660ca44624a4d949604b451e81fd145a27ac51384d507820034517ca2f0c05290e40582329187290c5058a3d149607f44f588c306620c9c462ca2d00d20b8c4ee8055037e0a8c46248c39232230c2104a4b947a27ac524c98f0ffe291e017803307f92916127853e948728f44f581a313ee25d420d8a4309aa0f04006861f00d2208422c84010fc1290e10287d300cd29060fe82e4945f00245174a3f825a0b92519ca2714660ce251ec1fd14160b9250fca1f083928ee113871494731ecc3dc872b129e1f4251bc7bd146b15043dd4a3380a6264a518c20509a928be034860b081211643f04a2d80120ee44ba4a2b8f7a288429f4a298ea215243de4a27871e0c5c19c4a258ea615243df4a23856608ca426c84d0e29288639f82490e55287e4fa83ec943b099c1174a1b86c20e541d1417982f207aa3e5c00900291f063e0873b04861d823e0c7c10f9528662008748942f03f442549f5810a27d250ac78508021e7a509c4010f410b161b08395058928460288053058d283e1ab8315067928360b381ea93d727ac50581fd0015282e09681250839282620686f8940f08040e08152940b26b429f4a038e221b2c3b24a0182520ff24ffc6710a921d4a4fec7510e8a101c37149fb8e221ef439582590e221ecc3de891d0e7d27e62b88538939f273c3c349f7825a049420f49f581f603a200bc3b9002d27ae4f589f380da01bc17249f18fea158a4f7c26512e527b6200877e93d70dec4a949e98ac6156c153857893cf08b41198267015127961c7895293c70ac402a49e181be041c14349df809e0414084800d001200b441c80cb0bd6101c206861f130e18324eec0df083a116423280090fc2208400484010c3e0fb4050840d0bd527560e2805106ee275426a839f0ca6108407289db937227662a086d293ab0ddc0df846313aa26c44ebc39f09a927561bb81bf038e20c423183bf01ce26c4034839b063522f640588bc93a704a40918288914715c445149d18946126440b853e939f100422c87a0939b118422f89b9801626e24e5c395073611e2481c4351205272628b851910710e361c6831a9367015415989b2938f0e6c15949c587b611da4e1c16d046922ae12e88aa938302d404449bf842a06b24ddc5a1137526f60fb8538937704b41e082051373002400686088b430f040968205001516462d08590936f015419b83ea83bf077c11049b586960ff247ac45d11e926ce04f822e85670ad415980549363107420d80df06ee01524d7c2af0b3126b64d686e5049e1b824d6c25f04a61cba4b3c47912ce11c24d5c55d0ab6111c43749a9871e136a0e1c1c30015269e143812501d50a9615282a300a926962b189a3856226861578054911f157c2ad82b110550a7e2b5888e83ab071c0a941d183aa07420e9c1d3053d267e0758055024a0abc0dd828092b7194c2b149558a2e1464004470992b62554384495b894612d438540498092256a44fc049113d22b602488ac920b0124482488f8092223a469c04911a50096024802480070124001486f809221ba415c0491055219e02488668b5b01242d648538092214a422c049108920d602488348bcf01242f344fd809213f241bc049106d1a5602486948ecf01243b3469180921a42005c049001500260248008801b0124006481f8092207a404c0491011186e024861a8ff301243fc420f8092083a3fbc0490fed140602485008feb01243fa457f809215fa3ecc0490fb119e602486788073012401c433b80920cea02ac04900a9196e024865a8ca701243294651809219424cec2250452120c07a838b0b21266e251815d090207541124997894611fa489c4eb09b12446024843708660152483c23102c600ba47fc2570fa117c605185f091a307940bd4821809200344884171809205c44b48491073a2342405c04911fd17c602489730462202c0f2810b058d170e0f481e70469169e04f8265045d0eb6024865309ad0ba6024800d1225065e4838736822b09140c184a502b6120c2f485f10be61f742d388210932126c11b823b009a065c1128229075a04540e782e901ea01742e14987809210f42208054912b15a444a849892c30b542b4459b8b361efc334c5430f29166e2a085470f2515663db85410f71111602488871302265c26f84f109d6156432984f901fe0424222898712c20a1c2cd82330482071c0aa817704ce19a44cd88890f72151c3c7499b8f2226662a387bc911312bc44446698cd21e9a4c3c887130e26044ca4997930e221c4c0855d055a265640287549327136c26a81ff0391262e024800b001200342db4987910e21d44c0c049087210ec43785ac910f0124443855a92c3012415685ad0abe0424117495d80920cd4487848d092219941cf81e700a90ede1db831906fd23d6024837700aa10c406c841c9097048c42548df8846230e13f84da83fb08140fe84d6917b037c14346c389861b0a45cc2530e2522de0c1818502bd22a62be898700b9228e0a184769143130c29e489d843a0c42449c129011108fe16c823e9123150439543bd877a02023f6c04906fa0ddc06f80e700aa1fb4033486b8486220a426c74b02b61bfa425c08701d120e6024800910d520a605a80ab01a50ec61d8838d06811b6e0d184230836)))) (q (q (ReplayFast.packedGroup 6 0x9d450c8a28943f25ac22e869d083925ae1bd845b0835057e47581c303b6057a475c4d70a2628f428d45cb8ec2172c39d45918a8a1d12108c0991445072602780dd02bf019c0e441478b22057a059c14711d602cc108892b06ee24642b187f506c2156c2bc845d12d610724a7c94f0a7d08460a388eb0166127c1088a670ac6287c145845b128a022c52f810706ee246402a886f06c607840f281db098e0eb428981ad048228a451c853f0c2215244248a3a94cf08440a388eb14c7068c530c459083508460a388eb01661314108833114b7156c4f885789437020c017421191d6068c108841a883f03a40e183c1083d051e0a3868d14b6117450d841d06c225aa52dc14708b2296a52ec1ff06ee0a4c26b81b914c507fe26a81ff09b5296e0a3868d0836287c0d1433d8492096c37041d78a921d2a0a3c14708ca02cc19e84c5028e28dc2b981d6941b0ebc28689f98a921d3a1d7c5490e99075e23189db04220cc40bc831d093e075c1f68911082606e426d41d788c6276c1d7804f0372135c10185b500ce025c0eb853f0c22211c4ff85aa875f015405080a5020e026c080808b13f2002c1d749f980ce0a4c0fc8699061a05544d68a050c222124114868191221ca2108c3d105ea068c028805308421a040078992828f02cc19e8a370ae6131436d833106ae05e418e849f0cba10dc48888c507fa0dec10888390372135c10185b500ce02d40a3884d8f3e1b7620686f68b6b05840a94147828e19b2108c06b0172146c52d41479072051c10885b50c2214fc5028241061d1a76035851b12a9197620d837b07da287c52e863f80d6146a2dac8470b6a151427089970e9916d62a2874e8a5b1ea44e887b0867b02cc26342e982da08b20ebc2410d3a26b410a830e816702cc47581d7052e130c1c7833d14be23c20ebc4c9016623ac431857f0ac614a4536833111e221bc08382c103b60eb208ec74105aa1cb2059c179063a127c05981d707360f441f489110d1a253414b821d0c7e0acc174852d0a520c3408e812107f914b64aa890100ca02e404442e987360acc1e88911043a1a340bc82e90a520c3418482650b690ba61cd83d112220fa426b81d91445075e059831d093e075c49583770346246414b82e90a5a134c36e863f0cba0fb236ec13b10ed1976052809d05660154506806485d3075c4958377052e068c18e849f12aa10741f6845d0c7e029404e82e88c7f09d43a8874b0dfe213438a874d04b2299a0ebca7114c2075a179c25110f1075e2648361016629b419884d707da297c1bd829314c606e40eb800913721ad44c589f90b82182c13a89710c2a1b7449342938386135a059c31d093e0a4c1cd83d107d2244434682f3052e0d84539806b0cba29e420b84d314d229ec03280890c7e02cc1384a7b82ce062c0a94a7994ea0194071842314ef04ac0444a75837a136a32ec5770cb929ce2bb865d14c3145c530465d8cba14e2149c29314e30a5c261838f067a29be52f83ec92ab036407182e994b60152149c4c906ae0a4c49581a307da119420e80fb10960ff2149c2930a1614644aa851700160ba435a88210c3a21e42e4825d03062742149c4c914da0cc41f68a5f06f60a4a536c1a309a929ae13a86710ea529a613a87510e961bfc426874d10a2299e29f8a658fde21f2530c5190da727fc4dc429389ae29840e18a6303720a4c3694a6380aa072404d806694c3029404e8055120227fc3044a5f8836295c210429380120ba44c588211236172414988fa94bb107450f8157010a296e480806494b3273c3de4a57824e27d252ac79d0dea100e20187828e871d0c204874894630d842384a1b92320bcc1cd841a859f1d4c16787629417056c39448eb886a0f4246fc00901d11a3621583d0859b1d4c3dd870f0e7a1d8c12882cd146105e63468179062e136c0fe87d304fe108c09688ea8e73102439b47218e72092439048af837e136a13dc4010e0d05e613d88df073605e414b868d140224422d5c7ab0f7222bc3df4297897e130c179417982f2237c14b833509950a5e263817984f6237c488868d02f2122c14b82a3043a16aa14bc27b11be10d40bc8335085615dc14b8979941625e4171429780de286c4de417984f6237c48883e90d1a0e6c4a68a5505b60b74151821d14ae06fc14b817894af24441518a4313de076414384150d720ff252ac27b07360bcc1b0894d11be10d42158577137a282a51fc4db06f615044dc4a0b85c604a409683fc91bf09ec34683d107ba0d5c25e88de940307f40df84d709b60dec28d48df83fa2804505837b11bd282e0fe83fd13e704a441c48c38fb20abc2f3468d84f607f44f9801311861a34096800c93e707f451f89f29403104c26a83c10a3527ce50581fd04f6280419a89f305ca04a41a783fc94030f741ab8a0105c9294e128891c918700441be88c294a309d43aa4a4f88620152526c7450a921e1a520c109021608ca17bc2f705f211da51ec15300cd23ae1e0800c852f06f4475800a85270a5c149871694631cf43d887bb123a1c3a505c27b141604b42098a3105c9282e13d839b129a0ff40948a4093d70acc11749bd840a26f2462c3fd1096108a461c42301fe0494074427b93d628f4461848b03fa23141978a0b066a09ec5168069145d09ee0fe87ff1362107403481bf04f6135c0f5852d0a35) (ReplayFast.packedGroup 6 0xb2c4fd4175892618a40bc817483930d3c25e84bf00061064249816b08ca229c33a800d0391195e13289b28833229c33a865709b610644ec812d05110d3e4538675097e000c1a7882101ca23e4249817302d6107421188f512220ddc1be88ad089a182c465c129119523e633a88a71042124c072862909b623e41bb89b10c5223e402a810b050d23e60f2828690430024410434f897a000c1a7849302e626c446fc9110db60bd2465c109011122ae36d89b0869f12f425f80030cae19d43f284d7069e0ff44e989c8914f14644c247d383fa23e236dc42d149d19d61bd851709a918ee21583ea8a77098437b452b92da244217ac63b0a750b163d8870f0f761d8c39e825d123909f60f282c882f3079414240e9801a0394211400391be000c0d1827d07360bd445382c5084610ec008817901d201b432e88df0006068c13e839b05ea0b143ec87e503b6232a170c6930da21ebc38688ab0f4d0b1613e839b11be000c17a88a70db610c40d1842300220b1417080e900da046c23b86750cb90b8613e839b11be000c45386db086201540d188ae800705e4001801104fa14ac21d8317114e108c074806d0cba237c13e852b02f2000c24587d905c21f940ed855c8d0b1a14071452b82f2000c18b88a70846004413e80ff01d201b432e817900060c5c4538423002209f407f80e90236237c1cd844d09160b843e9852b08ed05e613e839b02f2249c02a80df1159249e13e817911d722bc20b896c91bf09f44888437114e0e6c475894d11be0c5c45788c491bf09f41cd891102f2237a475c27d12220e6c0bc832f11bf000c45784171159236615282849157045439d48a7915609f420981ff114d232e33a855c915709f41cd8179082a22b400148a788c61194006480d88b6117400647c985920a0213ec27d062e0a5a3b5c71b02b61c0a3a1c56306562682380c73b05aa1d8231dc401080a1daa1eec7c9049e094438042979256007c0ff800c84fb000c0bc829704fa000c0bc88e3052e000c0bc856307b909f613e838f134617e613e841911620a240df81c500aa041c24e8a7714590f761ee89750939179632e83dd88320a0a13ec27d08410a5e0018179083610744d8838f06f606fc1ee8297050206fc07287ff03ca23aa1eec63b07ba000c4d881bf083a039420d837b02f20c7424f82810ffe0a8c0f285e50ece1a6400545e58c1617e42e485e50b821b4c0ad8a648c77000c20d837b083a03944d881bf09ae144c245863b0ffe18343098067147d1b4e428853e8c77000c4d882af0ac518360dd81528b33282c38743dd800605e41ee859907360fa4488830590160c1452145a3854227ba2ccc5a307ba0fb404e89710b32182c4c4860c8b33000c1ee817907da02944f285988b4705e400183dd07da168c31d891914c118ee1f680a5066216622d1c0a5066e1666405859900a90f7600181790c760f442d183dc8c77000c0bc863b12ea1b4c4a986338c66182a369c00302f218ec530469d92ea19864a980690cbb13540ff851a84fb09f426d45a389160ccc40585a28c770e3c0d1880b0916168e1408283148606fc0ab449d80ce01a403289da8167143424e402183fe007c45340038166122c01083f9086a0f741ab84c1097a000c51445918a921d42001c42f086a000c041ca4d04ea2862001c42f08761f6421a839b00060af42bc8a23045a0994054808307fa118c232841303fe002227ec7c30a7d132e2a4872a87f319c451243398306232a108c85113f214fc30c858b0a921bfc3a0872d05aa22aa010c0b30042156c2b183f9099612fc19c8337003e1fd41a782108997156c2b183f90916132c294867509ae289c0ed84fd020e23c21fcc357066612f43fa8211859a15e20f7c2b30b45070e3aa85450f7d057e1b0835708b211cc1fe814110961072071c1ef0ea9021e16a87408043038c0598087004212f4245815e81c702cc0438337004212fc24580e312aa28f2071c06b031624ac2698a3d01c6054c032415f803e057c26b8293038610741f68a5d0393002451741c3839213f40dc88de82bf14644c585491371021e0598021097a289c51984d509b6145c49581c28043057c059848b00420ce419b801f14ce021a090c0a107d9021e043800907da07fc04d8a5d00aa134c0fc81ea810f19742c840218042007e1bd801e804305e4059848b02be130431d86d30ae60ccc090808707f2198400481ff0832022410980550422024c080826f0041084e0dc821303d5198632e85e50c1216dc30585c10c2a0944493412180da01ac34e851b0cc20c34090841c8da711644b58087810e02ca31dc63b06f6236231dc0b30666130431d8a6702be122c535822d046609c404f809500aa1b4c0dc88ea810f0ccc5338357091610741fe8087005e19760e188ea8c7715d451845cb8e56095c3b242c384ea1d0c514415f8166122c1618339066e172c32e840b07da299c231809702bd172e4b5834f0599107e124894e8673289c19c8a3309aa136c0ff8051001e107c036851a85870b0c059835714760b3622c8a1685872844059848b059a0ce41618a1114ce203431d887302bd164603386d2859b15d414580b3066a13041668a310b221d4438687af0b961ed22c8c59113fe284a50bc41d142e0ff2533c06d0d3a28f6232841c946311645184a3b866a130419982b3149a)) (q (ReplayFast.packedGroup 6 0x1664110870b0e4609644bf42218b3209d448884df093e195411082550da61fbc0ac46558e2a193437f422181be08822ccc9110b1b02941f6458388f204044a2426184c2165229dc40d0de10986000858d0006005c264827b0a3a127c12a82e713fe15242a086550daa1c3c13087290b320964326853f0c22211c424887d133608a4112838b01ea160a130c7cd0a7609822ffc2a5091109562a085d90caa1b5438787630bfa1ca42cc82548bfb1f3436e458d800618ea13dc4ed06ee0f5c19884330741059603a807705dd0006000877f0b2a0c342c64001802e1324000827b0efa0c340b245d39346174a2f3c2750e9509ee186827b061a13ac00184e70a9e14742a485e70d7619043a285ff0e361dac2fe82558c9a09743658611108e2124112825510fa0a6c1c586008bff13ac4378457088a1f6429481bf0bfe244a327c3a5092d17fe20b828689cf13ac1bb83d708720e8224dc489135e278a22bc86f0ac5000600b8001059f15043d4400180021452130c2cf059617fa09dc4010eb9000646180170992000412e825104c211641ed845702761cba000c45900010b3e15982cf0fad000600b849f0a7e185c41984c90936000424f853f0c2e1fa41ed84570a82139c3b146139016122614182cf8502037c24440019176127c29f82e70c2e1fa42268611108e21641ed84570a3a15040008729059e17fe48e873c84f709ec38145fd8afe1d622f3c4010bb315244b245958a821ec22c6c4010f31115e276800308ad14562a0870e82f31ccc200873682770f6c2b88179114611dc28b8519027617aa273c49f02f2142c44b873c859f0b2c167880b0502238c14181bf02ee055c119449b80ee01cc24f819b8336060c355417987b615c40bc84ef12a105e602a814102f112260df805488af13b41bb842d07411136015802909350c7e3ec89b0861b10bc16bc56b10c507461bb83a082ff101c37741198232115a0b2c4010f2d056624f831d1132000a03fc1d900fd01362b88143138900060ad82590a7e184442384830c9a0e2c30b87e91066013430c858b1092000428a815905ae074427385ff0b8e16520acc25900ba17f44cd84e68003056c12c853f0c22211c241831f0c2e1fa4424864d02fe09544ce8001045103e62b58564810703e40a24017810605640f9830d0ff215bc278801709260844528816f02ca1f644c9837713e10c3604187bd0f6605640f98765061a1ee4278801709261d540aa82110e5623fc3f5858c842317642444083889a16440f9815909e2124c186844d010605940b789930fb20ddc492855b13e215e41bb805501fa1f64417408383e605642788493061a113424f821101060adc244c1730fb22492041c02509e218a426d837713e210d4041421189e2122414582110bb30794278816b10de0ddc4c9457382e61f642b144f38a921d12244c5630bce10bc2bc444d82b213c400b430d82b207cc27d8017061a124c0b9816b0fb2264c492837710dd0c360ac81f309f6124c226855b0bce07943ec415982b20c340e1448788b20ff21e4c775080a1e121d4c71904921cc21c2c5d90e350c360ac89fe84df10ac4b841f3890e000a0acc017091213cc433815901be202c520870082b3005c43384f509e60c3424383c9098228dc06f80f109be127c46a86110c2e183c310884906aa189c0f982210c261a7436c86590d361efc388876513f61cac39f87b9041a0a7435288c105a60b44291815907520e142c74221854a1c020f9c8d50c221884212810b086e1b6c2b98613118627ec165826f0c9e07cc11048c38a822852309c6130a821cf416282d50ec50f261e48a36902715043de43c981be127c1e482a511be1c0621084d1050d0f2626f87c307921c044d883eb139d1c0626f87c3079214fc30786270d3b198422789b08cc315642a087b10e7a1d8c2868960879314fc3088621084a1b6c1e486138f7e1d940c0872a879315043d887750f6e1e7c28683c883bb0a8c0ee828087930f24409430d89d2005a137c309061a04f413745f98e021ef22f2c4270f411746488841c883316ec40740178006005c24981750832113447c85d10fb22494158805506ee1a722e8c1e5140223ac492444d897e14a42e844199186156a0bac85d02e61f6200bc00302ea10642fc844d11f2182446580170bca07f409689b88bf317e400b85e503fa04b4410441992a6071c20c837706f6135c0b480550a36037c0fe88b08bf323e4465860a889b05d400185f9092605cc0b588f9089a005c32e83770826202c02a87d313b9113647c88cb13621984034806500ce1b6c488837713be11322fcc1750c26005c2f281fd025a27622f2c0170cba0df420983770bf21792309c1750006127c4a686170fd215642a087b10a1a12640be88f911961984309837706f6071c4938152929b05d424f800311f2232c2498a4702ca2352493c16909ae26c402a851b03fa193a465c0e703921ffc2118a0103fa0ddc1bd80551196002247cc37d11eb0c6c26a83bf0cb910664a981c702a60dec26b82030a350dce1a4831a869f107420d80df06e601520e4c0e70ffe25b4141842312221b6c0858391089905e636d847482eb000c25f8675114e07244dc84650cea229c4dc80e502ea124c0b9816b083a108c1bb837d00aa22b4465860882eb19d445389b901ca05e4458817482f3) (q (ReplayFast.packedGroup 6 0x27ba08cc017059e04642ca41ef880e1bc208cc17f0002005c51b84c5098e127c2a0811903de14fc22c83aa83df1edc28686110c2e183c42387e90c4e0564427856902fa27fc165845904c2195424e81c711c6179c2da889f1361057e0f7815e8233113c000854102fe005c51b84c7093e046429f83ab8e7a09241ef8728831306244df4119800215043db817f002e28dc26386170c1e1fa43ee8623109e0d0c1d585390e521b5434b84690822121c056873d069e061c08c4539889e0f7e13185490ea609ec2ce436187be06b20f7c3310c75057e21581ef0c7609ec0af434f849208e20bfc001002e28dc0bf834f059e16542a087b70ec60d84394825711fe185c30787e90c4e1f7431183430cc214be227873d0ace22cc1fe44c985aa1cf21b0c5410ec6127c1b08a450e790d862a0879f0c22211c0ac85fc869f05fc4618a3684bb10043be417f800215d400b8a37098a05fc12a8595059e15043db87630e521c0447f4255885609bc4a283eb014a0d844b3417f88b216540bf8017059e127c0008a3709fa185c30787e90c4e1f742ac85410c461d8c394834304ae121c330873d015a159c11c417f93fe00042ba8017146e131426382550efa09ec12e890504ce05fa12ac017000228dc26384c50aea127c12a853f04820974482827b82da058c36d834f0ffe127212ec42d07aa11c212ac611108e0564003c261000e1ffc23a841d136225ac24e811b055205b44ed8a0711c5001e218842d0db6202c0b681bf12ee279a000c00104aa14e2000c0010f7a001c261877704ba070e20487a0800f000400387bd04f61d540e184590f4209d4297853084f7005c26480010e22001c3d587b30f7a127c0e1825d0a72158439582590c9a09ec29f84df054a185c00187e90d96118c23286d28ac31e842d18a088a73001c0008a5884bb116400341c3802e000438887bf000e1eac3de8765140609743088847109205640e187a1139e103437c87cd0e560a7431a41c38c762962003c1c30afe001a297c52f12e22822297c00104ea24443d087bd081a1be43e680a304ca14a62e180028793101c37c41c38002070c000800707921ffc3eb898f054a182427684e68793000400385290f0e244415184ef037e0f242f282868a53000400387bd0a520a8c36d8a128a5300043de86a51425001e00080170f56001c297853905161ef424f85290e56172c47d853f129e1c44308808b108e05641f884c30aa31d743bb4529800e000429485398f7a10d421787188a5f001c2b085390abe14bc2b1453980021ef421a87188a6323b43d040078002005c3d587b30f7e17b431287570ce20a2c3de85510a6213bc0f281e105520f2439585cb000e1ef424f853f0c22212429884ef0792014c2158577129e0894045815b0e22130c2f2842306f60e8c29c850b0a3227444dc81c902fa183403245e5882e039c53a86088aa31efc14587bd0f0e1fac33a84df03d2154445585e48ceb263c003c7ff0c12001c33a47eb8516042c10783c90fd6202c1c8895310be18223f5c49f0e56172c29f861110921014112877702b6130c388475780021efc3ab86708fc310143bb475780021d5c3ebc7ff131e18240e388e3050e049406f820f0ce91d5e3df87bd0a8a1d5c3aa45ed802e00043d587bd093e161c501853f0986172c3bb85ed0ebb10143c347578d4a1e843ab84ef0a6212e23abc6a507921d5c33a86d30c120dec42f475781ca1c642e8872f837e0a1a38cc4b90f411b4e33a89b90c1207144bb46a588621b6c10786a5037e145c28c89b901ca0a1a352c1bf079224044bb86088b07120c40d86a48a67037c21083b90b060a0a186c00d0fc10886131816d0359000611086d3061a0002294c4eb0006115c443853303a10c362c884eb00061c2c18681d10a66156a186c4eb0e162692000c00109861b4c11085290f061dcc1ff830d0f391c2e3ec8413115d1b4e110800109d6000c26186d28a5313ac0018435083a106c2b1898f0ab60fc41bb852902ae255415789f48da70c342f182f4844328d44ff82210e16150436946cb86fa1b2c06f84370841088611080170002130c21583eb000624644b7820e8bdb17b40ac869c8e17000426185410ee91c06308884702b218ea110c22114691bfe04b89c08d7b212c35e83fc8c1706fc4bb81610c151bbe09c89f48d3b18ec34e46dd927a1d5a33ac6750016146414946d388121e7a365c37d06362234348469d8f9a102a0b0c161037a07aa2fcc26902860c422ccc37d0c59139e1bb895287c70ddc084805483930724449800887930df433a88a701d10b8645e80548443000426185410791000600084eb0b3100062cc80030002005c26484e7044210d42b183f1020e152402a82af0ea108862cc857f000216440008599002e132400184e704421c9c139854f0e1a247c3d3815b0ec21e0c3d7873b0bf20b840c1880f0b7221241f18228844321bc22b855d0fb214a40df89010fca088232ac0e7039220c41448465038a00222f3c95311c6174e1bb82a48b33000451a458385b60b74410422192ee182a000c0170442000427582ce8003088400b84c9000209ec2c18435061a115c2e985e68b07005c11082ce8a6324444d8426186fa0dca110c0010442095621a84eb00060faa110c0170992000413d851d093e098426f84ef0a5e14c410789110b06) (ReplayFast.packedGroup 6 0x184442381590c7624fa08cc7250dbe0b3424f84070e3618ec01283630e2e0f0c12f853e81070e944a0407d80fa1ba420086ec80fb1034203877a8043001c03880210de201f400183eb080e1dfa03ec42f0a75008603e80070002020c4f883770041020e00b8001098a001c03e80710d42000c13081d108b2287c20e808308e60d6c08c40b987620d041da84d480fb00040fd80070872068c3fa80170002131c3ec821902c213140018261085e10ec0388099093e291c29c82bb074201f41af81a907fa231410980b906f620e21d0c53f067a0b36490871e857706fc4bb41fb88c6104c32e41a38002001c21a842f0af2068c038854913f9068e21c89a30ab9065e0fd8151031901c600b8001098e131400382cd06ae09a401b8071002e00042628197098e001c1668269006e000c15d826108721f643fa82190c1616420cbc0170002131c2628007059a065c1ab8269006e068c038c4f70ca610ec03841a386ae1e64134803703460aee2b182a70fea0aec1bb842114be212c06741a3886a27b20cbc0170002131400382cd0742005c00084c7098a001c166835704d200dc0cb849d09ee194c038c13d01a6034405080fb10620d04210841d034601c224ec1970ac6001a0cbc0170002131c00382cd086a10e43ec843b09f208640b08003093a005c00084c7098a001c1668357006e026424f826100fa14fc1c284010e3e09240cb407d8c22185c42387e90c4601f41a183b106820ecc21188c501ce01a224ec0170002131c2628007059a12741d0c7f5009210e41bb800307420f3432e449d86ae1e6c1348037093a158c329813d01a602841f2449d886a0f921abc56f0286250a166c007002e000426282cd06ae12742bc85910ca213f64d184390ab5127624e86510b211276217800303a210a64d1859086af0004166800706ae15e421386530876157a213c55d000d0d5e003842f06ae194c27c859101be26c422d845d10420ebe0e2828686af001c2178562859b001c2148427075e0004166857906ae156c00342cd884e10a400382cd075f137c328852e859b005c00084c5084e10a41ab8099000e127c00181d113460ebc27e86170fd2188c1a182cc884f10a41ab8099000e005c00084c5093e1d7c39282570a7e18444238159093a15e42ad8653020e0fc4213449d893a19444fc449d83a2268c4fc442986ae001c00084290af2157a214c357000e000424e895b0ac6137c214852f875e005c00084c5098e00dc04c849f078613f2294c0a112890f0e286849f0c22185c42383550fd214841e1807d893e14340ac807c893b256c4fc8429809e0e2622c89b086af001c21a87d9085e0e241578356884f1e6c1f2c4010f010e260008007085e15e421d85ac86af1524170c74908021d12137c001000e005c26284c706ae005c00084c5098e001c0af826f0af1026600380dd002e0004263826301320adc11640998712098c0b185a5056e158c27b865309f20b8404c8a5f06fa07b2170c0df10c20b821c4c263056e0ba43ec435784c60adc01b83570ac6194c04f813d01a50d5e0af82b70fb2154c0b682190442084c0b0818c84df09ec2178653000609bc2b1427b84ce027c09f832284df10bc443886f0aaa07461ea81d081bb001c00b8001098a131c06e857902bf260444340dd885e116420e80dd04de18ec1ab81198d72121a06ec42f14c2068c22c842f083a2984130837710de115c27c865302ae03741198163148d001e51b8119000e1e840af8a0884ab098430480e70caa20c416e82db1371057e08c849f000e057c12a8a2b0232127c00b8001146e1eac3dc87bf0f66001c3d084c502be095420087870c22185c30788470fd21f7441e81590a8a05543aa82cf04f6098430442cf838e054c0be84990e7e288428582370596186a13dc0e70dfd09563d08a3708021e1c0bfc3ab1411057e08c80070f4200043dc80170f561efc27087b3146e127c3b2815f0e56172c47f829d0c22211c310815903021094213894f12721e1a0afc119000e1e8451b8a090232001c3d08017000228dc2638267080205fc3c340078232127c0038a2b0002005c2628a370232001c12a84c704f61be4203878708b2057a13dc001002e28dc08c800704aa1efc263826f139e19c413d896284ab127c3b280f7948a1cfa003c01702321eac3d98611108e05643df80010f7220f424f85ab0c1e1f74310846909c228dc26284c708221164003872b0a8a05743aa80f704c2095437c84070f0e10ac43d882284ab1cac1348143006e034c068873f1442022c0568a1b0472253c0e382cb11ed03de39586590db21d942e5829d0302253c1c480f707ca10a2003c017000204643df87ab0f661ee4423883d02aa131c00382630b3a19c2003c0170002131422c81190f56211c0ac87bf098e15d42a28255000e1d5208cc01702320b3a1efc7210a7d05fe4b880a30f9a14a44884119823228dc2b08a3702fe04641ef849f0a821ca424e853f04921cf224ec0170002131c2628a3702fe04641ef8559093e14bc2a087b10a1a00dc30886170c1e211c1aa87e90c4e05643118569068627fc165836704c219541e183b1093a148426f89528a5f15043d887290e7a092429f86170c1e1fa43ee8623068614ba1efc3df0ac114ee29d87988ac3150442645398f36103437943df91860eae3e68971138e))))) (q (q (q (ReplayFast.packedGroup 6 0xb9410a8201035a08840b18055005e0c941ba837285cb20e4172834b05420a1c0df81c700aa00bc19288e085fb09a404f8231827a0c8a0c4c0b7016a09a401b82fd03120d241b3838d04d208c4191813d033d08c6134809f018a08c20c4c02f02c6062441c834b06ce0f34159822c85fb02dc05a8269006e0bf4062813d0aaa20e40cf8325005e058c0c4455580de241c0098325031a088402a42fd875603742608a0f016e09a401b8323013e08c41928a1b02c6062441c85d5146e0bf41fdc4010fe10bf622f83d506ce0f4423941ab82c60adc4f340dd816e037413480370146027c062826f143606ac1a4836884df004c0b1826f10d2002c1a586ce8357286c19282b300aa08640d542318566023c02a41ab835606340da41ab80de01ac10a81b501020c1a0cfc2b31386015206ec269006e08bc06e81b505fa0c8a06ec269064609a4118819f02c608bc06e803702860c040678037031a01bc10181ab07f60d02089c0c707f90446089811104711536522881912c1093612686f48a7705cc24741fb801a07ea288c9570e6512ce21886db096305bc33c449d892e205c52241878a22061a235c46b0a490aee15d814d0319061e0c38498851f0a3c3da87a509661dc2147c28f093a1dca147c4af096109de12787c683970a3c17581cb04ed14e6278890903e6124a29bc7090a7d14ce01b80ca8a6300dc0d8452f84da06ba189c3130f861c9a19ec33d11721b7a295c2691135142640e853e89fb10241cc44ef894e12a43b8416982d2123a264c82b00aa158c0f2848e846b028c11a417184ce05c225bc7a90e52193438744b1896e1db224ec4b10f4d126e3db84af0f511246428894e890b04dc452446d853a253a099c13305d9052652182a903b20a1a082c009001a00b2080c149020204141f6442989921d8a0c7c051031d06ee0dd828683930ebc0e444278666268a201c1e702f50f860df886709b50f7e24881e709190f5e1d0873e81d301ac03680e8872b192434386c50b1d0d061b58369072a0d02043c2391102021a1e3ca0d0a9204742b443c5848608e21e1c43b0fb220ac2eb43b183d20b221d2c1e50fa50e8e02781730cf10b464ba860882eb13c40ba80038926000c247420985a2082417740e986fa03a21d0c5410e7907d60db81b303ea06321ccc009001a002c301438987320d021c1c21902de0aea1b6c3d710a90576272815d09010d8e2788a4a81df003c07742b5856a169a1afc903106d0d5e24288a88393039c0e440ef933e03ba1a3c4d10fd90c160298304863f10dc09042218432088218ac2730d090c4e11187c0859b0c5c32242c783d2227a15dc2690d8d0a5e29e8537074509be0b588d284b707fc12d426188da0db41b583150d190976277853c8153021407d80a884b718f426d421380da18fa0fdc00b0f9501c6004807083af0914393401b8122006a0e8c0bd0a1106a6492841d03ca03f402a413b82761d6209ac59f0269068e146894e82c321e4522861c82bf196c0ed82c682b3047c09480d081bb098c4f540bd86ee275a047c219060d01c6005800d0b91008620a852a802f0df414b4007816a00ba000c02100e21e843de80070002194c21d84010f0e04845044001802e01c400380010006058401080710a61020e0df82bb0fca182200bc02100e2005c00087bd000e15e43b287ab0f661ee40af872b11fe184442381590105006e046801a8107284c2f1878680e3005c01087ab0f7a001c24f842f00e20d5c2b7885b0df21cac12d853f0c22211c0ac863b010501c60108765002e1eac3d980010f721ef434d86590db2001c2a784c5093e104403884df0ca603c406e872b0b9623fc444861102ba211c0ac89970c761e1c08c8321011a011c4a7828d0a99020e203878680e31d9421780030c7607443c384570e56172c04186f900e2023c3aa828d1471020e3dc87650f6610bc00181d108ae1cac47f86190b16183c3ee86111092211c2e5863b0f0e11a43d5869b0cb21b6424f80bd00e21d541468295133628e4046811909c616042cf873f0b8a21ac08881348043008400b8001098a001c3d380830cda008400b8001000e1e9c3d187a50a1a127c13781a3035218ac2c383de835313e427b81a90ad21524165849b0e9506a6227831f03ad068e00b8001098a001c01087a701061e5c0d1800308020fac3be41a3886a0972041c42f0a921d2c03884f9071101c6217800303a22692010c0210002001c04180710ca613e40d180490b2210ec29989b0834715e42c8865308760266328855e80e3020c0038001000602640388161886a0fc44f489f106ee297a08cc481003611fa038c07100421bd404184030f39026604180010042001c2bc842709fa1642041c021000e020c27c8459063e1642041c007085e00840008017098a000c0e884290ac50086010809900e214ec37884070efe251449484591045008624f8017000213141a88007013201c401084df0ca603c408c816101060cf429f40838a1a184430b8083108e0d543f488590902265c4a58521078e188c0ae83c5008e0c4c2ed834682c3058400080710a7105860008017098a001c04c80710042137c32980f102320d4424f846902c2020c29f88ff04b61b9422c83e0810714343088617108e0d543f488590902265c4a585210c4605741c1808282c3127c379825b0a7e) (ReplayFast.packedGroup 6 0x8e1fc8755100a10bc04380250046158c08b871508ae0ddc53041178446233c0d44023810e008c4024087804a194c07884f10e9613ac26f84690e5a1d4425e84910e9e1d043e78611108e11fc30c858b0c1e1f74313861706aa222439686af0cde1d54071825f05ae021c0e98745022e0e9c1908356897b128c3a643c78a7223bc49241a98a9220144ff842f08ae1c543a8856f0ad61d043a7825703521d2c25787cf0c1e189c3ee874d0e5a09be286826e835310bc29c84590351097e2a4874f100a27fc21a83c70e92009412f8563097a14e41008946897b10d42b1828b004a1d043a584af11e2297c294837704ae12f2294c08b14be253c1bb84bd88ae1c5212fc0250e82137c0e486530e9614a425786e304be1f3c308884708fe0c742f143c7900a27fc2a483c6894310d452d43c7886a11a42068a6f11e21b8c1bb80a10ca6296a16bc74913fe201421782d705ce0f1a248c24f004a1d02214c16f1011061e4a3843f0142243441584bd02d2025a025c0450095039e1118490813b12840c34065813a019206dc0db00c9038607080648127024c0324097812e019204ac09500c902ae07380648023004405540eb802203aa007c00f01d502ee00780ba83df07bc3bf4311849e1cf2185c4290f7d08ae115871283bf0c440ef830a839303fc27883f881ff03fc22c8595102607242ca80ff0a82273a27ac873075e00220e4c86701be13d40e4459589e2219c06f84f50f3e1eec20087850393244421084d1050e278441a40ff90ce037c07f84fd0216107207fc86701be209427a84f1149203fc03282c7021207222c7c831001103fe524837b084603fc0738055065a01922bac14308e501c6084881f086a02740ec807083ef0adc42d855d0212194a0efc1f703bd0916145895a8333060c12284a503310e361c68972888706441578651103e156a115c71705aa1caa100c10703ca08ac160418b8402062a07dc4430fe902260448064810b0ab40028287010a03ec0384561828615c41884531873e14c215cc8090572227207cc43f01f1145e27888e70a72145a29dc8af02c20eec16642218abe08842ae451787f6158a1c9c5070a7502a6054822e80630e4c1cd803089cb145c28c8008899f1284287864f0a4104160368104861b130c18642df89d614642678517099a002409284e50ac21efc16f82dd13fd159e1b287748ac319c42758519099e145c0048125099a139414342df850e0b7a272c2c713ee166a0aec4d70776136a025c4a102ba13940254555850e0a0409282e28a6322b40ee80ff00a9026e04d80648a5f0a9c14043398f661d9439f871106721d5227ec1c7050d12f64c389b68883029422083ec893b24fc379407d80fa29521d6c2dd05010ba616e8008834b0694188426384c61b9c15982e8873324d43d040d981b210821a0c56f0fea0c2a186c5310a5d00b601b802c8607028c4a340b5869202d2179c4c102e107ee0138029047619aa0d9c269107506c6278855b091a0e6c4224157873a0faa082c06f05c501a62b485470a1a1e3a033c3eb07da0e740ab406580d2019c032800880e30ab44d3895880671f141a0403189e224b2016c3db09860daa00ac21f0986236a005c56b087e218a004c821005a002c004800d006200540388a47089e1ad44dc851b0a1a003400580090a7e183c2a485470c4e16dc2d481050ad100b6005800d001200b430e824f0c2900b6120800b001a0024016883905e6170443c8253049217ac48d80cf10da00bc05182f4806300c4006800b001200040198467148d00ce35f800b001a00245238547139900c64108031001a002c004839908120c34523898d139900c6410800b001a0024019802d06d20dac1ed830d0802291c30f86b5066a00c2038c00b001a0024019802d093e1ad441084a30952129c0fd807107320da41b5833507b6187c200830c83130cd425e892e82c3013c0df83ac820b0b2c30d81bf020a275402a410585960034005805101be22b44ee4031861a26e4410846709fa2084006800b001217242518879006214fc0b082510492094c2e0891b031217aa018c821001a002c00485c909460c743088619108e162c23f84830a92137c2db89d902aa21e400581051042003401880090e16217448d824902b617040d881b3040e0c0c30e82d512f50c0e15383030ac9104e1f58413063509be16a82390ad202b4227849d06860ff205ac03704ce02dc05a826f00650fee1cd823314820fa42254315858e042c1cd83170c720152168c01705a104761438281024a18ba071c0e3062a04721e6c96d0dae0a0a1c6c80b06621f321c4c7650e5626443df437393460a0a183c74f0e96188c3a642e985d201520e6c631111a16620c8c55d0abe13e440f414789c61ac2025c4810a46012c0e68191028d0bf622f89b485cb15742ad82af10110aee16389aa83db06d40d9821902f503761348037057606d2017c0dd005e00dc13480cf014621b451b81ab87f617520c4c03704d200bc0678095014621b431940dd81ba00bc01b8269019e025405182fd03560d240f640dd806e09a401780cf012a028c17e81ab03da0adc43680dd00aa05b44f340dd864a0da41b384c3079a0e241cb8562805f09a406e8189056e169411680c5034a00bc1834221873e112a0c4c189005f02dc05a80dd00020bf40758269006e)) (q (ReplayFast.packedGroup 6 0x1b3414e85cf05de1acc0cf86bb0a0207b20cfc07500ee066436c829d0b9e0bbc3598401033e1b0214ec29d00e61a8c36c80790d9a130c0cc85870a7e128c362895d0d761004360827f853e07b203cc19900ee01e413f429d8d6e0a7420486c0853b1adc355819900b6016402b803f007600f436c846f0952067c3598165948a21040b2419f833e07b62a086d483371aac0cc80730d4601dc02d805900ae00fc01d8079007a1b6416a86b3053a066c35b8409081e1b0434f81a908de1b34277850d03d90a7635586d905aa1acc0cc80730d4601dc02d805900ae00fc01d8079007a1aec20084070d821a7c0d4846f0d9a09fe28684a703db20543e8419b8d561b6416a86b3033201cc351805b00b2015c01f803b007a099c1ca81ed0daa140436687cf095e185c1aa819b08dd07b62a086d88387036c02a419f8ade0a9c17285310abd06660e1819903da1a9a0ccc199033e070e359824f0d55067e12080730d4609fc35b840f080a1a7c35d86ab04921a9c0e18971088210f40cf427f80e61a8c355824904a61a9c017869e84230ae443b419b80ee01e4286852480e71b4403982510d5501ce02b8059007a016c01d803f08de1b44255858900ae016401e805b007600fc237807700e61b44255819a83bb0c9c1f541c3880a103c0e141998d82100420686bb07561a7a0bac90902ea0e4c278848d04b606641c78a27103e115a0bac1750421070e35d80a30d3d020e041867080cb01941f640838106153c0e181c505b60a2430d8531068e1464530817e8387020c2a781c303ba14c42ff8a4906ee13b4210817f101a02aa0eec1c30f7a0b744dc837b03ba18b426e827904fe12ec211821d9222273a0eec37b0106153c16f89bb02fe108c45581dd0155070e04187bd0a9e071c0e188070a1608744dc84e50f7205fc3d9873f06de1c4400d896a843b0b740728288838713341bd82e90ecd020e04185e712a6070c16e837b1371020e14e87870f7a284c04182cf0db602ac10e85d3097507761be87b90f7a16640ee850b13761cfc20d801b0f660dbc38840838546020a167c37d002e22bc36d429d83860a741bb837b054a0644004429d92a61652133c4c112b9095613383c88477086402a422380aa261c421421d92a60b4210bc2cd07d507b612486aa83a715bc42940b5842e15c40a18561061e0b1c4de401b8f7a006c3d0817f086a12e200dc7b30f72000c3d587bd0946000434d86d90db610bc21587bf0f0e138420384050df21ddc05a872b144228ac444846d0c22185c307867102aa006c18e88490fd21f741678255071102d601b816d04ce02d40fa80130d9d000e000800303da1efa001c1d30a9e05fc36d81c9000605a40f280830b3d074e3de81d30e560e8c36d89110e31074e3de81d30446087414e8787078608ec528429d83a6284c10ec6db085615c410e84ff0f0e14f41ed87e083a71d9414e81d30f0e1ef420087a108621ecc39f84b30cf21c440aa84ab0a69074e3d9873f122210dc0e983c30cf21ddc38881550f7a12b429a43c3922210dc258423b922210dc1ef84ff054619e4197816903b202ac14341ed8fb2141c0b4842f00060f0c1c981e5010629420c8c0e50ff905fe3de87a109721ef43d08935030206443de817f0f4106463dc8181032216a430787dd0c2e1fa430887bf09c21ef43d0872b03da193438841ed8f7e15143aa85430f2a211c3de840d0df200dc134873f144216ac056823b02fa1ecc3de84af08f620f40008155059e07b22d5c0370a8a1d542a18795108e1ef425780cf0f66000441e835702aa0b3c04b45a98f7a12bc3d08401081a1e1c37c83ab14550e36003808883870b6c0ff83770bfd06463df86690f5607240c88001091906463de87a109721ef449b87a083031ee40c881c30eee16a43df87bd0f42103420086f90f0e16ac3d58181063a0cc42da897108da09041c685f088db12bc23645b5895e172c236c7fb0f9d060625787650f9a1cac2e587cf0c2211b4310808b110a06022d5c765066a0fbc3e687b301161cac2e584a708d916a60e1877703221efc3de87b90f42137c27087ab08021e1c42b80010b35070e0e187bc862b07240014191832215e448580870f0d06462d487550eca15e43de87b90f421cac2e5828d11d21e1c2d586111092089c0458191119e23c43de87650b561844424828d044e022c1f683ef062a207c16381db0a5116ce1cc87bc8b571f443d945a98f7a1e842bc84430971026604c855a81b3042c08380d906fa02222d3c42b01ca117420e459f8a8a1d522c1c0130a5112960f2810700a90d661ac80ca83332424278825b091a0b34199832900de18f42944035853a1eac3d98711094a056c39f86a90b0616cc18e88330fd2066433e803506860da22cec3ed07d6028432987428b2b0b4445789108a731f4c28d452989ae136c1dd837e89eb1a6428d43078c2e1fa433e8549060d12f625187b2897713d4072880089230adc0ef822c883f207c15e881f02e608cc40f8173089220ac1f4849280bf014c282805e874f102438f422b8df61c9c115871314a61c8a09cc20513e502d61a4834b006e02d406780d1012a04e40b1886900110d5e1a4832712bd0b5e2b8821f07b6228215dc46508c600220e9c4ff116906ce38a8751083e1cb20d4c1430ae206ca08bc4bb1181021e0c882bb110d) (q (ReplayFast.packedGroup 6 0x15e260890f00ee20ac02b41198aa6048432940e9800e032a06cc201092501b634e83490825008601080e906fa24ac48881bf115e07a44be4035819a032c0d0826a80430394010841d086a04642e8896d05ba06fc01e81e103ca0b1c2d38129086601b42bb84d70a1600d40a9817d000213d40c5825d052e0ff41ae81b7048201ac2a0852d0f7501ae3de87ab13a21eca01ac0e5004217440df841d12da0b7401e82c709ae10d408c82a903c20794165806b12f200040c68213061a08ac1628541006a1d92010c12d0256008406c892a8233039408c896d12221744495812b01b30394141896d06ee22c406c8054823304641f780e5025a174409481f3065e03fc0b4808882330394096841d0ba20fa400083de822b02ac21040f98dfa1c340eb873a813f0a6c099402f813e00ba06ec05d005d012e4c3815700a9005600a804a81af00540a34027804e00543f140c9802a1802063c027002a082a05ac015004e0462059c015004e045204fc0270af501ce01380150fa9017600a802700b9011e00a8046806700542c0402f802a15f2015c7ad0f6a1ebc38687bd0e7614340c182d9112900a6132802900e600ac0a183ab005e027c22c8001016a0acc0598033090e08bc11680c703be0da41308a62813f00a4015859a80eb04dc05b80cc80670fe40c882a106920d2c00482db075e0a040e080aa805300a41d581aa805300a40178265056e035c2bf809f027a169406480c5000200cc1fe822d068607dc03a82fb00fe1c24140815e80670fd4019409f84ca169406e82b704ca08b4017809f00ea01fc2bf84910fb2154c0b387e50129035e15b83ab01ae03e415b802f04ca169411680c9018a053c1a589b50f8a0ecc1b3848b098d053e07c82650b4a031415b822d026e04f401783ab0052119c1fe822106860d2417d809502d6053c384895902bf0c1c29f40f981f2099401784910aa6037207cc02f07560adc13285630b4a08b404f844b072e0e6c1c8865d06960d941b380c7136a131c0b586890129038604a822e81bb0adc15a895a81af15b415a822080eb20ac2b94029875600a4128807502f102d61ea842d08e502ce0a18265045a08bc0b9816b012a195c192834907aa0c6c1c8847280f3150439f40758052094439f802b074101ce0a1807310ed00a60178711005e00a438184010e0e00ac28a407387b6228c05a805b88be1184004402b828600bc132856f04221242014c0a313de0acc19883ee804f1a2c349869b0052009c335802b0d1e01d403985fb0492093c12882530b7e199c33986630cbe08fc017866f0cee168c202867a805719ac015865f04a6016c33184ab01b9016e12980790d0e03742548677097e2574203867a805719ac02d86830056092412782510cce19cc331802f016500ae014802b119a1a1c20084090cf6062433b405b8cd6016c06b849f09461a1c0d885410d2d035e02d8029004e035c2de8617047e19bc29f82410492093c12886670ce6198c150882680f300ac01488cc80b701e402d86670d26038403c856f0d2e150434d40e18d061004206867b0756197a059c4090ced01e63398693005200ac03c80b3119901e6339869301661a1c03c867b0d26016c33380e1093e12ac331840702e2197a070c69301bb14fc30b80d78fd2113203cc6930ce600a4013802b01ae233434380790c1e1f74335823d05aa1a6a06bc6730d2602ce127866a80f31a4c29f849f095201e202dc69b0d26016c124866a80eb00a401584a70165016e02d867300ea1a3c2b8868301ae183c3ee81fa81af00ac0148693119a1a1c29f84010812127c33d807992ba19da03ac69300e700a401584a70a1a248c3e8405b80b61a0c01580290d26095c46686870cd607ec2dc85bf1092186452288ff093e1a3c274856b091e1a5c0aa86a880b700ac014869304ae233434382e708d215dc0fd85b91092151c200867f0cf610d41e340598cb6071c0af4057892a05bc40f403f838e06fc07080d706ea015201ec06b0aa900ee275856d0aba0a9c3a8857f0a961e4200ac6d1007a00fc02b805900b600ec00a839500e6128c3644073833214fc30787dd00f205f435580730d5e1ab436c4073833201e40be853f0c1e1f74355819b059608da00ac19900b6016402b803f007600f400a86cd08de129c3e8861706aa252c28686d8802b13a436c80150d6601cc35184bf00ea25a435340158db2067c00a86bb00e61a8c25f8571043e0f640f684fb0fea03e200ac19f00e61a8c25f8079080a101c35b869f002a1acc17986a70db201d603c817d0d5601d416a84190b9d005610f8015040603720cfc6c100e61a8c25f84010d7610244ae86b680ef0cd433240758d56066403b807505aa0bba0b2c21f033d01e636c80790a921aba03cc05b00b2015c01f803b007a059435d84010d8211bc36c807904fe1b320b2c19b0596016c02c8057007e00ec01e846f053a1acc13386b709520592133c0730d46016c02c8057007e00ec01e8267072a128c0b2c6ab0332059214ec05700b200f402d803b007e11bc0cd80730d460b6c16e80090db201e4366821f053a1b042b8845f07a611c417b88a3087a1a7c131840f0d6e099c17e84c305ae02ec20181ae853b01cc351821f0812103435b869f033f09a4361419b833201dc02d805900ae00fc03a803b007a066c23786d900f2) (ReplayFast.packedGroup 6 0x47c189841d0216037413e81e1006a022404580610a821eec3c284050eea146c0c6830d058901863de80030e561eac25e894e806b0c4c1fc80610c1a05f401a8541000601aa01ac7bb0f0a101c01a86f682af108c1fc81910512071415d415187f20df44128421028e045e08b8598828f1eec36d89111429045e1e081bf115e07a4142897d040a003207fc3f901be105c07f80ab01b6045c34881d0822f0fe407f80ab082e039408b800d040a07fc1cf82c7091104963088617108e1fa423f831d0399045e1fc80ff0156036c3dd80e509ca126c3db850b0f52105c06f83bf0f620004318831d0736015445781e303ce137c23f85e90bde211c2f986170c0a126429f852302fa09040c981af0e1d03fe20b83f901ca037c3df87bb038e201c26d850b09ca137c1cf82c703921edc02a84890f52126c0f3860d067605f404083b50f62000442785f50bee211c303847f0a420c741a9856681b7039406f837d01fe0f840ff8055065a0022048c7bf0f76100453085d880e31cfc3df81170f7214043b286f90f7a093c09287ab00e21cac09a86111092036c04580a1024608a411387f70e22055414585630122207a06dc7bf022e1ee41f6815f01b504d63de84bd0a7d036e3df83ed103e23c429d83ee80e3049414f850112e21f341568157014601c421a8447103e11241fd807f02920c1408e803d020a03ac16680da824b1ef414f87a109f622d449a41178df21efc3de851d026a1cac51081170f5604944a38187087e022c050849f129e20ac44541358b460c0c0c041178e561ef4257851d0df21efc08b843f024b01d40c041178f7a0fb404580a1048a253a080c1a503bd03be1e083b508e5037608582c88137031c12182f104120a6406e4091855e06fc0924077903e026a034c19b07d9015e3c881170f1203bc3ad80910f2601dc38e887504ae04d43a386110802102420680570ef21da4375844300d215e408c88b50f161fcc0ad870509860d5c04b80070a66022408d8100824b086c0f541138fb621fc01340778f22044c3c881170f12051c048879302a2207c223844900ee0c140a481bf0ca60494075852882a31e4408b878912e2054202bc1170f121e44204876908021de40c48056826b1e44077875b04ae045c3c484010a7e1de420481890ed2015e38280570269055e0518a1c828f028c0a84113822e051a077c791022e1e2447280910f2614043c880ef022e1e2403a815081b70a1c26c80db041d03be08b87890f221024206811281770adc3214071889203ba034c59b00ee01a40ab878a80d31e3403b80710c1e189c30b87e90886071c3ca816d0596045c0ce878f00d215e4311844f05ba001403a834301760ff2038c0770f1a1e4439a807102ae1e2c251853e82af05b4278815706c60faa0b6c59b02da1e540ce854903321d1a0cec4eb02ae136c26b83bb042d06663b388e31162084c158800e82db071c03b416989e2055c0b58457066e239a038c791049e094c12882490eb61bac382871d056e058c0384117833205a43c640f382aa05b43ed880909be217205fc20d11e6056c0ce8116811f183c3ee83c50c32162c30888490516268c176822701720e0405f80f3011d06663c7809103321e4a0b8c1bf023a135a0b4c1710f2a1e443ad8735049e1f4430787dd0c4e05a204dc1dd013501960ee80648337167404b419990ea0a7c3a34191840a04b41e08008807f07140df803f00120dc41bc81c2828315bc3fa83410612050411d418b85b60ba20c4c9170f2105c63ca8541004a1e4a025c43d00a6012c4d483ea82df20b40324169894e09ba0a8c40d0dd504d63c584a30f19044e3b480290dd5031639d8733080e1b8204dc3eb07da0cc404d8054817318642c5860f0fba0b4c08882ec8123153c2cd408f806604d2046c9a3124a10a448440478796011c2ef408587360e3c20d402f811a0244017407184ca08d2015c02b0ea1001615b81d310a61404047800513d2207c0df89af010a0be403885a4800b214c278865309ee1b9c052826305f2001403f8958811f10d44ad80df097501de43a899480eb214c0e9811900ee023c40f8447086a155c05c8075058502e60df88af02c214a41bc853880ef214c08c81d3018a27a4153881f088e10d40ab81bf00ee025c003828105f60be40664077864e0d240c483ef017201dc0898366818b05c40b78994811f214c08c81d30ac60fb44f4828b011605a403a8275036501d6134885300ea158c1f583ed05fe1fd41958337071e025c26d825b02a213140d7407584d205bc0e988530892207c22381570aae086403a83e9012e06240c5800908ce07f40ff808f076e03141fe418b816e1214096813307f906261a688dc80eb086413483ef00ea03b41c6832f062e136c12d84c5032e06ba0b8c27302de074c0b88269006e054c32981890315033e04b8007019d062e4ad88430fe906262238157017206241f780cf064e001a0c4c0970692191a0b8c1d304e9054e050815282df10d418f8a6f12b60ddc3fa4169893e1eb40e984f11212123419b832f0fea1284294892503b2207a0afc4490fed03be223881f086a268c07781ba82af111c40f8435037a160a091c2590245054e1348230829f128c4a74123896a056c28440d18236048c06841478ef210043c4413386320d3432e4121825a0ef203bc97d08cd)))) (q (q (ReplayFast.packedGroup 6 0x44514408186260a9c2d640358ade00d407d886507aa1fd2010c0110002008405b879c80430004008808100421e0a040c011010102460df88af031603fc46c408187fe1dca02dc1ff0012033408b404d810a04ac02640358ade17e42b2821910110046008803506261404010c08100b10046008824900b61ca401080910625016e008824911210126024805980220cf40ad872680930c4c02c801f146e15242a387510ca6012409e810b00b5016600882490d02016407c801104920c4c329815300420246012858480b7037c27e810d012600f402b40598022092402c83a7016e00d2026c091010a032c08b40118e760cf4189805b0286004407c83d70ade17e410c821510120132067c02f022d00461eb801100b21cec18987f5019e03ec39c40cf8022016439d833d0626101420487330e6e0fac0a1856f1395016e02d8736816f0094189405b8e7600442048058809b016c23a402d816e04dc0ac80d101b604ba008c04d0e760cf418983d700ea1cec19e8011005a1cda040c0750625013618980f90e760cf412080110986059401b821f036e053439b80370e7610043998357019d00b62008020802303e418982410e7600b4008804d07aa05041eb404d867a00b400880f90626090400f8143009a08641d0856f101211e2026c30f0ade0e82008c24101f200dc189814301a621b4094804d02420d9c008801f08be016c1d08081042a15bc4e58100824303e4189824107aa0f3c0048215003e0204080c1b5035a12941d0856f0201004601b857506d60d9c08483e9098200441e8404d81f200dc1208313028621b4094834b07ee00240408215003e06d41ad83a10ade11da016c33d01f20c4c099804d005a04840b240c181be015a048c091018201520adc2470de9055e447855d01ba268a0a8c10b01ba0152020c0db008200220a4c55d0ab603743fa4127824e03b20a3c11714ae015a09cc48d092613043144133867a06a407c413184ee1cec125870c825b148c1c385248087021408b401580860052095c04f07c10496208844a801f104400740eb882203aa08fc41106fd03b620880ec80af108402b41178836015a08ac41d00ad02ae0558056821710ec02b40ff882e015a06fc0df00ad0396072805681ef10d402b40dd8872015a06dc46500ad033622e80568197116c02b40c388b2015a060c43100ad02f62178056812310b402b408586f6015a020c46300ad00f61be8056805f0ddc02b40158082005200cc019005d009e1d6803c803b0074013408380a6052203cc4c1070500fe0e3803e80db111c4214067897a1ef2030c2e10ea101661d4877280430e143c1401f94421ef200dc5cb0f79005e2228000801b26b439d824d0ec10006000859a8007093c3ef8a4480030fe400180e5000202ac0e3800d09ba186c03d834706f6062c171400d87f2000c00080ab038e005c20b800d09b5005e1fc800301ca000405580df002e133420d85a111c607a4033801a802f139c00f805500120e9434c400d87f2000c0728001015603fc163854111c6020c3174001801a00043de83f90006036c01084bd0f7e0df406f8415002e083c0bf8083101a1d940e284dd0f66142c07b84df06fa185c09287e900aa125c1ce893080030fe400180db00420df406f85410f7603fc00b84df041e156424d80010c22185c42387e908fe0c7418d83430c461ec2000c3f90006036c3dd80df01fe005c107849b0026292429f800100a616640c88613006b1a0412483d680431ea42a087aa803728dc4e785d50a820242006c3f900060394000859909ca0df445784df01b6106c07f85410f7a1eac04184bd00361ecc0928a0280030df41fc800301ca037c02a8001083602141cf80bd06361394099400187f2000c06f805501b60df400980e5082a005c26f839d0d1200340e284dd000228dc0c8851303f200842a080910f0a01b41f98281076205ec25b892904d206ba010c37d00aa005c1ce8689001a071426e81910f7e273c041806d0f91000e1fc800306fa20940a884210a821ef410e882506fa045a001c3f900060ebc141828709fa06fc25d858f025a04a421183e30111000e01083f9006a1504041800310160aac1bb8059017a0452001c3f9004200d42a080830f7a0a2c395800300b201ec08581c900f2030c3d58155097a14d2001c3f9004200d42a08083031e030400188731492150439587650f7a0a2c03c806100aa041c04480ad025600240e2828905960f142dc85bf109218641128a2b02aa12f418a87aa80c306fc0f484d6800700d42a0872b07f2020c06087bd05160374001806112da1eac04582cb097a022429f80ad0c1e1f741a78078818300d42a087bd0182020c2e540c1806a15043de83f905421d94127873e806b1eec06587630622032c01083f9006a0aa440582ab06ee016406040cb80420fe415182a506ee201c060c147022900d63b187290f760a2c01083f906161cf401a80c100b201ec08581c90f52030c0aa853509461ec2061c3f91162281c41f841c8183030404480ad078a16ec2e782ed0186001c37b40c18f760fe44a782270b5e21243ee85cd046e0d3c17582ed02fa02b40ca813101821c3c37b80cd0196069c0ea8088806b041c1e683b104f2135a010c3f90a16055c1bb837b09a61334144828703fa0b2c0c5813903220a2c40580090042) (ReplayFast.packedGroup 6 0x232444180e30f561e1c32c86190b16185c1aa86110b262124423803906a211a40f887b3030a143c2a580bd0186045406a89830396265c2408015022202e405882910225005603980330b2e0a5445b4009809e000e01a87ab0f66001c3c3865900161eb429f860f0fba185c3f483550c222124423803906a211a439f809d000601ac44b85b1002a1c44021872b0b8e006401f8033040e043c1698239011e02b405882fd003a02d4004848309be07140aa81eb1012158a00cc53f0c2e1fa424b85b106aa184442485e1099e0d1426f84e3003208a4113847d05160f9c21285628087001c3c38847055a010a001c0350f56002c3d680070a7e185c3f480390f661cfc04e87870cb218642c5860f0fba0d543088849108e0d44234850f008a00cc16981110172000c11c82ef039e0614058851f003a265a022c0070f0e03c42e38653004e1caa021c0f304aa08b201cc7b9009e00d62a3803480670174019804500710106006827b026100fe0968040806701cc02e803301ae0c8445f40398bba012a013c2ad008d002e01387bd0a8e15243a8803f017a002c01c80c3022a010c01e82af037e039400480ab05020814149404790ba05c4404403f89f2151c01c4027800e009c2a8402f817a002c0178456804f001c01386dc80732024061800b022a00bc06f8054804f001c01382d50a21009e01380238a92151c00d8022804f00e4013804d0c1e189c2a485690a8e008c22780bd00160454017803d007e037c05589a30ca6047403d4041808e1492013c28f000e009c3158587148a1cca013c00709e615a42a3844f004d00e601c80070082200a027c549004501361478405148a1cc2025c0d70796031c29340418a1a10143b74039800e25243b8401b89e2013405e801b00b600bc4d140358186009e05e800b022a00bc06f89a312b5006e05e85628017030c05e8116800f001c3de85910016001c3de85470095001e00d802709f622d400580070a8e0e62003c007007203dc00d802709f6158c467804f01b6010427284d7037200d2027c115022e03f435e40398036009c27d88b5007224d42a3804e8073013c00587e6804f002c00d857906bd006e01380390f56001c00d872b0eaa1d9414681350c222124113808b07da152c07b40398072009c2c840398a8e001c189802701ee0fb4045825f0a9213ac38a874b0ac61d34145814e804f002c01c806d1346110c2bc84eb006a06fc0b0802709c9013e005804b81ee110c2bc84eb0ac600844d14039801616cc2a3803901ee0fb41f58919028d00e6005854f00721ef449980708073151c00580f70096036c02080f7088607142bc805109d600bc4d24021805e015c009c02101ca1392005c43f0026002c01c856b07b611e409f87f70c6d00e60058013087e0fb41f58327012e028403680550072194c0de84db09ae057408f80c3022a084c4fa40398886210c08c89a48017002c009843f000e0fb41f580a112b6194c01c88cf0582076c027890d09b6057408f833f018611cc3778114809f246426d404b9276045a01cc43f12b6268c03481c70095004e0098007087e013c3de894700721642027c013000e007c21f8947121e018c04580390a8e1cac3b287ab0eaa019c0d14039925200e408382af014e01da01cc95b09fa013c03b40138016001c00987bd0a8e018a009c43f00ca251c1f58013124a13c44868337020e01540ed84db02ba047a009c08b0072001c136828f140a184430b884706aa20cc009828b020e029c46884c503ea039c1154013851e001c1f5803904da007c2b184df0c96004c20184c503ea08ac2a387650f561ddc3dc80bf0e2101960038063887e251c06189290229001e003886f088e25c4003886f00da102c003886f00da001c005886f09ee111c03782bf055a02444a3400780ca018c0518233010e01e421f80f7103e1124223857902ce0fbc0418327000e022409380ed07fa046c1ac407992e2019603c80f7087e01943f385471411018e03c881f09f2021c20f8447089203dc21f85790126028c04187cd1232096c0314083935e06fc0418027020a03ac08f8050812701e421f840a80f316344ad406f90de0ab4282833701b20fc2032c079087e25c403c843f00de019404982bd057e088a049c95b014a08cc117816304e101be03c843f00de01644a380a512b6194c156886f012308041f5816f1232135427a8213028a03ba03cc06f0af2021a037c7bd09d601bc2a380f680df21742c84059883e24940b4816f10dd01462728912809304c41ee8760806b015440f83ed020e158a016c547005a00d4153825e806b097c024854701ee158c01a895b09ee037c1b940498a8e03dc08a825f01be256a01ac547005a03dc12f82a703160ee4060895a805b03dc2bc809904bd008606f80210d2a02aa00fc313003e004401d8000804300f426a401f80020124189801f0fea158c189805900ea0c4c00f80f900b2012401080350482014407c801f02160154189824100b2008401b821900f202dc016804906260044514806f02ba0022040c15d012101be085805500de0242028c125027a014203cc313003e1fd407c80590042090403c8055027a2494028c1090645007e00f83130102016407c802100920904028806d01260c042b140b7832e0d82049c037105214aa00fc01f0a8e0372040c0510102)) (q (ReplayFast.packedGroup 5 0x1dfc13a85370c9a1dac0c180b30246185c29a838b1066052c07a80c88033000c2b680071022218c01887f48023000c2b68018800f0044001856d10a6001c008800300760bd4001821f098615b41b687f50c8500660a485030fee054443840118012003e3de854700221642004c009000e1c6400480070f4228240078009000e006c00c87188037002437c8009000e24ca00bc07f012a05dc02984db024a00f2009c003056e029407b895a8013000c00b80090052001c17a800f80060adc4f74009800e00240078019002d002600b80070006006c0048017000e1e6c001807507c9002600385d90006151c00984010011006e014800505e9006603a8002802f001c03e80070059005600182a7001a002c08580dd00aa06fc4d7828705f202a2009c0f7001500460058003021603743298055037e0202005c003054e158c4ad80c1010a13440c5852e80131ccc3bf89150a920dbc3a280af0e05001e01280038012266400180070e32151c004c0091452001c00480030016152438c400b8006001c0304009801213ac00a800909d6004c005801103fa20fa008c9a3050a06fc0088562801713ac00989a30e5e002a00ac0dd0041002e00581150023042c02a400f8a920182004c0030302151c00480030302164400185790021002e06e80ce8013000c2bc800b000e06042a3854900120182005c003000e04ec3d680030af20604003800f0bb2005400b8401062614fc30786270efa002c399401787ca176200ac007000606042ec84011229004604c810b01ba268c2d6400f800615e400b400d910e042c06e886f0b59002e32082d5049e1534522845308aa185c30c801706aa162c38d88fd013e026c063846a8013223c0ab810b1055000e001800900160a7c2a587548017000c2a380098ad602f4431400380121ef4011800280130024071800b009e1cfc3d98a530e21002e00680090016000c27880070982231c00889090362123414588cf0aae08040aa83290992040c00789fd093a03140f784a70a6a132a007c03701d100360058003001205d424f84c1009214fc30787dd009e0ce2004c003001613c40138009042618bc006801b001e24944d78808801f268c158833300be003c45840118ac610a4247400d89e2130446b808c801313c40b084d7101204e421389248007000c3de804f000600d43de40038016000c0088765062600341ee827b00110046001824f00161cfc00880410013194c2a3802e8007000c3b28549006a1d02001c00300121d543d6853f0c1e1f7430b87e90e7e220c05680150f66125c1a183fd0a96030a00ac00b0f5a001c29f860f0fba000c00487550e7e) (q (ReplayFast.packedGroup 2 0x2c001803b056e2494278851702d605cc03e82650cae03841c8839b11e9002e00887bd0b22003c00380030032003400580150aa60544085826512c6059c00b85a480332664008c003001e02ec004400f801e002400c80030012140400480110fce002428e801f000e153c384840102f2190438d877d0e06) (ReplayFast.packedGroup 1 0x400180250006003c005850100121e743de800508a2004c07b83ec800b003c00580030a0200240028059000e00aa005c011001e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h58 h59 h61 h64 h107 h117 h122 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1153 71),(R u44 Z2235 44),Z3817⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R Z1476 u89 89) u125 125),(R (R Z2563 u49 49) u58 58),Z3962⟩,⟨(R u70 Z670 70),Z1629,Z2793,Z4035⟩,⟨Z905,Z1905,Z3320,Z4119⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1212,(R (R Z2327 u105 105) u125 125),Z3874⟩,⟨Z460,Z1508,Z2648,Z3980⟩,⟨(R u71 Z721 71),Z1710,(R Z2880 u64 64),Z4056⟩,⟨Z985,Z1952,Z3489,(R Z4146 u127 127)⟩⟩,⟨⟨(R u6 Z259 6),Z1375,Z2368,Z3917⟩,⟨(R u44 Z534 44),Z1528,Z2689,Z3999⟩,⟨Z781,Z1745,(R u61 (R u57 Z3106 57) 61),Z4077⟩,⟨Z1041,(R u71 Z2004 71),Z3591,Z1041⟩⟩,⟨⟨(R u71 Z302 71),Z1395,(R u107 Z2415 107),Z3944⟩,⟨Z618,(R (R Z1583 u91 91) u127 127),Z2764,(R Z4017 u91 91)⟩,⟨Z872,Z1837,(R Z3208 u125 125),(R Z4099 u124 124)⟩,⟨(R u70 Z1097 70),Z2061,Z3708,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1172,(R u44 Z2240 44),Z3829⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1480 u89 89) u125 125),Z2580,Z3966⟩,⟨(R u70 Z677 70),Z1635,Z2805,Z4041⟩,⟨Z925,(R u6 Z1923 6),Z3335,Z4132⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1293 u25 25) u58 58),Z2351,Z3881⟩,⟨Z469,Z1512,Z2655,Z3984⟩,⟨(R u71 Z729 71),Z1722,Z2890,Z4061⟩,⟨Z993,(R u7 Z1968 7),Z3545,Z4151⟩⟩,⟨⟨(R u70 Z271 70),Z1379,Z2374,Z3925⟩,⟨Z564,Z1533,(R (R Z2697 u115 115) u124 124),(R Z4003 u115 115)⟩,⟨Z789,(R u107 Z1774 107),(R u61 (R u57 Z3118 57) 61),Z4082⟩,⟨(R Z1051 u69 69),Z2028,Z3613,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 Z310 71),Z1418,Z2435,Z3948⟩,⟨(R Z627 u69 69),Z1589,(R u117 Z2780 117),Z4021⟩,⟨Z878,(R Z1849 u108 108),(R (R Z3236 u59 59) u64 64),Z4104⟩,⟨(R u70 Z1103 70),Z2161,Z3775,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1190,Z2276,Z3859⟩,⟨Z440,Z1484,(R (R Z2591 u113 113) u122 122),Z3972⟩,⟨(R u7 Z691 7),Z1639,Z2813,(R Z4047 u127 127)⟩,⟨Z952,(R u70 Z1940 70),Z3375,(R Z4137 u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1319 u89 89) u122 122),Z2359,Z3902⟩,⟨Z486,Z1517,Z2659,Z3988⟩,⟨Z739,Z1730,Z2897,(R Z4065 u91 91)⟩,⟨Z1000,(R u71 Z1988 71),Z3564,(R Z4156 u115 115)⟩⟩,⟨⟨(R u70 Z278 70),Z1384,Z2385,Z3932⟩,⟨(R Z578 u108 108),Z1539,(R u117 Z2736 117),(R Z4009 u124 124)⟩,⟨(R u65 Z830 65),Z1799,(R (R Z3184 u58 58) u64 64),(R Z4087 u124 124)⟩,⟨(R u6 Z1073 6),Z2043,Z3619,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1426 u91 91) u124 124),(R Z2482 u108 108),Z3952⟩,⟨Z633,(R Z1613 u64 64),(R u117 Z2784 117),(R Z4026 u115 115)⟩,⟨Z886,(R u117 Z1881 117),Z3310,Z4109⟩,⟨(R u7 Z1130 7),(R (R Z2168 u105 105) u122 122),Z3783,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1200,Z2317,Z3864⟩,⟨Z453,Z1492,(R (R Z2616 u49 49) u59 59),Z3976⟩,⟨(R u7 Z706 7),(R u65 Z1679 65),(R u117 Z2836 117),Z4051⟩,⟨Z975,(R u70 Z1947 70),Z3382,(R Z4141 u115 115)⟩⟩,⟨⟨Z189,(R (R Z1345 u25 25) u59 59),Z2363,(R Z3910 u91 91)⟩,⟨(R u107 Z513 107),Z1522,Z2665,Z3992⟩,⟨Z772,Z1741,Z2909,(R Z4070 u91 91)⟩,⟨(R u117 Z1034 117),(R u71 Z1999 71),Z3574,(R Z4164 u127 127)⟩⟩,⟨⟨(R u7 Z286 7),Z1390,(R u107 Z2409 107),(R Z3937 u127 127)⟩,⟨Z610,Z1547,(R (R u117 Z2750 117) u125 125),(R Z4013 u127 127)⟩,⟨Z856,Z1829,Z3204,Z4091⟩,⟨(R u70 Z1089 70),Z2051,Z3642,(R u70 Z1089 70)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1456,(R Z2487 u108 108),Z3956⟩,⟨(R u70 Z661 70),Z1620,(R u117 Z2788 117),(R Z4031 u127 127)⟩,⟨Z895,(R u117 Z1890 117),(R (R Z3315 u124 124) u127 127),Z4114⟩,⟨(R u71 Z1146 71),(R u123 (R u107 Z2215 107) 123),Z3789,(R u71 Z1146 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1155 71),(R u44 Z2236 44),Z3823⟩,⟨(R u65 Z396 65),(R (R Z1477 u89 89) u125 125),(R (R Z2565 u49 49) u58 58),Z3963⟩,⟨(R u70 Z673 70),Z1631,Z2794,Z4037⟩,⟨Z907,(R u6 Z1918 6),Z3321,(R Z4120 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1269,(R (R Z2328 u105 105) u125 125),Z3875⟩,⟨Z463,Z1509,Z2649,Z3981⟩,⟨(R u71 Z723 71),Z1715,(R Z2881 u64 64),(R Z4057 u115 115)⟩,⟨Z988,Z1958,Z3491,(R Z4147 u115 115)⟩⟩,⟨⟨(R u6 Z261 6),Z1376,Z2369,Z3918⟩,⟨(R u44 Z540 44),Z1529,Z2692,Z4000⟩,⟨Z784,Z1746,(R u61 (R u57 Z3111 57) 61),Z4078⟩,⟨(R u117 Z1043 117),Z2011,Z3598,(R u117 Z1043 117)⟩⟩,⟨⟨(R u71 Z303 71),Z1412,(R u107 Z2419 107),Z3945⟩,⟨Z619,(R (R Z1585 u91 91) u127 127),Z2765,Z4018⟩,⟨Z873,Z1841,(R (R Z3209 u122 122) u125 125),Z4100⟩,⟨(R u70 Z1099 70),(R u44 Z2132 44),Z3746,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1178,(R u44 Z2241 44),Z3830⟩,⟨Z421,Z1481,Z2583,(R Z3967 u115 115)⟩,⟨(R u70 Z679 70),Z1636,Z2806,(R Z4042 u115 115)⟩,⟨(R (R Z949 u91 91) u115 115),(R u6 Z1924 6),Z3339,Z4133⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1312,Z2356,Z3883⟩,⟨Z472,Z1513,Z2656,(R Z3985 u91 91)⟩,⟨(R u71 Z730 71),Z1724,Z2891,(R Z4062 u127 127)⟩,⟨Z996,(R u7 Z1976 7),Z3547,(R Z4152 u127 127)⟩⟩,⟨⟨(R u70 Z272 70),Z1380,Z2377,Z3926⟩,⟨(R Z575 u108 108),Z1534,(R (R Z2698 u115 115) u124 124),(R Z4004 u115 115)⟩,⟨(R u1 Z795 1),(R u107 Z1777 107),(R u61 (R u57 Z3124 57) 61),Z4083⟩,⟨(R u6 Z1060 6),Z2033,Z3614,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1423 u91 91) u124 124),Z2444,(R Z3949 u91 91)⟩,⟨(R Z628 u69 69),(R Z1609 u64 64),(R u117 Z2781 117),Z4023⟩,⟨Z880,(R Z1850 u108 108),Z3304,Z4105⟩,⟨Z1105,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3776,Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1191,Z2304,Z3860⟩,⟨Z448,Z1485,(R (R Z2592 u113 113) u122 122),(R Z3973 u124 124)⟩,⟨(R u7 Z694 7),(R u1 Z1644 1),Z2814,(R Z4048 u91 91)⟩,⟨Z956,(R u70 Z1941 70),Z3376,Z4138⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1320 u89 89) u122 122),Z2360,Z3904⟩,⟨Z501,Z1518,Z2661,Z3989⟩,⟨Z755,Z1731,Z2902,(R Z4066 u91 91)⟩,⟨Z1001,(R u71 Z1993 71),Z3568,(R (R Z4157 u115 115) u127 127)⟩⟩,⟨⟨(R u70 Z279 70),Z1385,Z2390,(R Z3934 u124 124)⟩,⟨(R Z579 u108 108),Z1540,(R u117 Z2742 117),(R Z4010 u124 124)⟩,⟨(R (R Z840 u89 89) u113 113),(R u44 Z1810 44),Z3198,Z4088⟩,⟨(R u6 Z1074 6),Z2045,Z3620,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1428,(R Z2483 u108 108),Z3953⟩,⟨(R u6 Z644 6),Z1614,(R u117 Z2785 117),Z4028⟩,⟨Z889,Z1883,(R (R Z3311 u124 124) u127 127),(R Z4110 u124 124)⟩,⟨(R u71 Z1139 71),(R (R Z2169 u108 108) u122 122),Z3784,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1202,(R (R Z2323 u105 105) u125 125),Z3866⟩,⟨Z454,Z1493,(R (R Z2618 u49 49) u59 59),(R Z3977 u127 127)⟩,⟨(R u71 Z714 71),(R (R Z1687 u105 105) u113 113),(R (R Z2857 u115 115) u127 127),Z4052⟩,⟨Z976,(R u70 Z1949 70),Z3384,Z4143⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z1346 u25 25) u59 59),Z2365,Z3912⟩,⟨(R Z521 u91 91),Z1523,Z2666,Z3993⟩,⟨Z775,Z1742,Z2910,(R (R Z4074 u91 91) u124 124)⟩,⟨Z1035,(R u71 Z2000 71),Z3575,(R Z4165 u124 124)⟩⟩,⟨⟨(R u7 Z287 7),Z1391,Z2410,(R Z3938 u127 127)⟩,⟨Z612,Z1562,(R (R u117 (R Z2751 u113 113) 117) u125 125),(R Z4014 u127 127)⟩,⟨Z860,Z1831,(R (R Z3205 u122 122) u125 125),Z4093⟩,⟨(R u70 Z1091 70),Z2054,Z3651,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1457,Z2541,Z3957⟩,⟨(R u70 Z664 70),Z1623,Z2790,Z4032⟩,⟨Z896,(R u117 Z1892 117),Z3317,Z4115⟩,⟨(R u71 Z1148 71),(R u123 (R u107 Z2216 107) 123),Z3792,(R u71 Z1148 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1156 71),(R u44 Z2237 44),Z3827⟩,⟨(R u65 Z399 65),(R Z1478 u125 125),(R Z2567 u58 58),Z3964⟩,⟨(R u70 Z674 70),Z1633,Z2796,Z4039⟩,⟨Z913,(R u6 Z1920 6),Z3328,Z4121⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1291 u25 25) u58 58),Z2329,Z3876⟩,⟨Z466,Z1510,Z2651,Z3982⟩,⟨(R u71 Z726 71),Z1720,(R Z2884 u64 64),Z4059⟩,⟨Z990,(R u7 Z1965 7),Z3512,Z4149⟩⟩,⟨⟨(R u6 Z263 6),Z1377,Z2371,Z3922⟩,⟨Z554,Z1530,(R (R Z2694 u115 115) u124 124),Z4001⟩,⟨Z786,Z1758,(R u61 (R u57 Z3112 57) 61),Z4079⟩,⟨(R u117 Z1045 117),Z2019,Z3602,(R u117 Z1045 117)⟩⟩,⟨⟨(R u71 Z308 71),Z1413,(R u107 Z2421 107),Z3946⟩,⟨Z622,(R (R Z1586 u91 91) u127 127),Z2766,Z4019⟩,⟨Z875,(R Z1846 u108 108),(R Z3210 u122 122),(R Z4101 u127 127)⟩,⟨(R u70 Z1100 70),Z2135,Z3756,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1181,(R u44 Z2242 44),Z3854⟩,⟨Z431,Z1482,(R (R Z2588 u113 113) u122 122),(R Z3968 u115 115)⟩,⟨Z682,Z1637,Z2811,(R Z4045 u124 124)⟩,⟨(R (R Z950 u91 91) u115 115),(R u70 Z1935 70),Z3372,(R Z4134 u115 115)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1317 u89 89) u122 122),Z2357,Z3898⟩,⟨Z474,Z1514,Z2657,(R Z3986 u91 91)⟩,⟨(R u71 Z732 71),Z1725,Z2892,(R Z4063 u91 91)⟩,⟨Z998,(R u7 Z1977 7),Z3550,(R Z4154 u115 115)⟩⟩,⟨⟨(R u70 Z274 70),Z1381,Z2381,(R Z3927 u115 115)⟩,⟨(R Z576 u108 108),Z1535,(R u117 Z2729 117),Z4007⟩,⟨(R u65 Z821 65),(R u107 Z1783 107),(R u61 (R Z3129 u53 53) 61),(R Z4084 u115 115)⟩,⟨(R u6 Z1069 6),Z2038,Z3615,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1424 u91 91) u124 124),Z2475,(R Z3950 u91 91)⟩,⟨(R Z630 u69 69),(R Z1610 u64 64),(R u117 Z2782 117),Z4024⟩,⟨Z882,(R Z1851 u108 108),Z3305,Z4106⟩,⟨(R u7 Z1120 7),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3778,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1194,Z2306,Z3861⟩,⟨Z450,Z1487,(R Z2593 u122 122),(R Z3974 u124 124)⟩,⟨(R u7 Z703 7),(R u65 Z1670 65),Z2823,Z4049⟩,⟨Z958,(R u70 Z1944 70),Z3378,(R Z4139 u127 127)⟩⟩,⟨⟨Z141,(R Z1321 u122 122),Z2361,Z3906⟩,⟨(R u107 Z504 107),Z1519,Z2662,Z3990⟩,⟨Z761,Z1733,Z2903,(R Z4068 u91 91)⟩,⟨Z1002,(R u71 Z1994 71),Z3570,(R Z4162 u124 124)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1386,Z2392,Z3935⟩,⟨Z580,Z1541,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z4011⟩,⟨Z845,Z1812,Z3199,(R Z4089 u127 127)⟩,⟨(R u6 Z1077 6),Z2048,Z3635,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u61 Z1432 61),(R Z2484 u108 108),Z3954⟩,⟨(R u6 Z650 6),Z1617,(R u117 Z2786 117),(R Z4029 u124 124)⟩,⟨Z892,(R u117 Z1884 117),(R (R Z3312 u124 124) u127 127),Z4111⟩,⟨(R u71 Z1142 71),(R u123 (R u107 Z2213 107) 123),Z3786,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1204,(R (R Z2325 u105 105) u125 125),Z3868⟩,⟨Z457,Z1494,(R Z2619 u59 59),(R Z3978 u127 127)⟩,⟨(R u71 Z717 71),Z1693,Z2859,Z4054⟩,⟨Z977,(R u70 Z1950 70),Z3390,(R Z4144 u124 124)⟩⟩,⟨⟨(R u6 Z256 6),(R Z1347 u59 59),Z2366,Z3914⟩,⟨Z527,Z1525,Z2685,Z3994⟩,⟨Z777,Z1743,Z2911,(R Z4075 u91 91)⟩,⟨(R u117 Z1037 117),(R u71 Z2002 71),Z3577,(R (R Z4166 u124 124) u127 127)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1393,Z2412,Z3942⟩,⟨Z613,Z1563,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4015⟩,⟨Z863,Z1832,(R (R Z3206 u122 122) u125 125),Z4094⟩,⟨(R u70 Z1093 70),Z2059,Z3689,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1462,Z2560,Z3958⟩,⟨(R u70 Z667 70),Z1627,Z2791,(R Z4033 u91 91)⟩,⟨Z898,(R u117 Z1895 117),Z3318,Z4116⟩,⟨(R u71 Z1150 71),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z3810,(R u71 Z1150 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1163,(R u44 Z2239 44),Z3828⟩,⟨(R u65 Z405 65),(R (R Z1479 u89 89) u125 125),Z2579,Z3965⟩,⟨(R u70 Z676 70),Z1634,Z2797,Z4040⟩,⟨Z916,(R u6 Z1921 6),Z3333,(R Z4122 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1292 u25 25) u58 58),Z2341,Z3880⟩,⟨Z468,Z1511,Z2652,Z3983⟩,⟨(R u71 Z727 71),Z1721,(R Z2885 u64 64),(R Z4060 u124 124)⟩,⟨Z991,(R u7 Z1967 7),Z3515,(R Z4150 u124 124)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1378,Z2372,Z3924⟩,⟨Z555,Z1531,(R (R Z2695 u115 115) u124 124),Z4002⟩,⟨Z787,(R Z1768 u43 43),(R u61 (R u57 Z3117 57) 61),Z4081⟩,⟨(R u117 Z1048 117),Z2025,Z3603,(R u117 Z1048 117)⟩⟩,⟨⟨(R u71 Z309 71),Z1415,(R Z2432 u127 127),Z3947⟩,⟨Z625,Z1587,(R Z2777 u53 53),Z4020⟩,⟨Z876,(R Z1847 u108 108),(R u61 Z3227 61),Z4102⟩,⟨(R u70 Z1102 70),(R (R Z2142 u41 41) u58 58),Z3757,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1184,(R u44 Z2243 44),Z3858⟩,⟨Z437,Z1483,(R (R Z2589 u113 113) u122 122),Z3971⟩,⟨Z686,Z1638,Z2812,Z4046⟩,⟨Z951,(R u70 Z1938 70),Z3373,Z4136⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1318 u89 89) u122 122),Z2358,Z3901⟩,⟨Z477,Z1516,Z2658,Z3987⟩,⟨Z735,Z1727,Z2896,(R Z4064 u91 91)⟩,⟨Z999,(R u7 Z1978 7),Z3563,(R (R Z4155 u115 115) u124 124)⟩⟩,⟨⟨(R u70 Z277 70),Z1382,Z2382,(R Z3928 u115 115)⟩,⟨(R Z577 u108 108),Z1538,(R u117 Z2730 117),Z4008⟩,⟨(R u65 Z824 65),(R Z1795 u115 115),Z3158,Z4086⟩,⟨(R u6 Z1071 6),Z2042,Z3616,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1425 u91 91) u124 124),Z2477,Z3951⟩,⟨(R Z631 u69 69),(R Z1612 u64 64),(R u117 Z2783 117),Z4025⟩,⟨Z884,Z1879,Z3306,(R Z4107 u115 115)⟩,⟨(R u7 Z1129 7),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3780,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨Z35,Z1198,Z2311,Z3862⟩,⟨Z451,Z1488,(R (R Z2615 u49 49) u59 59),Z3975⟩,⟨(R u7 Z704 7),(R u65 Z1673 65),(R u117 Z2835 117),Z4050⟩,⟨Z973,(R u70 Z1946 70),Z3380,Z4140⟩⟩,⟨⟨Z187,(R (R Z1344 u25 25) u59 59),Z2362,Z3908⟩,⟨(R u107 Z507 107),Z1520,Z2664,Z3991⟩,⟨Z771,Z1736,Z2907,(R Z4069 u91 91)⟩,⟨Z1003,(R u71 Z1997 71),Z3572,Z4163⟩⟩,⟨⟨(R u7 Z285 7),Z1388,(R Z2404 u43 43),Z3936⟩,⟨Z609,Z1544,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z4012⟩,⟨Z854,Z1828,Z3200,Z4090⟩,⟨(R u70 Z1086 70),Z2049,Z3639,(R u70 Z1086 70)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1449 u25 25),(R Z2486 u108 108),Z3955⟩,⟨(R u6 Z651 6),Z1619,(R u117 Z2787 117),Z4030⟩,⟨Z894,(R u117 Z1886 117),(R (R Z3313 u124 124) u127 127),(R Z4112 u127 127)⟩,⟨(R u71 Z1144 71),(R u107 Z2214 107),Z3787,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1207,(R Z2326 u125 125),Z3872⟩,⟨Z459,Z1505,Z2647,Z3979⟩,⟨(R u71 Z720 71),Z1701,Z2863,Z4055⟩,⟨Z978,(R u70 Z1951 70),Z3470,Z4145⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1348 u25 25) u59 59),Z2367,Z3916⟩,⟨Z528,Z1526,Z2686,Z3998⟩,⟨Z778,Z1744,(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R Z4076 u91 91) u127 127)⟩,⟨(R u117 Z1039 117),(R u71 Z2003 71),Z3579,(R Z4167 u127 127)⟩⟩,⟨⟨(R u71 Z301 71),Z1394,(R u107 Z2413 107),Z3943⟩,⟨Z616,(R (R Z1582 u91 91) u127 127),Z2753,Z4016⟩,⟨Z866,Z1835,(R (R Z3207 u122 122) u125 125),Z4098⟩,⟨(R u70 Z1095 70),Z2060,Z3696,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1468,(R (R Z2562 u49 49) u58 58),Z3961⟩,⟨(R u70 Z668 70),Z1628,Z2792,Z4034⟩,⟨Z902,(R Z1900 u69 69),Z3319,(R Z4117 u115 115)⟩,⟨(R u71 Z1152 71),(R u44 Z2234 44),Z3816,(R u71 Z1152 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
