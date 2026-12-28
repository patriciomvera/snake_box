import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 945866985711370435) (lf 3375457) (lf 141841429446674)) (node (lf 14832607389) (lf 14698569923) (lf 126456320278586) (lf 14832607389)) (node (lf 11611234469) (lf 1612349146718330918) (lf 11611234469) (lf 11611234469)) (node (lf 1515673) (lf 13577312605488242360368) (lf 1515673) (lf 1515673))) (node (node (lf 1695903) (lf 126457663250626) (lf 3457393) (lf 1695903)) (node (lf 2885984291) (lf 14564270233) (lf 131954818023496) (lf 2885984291)) (node (lf 16040583343) (lf 15638257865) (lf 16040583343) (lf 16040583343)) (node (lf 4362575917) (lf 17114718399) (lf 4362575917) (lf 4362575917))) (node (node (lf 10537345173) (lf 981897982156300482) (lf 92369177608216) (lf 10537345173)) (node (lf 56628540203047) (lf 6510321693) (lf 56628540203047) (lf 56628540203047)) (node (lf 12013838485) (lf 129758144315562) (lf 12013838485) (lf 12013838485)) (node (lf 106115691405495) (lf 3195149) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 50031738707987) (lf 14027448523) (lf 128654135607336) (lf 50031738707987)) (node (lf 89464347826477860678582280) (lf 12986944728738600517712) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1515577) (lf 69826572574767) (lf 1515577) (lf 1515577)) (node (lf 35738356260921) (lf 3522871) (lf 35738356260921) (lf 35738356260921)))) (node (node (node (lf 13020446866) (lf 13758931139) (lf 3514795) (lf 13020446866)) (node (lf 10671579287) (lf 14832836805) (lf 109964048269376) (lf 10671579287)) (node (lf 12684992677) (lf 127558852591782) (lf 12684992677) (lf 12684992677)) (node (lf 34638710399003) (lf 1728691) (lf 34638710399003) (lf 34638710399003))) (node (node (lf 10403094675) (lf 99135754527527676485861384) (lf 3187075) (lf 10403094675)) (node (lf 11476983971) (lf 1558297154291458122) (lf 1917034) (lf 11476983971)) (node (lf 1080969475564880044) (lf 1908937) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12685107357) (lf 2089185) (lf 12685107357) (lf 12685107357))) (node (node (lf 30238247673875) (lf 7315497035) (lf 1245208) (lf 30238247673875)) (node (lf 100617059360931) (lf 15101305037) (lf 100617059360931) (lf 100617059360931)) (node (lf 103366442500244) (lf 7584194605) (lf 103366442500244) (lf 103366442500244)) (node (lf 106115691372719) (lf 3490073) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 837756402579759250) (lf 16040714443) (lf 105565330604086) (lf 837756402579759250)) (node (lf 8560118005452542083208) (lf 15101305041) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35737953443865) (lf 131407411994799) (lf 35737953443865) (lf 35737953443865)) (node (lf 11806208974138999439392) (lf 3408193) (lf 11806208974138999439392) (lf 11806208974138999439392)))) (node (node (node (lf 13423149193) (lf 1630279) (lf 3424615) (lf 13423149193)) (node (lf 14966579351) (lf 120960776290452) (lf 128655746220096) (lf 14966579351)) (node (lf 7449600047) (lf 62129454243881) (lf 7449600047) (lf 7449600047)) (node (lf 105015911211163) (lf 1777849) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 14161207443) (lf 8560262142083443769480) (lf 3441021) (lf 14161207443)) (node (lf 11342749859) (lf 999920078253867210) (lf 126458870415456) (lf 11342749859)) (node (lf 1466515) (lf 15638012073) (lf 1466515) (lf 1466515)) (node (lf 1564735) (lf 1843393) (lf 1564735) (lf 1564735))) (node (node (lf 100065759912082) (lf 15906480331) (lf 131951596797976) (lf 100065759912082)) (node (lf 1035923583082487970) (lf 53332690034767) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1499191) (lf 15906726061) (lf 1499191) (lf 1499191)) (node (lf 140200551866551) (lf 3375401) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 10537361557) (lf 53331750412361) (lf 126456051843126) (lf 10537361557)) (node (lf 58827831861283) (lf 15637979301) (lf 58827831861283) (lf 58827831861283)) (node (lf 1515703) (lf 140203773452463) (lf 1515703) (lf 1515703)) (node (lf 12953559201) (lf 3522881) (lf 12953559201) (lf 12953559201)))) (node (node (node (lf 1679533) (lf 127007486189767) (lf 3441003) (lf 1679533)) (node (lf 35736342732825) (lf 1777753) (lf 119860189937736) (lf 35736342732825)) (node (lf 12819226795) (lf 1908967) (lf 12819226795) (lf 12819226795)) (node (lf 846779546229620890) (lf 210015244632158) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10537312403) (lf 58829979607107) (lf 3441023) (lf 10537312403)) (node (lf 1417381) (lf 999919527894007962) (lf 131956831289446) (lf 1417381)) (node (lf 12550824083) (lf 1630363545496281130) (lf 12550824083) (lf 12550824083)) (node (lf 35738356211743) (lf 3219847) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 7969822186296669536392) (lf 15906480325) (lf 1376296) (lf 7969822186296669536392)) (node (lf 1384489) (lf 140202699612319) (lf 1384489) (lf 1384489)) (node (lf 855785096552530086) (lf 1957999) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 7084410014100092207262) (lf 3408183) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 12684894365) (lf 1080987069898670284) (lf 105565599039546) (lf 12684894365)) (node (lf 129205167022243) (lf 15570862244) (lf 129205167022243) (lf 129205167022243)) (node (lf 12953526441) (lf 9372026984762365821102) (lf 12953526441) (lf 12953526441)) (node (lf 13624713411) (lf 3424585) (lf 13624713411) (lf 13624713411))))) (node (node (node (node (lf 1335443) (lf 1613893) (lf 3440993) (lf 1335443)) (node (lf 4228112407) (lf 14698569875) (lf 128655343566906) (lf 4228112407)) (node (lf 12684992683) (lf 1612345848116068390) (lf 12684992683) (lf 12684992683)) (node (lf 12953526441) (lf 13577312604388730732592) (lf 12953526441) (lf 12953526441))) (node (node (lf 1695919) (lf 1646665) (lf 3482023) (lf 1695919)) (node (lf 1306066984232058915) (lf 1777817) (lf 1785946) (lf 1306066984232058915)) (node (lf 62125695688745) (lf 15638257833) (lf 62125695688745) (lf 62125695688745)) (node (lf 4362575901) (lf 17114587327) (lf 4362575901) (lf 4362575901))) (node (node (lf 1253525) (lf 1053955576194228418) (lf 100065759117336) (lf 1253525)) (node (lf 127004935774371) (lf 15101305051) (lf 127004935774371) (lf 127004935774371)) (node (lf 12416491669) (lf 130857655943338) (lf 12416491669) (lf 12416491669)) (node (lf 106115691405487) (lf 3162383) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 120409073885339) (lf 14027448519) (lf 131952670539816) (lf 120409073885339)) (node (lf 101716168319113) (lf 12986944728738600517664) (lf 101716168319113) (lf 101716168319113)) (node (lf 35737953558569) (lf 69826438324327) (lf 35737953558569) (lf 35737953558569)) (node (lf 11806208975238779568176) (lf 3391803) (lf 11806208975238779568176) (lf 11806208975238779568176)))) (node (node (node (lf 40134926082057) (lf 1614019) (lf 3539297) (lf 40134926082057)) (node (lf 12819095707) (lf 14832836757) (lf 1572928) (lf 12819095707)) (node (lf 15906218149) (lf 130857387475110) (lf 15906218149) (lf 15906218149)) (node (lf 1414164371881812010) (lf 1720498) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 12013707411) (lf 119310502109321) (lf 3219847) (lf 12013707411)) (node (lf 12013854883) (lf 1558297154291458074) (lf 1966192) (lf 12013854883)) (node (lf 1499315) (lf 1908905) (lf 1499315) (lf 1499315)) (node (lf 12953559213) (lf 2089153) (lf 12953559213) (lf 12953559213))) (node (node (lf 30238650343447) (lf 14027432139) (lf 123155503644696) (lf 30238650343447)) (node (lf 127005338427555) (lf 15101304989) (lf 127005338427555) (lf 127005338427555)) (node (lf 101167016476820) (lf 16175177963) (lf 101167016476820) (lf 101167016476820)) (node (lf 106115691372703) (lf 3391779) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 981871590655615122) (lf 16040714439) (lf 109963377180726) (lf 981871590655615122)) (node (lf 8560118009301034107016) (lf 8302034753247350751392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12953526455) (lf 140203773485263) (lf 12953526455) (lf 12953526455)) (node (lf 12953575613) (lf 3440961) (lf 12953575613) (lf 12953575613)))) (node (node (node (lf 147339658756124) (lf 56629748359235) (lf 3457383) (lf 147339658756124)) (node (lf 14966841503) (lf 118761350267028) (lf 131954281152576) (lf 14966841503)) (node (lf 11879702699) (lf 57731273269289) (lf 11879702699) (lf 11879702699)) (node (lf 102816351084699) (lf 15571026104) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12013756563) (lf 8560262142083443753096) (lf 3359103) (lf 12013756563)) (node (lf 11342749859) (lf 999920078253867162) (lf 128657893703776) (lf 11342749859)) (node (lf 12550856883) (lf 1925227) (lf 12550856883) (lf 12550856883)) (node (lf 35738356244535) (lf 139654084690112) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 100066162565266) (lf 14832771277) (lf 100066832859176) (lf 100066162565266)) (node (lf 1035927981128999074) (lf 69825498701915) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1396149973103861798) (lf 16175177933) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 140200551866543) (lf 3408169) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 12684861595) (lf 53331750395977) (lf 128655075131446) (lf 12684861595)) (node (lf 102815948431523) (lf 15906414757) (lf 102815948431523) (lf 102815948431523)) (node (lf 12953526455) (lf 9372026984762366017742) (lf 12953526455) (lf 12953526455)) (node (lf 4765294659) (lf 3547567) (lf 4765294659) (lf 4765294659)))) (node (node (node (lf 13691617436) (lf 113263121064130) (lf 3375473) (lf 13691617436)) (node (lf 53330676293657) (lf 53332287234073) (lf 123158724870216) (lf 53330676293657)) (node (lf 16040452267) (lf 15638257865) (lf 16040452267) (lf 16040452267)) (node (lf 855786745484361882) (lf 210015244632126) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 10537312403) (lf 120410416439491) (lf 3473791) (lf 10537312403)) (node (lf 1368103) (lf 1810525) (lf 139653412798566) (lf 1368103)) (node (lf 12416606373) (lf 131407546245323) (lf 12416606373) (lf 12416606373)) (node (lf 69823350956087) (lf 3514795) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 7969822190145161560200) (lf 15906611405) (lf 119858042454056) (lf 7969822190145161560200)) (node (lf 57727649128487) (lf 1008928926708908190) (lf 57727649128487) (lf 57727649128487)) (node (lf 855785096552530070) (lf 62129856929895) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9371810785588751483038) (lf 3424567) (lf 9371810785588751483038) (lf 9371810785588751483038))) (node (node (lf 14832378013) (lf 1794259) (lf 109963645616186) (lf 14832378013)) (node (lf 837765199746654370) (lf 15839297700) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1581241) (lf 9372026984762097385646) (lf 1581241) (lf 1581241)) (node (lf 13624729795) (lf 3457353) (lf 13624729795) (lf 13624729795))))) (node (node (node (node (lf 1597587) (lf 178125984538690) (lf 3473761) (lf 1597587)) (node (lf 10805829783) (lf 14564352197) (lf 131953878499386) (lf 10805829783)) (node (lf 15906218155) (lf 130857454854342) (lf 15906218155) (lf 15906218155)) (node (lf 12953526425) (lf 16175194349) (lf 12953526425) (lf 12953526425))) (node (node (lf 13825851550) (lf 99135754527527676485877828) (lf 3506545) (lf 13825851550)) (node (lf 11208532131) (lf 15101272217) (lf 1835104) (lf 11208532131)) (node (lf 62125695672361) (lf 1974505) (lf 62125695672361) (lf 62125695672361)) (node (lf 12953559227) (lf 140203706269886) (lf 12953559227) (lf 12953559227))) (node (node (lf 1286293) (lf 5436448843) (lf 105563317338136) (lf 1286293)) (node (lf 127005338443943) (lf 14832853197) (lf 127005338443943) (lf 127005338443943)) (node (lf 12684927125) (lf 1941613) (lf 12684927125) (lf 12684927125)) (node (lf 106115691405471) (lf 3211535) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 120409073901723) (lf 13893198023) (lf 139649252048936) (lf 120409073901723)) (node (lf 128105521160357) (lf 12986944728738332016672) (lf 128105521160357) (lf 128105521160357)) (node (lf 35737953558553) (lf 140203773485287) (lf 35737953558553) (lf 35737953558553)) (node (lf 11806208975238779568160) (lf 3522875) (lf 11806208975238779568160) (lf 11806208975238779568160)))) (node (node (node (lf 11275534473) (lf 1646789) (lf 3359079) (lf 11275534473)) (node (lf 14966579355) (lf 14564237461) (lf 123158187999296) (lf 14966579355)) (node (lf 15906349229) (lf 1908841) (lf 15906349229) (lf 15906349229)) (node (lf 1414164371881811994) (lf 1908953) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 10403111059) (lf 128106595131529) (lf 3391869) (lf 10403111059)) (node (lf 801734203301724323) (lf 1558297154224209946) (lf 2080894) (lf 801734203301724323)) (node (lf 1532083) (lf 15638012073) (lf 1532083) (lf 1532083)) (node (lf 12953559197) (lf 1974497) (lf 12953559197) (lf 12953559197))) (node (node (lf 100615985504407) (lf 13758980293) (lf 126454038577176) (lf 100615985504407)) (node (lf 127005875298467) (lf 1008927827197264028) (lf 127005875298467) (lf 127005875298467)) (node (lf 103366039732372) (lf 132507057873069) (lf 103366039732372) (lf 103366039732372)) (node (lf 105015911309487) (lf 3178789) (lf 105015911309487) (lf 105015911309487))) (node (node (lf 981886983818403986) (lf 16040845519) (lf 1490998) (lf 981886983818403986)) (node (lf 1400875) (lf 15906709701) (lf 1400875) (lf 1400875)) (node (lf 12416639145) (lf 140203773485231) (lf 12416639145) (lf 12416639145)) (node (lf 12953559225) (lf 3473729) (lf 12953559225) (lf 12953559225)))) (node (node (node (lf 1417373) (lf 56630151028807) (lf 3539303) (lf 1417373)) (node (lf 8191210140627843104918) (lf 120960373522580) (lf 139650862661696) (lf 8191210140627843104918)) (node (lf 11879702695) (lf 62129453998121) (lf 11879702695) (lf 11879702695)) (node (lf 855787295844221098) (lf 208914457788476) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 7748434236364146507923) (lf 1663051) (lf 3383707) (lf 7748434236364146507923)) (node (lf 1351843) (lf 999920078253801626) (lf 131956428636256) (lf 1351843)) (node (lf 12282388643) (lf 61030076604459) (lf 12282388643) (lf 12282388643)) (node (lf 69823350956091) (lf 3162371) (lf 69823350956091) (lf 69823350956091))) (node (node (lf 84628054252200188107210760) (lf 15906513101) (lf 105564391079976) (lf 84628054252200188107210760)) (node (lf 1035927981531660455) (lf 53332690034719) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1396149973103861782) (lf 16175177901) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 140200551866527) (lf 3424553) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 14832345243) (lf 62128917192777) (lf 131953610063926) (lf 14832345243)) (node (lf 102816082649251) (lf 15839592644) (lf 102816082649251) (lf 102816082649251)) (node (lf 12416639145) (lf 9372026984762366017710) (lf 12416639145) (lf 12416639145)) (node (lf 5033746499) (lf 3178821) (lf 5033746499) (lf 5033746499)))) (node (node (node (lf 148439304618014) (lf 126457260597442) (lf 3408241) (lf 148439304618014)) (node (lf 1008911880453079196) (lf 1843417) (lf 126457259802696) (lf 1008911880453079196)) (node (lf 12819226791) (lf 15638257833) (lf 12819226791) (lf 12819226791)) (node (lf 1548349) (lf 210015244501054) (lf 1548349) (lf 1548349))) (node (node (lf 1220755) (lf 129207314800843) (lf 3506559) (lf 1220755)) (node (lf 56628540153895) (lf 6510321755) (lf 131957099724906) (lf 56628540153895)) (node (lf 12416606357) (lf 130857723322570) (lf 12416606357) (lf 12416606357)) (node (lf 69823216705591) (lf 3547567) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1269787) (lf 5436465227) (lf 123156577386536) (lf 1269787)) (node (lf 89464347826477860678582308) (lf 1144037465621381278) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 828762948696850582) (lf 69826572574827) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9371810785588483047582) (lf 3473719) (lf 9371810785588483047582) (lf 9371810785588483047582))) (node (node (lf 12684861589) (lf 1728707) (lf 1523770) (lf 12684861589)) (node (lf 1053937981860438178) (lf 129757942939812) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12416524441) (lf 13577312605488510992464) (lf 12416524441) (lf 12416524441)) (node (lf 14161600707) (lf 3178833) (lf 14161600707) (lf 14161600707))))) (node (node (node (node (lf 1597603) (lf 13490495683) (lf 3490145) (lf 1597603)) (node (lf 12819112095) (lf 14161584277) (lf 139650460008506) (lf 12819112095)) (node (lf 15906250925) (lf 130857454854310) (lf 15906250925) (lf 15906250925)) (node (lf 12416524441) (lf 8892402629997261095088) (lf 12416524441) (lf 12416524441))) (node (node (lf 10134659219) (lf 99135754527527676485877768) (lf 3449251) (lf 10134659219)) (node (lf 11476967587) (lf 14564270233) (lf 1884262) (lf 11476967587)) (node (lf 62126769446953) (lf 16175145129) (lf 62126769446953) (lf 62126769446953)) (node (lf 12685107373) (lf 2089201) (lf 12685107373) (lf 12685107373))) (node (node (lf 1237015) (lf 5167996997) (lf 109961363914776) (lf 1237015)) (node (lf 127005875314855) (lf 14832853149) (lf 127005875314855) (lf 127005875314855)) (node (lf 103366442500260) (lf 7584194667) (lf 103366442500260) (lf 103366442500260)) (node (lf 140200686117051) (lf 3424537) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 120409073868947) (lf 14966972619) (lf 102266795671606) (lf 120409073868947)) (node (lf 128104447385737) (lf 12986944727638820388896) (lf 128104447385737) (lf 128104447385737)) (node (lf 31339772715033) (lf 131407411994831) (lf 31339772715033) (lf 31339772715033)) (node (lf 11806208975238511067168) (lf 3375425) (lf 11806208975238511067168) (lf 11806208975238511067168)))) (node (node (node (lf 13423018121) (lf 1679557) (lf 3408231) (lf 13423018121)) (node (lf 12819095703) (lf 120960776290500) (lf 126456722931776) (lf 12819095703)) (node (lf 7449468967) (lf 62129454243913) (lf 7449468967) (lf 7449468967)) (node (lf 105015911276699) (lf 1908921) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 12013723795) (lf 8560262138234951729288) (lf 3416479) (lf 12013723795)) (node (lf 160531650748450) (lf 122610379350219) (lf 126458467762266) (lf 160531650748450)) (node (lf 1466531) (lf 16175145129) (lf 1466531) (lf 1466531)) (node (lf 864795044787617948) (lf 1974465) (lf 864795044787617948) (lf 864795044787617948))) (node (node (lf 86871620378770) (lf 14832738507) (lf 128653061865496) (lf 86871620378770)) (node (lf 819750800968704162) (lf 1826911) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 103366442385556) (lf 15906726093) (lf 103366442385556) (lf 103366442385556)) (node (lf 105015911309471) (lf 3195173) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 10805813403) (lf 8781650092566125297862) (lf 123157516910646) (lf 10805813403)) (node (lf 58827831877675) (lf 15906709669) (lf 58827831877675) (lf 58827831877675)) (node (lf 12416639129) (lf 140203773452495) (lf 12416639129) (lf 12416639129)) (node (lf 12953559217) (lf 3506497) (lf 12953559217) (lf 12953559217)))) (node (node (node (lf 1679517) (lf 1468229558850871362) (lf 3391851) (lf 1679517)) (node (lf 53328528793625) (lf 120960776175764) (lf 1638472) (lf 53328528793625)) (node (lf 11745452199) (lf 16175145191) (lf 11745452199) (lf 11745452199)) (node (lf 855787295844221082) (lf 2089087) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 10268876947) (lf 58829979623499) (lf 3408255) (lf 10268876947)) (node (lf 1384613) (lf 990912328639266970) (lf 128658296356966) (lf 1384613)) (node (lf 12550824099) (lf 1630363545496281162) (lf 12550824099) (lf 12550824099)) (node (lf 35738356211759) (lf 3195139) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 101715094446217) (lf 14832738501) (lf 109962437656616) (lf 101715094446217)) (node (lf 1035927981531652258) (lf 140202699612367) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1396146674501730326) (lf 1080994218401956012) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 140200551833775) (lf 3359031) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 10805813397) (lf 12396644407632502292552) (lf 139650191573046) (lf 10805813397)) (node (lf 129205167055019) (lf 15839592612) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416639129) (lf 8855513644349823500462) (lf 12416639129) (lf 12416639129)) (node (lf 13356277955) (lf 3162439) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 1433759) (lf 126457663258823) (lf 3441009) (lf 1433759)) (node (lf 1008911880453062808) (lf 1777865) (lf 128656283091016) (lf 1008911880453062808)) (node (lf 16040452263) (lf 16175145191) (lf 16040452263) (lf 16040452263)) (node (lf 4362575931) (lf 17114718431) (lf 4362575931) (lf 4362575931))) (node (node (lf 10537345173) (lf 129207314768067) (lf 3539327) (lf 10537345173)) (node (lf 56628540137507) (lf 6510321741) (lf 139654083887216) (lf 56628540137507)) (node (lf 12685041813) (lf 130857723322538) (lf 12685041813) (lf 12685041813)) (node (lf 69823216705583) (lf 3178765) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 50031738724379) (lf 5302214727) (lf 126455112319016) (lf 50031738724379)) (node (lf 89464347826474012186542088) (lf 1843297) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 855784546461073558) (lf 69826572574823) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1581121) (lf 3506487) (lf 1581121) (lf 1581121))) (node (node (lf 14832345237) (lf 1728659) (lf 123157785346106) (lf 14832345237)) (node (lf 7315234853) (lf 61029808136231) (lf 7315234853) (lf 7315234853)) (node (lf 1515689) (lf 13577312605488510992432) (lf 1515689) (lf 1515689)) (node (lf 14161633475) (lf 3391835) (lf 14161633475) (lf 14161633475))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7960b281b303c916fe0ba819b015203421bac11f00490dce1b9802306e9009e099802685cb0d4c172454584da15122dec363073516961b2830a8adb045c2b640a7814e169210cc2190049168e01685a28b7704dc1c545b985a60af417045b7826607440ac417d808605f40a545b58156033a2cfc319072513b60ab84ed01bd1416027815c885704ac21544d585a613fa141c28309a9080e10185048b1308fc158402f806200bc1c5452b80860a42118c2310b1208ca0aec15d0b3e056a1f4c1b30a560fa40c545ad81f20d0203ec14b028e01f42d645b3825a051c0d3c1a70352006a2d8c12f0b5f052c0a382f705f201f412c85ad821a006a272c32309c916ae0bf8181001916a612d80810035031606283068b2309ec2c885068a7b00c429e42218466088411745a789a6129a2d2c10101f5168e044804e8b430dac16b83a48b3f0474068459d84ea0e02090c12103b9166e07b81d30335166619183928b2f033c185459584f60a520a9c1bb02a504a607480eb022a04a22c9c1270a55027602d8059010a02722c8c267056d13f608584fc8b1f0d441a7801a8b1b06042c5c043029108860fe8263044116260fb8220832f065c081819a8b0f067c1eb41a3816e0bda04cc1a3013207a2013c17109c2056401381cf009d15d61a8834f028e052c03e801a885705c40ac440185220a4c04084ea86c3152c0d542e5841e1002160c0bd094d06fe0df8361073509ce0b4857483e70a6c0f9409784ea0a6c10b827305ca0b0404b41e782d2026c0f342a7854e10aa1a4c27b0a9d0496092834906fd16161d784aa86430a9c1904583836a0e7204bc097002516061c5853f0aff09fc004457d853e15c22bbc577056115ee09a838a8af308fc0044577811a0ada1f4c3e307d107ce005822703e608a22a8c3610aa115d60da81e5833e026c0f242bf857a128a139c2bf04e515ce151844885fb083417e4571841a0a3a2b7c20b051d15b605480fa8ad712540d984768ad312ac1ae84a88acf0d4417d4565862e0bda1e5c3cb087d085e13a829b05c107ce0f9821680ab0a6c005809b00a909ce13982e08ac7049c1f94561897a09d424f455f847210fa2aec32505ed156e0de81548ab310dc1cc455784d6086a2aac3190609154e13e820b04011546091838087af049c1eb42ab89520d94253418983120aaa2a7c4ad094a0b4c251454d8366067c0f1442981f210a22a5c045035a0522065c0cb06151516011826708a30d0c1ff80fa888f11442268523088d039607285448a9306d40de846881cb0e742a180e48a8f0d6c19b454588f213fc2334543837a0e722a0c26d06f6007c16e453f84fa0e2a29ec091009d14ee097838a888314e42298165088114e60b48163088514de2518535857a1292299c531059a0a3a298c29300fe0a3a297c13104fe0e2a157c2c5055e0b1c1ff801a8a5b0a7c190c321072514ae0d9816303c5146e13d820b047e0802217c29f08570ca41c943ff867a04141a143f3813605a40f443d78366058c05e815307ae078a1e7c42b079d028e21780a287cb10bc1ff43e3885e0f8a1e5c3f307c9028e1e580a289fb096c00d442382f613f2126c24d0a35105e1958392878710bc20b4111869e0cf412682f4803b0f0c00e410f8222043c0a944218842108c2024529815602a40ca40bf817e0c02293c25106ad14961b1839889ef03e40ca44298336065403983c486ab0d5427b43f788520fda0f6c35f060106360de818c81cb06d423440e381ca038c11941eb83da07ac0ac452384ea0d6c187834706f91486241819f0921147e0b1851d8366054a1e1c4290785146e0fc82428707049c1c1451982860be2213c4d107150f1e21383c687f3109c1fc43e187e60f8228bc12b07150fb628883ec8a2b0fc41cc451386320c1a288c4230841143e098838a886b02dc18e82f8881306d41cd4401862e0bd2171c40105c5101e204840683270e2411f83bf03260ae2219c433086a106a286c04300b503be07784068a17026c1714509817a0c0227dc153082310e41edc42707b50fc621c83bb884e1042077c0ef07761092070c12701c10ef6093837e876b026c27d4239877a0fc211bc1710256051a078c27506f903be13a838280c30d8c18040138026007202fc0ef01e20aac154805f00c208e411b83b48a0f09ec159421984320c121fdc42307f514161a282f48a07042400d450183760e6a27fc1bb073913f609681a5028d13ee13a82e489f305c41c944f786a6006a1eac42707a913d610682f4818f031c18344f3826607440cb44f187321006271840089df047401244ed89960f421e4c40907910f5e1eb843507cd0cc619884e489d7083c00d44e9825605c40ad442d885e10b2273c2d3073913960bf839289c710d421944e1825605c40ae440d886a10320d5c1ab0035137e17c82f704b20d5400d44dd84d6135a26dc0f90685136606183230611135e090802488270374206843507a10f760ea81d300490ede1ee8423082500061db800089ab019c15944d3817a054a268c28305020022267c137027200221e2c33f068604341e0c25100350ee61b6836b0049004e1e2801307720f02266c35b06010efe11f8340876b000400983b508520efa265c43507ad13260de839a876f00741db842b0789131e1e2801c898b082c14944c38162052a260c0430525) (ReplayFast.packedGroup 6 0x74e1b681d28a8f17b41fd452784b60d5a266c12f0b0912d608685a8894302e417b449f8882122a100c549095907be17a8527040105b605b816d03de03aa23bc47706260c3c231447789420c4422b4467816a16c2053c5ff014e0d02232c1d9074910661d484ac8587133425a428188ca156c229403d807a129a034c02108cd00f613d85f30bba0e3c2ea85f30172159c194828104f614ec283832b0a1e0c9418685cd075600f4004806905f6087c1a28553046a12ac241854706b6175c20c42818be6141c195850f064a0a04161816102f611da161c5f304f6177413d853b064a17cc283832905020c34287832b058612ac2ea80b90b9a00f4004806905f6087c1a28553046a12a42a3841907860eec20e85eb0b12148c24f45cd8172173417d42818be6163c14045dd871a0a3a161c27b05860a74147450f84f6145a266c45d08de161c2464483877e120a1f8c4e109d202ec0d883f109990a0617d8281016a143a2ebc3bb0bf514862ef84ac88c3124c23a851f08c508ee253835b0955076601081d880d30084002823b00d20ae21dfc52108c10dde010801f06ed040608083be8aeb08f41ff428383aa0a0c00441d383a610a40044507802a141a1d1c3a30bae0ae22b0c2b70b2904de07c80ac81e704dc0794515826e0662264c0070bb910a609b8428850704e414141c98392056a25ec0190a2912ce25e84b30ac20df2242c485099211d2177c2ef0ae9130613d84c08a0f09ec283450f89a2143c0044507808a181a1bdc5d50a0d0a06140823f04020cf4135837a8c0f175414a428380ce0a0c0cb85d48c0b0a0401280650571180e13a84968bf71164253850908d911ee23d8457093a11ac28f84888be7082c2f9448189020e62239c49109fe11ca2efc363095113de09b84f6897704dc25d45d386ba0e62079c0f30159169e2e98474897f123c0dd8470897703e40cd449584f617da1bdc33d0bfe0dea230c49108e612dc1eb846088ef11dc1ae85a70872121e1ed81b288ef121c25d84bf08ca12542c38476893f127c2ef84568a3f02f428f455f8abe1022139c483096612442308273089d12061ce85fb06c61202300c34706fd00b601680088ad715ac2434481890206d42474479837611e22fec5fd0731169e245840908f905b6095816d028d06ce23e846d091606cc2d345ff867a046c1a045fd8bfa0d7c23a8543090917f6240854308e1119e00f837a879711e40dd846683170f2c0c5403b8076002215bc2b10bfa0ada29ec38902be05640b7853c8bfb023401445fb890606d4248435d8bf60d7c1ae84b68bf712e41b184bc839f05ec0a441cd839e073401245f9899e0e2a2fbc12d071517d6099838a8b7b04b42de45f384f608922f6c281000a08fc2f6407f80fe02040a64179835605e22f8c16f0bcd17be2978008806b00d400445ed857201d404580688b7b069c0a643f187e216f22d3c46d0b4e11622f5c4b5096212cc23785df08b917a61a384a883b3008c0ec41f983f200222f3c12b0295179601e80088bc317842c141f783ee086a2cbc3230b2d177e05e84cc805300a42ef45e3802e00640d745e18abe09ca07ac137023a03d405645df80e201a2185c30b01560e2a2c8c27b07151626235847508e611c4291846e89af023c044819a87f70a042c44179816e05e40a7424d84f6164412682b684db0d941d24225835a0e2a101c51107f60df4101822483970c6c27e409384da024c26b41c98396072401245dd847e171a2edc01b041e0a3a2c2c0b50295145605c807d05f50d860e883a4835b04c40978008835706b40d542e386860ffc2b641ed82ee05d4006418981660be202fc27b04fe09f40048389072e017c0d881b5037a122c23683b102e605642a780bb0152029406680c9094e06240f6806109520cfc1a08269075e0dea030c3630a2a01820f6c30d05ed062613f827d0012017c0de846d03620e240da848b02e6056406684a704f60e5c1d8854f09460d1425281b509160af40f68399086e10b41f28189072907b61af858480bf09ec13f827d00120d84245819f00be07b417183ad09560e6c1ac835d06be12a42538573869e0c642aa830703f602a41a142e383da0e6c13f827d001202d417b8325063212ac1af84a683db0d8424582e304fe09f40048389086e0f8c21c83bb07b6067c0c580ed016a02b405d85730726167c1868325094e07b4255457382c205c40a9846c80bf0e5c25184a50a9e0af41ce8437085a0f8c1f2839505520d1411a818b01da017c1a084a885c70e5c13d84a305320a742b984a50a9e026c15e82e30739079e09381e686c30d841d884a486c309ec251827f04fa00241c482d3073a10dc216817b06c202d40a3436182f60e241b04557860e155c1844361833a0d8413d84a304fe09f400482bd072a0d1410780b505f517661c48045029907060e081588baf064408c45d5858e0b1400d407b808601e403d858b07120a4212cc0b703460be412c807c8ba712fc0dd84928ba306ec0aa45cf821202040d745cd821a042c0a745cb816e052a138c21504e2089a2e4c309060a047c06742c985920b2c00d45c786820cf408d80fa8233046407d4571825605c40a444fd841a15c417a82f90a6213f2181c10b0035099605e8313060507ee13281fb04811716002804e862f0c5c18345c386360c1a2e0c24f0485)) (q (ReplayFast.packedGroup 6 0xe62c7834f010a04b40d3803f01ea05c411b82ef029200e4172413188da06ec24540f5810a0d3c0d3813101ea068c2fb808481eb04b407c80b509ee03d40ca4131810a04b403d858e810b01642c7834f06960114256808500f605ec0d58179071204ac217814f05660bcc14a82cb0a9e17f421c83bb094e11b422c81310a1102162c7834b010a04ac0c4829d076502161d984ad008a0b2c14e8085052e0bb41c98161094e056c2438439073604c61af84aa810b05fc05b80d7054a105a031c45d05a6116a02cc05906a209ec112827b047e0b1202cc58f00c60d3c0d3827d03d1014e0128367043100de02181810546004402d850d00b2021401b80530262083c2c58503029500de02c818105461434042803700a507e602185f081a70294069409d8086027209dc2a3030e166208ec17f0985035608e80d4825302ec03040ef81de026a083c12f03f103ae28b853d027501960bf80b700ca03ac08380b7025107e6096813103f2171a0eec34b0ab9035e19580d7082e0be4115800e83b700841444199876e1422040c33f0686094412040418082020414840598546060402180588047008401181da832b06640ca808b03b90b7621082e0813709d404d403b853a0b74148856f00750b960b88467016e0344095850481a304ac0b8815d003e023c068842a84ff04ac2d7427d81f21452065c27f04fa002410680ca85bb0b242ed42db85ee0bd405c84ea85b30114165829085af09440fd82d684d70c1c135837885af0cec18240b18162068a15fc56d06850ade01582b7067e0cf408c801903f50ade015834f06a207ec08c8342855f17542b042a7865210bc10685ab04660ba428c82968513008c0ee41fd8aae07f4184409b81360a6c173425785a6160a126c12b04b1086e0ba841681c309f41058295096a0bea033c127061e09d4005809b05ce100c20283d507f21444070822705fe019a100c2570599074e1d384ac822f045c1a1415b8ad608041e54033875a056c05a856506a60d1418f846702e2058426f812f075e0e9c1c88385062e02ec03f8045095a0a440a685bd04f60d240ce80e5087210dc1ed842d00660afc1ca415b875a0e9c2f7831f03a60ebc172820b04fa006c17a8531008a141c256829907220a8c14a854f057612d40ad81490256039410ac43d080e084e22484a50a16122a01bc2a304fe00da000c213042a000208fc56d023d07de04881d985b600ac16e41a384fa15fa0c4c04502e213e42f3814905e2020414b407b82f6152a02dc04503020a8c03d805a82df058c05e84130a11056e09681490b6601141814095873e0e8404a41018202132209dc36d03b1019618e81a2809b04ac0268064818b0c8c0624033806611fa07bc01f0046136413640c983ae032409a815e81970cb40c440ab86ee022c1d2406582de056a019c46f0a3a1232015c02b053e03dc13d81ca805703dc1d5827b0a1e00cc1b2806501560b5c01581f70aa902ae1b2826d06b6151c10d85a5060a0c2c08e8596805700cc03280f704f60e2c1b282d705b20abc0658295056e00ac2bc40338a1e03dc1d5827b01560c641c584950276082c126835b054e07dc1b880330612007c23c85b4849b0b5c16c8370827704ec17c40ab81ee09ec1b783190b3e082c1c58289049a00cc00480ab04d607dc184436f81ee0e9c13d84950632042c17a85d5052a0d5c12882b686b70dbc23242c58baa082c2b041d983ae0e9207bc50f01ed0596151842681ef125411880f702ca00f416240f78756122c1d483a7001e0eac13d82b90a7603dc0ec85a1043e0efa0ecc52f04f614ec0ec821f0a36002207bc4ab094e1104241835b08fa067c07b41658462059201bc037052508c615185f3098105961d5848b0752129423e827b07560e7c11882af0afa003c224846d03ca05941f583db057206ca162c27b05870a7c27e423187520e9c1d582d704620cc413cc00f057108c60068231058611f2118c27b053e0ca42be8231058a09e2198c29f06610efe28d85ee85870b0c255823b077d0da6223844a858711f4255848b033e110407bc2b3077e0d1c161844d08be12c42478127013603da161c3bf05660b0c2eb841f0a46115c24440c586d203121b8c21b09a1032e003802504360dc4065432183020c8208dc399095903f607e819a822f045c08d830689bb15a425644d989a213bc26e830689a30c241ba830488f3086c26c800884d70c1c135830888ef168c0cd44738bae10e2030c4a900c2129a1e0c2b30bf5071608583c105e9070e0e281c300490d761ae839a82170be408582f4884f061c20b411f823e0d0a1f6c0bd08a90f761ee84bf07390f762928472874705542ad847885730cac0bf80d6856711dc25c845f062a1272153c2b90b820aca141c48f00c2124211ec4fb073506160c282a683d304b42134137825a02d409b41d3802a02e426f403f830200fa0cbc32b02fe096201fc12d034e16cc0a480b9007e006a09cc5f305f5019e187859c80cb01941ee836b0aea08f426d834309a20e8a032c0670b42019401240fd832e03f207bc37f07da07a2033c0f70272019c2cd406580ca12ec00f82d9050608fc30240f786da03dc0e9823f06850456099815b0b7e057a074c39d073206c41ac842881af02dc23380eb01d2045406b445788d60f5c22b416d84aa09e20b5c16b02d9) (ReplayFast.packedGroup 6 0xeec20f84150472180404c844e814b00540518151009614e41d384ad03760b0411e8521094d012e00a804b00120c94079404b802a006c11a8009067a0d041ac80ed03be03640a880c108fa012c09380a4818304b407c8580814b067c1f440a385460604052404b897211d4231819908c100d6106842f0afa0ca41108297019600d2024c1a30529000600580bd02ce006c27680df009601241e983d1081a132c132850901820cd40518000821b016409c40a5808604ac26681a2802b0c6400a40198a2e04740d14015846a00cc0798345014a0a74086838b0bee14ec0d6820b02160be40558141052a149c00a84ad06ca045c00c4015840e00cc00d8235072e0ecc2a780150956046c21d851106fa180c252410d850a07fa052c20701e600cc11a8393027a0e240d181fd03fe029410782870b7a053423e810d06ae0b8c1b2805f095904f61c581ad027a1312077c12701dd047e13a82dd01e10416224848b076a125a079c2f705ea02d410585ee81b7082c0d185f880c7018c22a40d3834603340fe401b803601fe0b2810f02fe0cc40e4827880cb05940c1842f001e043c0b582b8802b05ec23381a306b2019418380d50bee005415f405780fe116200dc01b00ae0a7c22c803300ff125c18984a680af015c22c406389120c542494057853e015624b83150955006e1868201003500d602b800c803700d41d484ad075a0c341d8839302c2050c159820f041613e40d68039023e125c02a845508a606ec00d847d00c602741ab823d021a041405d814d010a1792031c0d500be0b6202ac30d072600e408f84f9075212b41d683b102c208d418a85a7092611d400d847d00aa0d6404e82e3060d015623a8485047a10fc06d82390a99006e2de80450bca035400d809d03f203ca01ac219006a12ac24b8047862a116201ac219006600d424d845d062612c201ac2190286082c107830d075e0e9c27c8393030206b40698033095a05840be804502b60a4403f82c700ea02d401a804702aa10e402a84bf09ce12ba02ac30d0726058427c818102aa10e40c583df079201540a9806309fe11520a9c313017a12640a9848883170c3427c839302c217dc0c54155878e0f6c0aa822b00ab110c235846900aa114a115c1570ba20fb20aac4bf02aa11c20c5c47d08f60e8c140831308e1056e0be8045006612b40d18349016a02140ee85bd029a03b41ee847d02b606740c540d3806612b4069817d008a01fc2de829100be11f20a9c4d50822054a0a1c30d07260c3417c81ff02860a4a10cc30d0401038e106825b04a6038c17e4217832e0ae2103c29f0401043e05b84e502fe10d414680e08183043c0608300840b097c12e8226832f0c9c0cb4201841a13f40ffc1a3016a0be20fcc0bb047907c6123820483d30d7c27882168137026c22441e582c6134a0ebc0bd073210e41dd830082fb0c941aa82da818b16b4127819281870d0c1338080811306b41c482a10086075a029c13b0056128c1b2808908da0eac24583a9094a11241d4832306ca0eac1828307018a030c15e817d03ca084c167826d074e12ac04d849700a6075415b41e58646102c11c81e508fa05fc096825882fb0a64272401986ca0c1c182802b08a20b5c0fd833f003215b2058c0b102f9070609981c083b305c413f41d7840e0a4a0e5c1870086162c29582310526010410041c9865609320d5c3af0915065e0ba824c832b15dc0ec82b08327001c0bc413182620e6a095c043025506260458002830b04b42c080f9078a09f20bcc33f068209a41204159812a17ea063c0c7030a0eca07ac17f082d031e21783b3030600340754037864200da04ec5690832019603280c7013a0d642e1829f039608340d180a505f101960ac809d0956031c26e802b0952125c252853709160d1c13a8179001e112404d84050a2203d4032845882f3060406b416d82ee035a0acc569026f0eac256409d8632031a02dc1810546016c04e40678536019a097c2750b7104ae07080b908020a4c0a4820b035903860a580e1029d03ae1068329053e08cc117826301d5038607081ac80e301c401640c7847612a2044c323018d01ae09581c8805b00b40448002805b00b4044806a823f0a740a180b905e60b2414b403985ee0b6c05c80b5007104260b8852d025604ec15181f90b1a0044084805b0a1a006c0f885e2811f05c4095808e823b05c409580cd01f5023e0ac84e1011e171207dc15909c2023c02740f5862a0e0a075c16d09e9035e151839281ab163c16d40ab84f60aba046c08d015500e60d18038810b04bc04240ad825e0472036c193099d0016002806c80d700140354003800601aa027c003009d019e0b4806680f30af404d406f80f201bc13e4095894e0c4422c405186520a7c106800d00770884161402f805e014201cc2cb00750026004812b007205fc05b816501ad00fe1b6836b012a009201cc009025a04ac01c834b075600c6255846d094e11f422c858709150026018834f034e002427b8580801300c4004819701aa04dc2c0403180620e3c177403180120e2c0cb80590b1e0d14018816102f600fc2c080b50bb2067424384310a6e0e52042c0b5015900fe1d480388063119c2c0400980720e2c0cb8351069e05c4177807d08ce03440ae803105ca002401f81ff010a075c08f80ea810b03ec012836b0685))) (q (q (ReplayFast.packedGroup 6 0x17a425582bd0069005603184890922124c222829b0029005e00b85f7034613dc25d80730b1e005c2fb81a304f613dc0168048803f0a4414982090599006e147853304b6093c19e4017804a063c2c08025031e14fc0c885bb04f6062400b81790036070c00f83670011007e2dd801b038e09ec25680250312063c0e1807500de128c29f819100ba136c061823504c2007c2a782ad07ca10dc074401b804a06442dd827b031e14fc0c4801702f2022c001801b0102030c0ed800900760132016c0f9096a0312013c2bd04250096096853f004a06940e7827d0bc9009624a84a30362000c2fb81a3018209f40d381a9030a0d64049801b010e0754256839b086e0f941a780c50b5a08d4125801f004a14d4154401f853a0baa00dc3b90241000e00181330b21000e00d81d10266000c013801f01f20ee426b84e8800704cc2c0801b074e0744099804b005a057c0648529022a01cc0468002805b006c1d381d1026600b42db8177009e0ddc0488360805b02a401685288097006c0e880cd0855006e0258173085e01b41d7801b0382016403582b301760182038c24f0a650186256801300c101ae21784ad02ca112400984a5094e12ac29b81e9092d016609980090b0203e402c400187ca0af400082a8809701b4099804b0b0201ac05a81dc8097006c1d9801b094a065c25684a305a60af4192816d003601b4099817109f2119c14c81a302ba012c2d181490352069c1aa820f052a094c10a8399073a0d640d883870142044c07e406d826601a418c80d30715009e0d185f48037006c14e831909f1006e14e821b075a006c15984ad00d612ac05181710266160401384a7095202a41f884d7009d01ae09980090182160402c80848093069c10782fb016a0514024402d805a066a034c31b05860c6c10681fe80b30d0419f806904d20dd201ec23f04f60fec2a28194803710bc0f6801a801b00342d585ca806b112424b8459062a03ba014c077013d008614f8034803f0744214401380260ebc0128013059e01642a78349018e00f42fb801f035a082c283810b038a02aa00fc5f702f600f41c9846700ca08c403d82db00da1794145828d021607140f782b50b4600a4010801f00d6087c067826a80db05ec0e7814b096a0bcc2ca403d863217dc01e40598756004a012c013059e0eac2a7827b00b2043403681010449004e0098537004a100c24580130a9e0e9c255809b0949013618c836504da03dc2aa8513022207ec19e83ff068615cc08c8361019d009601280130a9e0e9c255807f014a03641b2809506660aac1ac84a3094a0b4416a853707760f542458459024e01340d0807103c211b405e80bf036e037405783cf098d013609380b307e60342012c0a50026153c06c836d06d600941d384ab00fe0ccc15583a10a6e12941ed845909160794236804d00e21124059856281b3004c2a783a70956122c03f84590a6e0b3c1d281b1094a02cc0f380d181461122059c3ef080e026e00e80a30136125a052c0130a9e0e9c25584a9068e122c03f8459024e004c2a783a7013a000419b83c3003a107402a8600805b01cc016407980120bda038c19d033e15c423e81d109e601c4274401380560ecc01980a500560ecc197807901b2004a052c49508fa143c236802b091612b40da819f07660b3c22c8163006600f42538231017a147c11e83d907b60f8c1f5818d00ba02941b18272814b0b3c1bd834d0941020e01983b280db09ec036838a80f3061c06b40538aa210cc0df403b8656014c00482f705ea02cc06d401b86520a7c01d4015868e047a003c4b1089a117c2f0848e800300042368015046a01e42bd8007001216b405382fb050e006a013c13501f5006e0b884cc800f01e42bd81350146005400d8099010605c405a84cd028e011414382fb097a0d1403e8255000e009c1d581eb095a0d24094402782e204d40d783b30b6e074405480a0800f011404e8007002a007410e81350146006c11a83a9076212b41b981af08b2009c05d80a9014206c40e6835d04de10ec167851109560ef414140a188ee13a204cc1750391020e192807902e202d413f40798346145a025c5e501a2171201dc20d00750006000801d8652081a000c00102a2028c00a800f05721162009c325040e003c10b84588003004c0d58013091600542538001002a006c11a83b1075612b4004833d06820d642a080c101e6075c01e854e800312ac00d809d009614241dd841f0026028c06c800d002a0004222844f076203ac1b440018036027428483bb083e049420a83e1017a059c2698157010601e424883470c020df4091825d003a0f341fe800080f317a400d809d0a1210541f0816709a602f40ab80830776107c092837d06fe0974091801d079a0ff400083b101d612ca000c25d048a006c284840f07860ce403c800104ee0b7c075849680f30284057404b813a004c05180d9001a005400d848f096e12e42268347076203ac258849d04ea002c14d80f1083e0fe41138229040a07d40f883f507ee07ca009c0a301b2003400a801b0096029404e8013096e12e42268347077a106c21284e3080e01e428084ac80f312e401583a9095e03ac25880790939004e00d804b014a027405181510a72142420a83e109a606e40db84ab0a120eec20f81510a72049c1de816f0702092407f825d0026) (ReplayFast.packedGroup 5 0x68c0d68041003d001600380990009002614d8496800f00cc002800f04f1001600b83a70066003c02b8033000a005c256800300120004009848108720eec21f823904e60c9423e800706c6005418080bb09c210ac047802503b2168c011857103ee173c2f182430569005e00183b30066129c01584a30956005c15e800f0916125c22c80670891003e198803300a100160518033005a0012004c00300260022002c0050066000c1d980a3001e085c0018013006612b4000847d0146005c004850f0946005412b848a802b005c25180030026005400d8299064a0e4a00dc43d080e009a004c4ad0002127c0044015895a0004019800302c205fc0b880130013005420880e4800b00cc00083a7000a05fc0b88030800b00cc001800500360e4c0158001001202d417880a7034601c4147401b80660e3400480b501720bd40838580800b00cc002838d00f1001601580a3000600040708029008a00dc11b8147071206b40178005007e082c00d4037808a00ac00085e3027e06bc29f807d0206064c2f2403580860a8c0c080d70006016c0008089045a162c0a585cf052d00ce00b8003000211f403484970916004c0108033033e1124255829b020a102c11c8563021e1162010c109027600da00bc4a500070eb40014015800206ca001c003053a03d2001c00108fa122c0cf83a9095a06d414e80a3000613e422c84ab08920c640938169094e078c1af855e800712ac22c829d000211f41d484ad08da017c16c848b033e164c1eb83e7094e138c18c840901aa0272000c00307620002001c003075e0006000848a800700042458423016e05ec010839300060054009801707560c3404e84ad08e6174a010c3ab053e005c00a8013095a0274001846d08b2129c15981d6801b02c40e54001802a129c000800d03a5000600684ad075200ac2518015002e000c04e8013095212942558001081e10740ac8523092e0cac00a829f004210bc10680cb01c614ca006c01501460034016c33100a100360ef800308da06ec0168439002e028c1dd8015001e0ae4006809d0781003600180150146003c15c849703be000c23681bb005a10e400a84a70776005c1cb80350a42003201ac31308b1003600a8003025a028c012800d057217ea016c0150006005c1ae83dd075a004a012c04502f9005600a8025068a0c6401c4025802a0a74012843b0a220a9c00a83b1075a005c04e810f091611642558055077900960018015075212b41d883ad002e02740984015825a005c00a83ab095a0ebc04e85910946129416980010ab10056041810f000600dc01584a3074e129403482bd002e027400980150956)) (q (ReplayFast.packedGroup 3 0x12942558005025d0046000800b00420062007c0030762129400484ab04f6145c00382750002002c0108223000a0024001802b095a00340bd847d08da150c21d843d080e0b8415d8011013a003c18c84670b9208440238202802309ec000800307620e2c29d803d0359002e25380030762004c00480070022000c1d8801701a2002c189800108fa12ac252835f04ea0a6c00a4017826e000a00ac39900a610e421d843d07f214442038271024a025a008c00308b2003e1958064801b000c1d8801280130ebc0014007803a125a002c0090891000e0028035000a0604001805b01ae0a8c02182310022039c056800d029e) (ReplayFast.packedGroup 1 0xc09b801108da002400183b1001a000423e81bd073a10f4203800f0946002c01080070446))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 5 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h43 h58 h60 h61 h107 h113 h122 h123 h125 h126 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have u50 := (R u62 (R u58 (R u57 Z2951 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2952 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2953 57) 58) 62)
  have u90 := (R (R (R Z4053 u26 26) u43 43) u107 107)
  have u106 := (R (R (R Z4113 u42 42) u43 43) u107 107)
  have u114 := (R (R (R Z4125 u43 43) u50 50) u107 107)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1687 u113 113),Z3758,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z679 70),(R u121 Z2107 121),Z4084,(R u70 Z679 70)⟩,⟨(R u70 Z1089 70),(R (R Z2616 u49 49) u59 59),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u124 (R u90 Z1417 90) 124),(R Z2884 u64 64),(R u124 (R u90 Z1417 90) 124),(R u124 (R u90 Z1417 90) 124)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1798 u67 67) u107 107),Z3829,(R u71 Z312 71)⟩,⟨(R u1 Z798 1),(R u106 Z2264 106),Z4109,(R u1 Z798 1)⟩,⟨(R u71 Z1156 71),(R u124 Z2681 124),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u62 Z1496 62),(R u128 Z3246 128),(R u62 Z1496 62),(R u62 Z1496 62)⟩⟩,⟨⟨(R u106 Z460 106),(R Z1900 u69 69),Z4015,(R u106 Z460 106)⟩,⟨Z916,(R u62 Z2345 62),Z916,Z916⟩,⟨(R u90 Z1303 90),(R (R Z2751 u113 113) u125 125),(R u90 Z1303 90),(R u90 Z1303 90)⟩,⟨Z1561,Z3373,Z1561,Z1561⟩⟩,⟨⟨Z599,(R u71 Z1988 71),Z4043,Z599⟩,⟨Z976,(R Z2456 u64 64),Z976,Z976⟩,⟨Z1375,Z2815,Z1375,Z1375⟩,⟨Z1588,Z3579,Z1588,Z1588⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u106 Z1724 106),Z3763,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u71 Z723 71),(R u106 Z2154 106),Z4090,(R u71 Z723 71)⟩,⟨(R u70 Z1100 70),(R (R Z2644 u113 113) u123 123),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1431,(R u121 Z2944 121),Z1431,Z1431⟩⟩,⟨⟨(R u65 Z399 65),Z1825,Z3866,(R u65 Z399 65)⟩,⟨(R u65 Z830 65),(R (R Z2297 u41 41) u61 61),(R (R Z4127 u43 43) u107 107),(R u65 Z830 65)⟩,⟨(R Z1213 u72 72),(R u124 (R u114 Z2687 114) 124),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨(R u90 Z1513 90),(R u128 (R u124 Z3296 124) 128),(R u90 Z1513 90),(R u90 Z1513 90)⟩⟩,⟨⟨Z477,(R u6 Z1915 6),(R (R Z4022 u43 43) u107 107),Z477⟩,⟨Z935,(R u106 Z2366 106),Z935,Z935⟩,⟨(R (R u90 Z1318 90) u122 122),(R u62 Z2768 62),(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,⟨Z1565,Z3437,Z1565,Z1565⟩⟩,⟨⟨(R Z627 u69 69),(R u71 Z2000 71),Z4064,(R Z627 u69 69)⟩,⟨Z1001,(R u128 Z2475 128),Z1001,Z1001⟩,⟨Z1392,Z2845,Z1392,Z1392⟩,⟨(R Z1613 u64 64),Z3615,(R Z1613 u64 64),(R Z1613 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1746,Z3787,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z730 71),(R (R u106 Z2166 106) u122 122),Z4097,(R u71 Z730 71)⟩,⟨(R u7 Z1130 7),Z2654,(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨Z1468,(R u128 (R u124 Z3097 124) 128),Z1468,Z1468⟩⟩,⟨⟨(R u65 Z409 65),Z1850,Z3876,(R u65 Z409 65)⟩,⟨(R u90 Z873 90),(R Z2323 u125 125),Z4141,(R u90 Z873 90)⟩,⟨(R u121 (R u90 Z1252 90) 121),(R u124 Z2693 124),(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,⟨Z1534,(R u128 (R u124 Z3309 124) 128),Z1534,Z1534⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u70 Z1941 70),Z4028,(R (R Z524 u67 67) u107 107)⟩,⟨(R Z947 u67 67),Z2384,(R Z947 u67 67),(R Z947 u67 67)⟩,⟨Z1322,(R u114 Z2786 114),Z1322,Z1322⟩,⟨Z1573,Z3508,Z1573,Z1573⟩⟩,⟨⟨(R u70 Z664 70),Z2016,Z4071,(R u70 Z664 70)⟩,⟨Z1022,(R u114 Z2583 114),Z1022,Z1022⟩,⟨(R u124 (R u90 Z1405 90) 124),Z2850,(R u124 (R u90 Z1405 90) 124),(R u124 (R u90 Z1405 90) 124)⟩,⟨(R u128 Z1629 128),Z3619,(R u128 Z1629 128),(R u128 Z1629 128)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1778,Z3805,(R u70 Z279 70)⟩,⟨Z751,Z2223,Z4104,Z751⟩,⟨(R u71 Z1150 71),(R u124 (R u114 Z2675 114) 124),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R Z1479 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R u90 Z453 90),Z1869,Z3883,(R u90 Z453 90)⟩,⟨(R u114 (R u90 Z889 90) 114),(R Z2328 u125 125),Z4154,(R u114 (R u90 Z889 90) 114)⟩,⟨(R u121 Z1261 121),(R (R Z2722 u49 49) u61 61),(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1540,Z3320,Z1540,Z1540⟩⟩,⟨⟨Z577,(R u70 Z1950 70),(R (R Z4038 u43 43) u107 107),Z577⟩,⟨Z951,Z2424,Z951,Z951⟩,⟨(R Z1370 u123 123),Z2806,(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨Z1581,Z3574,Z1581,Z1581⟩⟩,⟨⟨(R u70 Z673 70),(R Z2061 u72 72),Z4077,(R u70 Z673 70)⟩,⟨Z1048,(R (R u114 (R Z2591 u113 113) 114) u122 122),Z1048,Z1048⟩,⟨(R u90 Z1412 90),Z2856,(R u90 Z1412 90),(R u90 Z1412 90)⟩,⟨(R u65 Z1673 65),Z3654,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1693,Z3760,(R u65 Z31 65)⟩,⟨(R u7 Z703 7),(R u121 Z2109 121),Z4085,(R u7 Z703 7)⟩,⟨(R u70 Z1091 70),(R (R Z2618 u49 49) u59 59),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u124 Z1419 124),(R Z2885 u64 64),(R u124 Z1419 124),(R u124 Z1419 124)⟩⟩,⟨⟨(R u71 Z313 71),Z1799,Z3830,(R u71 Z313 71)⟩,⟨(R (R Z814 u25 25) u49 49),(R u124 (R u106 Z2265 106) 124),(R (R Z4123 u43 43) u107 107),(R (R Z814 u25 25) u49 49)⟩,⟨Z1170,(R u124 Z2682 124),Z1170,Z1170⟩,⟨(R u62 Z1497 62),(R u128 Z3247 128),(R u62 Z1497 62),(R u62 Z1497 62)⟩⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R Z1901 u69 69),Z4017,(R u106 (R u90 Z463 90) 106)⟩,⟨Z928,(R u106 Z2356 106),Z928,Z928⟩,⟨(R u90 Z1309 90),(R (R Z2752 u113 113) u125 125),(R u90 Z1309 90),(R u90 Z1309 90)⟩,⟨Z1562,Z3382,Z1562,Z1562⟩⟩,⟨⟨Z616,(R u71 Z1991 71),Z4044,Z616⟩,⟨Z991,(R Z2458 u64 64),Z991,Z991⟩,⟨Z1380,Z2817,Z1380,Z1380⟩,⟨(R Z1609 u64 64),Z3591,(R Z1609 u64 64),(R Z1609 u64 64)⟩⟩⟩,⟨⟨⟨Z161,(R u114 (R u106 Z1727 106) 114),Z3764,Z161⟩,⟨(R u71 Z726 71),(R u106 Z2156 106),(R (R Z4092 u43 43) u107 107),(R u71 Z726 71)⟩,⟨(R u70 Z1102 70),(R (R Z2646 u113 113) u123 123),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R (R Z1450 u25 25) u61 61),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨(R u65 Z402 65),Z1840,Z3868,(R u65 Z402 65)⟩,⟨(R u65 Z832 65),(R (R Z2299 u41 41) u61 61),(R (R Z4128 u43 43) u107 107),(R u65 Z832 65)⟩,⟨(R u121 (R u90 Z1246 90) 121),(R u124 (R u114 Z2688 114) 124),(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,⟨(R u90 Z1518 90),(R u128 (R u124 Z3297 124) 128),(R u90 Z1518 90),(R u90 Z1518 90)⟩⟩,⟨⟨Z480,(R u70 Z1935 70),Z4024,Z480⟩,⟨Z937,(R u106 Z2368 106),Z937,Z937⟩,⟨(R (R u90 Z1319 90) u122 122),(R u114 Z2780 114),(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,⟨Z1566,Z3479,Z1566,Z1566⟩⟩,⟨⟨(R Z628 u69 69),(R u71 Z2003 71),Z4065,(R Z628 u69 69)⟩,⟨Z1003,Z2483,Z1003,Z1003⟩,⟨(R u90 Z1402 90),Z2846,(R u90 Z1402 90),(R u90 Z1402 90)⟩,⟨(R u128 Z1617 128),Z3616,(R u128 Z1617 128),(R u128 Z1617 128)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1749,Z3789,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z732 71),(R (R u106 Z2167 106) u122 122),Z4098,(R u71 Z732 71)⟩,⟨(R u71 Z1139 71),Z2657,(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1471,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1471,Z1471⟩⟩,⟨⟨(R u65 Z411 65),Z1851,Z3880,(R u65 Z411 65)⟩,⟨(R u114 Z875 114),(R Z2325 u125 125),Z4142,(R u114 Z875 114)⟩,⟨(R u121 Z1255 121),Z2700,(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨Z1535,(R u128 (R Z3314 u126 126) 128),Z1535,Z1535⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u70 Z1946 70),Z4033,(R (R Z526 u67 67) u107 107)⟩,⟨(R Z948 u67 67),Z2385,(R Z948 u67 67),(R Z948 u67 67)⟩,⟨(R (R Z1344 u25 25) u59 59),(R u114 Z2791 114),(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,⟨Z1575,Z3509,Z1575,Z1575⟩⟩,⟨⟨(R u70 Z667 70),Z2022,Z4072,(R u70 Z667 70)⟩,⟨Z1035,(R u114 Z2586 114),Z1035,Z1035⟩,⟨(R u124 Z1408 124),Z2853,(R u124 Z1408 124),(R u124 Z1408 124)⟩,⟨(R u1 Z1644 1),Z3620,(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1794 u67 67) u107 107),Z3826,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z758,Z2241,Z4105,Z758⟩,⟨(R u71 Z1152 71),(R u114 Z2676 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1480 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R u106 Z454 106),Z1889,Z3884,(R u106 Z454 106)⟩,⟨Z898,Z2329,Z4157,Z898⟩,⟨(R u90 Z1297 90),Z2729,(R u90 Z1297 90),(R u90 Z1297 90)⟩,⟨Z1541,Z3337,Z1541,Z1541⟩⟩,⟨⟨Z579,(R u70 Z1951 70),Z4039,Z579⟩,⟨Z958,(R Z2430 u107 107),Z958,Z958⟩,⟨(R Z1371 u123 123),Z2807,(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨Z1584,Z3575,Z1584,Z1584⟩⟩,⟨⟨(R u70 Z674 70),(R u121 (R u106 Z2096 106) 121),Z4078,(R u70 Z674 70)⟩,⟨(R Z1051 u69 69),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u124 (R u90 Z1414 90) 124),Z2857,(R u124 (R u90 Z1414 90) 124),(R u124 (R u90 Z1414 90) 124)⟩,⟨(R u65 Z1679 65),Z3656,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z1718 u2 2) u42 42) u50 50),Z3761,(R u65 Z32 65)⟩,⟨(R u71 Z717 71),(R u106 Z2145 106),Z4086,(R u71 Z717 71)⟩,⟨(R u70 Z1093 70),(R (R Z2641 u113 113) u123 123),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u124 Z1420 124),(R u128 Z2887 128),(R u124 Z1420 124),(R u124 Z1420 124)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1820,Z3831,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u65 Z821 65),(R u124 Z2268 124),(R (R Z4124 u43 43) u107 107),(R u65 Z821 65)⟩,⟨Z1176,(R u124 (R u114 Z2684 114) 124),Z1176,Z1176⟩,⟨(R u90 Z1508 90),(R (R Z3263 u123 123) u125 125),(R u90 Z1508 90),(R u90 Z1508 90)⟩⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R u6 Z1909 6),Z4019,(R u106 (R u90 Z466 90) 106)⟩,⟨Z931,(R u106 Z2360 106),Z931,Z931⟩,⟨(R u90 Z1312 90),Z2753,(R u90 Z1312 90),(R u90 Z1312 90)⟩,⟨Z1563,Z3384,Z1563,Z1563⟩⟩,⟨⟨Z622,(R u71 Z1997 71),Z4047,Z622⟩,⟨Z992,(R Z2460 u64 64),Z992,Z992⟩,⟨Z1381,Z2843,Z1381,Z1381⟩,⟨(R Z1610 u64 64),Z3596,(R Z1610 u64 64),(R Z1610 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u114 (R u106 Z1733 106) 114),Z3784,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z727 71),(R u106 Z2158 106),Z4094,(R u71 Z727 71)⟩,⟨(R u70 Z1103 70),Z2647,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R (R Z1451 u25 25) u61 61),(R u128 (R u124 Z3095 124) 128),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨(R u65 Z405 65),Z1841,Z3874,(R u65 Z405 65)⟩,⟨(R Z840 u113 113),(R (R Z2302 u41 41) u61 61),(R (R Z4131 u43 43) u107 107),(R Z840 u113 113)⟩,⟨(R u121 (R u90 Z1249 90) 121),(R u114 Z2689 114),(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,⟨(R u90 Z1519 90),(R u128 (R u124 Z3307 124) 128),(R u90 Z1519 90),(R u90 Z1519 90)⟩⟩,⟨⟨Z506,(R u70 Z1938 70),Z4026,Z506⟩,⟨Z939,(R Z2379 u126 126),Z939,Z939⟩,⟨(R (R u90 Z1320 90) u122 122),Z2783,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,⟨Z1571,Z3488,Z1571,Z1571⟩⟩,⟨⟨(R Z631 u69 69),(R u71 Z2004 71),(R (R Z4067 u43 43) u107 107),(R Z631 u69 69)⟩,⟨Z1004,(R u114 Z2579 114),Z1004,Z1004⟩,⟨(R u90 Z1403 90),Z2847,(R u90 Z1403 90),(R u90 Z1403 90)⟩,⟨(R u128 Z1626 128),Z3617,(R u128 Z1626 128),(R u128 Z1626 128)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1752,Z3792,(R u70 Z277 70)⟩,⟨Z735,(R (R u106 Z2168 106) u122 122),Z4101,Z735⟩,⟨(R u71 Z1142 71),Z2666,(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨(R Z1476 u125 125),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨Z417,Z1852,Z3881,Z417⟩,⟨(R u114 (R u90 Z880 90) 114),(R Z2326 u125 125),Z4143,(R u114 (R u90 Z880 90) 114)⟩,⟨(R u121 Z1257 121),Z2716,(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1538,Z3317,Z1538,Z1538⟩⟩,⟨⟨Z552,(R u70 Z1947 70),Z4035,Z552⟩,⟨(R Z949 u67 67),Z2386,(R Z949 u67 67),(R Z949 u67 67)⟩,⟨(R (R Z1345 u25 25) u59 59),(R u114 Z2792 114),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,⟨Z1576,Z3510,Z1576,Z1576⟩⟩,⟨⟨(R u70 Z668 70),Z2028,Z4073,(R u70 Z668 70)⟩,⟨Z1041,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z1041,Z1041⟩,⟨(R u124 Z1410 124),Z2854,(R u124 Z1410 124),(R u124 Z1410 124)⟩,⟨(R u1 Z1653 1),Z3632,(R u1 Z1653 1),(R u1 Z1653 1)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z1796 u67 67) u107 107),Z3827,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z789 u72 72),(R u124 (R u106 Z2261 106) 124),Z4107,(R Z789 u72 72)⟩,⟨(R u71 Z1153 71),(R u114 Z2677 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1481,(R (R (R Z3234 u59 59) u61 61) u64 64),Z1481,Z1481⟩⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z1892,Z3885,(R u106 (R u90 Z457 90) 106)⟩,⟨Z907,(R u62 Z2332 62),Z4158,Z907⟩,⟨(R u90 Z1298 90),(R (R Z2747 u113 113) u125 125),(R u90 Z1298 90),(R u90 Z1298 90)⟩,⟨Z1547,Z3339,Z1547,Z1547⟩⟩,⟨⟨Z580,(R u7 Z1962 7),Z4040,Z580⟩,⟨Z973,(R Z2433 u107 107),Z973,Z973⟩,⟨(R Z1372 u123 123),Z2808,(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨Z1585,Z3577,Z1585,Z1585⟩⟩,⟨⟨(R u70 Z676 70),(R u121 (R u106 Z2098 106) 121),(R (R Z4080 u43 43) u107 107),(R u70 Z676 70)⟩,⟨(R Z1053 u69 69),(R (R u114 Z2593 114) u122 122),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u90 Z1415 90),(R Z2880 u64 64),(R u90 Z1415 90),(R u90 Z1415 90)⟩,⟨(R u65 Z1681 65),Z3689,(R u65 Z1681 65),(R u65 Z1681 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u106 Z1721 106),Z3762,(R u65 Z33 65)⟩,⟨(R u71 Z720 71),(R u106 Z2152 106),Z4089,(R u71 Z720 71)⟩,⟨(R u70 Z1099 70),(R (R Z2642 u113 113) u123 123),(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R u124 Z1421 124),Z2908,(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨(R u65 Z396 65),Z1824,Z3861,(R u65 Z396 65)⟩,⟨(R u65 Z824 65),(R u124 Z2269 124),(R (R Z4126 u43 43) u107 107),(R u65 Z824 65)⟩,⟨Z1181,(R u114 Z2686 114),Z1181,Z1181⟩,⟨(R u90 Z1512 90),(R u128 (R u124 Z3295 124) 128),(R u90 Z1512 90),(R u90 Z1512 90)⟩⟩,⟨⟨Z474,(R u6 Z1912 6),Z4020,Z474⟩,⟨Z933,(R u106 Z2362 106),Z933,Z933⟩,⟨(R (R u90 Z1317 90) u122 122),(R u62 Z2755 62),(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,⟨Z1564,Z3434,Z1564,Z1564⟩⟩,⟨⟨Z625,(R u71 Z1999 71),Z4063,Z625⟩,⟨Z993,(R Z2461 u64 64),Z993,Z993⟩,⟨Z1383,Z2844,Z1383,Z1383⟩,⟨(R Z1612 u64 64),Z3614,(R Z1612 u64 64),(R Z1612 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u114 (R u106 Z1736 106) 114),Z3786,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z729 71),(R (R u106 Z2164 106) u122 122),Z4096,(R u71 Z729 71)⟩,⟨(R u7 Z1129 7),Z2653,(R u7 Z1129 7),(R u7 Z1129 7)⟩,⟨Z1466,(R u128 (R u124 Z3096 124) 128),Z1466,Z1466⟩⟩,⟨⟨(R u65 Z408 65),Z1849,Z3875,(R u65 Z408 65)⟩,⟨(R (R (R Z870 u2 2) u26 26) u50 50),Z2304,Z4134,(R (R (R Z870 u2 2) u26 26) u50 50)⟩,⟨(R u121 (R u90 Z1251 90) 121),(R u124 Z2691 124),(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,⟨(R Z1531 u126 126),(R u128 (R u124 Z3308 124) 128),(R Z1531 u126 126),(R Z1531 u126 126)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u70 Z1940 70),Z4027,(R (R Z522 u67 67) u107 107)⟩,⟨(R Z945 u67 67),Z2382,(R Z945 u67 67),(R Z945 u67 67)⟩,⟨(R (R u90 Z1321 90) u122 122),(R u114 Z2785 114),(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,⟨Z1572,Z3489,Z1572,Z1572⟩⟩,⟨⟨(R u70 Z661 70),Z2005,Z4069,(R u70 Z661 70)⟩,⟨Z1013,(R u114 Z2580 114),Z1013,Z1013⟩,⟨(R u90 Z1404 90),Z2849,(R u90 Z1404 90),(R u90 Z1404 90)⟩,⟨(R u128 Z1628 128),Z3618,(R u128 Z1628 128),(R u128 Z1628 128)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1772 u3 3) u43 43),Z3803,(R u70 Z278 70)⟩,⟨Z746,(R (R u106 Z2169 106) u122 122),(R (R Z4103 u43 43) u107 107),Z746⟩,⟨(R u71 Z1148 71),(R u114 Z2674 114),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R Z1477 u125 125),Z3211,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨(R u106 Z451 106),Z1860,Z3882,(R u106 Z451 106)⟩,⟨(R u114 (R u90 Z886 90) 114),(R Z2327 u125 125),Z4153,(R u114 (R u90 Z886 90) 114)⟩,⟨(R u121 Z1260 121),(R (R Z2721 u49 49) u61 61),(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨Z1539,Z3319,Z1539,Z1539⟩⟩,⟨⟨Z567,(R u70 Z1949 70),Z4036,Z567⟩,⟨(R Z950 u67 67),Z2422,(R Z950 u67 67),(R Z950 u67 67)⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z2803 u126 126),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,⟨Z1578,Z3572,Z1578,Z1578⟩⟩,⟨⟨(R u70 Z670 70),(R Z2033 u8 8),Z4076,(R u70 Z670 70)⟩,⟨Z1045,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z1045,Z1045⟩,⟨(R u124 Z1411 124),Z2855,(R u124 Z1411 124),(R u124 Z1411 124)⟩,⟨(R u65 Z1670 65),Z3642,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z1797 u67 67) u107 107),Z3828,(R u71 Z311 71)⟩,⟨(R Z791 u72 72),(R u124 (R u106 Z2263 106) 124),Z4108,(R Z791 u72 72)⟩,⟨(R u71 Z1155 71),(R u124 Z2678 124),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u62 Z1485 62),(R u128 Z3245 128),(R u62 Z1485 62),(R u62 Z1485 62)⟩⟩,⟨⟨(R u90 Z459 90),Z1895,Z3886,(R u90 Z459 90)⟩,⟨Z913,(R u62 Z2343 62),Z4164,Z913⟩,⟨(R u90 Z1301 90),(R (R Z2748 u113 113) u125 125),(R u90 Z1301 90),(R u90 Z1301 90)⟩,⟨Z1549,Z3372,Z1549,Z1549⟩⟩,⟨⟨Z590,(R u7 Z1971 7),Z4042,Z590⟩,⟨Z975,Z2435,Z975,Z975⟩,⟨(R Z1374 u123 123),Z2811,(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨Z1587,Z3578,Z1587,Z1587⟩⟩,⟨⟨(R u70 Z677 70),(R u121 (R u106 Z2100 106) 121),Z4082,(R u70 Z677 70)⟩,⟨(R u6 Z1076 6),Z2613,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨(R u124 (R u90 Z1416 90) 124),(R Z2881 u64 64),(R u124 (R u90 Z1416 90) 124),(R u124 (R u90 Z1416 90) 124)⟩,⟨(R u65 Z1684 65),Z3735,(R u65 Z1684 65),(R u65 Z1684 65)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1835613 ok1835613)
