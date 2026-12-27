import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2457700 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304359002337) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 15033171975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 123710025212113)) (node (node (lf 1302663) (lf 3408169) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 123156577386536) (lf 4094009387) (lf 4094009387)) (lf 114912455614661) (lf 57731273498665)) (node (node (lf 101715094446217) (lf 3391829) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782372) (lf 125359358771296) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 15906676909)) (node (node (lf 12819112095) (lf 3359103) (lf 12819112095) (lf 12819112095)) (lf 34638710399027) (lf 122060556427418) (lf 2072757))) (node (node (node (lf 172037) (lf 3350935) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 96718788228421268288241696) (lf 7181492323)) (node (node (lf 1204243) (lf 3227955) (lf 1204243) (lf 1204243)) (node (lf 15906218149) (lf 136351522422836) (lf 15906218149) (lf 15906218149)) (lf 12175328513094859710530) (lf 128108608430249)) (node (node (lf 10404369013426501148690) (lf 3375461) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11437233557518980268054) (lf 138554169589866) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 679955) (lf 16040943823)) (node (node (lf 87046200935750735069642768) (lf 11274616837) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103366643761306) (lf 68725987057741) (lf 8523833435))) (node (node (node (lf 79790579942186610048679940) (lf 3211535) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716705222821) (lf 15301640209) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715075) (lf 13134550210374361710628)) (node (node (lf 3556974613) (lf 3440955) (lf 3556974613) (lf 3556974613)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 61030076801099)) (node (node (lf 6241361947) (lf 3178861) (lf 6241361947) (lf 6241361947)) (lf 35737953558569) (lf 1818774) (lf 16040960209)) (node (node (lf 87650737709102135901454371) (lf 15301640197) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570810925) (lf 1826911) (lf 16980484285))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 10201071640) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630151028807) (lf 13208337187768711561254)) (node (node (lf 10268893331) (lf 3424579) (lf 10268893331) (lf 10268893331)) (node (lf 11879686313) (lf 17046683712) (lf 11879686313) (lf 11879686313)) (lf 5436465227) (lf 59930565189709)) (node (node (lf 14832345237) (lf 3375481) (lf 14832345237) (lf 14832345237)) (lf 101717107974313) (lf 52233044189259) (lf 1153052362330144944)) (node (node (lf 125905424130211) (lf 10200743943) (lf 125905424130211) (lf 125905424130211)) (lf 1564735) (lf 140202833862863) (lf 140754603065534)))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 15435874311) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866527) (lf 141302345490593)) (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 66527500738633)) (node (node (lf 828750302635278484) (lf 3359067) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464596172608667668) (lf 138553498501216) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 1957999)) (node (node (lf 14966579355) (lf 3473791) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665754) (lf 6510321755) (lf 8658034793))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 57727649128485) (lf 12214255633) (lf 57727649128485) (lf 57727649128485)) (lf 1597507) (lf 7181459491)) (node (node (lf 5570224147) (lf 3424565) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 12214337590) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 136904835899561)) (node (node (lf 120407060603027) (lf 3506533) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 139654889193596) (lf 105015777091735) (lf 105015777091735)) (lf 680005) (lf 16040911023)) (node (node (lf 123705863938201) (lf 12214255621) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026781) (lf 123709890977997) (lf 8255135803))) (node (node (node (lf 6198790635083801870468) (lf 3326223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6789194545579406164104) (lf 15704342545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6778626117) (lf 15638241477)) (node (node (lf 99516071190675) (lf 3277117) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 128655343566906) (lf 16040452267) (lf 16040452267)) (lf 14027432139) (lf 109412288167125515646877738)) (node (node (lf 4093878293) (lf 3211631) (lf 4093878293) (lf 4093878293)) (lf 66524279136281) (lf 794697) (lf 17248936113)) (node (node (lf 1351717) (lf 15704342533) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 69825498701903) (lf 2089087))) (node (node (node (lf 1679517) (lf 3178785) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 125354526933016) (lf 129204227498147) (lf 129204227498147)) (lf 13490512067) (lf 131407277777063)) (node (node (lf 10671546515) (lf 3211591) (lf 10671546515) (lf 10671546515)) (node (lf 3557187619) (lf 126457259802696) (lf 3557187619) (lf 3557187619)) (lf 6375989323) (lf 68726792429645)) (node (node (lf 2214846491) (lf 3473785) (lf 2214846491) (lf 2214846491)) (lf 136901614297257) (lf 52232909840411) (lf 1153051262549885104)) (node (node (lf 8412490009117514285188) (lf 12080021511) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356211759) (lf 14967070879) (lf 2105473)))) (node (node (node (node (lf 1335431) (lf 3162371) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 16643981319) (lf 127005875314855) (lf 127005875314855)) (lf 1144019321196298414) (lf 1153045214564941984)) (node (node (lf 139273) (lf 3309867) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 102266661453876) (lf 11879686315) (lf 11879686315)) (lf 1044949476249747592) (lf 15638257893)) (node (node (lf 1269787) (lf 3211615) (lf 1269787) (lf 1269787)) (node (lf 12148056213) (lf 136354743648356) (lf 12148056213) (lf 12148056213)) (lf 15101206735) (lf 69826438324303)) (node (node (lf 8191210140627843104918) (lf 1105925) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 6241869901) (lf 16712016057))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582280) (lf 524305) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570617411) (lf 59930162520133)) (node (node (lf 10403094675) (lf 3359031) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 125356540198966) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 15638012073)) (node (node (lf 120409073901723) (lf 3424615) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 5570600981) (lf 131407411994831)) (node (node (lf 1335331) (lf 524293) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 139103053766813) (lf 14020102025499227553852))) (node (node (node (lf 368657) (lf 3162391) (lf 368657) (lf 368657)) (node (lf 8560118009301034123400) (lf 16912449553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840344261) (lf 1892455)) (node (node (lf 810733704834072708) (lf 3350935) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8781505959783715651750) (lf 13422362688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432133) (lf 131407411765419)) (node (node (lf 10805813403) (lf 3482023) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 598041) (lf 17248919761)) (node (node (lf 29140078370853) (lf 16912449541) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 12913153249393756454942) (lf 14093889002893577273406))) (node (node (node (lf 385041) (lf 3178789) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 138548666662936) (lf 129205167055019) (lf 129205167055019)) (lf 15503794375) (lf 130857454854310)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 3691405331) (lf 139651399532616) (lf 3691405331) (lf 3691405331)) (lf 7449862223) (lf 15906726117)) (node (node (lf 2080595991) (lf 3219847) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 104576584816600607743361050) (lf 811091)) (node (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 17114587295) (lf 70927023808609)))) (node (node (node (node (lf 1597603) (lf 3227907) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 17046683655) (lf 127005875364007) (lf 127005875364007)) (lf 35738356260913) (lf 6913040483)) (node (node (lf 1187977) (lf 3260721) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 123157382692916) (lf 11879686309) (lf 11879686309)) (lf 58829174300739) (lf 15638257865)) (node (node (lf 50031738740763) (lf 3375457) (lf 50031738740763) (lf 50031738740763)) (node (lf 30239992635415) (lf 136354877866086) (lf 30239992635415) (lf 30239992635415)) (lf 15101206729) (lf 13503516619794991923246)) (node (node (lf 35736342732825) (lf 1089553) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844155546) (lf 68725718605853) (lf 8389615723))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 97318121824393) (lf 14630469649) (lf 97318121824393) (lf 97318121824393)) (lf 13624713411) (lf 59930430971941)) (node (node (lf 29138736029715) (lf 3522871) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 138550679928886) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 61030211084387)) (node (node (lf 1286173) (lf 3391851) (lf 1286173) (lf 1286173)) (lf 35737953558581) (lf 6241689621) (lf 140203773452495)) (node (node (lf 2886000675) (lf 14630469637) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 1008927827197264028) (lf 17249050861))) (node (node (node (lf 630829) (lf 3375385) (lf 630829) (lf 630829)) (node (lf 58827026554915) (lf 92369177608216) (lf 58827026554915) (lf 58827026554915)) (lf 1026932878448541828) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 3473729) (lf 30238650343447) (lf 30238650343447)) (node (lf 11215841098488869093392) (lf 15435874368) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15906480325) (lf 129758144315562)) (node (node (lf 10805813397) (lf 3473779) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 8120967193) (lf 17248886961)) (node (node (lf 88253503491431971867082756) (lf 139271) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1135011022429913260) (lf 123710025195679) (lf 141304358887615))) (node (node (node (lf 9961593105864873607174) (lf 3162407) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 102265856147496) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15503843527) (lf 130857387475110)) (node (node (lf 3825410069) (lf 3178833) (lf 3825410069) (lf 3825410069)) (node (lf 1482805) (lf 128657491050586) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 139104127639757)) (node (node (lf 6375596055) (lf 3441021) (lf 6375596055) (lf 6375596055)) (lf 1116994424628740248) (lf 121510733373595) (lf 2072825)) (node (node (lf 56628540153895) (lf 13422362631) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672815) (lf 53332690051105) (lf 70926889590849))))) (node (node (node (node (node (lf 548883) (lf 17249067257) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 15033491552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 141302345490653)) (node (node (lf 1433735) (lf 3424553) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 125355600674856) (lf 7315234859) (lf 7315234859)) (lf 128106595147973) (lf 66527500755017)) (node (node (lf 101715631349897) (lf 3424597) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608782356) (lf 126458870415456) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 16980484301)) (node (node (lf 14966595743) (lf 3383707) (lf 14966595743) (lf 14966595743)) (lf 34638576115755) (lf 120960977551514) (lf 1876149))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 96718788228421268288176160) (lf 6913024067)) (node (node (lf 1543675923) (lf 3277107) (lf 1543675923) (lf 1543675923)) (node (lf 15906349229) (lf 138550545711156) (lf 15906349229) (lf 15906349229)) (lf 12175328519692063703115) (lf 16712016101)) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835849238) (lf 139653681234026) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107586627) (lf 16040943791)) (node (node (lf 87046201075363972919820304) (lf 11275378728) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466155389082) (lf 68725987057693) (lf 8523833403))) (node (node (node (lf 79791760533807327459983364) (lf 3244303) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168319113) (lf 15302008932) (lf 101716168319113) (lf 101716168319113)) (lf 6778560579) (lf 13134568224772871192612)) (node (node (lf 3557007381) (lf 3473723) (lf 3557007381) (lf 3557007381)) (node (lf 16040468655) (lf 123157785346106) (lf 16040468655) (lf 16040468655)) (lf 6241755205) (lf 61030076801067)) (node (node (lf 2214830101) (lf 3195245) (lf 2214830101) (lf 2214830101)) (lf 35737953558553) (lf 1622166) (lf 17248936169)) (node (node (lf 11476967587) (lf 15301910628) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 53332690034767) (lf 16980353213))) (node (node (node (lf 1286277) (lf 3391773) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 109961363914776) (lf 102816082665643) (lf 102816082665643)) (lf 56630151012419) (lf 13208364209916567142438)) (node (node (lf 100615985504407) (lf 3490115) (lf 100615985504407) (lf 100615985504407)) (node (lf 797232803100295312) (lf 119860189937736) (lf 797232803100295312) (lf 797232803100295312)) (lf 6376005711) (lf 59930565189677)) (node (node (lf 14832607389) (lf 3408249) (lf 14832607389) (lf 14832607389)) (lf 101717107974297) (lf 51133398278171) (lf 1071986469257216176)) (node (node (lf 99517413531813) (lf 10201653272) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 140202833862815) (lf 140754602934462)))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 15436144742) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833775) (lf 141302345474257)) (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 138549740404776) (lf 4094009381) (lf 4094009381)) (lf 1044949476249747652) (lf 66527500738601)) (node (node (lf 828746454143238280) (lf 3391835) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103916265447589) (lf 139653010145376) (lf 103916265447589) (lf 103916265447589)) (lf 12396576851988690042896) (lf 69826438324327)) (node (node (lf 12819095703) (lf 3506559) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550600218) (lf 53332555817037) (lf 1693423836756508728))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 89462576903014139050622984) (lf 12215001142) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4765294659) (lf 1876069)) (node (node (lf 3422773267) (lf 3473717) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 109963377180726) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 128108474212521)) (node (node (lf 120409073885339) (lf 3539301) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 679957) (lf 17114718415)) (node (node (lf 725166411895472272) (lf 12214902838) (lf 725166411895472272) (lf 725166411895472272)) (lf 68723839311931) (lf 139103322218715) (lf 2072701))) (node (node (node (lf 7379382255801213173892) (lf 3490067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034123428) (lf 15704662122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926681079912863791333380) (lf 128108474179749)) (node (node (lf 99516339626131) (lf 3162431) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 13758980293) (lf 109412288176132714901618730)) (node (node (lf 6241361941) (lf 3285391) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 991329) (lf 17248919785)) (node (node (lf 29139809902627) (lf 15704563818) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 69825498701855) (lf 69826438225983))) (node (node (node (lf 1679533) (lf 3211553) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 126454038577176) (lf 129205167038635) (lf 129205167038635)) (lf 127007083520195) (lf 128108608413863)) (node (node (lf 12282159251) (lf 3227975) (lf 12282159251) (lf 12282159251)) (node (lf 3557187603) (lf 128656283091016) (lf 3557187603) (lf 3557187603)) (lf 7449731147) (lf 68726792429613)) (node (node (lf 2214846487) (lf 3506553) (lf 2214846487) (lf 2214846487)) (lf 136901614297241) (lf 104576584825608357357961290) (lf 1007715)) (node (node (lf 8412526037914533249156) (lf 12080701492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356211743) (lf 140202699612367) (lf 70927023841401)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 16644104312) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196298398) (lf 9445746397716005126304)) (node (node (lf 270353) (lf 3326251) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 12080119860) (lf 11611234469) (lf 11611234469)) (lf 1044949476249731208) (lf 128108608659657)) (node (node (lf 32437673631771) (lf 3277151) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709085556937) (lf 69826438324271)) (node (node (lf 1318945) (lf 1089543) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 8389369947) (lf 141303956185273))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 89464347826477860678565896) (lf 1187904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644392003) (lf 59930162520101)) (node (node (lf 10403111059) (lf 3408183) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 126456051843126) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 136904835670185)) (node (node (lf 120409073868947) (lf 3457383) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 761925) (lf 131407411994799)) (node (node (lf 2617548835) (lf 1089600) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 139103322218701) (lf 14020102025499227422780))) (node (node (node (lf 630801) (lf 3211543) (lf 630801) (lf 630801)) (node (lf 8560118009301034107016) (lf 16912621692) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 918844288368394372) (lf 61029942616163)) (node (node (lf 810733705035423876) (lf 3375425) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1450033) (lf 14630469696) (lf 1450033) (lf 1450033)) (lf 14832771277) (lf 130857723322570)) (node (node (lf 10537361557) (lf 3359091) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 991257) (lf 17248919729)) (node (node (lf 55528357437477) (lf 16912523388) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 15101321435) (lf 14093889002892771967038))) (node (node (node (lf 647185) (lf 3195173) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 139648178307096) (lf 129205167022243) (lf 129205167022243)) (lf 13893165251) (lf 1071984270166769830)) (node (node (lf 1677910037) (lf 3195211) (lf 1677910037) (lf 1677910037)) (node (lf 3959840803) (lf 123159932829786) (lf 3959840803) (lf 3959840803)) (lf 14027448523) (lf 16980484331)) (node (node (lf 4228112411) (lf 3375485) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 104576584825607806998102042) (lf 811059)) (node (node (lf 30239321546787) (lf 12483354682) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 9371954918371161129118) (lf 70927023808577)))) (node (node (node (node (lf 873787397950718084) (lf 3260675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 17046757502) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738221944865) (lf 7181475939)) (node (node (lf 1319057) (lf 3309873) (lf 1319057) (lf 1319057)) (node (lf 12685025453) (lf 125356405981236) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 15638257833)) (node (node (lf 50031738707987) (lf 3408225) (lf 50031738707987) (lf 50031738707987)) (node (lf 93694038668630720082395158) (lf 138553901154406) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8265082710607389065360) (lf 13503584176538449985582)) (node (node (lf 53330676293661) (lf 1187973) (lf 53330676293661) (lf 53330676293661)) (lf 104466222637226) (lf 6510321741) (lf 8389615707))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 128104984289447) (lf 14630920282) (lf 128104984289447) (lf 128104984289447)) (lf 13624729795) (lf 59930162274341)) (node (node (lf 3556941843) (lf 3178809) (lf 3556941843) (lf 3556941843)) (node (lf 7449600047) (lf 139650191573046) (lf 7449600047) (lf 7449600047)) (lf 1053962173398221003) (lf 61030211084363)) (node (node (lf 2214830107) (lf 3441003) (lf 2214830107) (lf 2214830107)) (lf 31339772813353) (lf 1531274456344330260) (lf 140203773452463)) (node (node (lf 3422871587) (lf 14630821978) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 1135030266232520860) (lf 17249050845))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 98966247473176) (lf 58827831894059) (lf 58827831894059)) (lf 1026932878649892996) (lf 61029808136231)) (node (node (lf 10256524826167014998022) (lf 3522881) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11215908654132681342992) (lf 15704342592) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15906611405) (lf 130857655943338)) (node (node (lf 12684894365) (lf 3506547) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 8120770585) (lf 15638077617)) (node (node (lf 88255274378863047984037892) (lf 1187847) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1135011022429913244) (lf 15101321423) (lf 141304358756543))) (node (node (node (lf 1302673) (lf 3211559) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 11274813480) (lf 1417261) (lf 1417261)) (lf 8486430125394151096454) (lf 1908841)) (node (node (lf 84626873552489231146975240) (lf 3211601) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638579221) (lf 136354072559706) (lf 31339638579221) (lf 31339638579221)) (lf 13893198023) (lf 139104127639725)) (node (node (lf 6375858207) (lf 3473789) (lf 6375858207) (lf 6375858207)) (lf 1116994424628641944) (lf 122610245001371) (lf 2040037)) (node (node (lf 30239724199971) (lf 13422878792) (lf 30239724199971) (lf 30239724199971)) (lf 69823216672799) (lf 8657838175) (lf 70926889394241))))) (node (node (node (node (node (lf 548899) (lf 141304358969569) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 15301640199) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 141302345490641)) (node (node (lf 1695879) (lf 3457321) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 126455112319016) (lf 3288703013) (lf 3288703013)) (lf 128107132035271) (lf 66527500754985)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 128657893703776) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 16980484269)) (node (node (lf 10671579287) (lf 3408255) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 122060489179290) (lf 138555109966004))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 31338833174565) (lf 12080021521) (lf 31338833174565) (lf 31338833174565)) (lf 96718788228421268019740704) (lf 6913024035)) (node (node (lf 1812111379) (lf 3375413) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 139650057355316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 15638241481)) (node (node (lf 120407194837147) (lf 3424613) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579116744491030) (lf 138555109113976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107586579) (lf 17114718439)) (node (node (lf 123705863954589) (lf 12080021509) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 8389369933) (lf 8255266907))) (node (node (node (lf 79791760605864921497911300) (lf 3260687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 15435874321) (lf 128105521160357) (lf 128105521160357)) (lf 55530505183301) (lf 13134568226422339960868)) (node (node (lf 83417800140907063963435012) (lf 3522875) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 7315497029) (lf 109412288176133265261609034)) (node (node (lf 4093911069) (lf 3309933) (lf 4093911069) (lf 4093911069)) (lf 66524816023607) (lf 14899789974) (lf 16040927441)) (node (node (lf 11476983971) (lf 15435874309) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 69825498701915) (lf 139104127525053))) (node (node (node (lf 1417349) (lf 3490077) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 119856968712216) (lf 129204361732267) (lf 129204361732267)) (lf 12027628456416746422278) (lf 13208364209366475784230)) (node (node (lf 10671562903) (lf 3178821) (lf 10671562903) (lf 10671562903)) (node (lf 3691421747) (lf 123158724870216) (lf 3691421747) (lf 3691421747)) (lf 7449747535) (lf 68726792478797)) (node (node (lf 8117414157133615939732) (lf 3424633) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297269) (lf 52232909905995) (lf 1153052362329948336)) (node (node (lf 125905692598437) (lf 11274616839) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 14967070927) (lf 1153061708313116862)))) (node (node (node (node (lf 1597573) (lf 17249018081) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 15704342535) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833759) (lf 1153045214564942032)) (node (node (lf 927837191354318982) (lf 3244331) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 139649252048936) (lf 7315234853) (lf 7315234853)) (lf 936859236700815496) (lf 57731139051561)) (node (node (lf 828750302635278472) (lf 3440987) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685090997) (lf 126459138850916) (lf 12685090997) (lf 12685090997)) (lf 12396644407632502292496) (lf 61030076833871)) (node (node (lf 14966579351) (lf 3539327) (lf 14966579351) (lf 14966579351)) (lf 94905178115550791936065562) (lf 68725987057755) (lf 17249018089))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678582308) (lf 12482723857) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 59930430972003)) (node (node (lf 5570256915) (lf 3506485) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 119858981978166) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 16712016073)) (node (node (lf 102815008776339) (lf 3359079) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168998) (lf 6241804357) (lf 17114718383)) (node (node (lf 1008894837821505680) (lf 12482723845) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 33539064504365) (lf 123709890977949) (lf 68726792364093))) (node (node (node (lf 7379454313395251101828) (lf 3178773) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560081976655523119240) (lf 16643981329) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 112713432342723) (lf 15906676933)) (node (node (lf 99516339658901) (lf 3277119) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 14832738507) (lf 131407546245323)) (node (node (lf 6241624093) (lf 3309935) (lf 6241624093) (lf 6241624093)) (lf 35737953542169) (lf 794649) (lf 15906709713)) (node (node (lf 55528088969251) (lf 16643981317) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021045) (lf 69825364451407) (lf 14093889002893577404510))) (node (node (node (lf 918828892453732484) (lf 3277089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 128653061865496) (lf 102816082649251) (lf 102816082649251)) (lf 13893181639) (lf 131407143297191)) (node (node (lf 12282224791) (lf 3342663) (lf 12282224791) (lf 12282224791)) (node (lf 3959873587) (lf 136352864600136) (lf 3959873587) (lf 3959873587)) (lf 6375989319) (lf 13429720636300764741676)) (node (node (lf 4228128799) (lf 3539321) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 104576584825608357357961242) (lf 1007699)) (node (node (lf 8412526040113556504708) (lf 12214255623) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956087) (lf 140202699612319) (lf 70927023841377)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 16912449543) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196232862) (lf 1153045214564843680)) (node (node (lf 401425) (lf 3178801) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 109963242962996) (lf 12684992683) (lf 12684992683)) (lf 1663051) (lf 128108608659625)) (node (node (lf 32437539397651) (lf 3318163) (lf 32437539397651) (lf 32437539397651)) (node (lf 1499191) (lf 139653278580836) (lf 1499191) (lf 1499191)) (lf 14027432137) (lf 69826438291535)) (node (node (lf 35736342749209) (lf 1106053) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 6241869853) (lf 140754200363192))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 13422362641) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 55531981545509)) (node (node (lf 84672462880915) (lf 3424567) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 9150634525732254580904)) (node (node (lf 837756402579759250) (lf 3539303) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 761877) (lf 140203773485263)) (node (node (lf 2885984291) (lf 13422362629) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 139103322218653) (lf 14020088513050138345532))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 1400875) (lf 17046683665) (lf 1400875) (lf 1400875)) (lf 8412634141899923931268) (lf 57731273482279)) (node (node (lf 1237015) (lf 3408193) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 15033172032) (lf 35737416622121) (lf 35737416622121)) (lf 15906513101) (lf 130857723322538)) (node (node (lf 12684861595) (lf 3391859) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 8120967241) (lf 15906513073)) (node (node (lf 55528894308389) (lf 17046683653) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 123710025195727) (lf 14093884496544365527102))) (node (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 98967321215016) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007486173379) (lf 127558852591782)) (node (node (lf 2214797335) (lf 3244363) (lf 2214797335) (lf 2214797335)) (node (lf 3959840787) (lf 125358956118106) (lf 3959840787) (lf 3959840787)) (lf 14027448519) (lf 15906726093)) (node (node (lf 6375596059) (lf 3391869) (lf 6375596059) (lf 6375596059)) (lf 833265998702641304) (lf 122610379350219) (lf 679987)) (node (node (lf 56627600613411) (lf 524295) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 1843297) (lf 70927023611969)))) (node (node (node (node (lf 1089541) (lf 3293443) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 10200743953) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 96716463925156082222497824) (lf 6778806339)) (node (node (lf 1450129) (lf 3162419) (lf 1450129) (lf 1450129)) (node (lf 15906250925) (lf 126455917625396) (lf 15906250925) (lf 15906250925)) (lf 58829979607107) (lf 136904835915977)) (node (node (lf 10404224882845128286226) (lf 3490145) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 139653412798566) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 745555) (lf 16040943847)) (node (node (lf 53330676293657) (lf 10200743941) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637210) (lf 8389402717) (lf 8389615675))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 15033171985) (lf 128105521160359) (lf 128105521160359)) (lf 111063963566275) (lf 13134568226422340206660)) (node (node (lf 29139004497941) (lf 3359035) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 12482773050) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 61030211084331)) (node (node (lf 1946378261) (lf 3457387) (lf 1946378261) (lf 1946378261)) (lf 31339772813337) (lf 14966907031) (lf 9372022478413690945710)) (node (node (lf 3422904355) (lf 15033171973) (lf 3422904355) (lf 3422904355)) (lf 68723839311917) (lf 1135028616763637916) (lf 17249050813))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 100065759117336) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 13208364209916567371846)) (node (node (lf 87421443301523) (lf 3547567) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 16643981376) (lf 11879702701) (lf 11879702701)) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 14832378013) (lf 3539315) (lf 14832378013) (lf 14832378013)) (lf 66524279021593) (lf 1549304248956157976) (lf 17248690353)) (node (node (lf 95119098552483) (lf 1105937) (lf 95119098552483) (lf 95119098552483)) (lf 1135011022429847708) (lf 17114603743) (lf 140203773386943))) (node (node (node (lf 1433745) (lf 3227943) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 109962437656616) (lf 3288703019) (lf 3288703019)) (lf 1646665) (lf 66527500755045)) (node (node (lf 101715631349911) (lf 3342673) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661834773) (lf 138553095848026) (lf 33538661834773) (lf 33538661834773)) (lf 14966972619) (lf 16980484325)) (node (node (lf 10805829787) (lf 3506557) (lf 10805829787) (lf 10805829787)) (lf 1116994424494424216) (lf 122060556427466) (lf 2039989)) (node (node (lf 56628540137507) (lf 14630469639) (lf 56628540137507) (lf 56628540137507)) (lf 96111964126363120197550110) (lf 6510338081) (lf 70926620958785))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17249067233) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 96218610196643) (lf 15301927012) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866543) (lf 123710025113761)) (node (node (lf 1433759) (lf 3522857) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 128654135607336) (lf 4094042157) (lf 4094042157)) (lf 114912455614601) (lf 57731273269289)) (node (node (lf 720660063086346376) (lf 3227993) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464594523139899412) (lf 136354475212896) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 12819095707) (lf 3441023) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665770) (lf 1810525) (lf 2039929))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 57727649128487) (lf 12080783412) (lf 57727649128487) (lf 57727649128487)) (lf 96718788228420168508112928) (lf 7181459523)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 102266795671606) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 15638241449)) (node (node (lf 102814874558611) (lf 3457381) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091751) (lf 139654620758136) (lf 105015777091751) (lf 105015777091751)) (lf 761939) (lf 16040911055)) (node (node (lf 123705863954585) (lf 12080685108) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 8389369885) (lf 8255266875))) (node (node (node (lf 110512261243017) (lf 3293455) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 15436226662) (lf 128105521225897) (lf 128105521225897)) (lf 6778593349) (lf 15906709733)) (node (node (lf 86321931657363) (lf 3178813) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 126456320278586) (lf 12819226795) (lf 12819226795)) (lf 7315628109) (lf 109412288176133265261609002)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (lf 66524279136297) (lf 14899789974) (lf 16040927409)) (node (node (lf 93469629776035) (lf 15436128358) (lf 93469629776035) (lf 93469629776035)) (lf 95509714830349899919622172) (lf 53332690034719) (lf 1153060608667254972))) (node (node (node (lf 1417373) (lf 3522845) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 123155503644696) (lf 102815948431523) (lf 102815948431523)) (lf 12027736546106405347334) (lf 131407277777095)) (node (node (lf 12282175639) (lf 3195205) (lf 12282175639) (lf 12282175639)) (node (lf 3959857203) (lf 125357748158536) (lf 3959857203) (lf 3959857203)) (lf 5302214727) (lf 68726792478765)) (node (node (lf 1302559) (lf 3449251) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 52232909905947) (lf 1153052362061512880)) (node (node (lf 6641602578041397330052) (lf 11275395112) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823350956091) (lf 17114587355) (lf 140203706269886)))) (node (node (node (node (lf 1204359) (lf 1157564759124410592) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 15704580202) (lf 127005338443943) (lf 127005338443943)) (lf 860289795624386718) (lf 1013431976714698912)) (node (node (lf 1187857) (lf 3260715) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 100067638165556) (lf 7315365933) (lf 7315365933)) (lf 1044945627757707400) (lf 66527500509225)) (node (node (lf 828750302635262088) (lf 3490139) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622757) (lf 128658162139236) (lf 12416622757) (lf 12416622757)) (lf 14027448521) (lf 61030076833839)) (node (node (lf 14966841503) (lf 57349) (lf 14966841503) (lf 14966841503)) (lf 94905178124557991190806554) (lf 53332555816989) (lf 17249018041))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 89464347826474012186542088) (lf 12483436602) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 57731139264549)) (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 123157516910646) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 16712016041)) (node (node (lf 120407194820755) (lf 3408231) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 6241804309) (lf 140203773485287)) (node (node (lf 1008894837821472912) (lf 12483338298) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 33539064504349) (lf 139103053766861) (lf 14020102025499227553884))) (node (node (node (lf 237585) (lf 3227925) (lf 237585) (lf 237585)) (node (lf 8560118005452542083208) (lf 16644186232) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571876035) (lf 1062977070777794724)) (node (node (lf 702645114753925252) (lf 3309887) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 15906480331) (lf 130307900137643)) (node (node (lf 85837127663781805736280084) (lf 3342703) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023605) (lf 991305) (lf 15906709681)) (node (node (lf 55528894275619) (lf 16644087928) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 69825364451359) (lf 14093889002893577404478))) (node (node (node (lf 253969) (lf 3522851) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 136349643374616) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 130857454854342)) (node (node (lf 6715326495144419672198) (lf 3424585) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405347) (lf 138551887888456) (lf 3691405347) (lf 3691405347)) (lf 7449731143) (lf 13429788191944845393964)) (node (node (lf 6375612447) (lf 3187075) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 104576584825608357357895706) (lf 1007667)) (node (node (lf 8412526040113757855876) (lf 12214919222) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823350956079) (lf 17114587343) (lf 70927023841345)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 16912539772) (lf 127005875298467) (lf 127005875298467)) (lf 1144019320927797406) (lf 1153045214430625952)) (node (node (lf 663569) (lf 3211569) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 119858847760436) (lf 15906218155) (lf 15906218155)) (lf 58829979623499) (lf 16712016103)) (node (node (lf 50031738724379) (lf 3342687) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 128658296356966) (lf 34638307680295) (lf 34638307680295)) (lf 15101206733) (lf 69826438291503)) (node (node (lf 53330676293663) (lf 1187845) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 68725718605901) (lf 8523849851))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 101716705222823) (lf 13422960712) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 59930430971973)) (node (node (lf 1220629) (lf 3473719) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 136351656640566) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 1925227)) (node (node (lf 981871590655615122) (lf 3359083) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 565269) (lf 140203773485231)) (node (node (lf 6644080675) (lf 13422862408) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 1135030266232520908) (lf 14020102025498287898684))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 17046839422) (lf 58827831877675) (lf 58827831877675)) (lf 1026930679425286276) (lf 61029942616103)) (node (node (lf 30238247673875) (lf 3440961) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737416605737) (lf 15301640256) (lf 35737416605737) (lf 35737416605737)) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 14832345243) (lf 3424627) (lf 14832345243) (lf 14832345243)) (lf 35737953443865) (lf 6510157849) (lf 17248886993)) (node (node (lf 55528894341157) (lf 17046741118) (lf 55528894341157) (lf 55528894341157)) (lf 851282596235411612) (lf 140202833862875) (lf 141304358887647))) (node (node (node (lf 647215) (lf 3309861) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 100066832859176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15503777987) (lf 1071984270166769830)) (node (node (lf 2214797333) (lf 3342667) (lf 2214797333) (lf 2214797333)) (node (lf 92484965266054652776169490) (lf 126458467762266) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14966989007) (lf 15906726061)) (node (node (lf 4228112407) (lf 3416479) (lf 4228112407) (lf 4228112407)) (lf 1116994424628740264) (lf 122610379350171) (lf 1666398938913718322)) (node (node (lf 56628003282983) (lf 1105984) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 6510338141) (lf 70926889590881)))) (node (node (node (node (lf 73733) (lf 3326211) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 10201735192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96718788228421268288241712) (lf 6778806307)) (node (node (lf 1712273) (lf 3195187) (lf 1712273) (lf 1712273)) (node (lf 12684992677) (lf 128654940913716) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 136904835915945)) (node (node (lf 10404368998033204142098) (lf 3514795) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 136355146301546) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 680003) (lf 17114718443)) (node (node (lf 87045020344130017658339344) (lf 10201636888) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844155546) (lf 6510321693) (lf 8523833451))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 15033573472) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 13134568226422340206628)) (node (node (lf 1946361877) (lf 3391803) (lf 1946361877) (lf 1946361877)) (node (lf 11879702695) (lf 109963645616186) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 59930565173291)) (node (node (lf 4093878299) (lf 3539307) (lf 4093878299) (lf 4093878299)) (lf 66524279136309) (lf 1818822) (lf 17248936173)) (node (node (lf 6644129827) (lf 15033475168) (lf 6644129827) (lf 6644129827)) (lf 68723839311901) (lf 1135030266232406172) (lf 16980484317))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 102264782405656) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56629748359235) (lf 13208364209916567371814)) (node (node (lf 100615582834835) (lf 3391811) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702697) (lf 16912449600) (lf 11879702697) (lf 11879702697)) (lf 1695823) (lf 68726792478821)) (node (node (lf 12684861589) (lf 3252619) (lf 12684861589) (lf 12684861589)) (lf 94300641436780481776779288) (lf 1794139) (lf 1153052362330144976)) (node (node (lf 99517145063587) (lf 1187975) (lf 99517145063587) (lf 99517145063587)) (lf 1135011022027194524) (lf 15101321375) (lf 140754603065566))) (node (node (node (lf 1695889) (lf 3375401) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 119858042454056) (lf 3020251173) (lf 3020251173)) (lf 99135754491495030974873608) (lf 57731273498697)) (node (node (lf 101715094462601) (lf 3375445) (lf 101715094462601) (lf 101715094462601)) (node (lf 29140480991253) (lf 139652607492186) (lf 29140480991253) (lf 29140480991253)) (lf 16040714443) (lf 15906676941)) (node (node (lf 10805829783) (lf 3539325) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 999920078253801626) (lf 2072805)) (node (node (lf 56628540203047) (lf 14630838362) (lf 56628540203047) (lf 56628540203047)) (lf 96114251522628260181950494) (lf 106390194929471084095471648) (lf 17249067261))))))
set_option maxRecDepth 524288 in
private def p2457700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfb43e74c3f83e219c261ec7af18772f344b94c398e3e2e4a61bc3bb178d30d61f687d0986724b44904c318cf61a5c35188cd938a2f144e044e580f20ff4422894b1199138e27184e4985f11c42484c2d905225b2424c07910422122615c3b1071130a60998584984f1c543e64c2588ba151a611c13307451bfe37f806c910f20a4443488392ce220a610cbcd1241307e60d87b2978b00940118bc4983b1c0c3b446fb8e061bea60dcb3d1151306630c865c982f18643304c15842219c2609c405073930464918880981f17bc606c7390fbd302e238866e92331f345e6891898130b2c0464c078b9a1c443ea48c7914e2352272c4e50f990f1e46383c6914f25dc4534c058ba61502491c977124521fe5a7887e980711c42a24c018e1619925ffc8b11306234a411c82312c92ff65cf86571759216e4b7885a97f725944b388d697f3063c20b4bf78fa213c43e7484180f2047c420885d92e221725facbcf0fa12fce1e6839c97e314443b24bef8bc22e3a442c3ab0f652096412888497db1ddc452898312a52fae2f28be9896616125f3c7250fc12f9623b854697c71ecc5f0c96317bf25dc4ba4bdd979a22925edc5df0a812f665a788a497af146430a4bd58bba15025e1cbc311092f4e1d3838697a312d42c24905905222ba413c827120924064bb89009157249c4554bcf92c22f364c18980979724b44b04bc98bce151a5e3c58d0f652f1630c8640978725444b4487d92be21f25e0c387117b20ac45e4bbf85ce2ef6011802106092eee2388542977311742a14bb78bbe18525dac4710ce923ae4af88ea976718843bb4b899712229a5d8c861111f252c4474baf85ce0ec41804bad8fd61e2a496c98312592eae22386409753186431f4ba78f4a14743bb4ba58552097a5cbc503172d2e8e13986da97431c7436d4b9f8fd61f3a5cec61b0dbe1b125cdc9731733260c49b4b97859e02325c9c8030fbd2dee1dd87ef0f612d6e30d86ca96872d6c58287990f3e2c245858b43170e2d6c58287a515e61e7c5858a03147e2dec2038b430f322e0c5844b4396b62c143cf8b0b1686280c51f87a515e61cb45bd4b4396862d6c582879f16161e945798a3f14062e5c5c984ff0af92e5e5ad8b050f3e2c2c3cc8b9116112e56131839e97271024203808c97231ffc3f14b4396b62c143cc8b090f4a2bcc2d78a3f137e16c403683cf14062e441cd839d04c604c45a1808c97232d6c58287a515e628fc3cf8b0b14061024203808d16f61e64584879f16162e3e3ff8b8d8e561f7a5c5c923171325dc4b14b8594ce030454c4b7f916e24ce4a8893296c307f40ff8b419682001a5adcb5b170a2c2a5afc4090be21f9a5adcb7f16122d7c5ad827104e609ac51f8a03137e1e845b08af3096a12cc256801b011a01b409985b117012e165bf8b0916b62d7c3688271147e280c5c28409011a13f45c3c7ff0fbd2e165ad8b5f16fe2c243688b838ffe1f825bfcb5f16b609c4139826b147e280c4df87970f362c2c57984b5096612b400d808d00da2dfc099840902c60e725c0c39d031e16025bfcb5f16b609c41398a3f140626fc3cb879b16162bcc25a8b7b00362dbe0998580924f20944934b6983f20c725afcb5b04e209ac51f8a03137e2da45af8b0b0f2e1e845848af3026204ac04686f900da1b4c2d785050af92d7e5b48b5b04e209ac51f8a03137e2dbc584879b15e604c40958b7b16be01b45bec57d16f3136c3694b6f96d22d6c1cb8b7696d32dbc51f8a0316d2161457987a10f362c2c584839d08122d7c3ef87b90da52da65b78b5b04e209ac5b48af30f421e6c5858b0916f21bcc3694b798fba0e725b4ca3f140626fc2c18b7b16161e5c5848b690b6201b25b7cb5b04e228fc501839516de2c2c5bc8b090f362bcc2c28b7b8bda17ac0464b7996de2c2c5ad839116ef1ffc5bac71f0fc12dce40a800696ab001c0eb8b5496df2d6c1ca826b147e26fc3cb87a116122bcc1e8806d16d316bc2c14b678b5e01b25adcb5b0742280c51f8b6716162dbc5af86db0daa2d6c4df8b6916121e6c57984b3011a2dc620383a296df2d9c5858b5b08120e8a5b4c3d10df12d9e5ad8a3f137e1e5c5848b6707422d863cb8b0907a22d825b3c6d90df20f441d04b5b947e280c4df8b6702aa2d6c0988b6516be2c2c3cb8b6116121be436c4b658daa1b6c15184cf00d92d6e5b38155147e26fc5798b650f362d6a5b3ca3f140626fc5b7813102560e6c5b386d50db61be42598b09011a1e5c5b44b6f95e61e6c584839b16ce2db637986d496d70b2c0e34b69880e2c2a5b3c187147e280c4df82cf011a1cd427f8b0b0db21e5c3d08b0915e604ac37c4b6595e61e845858b638e3e1b525b0ca3f137e1e5c3d08b0915e60f3c256806c96bf1cdc39a808c96bb210441ac05b102e20d25adc6f916112046408800696b312d436c4b57800e2d5602d881112de20ca5a9c31d16a325845a7c98311611bee382806c8df31bec37c806c969b12cc5a5c5eb0af92d261f987ce968f0eec3d84b4588e214fa5a1c79f0f4a2c2c57985eb168613fc2c2857d072e1eec3f14b438fbe1f9c3dd83970b012d0603c881512e2210259fc84100f12cf64118978967710e43694b3986ce043259bc0e70a852cd6108867496670d3c5544b3195522cbe1ac8a76965b2cac554834f151d2cae19f83451525) (q (ReplayFast.packedGroup 6 0x197a6b8c70b0f9935be139839a9adb170429f4d6b88d214fa6b4c5e70fcd359e0a8839c9acb1abc3ca4d638d661e526b0c6f11abf1bcc3c24d5d896210f26adc3a3073605545b246ff8e021bfa6acc211065924c64b389310cbd355e17683f3071135565a487cf1aa70f9c5544d51842e0cd2209c18b031e1502208c413010e10426a7cb89060135362d985b500d90f5e034806b07ad352e0c784149a9319f43c58bcb0cc1351e56483ab15b5351626a851a9a871fec67e4d41868234fe17683e3063934f64aa87769a77062c2a04c09807a302269cc72d080e1f8269bc2df0e5a1d9a69acad51a6715245684d3185ce0b945534ba7888e2e9c31e892712b134be20685f10fc5349e0ea8d27196d34b630c861b162d34a6608822e907f25bc41f4d2791560c02690c439097130ce32e8c330c79346e17383009a07101419a4b7f96fe0c7267fc7990dbe1eba5fec7970f5d260604f809b0c29249638e866e9207259c48148b592ce2492188c311149e1de445a49659a522622477c3ed11730b9467e83391a4d22d61888a4f0f8a340c69045b992ce23ba188c5b906221f142a080e719710c463e283110a7e11c42a78a36862328ac67f8a5706220fb451948b18c421c2c6664311862203543e285408623291c5158cff14ae294c3cb87c500fa01ec2c38a33082e0d142a088b50fd628ac1a28d2d145e1e5c04f809d0f5e1ecc67e86dd074a289c68d8311064622c445c898311ba25844c68bad173e19ec6594311948e027404d809903e207e4511836d04920c4408748b592f225cc4b38983116a25944c08bfd064534b644282ed1a4f25e4662831e8b73349c2dc4d2b91ba22e2694c9330cb933fe2dc8cff1a4f16ac692c54b147d348e22e80d50a8d33fe69087c5013e026c67f4d2180ba01842df4ca7802e02cc6534d1f8f3e1f3a4bac97712e934763b787ce9a3701ec4ef80ef01660e722dcc7c5013e026c02e80610b7233e42de4d198ffe345e39287de9a2b2f3c3e64d1399f61f42688c65d1a1f117429f4d0d813e0274384870b0eca1bcc5254ced99da150265ac67b0d5e32d2685ccc30f993426344867d146e30bc5234d07841619c2682cbe10f15340e04f809b101a1852680c3e1065933fe403861492eb25d43d74cfd87761eca66bc3e107ce335a67dcbcf0f1532d665a865e99f3202c30a4cf794460db45134cf587ce1f3a679c61b0c7d210e4218078923b247c48e4cf1802e04cc6534cef97361b1a676c0d5063d33ae1d287b299d31e741d887b2910b1e744424b738c322dca673c7b303aa33964bf89050601338e61d87b299c31ebc66fcc3b0f99246e5ef891a99bb026c04c80e706d604325dcc0d51771336e1728300996311746584ccb8e121f8265fc09b01320cdc1a2835b197e28aa65bc1d517511f16030805d0f8a17742f385b88f8b32dc3e28ccb147d33660ea864099af0e745174cd5813e027440486970ecd332e2a58cca99a71b7431e4cd188e21a742484ccf81820c12666c1f90cbd1f1665b87c519971de45274cc9863a331e4c38cc592ce22d2661c9871983259c4984cbb83aa0c044558baa8f8b295c65d8a270f8a28ca415c8a512420c1429b86408f8b174c51d87a10a3a180c65b85c10b0e027c04e87f3069e33044158909130215b43e687d102221c241f083e7145e0e743e287649977174c51d858714ae1e8428e8cbb1456330c3f98a329987330c2e08cc11056260461a8a329983330465c4cc3868a28ca660c96111fe027c04d80990f1619ec2a78a370922124c29e843f020e02dc29d4cbb8136026465d8553197f287c65ec0e7021932ee1b18cb98aa6287a067c05d1336039c07580ce996f018402e85bf0ba616f265ac1f9144532ce384876299631c2432e4caf86d20cc2656cb8b0c7d32ae10b86789953085c33a4ca789721612652c98d11b71084414c82911b5328e385865c99430bb418f4c9f8f6a2cf659e8924993b1c2c32f4c958f32325264dc223083d1116222863c99330f8c18f4c958ff2325264bc799192b1b7c3d84b7383f219825aec61b0dc2112431e481592e2205240bc81708862dca449cb5d00f12086449849f104223da649c2e5063d324636586c70982127a620c79f0e163102647c3a7084132360f8865e99170d3c17383a7060132261cd8a2e906720cc02d4c878cf61a6434d8a37144607545d548138d12111c31e481190262042634c09d18d132161dd87f90f65320e0608302990301e438c8847122a253263fc25704ba15b42b581170236127424b8b5698fb22ac31f48f192de23c21edc439099611621ecc3db00ce0f6263dc6190c362c6438e8b1e98f31e5c3d98973105626045a44c778e5208543384c7588f23122639c4db00da16d43834c7189ae114a637c01908ee19bc33a8729043531b626b845898d71ca43b34c6980be018404f87070ed1319e578868d162931966328ae90d1a2a12632c67f0d0229f2631c5c515f52d9e2c2857d0a8e02cc2d88134926f16c45b345658f6a25cc415893712a61b142b2877698c311bc3374c5f8a32185a62ec6990ce130b60f8822e915f22bc616878a98b714642484c598a32183262bc7a1186931563b482c30ebd314e236854298a3081c1274c4f84120cc2626c5db189711b42a24c498e4e19ba623c69b0ce131160f8831c9887272436f89c09883) (ReplayFast.packedGroup 6 0x37d61fb83f5112537ce1768dde9be3046c5ab4def929a1c6251dca3b0026003c008890e9bdb22944dd4deb9a560c726f4c2e711c1379e09d811c9bcb1e8c3d48afe9bc721544214de1940e377e470898497bb0f9c4dd8bdd0fa1377642e8b3e9bb7376c1ac834f14e9376e53d8353152537666ec834706a62a3a6ecca75067e29da4ddc3a71375375e3d187a115813756176831c9ba72c1c2c68afa9ba317bc2f880129b9f13dc28084909b9b0f8c1d5841e9b9709cc6ad4dc99b9229dc1ae8a5c9b930d241a38a589b8f2ad436f8ab09b8b2a042aa8a7c9b87062409b4dc1962a1a2c5464dbf85920b340e34dbd842a19e26ddcab71596281c5934db984e6366436a4db79b321b4a6dac08b09fa1b6c14b82749b671a643374db18f3a1e645644daf807e00ec2a14d7d833a17fa69ec79b0f322be264ec6211939283e69e8a0e9aa70f9c1f98aa89a7b1f445038d529437286c693cb230dbe2c525b9c1890269286e5918a0b1629285e6968a138dbe18f2507cabd186a2a9a505c61b0c79281e1f987d094072c545468b1d16e62aea4ffc7430e961b4a4fdc79d0f2e2b3a4fbc9f713f615542ad8a6693f72b942ac8a6293ef2c1c537855715d9013604c804c93e72c042ac8a6893df2c042c68af493d703ac19749e78f361e7456049e385221b524efc0690269277601f803d0cf126be0e189ae93a7296c1b58a8e939707545d749bb85ce0d2c0ea8300936f0f8c1a0841e852f1b4c14b86da935f0a4c0f3499597fe107a4c8c1d31751260e3408d26803726cc00d4971935625c24b7c9d312dd259e4df896692bf273c4af495d93ae25724adc9cb12b525664db895892af269c4ab4953933e254a4a5c9c71295250e4e18942923f268c48f4915935e2452487c9bb121d02364cd808c9217266c48549099332242201cc027007100be4c9802e91a300744684977805635f2026c0270099012601380488097009c02540438122010a020c091008101160488044808700c4021404180620102022c031008902364ca808c8027004c046401180220232007c00f0119006e4fb801a92e327bc00d496f942e006a4b3ca030035257e509801a92bb286c00d495b941e006a4acc9fb0035255e4f5801a92a7278c00d494b9416006a4a1ca070035247e4f3801a922b27cc00d490f93fe006a485c9df003524264ee801a8107020c00d40818102006a01fc03f003500f601e801a807300e400d402f805e006a468c99100350216042801a807700ec00d405b91a2016a003c8d1000d01e648a8078903b245440e4839929620e240fc94b103d206e4a5881a9133252c44c484792be211a40cc95f1031241e4af890690eb257c43a485592be2152427c95f109d20c64af883090c725c443148f392e2250a471c97111e5222e4b8888a90e725c4439484b92de212a465c96f119522264b7888890f325bc43c485192de214244fc967113d219e4b3886691c325dc69e443592ee10d20a7c977029d237e4bb890a917f25dc45f489d9306227246ec9831211070646e81c0908b237442248c591ba2312432c91f10c920f648f883c815f247c05748a3923e243a3bbc95d0eed22864ad8776913f255c3bb489d92a61dda437c9590eed10d646f843490cf238421a486591c610d217bc8a305ed218e44f82f69097227417b484791420bda0e0c86f0381053e431814e908b219c0a7483d90ca053a057c84b015d01e642380789073211403c405b907a016a41bc83700b5207e41c805a800f207c003481d903a001a40dc81b000d206640c80068acb1e642b24c7f8f4e31fa5d3c61b174d32ee3468cba986718646194c6f802631ba5b0c03516c1352630c8d4898831fcc6204c018c4230026d6c3731ac535e61b98d78996f1a0465b40db8066036a16dc09505b50b6604a82d8833f024c0cf41a38126068a0d0c09303412d263d18b4883b3008c0ec41db8046076a101c0350405080601a8200840b00d41024465806e1192233c03708cd112e012844a8087007c0214041803e0102286c0970a19142e04b850a808b007c02240c5804203125bdc79716f52e7e3cb8b9e973b1e645ce4d7d852635f26a2c09f1a8931c60168c7098db00b4636447b807e11ea22bc02d08ad013601c804c8a37027c28d40d180520342171c09d05c506ae04d81aa835f026c0d7404980720122025c03900952e9613e8ba4972f00fc5cb40ef807603ba10dc03d0435114e016845281a700a406941ef805607ba0d6c09b0359087e01e821e843b00f410e4459805a116222ac02d08a9116e016845a83db00ac0f641e9805607a20f5c02b03d5079e01581e69aff00a46bf4d21899634821edc02d07b536ae0ce834d084136a60b185bf1b4f01ac1ef4da5896615f25d9c4790cf125564bb89551765368e3b084f90ed13686023849092a305fc2a0493d92a224f26cfc047021d367618088a992ce22a249cc9771271366e0c4839c9b331bd437b806c9b2f09ac1cd483f907e01e26cac29704ed364e2ee87e29b23196c18e4d8f85760ae418e4d8d87f6362e2e587d09b13052c181483b80b6245441d44d58ec213543b34d878f2e1ec26c2c5d30a7d205640a80069b0709c41cd4d81874a02dc18148e792e2239a6bfc0b102a603426bec1c303d935ee0e2839a9af3011c0864d778f3616343d74d7581aa150a6b9c1fd0c4a))) (q (ReplayFast.packedGroup 6 0x3ade073810a9d630b9c7048303103e0294430811e9d23391c7488b0b151a3a6c757c34b15c13a6e2ce8ce912f222a42a589cb164e1dec58a4e919c8e0dfc4fd8e9b1d222a047558eaf1d6e0b9c1d88eb10fa2261c4c288a917be0c0c29a8ce89d630b9c1d881751d760e22757ceab1502157c7588eb7147a26f417383b11d7a3abc3e74ebd85ce0ec415a83871d77230475cc8a913963ad2758ca81147a26f4500855f1d623ade1a58ad49d6b1dec5804eb385ce25e44b988a9113e22f41c48387037e1b0c130805503a2047c05d83069d630b9c1d88ead17ee3abe4c3898511522f7c45f8e551c1233a41c485a51d42216c4194ead85ce0ec441c883f10c23ab467487b10b4a169c4198e0905062f065e088a49d5b0b9c4bc8973115222f475083889d572a0417383b1160e0d4c637896312c22f7c45f8bcd0f620e1c3e786dd0d7a095438486d5160931be5838a81147e26fc5d6867b0d0a1a3c2a98b0315ca299c5dd8c751c32302c07280e118de1ca4008803a9d23157c17383b10b3a33a44bc8973115222f45e68389070e1f3c3e882b50b82172c2e48ea50a9215347488a2113ca29f441c88611d420cdc7514e91856a25e445488b512e6157c17383b11d560cdc19d834b1d5a28744f0899d1d3a2cfc0ea8795060e19ec05d8e909d5b384c5544eab856a22a41738d1b1c120c0c75081cb0a56218444f888f1d531b0c1304ea781860c1a752c5c90b961704710859d19d225e4454855f0762152c2a68a11149a29bc59f885d1d420cec7394ea185ce395418180bb023d3a6e1bf8e4713f60f9c74d8ad507ce29ec2ce8ce912e625e445483e705ce0ec475083371d3e0754183852b0a9222743ca8ad10c321a7456c4ea38d5a1e52750c59d19d225e445483e713963a7e3bd8ad69d3b1dec5344e9b9d3638845404e9b87ea0fcc1fb855f1cd628044de8a3d155e2c1c1a98e97175a154c74cc54f0d0a299c5728e1916053a5e1a982e70762258c4b08bdf114e22fc67487b11c6e346c72a8303098e072c05d852f106620dc40c889d10b62224313811f04c20e32723ce231c8d3a562a68a5a9d27152c54c4e919c62205a747c6991815205e734889d0c820bcc40b4e698c3e187440a4e239c462c243bc8e689d1b1c2c5824e8b874e0f9c3d182e7114a22f45e68389070e1f3c3e88175056a13c448bc849122e1742734ca8115aa0e9c1a58b07115e3912711ce23165239a4744c54d14e13a1e28f852110293a160e282749cd32a2c734834b15bd39a63d18a8b05ce152c5928adf07ce38ec4dd8e2a9c7722944538bcd0fa217042a08e1f01ce2ae270fc8b3130a0c7c70f87d09c47388c73487a31c7539a67348e3a9cb70e9c72d4e8395c20f8c55d4e81913a248431f4e698ef2388473487791cff0d4c73ec34b15b939ee10b84791ca108ce0488095046539e615782b9045939de3bf8b109cdf1f1c2c083a502220e22734c7791cd2157c3bc8e211cde172c2e483e71cce1f3c73c85c11ced39e617383a71cb6152c738c2e71422293473888a5169e22f418f8de3014e0e22738c2e71caa0c0c05d8a11149a378c73888b29bc70c7c6c78de301b539de17383e7074e396c2a58e7594de39ce7098ab69ce322fc1c48841070d39be2af8e671cdb1f44735c3e71cd1399e7338e698a962b72733c9871152382472a82e7177a26344148985117e0f9c1d38e57083e0e241c38d1b06060b540da80bb0a96047c508885f10c220644478e5d04c133765158cdd143d399608885809cc717f42104e61823e2ec41304e5f8a9a298272ec51f0c4e227a72dc0c11b56231e46383029cb309a436a4e57874e065c2104899814a047c430889905b1395617383af1ca7030c1814ddd931a20a44c288bf130e22a417383e7074e0e241c38303083e029408f82a91bb93946009800f0079393e2ac8a709c9b1b1c26086ca9bef186c3898df6915f075434588af1a35392e0ea864490830ad44204e4989fa3482711ce231c8f2a6455187791c7f152c5504e239c462c2471f8b071bca2a045798e439c8639163bf8b009c870d4c28e82e70d161e2c4b188e10c32186c5818b050a9e2b94720c4710d32249271fce230ef22c2271ec8c51319388e7118b291c771de471cc54b164d38a62a68a729c47388c2a58e288b37167c2cd88349c6f0d4c704c2e71c1138d61828e318ee214c43204e299bca38a457e8b250b8a38c43e88e3387ce2b7a718c5c50b1214744e88a1505ce261c4c2898b113e237c48e854d0ad615b408b811b0232389c715c77b162538a66f28e291c561714717c77915f538b62a68a6497b32f644dd4e2b9bca1f441f3877915b938a61738987130a262c46f891d0efe1de458889cd14222bec28e85890b8a227c2a6856d0ad6045c08d81191c4f10cc5ee861b0c3e2054003886b11ee067c2ff84bd09c21282712c51f0a422042711ca8b0ef238862a58a889c3f170406a85409c3b149440c4d1387ce0d646894e1b8dde016c4a34e1981ce2eea70bca451412224a70ac6ad15e1384e07385409c23148c4704e0f83ee07d45a04d159a2a1e2a706c5551529382e073832e9c130eb4703c1d106013816292852302322d02701c8f1106531fe460890d18fe0e1a700c829131937fe16a88929bfb0fcc18f4dfb8c421c2c47089850f9937e6348866e9bef18fc59f86e11069) (q (ReplayFast.packedGroup 6 0x67e173819f0f46318c4db8a01137a28f4540880916120ec456a83e706963a843e88bf70f9e3af47358e8b12f225cc4bf88a9117a20a472a8389084205d4752ceeb03413a2e51e8a0119d2164c74589bb1d693a861a583b105ce261c4c2898d11522f7c45f88291caa33a41c484210b2616940b48eb09cd70ec417383511d32229448288bd12fe0e2467481750b263ab20dfc1bf1d7d37764548302936f1e8c1738ddd076226dc51089e50b3a33a44bc8973115222f45e68e6b1da60e241c387d117ee1f3c0ba82b50b822cfc42e8ea114f638ec19c8a591c2629da73ecbdf116539ae1f38a7a936f37741d88c630f460b9c7528ed31db21674674897912e625fc66288bd179a20a41c487d117ee1f3c0ba85c11d6639ac04a8a31136e39f276cc3b105ce3b62759c033006a27841928e1313d939ae1738973117a0e1c15a838912f222a4735807910722cfc44888611d661484743811f03963a9a76cc59d1d323aae60d8ce89d4b0ec417383e107ce354c2ce8ce912f222a474c8a6106d6382a74cc351190539f650e8e13145139de60d830292cb1c542308965184d39ae0108023060d38ee1a68ee09c57042c0868159035937766ee819f18c620245454ddd98c61e8c173819f101228545288adf07ce0e9c1a58ee114e238ac2e285cb0b9238ec7608e55157237745a48e1f117e2102715c7a317ba38aa733c69d181539161f387d09c4f384c5384dbb89f612e2637ceed0af9318e6378dbb160e0ec43d182e71cd6318c2ce8ce912e622f45e68389070e1f3c71387d098df36ec3d1854b140226f451e8a8106a639142af8c6f1d560fdc1fa8e969c8b3a6476c4e27856a3a925f0cbe119d136ee6dd89871046389c5848a81160e0d4c3c5868b1c89389e2a58a891cfa36ec2a58a11139a2c94544898b123a261446f898711521e8c1738e551cce3b7457d851d0b121534470856b0ada046c08c8e271ced399e6dd854b15121e8c2af8e669de3117459b4eef963e186c5884dab874e36aa776c1890b053bae41c886c9dd3086433c4ee7892a1b4a736c2130659390e34281f90f162d446ea4d8985ce36226ddcdbb16122c1c7368af30f46390c5404ee58d26302a420c2e706060e241c380bb02ea2102736c55f15aa2a0451e8a011d1626ec7224dbb9b7639b476ec5c51ce3152c57d4d89875e3622710c4c7106936ee3d1837f1dba38842a58dba9c4338842a68e709dc7152c5264e718b92172c2af87a30a962adc1f9833b169239c41d38adc9dbb153476e4ee185ce396a76ecedd1cdb1e8c7364edf84aa1b5276ec5c11177152c7098a6e833f0dfc72389fb033e22ec5524edb87661ec414183869daf0fdc1fa8b3e9da31bac4c84dfd85da37f2767c3e71d353ae61c3838b05ea047a618c68503f22d4c5d648bb9d262a84618833711762a62751c54915293a76264851a98632a641af8c3112e62f7c5e687d10b823a4474a4e9b875606742104e919c262a3c1768e1e986330c454c4e15944e003c009801112ad30c62ce89d9910a2a4a45dc5491d462a521afc3e71525067e723819f151a2c2c74d833706a62c9c2a48e150f29067e748837f1c8e27ec4ec819f150228844f28a7f0b1a3b4c67483f707e60fd41f3897311ba2f342e287cd0a3a15342b584eb0a9620fc45d835e833f2764748837f1c8e27ec19d8351033e3a745798aaf14ce3b043e8859318613a761bf89fb1da62ab45328ec10b3a3b42618cc3b19d1067e4ec835106a60cec74882e706fe391c4fd83f707ea067c50089bd147a2bcc5578b0714ce3b042c9851d19d225e44b9889f11ba2f342b5856d0f9a13ac08d8b3f1cd23ad20cfc9d906a20d2c1a9833b066e3a4472383e106fe27ec0cf859d19d225e44b9897d11ba247475c85c5116a0fdc1f082e70a3a227c2b5856d022e046c2a4877b0f2a30c474e86191c4e282434e89f89d3b3a747058ab09d732ab47058a64833f0fd41fb82e715f6374c5088a4d0a3a1714674897912e625f444f88dd179a24742b5856d0f9a13ac3608433022e212441c88f710da12840cf84bd0bfd276674882e71c8e0ec41bf89fb13b22a0451089a113ca29fc2c685c51da633a41fb83f512f225cc45488dd179a346c18187cd0a3a02ec44f856b036e3b3a4ecce911c8e276476b8ed91d722bca76ccaf306fe27ec583859319d225e44b98823179a2eb43e7854f0cf61a143848ae518162c0a76bcaf31d323ae62c98ce91d7225e274ccaf3160e0fcc55782e70762164c67489791152208c1818bad01823a624ecce9106fe391c4fd82e70762276476989b913fa28e42ce8ce912e622f45e683870f9e1f445fb82b50b963ab2769c58d0b8a3b466748e0998761f42631c59d19d225cc5e6854b18c61f424ecced107ce0fd41fb82e707621674674897912e625f445488dd179a24745de8d1b1caa382418189cb039602ec0608ed30b8a14743e6856b113e13ac36084331dae128447b805b13b2001a76bc053097a17fc0cf8869107e3b563bd8a049da71dec57a4ed187ea0fdc17383b10b3a33a42a5897912e62bec4e68a11149a22a446e8bcd0b8a147468d83030f9a15ac44f81cb01763b3e2758433168105c60b880a7023d3b3630c86810c813b2e45488c09d93004448f4ec78022257a762cbdf1c3d3b0e3858b189d8317047094ebf8d7e098275dc6970f29) (ReplayFast.packedGroup 6 0x19403182f901fa0f7c7e789d70bba3e8c4cf8f0913363f164d989ab00ca0034005800907c20f8c48a839b1f8a1f9a784c029004e069c072810693370024006800b1f9e275c2ee80fd12de3e8c4cf899b1e121e6c4878c050a7e039440387df172e364a784c9ab05ca26cc19c80090016003407e896f07763f3c4eb8bd501aa0c7c45c88b3114e3c227e7c9b30012002c00680fd12de0eec7d1899f13560b9419c8999132600a401383ed0f2e1fbc7de831f01aa041c0c9842111ae234c4548bcd06061f3c5fb83fb0146378a7dec7ef0f2e0eec4cc8993003a22cc6628bdf114e235c4c38b7b1f0a0c047e484210fa21f3c5fb828d098e051c157816f112503f607e89d713663f3c7de4deb83f237aa7dec0fd13ae0024006800b1faa174c48787a10b8226cc4d583ed1f46267c17283390052009c61a8987131a33144118829063e0c7406a810703261094015878b1f793f564d989ab01fa275c1f68009001a002c17283390a82035418f8d2b12da1de44af87f30f16153c33d8fa712b13f4e13886da9fa3140c29f4fcf8fe63ef63bc89ce820b0b3c20b40fd9f46267c2ee88010fbe1f8c16781051f9e03f40728fbd0c293f3e4cd8029004e041c2a281a7172d04167d1899f020a3daa6e1c9b31356018c006800b00120f841f187e30fc224542f085e30bae370a5b8c27116e13f361dd83ed05ca0ce44c3898d1f9722a4662882906020c741118fc987761fbc20f4fc784ee0e82729c3b91ca500ae16981f1004e00ac33d8227049a268a647c33907c6323a7e2c2c9011a1cd413b4fc3912a0b627e0c02d004e1ac47bf4fbb8fa22fdc48b4fa3801a002c0048fbb1f453efe06a8bd49f7b13e40464fbb9f6e15344df4dc39b86023416483a29f73064c3084fb7801a002c004855112b21ab47d34fb59cee1ec27d9c7291f630b143384faf8e2220fa1fdc3fb063e05e43e84fad814a04727d5c39b058a09da7d4c3fb01b20c7a7d3c02d004e3dfa7d2c5c50f421f442b683e102220e727d1c55312bd3e863be89ce9f3f1df47cec54b12bd3e6e44f8c7e919310b424f43c5903e23241e24f998262161436883a29f2f1e2c44e89609f2b0cdc1244e5787ca395a7c9c7a307ee362a0a2c425028a107a7c8c8010fbd3e3e0e78e869f1b0fe46c787ce9f1709c436a4f8983260354014802701ea041c4cf4f8787da0c7267ac7a319e93e163cb8cfc9f07152c4df4f818e4e19c27bfc519092532b634581d5195a1e2a7bec18f03120e7a082c029004e069c0c581049ef7178c0464f798aa6254a7b5c72d1ed53dde712887103b13dc60318029004e3dc27bac61d0c3e20427b9c029004e3ada7b8c10f021605fc0d64f6f8d5a25627b6c2cf08123dae395808c9ed31e6461c895a9ecf030c7b2c44908862d5a7b1c89d12e53d8607181049ebf060c0d64f5d8dd60ef43db4cf383ae33ca7adc06900ce1c1a7acc6ad09250f561e983d500d93d5e69587769eab0f841ce4f538de21d7a7a8c8b30f3623827a7c39d052a0e8a7a6c2b10372097a7a5c3bb0696075445a88a90c7e3d263b983009e8f060c0d54f45880a0e6a7a1c4470a3a3d06779863c9e7f1e7479ecb4315853cee51f8011001e259a79cc5810b0a058c266806c9e6f187c174889e96ab073c5aa4f3587821bac3d84f338c3e0ba44704f31806e20d47964f2f830a03ba796c4ed02f62cfa05cc0b905d60c0a795c3bb069a22a445a8309060202f405c877305d218fc32086e90dd611045ab4f298d56011c2474f278d161e2a792c011002600ea791c5cd184d3a5e1f38f2315ba0f9c74b8f198a9e2b4274bc3531e320f9c1fa83f71aa6298474b859319d225e44118f249d2f26c44fa8a3106a61e8c74b8f25975a1a1470c8ad89e470f9c2a98adc9e43154457648af86a622ba78fc71d0ce13c763478bac9e3714443064f1987ce08143bc8ade9e2f22ac7664e318b9a1f32102c3e7040a2b7240bc55114dd08161a983e7040a22bc40b8ade840b0f9c1028ade875b10dc22942058f460fcc1fa83e7075a081440bc77f15ad08161a982e70c560754345878b12c625a44b08923114e20945de83051dda02ec718881711c221ec44b861f0c32081278ac55314d13c4e28e856c9e23145c3064f0f92c61e2a786c55b15dd081610282db04593c2e78383869e1314d41814b8997120c0a783c1b504fe0982782c5d31c2506de0db81da9e0702ec40c4eff8f4623044c38efe9e03188c44f4eff870e1af43e74efd90b605c277dc97311ba15aa77cc8c512fd320e1a68c829def120c21b84549977186c65d4ef58bbe176c7284ef3924e21ba776c031006a2814775c1d5045d3b762a78aea930308cc0ea8a408f8b260404d809f0f8a185a753c61b113902be28e82e70176046c0574e9185ce0ebc7534e479c021f42711ce23154a29d454c87a31c8e2a4c1f38edd0b821674442897f17be20a47708a5b1c263a441a08a8e9dbb2a4c1f387a315323b743e84ee186ae3b3a76ec98517be16744424ed98b460ed43d94ebf855e0ae41184ebd851a1ec271fce231c7e2a62759c62503ea197a757c43909961152750c5c5152d388e0cf8a8d1c463abc750491b923617fa750ca8d16163a8458a8eb1939624144bf8ead8b3a33a2750ce8b0ef62c9a745c54b161520c641888369cd738e45854c638146036a4dbc6191639)))) (q (q (ReplayFast.packedGroup 6 0x39425b2c0091b712d5e0048dca810700240414b55801236da040c009010100ee004803a810b0024042403d801200f24eec0091b5d00fe004803e93af00244ee46ff80121bfa4e3c0091a99270e0048d5a937f00246cc49b3801231ca37dc0090df524de004893680db002403649a780122d9237cc0090df1267e26584b69337055409a4953867e0b946a7878a83a7152c4b3402d87761eda013c44908862d5200ec619004e0074015802c803b2ea44c8801c805b383c59f822d051220d2015c1f71cf2197a014c1930c25009e0e9801d839a2d5a006c1cf05d20c12005c0ed065d002600e87e9001a002c0048f6f12be26cc3fe87f3137e266c4eb401d805600340058009003a269c013836506c63de44af4027803a269c0158029004e003400580090efa257c2a9802c803b007419b800d001600247d38953069a006a016ceb7133d0076015802d0052009c006800b00123dbc4af854f0aa6152c4ac899f137e039c083801d138e11c42a286070919007675689c3001a002c0048f6f12be154c4cf802b1ee60d9c48f868b03aa26cc3c589631246007429b8ecc9edf3edc7b789be9f6f00ac2a6899f06d63e9a7b7c00d001600247db880d0f2a3dbc01585511ee6267a7dbc02b001a002c004836b1f6e254a755ceab175d3e2e3998f8a9fbf1cbc3f04fdd8e82184a60ac69b18290ede1db81d706113f6e2f485409fb311ec2a3401d9d5a270c0ea8923114e32dc7668309060a0a3c1dc801c9faf066405f884493330e9c17389828a1b0efc2cc87b2803b3ab44e18999003a1314221850d10653f562e787d09f9f03b419a40bd878602f41844fc58e16347a4c9c2d30ec51106220861d0c8114364c9801d05d60ba440844e389c614327e0ce5310653ef61f888929f4f3dcc0154fa38afa14143694fa18e6a17ac3f34f9f82da05bc3e84f9d8656151a7c4c7e70e861f8a756c00d001600243bd8ead12bd3e0e165821c9ef71ec47b6cbdf11a93dae0f883349e131e743d84ead8a9e152c4ac89bf0d4a3e9a703c2eb11c126ae10e833493471e643d9484f856e213a487c1bb03660c02427c2ab083d0236178852111c1018e0518b568057018c4d389b313560034005800900560bb448a878112de02343f787e90ff6275c4df8d391e121f7c7b687e2811b3e0c4d989ab011a275c1f680090016003403189a700561e044b7876f1ed61df43c1895f1386381c4b1896117be2f343e885c1109e268c3d9484f92020024005800d00c6269c4d5878112de0bbc17887750ee61dbc4d98999132600741df83bd121e1eb43748837109e206422180c58a76154c062490f97be248c4cc8993005a009c006800b003a00243d788130b0e164c2d28959121e20dc28c848d0afa206422e8495088610d26e1c1310b01268e004800b001a018c4d389ab00561e044b785a50b4e26cc04689d707da1dbc7b5899913260074703896312c225b45ef8bcd10521ec43e78bf70fa2108420f82af02de0a24449408d8012002c0068063134e1e044b78f6b011a161c2ce8593137e243c4d183a50efa257c703896d10523ab44038dc29d5b175c75649a38012002c0068063134e26ac01582ed122a1e044b7808d0b0e16744df8593121e175c2d285a705de0bc43b98f6b136626644c9801d0efa1e0c2c0895f138604c44d18fc512c625b449188291d5a0ef43d6883710ea2064221863d0c861a2c0ec4ead9ed626cc2108193100e1842046c009001a002c4d5802b05da24543b78063134e3dec4df8ead0f5e1e0c4e186df12b6201c69c871f0fc21f7c20485e101193ab67b58063134e25e44118eac805700ac7c1c9bf1ef70024006800b00c63e7c4d3402b936626ac01583ed13ae201c01589ab13660fb44eb83e11b253dc63cc895480573dac7b8802a9e1317847bd499b8aa6267c78485dd13353dc603189a71366003400580090f021df44b787f912bd3dae03189a7136626ac1a28fa08057018c4d3802b1a5625b4756cfa11c0f018c4d389a3801a002c00487830f16270c2a5854f0d1626fc4ac8fc1134500ae03189a7135600340058009063e035401588d51ed6257c3c0878312de270c2a58ead1c0e26fa7b5c0630efa269a7afc5930f361eca015c063134e3e847c18063134e1e0c4e18009001600343c0896f13560c7c06a831d13663e24212802b0f16258c7038ead801a002c004851d0f36238430c854f138e2eec4ac4e07980a243a4e7c3b71c0d0a161db830101fb0a1420f40658ff63ab2031cfa3133e03f403280e500c600a401381071ebe1502032c0fd137e0034005800900ca3e7218dc59d0f2e3212032c9b3135601944eb83ed01fa018c0d68fa3133e0b9419c8029004e003400580090ef2041c4b780d51f7a0c7a032cfa3133e03f40328009001a002c2f3890f137e26ac17289b30672162418d89cf0ef21dec7b8896f13860dcc3fd83bb0f36339c48f4f6984e20e8a18dc0fd1f05019618d8064993713b432e431b81fa26fc006800b00121de47ce406581fa018c0d682f900ca0034005800912de0f7c7e280fd137e3e8c4cf8029004e003400580091ee2041c06a8f9d13660eec07e89bf0ff63e8c4cf89ab001a002c0048373123e167418d8f691a850c6e172833912f225fc4548cc510520c0464d831a81fb3e8c4cf8fcf13ae177478480fd0fd2266e7b587de81fb) (q (ReplayFast.packedGroup 6 0x24c613986d492170824196487f802a0342156c3e31941027e2108427055a0b6204ec05d14ae18ac04f809d0ece1c7c634480985ca0c823dcc72518b91e4e38b8b9f056e01fa2fcca4f019e34922fbc32110fe08ba1e6c0cf0a9228fa188cce30f9d017602e8a32813716745fe409985120a3c213408f850e0b6202ec0cf147e01747f4407f8c32197a02ec05d062a033c51f854d19b901f62ce8d4280f711746b6405f86b23c9a02ec0cf147e1fd451585f714460d0402e805f149e3c9c4b08bcd079901861a083ed0c321a040fc865f126a24cc69589891a3a3e1a02fc77900bd017602f8a2b0bee288c1a080cf147e1fd4384805d130e208c7938a4f00c2335452340619012343202ec70900be0c442fb8a2b00fa1f2403d8417019e28fc3fa807f18ae28ec030876b0c3630d452585c10afa160425a805d0daa1e043bc87c11c7e3222030c061148e017c3848cd5149e28ac2fb8a230682033c51f87f50d161e2c4b1892300be027c04e807d00f601fc3c08e15195a1b74643876280c301ec03e807f019e28fc5158c571476017c38485f714460d041f687c9082e1fd438581f91496343437988090da61b5452784b51a1201744b08b4f1b3237545138bf3145d017e51585f714460d041f680cf147e1fd43e4809f013a01f403d807f14a61e5c02f80610dbe292c3dc87630eca19ec40783110d2e1e4c3568a47146e18640fc85f90e2a1c5c047898718ae30d451d85c10afa3fdc29f408f87da276c04d8099011e265c6628cc11f0e0c8c33082ef05e2035422f810d1032287c06c88428bf31a5c65a8a4680c3017c529879714560fb403e87c900f6105c0678a3f0fea0184525861b0bf21f3c4c28bdf12721ec436383a50756095464445f98f92033c04f809d0e121c2c3b18765148e1a5c4074061819e28fc5158a530bee288c4858a2700be1e5c1f687f50f92027c04e87b90eca1df4407405f94a61e5c51585f714460d041f680cf147e1fd431589db011e017c4cb80610dba1c1c3dc8931149e34244b1896112da2f7c5e6882917fa1ec46c68c3517ee05342d085f9077a37fc2124931945617dc51186dd1f6e242e1a081d505ca0eec6728b7a8f731c2438e87cf148e261c30c868103f224c22fbca2b013e027464687090bee293c35787670ec6202436e8a531f6e0fb467b897916f517de0678a3f14561fd46468709068a34244b08bcd169e258c45389230f0e0fb43e489db011e265c18887b9148e186433e87150e2e1c2c5258ff50d6228dc4858a530f2e11146c68c35107e17dc1de83bf1065242e03d807d00fe033c51f8a2b18ae28ec1f687c9082e1fd437986d30daa12d402e85810b8230d43b787a3063e28bc06a827317e6242c70a80b51b020e7202ec07b00ba402400a82730269402603e805f121604cc13a4c578fea171462b4ff7887611ea7fac0cf013e02743b387630de6203a3dcc7c9019e027c04e869b0ece1d8c3dc880e9a131e2c33e8689148e3a3c51b4c8d9456033c51f87f5013e02647fa8a4f068a0f344c388230f1619ec68443cd94560d141f6807d0f9201ec20b80cf147e1fd403f87cf173e1f4c68f8cf50ed61e8452985c1149628bc51d83110de615f42c084b50266242c13983cd0daa0e6c70a871d074a291c33e878b12a625a40e48933191a071a7faca2b07da033c51f87f51fea1f3c3cb877914a53fd63578a2b07da261c67b8fb78efa289a67bccc51152027404c833905ca36640f8824d04a207241b98ccf143d335e0a38420997f0eec65cc2e50605033e0678a32985f0efc3e2c5a70f65033e7db8a570f8a293c7fa8a530fde1e5c65c809f0136026403e807b00be017403f83111fee183c51d85c10b2614740678c2f186a1f4451580e706c6041c1ef8d7f19ad30be7fa8a5319723edc52b87970fde1f14527809b013e0c44307807b00fa01fc7fb8a3b0b2614740678cbf130e26144118bdf185e1e2c6428a470d0a33da067c5c1013e026c04c810f021a02dc067853d1456153c61a8a37130e1234481843f0a7530be7db8a571fea294c3f7809f013232fc2a7878b146e19ec6175007868a0c8a802c56b0f5e125436e86d2a007030418450018e2e2e7a7ffc9870f9932e665c8a4f0f8b20343e24ffd8f3a0eac3d84ffb877a107a7fcc4b50af92cd634a8b34979f2f3c68f4ff7813e026c2e9860e9feb202c3e24ff38512107a7f8c335047a0cba7f7c19508413fb609983a09fd71b7c31f4fe98a96293a7f3cf6d08413f960998582996b32d47f1ccc30f9d3f865c588129f6f201c3e242f790360bda7d3c3ab154d31f634681d518fa26ea1e6c3cd07353de65538acf11622b227b9c3311f060cba7b7c2730db13ce61e483cb00d92dae36682a116d6270a792c4db02c601b270ec5231c393bd639385db0a0d19de33b82bf0ec53ade5dd8b45031a176c73187291d1d3ab645a88a91e92190273dc69b1cf3083c33844458dd21112465c3b107820ff446588328d8325cc46e89790ada15ac1c286c1113d398e5158011001e004c4b845f79cc617dc3d94e6392fe20a47314e518f9e2fdc7cf82af167d372e6dc8adf0fe62ca26dcc7eb0ff22b826dbc69b0435191601280230c89251e02d89470dd936be3198f489b330b9419c831c8013002479c43d580120f526adc0091de9353e0048f249a9b002473d4c738012) (ReplayFast.packedGroup 6 0x2a52829ccf518763ff25cdc5850b0212542c38b9d173633fa820c77d0d2e0c5c1c28c751c2a1504751c0e520a526ce105824e862f1df44d98a991d460c5c3be8e8f153a1df4552877915461dec54d86df13662a642ce8a2712e62f344bd893d0fda021c1c2870b1f8a2e7466f83e1092a171429f8541152e11a42be858502ae02cc2df9017007e01ac82043178efa1de4551877b15361b7c55289b3153216745138973179a25ec49e897919821fb415383850c361e6451289a513d21c2439486c7153a3f1466f817b0b922cfc421853f10fa11746518c010d0206e41008e87062e407a4d9c3850efa1de4551877b15361b7c82a870905860b241678729153a26cc54a905f9a1e30ca4d9c05d0efa20341c28aa50d6e1de4551877b15361ab428c860d0ed22a4c2c389b30fde0a8c67f839b12e62a445e68cf4a0ab1df44068385154a1de4551877b15361b7c35b853f0a82117482a8a9d0e1630cc54a85190c1a1ab402e87670ebe0b744d94c33888e30ca82ac77d0d2e3a3c23b8c77152a255c07090538aa2296a1c2c77d154a1de455185c120aa414c3858a9d0d2e19c4337904920be021c66a8c77058a41842e98a970a3a41441c250618a021df4552877915462a642f987ed08ee388c4ab8c231521417e3be90530e162a7482a905b153241767478ea2a0b71df482cc5df0bb6385282bc2190ce141563849053a09617043be877915461dec54d8cdf20a31fbc549504f91c241364c287d499bf1e6466f504b8efa1de4551859d2095337e66f8cfea0972a642c985d3152d41260c786710cde411e2808a3ea08b1df43bc8aa30b0e164c821c57d152d4106136877d0ef240fe1ef839aa07b0174099812b026212cc25684b51c2a01b44ab826f16d61b541678dbf20730a7c1cd4fb1837a09825b5c05d096a12b4095813300da2dac04146c18efa3e6c5488cf715250e16153877d0ef22a8c3cb8a2513d2164c81c903b12e62f3446e87d10f9a15ac2b684eb092a04440b98b3f070a2a7c38586c1153a2a4434b8fb107450e163be87791546164c4d2877b153627a47cd86d315221b741c2811b1cd2407a81dc77d0ef22a8c2c9877b153633fc54f8f9b13b22a4281cc77d0ef22a8c3cb877b15360f8416387d1130a2f7c5fe8cff0dba1b5454f50378c7a1a0453a5035873a2a42819cffd206330ec67b502f8e160182816cbcd11ba1f443e6856b057613ac640502b8a0a178c3968e149427186c50950299eb2124421b8c6c986719fc61950278d5a122a812ca9105da407a811ca9105da2a3a810c4cd0971326619c8c98a03f3d8c3d7501d958a075453c501b86720d2c53b50198316103a80bc5850afa055c09a501580ce16fa809c0b30269404602e87e31d0a1f7a807ca93151e296c548900d86860f8c68e500b80ba003c6a75009960615345354ff78b3a164c5794a4f9006293a7fac3db0b0a15f40ab84d70b7d3fa607285409fa308341964fb7835a06bc0ac804702153e6e02e827113853cb60af83de949f1de47688b1b149e1f843968f2c949f1de43be8aa3149e2b7c7db83a7159a101c76c8ecf8e5617bc3ef4a4f8efa1de455187870ef62c4c5848ecf149e3f445908f9b0fbe0b3c3958d3b1db13e6e30c818f1f3617bc76c4f9b8b820b941f08a51142a274469c8acd0f4e179c57e85890a3a3e6a7e8c7870ef61de45898b091d9e293c3be8aa31872063c7c28ed91a722b7c5668c39031e1c7c17286190672103c04582c70daa1b744c18a8b0d5e34dc6a28dad14e2179c0608afd060614743d48bec9d9f0f843bc840d0816101476c8adf1d9e2b32791c40b1e453ede2048adf074e2b327c2c5ef1e5f1cd43ef4f2d8ef21f8c71f85f11db13c8e39b87e09dc317bc76dc46d0a7d3b6602e80110026003c4b74ed3891e124426884589da3201474dce9b1b253b3e2f7877d0ef22a8c29f8e130a0629c43ef87e91c753a6e02e85dd0a821f7c29f8e8583162e5a73dc37310063592722c05d081a102c0088013001e277271fc5ef1fa21f9a70bc04704a1383e16680ce9bff03b42a040cf80ba033a6dac05d0be23744008800f1cc600f401d833491970eec4654cf38fda36d20cfc2f9033d285e35b8a168b771b8c67945b78b6e01a42dd48cb8786232a5eec7a317b9009e01180269bf71e7476d4db58f3a3b4a0cfc7c9033d22ee2a688ba9b031e7c6fd4d57806a383a656c353195935563fa8ee09a4b1fec7674d1d8ff63a6a686c9c51c2d34263d18d5499ef1e8c7224999869626624e7c34b139d33963ce8ed893231a044c84cdd8a0a36d2651c621194517e63ce85f899b71a047684cd58e5239ea65ac7a11e45328601b8f2c991b1fbc7c24a078f46281a644c7a31aad0a0e3978678837f0a0c0df4c87858a3a12639c4fb1fed31a60598f2e98c30174008800f0026252a604c05d0022003c009801a97e7318452bc05d001e004c00889d694a7063419a4a4f95721de455b4a439512084458c4a3f80ba3022067c01118e501760678a3f00ba290c3bd8fe894970f843e74a4787e6375251dc3bb146f0ce466d4a33880a0cb2517c0e706c60cc2515c0170269289e3f68bfc94471e741d88fb4943f030419e830293b7172461345f987621ec21e6c3ed1b310276348867080bb017452b85f9100617e44ed809d0d5a0f3451b49db8ef217e24cbc1c303d1))) (q (q (ReplayFast.packedGroup 6 0x2a7c1af8c39154a2a743bd8a9b0c321de45518a25134a27a43c886ad0a8214fc06a846d08d223e44ec8de71c2a059c076818501d2062c54783a313ba2a440d88df29bcf01743be86ad06be14fc236846911f2276418b8a9f0e461b5436d86f70dea12dc6f38a91207a00241d04de780ba1df418b8a9f0d5a0d7c29f846d08d223e44ec87230db61b5437a84b7137e30e46f38a5b1d4216042d6854d15313a8602e877d06be0c5c54f8c390e461b544df86db0a7e11b423486f5096e379c52d86f7054e1504356877915462a943cb8a2513d21dec08880b318d2277410981c703de08841b48795065a2a4c40683e11ffa0eac8198a9912e625fc2e585c9033a22f441480790716108c44d8e9d84fa0b626f3c77d1d3a16046bf81511bce3a847114e9d8b5a05740b08e231bcf0dcc6cf49d986be15043be8317153e30e43bd89771bce3a7470a827104de0b1415e8a9112ae03ac0598a8f05da276436787610f1e20347514e9d86be150406a877d062e2a7c61c8aa50ef62a6c30c8779154628944d289e902ce03b40c280e9151e27740d88273152237ce1f982ed1be6161c2c98e678b022a5a6f9c79717fa407c4bc89730a42147c6628bcd10320c943e78bf70572210a4ecc77d062e2a7c1af8c39154a1dec54d86190ef22a8c3cb90450b0a276480f4de786be15043be8317153e30e4552877915461c2439186d11c2a411407680e917fa2a3c4ee897304e62f345a48a9091f30d7c29f846908da15043be8317153e30e4552877b153618643bc8aa30f2e1b7447c86d30db21c243918e1501da06140748a8f0b0a277454b82730a3a2a446f98b4891f31b741af853f08d211b43be86ad062e2a7c61c877b1cce1b5447c89771bce1e544068a991d3a385413882c5057a2a44751c24b1c453a763be877915461674549835f0a820c5c54f80ed01d227741398a91201e3db44424e6786be14fc236854101aa1df418b8a9f18722a9438487230da2385407280ed030a062c52d8a8f07462a441f982ed1692261c662831f06862a4a6f3c35f0a7e11a423685410efa0c5c54f80e501c2385413789dc91f301743be8317153e1b7436a877b15361de455186eb0dd20d7c29f846908da15043568c39154a18643cb8a25134a27a419b878f0ebe1d8428a82bd052212dc0368e150272049407680e9031620cc0048a8f13ba0e740d88a911c4a0fcc17688e11c3d1e463c886dd11f133862798e9c973726145a449d98a3a2a5a47cc77d152a0c5c54f835f0a8214fc63986d30e461c847518e148f231df454e877b15362a5433f84470c320c5c54f835f18722a943bc8aa30c7a249c4bd853f17fa31cc82240dd81ba02021c2c79719c10d7e3be835f0a0a1de45518317153e1c8c70a8189031e416c54c904b0b822a4c1c28a8f0ff61c7c552879711f11b063cb8bfd187630d21c2c31506be14143be8317153e1c8c82d8e15153206340c7832f0a9a274a1afc77d062e2a7c1af86dd0da61b5481284fd0d8238540c68b9b070a2a3c197879106d21d8425ec29105c50e1625e877d0ef22a8c1c28aa5209617046f38a91140e26145ef89d89bcf1df418b8a9f06be1b7436984fd0d8238540c484bd204a1de45518385154a1e5c82585c1073a0e943d98973179a30d45494b9b8efa0c5c54f835f0dba1b4c27e86c11c2a06240c684bd0ef22a8c8128385154a1e5c82585c10f1e0cbc5498a8f11f330d44c28bdf0f6622141d290348d8312f43be877b062e2a7c1af86dd0daa25dc1c282c5057a09c454886c11c461abc3b0878f04951b0625e877d06be1b748128385154a170418b8a9f0d82174c4c28a9717be40ea25ec77d0ef22a8c1c2905115490d7e3be877915460e1455290510efa1de45518385154a1e5c82585c1062e2a7c3d78973179a1f441f0835f15321b0482d435f8efa1de45518385154a1e5c2e0904b0f5e25cc5e687d107c20c5c54f84bd0a3a2a5c2f285e91c2a3e6c1af8a90897b17d43be8385154a17043bc8aa30f2e412c3d78973179a1f343e882bb12fa247446e8979116a28943bd8a9b13d215342a48a5b152a399c54e8619184e407c3568b9b1bce17fc28490371c2a059c2f4883f152e23e42b584bd0a1540de30c85011b9e122c023843f206d379e02e85c10efa0e14552877915461e5c3e68e67153a2e6c3568c270fa20aec8258317153e28944f48f9f167e21746f38e1509fa17946e78b55152e011c09c8f131c464156055811c9bcf064c2e0818d0bd235e454b8e231e2602ac6f34b9b8efa1de455187970fa20f8418b86c1153d0e163be877b1536200c3f08385153a186481286dd0efa41047688a990ef22a8c5cd87fb1525410628e85e7152d40960c7877d062e2a7c36986d509fa0b1c70a4b9b831e412c3be87791546179c2f78e45152e3854547879b080e40921c2c69720910c5e3be8317070a3b4454c904b10061de4551877b15361b7c30d87990bce17bc2f88a971c2a14743968d390fc22a447228a8f15260bb43fd901e870b1df418b880317261f8c395872d1a76385218bd041062e0e143be85410a7e11b470a817f17362a64750c80d17ad2e6e1c290410a821df418b853f08da38540c28aa5168a2a74385877915461dec54d859d0fda337c5cd8ea0a0830e143be8aa50ef22a8c3bd8a9b0dbe2a548208a9d0e16417a820c77d2082) (ReplayFast.packedGroup 6 0x3f7602e806d126e12a42be473f8e7e3f72764c05d00263b22742c05d066219d47428670a0cb13fc831c585179215f46cdc15710f134a60c78d9a878f34a47664287867607e4340861903aa1904490892b125a2d3c443890500fe198418e8321005608b4180830509de05dc1438419029220fc1e35061998601fa82fd05b16521e6c57f505b8f2e1e8457e50598db21b4c1648274a0a30174008800f00262452825c2c704e9411656d87f3163d410e6e58b24a0832af43f98acaa07b13ec21d84b6a06f00642588276a0270174256806d0b5a04942c04ef58d3e19c26d9c6a117692db6075833496cf07846df4879830a404a37cc6110ea2183a209c4130df213f481d46f988262db44b08bcd10f22a941f089d90df22d9c28186d3153e3f1423c8a9c96cf3bd454b86f9206e104c0448b6d12c22f3410a8aa110f22a941f089d90bca2d9c2c283970db22a7c7e28d1f153a1c246d987909deb1be42098b6d12c22f3443c8aa507c227643d087cf0fa21c242e286d315322a7c7e28a9d08f2144477a46f9a06e104c5b68961179a21e455283e113b21efc81e90410e121be454b87a10fa217042e285070a222a6237cc05d206e1efc5b68961179a21e455283e113b215f42c185c10fa21e8c3cf8a91153e04ac37c504196da25845e68879154a0f844ec87cf0fa61e842e09042a07b40dc36e877f1536104c5b6896312460854550847908da2a7454a8619102540de2098b6d12c22f3443c8aa507c2276481e8a9f1f8a2a7423c8215154221e455283e116da25845e68aa3173e40f454f89d91f8a2a7481b87090cde191c3c2503d93b22a8c5b6896317be21e455290370dba2ff42c38961179a0f843cb87d10b82104c81e8da5152d40f64ec8aa316da258c5ef8879154a40dc36e9024a06f08545508879154a2db44b08bcd07c2276455187970fa217045cf8709082640dc54f86d3207713ec29f503790f22a945b68961179a0f844ec8aa30f2e1f442e084131f8a2a7481ac4790a7d40ae0c78ea08827085455084130f2140962c98bfc9d43061c2c04d5f90161d7a688c1510c25317609583a0882731742098e1498bb2db44b08bcd10f22a941f089d9059e0b2c1638c5d153a3f1454f86d51a22276443c8aa516da25845e683e11f8a1bc454f4d1193b221e45528b6d12c22f341f08fc5153e08546af4b6d842a2a845b688f898a719f454e4b6d842a2a844ec8b6d0f16314c6888a950aaa1a0c3478a99153a29d466a8ea09a23314c10a8aa113b22db43c5867b1a222a74342867d14ea2a6c023854b15321464249864d1d420b3c16087629d43385482c8d3a9a2301746058b4517760b3c0c78d1098a7085455089d916da1e2c6298a951db6085455089d916da1e2c6298a950cf614146e79049008e2a743428a7498a719ec3418c7515392db643c821515422db4044808b1d42296c62984169f5b1ac42484c5398a62a542aa8a991dfb176c7094c53842a2a845b68ea114b6039c6294ea18ab2156c54c8a951ccf176c76d4b6d842a2a845b68413066e385451f8e6701ce0cc2733c2c1066e08545508dd91a9e1e4270bc70b153d353e3588e169a2303846a74b6d94b60d6c549487990f217bc43c87dd031e276410a8aa11d4238545478a9316560b1c2038a911a222a7c36a86dd16da2a8c7fe897910461e2c81286f115352db643c818f1c2a0b1c3ee8d1116da2a7a688cea1151e21e40c78e15080e2a44176821515422cac3ee89d90f4e3444551877f15364104812861b1f2d344643c818f1c2a101c54887a71d422a3c176821515422cac54983e113b20eac688878b12c62f7c45f8ffd070e1afc82088e09a2321e40c78e15080e2a443d38ea1151e0bb41608a930fb61f744ec867b20921d8454e86dd0c423ff44bc9041113d21e610a8aa11cce21e47508a8f16562e1c10a8aa11dfa2a74733877f153619f44ec878b12d224cc30c87091a2121e65c78e6690e321e44384efd9a32399a750c40d08163852749c8891065399e55183e113b208545508a25134a399c167871f0e4a1cac3ec8a9f153a38543cc8409030210345498a91151e0eac1768b2b1d262a64750896312c22f7c45f8f71169e22147fe8dfb07120c7c26381411066158c77e4ea18f161a0c30a85191529399e55187df100e399c54c8e93842a2a842ac85550a82296c29f8a9501ca11b470a4e6795262a641f082151542102c2038a8f15222cac1768e67116633b2733c3ab0f3a27645ef88bf110a0e242c3858d0222399a6f3c5710ad605d47d649d9842a2a844ec8aa30ff22a4a4ecc9d9154a1fa410a8aa11d42379c74987df059e2e3c70a818115261ff43088a98a04b0854550867b0cfa412454e4e93842a2a844ec8aa515261ff42ee8a989bcf08545508de71d253a8e35887689d4301743df877f1536276455287e9042a2a8454987fd15322fbc2d589c7152e14746f38ea10fbe3464384872d0e3e2a746968e15153e19f4204840d0f4a2a4454782ed11c224bc6884ea18bc618043ee8e151be70b743b24de793b22a943f487e320561f824ecc21515421fcc54948f98aa6296a3c8c54f15290d7e0748080862f062c05a42158efa0c5c54f87910e3a3a3c54a8697124a11dc63a867106be15442a08a5b01c203944ee82151c291e463be8317153e0d7c61c8aa50ef22a8c828877d062e)) (q (ReplayFast.packedGroup 6 0x44098818f0afe3484256914aa2ef0b2c8b9c26d038d459e8ac9141003211641ed845700d613442be86ad031e0044160840704da28fc8b9878122ce071a8bac3490f1545ce86d9162a2772ca458a913b22b945c65418b0d161e2ac47e28cc31161450e8969142a2bb2a3402f8ae0a2b345743529158a2df27ec3d18acca2db0b3c16386d4a2d72a345938aa506a62a3458e8b2720fe2aea8acc01908b20f6c0349158a287450c59451698b8219044908bcd0fa2444a8b3c6b103dd459689e8b26a2c71d948b0c5d3101d457e4908927179a25a43e8878b164d457600c845300d2132c8acd15922b7063c0c3857ea2b3005409a8582a29b1034205801082a7054c09a5135a26a2c9c8a68b28a2af388c5655155979a3f128a9cb291642342c58d515185ce30aa0acc10b021a0564068514f8c42197a8a6c7f71615452e3528452a29334b48a3c641142e2a7c0ea8a86a28317948a051459bb21e2a509cb1f1622284c59251438f2e1e7c5905135a28644d459251438fd61fc45845141a07615f289fcb27151a2c8c5948b15154a1b7c65650439b72410a89ecb1f16222c645928fc51842285a89dcb8b14353b0e7618b1ea2732c3c3858b0ca26f17942be51358fda2c1a899c2e3101e1d92898cb13142a294458d8a8b15722a8c143c2e5050d44be3cf8d0a9a5b34b45878621161944b63cb8799164544ae2ce8b00a2530b9483f5127968e44963d7859d15a9448e3248458a2430f44036511f89a2114a88ec12b02be0e8288dc06d095a2d5288cc6d50dea26fc88bcf3918b944560c58185074508be0ea834b045d2f2e33e807f17961e2a889c54b0ba62c2a888c1f70e1e197a887c5df0bb6437600890dca21b1c84391900aa2171d943af82bd05221a9c1715109874a1ecc6dccdb915ba1fbc59349b383be26ca883c2f51139441639787e6a2070b1436d43ff919e0ffa880c6950ce137c608b8df0a17f11c485f50ff8be217bc06750fd8bba346287dc0df06f9433620685e30fcd345e0c483a31a520a5413b47d98fb217bc68b87db0fae36d47e7c219066a3f3c29e8dbc9a2f1f642f785f10e4a1f842058a568fb343343ec8d16a19b005486c90cd0816103486750cda1b21f9c3368b6c8fb31f643f390bd1aa243ac2a347d9881610343ec90cd219e295c0428dd121f30cac33c50f79df20e2287ac0e70a8a364c3ef840d172d43ce39687e697071cb45c150f1841a0cd2877c20d066543a686c85f121d1374600984731ba143b629e8334988f1c9462350eb88ee00fa85ec0ed217943a686c85ef001d3f3e7e7833516da42f4870803aa1cf154c2a78a629f9f10347e750e5809a041a871ce0f0ce9438623b8678a1bf0b043b250dd801e004c4ae50db8a0a063c1678010a1b303ac2a350d78e4e1ca480550d58ece1d7c14e82e2a1a721d441b5059896a4162868c3611ab1433e23b8479001e00fa866c21700221ce45d950cb82b606aa864c3612165431e44283890b0e399284fc3ab1a3a427c46a50c586c23f42861cae715de2bac64a8ad0a18319c410c8bf2a17f1a8433950bd8e721cec8054dd19ba2151a85dc4050fcd404e2ec9012a1731c8c85bc2df0ec521c60d982b104fe21c248cc9190bfd3ebe3898faea16b34e43f0872b201542ce1088330a15b1e2c2a5854f16022b9c8568a8321630d6456b50af989a28fa856c04715ae0d145588cbd145e039c0d3820d189a033a3acc7590e960a92855c1f103f228bc55850a98b0215f409584ad00d938861dd884f083e0c04142822310e3080c43881da80c71fbc3cb83ed0cb2188c031428987761fbc3cb88d712f2261c7e4842116f633f41448e51028e3882853c36b06d201226cbc3cf1b2d42964008d9286930d24530834514b90d261ad83491551428e536835b15b53d1e30b8f470c1942863d387a51581018e1dd833905ca1f3c4c38985131a22a46628bdf10520c7418f8cfd168e0a14181890f0296131c0314d0b8e16342c64e509f97be2f1a84ec9bb0c322fb2137c26f0021426e39d87e08eaf183c3ab8610a1331a4c5f9509787a20f3c0365095892e224a677c61b192e1b7c6774c818f9e2fdc6404ff3851e3fca07ec28b01f907ce1a082ef03e63e1a849c8bf191142463908723001d423e36986d905921c847644bc78abe279c5e3508da11a2a0c3428b0ca11b19f43458a84a1172c4c3458a8a9e4b2c1c2c48afa80bb0174792400980ba00221eac05d07a9356e02e8d5a9a9b01746a64b6580ba2d925abc05d16ad2d5602e8b5480230174008400f80ba003a009c05d0025374602e8dd08dff017437f49c780ba271a4e1c05d138526fe02e89be8df7017437d493780ba24da024c05d0091012e02e804a972f01745cb406d80ba01b24d3c05d134d422614783c4a10f42145898779162142163bf877b1649420e10a8aa10f062c42840c51f0a422d8283fc68503f22d4c3c5507d80ba0e6c1ce826b025601b283dc301060a19040a484c5106d2ea633e81d717520a3c180507980ba033c0078013002200fc33950778c3219f431e4cbd86ce32f27f5c61b1fd541d61b38e0a81730d3405c5073900e364a763c05d00263b1a837c05d20de17c42f7800ea0e3205441a82e9139d41be02e85f10bde00446e8895ea0db1f847078334a0d72abc0fc8b029e73017479c50699eda3ff2833c59d19fd) (ReplayFast.packedGroup 6 0xcb487d803a97172e2c76640b18afa02c42c1520b801e3b248288ec71c2a250c8b188aea413396404050239a62408a903d207065d02c60c480b0a323284c19b83131bb5284e8c68a130f1647848f8896312c2248c5e68a1723221f32902c2190669120e22b84832409481e8058e6d13b94816636845907b6160c03488790a85480e23d8542a403444c59351ff960e15345374b2b96562ccc54751fda0ea27da8fdcabf0aaa2b0a8fccacd07e62ae250dcb1516462ca450d8b3d19fd47de5668b1b16422ae43858b48a3eb2b14564919b0c3619028f8cac507ce2b5a22aceaf08aa135c2be4e339c662b328b2d04315962b741f39164a3c32b241f38adaa3a7075455151c9801e04d28adcacd164a2a2c55c8adf068e0f8c721502f8906437a3adcb1f0c97152c582457fa2961ecc67f8d4688a7403c54c415388a61a8c229815309ae141e356845a88a7478422991c90afe40bc32581530eb624dc1e78fc7002610dc21c85e50a0d3f1e16382c105491d6e817864b08a647848e4857f086e10e40a984d71f8e16b403691d30a0f16141cb8393054a1d6c2834fc782a6135c22991e1087210dc8e4857f23e200642df80670256058c8ad84011f8d47c620391f1002613dc288858502ae16fa8e4c4390db245b459d83970b0a063c8e451cf95561554557515b901e473c20b502fa3c210e4229815322b624dc81791eb84d61b62817d15b08a6054c49b85ab09ae116c35886992302478421b8439087e0f3c8f8867b23d60f8416382c108023bdc15287e9039247d45888b27163e2a2458c8ab7205e2b728facd2d1d1645c43208921124e2f344b491a700be47ce2a58a80a2b7478421b915b0a7d141e3ac82a51dee1d1c2838012a2b7114c8f08439086e46048f8818f0bca456c00951f1880e102400985eb0e56141a8f7c6a70d6211522bfc18f0afd47b658b8a8722522ad28b5cabb154a0b948b551cf8116473a8f5d1eb082e062c0c78544a3d7100c29f85e523d300448cb51e78bce437c5cb87dea3cb478c5848b250ffa2b7a8f1d1e315ba1fec58351e38fee1fe456a51e182a6472e8e58c6ca3bf0e5c2c251dd8316402a8ddc79d22c646ec67451db959633a455051d9868e41fa4efc017096a277a8ebce23159d47567148b0aa3a7175430186011dee004a8e8c5ad00d9473e6ba8ef6a39b1c2433c44538c92114a8e5c6a518e147262828012a38f062c0c380b5010146ee77c8386a2c70ec41d58a929c872b3455c8b1b164a390c545514b958a221456b50df8bce14fa77bc2cf21bd1f763ee8b090fea2b7a3eec7ef0fda2b523ddcef70a7d15fe04481871a421612229c15307b64604636801708a61f742c2857f031e105416782c10f761d923eec15309ae116c636918107b61f748a5818f23261ab48adc2c1059e458a8a5c15318da0f6c00b89df88a616123eec01708a616142bfc18f0fb61f742f590df0025114e0ab81870269054e8ad86a52296063c4ef815322b645b48da857f08a61b4c28280132375452e8ad914b0af947167e68c34a3873fe45b791c1807600fc2a251bf868a1e2a8adc9df02a615fc1ed915b1fca15f48df86d30a0a004c22b80850d5a3b1c2e9854b1e7546fe1678b3b0105277e32489dea37725643518da5801e46ea66ecda5001d277e0a9857f07b6456c8de89df19ba15f24efc3db13be160a8dec2cf0da546ee042895f0aaa174c79d51b999863f128dbc1d312bd46765b7919d0af946d600784fd1fc938864878e2082a719240a95199964e46643c54eff9f8a2b1c17383b11dfe17e28d9cb2115722c6c4588a8a9ef32b1c7bc8a78a26f44d42ea90dd0026003c89b8ed888a7132c21c8452a297132c21c914aa363376c3c551af95962a841738388a35b38ec53851ab9986328a8d4c2e7074e0e225dfcbbf1359469e56d8fc515b1469653991a38aa62c9a8d0c08b081d467e38587d4a28345044c3519d9a4210e4042519ba03a2a4270bce171539466655d833f1549465e2f28a2aa32b2c848c8c70b163535d624484d10a35054e0a983db0afa35d48ad857f2322464e2f28012a3230f6c8b4c58322bf04cc4ee51378fd6257a6bac15307b60f841678407058210042c1857d072644dc3c087c70ef2104c59987e90b8245ec33d880b1aea457a599cb33156e0ce456e4b3396562cca8afce6b22be261c3e88b430f3e152c58f515f998a208c3c58c93156d44de8c087650f1a4582509d14322be286c3e8898710461e2c509415382a60f6c8ad9169226e277a8b4c3db0b05277e009800f13be1162515c013001e27720a9c1530ef2021c1ed857f0b06054c2be8a2b0822460c16082cf230245ec21f9168a31b46343d1879f1591463656787a7164545a605883e10cf61d9434c86b10fd2202c6968543065221e4033815503d20c4c2098e23159e2b245628acb203a1e7c8b44a2b810e1f6c3e3878107ae0554515845882a70f6c2c1918d0af902c60588152a31f36c456687a716414636043918305820b3c8c087650d5a1f6c8b1518b8a9a297a8c4caf1230f152458551858a962c2250dca1b1651460e22b845b002e277a8c0c48909a2116a8bfc54b160145f62688764a2f7120c21b8456a2f32b5c1dd8a9aa2cf2c545528abb151a2c745708d2705ca0cec1dd8982a2b30d1467d5141916a19022bfd141003245648b3864b22ee))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec610844d0d6a174c89191fd0b823a2c59590c31db9448e5ba8aeca1871e2c4b08bcd0f3e34543e8870b25013086041843912ae19243c084890b8210fc33d845b0d62480466c8b1f16322c445448aa10f3e1c2c0ea87cd18423b324abc9571d5f3abc2eb91e492af179c8b089569fff2adc1f68adc9fcb08341684fa38a96153c5724b8b9c2e1c2c58d83bb15b12dd62a48b0692b7153c5554957810610e42448583025631bc21b815312b61a6c5ba8b8b1e720f2426889570e521d9415f867896632cc4724c345068e29ea4abc01305c6255a5c5c39b1716132e15e84ca9717006413b8b8b0025256e04184390b0631bc24486490256054c5ba895b089a01b479c839b04c60a444ab801292b7450c2e08153087e19ec35a85e500260b7c265839b074a3ce44ad902f09a21d9438487cd130a2f7c2a790c29b7f098c16e82a49717255c148839a96eb19243c24b4b84c60e6a4abc4f70a0a1d923adcadb186a2ad2265c263059245f4036448998de3e8c91580128907200c69c4457a286454a041c0830d4649a2199c80316e9020e0a984830666115c041864907b636fa041c7e91ade1f1c0418b6f12be25bc3f5845512b9020e6b78e491fca31bc4af896f01061fdc89b85d712cd115e241833312ae115c8f784cb1b7d115e4ab815309060ccc5a58b8b0c924a143ad867b0d6a122422b4b8b9ede15ec93a4457887e36fc26590971ffe2e2c22b4fff9b7e15ec1d1826b04e21b44036815f08ae48248da49578c920ccc24181531ade486c5a5833309061d6c0a9867b12ae1f1c89184cb13fd255e4ab871f1c921b4a4abc5c112ae132c83e4e498af60e724abcfe518de1b4c847895f12ae25744b78709251136fe2c183950db12e2e2f6813316e246d25a5c57d099647bc324875b0666120c854826b0b0204c42be84b3250a054c21f867b07362dbc14f845716ae36fc008445792be255c4a1894b123e46c40ea8b8a88ab1c7c3f3433389061d6c324833308aa1fa49458e4918de2d2c3e383cf08ae460435881ef24f6022c28282e30ec92d2e945845516963abe2e9913488ab192490d848308aa3924637928516960ccc324875b02a619ec75785c1087e0e949008cd915422c7c5448b111ffe2c6266ccd2d2362258c491913f0f3e2c3c54f8cd9150d44fe8d88963124634b4946927d1c2e19040ea8a850e162a1a817cb15164649fc5944eaf873635ec4d785e522e511569428b4b09060ccc3248d2d06fe1d6c0a9843f0cf611542be858125221224358921d026204ac133839b074a0f3c14d913f0eca203c30781ab1c2645c4898927f25050916104832d048a071a5a5c3330c92120c0a9923f026240bc3588eaf16960044396826d040e0b7c168502f8c924a1481786b492b72c7c592927f16210cce94284830eb6054c33d919d0b8239247f2895f12ae252c4ad8333252e2574385879f1a2a1fcc00d52978906179c8ce52958aa629b2949c55314e54a462be8581099604ac036528f956a0fb456d528d9bb63452199c03b007a0cdc19f833312e14a2e2be84cb22454a263cb928786a63452942c6910d32115a941cb1f161e2a7c5438ab503aa254a7ffc1d51cfe1c2c3cf8ead1ffd474e8e98a8aa5032b641f68ab2a4ef2ba45688c41155549d613983a2a2e32ac456b83ed22e149be56b86df15b51d6e8e5875aa36f25a44998ca28eb7192422b86ad0c92115c34c864909061e0422b815324de3f9421f867b24ea1ac48db8f6f24ee44d48a1857d18de17042f2801104da0e6c1d2913b24fa1d6c939927f942e2cf464b5273964a2a2c58d8adf0e1649ca93ecb1115062b5c89c9272a4f700448b98dbf057e1d9293cc011042645ca93bc64922f6437a89dd04322762c9a8b9d173002149d6937925ea4e70d6468a52718e3e446a937c64907b549b610c832c9e2f075478b89baa4d72cf431e52698d5a115a916d22d163540c68188884a4cf27ec3d95265910a30ec67a526393f61ecc8b18acf1522323455e4d4183f23502930c7b322c62b0c5488d43157948e68b192391521497e2e9857ca4bb33d454951f7a366330c8fb521395922a1c9098ab4a4b71c2c6518c9d0f9a00dc15b84ed02f6245a92ccabf07ce2b4292ac54b160547863e8925523c1495e067900b06654956385924ca4a70cdc1895251816600ea741ce83159d493e566859d1585493656383e715b1492e1f68abc98631c8c8488e630022318482890dd1db23b244af834705da0fcc6184da5801e36944ac524987622d245474fa389663e8a909c2ed068e484a923c26f038d4916552834f15c1490e604905119ee4372920c4b30baa15f291fc5810b0617ac690523d80960de4124523b871a0e241598260a42b1e7490a523987762af291bcbbd1349120e3248482a46b084c19a523380ce04a40418274a463434c0ec522f85da2ada6deca571b7a275a5c4cb890f1548b62ce8b02a4571b4c16486d8a4532b145a48ab0a44f2b1c5038ab2a44b081c0e352238e6e488613286d4a43f04bc0404a139426459290ec4ff1a41486e3588456a4332af41f68aa6a41f483c90bd1351c45483e5658ac514f2466c5668a91158e2b3c1a9920e9c7b38f41c3521587620e32909c3f320fd484613786d4a41f2e2c5d6520998de12b4043920d0b0206342ec80b5241244ca906c125025e482403650fb866a) (q (ReplayFast.packedGroup 6 0x46ba03dd18f0abe25d403d8a2515222a7c54e8a75242e17d467d8bad06ba3c1452d4cfb92d225844998bcd22f901ee4ba807b175a0d4c1aa8dc516ff3c1452c407ba31e157c4b1896912c2208c5ef88a7117e24cc5e6807b242e33a42fa8b7f19f628848be8a8699f70ec474b83531f8a2e7c3e88bf71b122924506884080f725a44998ac714f22b241a9870b194601ec68a4975a28a258c4b4896110462f7c4998bcd1ef225d454f8a9d151e22c453a497592ea2dfe5428deb162d25d6909870b1dfe2d2474b8a768c8f191c4ba913518f23abc3f58a8915422b2c1d882e716fe24bc6ba845d1b092dfe4538e991e0a29ba4bac58712ea2c9c5678b29151a2a9467483531a0925d64ba8b1b164a2b345908a8b154608141a98cfb1f8925d62c3897516322c7c8ed8a8915422b2c4b98e9722a925d632383150b0e463c2af918112c62dfc4ba5181975a1e441a9854f14f92dfe4b1896912c2208c5ef8933179a499c5bf8a85162e2a745638deb9d2e3bfa5bfd18f16fe28945488a9f242e17d48be4b7f876226b45168a7915920d4c385917d0c421b948888fc51a2a172c46546478b0e191c5bf8c79964e2f862a78af096ff408c5bf8dd923021fac49a8b1b15162ae48fc8dea96ff408c58c8b1f15122a8455b8acb067622c40fc83f316fd191e3238acf16522a945f091988c8f47dc323914516322c7c5508ab715961c2c1d88c788c8f258c4b4896117be24cc5e692671ef249241d88e168af7191c2bd4fff9ffe2c9a93dc59d161549a62048405080e003c93451b5a36a2dba934c3e1080e10247318c611d8e3b2470a8ed918120d1c1729268971b17ac5c652698ff241fa2bdc77f0af547b620184010021430e6ed90c3251e47b454f525fa2da063c92d4c3d987a1f3a8fec469087945ae7828a60a26f161c24a857c9b4b04cc5b78f4f073a16148e88163099a16fa5c5c2550735247e7a78009073915ee3538b8b239647d42bd90dd0bd21e0c8e591f521ba04c448f8f990b020e747a781632235247e1f08403208645aa2bdcb8b23ea472c8fe857b0bd2496a2bdd1fd17161a94353867b0f0617a48e591f50af609cc0098da48af72d6436a86d90e1215ec48f818f0745247e2e080111db2003c70a91370f2e4a1c48f525b801e3b1a929d1d11f4547f68fe8b8aa47f1c2472c521ba3a242a28fec6a523f9483e8e58b5908f711ec29f5209a2da360a8e8c5a923a147f68e591f51fb204c48a98584a3eb45b48f041e7a072079a8f7cc730a8d47863918f9a9fb3004c8058fd8a39712cc39086d2a33b1f343858edc97172e2c35285d323250b6e41f889505b5464e7d1912297172e2c352912317161a947d15191895e004a80ac06b2029460e45d8b06a2cb376c8d8896110462f348b251818fd646ca8bed25b1f8945968d387cf1c2e45847e28a45141227141448b1aa2c3292450689c905122c825c5cb8b0d4a455e92f915398e614fa894cb1b15162c9456f8ab915460d64894513f853e0f7a5c5d0430d4a2e2c757ca1316492e2e3c1867b0d4e1a942d485ad00da161c8a1853f08ba31cc7578979130e1ecc4cd913f07c22e2c5938aa5190a2b8289fd03f2286117475789790f660e941cd503f8b0a04cc1338263007e11cc66c4eaf9982208c8d88d75164d2e2e5c58d1e9aeb2c646518b1e99b3004c09885848f7728445268b19151240fc58840b195ba0eec55040838106135c32480b10f752e566a98e829427153c577499b96462a7c6468ada8d471c7c59d45078dbe2b5a058c0b10106135c351850688b70754756415396122b0c8188ad48163020c50985ab1aea2cac7578d7502a6020c2bb8a13126e02c46378b95231a16ac2e084d7087e19ec324845b0d321ac466c8b270f02266a66cc5c1087e444c3c08cd89be715245764b95879e2e526bac083142616ac49b80b10bd617b43ff8d7500261cb46f9503f850e2ada509c08309ae174c2df816302c2019c75780b1003215dc2e0858702a610fc33d85e7226a192422d8a1b0d321ac40f4839d241e494c509502f8e16337a7d5c54f15d13d2e7a589789d5f02c40418575245631ba058d1cb0107020c05884390af931be2f285e9002530862ea85d900252dce7448b088fbb167455744cb8b3a2c12058c0830872132c05886ad0d46005c3ee499b8f7a388c4c388b523e9255e7118acc8fbb116c0348b730b05132e058877909951e363ee8b2916161fec57044cb81621a8c356845b00d6020c21c8c6f0b0604ac0a985e500261e343be84cb207d1d6e573855114d111363e6870b0eb502c604184390afa020c21c8017087e1134058858318de12244cd87c70c921e048c187e90b8219ec3ff880b0d321ac48c69201227e455a058ceaf0bce020c2268439091219242c1801716e6019c637899b0162170400c843f0cf6308434c86b112ae07a48c891649843020c22684390b06005c5b9864900d2116a4abcacf165240bc1d58ae08f7b47843e6444d810610e40a98c6f12ae11343de8b838ba62cae3f88b2715ba1fd458347f196561fcc3f88ad496572c2c3fe8ae0889b020c21c895718de054c22687bd8bd62e0c009444d81062cac035843912ae19248c0848918de10dc00c8153089a30848c987290cf20afc3de876498431f1c3a18fab0cf12cae324845b0d321136041843912ae19243c0848902a6) (ReplayFast.packedGroup 6 0xf845598e0b14d510c64918bdf086105365868d2d0cf6157c0e68963029a0e0e3c08b1a839b17043c5834706ba2acc7098a6a829b1b7c4e28a450f3e248c5ef89391fd6285c67f8c9705160734261814d1076016c44888f707062e74364871304be0eac56c438389d22322112c79f036601ec35a867b0abe1c2c6ab8225134228841c187cd130e330465188630f022a2a431c79f0f9a261449c8bdf130e22d466f8feb142e325c5ce84c3051605342738e0311910e0e3c085c10e162a2c410892f1a1e328a1c0c96312d225844918bdf12662f347f58a1719fe325c65187931f8a0a2c261814d1e61089669683810f020d1c38582250b820e0c514886314a108961ac870b0f3e1f346858987044a22d47f58ade87070d1c1ac870b0f3e34b423e855f10de24bc4c28ca31f8a2e2c490892717320e0a437c3470b820d744918bdf0862389c55c4431942e0ff62998cfe870713b41c182b316b639342178465093e238c474438389da00dc0bd80791086233c47583fd08621194437842f07061b2a5c5c5c106ba32741128feb1c4e46ca431c8211a010e063c0878b12c22f344b489331946258c4b688290e162f2c3cf83811a2910c6276843108c90e067e2817b09da248c5e281f503f207dc3858b5d07c224e401a879f05f2157c1c08b3f012602545188a51084e33d436f83a5145a2e2c363438192722f7c01a879f1d0e2384431837f0702325c719486391c6222c4314d5783661e0403d8a83036619ec2af8d5706ba29a46fb90ab193937de49989692159355e5898a0514821c2c3cf8d2d175a34544b4896112662f3465191111dfe3f120d9c07b1a5a19ec0d987ab1bee292450689c9161e2c5c54f8a87003a2b6a650c1d506a61e2c4b189230c82110c4b48933104a00ac4538cad1d6632843b78ba91aad00760ea83530f16258c4918641088632b4262896912662094015896d105225845e688a71e061c5400e83f11fe644dc377876f128a394c41d401d86a620fc4a086ef00aa2ea4175801ca26f3fcc3778941128a20fc41d8f9f20f70ee42104f0383aa0d4c3c589631246190422189691266209401588a7195a3acc650876f139e355e83d8f03060932861a9878b12d224cc759865d0cbe25845e689631a2a1f3c276817b1942355c7438e069bef01ec0d98d2d0d6a19ec89b8a85153a2c3465686dd0dc62a745428353161a075456c878b12c22f344b188a7124627145048a450f3e45f438891550fa20fc46fb80c307720c228aac7110e261e2c4b6882912c22f343cf855f0f9645547cf85cb08422c0c1d285ab10161f1a8becad90f1625845e6879f1a2a347c0bd83ef22f946060be8151035545f62e0855f22aa172458191658b56202c62c515594122914721514785ca238289bc67b226d218e4318003093e1b1436586e31e9945167a686caa26f46c44b4893319461174385879f1ada4a32861d1d10c193de65d68961179a25a44998d150cba2e7c77fc4ed02f6390e2a589169a0324bc4b18985193a1e2c7e281f1066e340264ac1d51fd510ae5418ccd156106ce8a1807b1a5a19ec2af91652362258c4b48923127224cc0d98a5116362c4c5908e3315be2a2c93991951546327465191d306fe0fbc2dd8cad09da328432086e11116238c2158f4d093e2d6a410c93917be33fc89b8b9c836719ec03d8ddb2362258c4918bdf114e32544b48933104232740f891430abe06cc8b283e1065a0cd4073837c891b327465181f108ba0cb419a837d01fe123264acd2d161e2b6c54f8a871336451c1dd81d50a7314e41844821953a2b6458683bb192906ce8d88961179a25a4499896312722f7c49191651a5a45c48618d53251e4a048d991470f263fac3e586df193a328c67f8c970856130c14581b3173a1b1c276882104bd37ae0758469007d37162e9864a99f7153c55f4c7986b20d6c52c4c31958e1c2c5644913a4ba2a4203dc77f00f5037e06f803a9037174c40bc53f1c26150463989f70afa16142d688788af72a5419f8aaa80f701ec3528c7880f71e0c03d42058252160203dc57b00f61bc435286a70cf608145768acb242e206c5768f05102d206e56592170bea2a841738b2507622a2458c8a11139a45bc8e5855f156e07e41f9833b1baa22cc45b8cc5114e22fc4998987175e0c0c8d783870396029412a8b590daa1c2461886630faa059c230845f0ba2206c48942058af601ec37891cb0d4a1a9c33d82050fd6284a323c3b105ce0e1a102ccfb159a2a2c5778aa312ae08141a986471c8533ee67d916f1b8a485c2e98f051d5e37ac38486d3096a31cc86c854701da484401d4eaf8aa629626f5ceaf175a25845e687cf1d2e37ac54a4eaf86a60d7452d4deb9d2e156c52d4dc5957e47ec782855b14bd33ee8b7914512c22f346e28cfb158d371690b85d31b8a1c248a986d29b8b1f3c5a48a771d2e2a3a67dd0231bb245144b08b4f12d224cc53c8aa703f20c8406a8cfb0e121b4c639854299f7035468a86630b8230924bac199112501ee3c1857b0d4e1a9433d904300f5191e2ad8f0514e101ee03d8b1d164e2b3c5948b23151a2a9417383b106a62e243c5896317be3dc42978ce880f7463c2af807b14a22c6c5928b2115162a8c4ab83530bea33ec3c5407b8c8e463c03d8b19163e2a245508acb1d2e485c1d88fc50ba626142c088bf0222))) (q (ReplayFast.packedGroup 6 0x19ec24284130a9606ca209c80f00be0d6468a84130e1201ac37a84ad0a2a212e8998765057a1b5a1c1c3830ba6212a209c61912d224cc6fb896312462f144b08bcd0d6e1f446508cdb0825212e03d867b0f1625b4414814d0d6a000c42588cf1b8a1e5c56f4dc58cf61e2c56f8961179a1f441f08c270cf618644b489331bee14644a4847d044637145078e431525233e33d86190f1625a44998df712c6248c5e2851912921adc77f8cdb0826233a77fc67b0f1625a449986191bee258c4918bc50a32252435b8ca10ede1e5c00e8aa31dfe41fc1118ab8994325a449981f70c3237dc4b18923178a25845e686b7184e1f4411284139dfe0074551422597be34044c8400380f6053435a85c1044a000c8b292550b8245948f985c122ca19ec2098ca10f15104e2e083530f02104c7118a911b2e0c3a650c5c122ca121465041cd8a960732650c67b0c3225a44998df712c6248c5e285c122ca1bcc2a587811c462a645618ca1061e1c2479ec26b0da907363c08a9883671e8c79e4003844a01ec0a686b50cf6000c5428b1b039a495456c83590365252637a80831c0d06ce4b08b4f179a258c5ef89230bea1e5c4e28a09148a170435b867b0abe30bc7bc822315664a045cf8bf7129201d46c785d10ee606cc488494992c22d3c5e6896312461e5c48b871907f625243b981b38d9220d2001c22500f6053435a8003151647cc2e081b30446392453b41b38bea28844f289a10cf6157c53d816f8f1625845e6896912661e4c4b6882912c634045ef8797185e3de40d9883b106a2fdc44d8b3f05b205bc2124f798dd60ef46c342238a323014076910d173a1bdc3a590c28007170433d800304461e2c1a3835d1ef1088e001822500f6053435a8223068e0d742e08f798a963c0e5578e1314cd088e1118e038a962b525cec53f0a8211b423480eb24224702111c80f230a088c242c54b1479088e33d85c10446121429f4b8b8f2e17242e58b3f106a23262d183bf0f65088e4b1892319b634043cb8969126607dc30c8df7178a25b44148961179a2f7c2e0855f185e152c41a81b3173e2fdc3848b3f02de109421082d307561d9456186dd0dee2ff42c390a88007089433d800300be088c3c5400380f61ad428c82250c3217040a6867b12c625b4491882917162e7417c8e071c06000c56f8eff06b223220fbc1f70e2e01fa77fc3e11c66390e79c907c919318642e08e4311922ae2467c96d1052258c49188ce9c9b131c31e4e439e0a389e2a98a709c07212c6abc3591461212e51880950126380c212400392c634044b08bcd0cf625a449987930f2e18646fb85f50abe06cc3e78bf70e12245c7cf800307070d64111c34706ba45ac55440038b82059c4b1867b0c3225a44998df712da20a44b08b4f0abe0e0c6ab892319b619ec30c8df7178a2f7c23e8c2f084a108441a8833075623a44378e2511c2212c050800308ca1984111863f0dba14fc2368469242200fa703c6f5095a16a426e4e03812a024c1f083e7084e28b41d2839b1ade0e74135813323a23fe44844cd792da20a44b18bdf077e335c3d94d0197be248c374907709862ff25cec67b0c3225a44998df712c6248c5e288250d6e2e746808aa3003a2b7a680c67b0c3225a44998d011bef00dc01a86609a031e5c4b08bcd0abe17d40d98bf712d224cc3c98b4f1bb60e0c6804dc58c32258c49186c919b62f144b4893317be07543e28641106a20cc41b844311d221bc7128e07103134064b18923178a208c6808d5795523c14691c55314c134061448a8f1e0a23e20d9c61912c22f344b489330f261f2c0bd807f0cba00d40d94b9d944a0d4c4c042258b8201ec0a686b5161a2a0c1129165173a2b14669c7811c452e76379830f04d60f3c5ac8fed128635bc8e591f50742061c008430f926e42a2112c67b0b820c3c4b08bcd162608943c2430f8f16154c1a38a691c262ac2112c67b12d225844b68933169e20a4112917f0f2e34042af8cd3061e2e72680c7170f9e0fbc56b430f8b82137c5fb84f109da0f8433181f103f22ac429f8b6d180a0cb4234803f01da0c3c9234cd38ee61e5c2e081671f3e05ec0bc87cf0e1219641928ad715620d64210853f075630142368469158a03ac01d826f22312e762fa8a051482245a112d17f2162157c33d8a41140a17d41128b9c85af0b5c7fd4b9d8b8223245588f051e2908964b4893304491f161e187c48863183437b91d0844b1f2c0bd865f0cba07dc0d9c4ed122d053603d867b036605341128430971719ec21f8cd3010510c65438b17161e34b43c0843112c22f348a18b8b164110c63c58dc508612e2e3e887cd0e2e309c4e48a0d1492258c4918bdf19b61b2456d8991985e3ef2112c14d162e01ec58781b31a5a1e0411248cf9fe62642112c67b119e258c4b08bcd22860892467c5c1150e10c43c5422596422a1c33d8224919325845a78969126607e43308d23064508962e0822508630d1c1ae8ab51c2629b2112cadb12461b244b489330f2625845a78cdb141a29242af822517ee0e0c218486f800a07d423286608d931124374863c88632ad45fb8bdf185e27245068a49106a2cfc2e58b051e0a4a521c1c1f9064605e47214225941a29243e58f78829b1e7c0d9807b0cf608945428b0d029a1b2421883828d9319ec4b189850f161f4419b834706ba) (q (ReplayFast.packedGroup 6 0x3a4b8c50b095a1b624acc4b5239647d466c48fd80da3ce40b083128f771c245cf457982561612285d11700d90e2e2e0807b00060e2c3c241dd854a3fb40ee848d8a9e25621c5c09b24350e0e28b8e0681370f24170826b03c60a92001c07b00062c645888a8907061b7404d86f3163e1e7c385838b0f9a261c45a8cb70f750e2e04d83830e0a24dc37d86f3000601ec2e088fd04c304ac2c0409b800601ec588867b0abe2c944c8800301362b2c592807b07061b745888b190d6a26fc37a826120662b72130c139151217045658b250c32293450889cd08fa19ec2468b070b92172c610838b1bea0982246cacb15ba3ff44b889730b4a2f342bc409b80062c9403d8b110cf6157c4c8800307061bdc4df807b0d6a2c645888a89164a123409c87970dba18645268a11139a11f433d8539160e026c2ce8c21071625e44b9897d106a33045e6891d11f607dc613850a8a73174c90d448d82721b7430c8a4d1422273433d85c124362c1c2e485cb013630841c58979106a33040fb8b3e8707000c03d85390706123447ecacb15122c4456e8b19163e1c2c67a8987115226ec3dd448d80062c641c18b1f0e161e7c29c8083151201ec35a867b11fa342c3e681f9130e2adc6608d7508ba2c642468b070a9a2cdc537498b91f6292a246c5190f0245942ec85d51716123247ec5c100f6000c58c8383163e1c2c29c8b1115121ad456e8061156e45948c14383800601ec35a8b190a7223f45448b1115ba0e0c5658bdd0f771e04550438380f61ad400185390106233c3d5837f0f022a844c587bb0706063c20091cb24b5262e001853900f61ad404188cf0f022a841bf87ab0f76262c1c147bb951239fc58881d515ba2c6455b8fff0f7607e41728d9911662dfe4538537060923f658885c122ca020c1128b070b9617245448a4d142211f433d8add16fe2b2c5ce88fd156d2e763d1861903f2350403082ed116622dc38b88e11266210c28f8c1711d611925bfc30f079e09ac7f6895f1ade39644c583a10262041229cc00300f62c4433d855f164a14e44c8c99110c72c6458f870b0f2e29344e688630f9a330c6ba499180f62c4459285c10cf62c6458f870b104214fc497845d1ae9262e201840124b612cc39091df0dad23f62a080ed221a2e722ffc1331b4a2fac1d185e904e2003a285cb3f0a163e7c2ff45398a7201ec3c248f387de264229cc00300f62c4458c85390d6922ee45d8ab690df21e42a0484b83e20cb2130c7970c32098438b8fe303ed098659f884311d609821c5ccdb0dd62dfa130c88b0d6e20d409c8ce5076a16fc4bc89730b02330445e811110de09841c54539964a2a2456e88f30a722b2c67b9031130e16746628b071a822adc2e982228a732a245928add178a1e5c30c847d0cf614e4583859d184223f4721806b095a145442587090e421c8c3e6925b130a04c45ef8ceb0739212e407884a91fb16743cb8a4d142227341f087d1130e26144c58cc117be24740fb8c2f00b620d447e8a4b09be1c540308ab718c3100c5c5c40124b5292e59f850b032e17fa29cc5191292390c29c85d524bd23ce59287970106170447984ad0a2a13742c382250b0a04445258acb07ce0eac442926512e61c2445e86d704aa0e2a525cf6f0266257a479c5c1164a2f140418619149a28444e6867b11e62c1c2ce85c90b9608946108b8b14962b2c442897912fe33144148d411aaa39d2525cb250f2e390c6308a4a97172f144c3898519822f7c0fb8b8a98c3293450889cd0e121c5c59f8835027201b42df8e5916de257a610c6e90d922dfe59e809a91e7170429c8acb12e2169c2d2857911e6261a2bcc3ab07ce170435b8797149a28444e68bf70f9e1c5c5bf88b30af12f1666d8b3d1ef12dfe49188bf19b620ec41a8891167e05d41c58fb1071125c656583ab0b82499c4bc88f3998a15e66a08223156d14e679c853916de3fe42be895f096609cc8fa83a102623b1a29cd1d104d62d647f683a112be15e47b74225896a47f20e8c55914d505362ac8a1c8133024c04a8424803b393c5844003829a01ec35a8003003a2a14586809924aa1bcc2d5880b0f0245943e38a9d0bb217541d288af18c247d45634099813214544a4925481332c6c33d8ad90f2e0d6402f8d1312c62584563892317be229c5e687d107c241f41d28f391b0e1ecc54e8daf03aa14e4320401d800601ec0a686b5013200748bf86f30b56202c28c91650f8e17642ea81d10e46424461080111285007611291f3044a19ec701861900be258c4b4892312662f146fb84850039233e37984ad0a2a16bc26e41cd9c462b0a00ec6190f561adc00e81cc882712b428a84dc870741f46cb9120844b1bcc33d85ab101614643c091650f8e17642ea91b112d225844998bcd03a21c2439190911c1e1f4c03f8c2100223b241f081f921f625c20e8c7650daa0af414d82e28133000c03d814d0d6a0894589917f150619ec2fa851912922b5c3cb8a0514821adc1ac8d130f163454562896312c225b438a871717be229c5e68829185e1f441f083f1167e20fc479886920fa0e9479c8d870f662a6c2d286ed03a2026418480c1034108960018383151647cc33d8a7b144227944d082251c920d6c5bf8a76844b1e5c3c58d1512c6258438a871717be2f347bc82250fa10e0e1c18e030706000c03d814d0d6a) (ReplayFast.packedGroup 6 0x286c3d7844712f22bc441186b122b9002613589591cb23fb44ae400380062e0c004402f857a1d92004c461007200bc00187e900f62cac00485ab0b0215f40aa8c59036100265888781154216ac56e83a51632186433d83cf212e0f445b78fdd001215f48b2895f072a0e4c09884a50d6a2bb40088207048a071c2238ab7039214e632088ab146d118601c84610005149e172879f0c32075419d88b109c705bc49744618fd22cac2d587c70e9a1bec2e9846089473174095847b858e0e72230c5ab1a22160221ac2e7113910c6459831c805f000c59585d300062cac01780030fe61fa462c8f1884c3004c79d416f9246229c71a88e0805f000c0178039a086000a017c5ab1655000e0b780030d622bb423d867b00f6000c358802f007205bc21a8aed162234b41308acb16ea2bb42238b1f0f3e2c645268a11139a202c3c08aa105ce128c4c38985116a330445f8431141635d436e84611dae39ba251c70b19ea2b72130c0030d6200bc0b7843515da09845ba444591123d32130c261005d10d621a8aec82df000c0b780030d623eac2a78039088a19ec00186b1005e2bac3c084a30f16205c2bd44a392c22f3492c8fc4888b00bc00186b1088a1ac47d182619016098437d87c71e22425a23fcf4d192105f63cf8d708073000c358817d15da00e423dc5d316e900e600186b102fa00bc576854900722c1a0bec00302fa05be358816e88bf425c3e3417d805e000c358817d1f4511162d58fa2886b16ac5ba4431924623847c78640856f04448d44205874e0d3c20f41dd95860b9c54c417d8de61ac42d5880b056e1f1c8e581dd0b0205540368295134e1d14391861302fa47220eec6f312b20c3c1e782e104d6077201cc5ab24823fe423d402f80f619ec2af802f00720814588886316490e2e0a3809e840b00e401780030d6201ec5ee914314263eac8ce89851f463b742e9870b104100e635b802f00f6000c358867b0abe00e44e68a11149a2c645888aed164a18643cb8965040a2a841c589850fa22bb45ba8aed0aa229bc7828ffe8717111c30c892317be2eac3648f350f8a073c419883711e2389425188e105d6206422f8434840b2c9430c820515961e5c3588aed0aa215245378b071e0a2adc50382ed130a2384293903115b9081604d86b115da152429c8b06807301ec3c2854f007200bc00186b10cf62afc10289871046308215bc5171291081667b8ad08073000c358803902df174c7d140398006026c4a5402f80f6000c358867b0abe00bc576803916322c7c3858b11164a1b7c5268a11088e1524619913d142e13b40bd8921122e24b415b8c9c808316843748bfc807300bc592879700f62c4458c861900061ac457682210cf6111c10280391542010479a86eb24d501064e68a11149a152456582e70762111c35b87970c32157c0b7897912e622d42dc889f179a22f42228bab0a42147c0e78815103a206441788fb1222224441b84e32476044c2a885d10082118423f416f95960b9c1d884470c32499c2c385a502de1904490892b113a2414297830682df29343e289cd1066222417383b10d6e186450885c1039e389444f88c11cca48ea01cc02f00061ac457685c10a922c1c218802f00061ac457682050a922c1c2e080390eae020c8e8816e807300bc1028b250b82000c3588067007240542c0857d036321e48f740398106000c358807b16222c6430c85c10cf600e44bc897319822f340338acb15da2c642a8881714de2adc1c589ff247e2d2201cc27b05f22b2c3588aed088e1e5c52689cd044219ec6588ff915ba00e47fe8c2f12be1ba441d81b11cb221dc38481d9228233d2102c02f00061ac457685c10a922c1c10284318e961d342184205840a486a1c1c07f056e1f3a102c0030d6209ac907409b8dee026a0b7c38300da05bc102895e9963161c4428adc9943454c2be43b38dd60ecc6c34381921e0802017c07b00061ac45ee807b005e000c358867b18420e045094c219f46439c782895b237e3c621c0cd2d0701252e3588fa324a6455a1c0c96312463b7436f8645102628d41c08ae8810b021425c402f805e1bdc3a6874b00061ac42e090c31f4524263588fa291a3472c246c8d1002100be00186b1005e12347d1475780324162246c0830b820e0c8e8806d040a17048e88ff901060e0c03686b1091a05be0b791cb242206943ab48d18e464842017c07b000600bc610481b8b4a251a1c5c4b5087a32c45aa42a5958633a454c402f80061ac47d18003005e1ac4509402f854a01ec001802f0f0904d609a8580805f17047fc85f505c219ec2af81e3007200bc72c816f8e861d1430640398b024904097800f21224882017c2210072006c4a5802f1212234401e8f9502dd0a9603d85870f0a0e2c2e080030d620a944b98bcd19f6439c40d895b16921c2472c89ff052f12d414b49ffa38203842a042a580061ac41c5916f1426078c17080670b82442465082a5096a09948e589ff0b0a2d54009874502fa1852650c1e305c2019c8b785c122120a9413482651942330c2c284b318e6003c074854499d72b1c4428ad8998704bc8e591c8994324540408085110a30221c5c5c100061ac41c586f724363e8a610c6b117bb153c5734b9d895a3dba5c5c4ad14970584036438b80061ac41c58fa292cf16744b3499187c20e8a18bcda5062e)))) (q (q (ReplayFast.packedGroup 6 0x354c1328a7115be38ec55142659aa6408c931916312f225cc4bf88a9113e2f3445e88290a423f147c987cf070e0e2480782650e2e3c1c72a89149bd32c045858a9915022c145578dc58d02149a6e1cca50f29330e5638cc316351a1e3438a829b37397c56a4d7581d63dca6b8cad7158a2a6c58a8b0114d20f9c71d419f958a2a6c58a8ad716021fd40cf4995932a36626aad00b001e0562689c1cf126d344608890929a172b345948b0914e22b7c5518e331c7533769148b14999f111c5784cc7895a16a42be4cc3963a2c0c658c7ed1c45329e6638322994b1d643568b8397061502614d067167a282a610c54916112fa63f7905297631fbc56b4baf888e45225cecc05170714fc639896e96f3385c5524a1b95d61c2c5784997a2722c524b8cb8f24b51d6600187e90eb125be2be8d9b0b09259e460838892bb0bb43ce83ab1ffa0f8c87b4959953e322c56d494b9526333c530494989fe12e24a1c089234124de20f8421055205a473049159762047a488c54d14b9130e2618e4c92132a6c30c8a9c91fb18843d348638a0641922e8c0b3194e1614266858087bb17443f14295934e0a541ee45758302062c0864039895a2de2001c003007215d20f5c863163100e60f580390006201c58386a51be523ee2048da50101233e9168cea902f06042074647899a16120f5c0030aea00e435281ea89131e7432340398006179c0018f89000615d400180390912101c204925b0e56201c5838549102e2bb2244c48900061ffc2ba48ab8ffe1c7c3ef4743937e472a244c0030e86201c244474380722c6400185eb0e8635a45928acb0f3a2b741d58b070b3a1ecc4bc8cc50fb6152457686b11512350445d48639a822ada3d3c7a70869208617688e0903b0d4c4e54039800600e42bac5e70ae900e600185e700061d0c01c81eb102f2d7c6b48541080e3b6c80543198cc20c6444e44cb89962c820f5c1eb000512262448d92807300e43acc5eb00051d5e20587e08bd7437c2f390110a811746396840d1db115d67c48489a3ce179c69d40398072000c3ff88070912258c5ef850b23091226403867b09123e8a285d18f0afe493c89584cb0dbe3ff48338ad48913154c35888628827458c784403980061c7c209803888a712d42444265975e114a01cc0390d62000c38f81d303d7201c7d140838e3e074a01cc03900061c7c33d91b112c62f7c45381eb0106099449b8b770daa40ac468904a84cb00e43c24083807219ec8d8896317be229c0f586b50106000c13287ff119e24dc22f4265807219ec8d8896317be229c0f5800324e204ac00185e700063e245f4926883d7000c38f80671cb2142c0f587ff171a1f7c3f085ed04ca15d43e38295134d09968de8e15002630240079051211e26ec4a141eb8006205c285871f1cb207ac1ec8265171a1f7c3f085ed1f8e004c007837a84cb000c40b90150a160f6438f8e5903d61d6413285d10bd617b476c8013241517467fc8f8906f63a8466e450b80061c7c79e403980061c7c01c84138e96074e2f387de8073104c03380030e3e1b540e9875700d200e428588d10bda48342c0450ba466142a209c81d08261d12285c5e70b01104e40e890900061c7c04180390d6a104c0368e5901e2074c40e87810cf6218c4b18bdf23961b4c91184b50a160dee4b7896706f5142e661800f0bda16021bdc915110a006a0e9c039103a000c38f837b00d2019c0958e430a162dc420486d304e646d425a81d286f7000c938809b0072020c35a841300da000c40e871f1cb209ac1e485d116b2074a01cc781103a00e47d1431381c200ea01cc81d202a000c38f86b1104200e4455816102c6472c36a86d3132e15d4189837b1f12453482540398d6240540018039115601a40ab816311fa304c1bd48aba02a49c400148218d62207480a80030e3e208436a86d324e2265c2ba816102c60c4c7c4836322da40642a0487795aa221456148638f16152c72485e71e052086001871f0daa1b4c13984b50bce27fa40ec003102f201c38f85d70fbd1ede0b581a08e9b32947e247458aa6152c53345d184d63fb22dcc2c5038a087a2d0c7a31bd115ee56c834f153903361b680cd0352367a0e8c1d11605118619f8c92848b09cc0e34009869e296a001c00324020022111ce25220e20420f4c45d182d01ee37a8b9c807307a40e18970801300240018b271c722c2c8b28be08013000c03d8b15048a25e4004822300710e4e0f88bca84472ca482183a5192e2c8c593822307261b7415187b7243649ea1c9cb29074a325c5918ff916de25746e188d084472ca41d28c971646161c0b187b3137e25641118f39099a3dbc614895c84471dbc33d8aa5248a1e2c4b188a70a9e0c0457881d50d622a32004c009007301ec0018b1516522b84821824512f22b3c7fe8d27110a2c74593859d16162f8457086b1151a45744b08b4f1a82088c55d400980f6000c122897900120e4c03d8003163a00e48218b150c3219ec2308b291a4e2c54593867b0d622bc47f08c2088c314cc89d439396de3fe44ae82731ade0e840c3812b137e2342004cb2920862b845938587007222140048ace848b410c03d8003162a2c9c411915d0d622f8201cd04300722c9a004c0091d1506c613583a0801316b48e889bf001209ac390872321ba04c41d0403996522c5433d912d1a4e) (q (ReplayFast.packedGroup 6 0x1ee139901d22321c840088131074201ec79c502996362b7c5898b291516018455c5027874a338a80ec72304e24462681c03900d9033e067900b1a06398a80ccf4f04ed3e5617283391f2a30aa2f6c5ed201f10243f14ffb85ca227a47dc409026249d404385ed11f63f8625a8cd89b1b1e5c17283ed067230ac6c6831f0f9e2fdc0548de29c131f443e683e10e122d5a615c79705ca0fb419c8c2a8e871e5c70491268af312cc2bc8742894747d437b89bf215236a425141ad835a056c251498395c22aec19c82e507762c5458e8a8d22ce260c36e91f49fbf021c09885810b0a13346d490150b7e0e840b083171fba12e400c82769fbb12d413980809f9f1e743d18b289bc31e8c1768de09f8f3de48284fbd8f3a3ff48924fb186ce43ba7cac0631f0d3e3e357894898ab2034356851918a93e2656b8c8314d135163b38d450ec13de62058f7790061cb43f04f3d8a5e0c0a79dc6f122d93cd61d382e7190626ec52c4f0985361d92781c98519e9368628c8da09dff20cc41b881110ea02ec18183070696076a60ec3e52351145628a8c1c9ca31fec71a48b9877622e2479c7ef11e535d61bf8e509a2f00546ba4d018fd63402607c5e9232d2dae2058d1694af063c5b546798fde3de20e9c72f03a63f7c60787df0be2295c16386db22da133c51f903d0cf13b5e3d0902c91e71e5c4794c7f8f4a31fa18bc133062d018e01a80629ca31fec84f4db1812a39424cac339132915fe6d8857e878f1a041e342db812a0b6a5e2c7ef17893b260118f769d8f11dc29f4ea18fde499273ac7ef2061345e39d8fce96d7021c68b46cf8d9e2daa737c7ef206536d62f78db48d831fbc36047938cfa1e4a0fbc68103ed3996310911099df1e646774e618bce418a511c2e7144532661728c989cb70b9c90a49df93be3fe272cc79d22a1393e2ee90f49c9b14648134d4d843235325cac37f17290cf62e9833c96670be45994e498bba443a71cc08b206d267e3e4916e887310e44cf405d8546017271ac2e70b3a1e747b18ce89bd7024c04a84269bd31c3c0ff914e9bbb1bc48e54dc38a8237ac29f40b38ef202ca6cfcde9160535c618187a71149354e5478aaf1cb62972059c77b016535065578d411501349612e8c909a231c2c7b889851a3d2e762a68ac2843f094c12782df043d274e1b8879492930dcc3ca426587ce099248ac1dd0686296a402c9430fcd0d960ae8190854b203428c82a50f290cf62a0853f100a4042132c3ab05ce22e2059c265016620346528541173a1464152c2a50c2a18340ae817f03550a96406851917ae1834081902884cb02cc4068dc283bb0ce419e8a6082a725fc414900c826b0bb47ab8d40816702cc5c9872d1872200c5c687e3026a061c0c585850b0213344a4843b179104d60078013202e252403484cd026902ce0a9878d01660a941328b09137a280451e8ac316162b541f383ab06ca2a640ee8e2311720dcc533436596162b541b2836f155e2a046a088b31a221602152c3370f1a2c6c58e922d249a33ac48a89fb17be384c1b890231c3e2aca132c0b30f1a09945668b1316522b7c71982a51546255c71d837314e10a9630c8acd06ca0dbc55c8a8b0d0235040fc88b71266343c330426581661e340a982a504ca475c2a6837314e509964fd878d0b3a49844bf882912f2331419b854101aa09945498a911a4a37f44e942a586ca0dc41524c2b913e0a22059c0b3161226f45008a3d15862c2c56a83ab07ce1df454c81dd1172299c7098aaf0a820ce406a8289198a326245cc34d018221de6ee828881671e343be80b3158e2c6c58e922d15b249346758a9d05ce27ec2a68bdf14d6384c55982b78672387a059c77d0f1a054c0598acd16522b7c7198aa305ce45bc71d8a711c262ae419c8e1f0b0222fc15b453181aa22e2059c9fb0efa1e340a98ca50b3a49844bc88b50f2a150429f82150b023fd42be8b831afe02cc43c8185087613ec8e080690272054425c88d10a621b743a88ac5196e124c2a68a79008e297a152c54118d216020a9c2a50fd2161c2af8d5318562c245008a3d15862c2c79f8ad502a621dc1d583e724ca13c44b98717117a35c43be81dc9ae30e240ba89169aa71fa42c38b1b163a2b6492689fb042a40242a08e1301aa22e45594c2b854a1fa42c38ca50efa1e3c10a8b830a7e150476d846912de133425c85bf027205840ae8531159e2b3455e916f24c20eec4bc88a90a9a297c7098d9f154e466c51b45319c46367c6b88e290c3245bc71c8d531c6a354c30c82e70d6e157c93091bb12f225cc12a889f179a22f42908f931a1230ac08f87090e2e218436a888f0dba3c1c2984e398a8203ac07691c1240e105451f88d107c20b7c12586dd039214c471ad1ad15bd14c6173926122c6407c4bc88b51152190c298830690831a047f542a5842a1df42c38ca50f2a0cdc1528cc306e62452152cca50f2a0cdc3c685870abe150406a896f099a16fc09c82651612280451e8ac316163cfc56a82a502a6458c1f3926512f225cc27888a9117a2102132c3370f1a157c1328acf159a2af48b79261077625e4454854d14be384c1b99023203a0c02132c3370f1a388c1b983691ae218641328b2915c22aec74189fb117138565688e078aa2298248ac78d158e2c6c58e8b0315b249345358ceb1eda3472132c78d22de) (ReplayFast.packedGroup 6 0x22e637891f48e870da46578a3f065d17fe4528a368af31e5c61e44cb85ca287a251cf9f0841123e172833920550dee0e681311b4a49d404041cd810e02247f0419f9006404200dc01b0bce02cc3bc877d033e200c8f387e2833f02247ef416f859a1b6a069c9c9141a2924449407d9382281452088928037006c3bc82150efa1dec3c6807d01a6255c711819f1986475c4fd8abd154e186484f40d3803602cc2e0877d0ef201f406990230f1a1dec10a85e90bca1e1c1b981cd1a5a123c285837b02dd123e8c6878d12f225cc6628bcd09450dee8c68b291c662b7c8ca8ab91db23f0419c8cc905be123a0e6d0230f1a157c35b837b039a2c6a1bdc0d30f1a27ec1bd88b3130a128e50792431d062b8455d918905be3664247c1f11a9d0dee4fd878d17be22fc89392630dba161c92788d108a62e54244837b04aa424436a41cd9652421c7198acd15be2ae44cf8a0f0c320e9c19c8de1130e26144c68521115222fc4148e551a360a148d48d13070d01f63bc878d0efa006c05985e90bca073403e81ad81ce0dac0d641cd8ef21e343bd877d042a006c05985e90bca17041b4848f041a0cb40e6833101ce47546858e1b0a1507361f0848f0f1a07348ea8d0b0e8645b2247c41524ad098616f820d04a1073607381ada05a382a0b7c8cf163503be5618d4115a9034e3c691d51a16267c45c8a0f130a2f7c2ce926280fb0734711918a803701f43bc82150efa1dec3c680d3035a17042f285e901de006c8a190291b3e113461d8c6e803717a42f285c1139e006a077c9831651006e35b837f18ba09843cb80ef0b3a398c2ff8aa914f62b5c00d82e503aa0cec30c86811c1205bc4c2426195be406c2bc41ad81a61de43c6877b0efa0854130807d094614fc8a190532052367c22e80f122ce31bc4bc8cc1035a2b645548a7b15b607e460041ad92f222d4696909f1b1a2acc53b8d551569034e3bc878d0ef61df410a82610d5a01f48188049035a450c6bc85c120c610040698dc308d2123c21f84cb163a2b845468b2916462c541dd8d3289972dcc70d84cb224e0eec3d68adb19fe2b5a70dc973179a40240be8b050a9a29b26e1ced313ba14f491a4d798ef61df43bc8dc31db63f7c8f6927912ee40e40f741ad835a418c2514d338d0249fa637c59d20cd11ee23d83a0939f12d463787231fa517fe3cb85ff001e0f8413887d1204e3fb2112cff50a8208941894579963627445518adf1516294455c913116260b940fc84491f0e22cc49188a7196e394c4e78e1a84c301f43c38779042a1df43bd878d04c215e48a1907d231115e61bf80d10f1a15e42e085e50bd234cc4c1c98321b934ce1bf80d11a6603ba130c7790f1a01f481882612286462469a877b0ef22dcc10a83bb099625e445a900921262a045828b011aab1b7c65b42618efa1de42bc9063035b10048f0410f8ed21d7c16182e281df1e5c56a8aaf1502471454c40d196262bbc223913080fb098403e8b0b021e42b40778e290bca17a4068410f80fa2c2c13090b11c5101f63bd82610efa01f43bc90ad0f1a450c07785c10bca17a40688e89117103463be8373008e355416f81ad1a9e35e408782c501c2447406840ef8ef21df40778edb0a7e15041b98fdf08d2038480589dd05be081c6a74e899d1234b42ce90f715b22b5c8178adaa1ef167487b8911213e1b04604c6df153d01f6130877d0ef208543c690ad216222e425185c10bca17a4744807d181247848fa83e10e85128e2518edb0a823f7c80550b18ef21df41b980472162128c76d8fdf1aa942c602385e50bd235548f082df147e353a856c369215a42c47e88edb181f03b4805407d8f2e244403e8c3484c346243be826089971ecc6c384cb0dbe44aa130cc0f0ef61de43c6878704c2450c10a907d9a5a41f456c8ab3213e2c6a83ecd2d1f8241f469a909f85ca0eec1f683391c3e2f7c45388e11e7a1eca83ecaaf0a922aaa6c6c973179a25e466289c1140a29046c68ab09f8327448438adf15722bbc5288a15232a2c8433f83ed05ca0ce46648e1f02de23840fe8923114e075c7128b5d1f81419e4cd906720fa2b5a130c6af0ef21e1c10a85790b8217942f48c5d04c20dcc84f4c5d95b22c6c9168e6284c331746998ad5155e09841f691f50e871b743a14d338b3a34cc731c797191a25cc5e68c350fa2398c1f091e098bb421c56f8ab915de3b6430c867f088e478413882df23ea28fc4df824b18ba07241d285388af3128c2bc510783da087a87bc54d14d1303e60790f5a126299c2a88ae4a1631504856c3691fa2418a2bcc5791fbe3f6283ecbfd191a266c36f8a9a981f0da46278c0e889b113494087d080fb26145ef854d14b601f453850538a7e1504829846d20f9427e45c90938a921534531504b8a7e1504639904a917326f45008a3d15aa2c245578a6715320fb417288b8a11f0c7c6fe924aa0ff14ac181507d98d240862c290210b0103be2a08edb0ba203ba832c3691ac5418e2f285e923d13f462008fd0a0b346e46514c938672324a069c133206203ac20080b5073a057c06950538a7e150421d904b98d2161281bc29f03dd03be2a08edb1fbe03ba819c2a307bd313e0738c4e981f384c7058401181d40c670980e706d6382c2f291ed1ee540b651f8330999333243e7502b9cee1eca814cb29232a40a280ec2f11031))) (q (q (ReplayFast.packedGroup 6 0x33c592859d0f3a2b7444283ab07c625cc45e8389022240e2067c5e71156179c5c78647044a179c92d8d9f1721000e2f3800321761cac2f382250006191c2f680cf19d9000e3238225204204cc0018ddd11f5000e099862b0c8e2c1c8108b250b3a2adc11285e7163e1e6456e8ced0e5635a41f08783210602c45998cfd12fe20a420f82d3000614c45e44003995e13ec27a80030b0a1d8c09586fe826740843238225185223ec39a84b317d63e845d1812b02660e5c5ac895e9853191c81082250bce33b429f8b11195e11b458c8aed0cfe30a2676c647044a179c676925aa043191c11285e70bdb1ffc2f6501988da2bb2657c47908ee32bc92d4fe18e5642ea5acc9bf16b1191e2f3853f0c8e11b47d14f3b90c6250c6b44455881a1152323c5e7044a003c3238d3b08a9311e1058c4681df03bc58146478bce191c8564d9f8316061c81c8bc88a4f2abc858831e801f003c2934647844a179c323852719db04c46cf801920410e3608f81b5071925c60e2821a819f0c542028fa106f6033a149c29304ed17b62f68970972708448804b8781c63f824efc20b1f011cde5768447162108962f3822500361cec5c942258bce43cc205873715ba2e1c5838b250b3a179c8798407159622144bf882912e622f44bc8cc507561e7416787df07c2021c55b82ed071240340888a6f0b0233b44ef90531e7631b465281eb151215245768047044a124c3a888d099db161480c853e8e6f179c86387371bbe35a43ef90531e7633b4861c54b16062abc56a8b01206319f48df4ceda06243648638737170e179c6ef8d6907c2258c5ef88bf19da1e742a58aaf15aa0bb486150d98a962b0a676c961169e1cdc6b483e11bbe2ae456f82ed068a33b2829d0530e9645b2863d0310116179c85650c38756431a5c3c5e7170d42c65618aaf07c62b52856cfa321be1504234896e965f0d145974b878e5a2e1a84dc69f1b79424e19b90ef1bb542462ce9260a0fb3f045748689161930a65838aed164a398c2238c29163d22be1d388ae987b0b4c61e50678f4e2582074c61b0f4d020604080e90a81414e043808b09a64412825c753057a1b5281fd08d0f1536ae5838aa115962c9456e8a6f23b63db46d55039a0321612818c72d080e35a2817c047049940b6205923484c30d9c0238260a05328944c08a209fcb0b7c7f25017811212cc80b437986f2092a813cb33165a2a8280dc40b21e1406627d843b2041402e590861b162540264dd8a8891f723ec92d4ff59ff215f42c084ad024a26fc9064fed857a1d8a7f0c363065d3f7e17081e304a53f664a7871a9fa739e45514fc18cfa1a0c573480588163ec2042c5e7011611e440290d901093b664b785409d132c4c5518cad151504be09790209cf32b348d48ade9cef146c3b14e63963e2c4436f8b249c371a243458a7c92df25bc25c902100d221e2016caab005a2a52402c739100937863928b92805b0b941dd802c923f102c84d4085a02e464448f80849bbf102c3f34dc38776123a016ce770059363634b8d8c9b7b1ccc73c4da784220da47428d589b4b1ccc36d4d9f826210246714d8d8e4a41e2650cca1153535e66628c9299c7021c5d74c7798ee0042611c79719c61f3214ec29d00361a5c6aa8c2318ee17a40084cf195be0fb455c4c2380360a742f486971aaa134c678803d001e3ecc6114cf18d2e355400b8cf09aab1404282866e99e343ac0684bafa0320e8a152c2c3057e19c214ec2a500362ebc34b880d0e4e14443b3875f053a430a66cc8b50c860bfc44f4ca1867a3e225d7c2a500361a5c5d78ca1003231dc0088caf82624082650c01b054a2ebc32389d6975f1c7490d8a1f84d61bdc36a49d7a1d614fa323c1330c8e2dba152c01b0d2e31d4152467580d2369a152c779054a006c34b867509a5247e27f84fb19551d0e13383a08c8f191c67846758efa3f7a269c0d1147e2e5c33842a580361a5c63a82a518ee0044098891e854b1de46d2801b0d2e0a9401e89d70e8610ec66c85850e5204ac33885bf057e136c2698762807b00f401f867493af15f42c0813101a210ec01f42a59b4a0a9438e89bf13ae04ac5e847438ef2405400d86970cea19bc3948e0f04ee04c43be8da9073d149e009801123810cf654d82e515610a966d2837b1f16004c008803f21c636f2068c6751c1e19ba059c4ff09f619ba00dc01b067a006c06885d30165034600d85d30a821dec06886ad0549034600d85d30a7e11742a0837f0ef61df410a8779194231cc2c385ad23a2161481f81310e86412c6a08caf0d0e03448a19167143e2ebc1dd8526975f2ebc8b347438036174c29f8c730b0a04c465091d1207e16b42c3845d0a821dec3be87791c2606ac4068caf0c2a450c2888fd90e8610041cd83a513062ebc699caf1176315445394baf8d0e34b45d88979116a33046998baf15d2286c32e4d339a5a2c344cb865c8e8734cc3a14a1b94362ba23a1d00b0e8535064068f8e9a670da47e84cc38a221852657d10d137e1b5a467c105119e105a632c6210d8d31761728dde8d0f31943438ae6987b095416846878d0e2c32293cad914f62a4c56d852715512ec64cd87b50f661b7c5d84a1f95ae1fbc8b845079b8e4a3c1f6850693072bbc2a88a7086231e5c188495785c60a4414d839a83db0a840f648ef8fde23ba467c2c10ecd) (ReplayFast.packedGroup 6 0x1bc437b8b150ea23d544bc8823237e1a243aece8f15e11d4634d8f1f016633541058755137e1d4438e866f219e069410590128eab1c743b1860b0c0a14440088ff51d0502ce3ae87530eaa182416f869b0e3a1b4c059895100211d5638e869b0ce20b8438e875500da0b7c10586d3099a404e6ad860e8eab0b8434d871d00d21d5480986d28eab0b7c34d911089ab1a6c26a82df0eaa444663a80108eab1c7434d87550ce13d562c391d120be1eba3b3c6f50a2e1d7a3aac4d505be0b8434d820b0e3a1d54369875f0992404a3aac9bf0eaa06946ad861489ab1a6c38e87f1164e1d8426a87670a2233540088f550dee1c7436d9013a02624927aac69b0e3a1d9c28887610dba26fc28c86f1162a1bcc66a801115e21bdc8878abb0ce21a2459481f1190e048c57091bf068a258c4b0892317be2d3c409876b0ee61ec418e83a51ea91fc63f89042a027404c81e47f18fd22c9c38e869b0de61b54369875f0bae13243f889c70f8e425c6438f1ea21f084434d8f1ea21b164c57d494f8e52253a884cd5b0a8d253e39380108e332cfc4248835129e340438c5105964a308c5934379a05e0de2880c3631c153e5e33e8f96a1ef1c9474750f3900e17743f24fad808e3eb2877c55515a1407e28e901e807f11a401f4fb78f461ea4570800315a532f646e8972972f011c70980e7197a060c7db4b35831e3fa201ecb93007a084459a8b9703160cc2874c0e51775438e2f885ef0021437e0198035101227b215dc7cd05761f42797c0110bc23cba86ec9791ebd435e64184cb1551431e20680109e6b0e9c79a8f88a15b2b4c53f89bb15e942762a88abe9287250c844c7e10a0a1f8a834c08b082d414e2238a628653177419450398d1632526c3c6e70782361a810c5a50dca2ff280bcc270e2a13b433149558f4a2552806c34f05113f2644a8199013d3eb628c8fac98b71f3c7008fc894570b9c84e48fb8a3a227243bc3ed06720b9443b40e18d5a316a008c011145500fe023836d01ca038447d803e9e5b16745944d459a8a3cb486a403b81ca038463b803a9f9714f40c680d09f0311c434e8c0f8a7e3554068818d0a852db68348dcc8d2b2eec74780e521ad00f659a847704221a547c08b9316da00f46a88b67181d3e9e306861502ba06aa386c49b0e1a1b125f1cbe30f153e8651c800314a93cee3cd8abb00062ab2796c51b00d60b8a752cb290b8a2bf2741c9250e3a40f436947dd8fba2ae2730cbcd18ad372e5548fa7157104161d0839b030e04125cace83172a48626e3cac5159e2b345648c971b572af43f78acc9b4f371c55c4d279a4e2ca26cfcaf515fa1b7c57c4d9395de111c5894d698a2e043a68ecaad07da2b4a684c59315bd33b655487ef1571333e5ca8dd498d70a94635439987960e62657c5dd0c19231e17283a7118d32967a78f2d073932663cb8bfd0f66130409f9088987f30d41f68d79130d30ee5708aa5157632fc59448c7918e323a614cd0924321f3a5e7ca9915aa2abc1f68c9297931e7c3d08af8971b2e342a78b26971b15245858ae1171a0eec5d8c77916512e3623e8b15115222d45d88d41151a0d2c0ea8c671e922eaa5c1c2111b652df67fb8afd0b122c225acce1306620cbc2ef85db147d2d3645388e11e660c2417589e390220ee44194877877621da4bac69f1b4d257e20f842105aa25d20b7cc8702dd23ee00c81df0f063144008846d1da513e6237849109f2302a45dc1df0412093a455c7811b95218e17182bd05820e6a3abc51d15fd1cee2a080e5001d123e39a8795101a1cd400d8215053a2b3c3bc8da715761e5459483b10fd22c2c2ce8ce912f222a42658a7312fe20a47e78ae1091e323c66a80b7032631d408480e521b91cd61b4873506de0dcc39d473586de2a941b48abb05ca0dcc5398ae115fe14743bc8b2920be0eec64188a50e6a227239dcaa515760b945708a73053a2b3c1d38c83114a2d3c64c80d5180a475239ac37314e61dec58a86190c362c745918e2921362c2c7248b450aa22bc2323ca0f1876498a2f6c3bb07da32341448fcb12fd17ae3fd83bb05f22f1c93180031581179e662828882db0fb45e791be82d705b40b5831e86871e7c68a4153999e2c52041c34314dd000e00181530105175e37b89e30ec110c63c18a2486573dc4218413b82d204ec752400382a62e340a9832b0006175c6c98d9f001d14c652f84cb152112be37286e7106d129620287e286bb29ec1ae8a6088ff223447a847e88ab0e9c72a8efe872f30fc18e432b8006175c0a983299b260b3c3ef42258e761f7a0a9c807000504ce21f867b0c9d033e39687568007000c3f485ea8007179c0018de1003502164548a368007179c0678085000604cc39a84b317d62d3480b812916fa16fa099c6470266089492d85e708aa0212099c2250c8e496c58380cf164a16740018acb0bce2adc56e888512fe3fa4414900d14dd02163238b07019e2c942ce8003159608942f3813310c635a41f08153179239842578085194a2b7479d8885075643a40738329065625fc4af8a6f1b5620a40ce8d1d08460d5c1698a8903be092a042c1330006054c73084a5011202120a9c5e7000604cc2368479170504ce3238b070bce22ec112864724b62c1c0678b250b3a000c5658133179203945378add02a62212099c64700062b2c17685e7160e)) (q (ReplayFast.packedGroup 6 0x2dde5f7871f0de62ddc8b69191081d267e6eb87c9231a267c2d58ff90f0e1e8c3b7855319f6297c5a28f05198e2b1c3ac8aa7172a1dfc8ec845914f2011c7bf518b89e20abc41f4d5b945e384c1068d5aa0e3177c0728c02a0a325a44998963114e248c3428221152226b451689f1158a466c30c81f7196e190459f84c5169a43ac22180c320e1027e0a3809e9f8f1c5c7e348939a021e4c4494fc787de1f3a679ce3f154e033c2f087e30fbe1034395905088df2a9c3bc8acd0b262b0400d89750b0e38fc406869708de0dac3ca446f8d2e20340248cf301c2146462f846f0c1a31ac0c190509c7f43645658ac3154e472471f8e450bde384c8c54e3f9c7e3f1c197878f0a8217c48364fc781da3f1a8e4d0d915962b0c553918b238b0dac13c80e71c16006c2a18e130a02063c2f951838b8214f48e687cca23303ac2a35113800646325cbc367172d43ae17580bb0609424e2f087e2a0972af46d58acf0ef22b343fd8ed1158536ae6d5877920813be677c8488a02f22a4641495f86ae257a22ac2e708a9191e4fd864682b309e40ac45e78672179a637c7c918dd36763d58d9ca01f1e7c8c148c78672231a667c315199d1f6618a87d89fb71e8c88c4fcf869a400a386c6210e192cb68498b2c99c70b0c82549dd825a338a397c003222504de39786d2824f049c4ee412d825a2772075c0eb13b9031e06389dc819303244ee40a18142277200bc017026d005600a81369f7b29947af8a709e1b3c345384d099a122b4a7b3c55314bd3cbe0c9860e9673011c59c4f2d869a3aaa77ac15b02a20c5a678ccf1165109061208a8e9dd714745694ed984e20b42746d0e31d07403c0084e819e4610347974d9d9f7a493a6a9cf2d161527ae4f5890b13b904a609489dc9a2f3f3c4fd8acc8edb0784912452d8ee21db43d7852d0c790566073836b009a345c3be815896b3039c5ac43858b1a0e12685c68103f22204459892f130a08b41fd81f7202e0b6a673c1f906761a047754c49a2de261234ec3410d39179e2f38d9893bf0d0417289de983f3d9c1844c0b8f4244ca4efc1d50a1517fe17281d5113a17fa4ebc2e503aa3a0234ec3bb05ca339a2e8cc1f0601142e14483bb1b3909e61b58e13166e142c4f582788a172cdc23c8e13031e06b213cd0eb0a7a3542128cb031d1a2c2a127c94f0ce507760ee8a5d151e0d34554424195260fb4552412f80360904097820f1de904be00d869f222208d40974241825e006c4a7823581ca3f6a0e3c69d181504be00d824f025e2d1485f85e9129d04be00d869f04a20b7c0978251009608d412082df053a0b8413c824f038d0946025824f0efa006c4ba869f04a2142c00c89df18ee17a414e8ed88a17006c28585d3180a275c81a85d08a170cdc001829d172a408c3bc8c0d0f1a4754685850b1d8a354a127c01b0d3e082c107812e846b006c34f82df046a093c105812f803604bc63a90eb1d0508d600d869f046a3bd43a48794891f000c247412f802a04bc00890cf189104be2f48017011204ba8e0c4770cdd303660680030ef2450a606c779237108963f18c0d044a102400851b99a7a46e459051bd8e3e42762ee87de9e370b942f6c34b0bd933ce84e8a5e99870fcc67941ab9e3646f40d58cc2a37b057466151bb93ce49828dcc7a515f9245609183a283bb24540ee8a92a1232b7c4fd8ad50f1a424284ac49b212946d61f9913aa343468453e51ad87c644ea85ac4a506d61014197818d216946862a88a58a33f147457a519d8aa229926f6c7a71bd9431e04480870e792fbe5f790a5019e431a8cccad307ce2b028cbca790d1a2afa05ac0b513b9354e8118aa9155e2a9c3fa8d528a6314c455351918fc2063c3ef518f8aa22b428c4cacf05ce2a92850d0a115921ea457c518387e6467a8bec2cd057e1d8234ec69d08e22d142828e82a2df1e6c5ef88df0f6615b41d28111073d45ae54386df1505459e3848310a2cb0b0c00849e3801a0edc4f183089f0b3e147918d2f9a5e00428b1c29905c5455e1718762a23f1cac00840cb819627722f1c481223d17862f085e3002145560c68010a2a30cd433880ed129d453641f809f912a027a8a4c61703061832390c7210e4600428a0c3b7060a003418482eb07723d925a6c34b03aa1a0430c8923114e32dc32083b7060a1314221876f0eea2d3289ec18102fe0cd2834c08920d10de63588378a2770bb47ab8dd497671cc45d951378daa1b6c26784b6a267317461a51318fbe1f8469c9125831e0042801c3bb20053da62008f68a24302240458414a23b162457f511b916a240c44f8bab05fe14ea7eec3a10736061c20b4b6f8812101c00843858fda17141c248b99afe329218bc27307410c3e6ee86f11172287c36986d50022446c7ee8b6f061e058418b51198e2e0fd43e751178b1a3bec6bb4e11a07a1b5a311c6231c21404e5928b2715ba3a845654f5588ee3c8629f85db1d07150c7e5853e9aab05fc30747458e8a47fa3f8c7f10eba14fc2a1818d0d322542349c69312a3355406847f188e21d768738f2114dd1b36267903d0d991d5658a8b010b8a2bd23a8cdd70f991b36366866e816702cc38e8b0b164e15543ae44d58e3a1bd43b184c90da502ce34d871d09aa02cc3a886f50a2e1d8a3a8cb270fe2135440580b3221e2aec5708b290d361c7466a87550dba) (ReplayFast.packedGroup 6 0x1fec6588d9f0b1a2f1c2e8897912e6008c14681d5039622a446e8b0f140a29043728d8d06e2115424e856b0b8237843aa4d8d85ce0cac79a4cb199860be42fa87ab000632c2665cb0d0dbe2c5a661c7ab24de330c0978d9e9987330c665834d1ac1332e6658e3f1986155c6b04cc38f5642d47c78da71006330c6934ccb8d5e16341d882e70f560dfc7bf926f0ff640ac0608d611b5a42d45ce88031b4e34b484f8d26923f1a5c401891f0e4a37845f3875f081a13dc6c64cb1a00632c46934371a0061eac8cf800323361fb4693432b8f0e29044e08a050f5634b41b88da706563e3c56b88030036467c693899798561e663be8c0886e31e1c3d5801b1b3e164c6658ad706e210ae1dd908286e31eac69389970fde3b04611432ba2d61eac6bc8e63161a34b458787991b4e10ac0fc837115ae302419e91c91a4e000c4018d9f233e227419589730b260f846a187e31eee178458051c995ae1eac6d38a411382281428385e6a16b35047c788032389332e401801b233e34b43be8ad7181242d42378e511da22c02215c7ab1cc6006c8cf8b0d1a5a45ac6bc8b0f1b4e07e48e48d2710061df43ca833d0cf63dc4195892f07c2332c21551c9a2d61eac6d38e630036367c2c98a411382281456b8f1b2105466e001877d053a04bc711846ea32f253c8e080ea983711dc23c8c1aa1673584859911386ce4142859cd6112a211e458787990f56369c8598e631a820dcc3ca821522561fa456b8cd50a82370c00880b703060422859cd6112a211c471f84790a82155458085df19aa00424a8c5430a7e03944a8403b88ee11e401d505181ce42ca801d0031601412e8208b0f0dd6034a820c6e70dbe01f2801c6df16093cae36f86eb1492224c58b4e3f95d61b7c5734d799c7e2a2c6bc8ade9c7f45ac71f8ad706b20d2c8414e3fa2d61b7c56d8d7986b20d2c10a8e629813302454d4d6d8efa398a6b0ca6d0dbe29a23f2c5e10fc9143e34c850f0ebd33366668185002933369288185002d15fe04e857e99370b847514c27984e1c5464d402b88de2b2c0158cfa8e330cfc17283fa8a631c7420ccf1f0bae321a180c3ed201900ae298802b0d322b1a015cf2b0a6219ec2378acb00561e2c19b8d791ac100ae795846f0a6219443ac8ac1060219ec56589ad145a27c44b1896912c200ac4918bdf12662f3454887830f022b1456686190b263d7c36487af051e303c20c8719159e2af465a8bdf11e630bc3e885cf11251066795846f0a6219443ac8ac112c60c040158a910f022b343c18ac517be164c3d786b114f233fc56486dd0cf6186428e89691266237c5658d7903f233346a4870908ba1b4c24a8d6d0ad50c064cf8c0e805714c401586b114f100ae17c846f0a6219443ac8ac11e5619ec56583530f1625845e6802b062a38fc4cf86a50e322b3c65a8abd20a20b6e2e783f10fa100ae2988f2b08de2b2c1a9867b0f1625845a78aa705f2408c5b481f9101205dc4b48933104a258c4538923044227c43528ac5233618645d48bcb1a920c04015822d09de106416d4f2b88de3cac8208ace99e71fe455e4719900e33ca298cc0f173a2b1c7958acf08de2b2c4d68a2d13e2267c38c83151af22af48208b950a622b1430c867d237e258c4b0892317be2f345a78a0f0b8214fc2a0845d01aa3524847846103f207f481182f10f022b3433c8cd71a023d9491886408a632b3c2379041157a0c544d68a2d0f061dfc5488acd0a62018c84f471988de2b2c38c83371ac347247b34719954e2e745638f2b159e11bc56590410e321e2c3428a790aa6297c6afc36716b11c6628c8b9d158e3cac567846f20822af44cf896312c22f7c5e690030b82174c2ef817d0f7a309c3e887cd05762b0439083f120962b145ef899f08de2b2c4d68a2d13e2357c3c08acd185e19e438c4d5f8f0a35846af504b8f061dfc5488acd20230eec7af500388de2b2c7098f669e57303c6c2c5dd0a7e150440390109af311bc56583451579303e23790d915952e762388c0e8d3b11c4790446f8ef6474c2378697173a297c8e5904b158a2af43bc8cc7159a35e434e8a791a822b0c0e39112973b2b1455e8779159a11bc34b8d79173a1df44068a910f2a3cac5538cf306d22b3c8cd8f811b0a3232795cabd0efa2a440608779198e2b346bc904b1b8536164bc89ad145a27c455f91971e5535e66bc85f50ef2493a6bcc77d08de1a5c5488ac308de26b451689f11da21de47aa8acf159a164c56085d3180a40d406a8abd1b0a2a9c5ca83391af20a226c2c46f183703ac0768c768bd711c46c24531959e2a9c4d68a2d13e22af45ca85e688df1dec2f58acf1b561df48e68a5f0a9a2b0c2a88abf0a622a9c2f5918d23362a4455e834d0ef211bc56690031836498a8c6c80d20c914c68e6801b0bd62b3c6eb8ac7158214745628619062a1df4811889d114a14c491c918ca39b006c2f58acf1582147456291cd2395474e3be8a90a39b2af45638619135a28b44f88779159a1df46158a90a3972a9c1b591c9954e2d6471f45eb80362b0428e8ac7158a186452785931da21de46638215158638fc172889f12f217ac55e518d8ef22b32889c549157d3d2e7a58b46a1431ac469b4ff9830233e24cfccc7133e3dfe88990a0998f2b3468b800313cd267e4cf8acf10022dda4cfcdd70ef22b2c6d585d3133d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e7c21287091325051e112809f211a1eac6bc83971c7e168c80185190c1225b441489691266258c5ef879724de1fe42ab8d2d0dba0efc3d985870b32051c6cf842705a61d8c3848d150cba170422e857d243a122a04fc5a3200649bc04f835b117635822d1c55724de1fe43cb860912c22f347e3896317be199c4ed85071192412a283c3f11b15027e2ab926f0ff21e5c3048961179a3f1c4b4893312c624e41128d2d1886199c04f867d161e290489c86e71f8a05f467a83f10a0e20cc8258f31111213a48a28c008a0f49bc3fc87970c12258c5ef8c2e813f08842ab926f0ff21e5c3048961179a3f1c4b6882912d224cc1128d2d0cce37dc613850707e2027c8258d6100aa013c1df81992299141e2ab926f0ff21e5c3048961179a3f1c4b688291886199c04c8cd71fe620d482588971f3e351204fc7990442027c604860912c22f3493787f912d224cc3cb82251a5a155c6138fc7072e38fc333850707e2037c8259003077e168c5f1409f8c1225845e6926f0ff225a44998797044a34b42ab8c271bee3f1c4b6882912c62f7c4118c430cce0eec67e8deb201a0fc4825883f00aa027a3ccc60912c22f34411926f0aae1eac1b3836d1b4e141c6048c4122c1182693787f9072e38fc11287ab0f321ac430447999af240fa304c54b200649bc3fc85531ac2155c1128d2d18861eac45d878b0cfa2814520860906ce0db46d38c09185614ac43b4609872e38fc2a590030a32154c6b0804709263684234845900d601a436e82250f921e646288c0918de042c086887f0c12384c8834c6fa4de1fe42a98d610f2e089469687ab01ce427c6d34c5188d211b4023803f0216043406481a703be314400848bb872e38fc93787ab066e0d141a78da71812037e02388bb0a32368424984370192037c08547998ebe1da424890c70a06459233bce67002119862ef8dfe872f1eac1cb854f1cc50ae633082b90cb9128e1f884a28a733f9c3d944839006120c7678e8c872f19dc3cc82250656111c93783bb0aae0894195867f0f5631bc6d38d2d0a7207548b58d41072d332e034851709ae3d1a637c47d0cee42d40ac4bed8dce05f47e28f31194526561128d2d0aae37dc621866720963cac7328b0e91b714647514557844a332a1cbc54920050dc61728bed099508963d582250e4a349c1b887ef24dd0dc693789950f560e5c73188db025e45ac11287251a4e155c6d383711f9a30224cac8db0f56155c6d382250e4a349c38483971cc62d2414e846e91b71eac6cf88db24dd247e31d853a91b71eac2ab8da7044a1c946938709072e398c60683ed0f9e26145ef8371202230221b8c7ab072e35b2112c7ab072e398c1b8880d200649bc3f485571b4e0894693877d233631bc6cf878f9cc225ca1b8c7ab072e398c34b86dd0ec20b4c1b846778aa235821b8c7ab072e398c3be8c090aae369c1128d270d2e49bc28386710fde0eec0f88994844b1eac1cb8e630d2e1b74401875f0cee400c1b88803044a13dc89846778f560e5c73186970dba200c3b082a51a990e5e3d585571b4e49bc48f90030cee349c3928da30f1e0f8c937891f20061eac33b8d270e4a368c3c785571b4e0bb43fc834511b6235c6628823237e19ec1cb48dba4de400c6d1878f0ff20d1446d867b0f1625845a78fbf0559368e4038d519a7235362f087de91b7201c36e87610ebe0b4c2888dcd22621e3a3d6c3bf0ff22e7c188898d028e236a33bc557123e400c93787f90f56369c36e87ad130e208c8df867b1a9a38fc33b85db1689353693787f90f56155c6d391bf0cf60d14344855b1e3a35848b58951007642ca33bc51908e22d142ef894f0cee00426a2c2d908491eb62ab8507173e1c2474787ac998740d4008491f8ab2155448f8d611c7e43a44a74c1b8bbe3fa248fc5551d1e38fa3d6c54f1c7d1e3e56486df1589199e37486e5161d15fe3c7832e8aaf199c66186dd0f5615fc2ab8d2721e6400c48f85551cc5155e60d80ed1a8a3cd423b857f183603b419a821122d635443d68cc31a9a09e45ed8d610aae400a6a6c0ed065e0cdc3e487ab1cc63c744b18bdf0ab635848808c0924de0eec74b89dd1b8d306e2bf8f3519861eac60d47ad8afe3cd466187ab0f5a306e6a683351836039c34b8da31ac11eb607687ad1a8b1fb45ed90028f5b3cd42bf80ed066a19ac108832f010e11e43338cc308fa1eb45ed878f1a891eb62bf80ed066a08448b5832f066e1e5c66187ab1cc63c744b08bcd0fa217046ff457f9e6a11e42bf8011031e37fa2bfc3e10cce1eac153821908161004693912d0ce21eac34d857f0d2e398a2bfc7ab1af245ac93787ef0cce330c78e896312c225b466b8bdf179a20a42bf8bf70f5a131c251904a86e31df4237837118113dde2ed85df0021363665591c101d63632339c69b042219ca79ac6671956330c3d5854301ce03ac6b091c10d2e368e2ad8e628ccf199c4a78f352006177c07685448ccf1eac3928d271b46398c3f5894f01da1c2466186670cda0cc419a833707c22e7c4c388230f163c742ad868921662a0a79ac7ab1b46398c2aa8cc29b47253c076877d18122f6c801837108de100c19a866d0a85363633982192211330e3aa8e3e996331b430647558d3211c46548bbb01da465a22ac7611b461cf21b8d26f0f56330c6bc916b07620b9c2fa837f1efe) (q (ReplayFast.packedGroup 6 0x229c3ce83b105ce1684799861d0c6637c491d8e911d2500f645f8bdf0fde2dec1f386dd0912095401e862b028e229c5ef83b105ce01946418f5f0fba2ee400d47dd914e2f7c1d887ab215a2bcc6a08fbc807b2f7c64688bf07ce39640a08b7b098e0b9c3f78dfb037e229c01e8bbd1076251437686b70ef6051a01ecbdf191a0ce419b88a717be0ec43d582e700ca2f1c01e877b1f1100f66a08b7d16021f7401e801a978f0d2c3bd8a8290bf29547688a3c8fef1fdc5e341bf97be1e740df885f149a321451848c78a9e28d242fcbdf037e33a442f8a3d0ff628c242fcbdf037e3b4452a8c8d146106fe453859d0b2628f451c81bf149a217c0608a1d118e1dec52048c7914e350451089bb1461217e00d807300e201bc0298093009e01441d882e706060c1c42f8a1d0ef601f40ea8a210d3e25d44a48a290fd2231c518485f80360d446218a2112ea28a20dfc5931472167451e88a707620b9c2a98a1d037e14bc42f41bf99fa0b9c1d885930aa6287451c859d147a229c0df80bb10bf0c0c19f8f05145106fe3ce82e711c22f7c7d087eb0bf201c4037804f117e349c42f888d023e06fc72d4d278f3a0b9c4708051114e21d40db8c8b146106de31981b699fb2f7c2c98fa10fd617e43c3807100de013c45f88a70f3a0ec417383531d2e0c0c2448e59017614bc08f88e110c2223c0df4c058b322f8a4b7ca2f1f06382a468cd050f5d1d6600181530d5e123a354c77b000639ac35480031e0a4692380c3ab17c51aa60018d270d521c043bf8b288d53000c3ac86a902a51c0600187010f062a92380c00315761eac6938b1d19fa161c57083bb00362c9c6dc85530a9629cc58591d10e0234cc0e4864f0ba614fc60284370626039463888d11db6450c008896f17c6265c3428a8c9a671c0417280031d561744567912d23ea377450f872f00222cd47cc4d2780061dec5938e8b00061dec59380030ba62d145f046a98d521d6267ec0030f061dec9228b269997054c5468353164d319e18980b498bf119427384ed0ad5315630f8bff85e622725f6c0e7066a08643308010820700640814bb18dca2fb24fdc1f70e2e0fbc7f149d38dd2349c3644513a0be0a7468b40f3864603cc29d44518a26114424944b797fe34fa0a9c77b02a6274c25b8153162a2a343be8aa517622c2c00d911d163a1a0452a89d514321eac4fd8ae1183f07541a583bb19fa3d2c2e889790dd60bac17488a9183e3ab225bcf81096d27ee6bc89fa93a71de43c644b795e2054c8c3418788de345c1d8902a82a71de4594880d01c22bc454681530d2e1dec58a8c67042a07540c38bab125624146998279157628ec57041879e4231d47aa8b150c3634cc591803b0e3a3c7c3b38c050a8212dc8818e4882a71df4552801b0eae1de482f8b1d01c22a343bd8b1502a634cc0ea86191d9a24840c384db86d62d620c3cd6d157505be0c3801482071b5436c84ff096d04061cd81051fba0b2c33840ff8736100c200801081c31ab440685190202038403584d9021d03860808ccb0d5a20343ca851901fe317c3068103034e06a46e780e1002210dc62a86ff08b103fe08086ad101a1e54665877b18da10dc07080ff0a85040666586ad101a1e5428c87791c9a3d6408186170c2a14043bd84db020231ac86a80110e3a17642de80671eb6043a080c6ad101a14643ca8ccb1eb2040c30b84db0ef6393430a850101fe04041b589d30ef23b4400d903d0b7a019c0ab810f03de3d6c23485df016a0044467927502de491a26dc06b09b6043a665c519101a1ab402480e1092610dc665877b08b1362e3be8aa49af30a7482f4d6d85ca22726b0d1c51ff62aea6a6c0c9016935163f090490fbd349e59e8bfc98df2b645048a45138a2acc94089de98b7039c7058f7304e647b462590db09fa1b6a621c3b10995302634f909b0e3a31d48318ff500212ee638e86d49703110c32040b38c561e1c6e0867d01662c72524ca4908f616042c184fd002129260988b80932f022c1039172932b0f0475e8f4885ab0d2c16a83ef0e26316a464c2db107e3ebc71848bb9f6612f43b1469397760394349853e90ff1f7c3f0840721c51e6610a88f91541199e2f08e828c13313c6ad45a385ca1e5c1f68ec5168d155e2cc8836872f1cb42f0432b859e4772112cef919d1051e93787ab0aae349c112809f1cc6051c6b0832b0dbe29245068d2d1886006c6cf851d132e1eac04f8e630aae051c6b083971c7e1ab46d3836b0f2a20348e245578f56027c73183971c7e051c6b0822506561ab4606926f1a5a000c4018d9f1f1e1e5410a851d22d60dac1dd85ff1b4d051e3d5809f1cc6051c693854d1da2400a281cbb91801051e3d581471b4e49bc3f7809f1cc630341128d2d213e08520a3c7c9072e38fc3d5809f1cc61ab411286dd0a9a400c406851918aa1e543af90a70e7a140c070409f8f56027c693854b2006201c2ee83291d9e051c008450d85a61d92213d0e31db61cea0a3c7ab013e349c40383971c7e14642a98615034e358204fd26f0ff21e1c1cb8e3f0aae089469687ab0f2e18244b1896912c22f7c4998bcd013e19ec3ac86b1184e367c8b582db0a1a265204fc3971c7e168c80185190c1225b44148961179a25a449989630f2e49bc3fc8557044a34b436e87ab013e45ac6bc908d028e309c4ca83f11f3e) (ReplayFast.packedGroup 6 0x20a43f58a2f0aae2892115c22b0f02289239ac6850f1508ae0f78a4d06a601bc038805100e6013c02981bf1a1a1a143bf807d03aa08ac1c6c7f314610d4e1a98a3d03de3b8a1a9c35314a229543ff806f00e20144039804f00a606fc68681ef149a1a1411080910f022fbc3bf8a251452376403e902903f20b940ea888116fe0f1a1a9c1ef149a0e340f78a4d00de01c40288073009e014c0df8d0d0d0a0d4c6ab878a86a707bc5268d5706a628944b6882912d2209452a806f00e20144039804f00a606fc68681ef149a1a1404a8091012608c40f881f9145228c421283e1065a0d8c50e90730ab228f21a9c96d105207bc52683530aad07be0f786268aaf28c4119c3bb1bd507be51882150d7e01bc038805100e6013c02981bf1a1a088417c834b077637ac46b88830ef601f43409028837f07bc5128557149a1cd4528805100e6014c038804f00de06fc069823314821d5c463423386a607543459039182208ca3abc54b147a154c50e84c7a0e2131a39ac1ef144a155c52683530e6a19ec028807300a601c4027806f037e034c3bf807d1302075430d88810d32248c5d58a348e6b0d4c028807300a601c4027806f037e034c3bf807d03aa1a2c30d82331102248c5d58b9d1469155e2ab86278ef229422abc1bf181a07bc512805100e6014c038804f00de034c2ab862714611be63928d448ddb28742a88a348c4f0eec1a586270d7f1fec3f7885e8c4f3dec6f5455780e601c40378053009e1dec82042a18ef229320f7c2a103dd0ff63fc83fc8543355c15044c7929e3b92150c2a107fa0e363fc8a3085430e3434582a0871b06fc1c683fd8f0229421c6c78b12c6248c5ef805100e6014c038804f00de034c3c1807d028e0ff450541bf837e0e343be8a4d090a153c34e8a3485431e0c520422b8c4e1e2a0f7c77d149906fe0f7838d04421c740df822b05422902115ca250e3a155c528838d1e3e07c41158a310776209446c809501260d2c6f5841d0fd21fbc1f087e114a90a86378864f124a2cec2f188ba837f1c74512855714a20e34039807100de014c02780510d7e01f415081bf098e08aa0dfc3a5012a024c4408825037e236451689c307c228c41a5841c85430144029806f00e201cc027838d0d7e01f438e8a250aae294415081f1045622040df8a2d07422e8436a89bf02561b32115c1d5012a0244115834b14610a861c68f1e83df08844d786ed03de0a845dc46ed844226bc35fc6f11771189e5e182328aaf155c30ec77f1481155e1c682210ef22934345848f0fd228c41ac838d012a02443c58969104a08c4263c1f11e3d123e38e86f309131b543b085d7057a0b8a1c6c6990d2e231c52641f5812a024c1f1841c838f29cc0a091a282a73acc0fa8c1709de11920a5c14b0b32165c41d414b8f661ebc1df86e9107505060a08153101a1cd20a0cb0b1c52362c0a986af091e1d5c3bc8d530a262b845948b0b1a8625e43bd8b15171a2bc46b081c7136d02b601e8bbd015a2c9c0a088a707620b9c665830319fa2a340e58e37103a286401181bf17be1e746dc8ae10bf21ecc263814b128e35e43138efe82832ef401e80ad164e0be411081411b72491469941b78ba61be20a0cbbd007a36e45de80ad007a2c9c4538bdf0f3a0ec417c87b3248a3622056c0ad0d7e2f7c3ce83b1007a2ef46dc87b3114e0be46ed861d1ad902b635f8bdf0f3a0ec401e8bbd1b721ecc45f88a705ce088405681411b120e2419b835516660d3c1f08e0b14c102b65ef803d177a36e42fc879d07621ecc2638cfd051a008c0df88bf05ce207c0db886111c212241fb83e713ea155c0568001071912265ef879d07621ecc67e88bf091239640da856301591afe5ef803d177a36e42fc879d07621ecc2638cfd051a008c0df88bf05ce284456e83e7091239640da8141107620cc4a28d27051a18cc35f86ec9af333f40118bdf0bf21e741d887b3098e0a340df883305ce349e71288e0815b33f45ef85f9051a1e741d887b3098e06fc011883b112220dc43a881f10c222fc17381db192e48ec056811f00ea05cc6934d6d9b1234ce3ce82e7037e33f40118bdf07621ecc2fc84c7036e23844538f3c8c3b33f45ef87eb0bf20a343ce83b10f66131c01181bf114e0b9c40e8353060636244a3852f1a65155e67e8bdf0bf20a343ce83b10f66131c01181bf0c3a155a67ecbbd007a36e467e4d3397be17e401e88bf0f3a0b9c4708e970d7e122267ec8a705ce0ec41838bdf0f3a14d43d9461d97be1e741d887b30b3217e426381bf117e0b9c30e8cfc9a4f3c1c2444cfd836e23825e3cbc71421310e2c98af4977b2ef4395875918860cac5ea4c43977a1d64403872d21252d0650889cd16812f1e3fc89f4977b1d64403909c8eb300f43d591e50eb11f7628e88e08eb3000c5ef879d07621eac5be87b28c3b158c70e81b51cb506de14690d3036d00f630e803d17be0ec43ac815315fe3d7c3f487358d5e1cd43ca47598c3a1dec45f8bdf0f3a0ec43d58ed116fa1ed467486dd028e1fa438f87e107c23b7c244461d807a1d6220cc59d0fda33a2032c71d08321b5201ec065003600f43e488a717be0ec43d582e705f20dfc8488e9f0d2e20343ca83370606272c0608a7b1a822982032c03d17be1e741d887ab1dd6342456987b51d3e00f44d889f50dbe1ba437581bf117e))) (q (ReplayFast.packedGroup 6 0xdc0c18d49066e0d6c1ac834513c227944f686090245060e09689e90f0628120a6c78313d104b60808a11025a28644038122825b040450887e9029a24cc4b48183029a24d4695810114221a144f28553025a27844fa834f1abe437a0a6c7c9020228443f48035131e00dc6008a0d029a2f7c45381bf0cfa28143bf8a15015a27c44fa880f0776061c7af866513fa1c242e9830e837f05344538bdf0202284401b803518021fa44c78c171bee28143bf8a1513ea061e027876b0f8a0d3c6468b47132a206a0a6c10114221fa44b1814d03071e2c1a789f4829b22cc0808a11006e00d46008a0d0cf61a0c342867d13f2279450286f10aa627840968da10a3227d423690b9069e004433090de825b2844091c54b1401040610a880314321dec50286190fd21de44068a1513ea28043cb854d213e27848e289ec81a7269c13982948133013c3cd87ed0b1a35dc3d9856b0ada0a3c260813f128d025e1a789e8812b0bbc80e4093885a239c471844b0dbe1282048c9e70f522bf203ec27304d604b409184ab00d901ce043808901fe3f72038c7ab210d014634f892500e211dc23c909b002225d43bc80510d3e1c7478f820b06be2f6c039829d0bd2302490f841100720d942df40738ef20d7c5ed878d0e3a1df40ee8b7d16e615043be82150ef241240c480b5016e22e4698818680e3426c34f83730e3a19c410591c1219e08d407285410312060c05a810d018e08e45aa84d5207901be10a8bdf007a3234237829d1fed014e4bb81ed0da9014684d90e31bc101164018794803f013c00f88310089013e0278a4d0c4e0244510804f149a01441b78a2506d228a41728373143a0cdc5188053077608cc80b88d680a3013c5268051003628e40388a3d00de28c40298779042a29441dd809710062952038c06f009e2034526406f809e29340488d651441014e0278053149901460278a4d00a2014e0298a510d7e28c2028c04f149a0244510869f00a228f4037869d0dd901be0278a4d012235045104051946201440298a510f2e0244510804f149a024c4ba877d145228941f683390776167429c4053809e0a82028ca55009e29340488a210d3e200c37c404f80a2014c037807100e6013c207807d037e1a2451a867d148a025451e84710cf625440a640959462034c528805100a601bc0388073009e103c03e81bf0d1228d428c867b045628a40f780950ff202640808a55100e199c3af8a2d0dba2db2080c0d314a21fe4028805300de01c4039804f081e01f40df867d148a1a2451a83fd03e208ac51481ef0c3a0fb43cb88d711a633145e68323186a03542e08c0281a70144029806f00e201cc027840f00fa06fc3448a350a320ff40488a210cfa2914105820f0cf608ac4058a3101321d7c37987031b2a034c0fa8d45020107d6028805300de01c4039804f081e01f40df8a310cfa29141fe81f1045628a40f78a2d21fa34fc52a8cc50fe6235c30e40d387fa07c41158a2903de0e9484b81f481330144029806f00e201cc027840f00fa06fc33e8a450e121c9438e8a5501a61fcc04c41bf837e28c43f987fd0ff2295451e8a51071a231a0faca2d096e07d21c6c7e901222884039807100de014c02780510d62146469b85e11a320e3468641bf83de1e2c0df896d1052187451841bf83de1e2c4b18961169e1d0445d896d10522954518855707c216e439281be8b730ff40f78deb074a08ac2dc839a91770144029806f00e201cc027840f00fa034c30d83fd03e208ac51481ef145a3dfc1768a4711c214747d04741946207bc1fe81f10e8208ac2dc878b12da20a44b08b4f145234fc6f58557145a0e9442fc3e107351d060f7878b12da20a438e8a310c3a29540dfc3fd0122288410781ef012a024c3a083e1037d1d061fe90ff0fcd1a4e2388692890b1d0430b440f881e28c43fc877f14a1103e242809114421a9c039807100de014c02780510a9e154c51a8a1d1b4211c42078d0c87fb0ff446347578fa21f4c3b78d908c3b08ac51481ef012a024c1f6842487fb024451083fd1b662912218c0d5180502661158a2903de0fb404c8e011a3d0ff6218861d147a0e361c68fa114aa1fa41158a2903de01cc038806f00a6013c0288667145a28c41fe87f9144a29441d38b7703ea034c469851d11f918763fe8a3088631214207c09114421ac4518822b145214642188a51081e29541f685570cfa1872207ca3101222884358851908622944405822b214a34dc333840f0bc23fe2218c1ef012228843ab88d711aa234c662882317be2f343c5843114aa201c69b86670bc228b4306881d8b0e2212218c67d148208ac51483ed173e195c6cc84308ccf201c6d18d390e56199a3abc22b145207bc04a8093084a37341f083ed145a29544038d392125155e1158a2903de46fc5fd8098824f049c036422b8456155c51881ef012228840738f051472198470985c10bba176c52a80110fe61e847d883e11c8e02622abc091144228f42ac8555143a2e5c51a43538f3e1f4204bc7970126025c2e2858d12361eca0f7c485066e02445108a3106b60d141a78a1d14521824512409183de29346ab80908457154c50e4091812228740f78553149906fe2128a30812301bc038805100e6013c02981bf1a1a025404881ef149a1a141a9822b14a22eb44b48825046207e451481f112da) (q (ReplayFast.packedGroup 6 0x1392421c04f0062224a41fc04f0062277a2f3c031009e179a285c04f0062142a41dc031009e3c6a41cc04f0062278a41bc031009e2d3241ac04f00624502419c04f00624032418c031009e3d9240fc031009e21da40dc031009e257a40cc04f193104ee018804f027520560279230895f013c25748118062013c77f4809809e00c461547fd8062013c7ca42658062013c13242238062088a1e2c04f07891eee0188ec88e9f00c4027898a8e83013c01889168ddb00c402788f280c7013c03146bf809e00c464046a18062013c6f84289809e00c4144469f80623dd2331c031009e3eba143c04f00620a1a313c04f21011876018804f1dad17de0188e1c8bdb013c46545bf806236c2013c031009e009a2dcc04f1e61166e0188e868aaf00c47124509809e166a27ec0311cd1135602780311be91336018804f1bc5001e0188006896f00c440a44ab809e00c463f44878062013c702440f80622062206c0311021102e018804f167d0ff6018804f10850e360278031107d0dbe018804f10910d96018804f107101e6018804f00f10d7e027881e868f013c41d405b809e016a19ec04f106d0c8e02788348637013c419430f809e2d8217bcd4101c10b460278031152a2bbc4da8a7d15a23c6c55542a1809e00c454d8ab1067a270456b8a830bda2c4a14aca9d150a31bc58d42819b3a1eba13cc03105ed08d670d8bdc84673fac589900b1b2619020eec1dd162108c65978700845f3dbc266810284571cb4879420f8eca3bdc17141dd963218640ee420b95122c445928b1f1cc62c6464f884083bb077458c41f58e9e0b420f6c71f1e463a043f241dd95962b745448135156d06fe9178aca8357489c58e41878d62122a054c6db09fa44da048c091198d029e0278031117e0bb45a48a0707e637f47c683fb09e2378c03c80a9014e22444708c89071e0a0475441838f2e3cea0a6c54b155d048e2ed9034813f027c6bb40338bba2f5481a90bd01da377c0084031806228440198186806f177c4a74033806228440f68037141200cc03789e4806700c45088037141200cc347868b13f22814091854b098e2802091c031030e284204bc94f218100ce0188a1100660d644fa40359c323e8a019c097143200c45088033037e1e2a019c097143200c4508896312d22f7c412803313da00d44f48eed024627844fa87f30efe285418d901114023c144fe41238062154c508403593ea025c50c803513e21e8c4b08bcd006e28240188a1107ce1fcc3e787091d1e07b201ac03313da25845e68097143200c401b8a09006a44043f84035806e28240188a1107c2100420189f500221fcc23c894f21f2151c2e085e50fa21e844fe4033806a25845a78097143200cc1058322812f00c450880371412153c87b89f880df1a842388950806300c44f0803714123e042a889f8806300dc504806f1f0227e43bd8a05006a00c401982790efa27b44f482e50202279419d809682031a7c4a440978d1a07542fb406f8ef21dec50a8037141200cc401877d143227d44f48797012e27f403789e512ea04bc4f68c090b0e23ba037c77b140a00dc504869700de1a345ce89f880df200c50c89f50ef628143be89e9101a00d4018822f00de220204bc797101a28043f4877b140a00dc5048035006200cc2c685c5191a30fc4bc897d13da220c48e827912ea278402489e51afa08bc284868d19a227e201bc03702021944091801b13fa14740a68097140a19fc34089f913ca41946d68d6306de1de410a89ed03ba437c50a82e51ea105360a68036824700dc091814d8c323b52096c7e10fbe45b48714123806a00c46fb8935110e025c5028123025a279411789f4825b048c6fb89351a5600dc0808d65066e0da486f4123842a00da04bc77b006f04b44f08a11012e286408089f5006e0d141ac89ed13ca393c0a64037942200dc091414d94022e5c0c1403793ea04b44f08a11012e28640808035006600dc2ee8e4f0cce27b44f883e3200e07d445b8a151266083a096ca110ab228045088097143241cc50889f50202025c50c812d01e2000c4fe83e1029a27b42068405081627c48718011171e28546ba81ab14010536508814d006628440808097143204b401a8323116e24cc01b85dd0cce27c40fa8a15041f3e445bb8709141a188433241f5806600d41918cc511ae22cc5ef89f5178e22141d585871f7210820a6c559140104b61ad89f4812f048c04b89ed020200d4019803703ea04b433d867d140a05341058323116e3314499898718022834378877f0ebe1eec50a420b87da27d20a6c9ed067e0532096c20b116e25a4096834513e904b60198035175a20240968a148417040401a8031006e20944998c01182e198c5068a050e121bc43b2875f05a61a9c4f28347046107d628c81ec83df0d9c62740978246061c0f680e70202313404b8011034e177c5eb4097830e3c144fe87a1012e07b40f7820b037e3b040fa420b8cf61a1413089e483eb040401a912f1a2a283438485190d4a3d4a04bca05012e07b62a789f8812f061c0f683371c262cdc2368e0b031e025a0f7c33701ce040462681ef034e177c0868615090e15120f7c0e70022025c8808b2c812f28fc4fa8a2f012d07b601b80351a9206fe3f989f4830f154c4f041838aaa27e2096c78113d104064fa812d13d2040450887e9006a) (ReplayFast.packedGroup 6 0x50428987ed0b8a11343e6870905f21acc0778373008e014c10f40ef81de397a319c6b31739056610a804502821fb43d5851308de00f44c281590b8a28047c0801a82b3283c0a040ef8b3a32343c78910808b03bc3568f3f0ef608545ce8b0100362c0c30c83330a3a01145338159155e0dc42bac3bb15a905663be80ef0d5a2e7400d83330a3a01145c28a671fee1dec58082151e7e26f40ac81410aea1fa456a83bb069a3234815897912fe0ba41758903115220a429d8fcf076e110c0ea80270b4710347e4457581de05643568b9d00363fdc581877b1602085479f89bd0f564194540868115aa1e34443415990063b847bc8d2e808b1ab45ce8b030ef62c0410a8ad502b22abc1b58045238905661dd86191e7e26f440485ff161639ec54040efa1ea1df454c857510061be47c78159090611bc077803d116515d63d581410f1a15d48e28aae8aeb1df454c8ad51e7e26f41f682e50672427c28585a30c663ad2080c779020114de24e849704ae239a081c40f111904060818f810201040e29b8101101a0854356879505ee29c428c8a090036040c28e877b16262c6c30c851316522b7c0708369157233c4172837111c20e9c4598acd19260354626854117b6170400888cf209e47848ca4537803628245848ea5020614743bd8b131636186459482150aea2b7c2a68c0b0a6e29c22baca090f1914de8e28ab8850f3b3429b883684670b6c15d840a820304044c1836b144a01340738e0b166e384c1988575208d08b600d910f025d04065778983050e08b45458101101a3082116c28714122ae43bd8d9315de144c589868d14420b940ea877115be15245848233101a1a5c78f81f1045908ce5898b2120163bcc119422d8ef62c4c0ea833b05ca282459485131f0e22cc45b892311c22094725900b045a1b741698a108ee31dec58981d50ee214743208afd12560a74482846f13762b7a436c86d03410a1e55c877b1b2628242898b1316522c6c00d81030a3a28945458a2103f2186419d91b5050d28965778549161235044c14a218efa2a8a50ec4b300212866331831a90db0d944364a15831e28fa2f5c5eb003525c61628970941b10145ab4a09949e1be640186970df12816445840a93f3055466649f18176030c47349ab9bca375c567486388e6357241fcad10fe62bc23c3c347113513de07386b11b42098459c81a708da004206fc6b101bd0d2e6a8905e86671e1c0818ed115e627e453f877b15ea1de457e877d152e2b4c3fd8333181a367c7a5433393f229fc3be8a9715a60d2c3bd8af503aa1de457e810310063b44579871f18721f8441f846f1a7244c420284f7155a43541728a3b0d2e229457b8b4f066520fe1a587fb1d611e1e3bd89f914fe2bd43468ae30d023e0457b4103820611bc0a089f914fe1dec57a8787137238bc57e8ad323321df454b81d505ce0d2c285410394022bcc502814113f229fc3bd8af513e22bf4506877d152e218c569883f0fde20345048f4b0dba040c20184010e4200442888f09041d040e5698a0115e628144f88afd0ef62bd40a087ef0efa2a5c4fc8a7f14123d2c36e880d107e218c33a8a0d142a284450c806d04d63d3c4d38103199a1c8c4d54a1993e22bf40a08ad30fde28344fc8a7f0ef62bd45008af3140a1df454b880d14123d2c36e8863107e285450880e115c6055493a8f69043a0cb41b5919c942b0a6c4ab83df02aa3da2431c77d152e27c457e8141107e28045798a09101a27e453f877b15ea1df454b8a0d13e22bf4502814115a61fbc7a586dd10c6100c20087210022144450f820e90c720346b7839b073a09ac13888631422087419a81850e422fc40084a118d2e1c743b04a0d842a27c43bd8d9f15f22bf45008af3028227e453f8af514123254493897b16f62b4a504c9f914fe1dec57a868d01c22b8a502c77920bd01063f68040907f2b4c3bd8af513f229fc4dc8aad1a3a20fa500c7871c5e17d45008afd16fa050455689f914fe26e410a883b15a528062fa91c51c5927e64fc8a65140a36b45008ae2940b27e45328a0515ee28040378ae2940328042a48af2940b28045798a050a922b8a502c80302821dec57a861913e2417c3f48afd140227e4532821515a62e5c84f8aac940327e46a08a6493f327e43be8a9693fb41843e749f9937203042a8854d15c62bcc768877902822b4c57e881f231a2ab20f3c9af03cd27d63c18a9693e31e1c71749ed86de3f624f4c3fd13cb21f410040dd834e037408349e390ee0c6a4f0ce8f168a2eec34c87271f951c0e38187c693bf096c12b8882936f03ac7b94995880239b2199c1f916d23e1c1f083330281263e045872b22ad262e1f09058930311e4127495f8626041a4a4c13b0841251e63a894f20ae00424a2cf3908f524d684688d09237051c3d74917964e2c545e58b1c900b039c402906e91fb06fc44e458f8dce1b9418d45738ae615bc2fb858f067923ce20783fc903324344bc89870ada15ac503881891df0ce41448cc50ff9239e206831a91b324bc4998bdf131230bc16d8295871a0c6a0a5cc430541025614a8b0c806300c404a404f809e052a465c04f168123260278946860300c40278300918f013c5d848bb8062013c7dd48938062013c4644887809e00c460f4883809e00c484a4877809e00c48c548498062342a272c031009e)))) (q (q (ReplayFast.packedGroup 6 0x150a071cb030ab215545358b9715d102f603d91c28173125c2c8856a812b2a140be8a8680cb287436b403d832a0fc43a6401f87da179a00dc2db196a0e32006c7ab007a3b440a08513003e00343f780950ef6051c5688ad715b6186c223806514f61df4070868d152624a4493882712f602f400d80b8817b00f47688141001a1fbc3bd80650efa2a4c56b809515b6007c568814714f603844948827124e25ec49589050d1a111c30d87e90f56144c34b8795066e272c237829d01730ccc7758d091e8614ec17e87b4812b1dec3be8065007a3b440a0800d0fde007c3d58513012a006c34383330a3a02e410a8ad115ae29ec56c861903aa2eac490889d05ca136c67640b9807a3b440a0801f001a1fbc70a4095812a00343f48eba812b019401e8ed1028200343f787e9003e2b4404a836b1c0d025634b871d0ece3c7c1ba85d700da06a44b886d517421b348e881b680cb00f47688141001a1fbc00f806506e63852032c00d0fd23592028c06b1ad100363be800c805b1b5425e8764804f069c071810c801b00f400f8027001a08543bd87ab1da2144c0a0802d00360ccc03280e700a10196016801b066600f40068c1b003e009c10a877b0f563b4428981410a82176c0d680518b26147434387ab012a0b441508619088e18cc88d90dc805b00f40068c1b101a007c013804d042a1eac34b8c75129e1e5479084d3002219c419b803b18d645f42a086070dba041c05b88b9144611ba013c03d1a8200363bd801f0eb60034028806501721dec0138333007a15442c98215003e20343578ad10f2a0d341b4802c81731dec01383330b26147410a801f017225e448188a90aa214ec31d8fcf15a102e63bd80270666085400f9011231d0196028877b001a009c19985930a3a085400f90530a76240c4bc901114c101463bd800d004e0ccc28e8215003e1eac01e8ed10a2605040a580c1088e0194812897919b2186c30c8a6d00a229aa032c01f0296111c10a80bb0182030c010877b001a009c19985930a3a1eac01e8ed10a26051c37586e900a20c6c535869f0cfe298488d80b8801b085400f812f00ca0ccc28e8593001a25e407d4053860a2294456889d104e18c429d400d916a240c4548053234207540d180c106a214ec006830921d602f41e08830834707540298a6320a61a34725853b175611041164065825e085400f829d08de0b9c1d8806512f222d445481a3133a298c52c90530d1a07547258bab08820c1c116c6eb0dd2187c4f841a380ca25e44548215053a11bc1d882e7003e3a642a88a7c80cb0a74237801b042a1dec01e85f90dba051c406869700c904be3bd801f0eb503ee1998593003e00f47688141191a3852070c4470d1a282a05cc9792021007e3bd801e804f006c028812e803f00f42f58333007a20347c08ed1045a1ab43ca8337042a0bdc3d5877d0b26147423e8513028217d4070822101722b6455489b115ae2984172861901820dc444e88e107820f0c47f88a510b222cc29d894b1f5211240138323003e035c43581a301f502e62c9851d0fde32341dd897912fe2f7c48188a9105204b40298ca114ba3cdc0608fcf017214ec1db80270886168a116c80d20ca0382096c2e507da0ada029c025004214ea022c7fb110900f63be877b042a08b4029803d00060ccc28e80450b3a04b415d84831a6104b6401800306661e6c6968c390e3e1704871887f025a1f8416392390dba1b6c3da84951df50aee01e800306661e6c28e80450b3a227c4bc848308de0ec43da88030dba051c13cc71f025908b637c803c843f2dac871419f8d4209e2029c03d00a6087c0cf853e843f00f47bc90e280a715042f785f11c8a15fc836403d80a601140a087ab0a261df410a803d08de0a74199821f01df171428e87ed0b3a1eac64683bb12f225cc6118903179a23743e882bb05b615ac2b68fa507c213ac0888675071a102c7a788e510ba238c03680ef027214ec08e8549085a12fc175844b1d4e128210fd1c51b3500f610a8053008a05043f6859d0f5600f420c898512e6087c46e821505ce1dec3be85130282388c7c9889d12ea08b469683330d6e17142b5856d0c3a0aec219811b13b6186431283fd1382103a10fc77b0efa1474711822d1401052e54a80c114c503be052813d0239014e029804502821fb42ce80ef1402052c5ef821f053a2e5423781410fda1eac2898aab15a20bb470f83390efa2a5210fc5490089056608f885d081503be07781410a922aac62b8ad082971eac28987b3053a1df491c40ef8f56144c2ce81410fda26145ef87b30a922b441dd821480a71dec02280531f02052c3be80451f02050400d833301de3a520a5c14100360ccc2e2851d0fda1eac289859d0efa02540a5864702b21c5c38a821f004226c44d48dc31349087e30c87ed0b3a1714323851d043e1f4412086331ebe25e444f82e514ee2aa434088868c6718641dd83c1155229ec172833b03aa2384424421f8b8a14743f6859d130a2f7c46f8a271ebe01042b6828f074a044409f839d08f60c8c20b8167081505662e287ed18461f341d2898511be15b4088839d08f62cd420b4053808a056414e83330a3a08543bd87ab0a2616743198053130e26145ef8d4315b22aa456b86191ff5014e31980450282056414e83330b8a08543bd87ed0f56144c2268e090f56) (q (ReplayFast.packedGroup 6 0x17043c58d1506ba258c68e83f123322f7c1618a97191a2d1c1a983c104e22be4331814a878303fc1ccc9f907450d4e2ee8aff031a416c1998afb15fa0d2c56987f30f16258c5ef8a97168e1b741148f770b820d7468e91990bb600dc19a81f104320b1457b80ff0a8644bc33a8e1115f10b0e1148f770bba2bfc569833315f61fcc0c6834b0b820d7468e91990bb60b0c19a832f058a0c3407f42c384523ddc2ee8aff15a60ccc57d87f3031a416c1a585c11a2a0d7468e9199006e14f48f08af90e163ba457b418d8afe0b0c5568ad306662bec2ee8aff0fe63ddc11480370b820d3c0ac8ac10efe3e6c57a8af9179206343c58d1512c21c2c5e68af7240a08648c1418d873208340c642c395a60ccc57d85dd15fe1fcc7bb8229006e17041a283ed0f022a5c0ac8ac10efe3e6c57a8af906a6261c66288231b321e2c0f88398845317747bb82cb006e1704569833315f62bfc3f9822907322bd41618ac102b227d21ccc33315f61a2c33e868914fe2bdc85f8ae285870ccc57d8ad315fe1fcc2e08f7704520b0c57e8401155a0f8482d87d1130e263441488a907822b8c341839915ed0f061998afb07c22bfc56987f30b823ddc11482c320b61f444c28bdf130e208c57e867b058200dc28c87630dba2dec54b83978aa60d4453242c38cf600dc1998afb0efe4124241422995a60ccc57d8aff0fe60f841148aad068a0d741618961179a30d45e486f322d90d761998afb15fa416c5fa8bac84532b4c1998afb0fe60b2c2008ac102b233dc54b8987145e208c532835b0f1505461998afb0d1619f453f867315ed00de28284eb072e00dc53f815115a60ccc57d83590fe61c242e0818d1a2a08a45e4418d94fe0ccc57d868b07810546569833315f60d643f987090b82416c68a86850a2500de569833315f61fcc1ae87090b8200dc560875123322634414815115fa0d2c1d58be9083e1b74169854f11b62b8a0a8c03715820ccc57d8ad30fe605642bf403784520d740c68aad0b821c24569833315f61fcc68e87d3130e208c4c28bdf0a0a00dc0a8439986662bec32883450fe626e431589f506e70eec2f382e51c410b0e1998afb15a61fcc8df415186662bec56987f30f922bdc39e82c3059246fc569833315f61fcc384867d0d062bd4571877f11b62bf436e86ff0af22dec2c38a97090a05441cc418d95a60ccc57d87f30f92141438485c1031a416c1a58d150cf608a41b98af70e7a19f43418af515c643c45b385190a7a03ac227848a86e70844529894e84531c8c7bb418d95a60ccc57d87f30a0a1c242c885a30efe0dcc1148af500222bdc5e5818d1ed5168e2c88ad306662bec3f987090b822be41a1877f15ea19f43448af717062b8a2c8cad306662bec1a7857f8f022a5a1aec7d706ba202c82f435d8fae2bfc3f487090b821f344c3882306b9144e01b8af686bb1fa41998afb10162bf41a587d715fe2eb45698f770e522bdc341868515c629fc2a98a6506a20d7454b44eb859e44921cbc39715fd1396167818f0a0a004226dca650666154c57d430f8aa6299206bcdfd1f52035c18744c785ca3e3225fc5190d4a1d7a093c6851cca18843f58c2711623f140be817b09c901f6369827104d601f400884a71c72049a255c54f15c5120e57a867d15ed112e3748322888f32ac87c910886eb1e0457e434b86ea111c1998afb15a60d6c1a58a64889318646138842888f0ccc57d8a97069e2b4a219cf771c2510b63338afe876f0fac205437385920b347b4839b13f20cd2154c9f9073508a628282110e66455419a415986662bec1db8aff06fe26ac8cc816919ea0e9c1a78cf717ee04f41148420827b0e9c17388d711aa22a445f8303070e46a415a8175014a04f40ac422986662bec1db8aff06fe46644d5816917ee33d41d3834f1f3e0dcc11488d5083e0abc45d4229874e0b9c45388bf06060e1c8d480f7056a04ea0b4c3a705ce0d3c4c38985131a22a441188bf1052322c181878b070e46a42108285083e08a40a182a902d2226220cc68515ed0ffe4038e4e87831dfc57a43b79b0a0dd65798373866639c2067c7ff019e438c5c88b8f1c89068e0d189e686d31894207435d8f560ccc57d89b90f16153c33d8ae3008e01bc57b867d15ea14646d0845108da0d7457f8369002209845568ad306d70c044548cc5197e14ac3fe43698bbe03940d3860f020e05842de435d8a32201c2ee90a117ae069c008435186662bec1a5878b06a229fc0378af70f0619f457a435186662bec3c5805f0d0a2bd42638af686970ccc57d833706b20d1453f860915590ce6221863500622272183c629096d0c160c68d5485ef01e41ff42b98c32305c15c89e885771e9415d42d18a920b1e80c853e8577227c25542b797b207aa14ecb2b0fd20a74150cecf1a723a3214ecb2b23ca1fa415b82bb163e0a74150862116310aee379827885432cac15b82bb15ba2b2c55083a7156e0f8c0df800315f61ea428e8f25160e273458f889f05410aee3c091e4856f2cac3f480cf1d9e34ba150c51d0bf612aa14ecbe70e4a46445838943147e1ee46f9422d8a3a255210ac7b10f6a36e4001910c836f31e41ae41ad83fe0fa418e41a38f56417c69e88070e3e0d2a0a5c5930b4e26e42c7412f87fa0bc442a80da821b0d6434281f90f162d4480340fb88e21a646548f5501d6) (ReplayFast.packedGroup 6 0x34e009800f0f362ae45898b1b01a60034009800f0f362c9482d86b715be0d141f483eb02c635245e584ef13d9058e009809120be0f840f8816e81a70034009800f0f362c9458d867d157226fc36e80390122417c3b7876b02c62b7c1a291bf01a6258c4b0896d03fa248c5a788290c7e18f418f80fd01aa060c2038409027227446e880a11061060e009809120be05be15087e70ea63b6487140d38ede034a0b1c00d0026003c3cd8ab9164a1dbc0f88adf01a70d145a991be80730034009800f0f362c94048905f0ede1dac00c8273141a2e8c4988b57015244dc55c84f30dba133c1f08adf068a034c18b83a5045e269c79c815b154600e40b18b131d12311c58d867d237e254c4b081c9169e3114122416380260244378893081a7004c007879b0122417c5068ab916ae2e8c00c8273226e02a449886f1001a13cc009809102de055c77a8039001e1e6c5928adf068a0f8436e876f0ed62c4c069874b0d9a2c6c33e91bf12c625844918b4f0c7e0c740e481f10489034e0098ecf20bd00e600687e90c264792009c0031a2e004c098803922be09cc06986db138624c436784b323da105a069c0031a2e13ac0094065852e340a01cc0031a2e004c09880390e420a5a01cc4b50006345c0098131025601b4032857d0e4200e2032c0031a2e004c0958577137e114a009c00300ca2f441e5801280cb000c68b806508f60e741d0831704d629240598beb002102ce0c7818b0b0a2e2c05a406589ca000c68b8227001a000c68b84e500ca1e5c8218141074a2a9415180d3126213fc0b186f10306090c58a81c90166254a151c0031a2e019415191c300060f2e3cb872f02810a8e006800300ca1e5c5528d1709ca410c1518141074a1dbc216805d0d5214141358f4f162a02dc36b83e1016602d4259878b01aa44544b08011169e3da423081828547000c03287970282491400184e51a2e089e79c83cb095a034c01c916880cb003427280031a2e2c9456f806506b60d3c1a28a7115462ae427f85731a99019600680032086139468b806507923ce41e584ad01a60a8c8b4406589ca000c68b82271ed213fc2b980b502be32948198391080601922b9c0031a2e139407584ff974649d425991ec844f003456f8aa3164a0e9427280031a2e33c455c84ff044e034c49881630de22c4c12181c912a619f43448b1b0a273a3c57742438006345c93a917717f21602113c227016a03546498cc511ae108407b831314e1089e0068b250006345c3b78b89060622944538b4f11aa0c74230841f084207c406a8227032603d45458a710212041c1218245016913fe0af8ca520660e4436a44e58006345c27f84b30da20e8c19584e50a81141600181410d522a9458a80b3171113fe2c280031a2e13941d1827120c50e7e1ad8a728027000c68b84b517a2160c1518013052d0a8e0068b2523a24612009c50504d647ac151839f1efa0b3c00944eb82621c8226dc27108023f9224bd0f321121cb4008415d808e1ac400185190bc21854306849302ba135c2de419f8156127424b819e855b0bb47ab82ac89572a7c4dd8a868917000c00744858ae6162c2b742938d8e277c362414591ae261c0a2842517ee0b6c43641c383860a4a241ca0504bd11162228c0088df0ac4441443184e23e2c3668da4845f09cc02e822e885b058c1ef441b838a0e646bd42339aee1ec42ba8a98820332d4119400d801a040220cc2e70232227c4b34397832e0fc421043098042008c184437588de2b2a0a0c141164d0dae24e849711cd0cce90486d90daa3f7427f80fe801f0ccc57d800f0a962bca1aec2210d0a0df44258c9c814f0f9c2df841b10ba0c8c13e8eb880032fdc17680a7000213321a9d1011c8a039c2f78c4a86a31ffc150434b85d6103a194cd6b06250c3e1fc900085873d1485d827121c5068e0aa8014831b3e3435f418787fa0bd42074037828e3ff2007c00f155a00dc70984da82b314647d3400f801e2a5c0ac833315f62b4c2a9854f14ca2b8c28c835112c62f7c3c08afd030e2bfc2168807195e207456041878f022bf40d1833315f6153c5718ad30aa629940ac835112da20a44b08b4f179a0d142fa83ed173e30d43848e8f15ee3f1c45d8f9f02f21094086900705a629fc0f8836d1a9d0566569833315f61fe41ba400f86662bec5698315006e003c3f487f90fe62bf457f86670a9e2b8c8528329102e2f5a007c33315f6061c57e84ab15a605645608519101600dc1998afb0aa633e43068a650352069c3e18e670a82003c666847a830f2b4c0ac8ac106662bec1a280371372153c571842d07da0c041b58cc515ee10c4649415190e6076a0a5c96d105225845a78963117e0f8c0c34037831a2bf41a5833315f6177457f905b15a61fcc7bb80370b82052c33d8151155a347461a8987130a26344118bdf10520b0c1dd8a97061e0e5c571430f86960ccc57d86831e3a2bdc66a8a7e85871ec420f86dd05a608a63b086050ec5061e17683ab1a7e37341c381f1187905461998afb15a6177457f87f3045205445608159152e4404187415182963ddc114815106662bec878833514fe086420c4151829619ec2ed8f77045200dc1998afb0a7a0f040a88d8d04da2bd457b80eb0d061a145718a7f0a32113c0c3414b831a2bf41a5833315f6177457f905b15a61fcc2ed8f770452))) (q (q (ReplayFast.packedGroup 6 0xbb43ee4243801a038c048819d0306479409b80390296074c001800f044e258c5ef858d008a4362117c00d23ca2c0c58d858d19d507b600691e516262b144f7888512f2079e411822683a700343a28b971f45071601c871f2176136c871414b801a000c071819d01222c445838039026e060c007814b1be600345928dd3002600345838acb008a25cc58c86190a3a23f45cb87448297003438f814b0b821f9c5b782c7001a038c5ba414b801a1c7c0ce801301c647940348b250006374c150814b0fce2dbc00682d1160d052e001800f21c6068c1388b71074a1b5c08887b3092a32f42b740398e3e07140e98f9b001a1c7c0e987e70b82071409b8183033a004c07180910006003c0a581e703da440401c8a67160e2c24561835b211a05ba01cc1d30006003c38f809101c606740c18137038a1f9c2e0814b03ce07b48808039002642342ac8c7914e205bc52f41ed801a004c0f68aa115462a448468ddb02dd07b600691e503da46ec4bc88a91046086c58890091595086e84691b083db00345928acd162622bc54541e781c606740018b7c8297003415391e50026456c0f38dd30b1a2cc481f8ac302962aba0f3c1e7001a2c1c5658a8903d639f402241e7a11a08c4598903f126a47ec4d68ac3158a2b1c53c8aa717c625ac37586e908fa07e41df891d064635245e584ef0e9d074e0e2806922d9071638f90e30fce07140e98d3b0021077600681dc83a7003409b806901221c7c23684fb09ea1ad436b87630522263a0e2d0e30a7d04de034871f000604dc4988f8b16be438c86781e7217636dc141413780d204dc38f86d50006074c64382c5038a01ac81e89250d3607b410d421d97be000c00792390fee2b0c3ac8a9883db438c7ce87e683a7003407187b9232501a600186f703da01a40e9874b0d9a3c7c6438ba080d300340f686f70dea1b740ce80e30306479404880130e3e000c007821d045e2c945888b19041618644b980690a3a23f2034c00d03da01a4565422f800608bc0738543207a1b6c6438fa308da391419a422f801a4794009822712c62f7c1409184844f152c5808aaf20622c0a10ec0e302c5082e7fe8d77158507b6071871f00062d7c150874b03ce07b400685ef1db614fc2a089f718e611cc5d1831283db1c7c5af8b6f1f3600420f3c4312221068e87187db1b05060e006818315b9067637987ff04f1060e0718e0282df1fe43804083801a0d2455b808315b9024604880e3900e46f2054c0b7020d0246054871f0de21b4c048816301c63e8a04fcb5f126209c400890e3013d02a60548163801a1d12054c71f0de21b4c04880a901c71a9400180e3099213cc81e84391e52193c3c189ae81c71d8c15e829105c6011c248849308da10e2054c00d2245027e25884fb0626151a048c6f116c501a60068add00d23e1407385431c26438c10f87db100a2c646399101151248ac55086dd0de2266458840698e3e000c073854308da11a472287e7066a438c16280a8807300348ff880703d9007600e87e9094a34e4871401d801a00e403484050006199c048809f16fa038c04583c1058a28cc073801d23fd038e202800302de106c519830d182606148718fe10021027e00680690f090246392821f217500e62028335007208640b14039801a10141978337066a07c40348003001e004c07181c51af608241d18039074a0c34044818921761294333870901221fa404f8b111ba62a2455081d50415038e0c18405066a038c10e4183801a01a4202832f066a0b141cd830d0f09007619b801306c240fc4b18bdf123600720b7cbaf02de0aa2071d0e3001a199c8f28405065e0d9c1b0833504220cdc034837f062a000c007801321761c24395801102ce02440a3823312f2208c07180b10305038e3c589f30cfa038a048cb1301222c6a0c1c00d23ca000c00787c900262c9458f8b111cc62c6456e8b071ba629bc3d88cef033a25ec29c893d05661c3417b41638e4a438c85d409f9a5a40fc846896312d22f7c499865f1636027c5814069801a058c7a2840500d20cd41628d7b065e199c0d183670e89058e2028069066a058c0e282c5072a2eba0b1c405074601a40b180690306055437f8667080a0cbc19a80030116021c81682cd057e086400b81e7044e1a9490142278ec6193c268851b0902150a0f3c30b03cd068e10e87251bf21a4485d850114ae41e20c1d01b02c7438c2a04069880a000c0348399073501a60068163080a000c0b7808b05920b1415e90bb146601a41ce8da301d61e0c29e80e70cea0df425d86a7087a113c3268e7680d3000c202816302de0b2485d82bd0116494466680690976199c29e843d089e19343248e7682df2ebc13b80671999058e202800302de09b40b1416fa22a00e20b1d0e3217603b488f40d38006003c0098b7d1e2500e61cd81a30745004e00991b90006450a009c01320be1c7c01c4091801a1c2459283dd065e0cd43f48337072500e601c81630026024482f8b7121c500e600980d30072024403ec07d0da9058e009905f0fce004c06986d301221b54138905f081240ec00840b5818e02d2069c6f10026024482f80d30fd20a82069c6f50026003c3cd86dd0122417c3b580d3062a101485d816309b636d20b1c00d164a3a2479c82c281a70034009800f0f362c94048905f01a6199c5a185550a25) (ReplayFast.packedGroup 6 0x14747b18f5e86832cbc06983410305162e1738d708b07122c45544358d3608444c042cb945e0b2c8804355952609841a48ddb06aa357c53041a9835214f430742819f6e10d20a9c68102a5013e3cd804e80d31dd403442318ff208c20f6c1ed05010fae1f58c3a83a30744931407d926201f205cc7a50171157e2af85bc802b157c00a40178abe005a007c583001d15f62be800e8b0316040074585a43e003a2bfd15f001d04a6094800e8af716c40074125824a003a095c12b001d04c6098800e895312a400745778b5e003a2bac5e9001d15ce2ec800e8adf175400745558ba6003a29ec5ad001d146e2d5800e8a2716a400744b38966003a287c5e5001d12d625a800e895b12b400745078ff614161dd84ff8f56004c3d944fb8f56004c64242938f4a0a4a27cc3ed11dd054e0028152898f0db46284319925a0c62034c76f00d10cfe19f84c684631e7411844f58f3e224a279c79b222d0096012883489e33dfc3de4045808a0dd2080c7a10201006e3d0801a82db1fcc0b644eb802639e2272c0131fa5136e93b809e80c7018c00f44d183da449a267c3c1140505be3ce816e872f1fd41cb40b98a3a02e2264c02113e1024e262809289770d8c4b742db8f420b6a253c7f50a0d12963f98fc681bf0d8c06f4481804a20c2239c023102911864ac80ee88a745740a044418d3213e221ec087132d10e6393850e886307bc6ad442d8f4a1c32213c0fb1d6d108e392809c883720fc04f44178ffe2fba204c57b00f5101e67d8374880b3b7407743eba48a05021eed0a301dd0f2e84580b2878337040a04399886e178a0c0c18121950986130834f15aa0e6487743a3a0ea28541c843998692376c130834f06aa2e5c53043958b0a003a1c9ca9306b6296c6ed83491abe098654c8a9306b6296c6ed8349172e38320aec6b104c2201c0ae439181ce0d9c198437d8f461f421bdc1b9126d0de60738fb0816b0c4c05a435d874e38f2006c00d06b90856006821486ef0034761429d801a0a7215bc00d056d0d260069026861b003448b430b801a23f20dfc00d037d0bde00688ca85a3003477742c7801a404a162c00d22090b0e006875c855300343f842a3801a0de214bc00d0e6d0a0e0068e6284f3003463041eb801a07aa138c00d225109b60068ffe816300340584245801a2caa121c00d166508ce00691ae845f003491e4227801a476a105c00d21f507b600691e283cf00348f241d1801a36e20e6c00d148507160069042835f003482241ad801a39fa0d1c00d18f50676006837c830700345444165801a2c1a0a5c00d139904de0068adc81df003458f40e3801a0dda069c00d156d032e006880e817b00343c240b3801a2c9204fc00d15d902660068aa081230034537407b801a2c62032c00d1621017600686b4808b2b1c6a48ac480830034001913500262c1c59281410b3a1d142a48aed1c822c640208acb202639d41f383ab008a13c438b85c10bfa172c4bc897312fe0e347098cc5117a20a444a81bf03d6108c74e838680830034583854915da390458c80030e8a2c942ce8141226a004c02e800f0a3a17140208065130a2f7c46f87b30ada0e94088839d1a5211ec2f984170a022cda032c00d160e003c2e2837f18ae1f4455b83e1220203bc5504041801a05040208c571ce5010600681410b8a14741bf859d139a1adc4c3898517be237c3d98c2f013215b41d283bd00821864088839d0636227c23d885b0156384c08e8167082d01760068b07164a16740018141226a004c03280b10f6625cc5e6807b1c2601747ff916680f7170483189cf1c121f44138915f1321019603d8065139e457c0648c6680cb01ec02e80bd0e424054048405d816601748e18065013e4054216839c80bb24c45b28273143e04ac1d0805d2151027e8e18065202a10b404f40b3817a01ec80a80650b0a12b47218f39013d0196095806522bd027e5f5847b17a202cc008409186f604c40e680b280d315ac2b8817520a900e6551858d1531000e38f806903da07140a581370306067407180910072000c3518862807300345af91e516de00443f38b710b82044406981e71219000e38f80e300d207b40d180390136000c0ce85b70bde1f9c5af89310daa1b4c03e8391094e027c03681af019605920d1c00d0e3e01a40f681c50542052c01c8221026e0674071818323ca02440098003001e409c10581a312c61e2c0e8867d1f8206b44f941d181c604dc0a581ed00d22c0c0e8855515d206b68fa8426834700348138003001e2f7c0d681a3160630dc54e41ad951e30dc55741a38006003c5ef8233114e1f2435b81a30f6616342cc859713de26f454c86eb1b5e0b94027833d129a06b20d1cbdf1246000c00787c90d6e0e941dd9179077e0ef44d289090dd219f4027833d129a06b41778031034620543f3844116de3b8454a41ad8cfa1e2c4b08b4f12d224cc47081ad0bee07f46b98d4909de1c6a105c00d204e47940098b1316362ae4551867d0c320b943c587dd12c507b6006809101c606740c181370072052c0e9822123ca004c001800f03da089c4b1896112da248c5ef8b4f105208bc33e88cd048a082c12186eb158642c4557804f07560bb41a2889b083e06b416c4245801a038c048819d0306479409b80390296074c001800f03da089c4b18bdf045e18640098acd1572)) (q (ReplayFast.packedGroup 6 0x2160b1800700ca07040428165022a04dc0a780cf01650706003806502ca152404f8693053a05041bb8783210e420c2ce80b105ca308c0cbcec101a505ce1948540829f1eac3ba87731ca204861728375003a034a08ac7830131044e0039082810b034c172908280ff1b2c012c4950af9001e03f800701de16ac0a0879f0c560a0c37186e10c3605940a5829d026e00940e082e505d20bac0698113130e26144c68cc1127220a408a82fd05fe0bec06180c109920e5c20f8421068e0c6c24080910cc622447568ba50cf61b2c24e8499085e02140cb807b109e300208ac13702ca052c0b18549013e016c5cb807b106e060a089c2f9026e1e7c0a58fc51a3e129c5fb87d1022605cc03d8713032e171418d885d0a12045406183b90242053c46a41c18c56174c14141738f3e347c389817283371e041414173894e2fdc2054025828203bc13681630ba604dc1f883ef07c20a743ba879f02ca052c17482eb0a92039c83a8e0b066a060c19b81f103aa066c38885c90f9a261c4c28903115224e40b9859f0186009429d419b83aa03c41c682f7105a110c0218203078e01ea0b9c34706362244206825f09322d6a03fc0ef0b5605043cf861b00b601ec1bb817307c209b40b180e720ea440470583350306026419b81f10d020754271807e82e7066c06981730a3e1484077861b0b560504003805b00f60ddc19d879f0dc6052c14e8fc5130e261466089390382060c3408eb300fe3064207888d11ea3d345ad84e7192107062d5814100b60ddc03d8163172e16bc04f419b82e616ac0a0805b06ee01ec00380ef0f3e18ac14186e30dc2059418a81c10b921f544c38985198a24e40cd831d0f020d220cdc14102ca172428f852106ee01ec077879f029607f42ab840f063622342cf8f4d16b6138414e8137033624620e0c51f0a42186c19d879f0dc605940a581c10b961f544c2893904b207f4207847e84b31e7c0b285cb0faa261c6608cc50a060c920e0c33b0296189c0e0893313120a747e241c18a3e1e7c370861b1802327433f863908ca23a447688e30b360dbc24f825916b6070449f41738b56050402d807b000e03bc3cf86e30c36059444f898702e617a40a0816501de01ec1bb81730b92172c30d879f11c224bc44f893b067604dc1f683ef08160ff444588eb075e097c0dc80051802327433f8464875f102c471879f0c362d6c6488005085e328c600868113d10cee0b285c50a3a05ce14e8d80814b14743cf889f121a261c2b58f130d76029408e81730fa9047e66a8401043206741964115826e02643cf814b0f9e2fdc08987090e26065c18d85ad20f5044e3cf84a70cc61f3a042ce130aea1ca482b405b82ca058c2a48695013d001e31580ef0b5605043cf82830dc61b8430d81650296175404285c10b8a172c2e48781013216c419d811511521794089840b04b6227c30d85210a3e001c02d835f11ee2184648811f0b6e24fa003c51f0a42186c1d78e91070e073c4618007127a23dc64841139152142419181131d22073c2cd45e591521e7c30d8713113e397429085e4822b0264077879f0296230449d8115070e179c1d78a18822b02641bf80ef0296096c12e840b06460ebc1198111022a16041ca82f70aee10a481a84b88b6302640b281410b92172c077861b06ee16c22f4c5fb1f89179e1c786cb022212541ca45e58296102c17b8323039e3a422d8c79f053a04dc67a83e7074e261c4c2889f1cba22fc290838704b6097417b408581de18ac14185ab0baa02142d845758aea143c0084085810a059410185d686770f9c09b42038a92386404f41138186240c454853b0c763a42042c65102821e7c37186e10c36052c06983f30f02026404285e504b61af482787d50a42166c2ab8987130a214c43d831b1152331445f83af1caa3224265833b0226080c06d83248bcb02643cf835d81a60fcc1bf829d026e0d7450740858132034c1bf879f039e0a7409b8a0f074e02144c345b181de18ac14185ab0baa050403d83770bca1e04069879f0c36403c4c38e5d11520fcc827898d0dc61b840a580990bce155c264831b075e16c22f3c61b04ba073c0fe81c08bcb18ac14185ab0f0202640b28141053a04dc71183e71c7602442f1cb970bb3152404f45d78a9a02422eac2e70ba71e0404c45bda2020b2c20a8d4b1fd116de462838e8b6302640698349197116be33f807f03e20e420cbc19b032e0a522d6c099048606b460a81828b5703bc24587a50c560a0c3ff81650dba14740b18549019e0a84767809f0b561f7c3f0919121c628fc16087b90ec21ac40ee45ab8ffe3b3c39690e30e75087e3d288df043e12742b5421f91be238478982f30d4105767228739043e11e487c85468073057454c88070072168e392909c82bb00e4392905c8073000c04c8a9d02ba2a6c33e8a9309162a7c3d285ab0b5a2a8c2d187f9028e00e22d6c9d90916147404c8a9d02ba2a6c33e85ab0f16258c54f848b12aa1ffc2d682a1152116b61bf80cf204516ae1c980988b472a7c04c8a9d0cfa2a4c55183930ff248e46828c9682bb2a7404c85ab0b461dfc1c98aa32472026454987f91522000c54f862109161e942c9859102de408c342868314ea2a542a9815d14b516ae04c854b0cce2a6201cc8d10cce00e22d4c5930a3a2f7c46f90048b472a642a580988b23) (ReplayFast.packedGroup 6 0xf9c10f904c80d72ffc111406780d6019c2af419b81de1e9437186e1026e00a40a58279079e1e047a7839b01320444133826305d60ba47898011121a27740c28903115210a419784c9066e247c41c41338f4a227c486856d0ad6044435d904f07c20f9c7a78374810b00a4003808505061984709813282af03ec09cce13058502163bf80848267202c7d38519058502160148587026e001c07786dd002602cc37386e5026604140428011039e0a9c0cd807b028207143108377058e09e42a080e70122055c16482bd0a7e117409c81f30c161d820abc14b1a1e055a0f9c621054e1b94373814b0dba04e40ab82c91fd9055e75086210a3a1b9437381571802057462487cc82bb1b9c2e685cf00f20e34448858f1e9a0efc61780bf033225ec4be883d127a15a436541578a3a24bc46c85cd22dd04e60a5867b0d4a197404f88d90b9a2592042c0070052161c0768139010a201c72287e2810b01ec05980ef028207141bb82c704f20cd40f88157134625e4660808482af18ac12c4139805203b40b38087000e1b740598587026e03bc0a581f3027206940ab858f03220f8413c815d06ea05040e283ab0cc60c420f9c69102660414059862b0b0e04dc2af84d70c9e1e0c84181c9038644fc70987d901fe02440e28f2d06e904ce2c385f500d6019c2af8e130122198424581c5028201ac059813701de004415381cf00f60ddc31082c704f2098c1cd83a5053e3ce46118311134602641f8897901820d343a0890311523304181877509da1974099853a839f1a444a3419b9c8a08aa082c5130a7a01b2005c00b002102967bb860c810b309460040538a2215bc309402981de014c24581410f3e021406980070dba04dc136819b01320d24172810505060194168851b0dc21b8c40587c7074a425c28b80291ca622945a7831f01aa044a014c2e50bea052c18d832310d6225c0148557113e238444e88d71166229418e80a5063d00a6172848b0282073c51b88a5114e2d3c46a831d03e607ec16c855500521072082c0d303360d24029848b04da03bc0a0862b210a026417281370f3e052c37386e501620a2400f881f1152397448780c31021014e09b8085059e02cc28e80ef0f4a034c00385f502961dfc333878100ca0b440a0826d01320d2437086e305ca238444e88b311aa22941e68c931ca60c8c435889700a60e94052c4cb0f6e0aaa029c66704da034c3c08099026e1e9428e82e511c222cc64988a1114622744528921069205043bf806510160dfc0a586dd0f8e161c4e3832500a6060c05288db039225dc04f8bab020a19ec3b040a58296034c09b806501320d243d2851d05ca2384459889d114a2284451805303061b843718e530636214442d83cd03e223fc1518297045e14ec07880bb014a173c06d40538dc21b8c1728e530636216c28e87a503aa07cc02990eb05f50c9614882dd1fb90aae2ff841d05560b6217fc551013d0bf62a880908287240c0a1853a85f70dac6f342cf859e05040a3851d01a603bc0a582fb0d721e0c04c8809026d0bee0a382cf0282164c3d5878304da07140588310859f0214333800684ef14fc0edc43b1b7505562aa858102aa21ba0b8c8c1130e076a042c19b069202640698375026e0f8c0778171050602cc31580ad11aa261413b848b0a3a02b445986e70c560e9c06983e3029636640f8842300f607ac31081fd0f4e162c45280c3010a28ea13bc0b3026e034c0a58141038a0a247e288a906e505c61ba8137033602641d3834901a60f8c0df8f7f000e03bc3d582770a361dfc84382d10dc21b8c1468171039e09745e08a36851b026418188a5117a08cc2aa81ca82e30dd404c83a707c6052c06184c90636397428f885b11820ab40b8823284ef1eac1ba8137033602641d3834901a60f8c0df8f7f01de052c28e827700f61884116830b0832162c44f913b125e229406188c103fe07f451b8387051a1af484386e10c72132418d865d08c60e3213bc277044214741ba8137033602641d3834901a60f8c0df8f7f000e03bc0a5865121fa050416785a10f4e227c89d8985114a230451b8387051a21c437081da859f1dfc1684277833602643bf8202844f188409a4203830614741ba8137074e3dfc069806505a217fa0cdc7830335076e1c483870232045c35e825b06361f542e6838c839704442c041138aaa1502042c1db10ea12ba003c00700ca421404281cb0282080c089848b053a04dc077807b0c421e941dd85908407001c0f780648397001c03281cb03df05940b185490d26027a0c4c9dd175e11dc0c281890a8d072e3e4800700ca059436e83770396080c14e877f0166032c2ce86a703de0b7c3b08227059e0e94188826d06f2058a0f7c1650f920ddc14e80650efe02cc0f786a70b3a032c22a82e104ee0bec1d2831107c209b483a816283df01942ce87c90f0602c42a68311012207bc13642fb84b2217c1884259885604da113c6a708aa1d8416782c90735080e1ba800700ca021412c80ef00f618841bb87c90f3e0594101877f016616743c18099044e38d41d8897b0a42147c6118311127a172c2e483f506de0bdc47b8d2484b303bc19d807a839703bc3cf8085000e05940c1829d00ca1e0c843908301621b9c372859d134606b42e889792056072c72e84c884071dfc3c641c18566120a0a7c6ed1f89))))) (q (q (q (ReplayFast.packedGroup 6 0x1b620e4c593203d070e09581c116ca15fa0e0c4b50da506f61fc871703fe27f20d2c0ad1735067e2fb8f01081d066e7c5817083133ddc0c4418f8b8206267aa89fe822b1cc408a41858da6287c256806c82e33ddc39d415f839632220aec951007615020adc03b12a1053e02386ab0925045625986d2811701b40958580810b12cc2b7857c80ff12b42be40778256003a01ecab9003a2b32005d26d001500a60148007010a00f44038661195e125c2888e44807b022c0a083770dba001c0148085004e1dfc0e280ef01661b9c0af8e1301221b94009807b026e057403b8cc1022a07040a5807f127a0c540ad803c80ff25ec4c486ed0f9d00f62be84950c42052c03f86cb1122223415881b9068e21f403c8201077e0d5c01e411581de00a409b8085011601ec01386dd000e1dfc00980b30dce057c7098091028207141bb815d00ee33044548621029604544c28bdf127230bc2c788891a1e30040ad807f9e9a01fa08ac4df0c5603bc3108c270cf615f4690864f03923f3c84140778dca1b9c310814b127625e44c3814f185e33d43e787cd09be01dc274858f06ea16e4365888904aa3d3412f80ff180206f41d2892f114e320c08a415d9c2602440ae8e130122198429f801108da0bfa0aec0b3028204dc2c98ea1038a1b9437380130c42052c15381710b9a057446c81c082e302cc2c9851d038a05040098137062a052c0be8d81058a261c4c283bb1982237c2b58f1303f6067a0afc77f0166004c03d8137062a03bc0a585c10bba3ddc2aa8141038a0ddc0be8987130a33045ef88df045a14742c99011058e3c4c2b58401033e45bc0dd82bd0592453c33d822882b718ac67a8985015a420a099c57f0b010306709866121961842013c085000e0a0c01385db0a22202c306402785061e0404586dd000e0a0c40580850f8e05c401484170e7a009c28c87650ebe0a6c35882e2804f022c01480070506105c0b8873d0022050436e8085101603bc03286e30dc21f1c09b82970266009c060851707ae1d7c201824704760cb2060c29b074a425c03680c102b606940af8091046e08e47b040278dba001c0458283010a202c3e3829702660194014841702e21cf4008814101de0e9437186e1026e11543b28517212e03040ad8091047a08fc0134171811600a400382830dba021440587c700ca03bc04e829702661e0410686dd1016105c0a087c7074a1b8c370813702b6425c1e882790a2e0cb41b38f4682b703041c88090818302641ba82e707ce1e7c0a58c8301820d344548171051904ce405806500f604dc0c1805d00a2425c1ea83751e2e026204ec08710161f1c28c8ef702661d94166809c8267202c28c8ef7010e1f1c15f809d866a185c07390ca8117022c141809d0d221b7400380290cc2253c60a9057002214448b18762813b022c1418029039e022c14186dd01661e0c05880990d22193c0148137000e04cc866809d1bf216b40a081c5042e0e640ad876306ea0b4c1f380ad11aa107a099c08b05061e0c04c8133016600a409b87090e4a07140c7866d03120dd4201839d030a0cd20c4c1890281063e0458725038a050438482830d221e0c04c80b3005204dc654815b06ea06260568f0282b7021c0148403031104ce04582830d22021401480070dba04cc3c1864f07b219d40ad80870806063c0cd8ca90311066e1cc866d060a0cd20c7c691182a37e44ab83990ec5056e348894f1bf2415c5f983ac8267022c1418029053e1a4463a81cf010e070c3c183d907be09e448a410f8022253c774408b810a1b74003880b0f8e00a4045851d0aaa160470991810c26145c84b81548117021436e800710161f1c014865101de022c1e7829f07a60a6c1ba877f0132019416881090306073446d869b049609341b3804a821337b409b408b8dba0214003880b0f8e02240778029074a1eac04585190a2e027c036909707aa056c0af837501320b9c084810f030606b465d9086821f063c6ac832b1829042628c809f02660424198810f031f0d9c1614109864e042417e4133866a0cbc108810fa1ca0672045c6dd010a001c405802901161d943b4894f0cd244f4309818f14a5022e36e8007101602143e3808901160b7c8a4801081171b74003880b010a00a408782e30e8e3bdc10c860d21da3ba2044c08b0a221c9c3b2875f05361a6c1714085800e00a404280890266202c0f9819a843f14743cf83e70faa261446f80b9043d04ce00385db0109022600380850a2200a436e82830266022c04487270d2242646fc8b930ec611d4171829918e2193a0fdc1bb0383343c600413381de01ec310813302820ddc05986e50dce07141418007010a137c2c381370bea052c0a781c10f0602c4162831107e207ea0e0c58702821e7c26f851d113e1e0c0598141026e3a840e2879f013202c464682eb05d20b14188897b0b9e0fbc49e81c105ee127436541fb87de1d020f9c089189a039c0ac419b811610cc161414f92f2261c0a74133800e0214288808b00521b742458807082e1cac14187e50ebe1a9c033820e810b001c04286010c0617042c3813701de052c36e85550bba3ddc2ef87a50a3a05040f989c704f60b743b28709129e01ec31081330efe0194370819a83e71b7477b8141005203bc14180b3038a073c03d837702fa0b1c4c2916f0592442a0cdc19b06ea) (q (ReplayFast.packedGroup 6 0x258445f8bcd169e0e1c1c78c29141e2fdc1d38175045e3e3454741518fe62f345a782db031903a61488b951efe03a418281af15c22aec5918acf163a0d1428e82ed044e188444e8777151a44ec15688a5118a07f4127862b0f022a941d38c8b0232320c2c5838718c6095c0a88852849f202c2a78af10aa614643588a731f5a011c23484c70926116463682de835f1dfc0748291172a06bc5548ab1156a2acc3f9867d20b23f1422e898710461e2c8ba82010a9e3eb455541af81d234b418282911efe2e543c08349204606bc4d88adb15ae2af45498ad90a3a1e9c385867d22762484452904f0b762d740ff8e550b9a173c14a41afa0460d246968f7f172a1fcc0d7854f0f16154c28e83270472238444e9133074e22cc4c288a50b9a173c1818c290176133211cc239157d06be7bf896312c22f34614851d104230c2074c2911efe2e5413b80e915c22aec5918acf0a3a06bc3bf8b14835f0d1430d82ad227603540f8854f15e21a642388c030bbe093a074c77f04ee1e0417e83491efe03a40d787f31b562b5c28e861b0a9e44ec56881f10d322ed2074d02306923dfc07482e3114e1e2c33d8f7f0a3a153c2a988e118ea0bac5738a6908e241c406842eb8c3618bc2308ac885c7408c1a48e1e81d3408c1a486511efe25845e68b4f18520fec7c687090d7e3a3c1718ad7157a2a4c28e80e885c70d143f986511efe258c4b08bcd169e0b6c171877305d50b8e7bf851d11c20bb4203427790161e0428d8555047a09dc16fc3d70e050a46405877f0f020d2414889d515c22c5455d8b23154a186c17282e3060a2c7428e87a50cfa255444e854f110224844528af117522d7472985191cce154c1918a73105e05c40218ce7151a1ac40238fad05be124c234851508b10b8e148854f05fe2bc2148c7810efe0b8c69683050f420a440d789d90fe62b5c5548ad90a3a0b942a7870b0cfa3714470841b14f624bc60c845d0aa63eb453042918f4234b41a4829115ae2aa45498ad90a3a0b947cb42918f4234b41a48325156226a455a8ab3151e1474385867d06860a443c585cd0b9e27ec6568963071a1b8c370883701860c6a192c7a11a5a0d241f683250f16147419382e511c204b2193cc5315350c963d0896312c22f343e7851d228e2de2182c80b0a36155411e8c5918e6099a171c7810efe0054171854f08360bfe34c869c85c71e841a482fb12c60bf41718adb15ae2a4c28e861b228d0b8e1f682e285fb109c4ad42fb8f1619ec5ce8c75058608d466a817085c71e84328834912c625845e68b4f0f9e0b6c3848e8f0a3a0b8c47082eb9f1a1afc30d8bdc85c70b943c840159016146c2aa85811d8e04ac2bf8f1100290b76379880b0a36087c22f42cf8e3a1bcc4058f8b143e271c3e390970a2e1d9c34d802c858b146c160c1310ae6160215ec7c7074a425c20f85170a190ac62aa8e12855713dc004429f8aa629aa14dc04712bd0a6683a840108650a463d0878b1a2a258c4b489610b9a173c4aa8933179a0ba464e84a513d10a3609b834d035a02446af8182850700246af8dda84c7098c535427b8f421734273856a84cf155429f42639abe2a1212fc1d5050d023e212808f084109660a58923114e3ccc87584fd17020bda126c56f0021092e20082790e6211e42238bb2848f1e8c4cf423f94fa357c555423d8aaa146c2be423b85d20d2a08cc7a90232307211ccac514be3c9c33e8a7900de2b1a117c0791bdd08ae580868915c9088e56a8c35155d087e256800f0387070c098872080130d541ad800880e70d3c1aa401580da425c13380150736155483484b90af90056133874300e6005210ccb0516162b54128816d155d08260ef820912160cc4124818b05821052101c345239d08061a08b31026d07de2e3840a82af0fa41db40ff8f4a1adc014814b0d8a14dc36340b78b823162038c3e70f3e1f5410f898504ae24e463240178d6e00a42c3851b0a3a01c403d801706ea03fc3bf806505a2055c34d86990306013404f829701c224a4413853b016e0b0c0738137021631f41b1809882af03fc038807b03ee18040ab41f781fe01c403d89c70e0a202c3b482dd1eee055a07fc77f002e01c403d851b138e1e7c2e9851d037e1adc168889d114a227c49d806501a60dd4014814b05f202841a48e5501fe1c244a78167052503fe382880b0ec20b84101401780e201ec28d851d138e1c142da85b30b0e202c3cf87c90d6e00a484b877f0f020194168809901fe0d2406982e5113e2384486893b1166005c38480a1064a1d82050c67b0d36275c0c140178f3e1f2435b80290d8a1b1c24d849d04aa01cc1d0839b0222005c00a83e10ada028418e85cf03720ac417b40ff938e1c1440585b3212e01ec07f810385863bf413c8bec81ff1a6428c84390ed20a4407f4071938e1c1413d880b00e2146464d8183043208043bf80650d021c2c310879f0d6e00a40a5837f0f02026417482eb196e24844968b9903ee328c3628c6504be10bc081421980e2271c382880b0a32326c0c186210a3614743cf86b700522274490877f0f02019465b809880e3146c35b8029013e0864038867f174d086604f870b0d6e00a43bf878100ca026461982e508ba0b0c59b80d2840317541ba41fb813e019433f879f0d6e00a431082971e8107ce259857c839b068c36a41cb895a) (ReplayFast.packedGroup 6 0x3bc4619405381de005c09b810900a60dd2044c00901de00543d580890a3a02941ba80fb05861e048898099030603a48434089802a040c3bf808880e31474077862107ce1e7c014814b00e2413c3ea859505e60bd44c2893901fd0426077807b0c420ddc3cf80290f02026417383a7047a155424a8e130d8a024480b893a820700241ba814101de005c0148137002a202c3c080990efe0b4403280fb0aaa027c2c08e1318fa05548c081830f8e1cfc60a40e98c360422029c77f1016014c074813b058a1f1c28b80510aaa0a648658612814b03ec0814009802a202c00486f30f021dfc0a28b1515c22a942a98227014a29cc58e8acf0182357c28e87a914562a320a2c0090efe1e0437980151016153c2a9824d014a051456b8ad9157a2a4c1aa8a610c3219f41738d5f14f60754060851d050220aa0a2c0150a9e09342a9877f0f021fcc0a2821b041e0884039878b04c6357c33e8a68828b0054004854f049a029413b87f3048e154c3c086f30d6e202c4b1896112da208c45388bf179a20a416d81fb094a32d4205888b028a00ac1f38232828b1fcc12385f515222a5448983e705061464384850d028909de379880b0183146c3e385550181083e193820e814b002437980a5049f271c3e1826b0665029637991f510160292126c0090efe1e0400a880b059e443c247869900562a545738ad1083622bc53e423385ce0e9c7858c8a83f71fcc9268ac7153a1afc3e782af040902963e390970a2e0292004c0151016002411986fd0a9e154c1138af103f629ca119c00915c2005458a8233163a153c578809d1efe2b3c3c08aa5049e2a3478b8529145508e6453907f11c108ce0048015044f153c07d8af083f7146435284bf01ce1da48638c4d22c9075e073800c80131dfc004418d86b21cd2004c015001234b40c681d703f62b6c56b8ad9157a147433e8781152616844978ca30aa63bc453041fb83ae063400480150f0207ec846907d0aa6082c33e84f714d1082e27b8a6a83f714743f98d2d0a9e154c0fd820f12c6082c54f85a11591083e10d878b00e60aac54a420b8e161fcc4b4896112662f346518cf508ba2cdc52f41fb962e2a742048ac720ce1e2a0ebc01503ae153c04e8ad083af002400a81d7013a41f20ebc0150f020a0c3f980090a9e02740eb8aea813b198440585191cce004420081fb0c2e027437d87c11acd07ee4e387c31695075e1618a1b1c2617041a141af8b760c6a0c6c0151016146c2aa813998b204e209dc51b101603a422f405d8cfa4162028c05d00a1014e28d880b01d21f1c84b8517058a18342b7809d0021002600a800900a603ec3c08f1901f63dfc3f9851d027608d48d8896312c222fc5e6818d161e2b1454d91f119ea0e9c17385a10d860e1a0c6c8a70a3a33ec255861b0f4e1e4209dd1130585043e157813a80a7002440587810a360b7c2aa823d1c2616040ed91810a8e014c076810e8013002407d8f18801302243c0880b00120f84096818d033a047c196800b1eee255c10b85110e4e2ebc3b291810f7e184a0c6cefd17d900263f980090f4203ec17d8961179a1f442e08e1321cd002619b800920a2376a096c69b04224542044c7811016146c162894f182a03a43e383cf212e022481b851700a249e4087820f0cd645ec10584a909b903a6162851b0df61f04095847b049a160200ac0e9028209b400a877f01a61e0404c82e506921adc09b8065016e01ec30c812d06ea091c1d383050a3a227c3bb91ad055a0dc420c88c1120a07fc11983871a36046c06d8f07111e215a096c0650c321e0404c82e50de60b748fa87a10a3a1ddc695831f01aa3ddc2a040b780ca1e0404c86f3026e202c38e82cf0daa0dd412382550a620e9c1c3867b0d321a6c460829708b6060a00ac77f01d203bc0a082d1002a0ddc074807b02821e7c00b80d304da202c3c0809905ca0c1428e81fb016e413a00ac0e905a20504077879f0052034c1368137029600541ba81bf04ee1474470889d0eee227c45988a5118a24ec3c0809906920e9c72a91a90232435c149811b01431c44266401581d20194168814101de1e7c01480d3026e052c3c0809906920b9400a851d0142238444e889f0d3a22cc49088a512760a5c7c38e530c8607c40eb86710e12253c36286c702ce11ba074c0e90f020634182877f025a2b8458e8aa5162a14740d78acf0f5228ac1278a8c835f153c2a98af1035e29ca096c18d060a1e84074878106921bcc405812d15ae2aa456c8a930a3a1864172854f11c22b4445985190aa629840d78b9516d229ec3588c9b2172271c7bb8c58835f1bcc8fa8e6702e104b60c683050f4203a43c083490de61adc405812d172a408c11381af15622acc30c88fa844f1fcc1a488d312c240fc3c5854f0aa60c9c11c820505a6236c7e08ae8835f1fcc3d08bcd169e0544614908f063a196c32c86570a3a0c62096c7f3060a1e843c083490de6202c8fa8f77025a2ac4559867d0f1606bc1f08d97138e31644ad412d8de647d47bb87f3060a1e843c0834907da06bc3c5854f0aa6147419382e5025a150447080d5063e33144c387cf0e12194c4988ae902e629aa0d7c7f30de6202c4b0896d179a20a43e78709143e271c15e418d81d21e0437986b70e3a0b3c72086d5172a09543bf8be11e32091c01590230ca20d243f982fb12c6))) (q (ReplayFast.packedGroup 6 0x1604098801080a32b144098abe8017198433b40078efe001c3c080390916002c028814b026e0a740b2851d0b12058c2a4809f0006033c1a880ef05a2034c1ba902307c60e9c34a805f057623542fe8c8e80bf01ec06982e50459014600380cf000e000c02840538c460da44704051800e122c28e80070f0200e4005814d05ca122c32587a50aa6380c02f8d2d04c2238444e889f1166258c49088a5118248dc2a58e5300a22c043c4805306a221446078527074e0464631858a80bf1e0400580070072122c32581631c063e8c0a687a500de14742a58b011502186c2ff8351074e303a005c00710023a6a004c5c303ed001e3d58009048a001c005805f0f02022409b8165028202642e2854d01221524073809f1c822e5c03d8183035a421c0a581d5013a261c4c288b5050d027634081d50f4227ec28e82db0fa232d4080801b07c2096441683351102010c61640898f02017c0038009048a3e8c720877f03a6380c846821b12c6248c466854b12462a645808a8104be2c0a03bc85701b5017e3bf800b000e1bcc004878100bd01c60a683451c05017e122805f026e05940a0806501a6026462b85c50b121e8428e89852266237c0d18ee70ad5017e1228e8b0f42017c7d1814d1c06390461a89871046014202fc3490d6e171456a8b01155e2a6428e82e500be01447208fa280bf0fb43d0896312c2238430c815080b7208c8614051a37e00d62a58b010cfa2c0a00ac7a1048a152c111400b8efe001c0048245001604dc0b2814100ca005402d837507ce1e0404c8e3b0122014401a81ad0bc6060a01ac05b06ea0e9c173814107ce1e8c01a807b06fa186411c898480a3002c0048165028204dc003801500b60dd41f382450f02026471d8ec1012100d602d807706e900560058065028204dc00386f30d6e0024122826d01a61e0404c834905ca005401a83750f460e9c1be835d130e26144c68255115222fc41481cd146e394c1428c89011a344a01ac0070de6017c00386f30386014401a916d17f100d684b839c802b002c069878101320b941a4826d00ca05040048165026e052c00382450b8217242e58071006a01ec30c805106ea1e8c15b83a7002a230446b8987070e107c67a82b504fa21dc7e140518de6070c84b81b100a100d600386f30012091438e80351c821b54369837519c2388c34d8cd51a0e1d8c170827480e317040384015998a227c3138cce8017152c003800b00b600241228ac302c6074c71180151c2501de8878cd280b71bcc0e1805b00bf15dc10f405b9ed2425c1ce83a1080609ac008806d096615ec03b405180e216042bd806c8017001c00482451f463a2c720814d1c060d141f68051181e1e8c176854b16022c0c33e91bf037a002c4b040518012053474583ed000e00247d18e411d1609142a581b316022abc58180510cfa4562028c6f30f9e1f4438485c1038224c4099857b030900d600386f30e3a1b4c25681c103863e2c4988185212e0e745fc857b0265002e5e68b4f07f622ea003c77f00160504077879f00ca0b44004800702ca04dc0a58245006a01ec1bb854d00be09b4069805100b601844c38985131a147c2908529116a331449c88290c8631940da827f0b36103c3dd8853111a090c6498d9901b6395c7a6405f82ca152404f81631c262cdc5cb85c108ba060c0be86812355016e00482450f0202640a0879f01a6317402840358016002402d400b8012002c7454017814a005616585748017005400480170012002c00a824512c22f342a58b0502fa2c0a00bc54b002d00560048e030a960024122800b006a06cc5578223130e208c2a991bf14ce1a54115400b8012091400587a10b8a17342e78ad5160a2c0428e80151606094433e821902da005c4b1896912c225544998bcd229e3f1425281f103760f844f483350f02075a00bcb01160619f456a824500be005a00ac00b0b8a00245808b0515aa17041228015013a2abc05b8961179a33d43c08088816f154c02f80b714cd02761f683451a3e261c411809c802b17145808ad50b9e17343d082450e260dbc1fe88ed006a005455740b7a2262a0201ac03502c5005632889bd016e154c02f8a67002a2a0205bc51d0c36258c4b588e10062110c24e88650a9e119a052ca2f01ce07c40f48546811302240b18e1919f502267098541023e03b4661405396ba06ba005c54b0b8200241228ad5160a2c040058b030cfa014c1f883ef0f021d0413084ed236e1e2a029c67d1a1e4162005c009160a1704122878104c202744b08bcd15aa17040448d1f07c20fc41f783ed0e822abc26f8e130016153c029819c8113170438887130e8205e4044409d8aa61e2c533867b02b902264b08b4f179e384c0b140718aee01fa029cb8315c901461368d1e802f08640e98a80802b01bc7d140099016005400481370282005c379877f0f02019404c805300f618640288375048e0b9c1d380c10a3a28ac3bb8183120a357c641809080a300240a0801700a61dfc379801523ea01c440587c7212e145c04e8f771c26014430990cb030244f40bf8ff1065e08dc3b44071802e1bcc12740538f0202643bf81370e3a0b3c2d6837507ce0b9c05b40178012050409b8015101603bc00b808900f60ddc02980a506ea01c42e08138814b00240a0808906ee01ec01480150f56421c04e809f0586) (q (ReplayFast.packedGroup 6 0x88c02a82210aa60624709821e81d3007c28c81c50aaa48e40c08a9d15262a441f380e91c2e2a7c75082598e9a076e2c38f2e81d32a4400f81db14ea1a140c6816f12c2161c0848bcd169e03ec7ed80e883b702f437886a50a3242e42a98a5b1f5a11b40b84181a472071400f85550bea0aac0ed81810f160df4056838311aa261458b8a8515b2493416a83008303258c4b4896104b22f7c45380ad030224cc5e682bd177e2b1c53c8ac906521a1446341db855648e400f81c50bea09c43c5802b015a261427881db068702b44c288b305ce07145ca8379156609fc1a383430e81076e2aa84f701f6099c2a085130a7a076c43c8394855748e40e2801f0aaa1adc138878b05560df405688d5130a0e0c56c813b03f50e0e009868514ee384c757437d957a2b1c0c68a7885570714138878b017a1adc91c801f0bea00ac05688b311aa26141558b9506f22acc56c834303f50de6056898511aa004c7ed8aa9060304ec19d42ab8a321a9437890b9001509c600f896310462f7c45380ad03a22efc0848abd06022a9a12cc96312d225840568933179a2b1c53c8127159107be2aa80850afa31cc25a854701da1234075405f8d0a1a0c53e401f80be02f40f7801e84ab0cfc1a18663071a173412640ff8b1e0c6c2cb81cc80bf02f400f8fa30d26058a00fc24501fe388c00f80b3013205040b2807b06ea167409b80b10082141c077802906ee25ec3108579070a308c49e83e10b820bec0e18255092a0e6c12c857c803f3a2c12280ff1c46152c5818a99043226f45618ad515020eec0c6801f0d0a0c744b1896912c22abc2d3859317be24cc5e682ab0652231c582810100bd0626192827080bf3da40c4805e81ff091407f80b3028205942ce8137008215340148377012215e41f0907504d903fe745854b16062a6456a89bd0432074c55780ff09f1017e7b4805f00220964201839c83fb155c0fe8c00803f07e400f4373953e4a3c4198ada834b173c1be4013815a22cc0d28657148d002600980088473004c60340538026014a0fdc01303f507260098238837b004c0de419f80260722035c01300d5019e009819e800f001c0334371802616421b7c0130b510da6003855e8083001c02041dd8026077200ec00700390d9e0038f0c8003004c000433f80260cfa10ac01304290ce60098338824f004c093435d802620621aac01312690c2e009830a86a3004c48d434f802631521a6c01311a10d2e0098c5e83db004c0f6434780263e321a1c0130e3104d600981348683004c29c433b802622ea199c013184d0cc600989fa85ab004c16a432980261292193c0071aa50c960038cf0863f004c31142c7800e0b1a18ec01317c50c6600383ea860b001c6c94303800e372a17fc01320550bf6003845685f7004c63242eb80261132171c00709d50b7e00384e485bb004c6e142cf80263322162c01319ad09c60038270857b004c3e242bb800e465215bc00723650ad600391f883cf001c0f342af800e38ca156c0130d7d0aae00984d0853b001c1e542958026379a0e2c00703890a4e0098c2e8523004c2df408d80260232145c0131f690a1e00983fa850b004c789428380262d1a140c0131cb909fe0098bf684fb004c70f42778026227a13ac0130eed098e00988e084bf004c5074259800e36a2128c0131869093e00389d0849b004c3e6424780261f3a121c0130ad908f60098570846f004c1c44233800e2c82116c0130fa1032e00380ca8457001c55c40b3800e02ca113c00715bd088e0038aa2843f001c538421b800e2c6a10cc0071611083e0038b2883ef001c57741f380260e1a0f4c0130d95075e003870683ab001c58941cd80261eba0e1c0130d8906ee00987b08367001c54541af800e2b320d1c6eb089506262ba84b3072906060098bdf015a33cc3d8417f82fe2f52081c0130cfa1e2c4b08bcd12d224cc08189631a0218644918bdf02da25b441481811f3e0fc466b8787011d0606009867d0c32309c081813900f20efc44d838b17c505b600986eb0f620a2c31f4169802619f45d68961179a25a449989630fd605a41da8c0482d3004c5ef87eb076619f430c8c271a02210c26a8fd482b715548a9857c827b004c5d68961179a1fac00d831b077e3012053c01305ce2f4a01ec013000e2c844b1896111c21e9c172803c80b3056c0894055800e004c56f89d1159a38cc17383a702d233d467b8bf7027a081409d8421055e21dc44a82d900aa01641428ecb014d00be1f68372805b1b740a3871d0daa1b4c244869919c200bc01641458e3a1b5434c8519028a1d8c67184bc82ab1a6c7aa871d124a36f468390cf1eee02020a8c2db09ea198c1f78b9e8247048c0cd41458a321a643af413b8026128a09cc013089104ce00380130166190c59e82148257004c29a852b1ec61412090c00705ce048208fc5a513a5030e00983c30b4e030c81541098b0e164c2aa8e1301f5040e00987170705040609589bf038503fe295881e81f7155428c860f23021602074c00700262a3c1a4851915462a943f585f50aaa06a412089bf0f9e22ec38483fb030a408a06dc5330c79033e0038a12817b001c05e40c18e3a1a6c6de8d07031102de40385a2814b001c713409d8aaa2d12009c007002502260b1806f8d2a3e8a004c5230a4a12dc243836b0012121202fc57503e6) (ReplayFast.packedGroup 6 0xf9c05e85190d4a164c7af8ea112fe1c2470b88290de2264c20f4053804607140098167001a48e42a98053015a261446a82e724722b6492681fb0b260dc467a86c30449014e056898505ce32d42c98f5f05fe25e44be802100cd008e0e28013001a007c0d78a91135a2af401180af175a208c3308b950511008e02a8a908027007c2fa8013013203a40a040138046033c011879100462f843f5802300a6161c00f9239063a004c057cac70d062afa011c01f017a00340118b1d041e2a945679189076207141b8862102f62c8a011c01f017a1a94029800d0046093c111821b035e0b9c28e81c5044e0abc1d381310842107c2a9819305a6087c04e868503663eb4023846d08d21144008836902c20a6c10381e1205d027628e82e70f162e244b189610176168418f8bcd0c4a12dc1484023803e014c2c3800d0fd6008c54e8a910a3a48e454981d1063a3a844bc86850ca609dc53a8553204613dc52d40238fd602f404e82e7015a0ec46748eab05fe26144bc897312fa008c45e817b09e2173c2a985cd00ce2c5c56c924d06e23a8436180a680cf02b44c287eb1fb60ff442a83b105ce318c05783710c4a019a0bdc6a50a321bc439084bf0ec6399c6718010813b1fac02ac09d1ecd014e02a800d017a18ac0e28053134a2a941118a9d15222a54549868307ce2eb40b7896312c225b4162859702332f7c5e6882903563ff2029c1c500aa014c58e820f159e2bc405686831e1d014e0e28055001a05ec127821b044e06bc15781f705ce1a0c3c5896312c222fc5e682df023232d47ed8cf70ace046c02983fc82f7071402a801f080e004e1618fab015a258c5d686830d0a004c11f41098ab6087a02ac01f0a3200340e28109154a088c5488a932472164c1f38e7500aa0d02084c01f038a003408481c7017a3d9c173817b247202b414f8963175a164c2a9837114c2194c7504109803e07140068109163a083c567918915c248e4056859306e205bc45986550d0a333c54684f71575042605e801f038a003404e810902f70b9c35285190436089c15783a70a3a04c4102842105a6064c30785c11b0208cc3788721045104c646b88d3104609dc5e6878b0ca633d2084c01f001a071404e82e7247202b44b18985175a04242e08cf7049a2b6432983708213146430781931c2602b446a81c5172a108456c8013155102760d78ac7135a2af491c85930a3a0c7427c8685154e13dc53c40558b823cba006c01f001a02f43488059013a0b0a017c0590585003600680b3016204dc0e2807b0282026402a801f0bea02f42aa818501de00a41bb8621050600944bd88d5130a24f409d8247049a070c1f78264804b2f7c49c81cd0386161c012400d80aa003458e8ae1038a007c05e8555005e258c2a7878b0aa60634578867b14e62a3428c8e1303523eb402386ff08da114403682e103ca1d8c15182cd02e100be2aa820f154a2b845ef84fb0b0e16040808b23005e04245f0402f914e2a941078abb06320b942978f70801b00bc11187eb153a015400f80bd0aaa2a4c0c28e17153e00345d6854f0aa6063433d8a9514b629d428c8e1303523eb4023814f04821bfc23684511a4209640368395074a07940988dbf002100363108a930aaa088c3f589a50bea258c4b4896117be24e44998bcd05260ca4123824d18820f8412083f11c261d0400684e909da070c0f48c01095e06e44f2402f838a007c05e862b02f62b6410d89c50aaa154c5358e1325022acc144881f115214d40178f6d0a0905ee155817b057608cc0678227003e15540e280bd0a321a940e48553031a087c0d98e130352011c192822b08a20b940368271059d0726113855512c22f34620822b1c2602920bdc01f0aaa0aac0bd854f15a22bac16183bb0c42384c26d8aab130a0b940e4417b817a007c02a82ab0aaa07142fa85190d4a05ec5d685530d0a0af41dd81fd01f629b452c85870a7a0414385825918461bfc17081e507c20fb41f783f10e821d8c3278a5d09be431c707873d0592113c19a876d01d507f61dd86a50a32155470981a900c61c2c12c83ed03fa29da031c9c9156a207c172806302550af635285190aaa298453d81a903fb3eb4023814f08da11a42288d2100da0e540f281310afe10f4008417b803e015415581c506fe17d44b1896117be2f340fe83150212266c28284ff001640847e2817d13620a9c0bd85ec83fb258c5ef82bd12da20a44b08bcd12d224cc49c88a710460bac0fe83bb05060ca409d830906761d041b987cb09d213b43108d870b1e11140f441fd92c22f34175896317be0af45a78969126626c45548adb234e0b9419f90211b0e3dc42dc81fd0635096612c83108557015400f80bd030b1bc408085550b0214f4082818504d61c8488a854080ab007c05e8055163a083c0a08aa5159e02b445989630a9e2bc428c86a5038a071c570818d151a1554709804703522aec228806d1a7e09c60f282e103e240ba02ac01f0bea015404c80e980f603a41ba426589d21d020c0c58703dd03a605980ad130a23541d882e70296071409b80c304ca0f9c67a813b084209fc38b886c80ab007c02a80e903021e420d5cff31f8a23220c0c01f00aa03a491c81c50aaa060420380ad12c61e2c1c18faa830307142fa802b015a258c4c2878b0586357c5ca8379068606aa02ac1c50aaa)))) (q (q (ReplayFast.packedGroup 6 0xfcc5238001063e035a02fc245043606bc10781d5043208ac15a867d0f16258c4b08bcd169e091c7c985590001015656389ad159e040c562405385f2001a026c555020a01fc045404987ee069201cc5930399007e005826b0209002e16080850021001e00383490016007c1468098803f001c03983928017002c0b285d70016026400383491c262cdc28081ad0746060a009cbdf19ca3e4c09c400b84c2001e05e801f0d22001c39290f718ea002c87a90f309a6062c5ea400b817a007c3488c75000e1c9400990f30016134a009c0f1017a007c003842303e2004c05980b1026e000c01480ef007204840a5848b03ce0a0c1458979198a1f640698d99064205dc0518c63033e0a041838852803f001c24580390026000c09080ef00f6188400f80b30162079c1b8403d8a3205640bf8bb680430b0c3308158803f36140034013800e3614044800d24aa004c00380030c9618840a68e03000e00e417281e709160eec1b84013800e079c01c80030916074c00982270466086c0d98621031a147401e401383a6001c001801d03ce08744b1878b24aa1a148f9400d8a960862003c0bd000e007c00685df00162d14161400d817a1a4463a894f0022073c0688c771dca3354152804d01c60b0c34891c10076042c2a080c70dfe08a2005c0870d2231d40b84007801a007c05e8013000e02cc04c8141038a04dc05880210de247d403d814b01663ddc28e84f901a6002c33091f50e42004449886d318e612c488c400b8de247d4005402180f6052c05980ef00520ddc310828312f625cc49e8bcd05f610b40e182db02fa3f14159849d0ac20ff411d8564800f0714006801f017a00840248b1d041e2a9457083bb00aa083c28c86a50b260c742a9868514e6001c546404980a61e440298fab00a60714009800d003e033c024805f175a258c5ef90111e31014e010801f00a6306c14f4053803e02f4352851900420714009800d00a6019c60d80630311019e00380a480a7007c010805318361e62031c19d0129014e00f80bd0042071400680630776014c60d8593063a154c033409581da100c19740538d4a146400386610a3a154c4ce84f914b9001e2ef81a701ca011c307800700a5018e2ef85531fd22982029c4511496041a010c1c5001a008458e820f154a2b841dd805300ab2bc4341806280a7083c5528ae107760714006801f017a164c8088553063a25e4539868511522a340bd84f716462aec18c862105ca04aa010c0210f2200840e2800d00a6015410d8ad915d22a141dd868f00c7164c18e405580a6008400680cf038a164c78c83bb00be0c72029c0211f5600840e28013001a007c024822703ee1a0c3c5896312c225b44538bcd10520ca416d801b10d222540848227044207142fa80f105320c94115808f05ca394c0d0404985860a6428e854f136a2b4427c8aaa80430714009837f001a00844d28223153a2a4c2c9851d009229d4342818d063a0d344b18961077a0efc48088df179a0ca465a82db027a102c26284c110ba0a5429d4049803e02f40108a9d02f62de454f88f90c42003400f80bd0a3a088c2c98a93134a14640e284f71f5a053c547824108ba10fc6208d1106221eb42bc898705e20bbc1de84af081e0dac4334021803e02f43528519038a004c0068021053e01540ce8049092211b4234801100c6062400f80bd00a6154c5d680678d0a2962031c995136d0156052817b0442164c28e855314c229b44ce83bb20221c2c27c897912e60c444548cc1179a0fbc1f88cb502fa0ff42e0887d0a7e11741c08c008043007c05e86a5038a004c006802100aa271410d8ad9150a164c28e9011107625cc55988dd01ce313400884010a860cd47098469059a084c15f85c10452090c37f81110169015605e801f001a00840e2801300aa06cc0c4868501ce31340088401066a384c0f882cd0b823e6c17e4055817a007c0068021038a004c28e8053175a1a1453d89a1202213e44b98a77179a039c626801108020cd470982cd0b823e6c04a40538b260dfc4b1896912c22f7c4998bcd09f629ec093817b1335008607886a50a32071411084f71f5a11742368011054e014c0108b17138a086c56c92811566164c1dd828905ca207c1a08311198a02ec0b580a0804307140108325045608cc28e8fc505ca188413b89868043164c02a802113520b744d840558a3a0154808806309f225e44b98621198209dc5e68c0105d232d416d89e880ab147456d8aa90c420b94061827704ea067c4c38d2b04aa163a029c6f12171008e2ad81f68027003400f8013004602cc0a58099028201ec1ba82e7015a0ec445988d5130a071409b8cf507ce142c38b841f01fa006c44a82d90cc207aa011c013001a007c0e28023163a083c5528acf23122b8491c80ad12c61e2c0c68683151a2bc40e38593034e039402380a905fd008e0e2801302ce00340118053049e088c10d8227055e0b9c02a81f70d061e2c4b18961114e22fc18f8bcd1916029c1718fdb196a06d408d88f280ab014c1118023044e0e9c17382af0436093c0e28013001a007c28e85530262087c2ef841f0842069c072809d0d0a06cc70980470822041c6bf819080a7008c0e2800d003e02f4315923900a6269454e8a9307ce015454a8683175a05bc4b1896112da0b142cb8bdf179a20a40d5841280ab) (q (ReplayFast.packedGroup 6 0x714017405184e60c5c79c86f5039500be701854b011201c44de8b0102062c0a000c02f000200f601e81628003004c0008051166200bc1ff8fa300020144017805516610146000807300ae0214028800080af0004039802f00ae01c2039c0070862074a035c073000d00be017806a80bf17040ae4049800e1a6c0668049137e017a017c007005e000419b8011036e01ce70582cb2242352c0738be500e500460038b8321a243240089121065500be017806b800201ac042c0831662020478c834512b502060038fad0d62131a035c071000101461018d34805f000419b802f00a22d640db4067950a0d6456c4051800e00bc0008051044e0d6c218821e80a3001c3c18007000200bc218805100d6001c000802f0862019c02881c5010200040338221062a0714691835b14be29a41f383ab0c32164c188926706e239d438a897905e617042e78cc11a1e0ae2040c007000210c4028800708620b0c330826700fe19dc22e83dd13164312035c67d14d20d6c56b4067873e2b82028ca6b06b62b6201ac22706b206ca017c1d3000e00042de81b6805719dc1614011800e0d8410890c922264384025820901d500060008035019d00060038783002200d400080b71f4500460088147006a00040e2802f11aa258c4c2878b046a00ac01b8067058610147d18ffd01e2444c01685f50a9e25cc5ca8af1155622f420f84210472091c0878c88805f051c4918bdf0376351c02883ab15a200bc56b4051958a186c028406780560eac01bcad10d122b5a017c61b102500b634d802f011100ae55f8689158900460088003038a00d401582350f16258c5ef84070b26221478c402b8002055401b4011800e00040358583006a08d43c5896317be00b44b08b4f179a1c7424586b70ca2155404080110dba26fc0dd853d06061604088802b12ba019a008c0070b061e2c4b08b4f179a258c5ef848b00021adc32881150da61b54256802b002216042c3926704620c0c033c06715c10206003800100d6160c01a82350f16258c5ef802d05620aa2008c1c1010201b491082690b0a0042040c1c1024a4844094402d8916032c01681ec80e7001c8808a2f042e28fc06491c680d7000434d871d0cde470466a8d07219e15d4040406785da0fcc1a382870559018e2878e1280bf001c28c878306da011c7ef849309b2075a024c0070a321a641b680471f5a26cc220846b0092032406e4049929e42dc00840378112000201ac9e10001008e08b859507523f5a000c03500be087c0248001006e008a02fc0350436017c0d98049044e000400182330c4206bc24583ff0456147409a405f809200d4000805f006e0d9a02fc0070f06012401a8001019e015e40385190d623eb402390a1092610dc2f08cb080ab0d4c0034049801a00d60098034807b0b0c01bc5dd100e00f201ac00100063614000848b006a079c0a3878b069a258c2c68bdf15aa00dc561404587ca3fba00bc0c90215000600080138f06001a000c1c5002e015c5ca8001161a2c5456b8ac5138201ac33d908d20fa152c58080070aa601245344001802e015c5ca8001163a2b3c5708abb0c3219f41d582ed06e21e2c4b1896112da0b144918bdf117e02345a7882902da325c0f9823706f63752000c007002e015c5ca8045000227145598ad900e619ec846907d24aa146400980630093131c7d640138bea2b641d58555009225cc4698ceb03b61082000c01700ae01145ca867d175a258c4b4896112462f7c4998bcd169e23341d98001002601240398aa8808b2e5456389ad157a2a9c33e8055175a2f140fc810d12c625a44b082c5008a24cc5e68b4f027205e43ab4057802e086c0d7820f03aa017c11586190cfa17d4176878b12c62584131851d00930fcc1768bcd169e281c1a3827f050e1d0200bc1c500ce075410d867d0c32083c0d7824f002e1e2c4b1896912c2248c4998bcd1fb60ccc11382af19ea0aec02b907708860c1403f851d00920d3c0c3826280ff0ac403f80fb0a7a26fa02bc05303aa086c33e878b12c22f3467a82bb1f8a18644b4893306663f6c4b6882912c62404491824f1fe6021428e804900360d3c131840b109a250417a84b70dde110c02b84c30189021636e82b100fe0b0a033c007002e07140338b0d162a2b5c56289c123e201ac84684311e2901ae3c5816f12c625844b682c50b4a0462033c1c5002e019c58e89d5159e2b8433e806b02de1b740a385870b260ac407d81ee80cf071400b8067138a2b1c56c924d00e6423483e8553041501ce1d5878b02de258c4b0896d058a16945ef8bcd10520ecc67b8cf50276278c20f4067838a005c33e878b12c6248c68088cd00e6019c0a381690cfa1e2c4b18d0100ce1b7403f81ef0b0e05bc78c407f8cc2099c089872108da11a490880ea80e7071430c867d0f1625a44998961179a1e4c4b1892317be05b44668d01002e2af409e82b11ecd01ae30c867d0f16258c49186c900cf19f43c58963124618645ef816d12c206ec83b83b508860c6c296806a802f003412281d3211a40fc4b1892317be2334033807300fe001c4b48933181e05a400b816280ff2b3c193816f15c101ce895914a80cf2c0c2ce8cea80c70eac33e8ab314d60bb403188b311aa37f407a842080c70eac5ef88bf110a3ff411b862d0ac6098a000c04902d232d45588cdd05da) (ReplayFast.packedGroup 6 0xbc03d806504420244011804d0bea05041f383ab038a155402e802d013e19fc0de804b0b0e0b1c02fc3410e2a06543a0404b8aaa021c2c08c7318d2151a016c0010a3203ec3588587020a0b1c37b82e11965001e000801500b601ec03282210122008c02685f5026e0dd4017814100fe012c003805f00c6161c08282c70dee00b417087090e2a1c5c12481c10e8208344f581670829018e03f8555010e07bc2c084b5025226fa02fc001003a013403d80650442016c0488023026e0dd4017807f028239bc73a86dd0301008e00e801f0002050409b837507ce0eac0e2861906e2164c28e8f5f05ea0bcc1638e7512f225fc38a87170b9e240c414802307fa102c17b88750346110c099853b006a03e407e405b8002007402685f5026e0dd41d581c500f6019430c81411abe034c0df83710aaa016c04f867f037a01740ad8587058e221438a89730e8222f40ba8c8880bb000400e80d3026e0dd41d5825f1cea26142c388bf02bd016e28c86b11f5a011c249843707b631b42be405783320d02026c001026e0dd4020802f800200740a0802906ee2fa2015c001003a0504077837719bd007e000814a803b02cc000c01d0026000402e867d00bd0006009800080170134017801e8003000400580a48003000400ec00b0551000602b801d0fd20a84000401d80ae122c015800b0002000c0a3801d1b92164c1aa405780ae016c0a3802b0016058c16180fb0b0e018c3f581b706a9018e005929280b7016c02bc1c50056002c0db8593063a0d54147903f12c6248c4668961179a25a44998d23077e017402f80572525017e005829e80bb002c78a405b8002040402d804d005e06c202dc00b02c5015e16d8138805700ac005803c80570714110800b0056020c8ba8963124623340e2800b1a46154c5398a69020629aa015c001002a3f4404a800b0056058a029c33907f9001e104800680a34404003403f807e001a024c05308e500e68648006806f014c423403580a60762017c3c9000d00b60f18006802f077c003401586c2001a007c363000d00361b680068017001c3c180010016199c006806f0016000c000801d0916051c0f3803900b625e2005c0130016033c00581c503aa003c01a81b31e4e25845e68963041e0a7411380f1002a00b4192822b04fe005c16d869504360ca430c810d06ca023403b4017806a06cc7938961179a08b42e082470e1200b428c8969126606a434a8007045606cc113800104360adc0868051137e04040e080d51a990056006800b802e2f840e2800f002e08d40248b310f1625845e689691266258c5ef80150002002c2c9831d069a0d441d286dd051e00bc38e807d073a41a40cd402f97ba248c4668f191f560b6c017400b846a2cc43c5896317be000400580370639002e11a8b310f16258c49180010b0e002c0a38bdd080a14cc5054049802a010e003836316b1005e00a800f038a00041bf847d002e015c598804313aa2c541e0845315c2258c4b4851d0b262f7c46f89331eba0d3414980490dd2068c58e84cf06be23a430c88610696098c2178068808711f434a8007166203c4846903f0b26258c4b4896110460d54491882512662f345a78147119a1adc0218ad715062c3455890ab05b60c3c65a83ed1f0e04bc803404396620c7414788df120203c4374805d05b60efc0d18139105e4a0454282ad00863afc123405d80a60a3c000837f15b22aa41e2851d061e32d41ae8149027e173c29d823d0126102a02bc015005b00040038363145e382c0738095215d002e0058006802f005400781c5002e2cc401689d5162a0f04546845315c22aec4b1896912462f7c49982930d2a155458e84cf03f2186466d845d061a1b242a284ef064603540ab810c805b1a5401640498dba05140a3402d96620004846903f12c6248c5ef802d09fe00de1a883a5003f040423d801f074100b60038587005a002e080800a805b45c40a38d2d01b5005e15880159f463a2c00781c5002e00b434a859316620714846903f06aa0c744b1896912c20a3c4918933179a233400a917f0a96173c7018b03005f0efc09c402d800e00040178699005900be2c9800706c600047058c5b07c2051c325857906aa1c2c0334017801e005c04481c5211a2cc481f8963124623344b6882912c22d3c5e689691266380c0a683ed04a20b1413f802f0a960b5c580906b1606401c0bc8842805b025c2018b86802f001c1b180010112382c25d806323d9003e00780cf000e0004016800f03aa0db402386b10a3203347d680491fbe124c036843704660f6c26c8f6f007e005a016c00d001f003c0e28057005a2f8402e867b006e41f403885930a9e0304555814700be1b0202ecd5f0442021478c8bad12c625844918bdf179a2f7433c805d0182051c1a884050c8a16640a880fe80bb2f745d6896312463eac4668102805b020402b400f800200b40ea800d001e08cc0678049800e083c0e280df00923eb4192821b08ba0172016c1c500ae01cc0458be1013200b483e4099805a026202cc69b00b10266000800f028e34b42aa80851f5610145d6870b004a258a007c00701360404082800b801e002c25689448117001c02b836d008e1ac428c8fdf092604141ed80878aaa15f2039c2b100ad0146003810100a101c6003836d0cf641f46ac82111d09015e74581d30442))) (q (q (ReplayFast.packedGroup 5 0x173c4c3898504ee2f7c46f828500d202ac01b800519fe1282016c01f003a2f1430c83f10dda102c1fe897912fe0c8c4758cc104ee0efc0cc80bf108a15440558153006d00ae65a8715130e261466088df04f6197200ac001004a00b4011800700f6000400e822101220dfc0e2813700ca18640a0851d0b260b0c00a80d3010609b401585cf0b9a00d40de871703fe15e41238637130e240c66280f2806b007400f8593005e14741fe80790816226c0d1819f204a00c44bc897f0886240c414853b01ee023a017c01d077e015a015c01d003e164c28e82510d82261c4c2898d0dd61ba4481827717be237c046882905de013c1498285113612041af853b10c203dc08e8075011d005600a86611fa219da012c01d000200b42fa8007038a04dc03d80650c3205042aa800b005603bc014837707c209b41f883ef004a24bc4c2817d0e8213b41998c010d0207c40c18015065900b60b180238002007c00e81c5026e01ec03286190282008c2fa802d03061a045e28331023e00bc28e85930086034c100826d00c21c241bb871500920a5c01a85cf08160c8c14983bf12f2050c1a040358002007401a814080930004078847d008a173c1fe89070ab9011600e803584a20dbc4c2402f8002008c00381c500f6019430c8141056209b4015402d8002008c00381c5026e01ec0328619028208846af80d304da00ac01685cf0b9a0204000801d00ca186404f82970cfe06f41fe840b10ea00bc9359024805f007c00e86eb03460a4c1df897906e222d41778035175500b600e80010b2614746af80d30442186412886c1130e261437586e9116a09dc5ef808d05de0a4c04080490902027c33f86408057000400e807b0aaa002c077802906ee3f140128984804700740008165038a04dc032814100f6008c0c180410b3a0ddc0158061032d008e000801d02ca071409b8141004609b4020859d00520ddc2bc40238002178c0b24007800200740038183026e008c048835700ca05040e2807b066201342fa837507ce0eac01680d303d607744598cc517be22fc46b8987110a32240228563067500b6000801d003e008c0488065028201ec09b800703062f14340837507ce0eac0e28619023e00b42c98f5f058e39d44bf87150b9e20a440d402d8002007403d813706ea00bc02680070306008c048835700ca05040e283310d0217d41f383ab0c3201fc14b802d0dba07bc2c382c700be39d2016c01d24d63ff2011c001000e01342fa8375038a01940a080f100860074000813700f6060c19883e70756034c10081eb00c222cc6628715117e235c4a48c88800f000400e805b000e020c069813706ea) (ReplayFast.packedGroup 4 0xec18981710cd6001c077802905a2282c08f89291256249c491882912f609f416b829306a21dd419e85870062021c24a8864800f000c4a7848b00164844137841103e9001600081650bb22784001c01d000204dc0028007100e0a841ba83ab0bba01ec00180ef0c4200a424582150a3a25cc1858e4f0041001e0098001003a007c004801501a60014001802900f601940b281e70a92122c28e80ef0b1a07344bd893d085a25e466088b512e604dc00d85c7000e060c34088411bd2014c50b400780020014001802900f605940f38549013e1ac424580ef026e0054069801b0b82001c150800d008e05cc00c80171da6094c01f874916be38aa00dc01d003e18840cf82f105de14742c681cd12f624f4216897d123a25cc46e8979198213cc05c849d096e23a43a784650e1e07fc3324015800200140b28549013e0154004c03d0009001e000801d003e034c03d858d039a25ec49e842d12e6237445e862106ea06fc18583ab07c625740f9811704ae097412d8008800b004c000801d003e001c1bf81c5026e01ec03286190282008c0488025002a060c3408bc506620d5c28e8593023e00ac00283ed03f200bc191831b0816006c06c8ca6800b007c00e86190d0214742c9802b023e0d5c1988bc5005a00bc191831b067a102c42d88f10036)) (q (ReplayFast.packedGroup 3 0x400e8009038a050400182a9000a04dc069800700ca1b7401386df0e3a030410080450b9a173c0918001003a00240e2813701a6001c2c980030ca20dd40df82c7110a08bc4bc8cc51b1d002600e800100ca001c0078011013e002c2c98003006605040e2800917fa060c4bc88b501c20034077400b8002002a008c7550005003e00081370006009c3ec8041001b00341548002801b00040078051049601aa005c54902c9001e0018007055100260008003007204b400880ed086a09e2003c001003a007c002848b038a04dc0a0806500061a541588059013e0a5c069826d0402060c13381130d1a117423c847701ca) (ReplayFast.packedGroup 2 0x4c0028003016e0074000800904da07140a080030552001409b80d3000e164c0328695013e0a5c00586c1039a15e42e685cf12f21c2445a8cc5001a03bc0708a0b030619ec683818e801b000400280030d2a0a5c04f800901a6019432886b7018208bc0c182011b1e1a343b9863c8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457700 : (runProg 6 (evenMask 217) (s2457700,get4 s2457700 0) p2457700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h58 h59 h96 h106 h107 h120 h122
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457700 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3293,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,Z3963,Z919,Z919⟩,Z1571,Z2463⟩,⟨⟨(R u71 Z308 71),Z3509,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z4040,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1826,Z2651⟩,⟨⟨Z567,Z3708,Z567,Z567⟩,⟨(R Z1291 u58 58),Z4140,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z720 71),Z3880,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1429,(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3328,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3981,Z951,Z951⟩,Z1610,(R u57 Z2499 57)⟩,⟨⟨Z368,Z3557,Z368,Z368⟩,⟨(R u70 Z1102 70),Z4060,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1875 u5 5),Z2683⟩,⟨⟨(R Z606 u5 5),Z3775,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1346 u59 59),Z4160,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 (R u42 Z2074 42) 57),(R u120 Z2835 120)⟩,⟨⟨Z761,Z3905,Z761,Z761⟩,(R (R Z1479 u89 89) u125 125),Z2343,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z162,Z3384,Z162,Z162⟩,⟨Z988,Z4001,Z988,Z988⟩,Z1696,(R Z2565 u58 58)⟩,⟨⟨(R u42 Z437 42),Z3593,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),Z2712⟩,⟨⟨(R u6 Z642 6),Z3810,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1380,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R u120 Z2888 120)⟩,⟨⟨Z814,Z3925,Z814,Z814⟩,Z1499,Z2382,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),(R Z4019 u96 96),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1752,(R Z2618 u59 59)⟩,⟨⟨(R u107 Z504 107),Z3625,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u120 Z1202 120),(R Z4101 u96 96),(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1962 7),Z2759⟩,⟨⟨(R u70 Z677 70),Z3858,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1403,Z2278,(R u120 Z2907 120)⟩,⟨⟨Z875,Z3943,Z875,Z875⟩,Z1534,Z2416,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3301 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,Z3967,Z926,Z926⟩,Z1576,Z2471⟩,⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4045,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,Z2661⟩,⟨⟨(R Z576 u108 108),Z3733,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1295 u58 58),Z4145,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,Z2806⟩,⟨⟨(R u71 Z727 71),Z3884,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1451,(R u42 Z2330 42),(R u44 Z3069 44)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3339,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z964,Z3985,Z964,Z964⟩,Z1640,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z383 1),Z3566,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),(R Z4064 u96 96),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,Z2688⟩,⟨⟨Z613,Z3782,Z613,Z613⟩,⟨Z1354,Z4167,Z1354,Z1354⟩,(R u44 (R u42 Z2119 42) 44),(R u120 Z2839 120)⟩,⟨⟨Z778,Z3909,Z778,Z778⟩,Z1484,Z2357,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z188,Z3390,Z188,Z188⟩,⟨Z998,Z4005,Z998,Z998⟩,(R u42 Z1710 42),(R u122 Z2581 122)⟩,⟨⟨Z450,Z3602,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4085,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1935 70),Z2725⟩,⟨⟨(R u6 Z650 6),Z3820,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1385,(R u44 (R u42 Z2234 42) 44),(R u120 Z2894 120)⟩,⟨⟨Z845,Z3929,Z845,Z845⟩,Z1512,Z2390,Z3211⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3469,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z4025,Z1037,Z1037⟩,(R u107 Z1774 107),Z2627⟩,⟨⟨(R u107 Z513 107),Z3644,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u57 Z1225 57),Z4107,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1973 7),Z2770⟩,⟨⟨(R u7 Z688 7),Z3862,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1410,Z2291,(R u120 Z2911 120)⟩,⟨⟨Z894,Z3947,Z894,Z894⟩,Z1539,(R u107 Z2421 107),Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3317,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z3973,Z933,Z933⟩,(R Z1582 u96 96),(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3524,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4049,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1850 u108 108),(R u120 Z2674 120)⟩,⟨⟨Z580,Z3752,Z580,Z580⟩,⟨(R u122 Z1315 122),Z4150,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u120 Z2045 120),Z2820⟩,⟨⟨Z735,Z3896,Z735,Z735⟩,Z1456,(R u42 Z2334 42),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z976,(R Z3989 u96 96),Z976,Z976⟩,(R u1 Z1655 1),Z2547⟩,⟨⟨(R u65 Z399 65),Z3572,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1122 7),Z4070,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,(R u120 Z2692 120)⟩,⟨⟨Z622,Z3787,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),(R u42 Z2126 42),Z2844⟩,⟨⟨Z792,(R Z3913 u96 96),Z792,Z792⟩,Z1488,Z2365,(R Z3180 u58 58)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3422,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1002,Z4011,Z1002,Z1002⟩,Z1731,Z2594⟩,⟨⟨(R Z472 u106 106),Z3613,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1158,(R Z4090 u96 96),Z1158,Z1158⟩,(R u70 Z1944 70),Z2742⟩,⟨⟨(R u70 Z661 70),Z3830,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,(R u44 (R u42 Z2238 42) 44),(R u120 Z2899 120)⟩,⟨⟨Z856,Z3935,Z856,Z856⟩,Z1517,(R Z2404 u43 43),(R Z3234 u59 59)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3488,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z4030,Z1045,Z1045⟩,(R u107 Z1780 107),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,⟨(R u57 Z1232 57),Z4112,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1978 7),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z697 7),Z3868,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,Z2301,(R u57 Z2926 57)⟩,⟨⟨Z898,Z3951,Z898,Z898⟩,Z1544,(R u107 Z2427 107),Z3270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3321,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3977,Z942,Z942⟩,Z1589,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3548,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),Z4055,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1864,(R u120 Z2679 120)⟩,⟨⟨Z596,Z3758,Z596,Z596⟩,⟨Z1336,Z4155,Z1336,Z1336⟩,(R u120 Z2054 120),(R Z2829 u56 56)⟩,⟨⟨Z751,Z3901,Z751,Z751⟩,(R Z1475 u89 89),Z2339,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z983,Z3997,Z983,Z983⟩,(R u65 Z1673 65),Z2554⟩,⟨⟨Z424,Z3579,Z424,Z424⟩,⟨(R u7 Z1129 7),Z4075,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),Z2701⟩,⟨⟨Z633,Z3803,Z633,Z633⟩,Z1376,(R u42 Z2135 42),Z2849⟩,⟨⟨(R u1 Z804 1),Z3921,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1493,(R Z2377 u106 106),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3432,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1017,Z4015,Z1017,Z1017⟩,(R Z1744 u106 106),Z2607⟩,⟨⟨Z480,Z3617,Z480,Z480⟩,⟨(R Z1186 u56 56),(R Z4096 u96 96),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3839,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,(R u44 Z2242 44),(R u120 Z2903 120)⟩,⟨⟨Z866,Z3939,Z866,Z866⟩,(R Z1529 u96 96),Z2412,Z3246⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3498,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1054 u69 69),Z4034,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u107 Z1789 107),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u44 Z543 44),Z3689,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1269,Z4135,Z1269,Z1269⟩,(R u71 Z1994 71),Z2787⟩,⟨⟨(R u7 Z704 7),Z3876,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u96 96),Z2311,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z907,Z3955,Z907,Z907⟩,Z1552,Z2439,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z3295 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z3964,Z921,Z921⟩,Z1572,Z2464⟩,⟨⟨(R u71 Z309 71),Z3510,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z4041,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1828,Z2655⟩,⟨⟨Z570,Z3710,Z570,Z570⟩,⟨(R Z1292 u58 58),Z4141,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z721 71),Z3881,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1439,(R (R Z2327 u105 105) u125 125),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3333,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z3982,Z952,Z952⟩,Z1611,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z370 1),Z3559,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1103 70),Z4061,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1876 u5 5),(R u120 Z2684 120)⟩,⟨⟨Z609,Z3776,Z609,Z609⟩,⟨(R Z1347 u59 59),Z4161,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2081 57),(R u120 Z2836 120)⟩,⟨⟨Z763,Z3906,Z763,Z763⟩,(R (R Z1480 u89 89) u125 125),Z2345,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z163,Z3385,Z163,Z163⟩,⟨Z991,Z4002,Z991,Z991⟩,(R u42 Z1701 42),(R Z2566 u58 58)⟩,⟨⟨(R u42 Z440 42),Z3594,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1146 71),Z4082,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1923 6),Z2713⟩,⟨⟨(R u6 Z644 6),Z3811,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1381,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R u120 Z2890 120)⟩,⟨⟨(R u65 Z824 65),Z3926,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,Z2384,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3452,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,Z4020,Z1032,Z1032⟩,Z1758,(R Z2619 u59 59)⟩,⟨⟨Z506,Z3629,Z506,Z506⟩,⟨(R Z1210 u96 96),Z4104,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1967 7),Z2760⟩,⟨⟨(R u70 Z679 70),Z3859,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1404,Z2283,(R u120 Z2908 120)⟩,⟨⟨Z882,Z3944,Z882,Z882⟩,Z1535,Z2418,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3304 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,Z3968,Z928,Z928⟩,Z1578,Z2475⟩,⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4046,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1846 u108 108),Z2662⟩,⟨⟨(R Z577 u108 108),Z3735,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1306,Z4146,Z1306,Z1306⟩,(R Z2034 u56 56),Z2817⟩,⟨⟨(R u71 Z729 71),Z3885,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1452,Z2331,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3341,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z972,Z3986,Z972,Z972⟩,(R u1 Z1644 1),Z2541⟩,⟨⟨(R u1 Z385 1),Z3568,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z4065,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,Z2689⟩,⟨⟨Z616,Z3783,Z616,Z616⟩,Z1365,(R u44 (R u42 Z2121 42) 44),(R u120 Z2840 120)⟩,⟨⟨(R Z786 u96 96),Z3910,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1485,Z2358,Z3158⟩⟩,⟨⟨⟨Z189,Z3408,Z189,Z189⟩,⟨Z999,Z4006,Z999,Z999⟩,Z1716,Z2583⟩,⟨⟨Z453,Z3606,Z453,Z453⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1938 70),Z2726⟩,⟨⟨(R u6 Z651 6),Z3823,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u44 (R u42 Z2235 42) 44),(R u120 Z2896 120)⟩,⟨⟨Z847,Z3930,Z847,Z847⟩,Z1513,Z2392,Z3231⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3470,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z4026,Z1039,Z1039⟩,Z1775,Z2630⟩,⟨⟨(R u107 Z516 107),Z3645,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u57 Z1226 57),Z4108,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1974 7),Z2771⟩,⟨⟨(R u7 Z691 7),Z3863,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1411,Z2297,(R u57 Z2923 57)⟩,⟨⟨Z895,Z3948,Z895,Z895⟩,Z1540,Z2422,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3318,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z3974,Z935,Z935⟩,(R Z1583 u96 96),Z2485⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3525,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4050 u96 96),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1851 u108 108),Z2676⟩,⟨⟨Z583,Z3754,Z583,Z583⟩,⟨(R Z1316 u89 89),Z4151,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2048,Z2821⟩,⟨⟨Z739,Z3897,Z739,Z739⟩,Z1457,(R u42 Z2335 42),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z977,(R Z3990 u96 96),Z977,Z977⟩,(R u1 Z1659 1),Z2548⟩,⟨⟨(R u65 Z405 65),Z3574,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),Z4071,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,Z2693⟩,⟨⟨Z625,Z3789,Z625,Z625⟩,(R Z1373 u123 123),(R u44 (R u42 Z2128 42) 44),Z2845⟩,⟨⟨(R u1 Z795 1),(R Z3914 u96 96),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,Z2369,(R Z3181 u58 58)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3424,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1003,Z4012,Z1003,Z1003⟩,(R Z1741 u106 106),Z2595⟩,⟨⟨(R Z473 u106 106),Z3614,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1163,(R Z4093 u96 96),Z1163,Z1163⟩,(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3833,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u44 (R u42 Z2239 42) 44),(R u120 Z2900 120)⟩,⟨⟨Z858,Z3936,Z858,Z858⟩,Z1525,(R u107 Z2409 107),(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3489,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z4031,Z1048,Z1048⟩,(R u107 Z1783 107),(R Z2643 u113 113)⟩,⟨⟨(R u44 Z531 44),Z3663,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u57 Z1234 57),Z4132,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1988 71),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z700 7),Z3873,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1421,Z2302,(R u57 Z2927 57)⟩,⟨⟨Z900,Z3952,Z900,Z900⟩,Z1547,Z2432,Z3271⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3323,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z3978,Z945,Z945⟩,Z1601,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3550,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1097 70),Z4056,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1866,(R u120 Z2680 120)⟩,⟨⟨Z599,Z3759,Z599,Z599⟩,⟨Z1343,Z4156,Z1343,Z1343⟩,Z2059,(R Z2830 u56 56)⟩,⟨⟨Z755,Z3902,Z755,Z755⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2340 42),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z984,Z3998,Z984,Z984⟩,(R u65 Z1679 65),Z2560⟩,⟨⟨(R u42 Z431 42),Z3581,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u7 Z1130 7),Z4076,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1902 u69 69),Z2703⟩,⟨⟨(R u6 Z635 6),Z3805,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1377,(R (R u42 Z2142 42) u58 58),Z2850⟩,⟨⟨(R u1 Z806 1),Z3922,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,(R Z2378 u106 106),(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4016,Z1019,Z1019⟩,(R Z1745 u106 106),Z2613⟩,⟨⟨(R Z496 u43 43),Z3619,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R Z1187 u56 56),(R Z4097 u96 96),(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z673 70),Z3840,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,(R u44 Z2243 44),(R u120 Z2904 120)⟩,⟨⟨Z868,Z3940,Z868,Z868⟩,(R Z1530 u96 96),(R u107 Z2413 107),Z3247⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3500,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,(R Z4035 u96 96),Z1057,Z1057⟩,Z1795,Z2647⟩,⟨⟨Z548,Z3690,Z548,Z548⟩,⟨Z1272,Z4137,Z1272,Z1272⟩,(R u71 Z1997 71),Z2788⟩,⟨⟨(R u7 Z706 7),Z3877,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1426 u96 96),Z2317,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z909,Z3956,Z909,Z909⟩,Z1553,(R u44 Z2441 44),Z3280⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3296,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z3965,Z924,Z924⟩,Z1573,Z2469⟩,⟨⟨(R u71 Z310 71),Z3512,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z4042,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1831,Z2656⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4142,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z723 71),Z3882,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,(R (R Z2328 u105 105) u125 125),(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3335,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z953,Z3983,Z953,Z953⟩,Z1612,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z373 1),Z3563,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,Z4062,Z1105,Z1105⟩,Z1880,(R u120 Z2685 120)⟩,⟨⟨Z610,Z3778,Z610,Z610⟩,⟨(R Z1348 u59 59),Z4165,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2083 57),(R u120 Z2837 120)⟩,⟨⟨Z769,Z3907,Z769,Z769⟩,Z1481,(R u42 Z2346 42),(R u57 Z3122 57)⟩⟩,⟨⟨⟨Z164,Z3386,Z164,Z164⟩,⟨Z992,Z4003,Z992,Z992⟩,Z1705,(R Z2567 u58 58)⟩,⟨⟨Z442,Z3596,Z442,Z442⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1924 6),Z2721⟩,⟨⟨(R u6 Z647 6),Z3816,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1382,(R (R (R u107 Z2221 107) u108 108) u123 123),(R u120 Z2891 120)⟩,⟨⟨(R u65 Z830 65),Z3927,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,Z2385,Z3204⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3456,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4023,Z1034,Z1034⟩,(R Z1768 u43 43),(R Z2620 u59 59)⟩,⟨⟨(R u107 Z507 107),Z3632,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u57 Z1220 57),Z4105,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1968 7),Z2761⟩,⟨⟨Z682,Z3860,Z682,Z682⟩,Z1405,Z2287,(R u120 Z2909 120)⟩,⟨⟨Z884,Z3945,Z884,Z884⟩,Z1537,(R u107 Z2419 107),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z3307 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,Z3969,Z929,Z929⟩,Z1579,(R Z2482 u108 108)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3521,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4047,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1847 u108 108),Z2663⟩,⟨⟨(R Z578 u108 108),Z3737,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u122 Z1308 122),Z4147,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z2035 u56 56),Z2818⟩,⟨⟨(R u71 Z730 71),Z3886,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1453,Z2332,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z973,Z3987,Z973,Z973⟩,(R u1 Z1647 1),Z2542⟩,⟨⟨(R u1 Z386 1),Z3569,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z4068,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,(R u120 Z2690 120)⟩,⟨⟨Z618,Z3784,Z618,Z618⟩,(R (R Z1370 u89 89) u123 123),(R u42 Z2122 42),(R u120 Z2841 120)⟩,⟨⟨(R Z789 u96 96),Z3911,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1486,Z2359,Z3178⟩⟩,⟨⟨⟨Z190,Z3412,Z190,Z190⟩,⟨Z1000,Z4009,Z1000,Z1000⟩,Z1720,(R u122 Z2584 122)⟩,⟨⟨Z459,Z3610,Z459,Z459⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1940 70),Z2729⟩,⟨⟨(R u6 Z653 6),Z3824,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1387,(R u44 (R u42 Z2236 42) 44),(R u120 Z2897 120)⟩,⟨⟨Z849,Z3933,Z849,Z849⟩,Z1514,Z2396,(R Z3232 u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3472,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z4027,Z1041,Z1041⟩,(R u107 Z1777 107),Z2639⟩,⟨⟨(R u107 Z519 107),Z3651,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u57 Z1229 57),Z4110,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1976 7),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z694 7),Z3864,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2299,(R u57 Z2924 57)⟩,⟨⟨Z896,Z3949,Z896,Z896⟩,Z1541,Z2424,Z3267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z3975,Z937,Z937⟩,(R Z1584 u96 96),(R Z2486 u108 108)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3545,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4051,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1852,Z2677⟩,⟨⟨Z586,Z3756,Z586,Z586⟩,⟨Z1322,Z4152,Z1322,Z1322⟩,(R u120 Z2049 120),Z2823⟩,⟨⟨Z745,Z3898,Z745,Z745⟩,Z1462,(R u42 Z2336 42),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z978,Z3991,Z978,Z978⟩,Z1661,Z2551⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3575,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1126 7),Z4072,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,Z2697⟩,⟨⟨(R Z627 u69 69),Z3792,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u44 (R u42 Z2130 42) 44),Z2846⟩,⟨⟨(R u1 Z798 1),Z3915,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,Z2371,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1004,Z4013,Z1004,Z1004⟩,Z1742,Z2598⟩,⟨⟨Z474,Z3615,Z474,Z474⟩,⟨Z1168,(R Z4094 u96 96),Z1168,Z1168⟩,(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z667 70),Z3835,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R u44 Z2240 44),(R u120 Z2901 120)⟩,⟨⟨Z860,Z3937,Z860,Z860⟩,Z1526,Z2410,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4032,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1784,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u44 Z534 44),Z3665,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1235 57),Z4133,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1991 71),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z701 7),Z3874,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1422 u96 96),Z2304,(R u57 Z2928 57)⟩,⟨⟨Z902,(R Z3953 u96 96),Z902,Z902⟩,Z1549,Z2435,Z3274⟩⟩⟩,⟨⟨⟨⟨Z35,Z3325,Z35,Z35⟩,⟨Z947,Z3979,Z947,Z947⟩,Z1608,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3553,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1099 70),Z4057,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1869,Z2681⟩,⟨⟨(R Z601 u5 5),Z3762,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4157,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 (R u42 Z2070 42) 57),(R u120 Z2833 120)⟩,⟨⟨Z758,Z3903,Z758,Z758⟩,(R (R Z1477 u89 89) u125 125),(R u42 Z2341 42),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z3999,Z986,Z986⟩,(R (R Z1687 u105 105) u113 113),(R Z2562 u58 58)⟩,⟨⟨Z433,Z3589,Z433,Z433⟩,⟨(R u71 Z1139 71),(R Z4077 u96 96),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),Z2704⟩,⟨⟨(R u6 Z638 6),Z3806,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1378,(R u107 Z2214 107),Z2858⟩,⟨⟨(R u1 Z809 1),Z3923,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1496,(R Z2380 u106 106),(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z4017,Z1022,Z1022⟩,Z1746,(R Z2615 u59 59)⟩,⟨⟨Z501,Z3620,Z501,Z501⟩,⟨(R u120 Z1193 120),(R Z4099 u96 96),(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1952,Z2753⟩,⟨⟨(R u70 Z674 70),Z3841,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1395,(R u44 (R Z2248 u43 43) 44),(R u120 Z2905 120)⟩,⟨⟨Z872,Z3941,Z872,Z872⟩,(R Z1531 u96 96),(R u107 Z2414 107),Z3257⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3501,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z4036,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1799,Z2649⟩,⟨⟨Z559,Z3696,Z559,Z559⟩,⟨Z1275,Z4138,Z1275,Z1275⟩,(R u71 Z1999 71),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z714 71),Z3878,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1427 u96 96),(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z913,Z3961,Z913,Z913⟩,Z1555,(R u44 Z2442 44),Z3283⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z3298 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z925,Z3966,Z925,Z925⟩,Z1575,Z2470⟩,⟨⟨(R u71 Z311 71),Z3515,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4043,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1832,Z2657⟩,⟨⟨(R Z575 u108 108),Z3727,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1294 u58 58),Z4144,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2005,Z2804⟩,⟨⟨(R u71 Z726 71),Z3883,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1450,Z2329,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3337,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z958,Z3984,Z958,Z958⟩,Z1613,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z4063,Z1110,Z1110⟩,Z1881,(R u120 Z2686 120)⟩,⟨⟨Z612,Z3780,Z612,Z612⟩,⟨Z1353,Z4166,Z1353,Z1353⟩,(R u44 (R u42 Z2118 42) 44),(R u120 Z2838 120)⟩,⟨⟨Z772,Z3908,Z772,Z772⟩,Z1482,(R u42 Z2348 42),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z187,Z3388,Z187,Z187⟩,⟨Z995,Z4004,Z995,Z995⟩,(R u42 Z1707 42),(R u122 Z2578 122)⟩,⟨⟨Z448,Z3598,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4084,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1925 6),Z2722⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1384,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u120 Z2892 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3928,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1505,Z2386,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3458,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z4024,Z1035,Z1035⟩,(R Z1771 u43 43),Z2626⟩,⟨⟨(R u107 Z510 107),Z3633,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u57 Z1223 57),Z4106,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1971 7),Z2762⟩,⟨⟨Z686,Z3861,Z686,Z686⟩,Z1409,Z2289,(R u120 Z2910 120)⟩,⟨⟨Z892,Z3946,Z892,Z892⟩,Z1538,(R u107 Z2420 107),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3313 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z3970,Z931,Z931⟩,(R Z1581 u96 96),(R Z2483 u108 108)⟩,⟨⟨Z315,Z3522,Z315,Z315⟩,⟨(R u6 Z1077 6),Z4048,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1849 u108 108),Z2667⟩,⟨⟨(R Z579 u108 108),Z3739,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u122 Z1310 122),Z4148,(R u122 Z1310 122),(R u122 Z1310 122)⟩,(R u120 Z2043 120),Z2819⟩,⟨⟨(R u71 Z732 71),Z3895,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1454,Z2333,(R u122 Z3091 122)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z975,Z3988,Z975,Z975⟩,(R u1 Z1653 1),Z2545⟩,⟨⟨Z391,Z3570,Z391,Z391⟩,⟨(R u7 Z1120 7),Z4069,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,(R u120 Z2691 120)⟩,⟨⟨Z619,Z3786,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),(R u42 Z2124 42),Z2843⟩,⟨⟨(R Z790 u96 96),Z3912,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1487,Z2363,(R Z3179 u58 58)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3415,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1001,Z4010,Z1001,Z1001⟩,Z1722,(R Z2590 u113 113)⟩,⟨⟨(R Z469 u106 106),Z3611,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1941 70),Z2736⟩,⟨⟨Z656,Z3825,Z656,Z656⟩,Z1388,(R u44 (R u42 Z2237 42) 44),(R u120 Z2898 120)⟩,⟨⟨Z854,Z3934,Z854,Z854⟩,Z1516,Z2398,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3486,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z4029,Z1043,Z1043⟩,Z1778,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z521,Z3654,Z521,Z521⟩,⟨(R u57 Z1231 57),Z4111,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1977 7),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z695 7),Z3866,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,Z2300,(R u57 Z2925 57)⟩,⟨⟨Z897,Z3950,Z897,Z897⟩,Z1543,(R u107 Z2425 107),Z3268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3976,Z939,Z939⟩,(R Z1585 u96 96),(R Z2487 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3546,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4054,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1860,(R u120 Z2678 120)⟩,⟨⟨Z590,Z3757,Z590,Z590⟩,⟨Z1333,Z4153,Z1333,Z1333⟩,(R u120 Z2051 120),Z2824⟩,⟨⟨Z749,Z3900,Z749,Z749⟩,Z1468,Z2337,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z982,Z3992,Z982,Z982⟩,(R u65 Z1670 65),Z2553⟩,⟨⟨Z421,Z3577,Z421,Z421⟩,⟨(R u7 Z1127 7),Z4074,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),Z2700⟩,⟨⟨(R Z628 u69 69),Z3801,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u44 (R u42 Z2132 42) 44),Z2847⟩,⟨⟨(R u1 Z802 1),Z3916,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,(R Z2376 u106 106),(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,Z4014,Z1013,Z1013⟩,(R Z1743 u106 106),Z2601⟩,⟨⟨Z477,Z3616,Z477,Z477⟩,⟨Z1174,(R Z4095 u96 96),Z1174,Z1174⟩,(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3837,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1392,(R u44 Z2241 44),(R u120 Z2902 120)⟩,⟨⟨Z863,Z3938,Z863,Z863⟩,(R Z1528 u96 96),Z2411,Z3245⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3495,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1053 u69 69),Z4033,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u107 Z1786 107),(R Z2645 u123 123)⟩,⟨⟨(R u44 Z540 44),Z3670,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1237,Z4134,Z1237,Z1237⟩,(R u71 Z1993 71),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z703 7),Z3875,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1423 u96 96),Z2306,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z905,(R Z3954 u96 96),Z905,Z905⟩,Z1550,(R u44 Z2436 44),Z3276⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3327,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z3980,Z950,Z950⟩,Z1609,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3555,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1100 70),Z4058,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),Z2682⟩,⟨⟨(R Z602 u5 5),Z3763,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),Z4159,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 (R u42 Z2072 42) 57),(R u120 Z2834 120)⟩,⟨⟨Z760,Z3904,Z760,Z760⟩,(R Z1478 u125 125),(R u42 Z2342 42),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z4000,Z987,Z987⟩,Z1693,(R Z2563 u58 58)⟩,⟨⟨(R u42 Z434 42),Z3591,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u71 Z1142 71),Z4078,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),Z2707⟩,⟨⟨(R u6 Z641 6),Z3809,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1379,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),(R u120 Z2887 120)⟩,⟨⟨(R u1 Z811 1),Z3924,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1497,(R Z2381 u106 106),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z4018,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1749,(R Z2616 u59 59)⟩,⟨⟨Z503,Z3623,Z503,Z503⟩,⟨(R u120 Z1196 120),(R Z4100 u96 96),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1958,Z2758⟩,⟨⟨(R u70 Z676 70),Z3854,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1400,Z2276,(R u120 Z2906 120)⟩,⟨⟨Z873,Z3942,Z873,Z873⟩,(R Z1533 u96 96),(R u107 Z2415 107),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3508,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z4039,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1822,Z2650⟩,⟨⟨Z561,Z3707,Z561,Z561⟩,⟨Z1277,Z4139,Z1277,Z1277⟩,(R u71 Z2000 71),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z717 71),Z3879,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R Z2324 u105 105),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z916,Z3962,Z916,Z916⟩,Z1560,Z2459,(R u120 Z3292 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457700 ok2457700)
