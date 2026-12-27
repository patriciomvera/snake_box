import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444596 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114800369) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 16644186232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734412128323) (lf 52232909938719)) (node (node (lf 927837191354318982) (lf 3162411) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 15302344762) (lf 11611234469) (lf 11611234469)) (lf 120410416455883) (lf 130857454854310)) (node (node (lf 18143619768341) (lf 3490145) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437260579666835947542) (lf 139653681234026) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132506252353743) (lf 68727060930605)) (node (node (lf 6375596059) (lf 14630469637) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 136904298930329) (lf 16175194345))) (node (node (node (lf 1089541) (lf 3260675) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 136349643374616) (lf 26940786663461) (lf 26940786663461)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 5570224147) (lf 3522871) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 138551887888456) (lf 4228243495) (lf 4228243495)) (lf 5436448837) (lf 13282160193960348811304)) (node (node (lf 7969822190145161560200) (lf 3342703) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825655849) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 2214846489) (lf 10201653272) (lf 2214846489) (lf 2214846489)) (lf 1564735) (lf 122610379350171) (lf 2039989))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466154191170060422) (lf 15101321433)) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7583703087) (lf 131955757547606) (lf 7583703087) (lf 7583703087)) (lf 1695823) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3375485) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 1761367) (lf 69826438291503)) (node (node (lf 6644080675) (lf 15033171975) (lf 6644080675) (lf 6644080675)) (lf 105015911309471) (lf 68725987057749) (lf 2039993))) (node (node (node (lf 918828892453732484) (lf 3162395) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 109963377180726) (lf 129205167055019) (lf 129205167055019)) (lf 128107668906181) (lf 1062977070777794724)) (node (node (lf 84022336846697872777953286) (lf 3473751) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 138553498501216) (lf 3691405331) (lf 3691405331)) (lf 14966972615) (lf 13355929156955920744490)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 11584825526706189451290) (lf 119311441764553) (lf 140203773452495)) (node (node (lf 125905692565667) (lf 12080021521) (lf 125905692565667) (lf 125905692565667)) (lf 1441185969645944864) (lf 9298167940976811344076) (lf 2072797)))) (node (node (node (node (lf 548899) (lf 16980582625) (lf 548899) (lf 548899)) (node (lf 100617059377319) (lf 98966247473176) (lf 100617059377319) (lf 100617059377319)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 136351925076026) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 130857387475110)) (node (node (lf 10330428900450345582600) (lf 3424615) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 105015777091735) (lf 138555109113976) (lf 105015777091735) (lf 105015777091735)) (lf 8265082710607389065360) (lf 132507057873069)) (node (node (lf 10805829787) (lf 1867909) (lf 10805829787) (lf 10805829787)) (lf 8389107765) (lf 9150593986187843141784) (lf 16175177937))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 100066832859176) (lf 97318121824421) (lf 97318121824421)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 15302557780) (lf 11879702695) (lf 11879702695)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 50031738707987) (lf 3457393) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136281) (lf 1531270608053633044) (lf 62129856929871)) (node (node (lf 6509830169) (lf 12080701492) (lf 6509830169) (lf 6509830169)) (lf 8523341883) (lf 999920078253801626) (lf 1876181))) (node (node (node (lf 7379382255801213173892) (lf 3326223) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831894059) (lf 116560312827956) (lf 58827831894059) (lf 58827831894059)) (lf 44535120453701) (lf 15101304993)) (node (node (lf 117108257235091) (lf 3162443) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 123159932829786) (lf 132503030849709) (lf 132503030849709)) (lf 5302214727) (lf 9150666052578913616040)) (node (node (lf 2214830107) (lf 3473789) (lf 2214830107) (lf 2214830107)) (lf 136901614297241) (lf 1540278906820018198) (lf 132507192090831)) (node (node (lf 6644129827) (lf 15436144742) (lf 6644129827) (lf 6644129827)) (lf 140200551833775) (lf 68725718556749) (lf 16712016089))) (node (node (node (lf 385055) (lf 3490077) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 123157516910646) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8560226109437932765320) (lf 61029942616135)) (node (node (lf 118207768879251) (lf 3391835) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 16107995248) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 131407411765419)) (node (node (lf 14832378013) (lf 12080021509) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 136904298930391) (lf 8855513644349823500462)) (node (node (lf 6641602578041397330052) (lf 12482723857) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4765294659) (lf 1826911) (lf 210015244632158)))) (node (node (node (node (lf 1597573) (lf 139654890193120) (lf 1597573) (lf 1597573)) (node (lf 127005338427555) (lf 116558433779736) (lf 127005338427555) (lf 127005338427555)) (lf 125908377215173) (lf 123710025195727)) (node (node (lf 1712273) (lf 3391797) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 117661166649416) (lf 15906349229) (lf 15906349229)) (lf 129207314768067) (lf 62129454243881)) (node (node (lf 119309428007063) (lf 3359083) (lf 119309428007063) (lf 119309428007063)) (lf 101167352037526) (lf 6107603027) (lf 139104127639757)) (node (node (lf 10671579287) (lf 16107217008) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 52233044189211) (lf 8892402629997261095088))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 117659019165736) (lf 97318121824393) (lf 97318121824393)) (lf 127007486189767) (lf 9371954918371161129118)) (node (node (lf 1220629) (lf 3375425) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (lf 14832738507) (lf 132506789404841)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (lf 31339638497305) (lf 14832836821) (lf 62129856897071)) (node (node (lf 123705863954585) (lf 12483354682) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 122060489179290) (lf 2039929))) (node (node (node (lf 630801) (lf 3277077) (lf 630801) (lf 630801)) (node (lf 96218878664867) (lf 15302295604) (lf 96218878664867) (lf 96218878664867)) (lf 119310502125765) (lf 6913024067)) (node (node (lf 6641530511650192507012) (lf 3342673) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1080961229026328720) (lf 136354072559706) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7449862223) (lf 61030211084331)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 122610110881943) (lf 132507192058031)) (node (node (lf 93469629776035) (lf 16644104312) (lf 93469629776035) (lf 93469629776035)) (lf 1144019321196298398) (lf 123709890978005) (lf 68726792364093))) (node (node (node (lf 1433745) (lf 3277089) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 118208171532435) (lf 3342685) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363446580124630417428) (lf 128658296356966) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 53331750395977) (lf 129758144315562)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103366643761306) (lf 136903762043033) (lf 62129856946281)) (node (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 6644359235) (lf 53332690034719) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 15302066200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8412670172895966150788) (lf 140202833862871)) (node (node (lf 3422724115) (lf 3408183) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 126457259802696) (lf 7449485359) (lf 7449485359)) (lf 1053962173398212802) (lf 66528037642313)) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655861) (lf 5839151171) (lf 9298240007368016167116)) (node (node (lf 14966579351) (lf 16912523388) (lf 14966579351) (lf 14966579351)) (lf 1135011022429913260) (lf 12765570287955625001034) (lf 203416228479026))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 126455112319016) (lf 97318121808009) (lf 97318121808009)) (lf 127008023044291) (lf 1585320401457348640)) (node (node (lf 29139004497941) (lf 3547567) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 123159664394326) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 3252619) (lf 102815008776339) (lf 102815008776339)) (lf 8120639529) (lf 121510330671253) (lf 61030076833871)) (node (node (lf 1008894837821472912) (lf 14228185172) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 69823216705567) (lf 68725718605909) (lf 8121024568))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 136351522422836) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906183) (lf 15638241477)) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 126458870415456) (lf 3557187619) (lf 3557187619)) (lf 16040730831) (lf 61030076801067)) (node (node (lf 6241624093) (lf 3506559) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 118761685827734) (lf 131407411994831)) (node (node (lf 10773096719422698307588) (lf 17046757502) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 4228325409) (lf 139103053766869) (lf 1711436585126035516))) (node (node (node (lf 1695879) (lf 3309861) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 109963645616186) (lf 4094009381) (lf 4094009381)) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 7895918115861830975622) (lf 3375457) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 101553901283135817486237712) (lf 62129722712109)) (node (node (lf 4228128799) (lf 14227767301) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 119311307448473) (lf 13577312605488510795824)) (node (node (lf 56628540153895) (lf 1867921) (lf 56628540153895) (lf 56628540153895)) (lf 13624729795) (lf 69825498701903) (lf 140203706269886))))) (node (node (node (node (node (lf 286727) (lf 17114800353) (lf 286727) (lf 286727)) (node (lf 96218610196643) (lf 16912449553) (lf 96218610196643) (lf 96218610196643)) (lf 46734412161093) (lf 69825364451407)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 129206509478091) (lf 1071984270166769830)) (node (node (lf 31337759301653) (lf 3514795) (lf 31337759301653) (lf 31337759301653)) (node (lf 11437233557518980268054) (lf 136355548954736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 123709085556937) (lf 13429734148749316948012)) (node (node (lf 4228112407) (lf 15033171973) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 136903761928345) (lf 16175194321))) (node (node (node (lf 172037) (lf 3293443) (lf 172037) (lf 172037)) (node (lf 57727649128487) (lf 138548666662936) (lf 57727649128487) (lf 57727649128487)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 7449468967) (lf 117661971955796) (lf 7449468967) (lf 7449468967)) (lf 6241787981) (lf 13282196226605859799080)) (node (node (lf 1269787) (lf 3375473) (lf 1269787) (lf 1269787)) (lf 3825655833) (lf 51132995624981) (lf 1957999)) (node (node (lf 6509830175) (lf 11274616839) (lf 6509830175) (lf 6509830175)) (lf 4228341815) (lf 121510733373595) (lf 2072805))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 100067638165556) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489772093574) (lf 15101321425)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703017) (lf 136353804124246) (lf 3288703017) (lf 3288703017)) (lf 5436465227) (lf 132506789159081)) (node (node (lf 981871590655615122) (lf 3391869) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 1540282755446358086) (lf 110620845065368920025317422)) (node (node (lf 2886000675) (lf 15033491552) (lf 2886000675) (lf 2886000675)) (lf 140200551866551) (lf 53332555767837) (lf 16712016089))) (node (node (node (lf 253969) (lf 3195163) (lf 253969) (lf 253969)) (node (lf 129205167022243) (lf 116560447045686) (lf 129205167022243) (lf 129205167022243)) (lf 119311039013001) (lf 1892455)) (node (node (lf 84023517438318590189256710) (lf 3490135) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840803) (lf 139653010145376) (lf 3959840803) (lf 3959840803)) (lf 16040714439) (lf 13355938164155175485482)) (node (node (lf 14832345243) (lf 10201636888) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 136903762043093) (lf 140203773452463)) (node (node (lf 99517413531813) (lf 12080783412) (lf 99517413531813) (lf 99517413531813)) (lf 1441185969377509408) (lf 9298167940976811344028) (lf 2072765)))) (node (node (node (node (lf 9518817198302440767492) (lf 16980517089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338443943) (lf 100065759117336) (lf 127005338443943) (lf 127005338443943)) (lf 125907571876035) (lf 105784551419033653416149022)) (node (node (lf 1187977) (lf 3162419) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 120410416439491) (lf 1908841)) (node (node (lf 101715094462613) (lf 3457383) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 139654620758136) (lf 105015642742935) (lf 105015642742935)) (lf 8855378520966094717072) (lf 139104127639781)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 9150593986187708924056) (lf 16175177905))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 101716168335525) (lf 102265856147496) (lf 101716168335525) (lf 101716168335525)) (lf 118210990497987) (lf 140202699579599)) (node (node (lf 10403094675) (lf 3277119) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825639465) (lf 12544200348022960848916) (lf 62129856929839)) (node (node (lf 87046200935750735069642768) (lf 12214255623) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4228309039) (lf 122060556427418) (lf 1876149))) (node (node (node (lf 7379454313395251101828) (lf 3522835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831861283) (lf 117659824472116) (lf 58827831861283) (lf 58827831861283)) (lf 57729259987013) (lf 15101272225)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030849705) (lf 15302606938) (lf 132503030849705) (lf 132503030849705)) (lf 6375989323) (lf 1925227)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 1540282755446259734) (lf 132507192090799)) (node (node (lf 11208532131) (lf 16107044871) (lf 11208532131) (lf 11208532131)) (lf 140200551833759) (lf 68725718556701) (lf 16712016057))) (node (node (node (lf 647215) (lf 3178785) (lf 647215) (lf 647215)) (node (lf 1053944578930204834) (lf 15302311990) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8560262138234951729288) (lf 61029808365639)) (node (node (lf 100615985504407) (lf 3440987) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538661834773) (lf 16644866168) (lf 33538661834773) (lf 33538661834773)) (lf 62127843434573) (lf 130857723322570)) (node (node (lf 12684861589) (lf 12080685108) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 123709622509721) (lf 9372026984762365821102)) (node (node (lf 8412490009117514285188) (lf 13422362641) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5033730115) (lf 53332690034775) (lf 210015244632126)))) (node (node (node (node (lf 1204359) (lf 139654890127584) (lf 1204359) (lf 1204359)) (node (lf 127005875298467) (lf 117657945423896) (lf 127005875298467) (lf 127005875298467)) (lf 7822338331541218279556) (lf 140202833862875)) (node (node (lf 1204243) (lf 3424565) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 981897982156300482) (lf 66527500755017)) (node (node (lf 88520954912905) (lf 3391851) (lf 88520954912905) (lf 88520954912905)) (lf 855785096552431766) (lf 5704933443) (lf 139104127639725)) (node (node (lf 12819095707) (lf 16643981317) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 51133398278171) (lf 811091))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 128104984289447) (lf 119858042454056) (lf 128104984289447) (lf 128104984289447)) (lf 127008023060679) (lf 9371954918370892693662)) (node (node (lf 29138736029715) (lf 3408193) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 136904835915977)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119913) (lf 14564368581) (lf 69826572574799)) (node (node (lf 123705863938201) (lf 13422362631) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 1810525) (lf 991336))) (node (node (node (lf 368669) (lf 3162391) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147973) (lf 6913024035)) (node (node (lf 7822230218758660702340) (lf 3375445) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1080961229026295952) (lf 138553095848026) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14027448523) (lf 59930565173323)) (node (node (lf 6241394717) (lf 3408255) (lf 6241394717) (lf 6241394717)) (lf 1116994424628740264) (lf 122609976533143) (lf 140203907735759)) (node (node (lf 1351717) (lf 16912449543) (lf 1351717) (lf 1351717)) (lf 1144019321196232862) (lf 123709890977997) (lf 208915598770268))) (node (node (node (lf 1695889) (lf 3178789) (lf 1695889) (lf 1695889)) (node (lf 7315234859) (lf 136351656640566) (lf 7315234859) (lf 7315234859)) (lf 58829979623499) (lf 13208364209916567142438)) (node (node (lf 118209782145171) (lf 3211615) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464594523139899412) (lf 131956831289446) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62128917192781) (lf 130857655943338)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 123709622493385) (lf 62129722695761)) (node (node (lf 1368103) (lf 15033171985) (lf 1368103) (lf 1368103)) (lf 6644392003) (lf 53332690001999) (lf 17114718431)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 8486322024707362447494) (lf 126454038577176) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8412670172896167501956) (lf 123710025162911)) (node (node (lf 5570207763) (lf 3424567) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 128656283091016) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 66528037642281)) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813353) (lf 5839151123) (lf 9298240007368016167084)) (node (node (lf 14966841503) (lf 17046741118) (lf 14966841503) (lf 14966841503)) (lf 1135011022429913244) (lf 12765570287955625000986) (lf 2072825))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023109831) (lf 1585320401457250336)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781505959783715651750) (lf 15302574166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480325) (lf 132506789388457)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (lf 8120639513) (lf 14832803989) (lf 69826438324303)) (node (node (lf 1335331) (lf 14362001415) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 68725718605901) (lf 8121024568))) (node (node (node (lf 1417373) (lf 3408153) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 138550545711156) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125705) (lf 15638241445)) (node (node (lf 47832447000599) (lf 3359063) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 128657893703776) (lf 3557187603) (lf 3557187603)) (lf 13893198023) (lf 13355938164705535475786)) (node (node (lf 85837127663781805736280084) (lf 3539327) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064487979) (lf 999917878962077846) (lf 131407411994799)) (node (node (lf 95119098552483) (lf 10200743953) (lf 95119098552483) (lf 95119098552483)) (lf 4094107681) (lf 121510733455517) (lf 1711436585126035516))) (node (node (node (lf 1433759) (lf 3162407) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 116560715481146) (lf 7315234853) (lf 7315234853)) (lf 12175256455500821782594) (lf 128108608413863)) (node (node (lf 7896026205551489900678) (lf 3408225) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 846777897163456660) (lf 131957099724906) (lf 846777897163456660) (lf 846777897163456660)) (lf 114912858317001) (lf 68726792478797)) (node (node (lf 6375612447) (lf 14228168788) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 136903762026649) (lf 13577312605488242360368)) (node (node (lf 56628540137507) (lf 15435874321) (lf 56628540137507) (lf 56628540137507)) (lf 111063963566275) (lf 69825498701855) (lf 17114833145))))) (node (node (node (node (node (lf 286739) (lf 17114734817) (lf 286739) (lf 286739)) (node (lf 100616656707747) (lf 17046683665) (lf 100616656707747) (lf 100616656707747)) (lf 11953832472922519257092) (lf 69825364451359)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 120410282221763) (lf 127558852591782)) (node (node (lf 10330428900450345598996) (lf 3359079) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11437260579116744491030) (lf 138554572243056) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 132505178579145) (lf 132507057873125)) (node (node (lf 6375596055) (lf 15033475168) (lf 6375596055) (lf 6375596055)) (lf 4094074925) (lf 9150593986187843240136) (lf 16175194289))) (node (node (node (lf 303109) (lf 3326211) (lf 303109) (lf 303109)) (node (lf 57728185999399) (lf 139648178307096) (lf 57728185999399) (lf 57728185999399)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 50031738724379) (lf 3408241) (lf 50031738724379) (lf 50031738724379)) (lf 8120639543) (lf 1531274456545771588) (lf 62129856929895)) (node (node (lf 2214830105) (lf 11275395112) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 122610245001371) (lf 2072789))) (node (node (node (lf 110512261243017) (lf 3260687) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 15101305049)) (node (node (lf 86321931657363) (lf 3342663) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703085) (lf 138552827412566) (lf 7583703085) (lf 7583703085)) (lf 5436465223) (lf 136904835670185)) (node (node (lf 981886983952621714) (lf 3416479) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107875993) (lf 12617996332616565440534) (lf 132507192090855)) (node (node (lf 3422871587) (lf 1867783) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 68725987057741) (lf 16712016057))) (node (node (node (lf 385041) (lf 3244315) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 117659958689846) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262142083443769540) (lf 57731273482311)) (node (node (lf 87421443301523) (lf 3539287) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840787) (lf 15436906598) (lf 3959840787) (lf 3959840787)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 10805813397) (lf 11274616837) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 119311441764505) (lf 9372026984762366017742)) (node (node (lf 125905692598437) (lf 12214255633) (lf 125905692598437) (lf 125905692598437)) (lf 1441184869865881632) (lf 9298154428528259072156) (lf 16980484317)))) (node (node (node (node (lf 1204357) (lf 16712081633) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 102264782405656) (lf 127005875314855) (lf 127005875314855)) (lf 117111747322053) (lf 105785658228184424664121374)) (node (node (lf 1319057) (lf 3277107) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 129206509461699) (lf 66528037642343)) (node (node (lf 101715631349911) (lf 3539303) (lf 101715631349911) (lf 101715631349911)) (node (lf 104465954168998) (lf 139654889193596) (lf 104465954168998) (lf 104465954168998)) (lf 8855446076609906966672) (lf 130307900350669)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 1794139) (lf 16175145169))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 92919941079177) (lf 109962437656616) (lf 92919941079177) (lf 92919941079177)) (lf 127007083520195) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3309887) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (lf 14027432139) (lf 136905372803303)) (node (node (lf 10404368998033204142098) (lf 3359091) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639449) (lf 1531274456545656852) (lf 69826572574823)) (node (node (lf 88521357631641) (lf 12214919222) (lf 88521357631641) (lf 88521357631641)) (lf 4228309023) (lf 999920078253801626) (lf 1745077))) (node (node (node (lf 237585) (lf 3178773) (lf 237585) (lf 237585)) (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12101532530700077023300) (lf 8302034753247350751392)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (node (lf 132503030833321) (lf 128657491050586) (lf 132503030833321) (lf 132503030833321)) (lf 7449731147) (lf 61030211084387)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 136901614280873) (lf 12617996332616565440534) (lf 140203907735783)) (node (node (lf 11476967587) (lf 16107233392) (lf 11476967587) (lf 11476967587)) (lf 860289795624386718) (lf 105180088500219139439820828) (lf 16711884985))) (node (node (node (lf 9961593105864873607174) (lf 3211553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 126456051843126) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443769480) (lf 61029808365607)) (node (node (lf 118208171548823) (lf 3490139) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608782372) (lf 16913301628) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 53331750412361) (lf 130857723322538)) (node (node (lf 14832345237) (lf 12214255621) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 136903762043081) (lf 9372026984762097385646)) (node (node (lf 8412526037914533249156) (lf 14227767313) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6644342851) (lf 53332690034767) (lf 210015244501054)))) (node (node (node (node (lf 1335431) (lf 138555110064352) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 119856968712216) (lf 127005875364007) (lf 127005875364007)) (lf 8412634141899923931268) (lf 123710025195679)) (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (lf 1053955576194228418) (lf 66527500754985)) (node (node (lf 101715094446217) (lf 3441003) (lf 101715094446217) (lf 101715094446217)) (lf 104465886920854) (lf 5704933395) (lf 132507057823949)) (node (node (lf 14966579355) (lf 16644087928) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 52232909905995) (lf 811059))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 128105521160359) (lf 123156577386536) (lf 128105521160359) (lf 128105521160359)) (lf 118211393151171) (lf 1843297)) (node (node (lf 46730922074131) (lf 3440961) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 136904835915945)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 14564368533) (lf 69826572574767)) (node (node (lf 725166411895472272) (lf 13422878792) (lf 725166411895472272) (lf 725166411895472272)) (lf 69823216705591) (lf 53332555817045) (lf 8121024568))) (node (node (node (lf 9887797121271134814212) (lf 3211543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 128654940913716) (lf 129204361732267) (lf 129204361732267)) (lf 110514274869385) (lf 7181459523)) (node (node (lf 7822230220957683957892) (lf 3391829) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691421747) (lf 139652607492186) (lf 3691421747) (lf 3691421747)) (lf 14027448519) (lf 59930565173291)) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (lf 1116994424628740248) (lf 122060287959238) (lf 140203907735727)) (node (node (lf 29139809902627) (lf 16912539772) (lf 29139809902627) (lf 29139809902627)) (lf 1144019320927797406) (lf 123709890977949) (lf 208915598770236))) (node (node (node (lf 1302663) (lf 3195173) (lf 1302663) (lf 1302663)) (node (lf 3288703013) (lf 138550679928886) (lf 3288703013) (lf 3288703013)) (lf 50033081278531) (lf 13208364209366475784230)) (node (node (lf 118209782210711) (lf 3318163) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608667668) (lf 136354877866086) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62128917192777) (lf 1941613)) (node (node (lf 2214846491) (lf 13422362629) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 123709622493337) (lf 13577312605488510992464)) (node (node (lf 56627600613411) (lf 15033573472) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 69825498701911) (lf 17114718399)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 128653061865496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630279) (lf 140202833862863)) (node (node (lf 1812127763) (lf 3473719) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 131954818023496) (lf 4228243499) (lf 4228243499)) (lf 5167996997) (lf 62129453998121)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813337) (lf 6107586627) (lf 9298240007368015970476)) (node (node (lf 8191210140627843104918) (lf 1105937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429847708) (lf 12765561280206010400794) (lf 2040037))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7896134315035445444742) (lf 1585320401323032608)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450033) (lf 126458199326806) (lf 1450033) (lf 1450033)) (lf 15906611405) (lf 128108474212521)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 14295802005) (lf 69826438324271)) (node (node (lf 2617548835) (lf 14362402902) (lf 2617548835) (lf 2617548835)) (lf 96114251522628260181950494) (lf 68725718605853) (lf 2040041))) (node (node (node (lf 1679517) (lf 3424537) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 139650057355316) (lf 102816082649251) (lf 102816082649251)) (lf 119311039013061) (lf 15906676933)) (node (node (lf 47832446984211) (lf 3408215) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 131956428636256) (lf 3959873587) (lf 3959873587)) (lf 14966972619) (lf 13355938164705535475754)) (node (node (lf 10805813403) (lf 1105925) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051498) (lf 122060220711062) (lf 140203773485263)) (node (node (lf 99517145063587) (lf 10201735192) (lf 99517145063587) (lf 99517145063587)) (lf 1441185969646010416) (lf 139103053766861) (lf 1711436585126035516))) (node (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 117660227125306) (lf 7315365933) (lf 7315365933)) (lf 12175328513094859710530) (lf 131407143297191)) (node (node (lf 7896026205551422750854) (lf 3440993) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499191) (lf 136355146301546) (lf 1499191) (lf 1499191)) (lf 123709085573321) (lf 68726792478765)) (node (node (lf 2080595991) (lf 14362001413) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 136904298930377) (lf 13577312604388730732592)) (node (node (lf 56628540203047) (lf 16107044881) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 52232909938767) (lf 17114833137))))) (node (node (node (node (node (lf 548883) (lf 16980582641) (lf 548883) (lf 548883)) (node (lf 127004935774371) (lf 92369177608216) (lf 127004935774371) (lf 127004935774371)) (lf 112713432342723) (lf 69825364418639)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 10330428896601853558792) (lf 3408231) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015777091751) (lf 139654083887216) (lf 105015777091751) (lf 105015777091751)) (lf 132506252353737) (lf 132507057873101)) (node (node (lf 6375858207) (lf 1867781) (lf 6375858207) (lf 6375858207)) (lf 4094074909) (lf 9150593986187843240088) (lf 16175177961))) (node (node (node (lf 565253) (lf 3350935) (lf 565253) (lf 565253)) (node (lf 89462576903014139050622984) (lf 98967321215016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98531217785703672605851654) (lf 140202699612367)) (node (node (lf 82814444134824463330082835) (lf 3440955) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 50031738740763) (lf 3441009) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136297) (lf 1531274456545771540) (lf 69826572574827)) (node (node (lf 6509830173) (lf 12080021511) (lf 6509830173) (lf 6509830173)) (lf 4228341791) (lf 122060556427466) (lf 2072757))) (node (node (node (lf 6198790635083801870468) (lf 3293455) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831877675) (lf 109963242962996) (lf 58827831877675) (lf 58827831877675)) (lf 1646665) (lf 15101305041)) (node (node (lf 99516071190675) (lf 3424585) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703081) (lf 139652339056726) (lf 7583703081) (lf 7583703081)) (lf 6376005711) (lf 9150634525732254580904)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 1540282755446358038) (lf 140203907735787)) (node (node (lf 3422904355) (lf 1867911) (lf 3422904355) (lf 3422904355)) (lf 140200551866527) (lf 68725987057693) (lf 16711884985))) (node (node (node (lf 647185) (lf 3277083) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 119858981978166) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7969930299079227113608) (lf 57731273482279)) (node (node (lf 100615582834835) (lf 3359067) (lf 100615582834835) (lf 100615582834835)) (node (lf 92484965266054652776169490) (lf 15705342058) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 12684894365) (lf 11275378728) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 123709622509769) (lf 9372026984762366017710)) (node (node (lf 125906229469349) (lf 12215001142) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 9298167940976408625308) (lf 2089087)))) (node (node (node (node (lf 1335429) (lf 139654890193136) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 109961363914776) (lf 100617059360931) (lf 100617059360931)) (lf 125907840344261) (lf 123710025195735)) (node (node (lf 1450129) (lf 3375413) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 116561655005256) (lf 15906218149) (lf 15906218149)) (lf 129207314800843) (lf 62129454243913)) (node (node (lf 119307280507017) (lf 3228009) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168982) (lf 5839167571) (lf 130307900350637)) (node (node (lf 14966595743) (lf 16107044869) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 52233044189259) (lf 16174948529))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 101716705222823) (lf 116559507521576) (lf 101716705222823) (lf 101716705222823)) (lf 118211393167559) (lf 8265145767599913156766)) (node (node (lf 84672462880915) (lf 3350935) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 131955623329876) (lf 11745452199) (lf 11745452199)) (lf 13758980293) (lf 132506789404873)) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 121510599237829) (lf 62129856897103)) (node (node (lf 123705863954589) (lf 12482723847) (lf 123705863954589) (lf 123705863954589)) (lf 8523341879) (lf 120960977551514) (lf 1135043460841767092))) (node (node (node (lf 368657) (lf 3227925) (lf 368657) (lf 368657)) (node (lf 10994736874783114616866) (lf 123157382692916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 114912455614661) (lf 7181492323)) (node (node (lf 117108525703317) (lf 3211601) (lf 117108525703317) (lf 117108525703317)) (node (lf 797232803100295312) (lf 131956025983066) (lf 797232803100295312) (lf 797232803100295312)) (lf 6375989319) (lf 61030211084363)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 136901614280857) (lf 122610110881991) (lf 132507192058063)) (node (node (lf 11476983971) (lf 16643981319) (lf 11476983971) (lf 11476983971)) (lf 1144019321196298414) (lf 105181121531399715726917660) (lf 2072701))) (node (node (node (lf 1302673) (lf 3244321) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 128655075131446) (lf 1417261) (lf 1417261)) (lf 8560262142083443753096) (lf 13208364209916567371846)) (node (node (lf 118209782161559) (lf 3277149) (lf 118209782161559) (lf 118209782161559)) (node (lf 11363464596172608782356) (lf 17047519358) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 14832607389) (lf 12214902838) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 119311441666201) (lf 1974385)) (node (node (lf 8412526040113556504708) (lf 14362001425) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033746499) (lf 69825498701915) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 123155503644696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8412670170696942895236) (lf 123710025162959)) (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 15302459464) (lf 3288719399) (lf 3288719399)) (lf 1053962173398221003) (lf 57731273269289)) (node (node (lf 6789122479188201341064) (lf 3457387) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 6107619411) (lf 132507057823917)) (node (node (lf 12819095703) (lf 16912449541) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 52232909840411) (lf 679987))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 101716705222821) (lf 15302197288) (lf 101716705222821) (lf 101716705222821)) (lf 127007486173379) (lf 1585320401457348688)) (node (node (lf 46732801122323) (lf 3522881) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 128108608430249)) (node (node (lf 120409073885339) (lf 3539315) (lf 120409073885339) (lf 120409073885339)) (lf 3825541145) (lf 14832804037) (lf 69826438324327)) (node (node (lf 1008894837821505680) (lf 14227767303) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 69823216705583) (lf 68725987057755) (lf 991288))) (node (node (node (lf 1286289) (lf 3227927) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 131953475846196) (lf 102815948431523) (lf 102815948431523)) (lf 114912455614601) (lf 7181459491)) (node (node (lf 7822230220957885309060) (lf 3424597) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959857203) (lf 15302656096) (lf 3959857203) (lf 3959857203)) (lf 14966989007) (lf 61030076801099)) (node (node (lf 6241361941) (lf 3473791) (lf 6241361941) (lf 6241361941)) (lf 1116994424494424216) (lf 122060287959190) (lf 140203773485287)) (node (node (lf 29140078370853) (lf 17046683655) (lf 29140078370853) (lf 29140078370853)) (lf 4228358201) (lf 121510733455565) (lf 208915598639164))) (node (node (node (lf 1433735) (lf 3227941) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 139650191573046) (lf 7315267629) (lf 7315267629)) (lf 58829979639883) (lf 131407277777095)) (node (node (lf 6715326495144419672198) (lf 3342687) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447589) (lf 138553901154406) (lf 103916265447589) (lf 103916265447589)) (lf 101553310987325458780586000) (lf 68727060930667)) (node (node (lf 2214846487) (lf 13422862408) (lf 2214846487) (lf 2214846487)) (lf 4094124085) (lf 136903762026697) (lf 13577312605488510992432)) (node (node (lf 30239724216359) (lf 1867793) (lf 30239724216359) (lf 30239724216359)) (lf 13624713411) (lf 53332690001951) (lf 17114587327)))) (node (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 131951596797976) (lf 1384489) (lf 1384489)) (lf 56630151028807) (lf 140202833862815)) (node (node (lf 3422740499) (lf 3506487) (lf 3422740499) (lf 3422740499)) (node (lf 7449468971) (lf 136352864600136) (lf 7449468971) (lf 7449468971)) (lf 7315497035) (lf 66527500509225)) (node (node (lf 7969822190145161576584) (lf 3309935) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136309) (lf 6107586579) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 10200743943) (lf 1318945) (lf 1318945)) (lf 1135011022027194524) (lf 122610379350219) (lf 2040021))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486430125394151096454) (lf 15101321437)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 128657222615126) (lf 3288719401) (lf 3288719401)) (lf 8707854109071898132676) (lf 136905372803273)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 990910679573102740) (lf 69826438291535)) (node (node (lf 2885984291) (lf 14630469639) (lf 2885984291) (lf 2885984291)) (lf 105015911309487) (lf 53332555767885) (lf 2040025))) (node (node (node (lf 1679533) (lf 3522841) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 102266795671606) (lf 129204361715875) (lf 129204361715875)) (lf 114912455598217) (lf 15369543845)) (node (node (lf 47832447049751) (lf 3424599) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 136354475212896) (lf 3691405347) (lf 3691405347)) (lf 16040714443) (lf 13355938164705535279146)) (node (node (lf 10537361557) (lf 1089543) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051482) (lf 123709622509781) (lf 140203773485231)) (node (node (lf 125905424130211) (lf 11274616849) (lf 125905424130211) (lf 125905424130211)) (lf 1441185969646010400) (lf 139103053766813) (lf 2072813))) (node (node (node (lf 1695919) (lf 3424553) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 113813212455107) (lf 130857454854342)) (node (node (lf 1253401) (lf 3473761) (lf 1253401) (lf 1253401)) (node (lf 11437260579666835947558) (lf 138554169589866) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132505178595529) (lf 68727060930637)) (node (node (lf 4228112411) (lf 14362386518) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 123709622395033) (lf 16175194349)) (node (node (lf 88858040197222780681601030) (lf 16643981329) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 46734143692867) (lf 69825364451415) (lf 17114833121))))))
set_option maxRecDepth 524288 in
private def p2444596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f42e38c6f0fad324630487ec98d719cc484cc6b1211323e21e84d509c61e42646c3c116ad322e1598266991313d4392868f0dee1dd2643c32105ba32161d182fe925f24bc3cc4ba5807a2e92641c2d705aa297a640c9d1010131fe0cb855c907f24f441f4c7d87ee1252616c799185a150a63dc7e7102131de20e8c7690b301b40708845123a216263cc2d705d931de06c854898eb0f0c18a4c7385aa2d323bec2c70ef931c65d9852491af24ec46b4b278a4a2c9c46b48298eea20a4492485d92762172634cc6912ad31b616a8bef063231b2463c93b118d31be0a88638986f193c39b8c3698db251c44d8300914322e44504c6b927625543f54c69921619ba633c01b015a305a632c01b087203dc2ae4c63864a1ed2630c4f5035218f2494c4210a8619bc48588e091f324ac49448d9884230d447c8542912b236444a82ee98bf0ea43f54c5d8e5a10845e287e898b7036c1918c29075e227c1804843908601b262ccba70c712406481890098af1bdc3e94c51803604fc60b494396b61b72414c8291285280641486f51287250c3e9405780ae31443cf8a00976b2ed41764c55835230a447c863898a70dfc3eb4c51977e277402b808d01163074298853b0241313e34587b291f3236c47c4b6796ce2502491c951124531363b686ea98972f3c3eb4c49979e1fa2623c6390fae31165c788fa98871c94620c64f0cdd30fe16a82ec987b03bc5f1405780ae1e8c4fc482b921220ac4aa87e898771a643d94c39835218e261bc1f90ce130d627a863698670ebc5e482ff12aa226e49d889a986325545fec93b12110166077811e80af2ff402c80570bce183c2f24c2f86ee0d7a44fc8e31206227a616c8dd128a24ba60ec3170f6d2d265a48c1e97fb01cc037805900ae18fc31985e7183a2ff4615c7ab13f11ee634f87b89853036c2a34c2398460bba613c2c70eed309628785249847236c4474c218e4e1fa260fc50f0a4d30763fd8a009837084c3444c1984261a1260bc4950b612e1e1d48b86916f256c1ef882f905e22da60ac4950b5d304e39b866e98231c9c607c5f50fd1303627a877c98171cdc3384c0981b6301e1d18300980b17043e9481b927e206a41ac83500d909d613a83dc84f309e413a83e4893f1b8c36e849f08f5300e05e8b9898030cbc16b837705d92ffe19787b8906720cc02a4bfd97be278a5fdc82912862fba5fcc50f17ef02f42934bf597be28025a0c82912862cda40cc81916812fce210854297e3252c416852697df0e243eb4bed817a0bba48fc06d0e86211c47a891e97d7091c125859b0b320494094847908e62cfa3f7c3a90fdd232649e88c887370fdc257841887330e6c02d839897d308341204be78ea22f6e1088680922310ec5ed48318972104a3edc4390fb619fc2ae87510e9e03d404047db803a10e433f86850ea2085a2efcae9152e1a7451b45dd8bbe17722cac7db128220c4488892d0db616543cc4be5886219fa5f1c5650ab12f86357868097bf0cbc3db4bdd840a0c425edc74f0cfd2f6620e868897af07cc17f4bd5875e1faa5e8cbd113252f4e5e787d297a31e744c34bcf96ea25025e6c72d129d2f2e2fa8bc9875e1fb25e3cbad178b2db42a148df9276237a5a4cb490a85236e4a888da978710843374bc1866a1eda5dfc33b0f6d14b601380230a59212647b882780da209c4244bbd86fe0d7a5ddc3f5087d2ee639f87e8976f04fc1b947158e2a018243fc93b10fd2ed63eb8b25964a224a5d9cb2511ad2ec61068680975f0f0c1b64bad8bea1fb25d5c4330cfd2ea61068b7a974f2dd447c4ba5856a02025d1c8b3112325144484ba18c1e155a5cfc7370ce9225e44b89511161218649e8860973b1fb426887ea908301b4096884110c724fc43147338e661fa25cdc02700462e662878528972f0d0c1874b9586f21f5a5c9c799111e25444964b918c42123c2d8452d8b8214b25c7c94512852e362db882912861f5a5c5c20d06211dc63b887d297131c4c4474b878bde1fb25c2c5e90aad2e0e2af86190aad2e061a3831096ff12442d84b7d8ba216aa4a7c831129e1faa5bdc33f062120b641688d896f3236444ac903112923564a288d496ef10742ae4b7592a2253a5b9c6230ab92dc62db87d690fb24e443e4b6f86ba228e41888a285e3009401182f096db237c49d895496d7219c443c91d110d2da616b837f05d92d9e4a8890496cb0b544a78955106220ac44788b111360bbc1ef810106012d8e1f5849d08f61014464893d11752d5e2718b5696c31d8c271808096bf098c3794b5d8e8a1bca5adc94116b325444884b57857202025aac4b30b5d2d4e1fe8524913b2274485c92b12152d461e3862d0ff12d3e09f85aa969b036c1804b4b83f20bfa5a4c8db1062234a2eec5dd00c12d1e37686f3052212cc0304b45856a074241ac841103b015440e883496871c943384b41902e002a59fc00b00aa205c49e88328e27254444b47118e261c440304b3d891e2cee31385a696730ed43f54b3787121f5259ac4330aa92cce2148b3189160fea597c7e10b4d2cb61b485aa9657002c036881b127e2102594c84100d92c9e3e98b259056251a591c2070d092c860778558963f1a343da4b1d841a1a1258dc3250f6d2c6634687b2962f294c3468a56962b0ce45144b13864a0cbc5214b1195d62c3e572868d15d1) (ReplayFast.packedGroup 6 0x10f2679c6a70cfd33c60948b3e92770224042863a88932b5c55d85eb1595109e163893a8017101400588c087e30fc426285270a4a02dc22484a1084d33be16b88e696b322e45ac8beb0db9230e40f8864884f101445d88c31032194c213485790ae210a462c8e712a5132601b84c9084e002c4624ced949a17ac5254ceb954e2a942f58aa299d3145c2a34ce786720cbc5134ce599ca0c9c1998a4299cb289c18f8a2899c70b7417f4cb184aa1bba655cadf0b6e2b42647c62b0c5a005a605c4d709c211b2279c2630e35118627984ef1069117622e84610f2127664968b1b1265275615982b703a127461088688939b098c66786ec9393333c37549c780fe1374379894504c9270e357867e937b00fc01d855881f7066407d49b989c211124dac64f181526c656d85b7159926864d089ad87521fb24d4c7250db526960ca814093432f2452f497f92fe2ba24cec07b0c65266e03c80750c6526663c087870dd526560cc80f893231034233498d833203f2045c69b15d5012e045804a930b26145148323140d261619b8321141525fe37b8ae692f72b5c2db8aca92bf285406d8a6680af015c2eb895e92ef03cc187497398a629424b7cb250fa925ae01f803d0d11259e37589450e4124f60e6893c92c71a6c3da496194d60d2450c495f8b3e176c4a2806092bb0e8c19083dc92a312441fd49458dd60a14379493f83520cdc1f2493d850207a249dc2dd07460c840fc82ff1273225c1ee401f9322007a49bc97f127d24d64bd893c926725bc49d4931933224e2497c985126d24b64ca8934923b266c499490f92ee24c2481c96b125d23d64b1892c91db263448e48af9312243a285c9671205023e4b988f4807325844764029805200e2018c95f0061008601088ae805b00b42854081854e023a025c0290095011e0148046809300a40244017802e020200ac0150101004e0098080803f273400f493f937a007a49ec9b9003d24ee4d6801e9273275400f49379386007a49ac9d1003d24ce4ec801e926326d400f492f9352007a496c9a1003d24764e4801e921f271c00f4903934a007a47ac9b1003d23b64ce801e80ef01dc00f407580ea007a01fc03f003d00f601e801e807300e400f40318062007a457c95d003d01e603c801e807700ec00f4055915e0152005c8af001501b647a806c904723d44114839923a20e2412c91d1049208648e8820903f24e440f48e99272243a43bc93910ed215e49c8856909f24e44274883927e220a43ac93f10e920f649e883c910324f4440487b927a21ea429c93d10a5212e49d884a91cf251449748e3928a23a2452c9451149211e4a888469173254447340a79172029a454c8b91151217e45c885e82b7240c0ad488d920623b2445c90311c51e6649b879890d324d43cc484b92621e62423c92d0f312116499879885cf2234173483d91160b9a0adc86902b5029e42580a680db211c0364839908a01b202ac83d00a920de41b8054904b20e402a400b904a002a411c82300152086410800a903f207c0054b65863a2d923edc0170fb5323601f8c8e98cb005c6324817804a205a5cfc64f173d2eee01f8c8c96c70d446554b61863e1eda418c03f16c1038e01980e2835702140d540c38046030a0ecc02503b1038601980e0840300d410041ff806a07fa213c037084d101601384048a1b009c5b144f7811213da27cc08909f1030601180c08a170a04658408f811e338a284c03f177500be0178830888b00fc222443d807e10f2220c03f0881110e01f8442887f00fc21f4417805e105a025c03900950246048850885a7024428640d18122142a015c02b01a1034e01580d281ab00ac06a42cf811e0b3a0dac08f05a5023604681b4837302340dc40478072011a024c03900912d5e01f8b5681ef00ec07b40f9807603e207dc03b01f5086e01e821a842f00f410b40fd807603f2209c02f0825035e01580d685a3023c16841f1805a07c20dbc08d036d087601e821c843300f410c4419805e106220ac02f0829106e017841a83df00b40f741eb805a07aa0f6c02d03d907a601681e8996700ac6594c7d895e31f21cdc02f0735205e32886530016076440b893d10e5338e13f82d099c306a419683de99bf05bc2f38cdd80be0e7a66dc43b0d11336624786ea99af123c3ac86ea9257011423649179256245a66ac0450241224e49d8892922725144894cd3832a0db2668c5171545333e383870900c1333612d836a907f20fc0364ccb850a099a620c4211881171e2e383910fad0a8e15282a305fd0eee1dd8cc98bf61fb2663c0b907220bba662c15705dd20ee02a88f51075330e2ff85170a8533060b6864c997f1bdc3ea4cbd8b6e2a9244fc2d501b60c74181889f0a9532ee5c788dc997310742aa4cb7979e315a40dc81b001522fe49c88be996b09841b548cf86ea0daa45ec8cf127e22f2659c0ab02be0352658c1cd03dd32be0228116995b073c1b54cab808a160c08f4ca98b6e1f4a653c30303a607cc11d4ca5808a11ba0fdc1fb0ca619c2651c5ef19431cdc3f44c9f84c60daa64dc6230ff1248e64d866e920b248c4824c9d8a2e2a9264dc7930a9132663bb87d5192f2e3c492471b86e60dac0b08b468e2b1c5c38a47198e32017c38d48c3927a230a64ac20d06190f461098314879f0f4403d83ce99271a4c3d94c6f928e)) (q (ReplayFast.packedGroup 6 0x341e0fc8ce2998f194c0fa867094530fdc2578414933f014c5778a411a0e1e7458545fb8caa207a2e3c09501c5014e6c380531ab117166cd81aa839307246b4433191260bba0a4cb9d0fd607540c0829f16521c9c69740539b0e0b5c2fd837f00a6277c4d18da7145e170462989471282224c4518b75075235dc1af835d0fda2eb45ce87eb03020a7c2f48a311652218c6a781090632281c6a88a28810f2e3c44c408389ea28b2029c5fb06fe361c16b8da7075235dc04181490b82314c4a38941129a226c4518b75105e0d7c3f68bad173a1fac0c085e9133e014c043895d1b6905260418d77154a0cac0a485c70fda2eb42e285e91acd020e1bf82d7198e0cc46bb808302921fb24cfc033006a267c4dd83051aa226aa029c2d71282228c1ae829f06be251c4498da900da20e4594888910ce014c28a8d45025a07546a94cc78b8236dc592cb2518a5020e198808305ae331c6bb8979136e35ba6dbc33117d936d64ed89e51aa227ba041c9ed0b8202f40414c698e7e107c6348bb89b6714642a14da9804600941794d3598a6311431b4d1d8b6e314a230c08908c1042619681088bf7361c2fd879b147d17ee6c38da70bf62fae3ce8aec96d71074567c50f0a8521063598baa8bf70b5c40385fb10820ea41bb832b058e0f7445a88b31162224c4528b7505de31e41bd835f0fda1fac5ce814b03aa06042f787350e4e26fc4f88d1d1651210616b8aaf159e272c4c789fd1b5217bc28885b507520ddc4a988a511c62ba41ae8beb0b32091457d84710e161bc22fdc58d1b6617ec4aa895312b622944178dab11260b5c55789cb131e0ea41bb832b1a520f741778c7906be0d741bd82bf012e075469a8d4e8bf7163416b8841135a17ec1d4837706560b1c3f583dd0e6a1c9c45a88b3112622941bd82ef18f20d7c1ae8097029607545b548418b1a0b5c55789cb13fa287c1d4837706561fb45d687eb173a17a45608d510ae229c45c28891114a34944204db386620ea40848db18f3a2aa26d7c6eb0fca169a6d6c56d166936ae1d4817586ee05d26d4cb87159d369e3cf8d869b4b136c24a4d9d9b3a169a6c3cd870f9e20426d1c0bf183d361e6c58d869b430ddc6704d9f81c215326cec1950b5d366e41c88709b3308543444d97841e0c326cac15f015600aa6c9c8a51165364634a87b4998b0b5c6624d8f8d522eaa420c2d705de0d7c1ae80b703022102662c37d19893636255881c9a5f220c127485d99ca1eda084c2d71a5d020e0448085010618f4084885d11f9362e67387b69b1309143764d87961236163d18aea9b070e043ea827306b933e616e8cf89b030ea46bd40cb819605c26bfcbad0fda292c2f48d509afb12b40484d7b86f206a41ef4d799aa215c452182dd1709278e4f18013002e00544814cbd8b8232f26bbc5b70bde314c0becbcf0fd902760be809d025935d60c385f3165135ce3d48aee9ae3173441288ee9adb00542854d5b800a025c0ec82f29a3f005449645c785ae0dfc2e34b6196c225b22e3c5c7128e250444988a31a3d17164f689790b1a0b5c1bf8d6d0fda25544a9889311362e3c452830118a60d7c0be85c51ab535b64db89ed12f2163416b85f51ada35bc5518b8f142215c45c24cc78b8e2c946634d6f8bf217ec16b837f1ada251c4a0889311462dd4177835f06ba1fac05988409adb17e42fd82d706fe314c3ea85c516de207441d8b29123235b43f5895512a6224c4528d5b06bd35b639e87350e052dbe16b8b6e9a1317146844d6b8e6e2bd26b4c6d5049d359e5318a111aa22a8a6b2c4110cc1358e5588d618f522baa6afcc7906f635760ea8b3e8a37146c04e85469ab70b5c1bd82ef104a025c433812c9ab31e7456b405385ae251c4a088931096228c1af835d03921b64127805303ae04b46abc0b705e5355616b837f107220fc4338d5518a61f542e485cb10662dbe1bd827316de223a6aac2d7128e250444988a31a9e0d7a6a9c0bf05e535462b88d0c9a9f0b5c69282ef016e04b26a6c515016e149a6a5c90b10892f163038bc51771100641f8401165135263578baa880320cc200881a9a8f17d46954d458a26145440d490d907e2ca4421881f106624342004d43839e09925c2c89912a60c043f680d9170934be1bb8d2e9a83143c5634d3f874629da69ec0ef1a7715bc21985589a73084c21d8d209a6f0d7c42bc1230b55100628984010a490a8e18082a310ae038a69ac86510ce207c4438d339a62093a5b5c12d16d6093a698c5130caa212a697c0bd19c22e8c1774d2d84b21bb2695c50f0a8d34a61bb81a307bd349e287884a9a4b0b5c1be8d23817e0bba690c017002600f268fc2ef02960d7a68ec8631106093c1b08097025905264ad882f12a622944aa889305ae0ea41bb814890830a7c4204d1b89ba31f268cc7450cfd345e1fe8528921b170c2df881c90bf0ccc1bdc2d706f5041e083885f121911f6261847c9a2b144c28a88189a2730d450f4d119a16239c28fc51f103d343e19c87b48acb1594686c0ef0aad342e32a851d11cd342627886369a0f0ccc3db4d05858e0f72681c0ef061d0dee1bd81d705d934065b687e899ff16d42934cfd905e256a67dc2dd06420bfa0bac2c706560f720a4c2ef06be33841ef8149012e05d409680c3109e219267cc3b5060133de327873711ce254c3f44cf589c6) (ReplayFast.packedGroup 6 0x397e07a83149cbb181c5dc4e1384320adc7094e598a2e396272dc7370fd51e3e3c782429cb317fc2a341058352041272bc68b0f75395639186ec9ca71704703879717ed39461d988349c9f17fc3f64e4d8a2e17ac2a34deb8b823092008c48f0e921baa007c50f0a910036008800f001a1eac3ce8903125a0cbc6f54e4b8ca2194c40f4e498b4e13943754deb801e0044006879d1bd5391e3ae86270ff105ee0bc817b0fd93916185855c9c870aac1684e418f021fe271fc0ef0ad62e8271ec3c30ff138ee15a82189c730b1c1c48c989c6f2e3c459429785420a5a71ac1c5037a0bb214bc29707b938ce04a8b3e9c630ffc59f4e2f8b721f5a716c5110b72149a715c95517951f363e681169c530f141b54275870a09d4176468784161a1a053c0b7014d389e2e08c529c4b1f8c1cf4e238e8e2052710c0d918d9387e2e08bee9c3b1ac43404e1b84c20dca70cc87703b1385e267866e9c2b2fec4594e13855e1bb2708c2b907a9383e13083c506e538361c483af05aa0c644aa895b1126226c41782ed05fe08847044e0b8b7217fc0be8bee9c130e241ee4d5d85aa0c641d680df0601075e0eb8d5c9a470e1c6914e07871202f42e08e04912b02f444a8bf89c0b0bbc449894717dd380e26d855c9c03085c344473b8e7620fa6ffc4db0d1137f604b812a871f0e3c6c34dfb82460db26fcc5c90fa52e265c482ee88f70fac23d4d298a2234a26ddc13d1b7616c26fbc13d0b5536ee37483729a5302f46dd4cc9874e34a2251c3b91991056625084a31849053e0ac83df02a6053c60f415982b2055460f4df58ade155a6f9c3790fa937c62f58c349bdf09843764ded875e0bfa6f5c7b7125925be4b782ee92bb0b1c4ae4c298842310a611c50f017a308c61448d98a1e23626f4c1a91bcf0e2431e8c450fb937964a589011871378e42389409bc313742d74ddf83260f326eec1171bb7063c0db4dd98e1e1c340304dd780ba016c38f4dd5884610945954dd3826e16ba6e8c50f017a22542944dcf8a0e11b26e6c3f50889372e28b884a9b930dcc141839e9b8f0db41418372884f0de42134dc58536070c12649f587860daa497c9f5002a004c4974dc38b5616c40b784b100c137061a1830c830f00dc40e81869b770dfc2dc8b7985de2de42934d7f8c561d843fc4d79832203da0c3c4cf030e2ca26b3c30105420c0a6adc6bd1a2301142354b438c9e2d0a672c015002e00ea5b7c603177127f63a286809347180c3f449658bfe2aea2ddc3f508250bc6288859a8293267c0a4829f14760ea42dd88751782281c2bf82f08b7716ec43aca3d0f3a28da2ddcb6f1346277c1bf82d713fa16ec4a389411126228c5ba835d06be36a45ce8181165221d46738d108b7717a44d1896513be0dfc16b8c53070216ec2e485cb104a20ec40e886710f2359c44987b719ca0cd45038d0d146218243038b291b52254c452835f1ab604b26b3c8a712aa0d7c6d48b9d03022ca24fecb6f12ca277c1bf82d70fda25544a9889311be2e3c4528c5307020d741af85b90b92172c51988251076219c43c809d1a22339419a8a071a5627f26aac32d018534ce0df8271049d2dbe5b78a2e9a230bb40df827103b12dbe3d48a3693fb28c43078d0c92c707040ec42f1987628b214fc149133e258c688829f07520bc24a7c94f12810bc619582f0939705346b842f185e2263e3ce89f685e3263c6de82f1139622c46bc49cb98a6172c1c085c9107622241bf87d50dee16e416b88a316ea35541ae8da90006093a178c2d705e222444598d78931f35fc4a6429f9a220ea44fe898f1396359c195837f05ae2dbc4a389411126228c5ba8b6905de0dec1ae835f0fd62e740ea80b703020a7c421806d103e22246994b6f86fe314c3ea85c90b962dbc41d89190e060b5c6dd88931a620bbc05b8d5e9b77229c4aa8dba9acf1e7c5574d119ace34426dfc651109536f63cf8db09a230dfc16b86351396263c4fe83a90fda25544a98b8f114a314c3ea8d8306ba0d7c195814d095620ec48c883711260dfc16b8b6905de1c0c0ea80970daa207c6888d311ae116ee302860306fe0b5c62983810b2216ec2de835f103a22a4594895b1b5135561bf82d711462dd41af8da9173a06046aa4dbb86ba1b443f54d4f8a1e02dc6a74db9928222e42cc4d05915225320a4c99f1a0a05244048a3e905b20b44344bed85820f724e9c32d17d9052668282d7133e36e440489d314062c141d4837706560522424c45307ea1052305c8490c1536e6682899f1012359c5824db587f2136c21e4d678656359a682c963147e1e8c51b44f7919a13da0a4c1491a0936a61db87350fd51136201844c9b4f00dc01985489aa7193c47348d180aa23421bec2d706fa354a6bfc82f1af30ea46824d678752341467e87ec92c7203c1958d6712c636120a4c8b5116622c444988a516ea0dec63c835f02920d72682c3771a09359e3d18ae89a5f159c59a499f933e29745138a4f1ace34bc1d48db50bd217d45258da91b4e25345c7882f1b0228246bf8d790642290a6dac3a9149e36a43f64d81866e36026d4c953171e369e5ca85c10f3e29226cdc7cf10250e061c08d878e021f52080c8df11ae34ac0808c1e9adf292c1fe8c249ad31ecc52c4d67933e296c3cd8d2e9a9f03842a34d458d3e1eca697c99f14b2339c4cf87b714b1))) (q (q (ReplayFast.packedGroup 6 0x1e6c3ce879f0aaa155c7848f1d0f7a3c7c7918e7308de0fe426d87c101b2150479287a10fea3cbc03d80f501da06443b480470b56122437485b30bce0dcc02d82d114a21e74540879f0f42320c75c8c53128e226c44983890632329c61f4f2f9e5a1d7c159849500ba017c258839f0b560dac795c0ad02813c263cf8f25197a15543ce879b0f421f0479889471e5e3c247954f2f997a3cc44a6882f128e155c06c85550a82136c1fc84990926017402f84b3073e3ccc3fa86e90ebe2b5c1b58f2d01ea03b47978f37948628245228f3586460e8c6bd4f338ff21bb40cb82b11e593cc65f78a509e133c943ce897f11ae3c22797c893197a320c75c838918da0c641d182ef14f602f45064f2d80de004c6724f2785621bca784c06f0f3e32f42ab80d90f3a1e845288f271a1a03b40748a6b18da0e843fc8f090ebe3392795c06f0f423c94791879f197a1f4c4a388d71282155c06c879d15ca36f45288acb1e4e144468680ed01d229ac16a8c6d108e0e841d1864f1e122a045738e9319c93ca65558a5315b2394c50d4e8394ae3a0c5294f278f3a1e8456b8a511432394c6de4cbd997a2a9c2dc8ac89b2f01bc67289bd01ee1f1c6cb4f2380de155c3de879f0f3a1e6c3d08f1d1e3e16c42d38191015a058c66f85e7028212f4793846f085e10ac7918ce49e4f01bc792879d15ca2b5c5748dbd152e3a8457386eb072a3a4c2718017115d3c963ce879b15d93c8e01483c51e4309741b54f1f85a616c42d38163096e179a169c4d3095a0b4a78ec39b0b62169c0b184b90bcd352e6a58c429e3708241864105817a0cb40824f19836e06e40b2804502393c5e03782610e353c560b5839e9e2709143794f11885e15525c4cb8916993c3e0378015002e004c4984f0d85560902785c19716ad1f1e03783cb079201cc00a8017002626f467287c706213c2631587f90f7e138c2aa4f07808a0902782c2b700e13c0e07a85569d733ae42ab80f501da290c5348a630992282a75cca651546292c55c830f01d61324509407180de01c2703c06f0c5a323c00a801313ce00f401d831498e732f43e943f18f260fc214fc21f053d05263f3814880a70ba40294c2386463ae23b3c2d518451d9618e8c728bc71d9403f87668bc3178402e85e29a9f02f46a7429f8fce0a7a6eac0371ba90526174814880a71f9c02949298d2624a2694c2d71a51308e18e8c2289930cb470343ef87de13224e3c4e5138d304e3278c1298531a3c6144e8f8ea23a3a76ac7570d11072613981c89a870abc6a14e7389b63b52738c1cd1ce535e60568d789a4301bc00a8013002e23b25f2cbe517e930ae0568e7097eb01bc0098017002a25aa5d2ca3d041a2bd24fcc0c9015d01ce0378ba480e30054690406f80e601bc03889f91856278c3ce8bf49e0319546af4eff876a338a732ce650a9130fe18c8c3e9dfb17bc2db86369df71bf437d88349df30f0c1864ef781de0d041884ef586fe25ba779c0bd063a0bba778c37912b92fee5fd88dc8bf317e45dc4b23887a2c8a777c37f0fa93bb61d78e869dd738dc4ae4ee984c61bb2773c20506193b963cf88149dc71b142374ee185aa0c0a5f0c74d17c13b7e62587ea9dbb1ab433f4edb87661fb2729c32d1ca53b661a480f883d7072c0f54ed78bde2f2276ac3f9087d38ae46f8e2a92471084491477191a6235c5ba89470fd21dc43d94ed3871a3b462e587d69d9f172420185249d9b0ff42954ecb9c1a2f226e1c2c11b853b2638082c50eed3b1e34d87b29d8b073c1b94ec3864602f41c482d517123ae2760c0bd05e93afe2dc80bd1d7b2fbc5d98e2c9d770e2c1ee4eb9875e2d3275bc4910b4d2c763558b1c9d6b11c42d34eb390d606aa11ac315046a0c3a758cb8f17293abe09f83709d5b1704593c6f7164d3aae2dc87d29d53143c494482b8bea20aa753ce3707bd3a962e08c569d4704fc2d74ea1991217044928b8f18ad0b9e41082e69d3f2ca41c5881c9d3b048408f80a901f93a6e27c863a9b9b11b46e6846e9d3320bc1ee4e97862238ec1874e959b260d721cac2630de10e4e1c9839500c12d16372828f168a1c6a749c3c50ebe1fe21c1c7d30fae1bfc1c188329d23189409d85aa8a3f12f40b780608a3b147428f4e8f8d623a36105868082a3342431b863909da054441a49e793ce0054009801712653a2e3f58b9d02f60a645944e89885a00fa6f0c05512361c0a4eecde10b5523d64ee8015002e004c47a4e8785aa0c6417f4e85834e170c31c402b82d600aa741c72514a9370e16288349b670fa46d9400d801a370a672c00d19c937660068dd89a73003469c4d21801a34824e6c00d139913ce00684f280ef003403b499b801a266a4e4c00d1391015e006805680eb003403a403b801a00ea03cc00d00f100f6006803c937b00344de403f801a00fa4b5c00d12d51c5600687148e37003438d4ccf801a333a2eec00d0bb901860068060968f00345a34711801a1c4245dc8bb08093a060b7816306dd39fe2ff87e89cfb12cc24a4e7b8af2046273cc4af092539de0b081409ceb09b41494e73850209925b4c60907661fc23eec3890fb92c962a484cf0a8d26265928b68801b00344c44def8eb637ba738c19101f139be3588bb09cdb1084735c5170bd6150a734c6250aad399e21f855c9ccb036418a4e638c8a16aa730c2af06e5) (ReplayFast.packedGroup 6 0x23e03780150026005c0474f7d856209927bbc4db07f2124a7b9c5d50b553d5e00e848d04cd3d1e037848900c2175409885aa9e571ad43404f0781e60c524eac1df13a935a603d807f087a2f1e00d80f891a31d8c3fc47f183223caa3b8c6a50d011a8635486808d3f04dc1b843e985561e4219ec73714a90ca63618f06820701bc7a48a591ad229741d087b30f6e1a2c0818a4b067a293c1f4872305721a7c52b8b170d361a645288a27148e1ea43d184331492296c34287eb0b8208344a98a43171e0ca462b8a0914aa34ec3ac819701d2339234fc06f07d20ae40818a4b1e9229643d9868b0f6e1a7c5ab89e309ca24442aa8a530d26291c2b784c48d3f0c5c7a48a590336065c2ab855d067628242b78a470d26294c33e83111f0d0fa619e810314963d2452c87b30f6e0fa452986930d2a291c51384c5062e15bc022832514863434077819b1e32047a1f4cf4914b21ecc3458f7d0f6d0cf60818a4b1e9229643d9868b0f6e0fa419e8f7d14a50cf67a48a590f661edc0818a4b07d20cf452b868b0d261a545288a47144e141c2b38f770cba11bc02284c5867628221f4c06f067a295c7a48a5905723dcc1f48a530d26291c2b385551e16155a1f4c2b91ee60c5c7a48a590e9e278c0cb85570aba15ac33e8a0906220ca4521433d8d163d2452c876f0d322c5c5238bab0ace0ae47b98b3482073d2452c8d6914ba1ecc34587b7074227844b4869f0e460ae41f48a53098a293c6b78a5b0fd625544a988d7171e040c34d869914a2289c3d4877114921f4c60f8c250fae315c37a86ff0e0202c41fe815514aa20dc3308759117e077c4f18405032e064c1f380af1205040e7a48a591ad229741d0872314a613145278d6f14b61fac4a98b8f12aa237c46b89e112d2295c3a28a5514a21ea43b88a490fa6307c61287d70a1e1bf437d8155106e213c45f88e9067a112c2a480950206030219ec4050d42001c19e80c0898b13146b78a5a898b35a452e83a10e4617d43f889591202254c5c7895511be235c4f08969098a29243d48a508ee7066c0c985aa898b143c2e085430fa6149c29286370fae12a42258773098a13e413e815511a10fa634f87231e9229646b48a5d0f660e844f089690d1a1a4c52887a90f46292452d850f0fd625544a98b8f12260fa42e08771149d0fa65fe88d70fa6149c29287d7095209f40aa8833106e015444088bf1236101438186551a620fa41f586e30cea0d6c6e247718f46296c3d48a49057216cc2dc8a4d0ee23d5c2d3477183363d1a34fc06f1e9229646b48a5d0f6e1ecc1d087710d3e1bd45e38a5314a21ea43d187050e2a292452d8a550a1e396c39b864f12aa254c4258b8f12261f4c3ea86db0dba16cc2dc847106b629346e98a44978f1a2c7c54ba78a1e2f1a34fcf4914b235a452e87b30f6e1dc41d08f7709d21a7c52785f514a21ea43d18a4914b6170431b8ba717593e2e7a48a591efb3df45d88ce69f133e1c52c469f8d16141c52386930d3e294c5138bb11f0f0c945214f7780de3d2452c8d690f6e0c5c3d9868b0f220c94673833b14860b345048bb114a61a4c5288a470f460114408857f08de103c32f8061047e06cc185811e8ee30c5c3458d6914ba3d2452c8a57162e1a6c34c86810cfe3ddc5288a27148e081c03987a90f462ec42168903032e064c0c68a4914b6290c057850f065202c45048045023e15fc52785f50b821dc42934d698fee35a27c2c3791c5d3e0e58c8a569f0321ec4394f79864a2c7a7bac3cb0792278a6b4cd691adf1e8c5284d699ef20f2c1e489e31ade1d847ba8d689adf35bc7a48a591eff2c5c6b44f7d94863d241928a589ef70e2c16283dc9eef3d2452c868b0d3219fc2188a469adf1fd47a48a591ade0f2c7bb4d6f9ef635bc4f14f7b9e9229641e48f769adf296c6b48d6f1ef33d2452c8f779636290a6b7c68b100a293c7a48a59078629147ba8a530d261a545288a47144e1ea427f8a490b822e544a388d711be1edc5df8317141201147bb846d08d215bc6b74f77949e107421784db1496143c60f85430a9202c42f580d9195e29340db81690b4d3dd63458f4914b219fc5d88431144e1a7c5234dfd8b3a16640c08dfc9ad33d246b44f738c2e186c4f140f181e201d27b8c94711ae30927b7c197015d3db61a88cd49afb134c6be47c790061efc3e34f6b81ca01d27b4c34719293d9e09d83d100e93d960cc819b061d3d8e2b68e729ec3317c5e78df29ebf03c409d80ae9ebb15a42aa4f5b96ea317a7acc2150d013d5e26f85ab0326278a79cc56d1e713d563d08a509ea7066c340867f09c201ca7a8c7bd0cfd3d3e146836a9e9b18243f681830a993d2e0378491091204dc09f8061168a01da7a4c7a10f3a29427a3c61113c53d166f98f43979e26b248fcb7511721fb43f48599054a133448f4f41935a291279fc7bd0d013cf652282dd14853cee25884949e732cd43e34f338bd618da797c319180d3c8e2878f099bc61f4a75cc1970799365e2d885a702c6050261fc46507f211123e3c79f0f3a1e6c3d085550aae1ef47848f1d1e3e3c8c26d8e7307f211bc61f87f9032e01cc3e38f2d05620aac6cb80e9008a26f40e881f100be0a3c79984949b2f01bc2aa83f909b6155c3e087bd0f3e1e743cd87a11b2e011c6bc8019047616ac0f784b1194f016c2f34c3f80de)) (q (ReplayFast.packedGroup 6 0x2c0c80a8a58a0370b5c80d50b78aba15542b88d78a1632ac457e90b1161142d63b58bf4895f12bc1fb8412a13b155c84e8554a1672a2452c82d706bd42c654f8adf15ea3a8458150af96162bf454f8ac315ea396c2108c31182542b658086f7160d30be16b8c2ea1572ac45448afd15862bd452c82d70a1e231632788c51cb542a652e8bdf1615429e08c83090241429603f83cca10b29448449084a147005c457433d867a294a850ca77063e297284fc621002e004c4de509d81e6426e21a803ea1330fd421e5097815a03e284ac1ed0525424e4de899aa1231ad4700508f8026007a846c0172117004c4574b4383f22d0a844c32f063229ca843c68b0f7a412a842c7b515d5420e4cf8a7aa0d302ac8344ead95622c24561850f1d5942064bf87d4a0ff254c5c787d520fb0e245284b419682254a83dc60f102141e64bf8aeca0ef0ad483ac25d03a141ce1e283c7002941c67eb87b4a0df2a245e08a0ca0db0ae415886eca0d70f2c1e48014a0d3057c0a05067933e2a2a832cb751cb52ef616b8bbca0c7294c5258a551852291a830caf5147a2bf458482c70e4a1bdc64c505f823a047c0b280d4a0bb193c338503ba0762aa22d6c6270b59416e3cf9052a0b341545754d6b9ad62bf282bcae70e6e2b9282acce70f75414e345904aa0a31ecc584504f8f662bd2826c7b31615412e3d98aeaa0932c3456285f515c1411e81e8abaa08b2b642fa8abca08706d4149504195ce193c5724ead96062bf45588ead15bd40fe56185f515bd40f62fa8ad6a077170456b50399926291a81bc32f1b2140d625a8412a0670c5c18f831113cd40c609b816b06e140be25e86eaa05b018424489c8a0570e4c34f5029832e06441b95027832202b407e4d4b8c9e352a4eec9dd18fa16ba812cc250a4a144455b50238eae1fe2810c5550aae10ec0768f2c915b22b41de4cf18d561a02092c12519e1407e1cd84689fff0f2c30f87f8850706541b98cd30506099a703cc8f0c561fdc3f98e0719b7085418a8fff0aa62742647cc8f00323fcc66d83c907963f9a66dcff30ff219f47834c8f991e1fe480183d1200a1572647c3c907961fd466d8fe717ea01e4647901d86161a2280dc37f1dde4066682835ea02f16d45fb501586fe32fa809c5611e2140461048314a01f0f241e58016a01b0824189500b868a402a800cff30c5a4002647c017086a323a7dac7611f69402e1e5900981d60c4a70ec74d1c39401e24886eaa00b10e401f500381ea3d1a800cff30c56004a7ffce5f062a3c1c7a38ff70075397e1e58e5e9ffb0e241ef4ffb9e0a1a127fcc6ab0d093fde21c86889feb11c42cc4ff381e615727f8cf2d06213fbe43b88369fdb18b407a867d0ab93e1e2488f869d333a644a64feb867e32527f4c2c719313f9e21c843b002600fa66dc213002a1d8466d4fe5802e004c00a893688ff11fc27384b507f53f8e5ca835f0b66215a5c6c3791af62e344594fe1848208fc14382d09fbf0cfc78d4fdd971e32a27edc681042a2f927ecc2cf19193e0610a83c906193d1e3b087631e593a2e02585850239323e647855c8c97012c08e81170c961612719c11d022e057432581b684e318547a342018e960b2c3c841bd837a0a6c13882008e771cf439d444d82b211326c6c5c11b1a1f5c3db85f507ae0f6c62c8bac9b1b17042fa894112962dd448087b7175a0f6431c466d8b721672176c5ab0b4e04dc244806084430e2414b83dd05da09d4110820184023e040ec4277875e19b43288e3282a70e2445a894712aa38241ef8b3717de09dc74581531b192e8e1ee8ba305d933361a48347008d0e5e1cb8ccc9faf0cec1928a0a9c670e2418c82d50fd625544a9895b1126226c5c7882f05fe0c045f78b3704ea0bbc71a8157095638ca7eac3c911a133d63408cf50d093d6e7ad894084bf097c00a4fd38d121a04354843c9fa30e8c7434fcf8d522f927e6c3af14c93f2e10983d49f930f0c77c87f9062a0d144ca4fc786d23df27e2ca370d2a2b925a2cadf0b6a2b42037c06f1689147e037851e801b01bc0064ce580de33926ecc06f1bb134e60378d38939b01bc4e644f380de13ca4e4c06f139100560378014802701bc009401780de005a647c06f191d1c560378714977701bc5dd471b80de1c6a667c06f199d1f6e03787da8bbb01bc2ee483180de20c2023c06f008d0126037804896af01bc5ab406180de01825a3c06f168d3f0e7e08aed0f362baa7e0c7a30f3a2c227dfcf491f7b29647ddc7ab15d53ee6037836b06da096c09b80609f6f1abc3a78fb588621a0a7d9c06f00e2004c00b8015007e1a0a7d8c74d17c219fc218807280b30d1402c4faf80de176c2eb80609f5b0a340f74fab970618642af80f301ea1fe42aa84e31e5a3e34159837302c2050a7d4c3451a05347e03780171a3d320603786270c5232027d3c06f1f4e18b431580129f4f01bc316862b002a323c4964fa5875e2c1a1c9c06f07253e8e0b7839c9f4301bc359846908ca160c023471180de1c443764f9f8aaa15742b780f69adb01bc00b8d6c9e1701bc18886851e161a027cec76f0f622c5e3db832f0f662c5c3d58b109f37186440a4f9989be3e5e2d88b730b4e3e560b187f09f2729b45398f91963229c27c7c0a901ed3e361e2836b05661fe2669c19b19a53e2e15b82169f0f1bc437582b304c9) (q (ReplayFast.packedGroup 6 0x3b42c551dfa0da3aa28d4ccdf06dd3d3e7a781e8a0f739cc2ae4f739d52399c09e8dbb1ee6371c8164ea98e963c5a733c0171e5a399a021c8cf20f6010c2f486b90d161ea4754507ba0f6010e3d48042a09b122c03c4efb8916005a653c05f194d010e0218810820f0db41b882b104cd010e35c86bb00861eac34588cf020e264c4e789ff15ea2ac454f8b0915fa29648578ac30a1e0ecc1d891a90842251c5e28ed31df62cda467c68b2099041e345905480871eac46785ab027a1ae48af8e73169e1aec345855d0aaa03642b5835701ee196c02181f3061a0da41df81d11e5a122c01d4043a0aa2bd45588a3d153e3efc5858afd14420cac4da8043017a041a8edcaf7147e2c2481b8a5a9a1f0a341cf48cf8d761a2c687868b0d761ae42d988cf0f56471c8d489470f6647265f78fbea353476c82a8af508422a7a467c7ab0d161aec35c85d30baa01842d991d9083a39cc8ed894712aa1f5c8e488cf074246a2467d1dd083a476c4a388cf0fad47762d8813f04ae094c01f843523a9476e5fe905523ae2c2a8ecc6450aa946a68d48bef14b946a68d487eaa3af2bd46098afca3ab005c09e85b098cb15542b58c64a3a70e2452c51b1a36208628e8c3a91a7d451602591449ee32ac45448f711585473e55384f5151d473632290e2a39728bc0fc8a62a3932fbc52a51c79586339c3da8ac2a3630abc8d851c58b42371c7d751c384ae0dca8e0c6110c2a005a8dfca690b82298a8dec05d134a16ba8ddc99f150146e61ab830ea36f099c8dac2af05661a228d9d1190d9143c634590f0a3630aa414951af84a60daa610c7ed234630847d251ad979229aa8d5c209057546a619e873707122bda8d3c50f17e546961928b14a3472f2453751319b3a39248988016a34318a409f8e0f2175467e10182baa33b43bc3f447678ece2b0a8cdc137073d466601d803d062e0c7c1898932a32f04f41b9450ba2ce142a8cac4e109ca1a228c9d075042200524a1c6f7128632fa8c8c07700f201d485a45fb8bf6210a7d2cfa514e1463e1d78a6ca31b0e2465f518b84c60dca687cb091a1e28fa8c4c015041e41d28c3c7a7102946161d78a72a30704f430a85a896cf2d9c65f51818e4a3fa283ad075002945fe3a3902ca2fb0e5403c917b8dd644c43b6499d80fe26728bcc14914a145de10a830ca2eb38345ea5173a206277463e807d20d131368988e49189945c61bf8db6810f021c5ca516f95b22aaa89ed13d158945b658285c115b92b6656c8af696db2b7c54f8b0b158640fc5d68b6d17e53d0e7a18b94a2d72a247adcf5b172945a63968c5ea2cf0ccc3da4c8783f2321a8b2c7d706f22fbc522516386f20e245224f719ee22e528b0c0eb1e59457e30785a6a09f0c3408583149d53413c3d98afd153e2ac456187370c9e3aa28aec0711e5a0c4a830d0611605456e543814914ad4566056803aa2af267c53f5061a0c22a241bc8b08a2ab0ce43db4d3f9a7e2a328a9ca8b14fe170453d503fa07e2c2a6a0cd411569437662f90dd14fd39262478e48a2a3097c0e8514f865e297288fc07d223e18942d5514d891e18442d350cd8dda3c14866876ca2970d740bf812c9abf19446af514986c20d7c14e824ea28f004c09a912aa28b0d4c08b5143841e0c528a0c2dd1859099602d813500ee099289fc93b13e5109e5448a3d15ea2c0c2138a72a27b2ae42e08aa2a0df41bc522513b874629c289cc3a314c544de1638a36a26b0b74539513397ea27444b541fd83fa03746ea4c5b8a1e0b7462d40a9815200ea3b3c76714412b662e08ad8a2631bac15986f0a25f0c7c19a8a0aa25b2a0459c8a6aa2574474030512784aa449c03b51298ebe32c2893c20303a14496885807698072b145598a5b1806288a891c1db03a144860db8e7aa23f01ec3b69106a23b1d7c12a86eca23704ec03a4ce599ca425e104830d062a0d1484b51198ec6082c34451178ff2444c2d351158c1e1552889c4df18f944463098814a21f0ebc52f510d86fe0d82885c25f0dd9441e098813b220e0182884c6151021440e2d391030b5d441e69680749e7b320c79e50f5957e2b6c87a8baca20b0c3c186803b041e3cb2881c19520d1440619387baa1ff085418a4ce5802633940388314a1fb0c948448a42a1f7157c5d050f987522a02514c3a91505105651484150972169a87bc3a9151543d61d48a84a1e7004c0a050c7961228fc53a8327218d43c629087b31ac53cde79b8a4ea1df43bc396872715e143be579873715f543b630884e6a19312e486450eb94d60c7c52850e9928e3cc2873c25b0de1430e0cd90c2a1cb005484f4c6d81b631b2871c6230aa94386836825b0dda1bc4247876ca1bf2e3c5f790d2938f007486089c70336005a86ecc0f14f9436e5448c5314b1430600d8491218143665478aa7186a2aba86bc5d500c14356559850f1589434e52b8c5714a943464a08b750f661fac58550cf95fa2c2456f8a9f15ea2c0c80a8c971911418e8318a5695ff2bfc5508ac515ee30a458250cd83a201da865c197032602bc03a4d0586fe314c682835ca19314dc20c50c795ee2c246c88a3ea18b2e545404d0791361ed45448a3d15ea341c53950c380fa064c63e85b0a18316c40b181930281421e32c9086a17f30c472d50bd8f6624b285dc01309ba3a8a85cce35044140565448afd1612) (ReplayFast.packedGroup 6 0x374e6408755078a374c8e291a09b6f123c9098db7167947de24791f6a427333c0084c87990e29ca6c4c379171e22946f9835d0dea3622908c3c923c9428e00a90a2a41b483454b520f80361252906cae51552469c55d4c17a1e6005c60b520b9be62a02903c623032e064c90385b0a41340ec8625207a06e41ea898c3c509e601da53cc4912261196e550865b14f14816562913d172a29f2901c0e900753f1e3fb8fc70b6148060bb81aa916f22dc72d51ff84b63aba8fec13f00f12f5662f8bd514bd47ee1978a52a3f30ea41bb82d71ca947de4a28fe891e325dc77388ae8b9f015447885cea3eb38444b351f386c20e9c096469f8d3e04dc8f8c2b106d947be16b8846a00f02c460f4cb18a1e298a497c017125d18f6667874b1961022653f82d7149d021604480850c79374e2799007125a1c2466784911f5e374a8f6c5d10c1e157c8af8e730aa947ae1978a46a3c301e424a51db8022476c00a4f87803a3e1a8edc74b2215475e0ed82590525471e2488944a30b2e545414a79972a29e27b7cb6d1ede004a8b4c4910022477c8ea5145826e16c2815d02b00c1447e3d38a588087313c0218aeaa20b04f46e38766a00f13cc803892c92470ec449151018e7e109433750cf87820efc8f24fe99f5e0bb2768c7070912141420685d7097d35b60098d6c872f0e5c2ee4ebb84b60182728c5d3097d39262ee82ec9b530ec43f542c385863aea626c3911da1248e7698e50919f03cc215803e90af0ce419d8a0680871e8c021431b8c2a16aa127c8571779010e02188ce83f7172c2e4883280871eac62790cf0d7a2a7c0fd8af506362c0c396804315122c243458a591b52313456184211fd225544a988df17fa2e3c4528bc30ce6194c0f9824f07420c4c06c89229b530dfc16b89ff139e264c18b834514420ea40a9889305de02f46834c4d83f6313c52c8da900862a24584831b210e3fa44a98b8f1dde436c37a85b323c231347248489223e479483689772209433e627831b00862a240a48fbe9fd3313c18d804315122bd48b48b029b53313c18d80430d1616347f486bd0f562a7c57e8af516061cb454489ff139e40548678947128218d45fe8b7523ae30a48ce87eb1b52107c1dc860a9fd30c6c6278b0900862a2451e8b0315fa1bdc57a872d0d161db61bc8fe883f7313c57a831b16061cb40218a890d1629cc1da8b3912aa254c5fe8b8f114a07ec3d5824f95122c2458189ff1326405452c90db07021b2c7778bbd20c612ac37a814d048a1bb4378883b091e22243b68295049d42be073803aa0cb194433750378aba11642ab4db782c616c218dc31b0f561aec585868b20c90c6e3d5831a9abf04d42d5431b808640dc38286b90d761a2c6278b09153e2a244cf8a5915120b5c1bf8a3d15ea0ea472a8893063636dc561832b0842231c44988d705ae0dfc4ff89cf13260bbc3d48ab11a4a143c22680b71abe212a6dbce3f144236dc683c7a915610c6e51e8a730636341a72ac8a712aa0d743f582451ca9418e1bf82d706b940de3d5868b00861aec35c910120c640dc3d98af515fa296454483a9133e0dfc8578e5b0c1e254c2d588a5024642ca81bd03722032c2c832ca4122ce297281bd03720c72c2451f916714b540de2d9905515ea2bf486d8a8912820ea48324d638fda1fa47d2872d231d347e87787ea95ff25544a98bfd171e2bfc596cb3720c5010e407878700852a568c28b0a8ecf3ebc2d5465b952a2a82325c4951d45086e35c86bb00861a2c8ed87a90cb61eac32583c507860f1c10d90bb206e347c3138b2d03a1192e843868b1c82189c314864b0ece005483a825d195a466c1b947678c4e188c221910106ea184c31186270bd20e7c02e813702d6059c1b985af04ce1254157801b0ece0c5406c91c70f662c2456f8a591ac617045fd8d2a8ecf17a44c691450ecd44061b5836d04ce04fc819c5a507f601da325c6230c4e110c31485e91b8e04fc65985a507f640cc12b918906d60d4c4c6864b06ea1d9e3d98a5914e61d9c6b14a95951e170454a5033920600ec4968077007a40cc3db50bba1762d3a68fd04d13ce347c8808d6ca09b413459d50379a42347c6b6903713c5476e35d80430d1616cc3d487ab23d6435c66f91ed07420f0c08191db21121ed457a8a3d14e62fbc0fc894711363a1a8f6c36d0b4239028f5c805194d010e3d18042a3d311c43714c3787820efc00a489d83f230dc16a889d1bd9479e1b982bb027a00528f0c49107f61bac271917aa2130e5413181d1091e1bb415b876c97a72f4c3f550d19d6a1b6a7b9c5ab0b4e04dc24280609d6b16cc75a4b6d827e2d3c6e3836d0b623ebc86b816f0962179a599c1371a1d00366e3800c8087010c407400d801a0db2285cb3300f1010e02191df00221ae45b6850b15ea2a7c8f286150c4a2b7c5618b090bd21ea46698ab106ea32ee2e0850f0fae32ec5f9450b96da010c35d868b0f56442400891df002e0054009850b13c52db602186b90d16313c3d58b0915ea29647b98ac30f522ac4287801123be479409e85b1091216ac2d990d1001a09c47dc83a116d9434600891df23ca04f412d8dc70dda0e8439190d117dd3dce00891df23ca04f42d88e730f52478463f8f72a3cb004c68f51e3a1ae0bb265ad06d1969435e2e990d6a3c300448ef8e67027a16c473985550aba))))) (q (q (q (ReplayFast.packedGroup 6 0xd346a58f39084e15c45548ad7150229449238a18869f2b5c5728d4b03c22aa42e09165128e253446b88df105e49043c9879514a2261c4e28ae913ee2a0455d84c9143235341a78a370656231a1a7cae90b1a0d3c226868f152d4906554924115020b5c7a452418b8245944a3884b244b143c55d4d4b90020d32671c013002e365c56e805d096205042d5434f8b06011478e8f1f08dd0d361a68d4b2482490c1a1834f244a16ac2b68d790aad0d366a592411f2a0d3456b4c5b9096054a1a6caed069a492c2e091bb068e0d4462d434d862e0d0c1a6834f18b6454c2e08ce2a49b0cb405e83318662054a6a5cd4b15ad492618c8b84a48b491452e4d4b9a961e84920924d0aae16ac2138cb30fe20574924524d8ae204227cad16f1f29352e6a58aec99df26b467789529a971e849208d4b24972bbc53d8aa314920b5c1bc83a9175a254c69bc8a51a6d352e2e08d4aa48349043d087bf0f82109c2ab86e90962179c0b6816924932a044cf8cd5021149062d98d4b9a962a0262dca812482316c577524785ae1322922c4c91449490e540899f06a20422920d24114f536065d98e529a972bbc6a58aec99c72acc55a9139145e284467188971b01316e6a58a75158a412462d8a22a4832acc55a8aa30bea3d0a7caca8315ee3e5457c523b8d2e28da664c01b15ba16c2084ca8114a22bbc5548ad714320ea4084482d905a14925b3cb67185124e649c8e8691b33cb4009905e918f05d466483a51ae911364c389c515d227dc5548a81152e294456b8abb20764314287842105ae23644a385f711ae231c46f884b183e11342a48651247d48962d585a71ce642da90fcae90e5a2bba903c649023547b65458ab3161a2b845118a5b21ee04223c0c781144545c625e8720a1eb01d403c8077182d437687787251601418600a908ea0af1cb47b050458912410e2e985a6996f004c8514c1195d22b9c56b903b157632dc6084f95a08a3d0a7b8c2d722e13ac60e5803c9a97411c7a14c418f42267a213c4270aad07863de81e08e6f43d439b90dc884f155473986e8867b0cf452e435ba0ae2bba119c5d30902169a0f0c68b0436313c82981e116062a2457e8233084e1af454f835b188247b47584c4196062bf458486f715ea1c9432790b1151237cc4a489170db611c4493d15f0dd2487a1adcb090dee2bd4392864f15863104210890717fa2e3c48989270db61b74644847115be0d6c663c5d10b4d0d6e5848ab10a1e32fc1ad8d4a8dd3169c7ca85b0884f313c10d81e104661a2c83042338f46414a0f0d0530f46414c627821b0086481c3ae875f23ca109c75b85ab0b4e04ec09884890dca1ba4496806103c21eac1cc82332085109e021821b189e414c58492070eba1d7c8f287a915621c8c544837916062bd44ff89cf13261a2c2d987d7128e25244a0889317fa23e476484271586143c7b88a3d0f561db46638a590dfe0cac16b8d2505de211c41b80b70ca2207a213cc4f1612414c10d8043102a47343228ba101ea064421385b10d7a39ca903cc4f16122a2410d8043240e3adc59e85ab0b4e4844091848914e6406437a923aa40f414c91287a9189e2c2410d8b0315ea481c7b85225989e2c2410d8043084e205491292109ee32ac4561850f0b662a241bc87d7128e237c46b89ff139e264c2c686bd153e3dc421083ff080615242a18c1f030a3efc91fc0950a1e0de43eb894711ae250416b8bf9017e211c329881f1036219441b8855025a1c0480c80e0a40f010c903881521ae1c3c90d911d23c948f61d18108a477441c8a391e4a473484489a884aa46f40645394f238b823c8a80cc2dd06f237cc1d19018a42320547ff92110ff1349e6938ac295bb137c24a410595ba2abc52b8105143d48d61928a6ea14b01f4852523387921fe2903d207193508ce098813b00c208cc03a523194c6290c5fb8a0aa45f0d0407c522d89c6137c1fd8078a45701f403d8768a453077c0e852278ad603da912c75d091e488e90d90d70b4d487e3228ba099b31d7466c4271a1ae09c42d34f9989c63e62633c0ad18ce16c425885aaa43b11c44d44d758ca2194c40d8dd51aea150a871c42f21c5451e885914700ed26a632789a8a437123c4a250d1a1a21f4a90ac48f12cd475e0c68197023d40be244902ea2d31da43fc423383b6074411991d6a1e3064c3fc4eb184362052749d0690a7d280625e85a68f032acc5628bf914b5086e02190530d72313c57a8a9f1d621ff458487810bd2188c3098c810f522b0c56f92151562469c2e0821b140223723c0d0531d62313c02187fd0f0e1e04878921b1d2645a437691e504c64612878c78700861ff4008921a9d63010c3fe9053189e2bd402190f116121ae4311861315be2b0c2f48a89153e1ea455891a70b823ac446e50f180861ff48788c4f16122ac454490530d7628f4021880515be17045ca89471136321c90f921c990f321c57a521f989e414c3c3801115fa1304878804316122a24558880515be1aec51e89ff139e264c72083a1243e48863d58a58a43f17045ca894d105e250445189471126235c83182d71a9a0cac6918cc904ea09241258400a43b487472083cb23c948761e48e40a4371e1c10d5185878e2db403a4ad995562b648c252198312057487951cb896216c2671ca7b2396338c53152178f56296a90ac78723bd) (ReplayFast.packedGroup 6 0x2acc1bb8f4307523d144d684ab12a62e3c452844c880302243358400911f1e6c409466b9b6217a4132866b0d8b1e7455d466b9e4a3564306c79305d217048b28c711a6a251c01388d711be0fc42a144c78026005c26345478b0601143628c0b0c6606640c78b628803100479245298a460bba28dc32d1415131e00a893488071c14836440184ca36c43ce922518f62b5a132c79d1501061628c84231859060633088d716a502261278d85011102764a98c5e8113093c2948b09049e2bd43278afd0ca6194454480890c6a2b0c558850f139e27fc4c9858d04ca2c0c04e80bf0b962fc4769409d8ca61944327850f03021c041628381128e25244a088df11f2228c20085490a86061482b809c830b13442638778813b061430688f311ee218c413809d074a30ba200c6650cd63b220c0c37705ae06042e487370802223c1d48bcc83030ddc16b850f17de251c4a088d711be228c6a6881f10ca22148a4809d025a06042a3440186ee0b5c2878737104a20cc447889310ce220440c88a311b6251c8a4809d0a362c942014265849e2bac544808915862ac42878af5139e27fc4c98705100a2c2c5e291f911ae224c1328401017e172c293440186ee0b5c39b85c91eb635347a187410c121002132c705049e2a24044880516160ea416b826f21ae3e1c69b90450b5609c4391806123b6099437648458afe141c4954737906620dc40c8877016e0bbc179832b03b114a61278ab115122c2416b8ac30a1e239c46e884512161e6445488471282212c1bb80890c6a2bd44e789ff13260ba42c687d5172a3b4c37a84ab0e6e1dbc8c6838f202a20744128833106e21544338881117e47e42948403084a13445928675013a44340e191488a530b5c28788e711ba2fcc294440386ee1f545ca84ab05ae100c0c083a7874e30ba294c2d70a1e239c46e87991152211c4698c2d1a56108c04e8405185e14a41d383a31a9d1cde1278a8906ee2ac4561850f05ae211c4a087d50dea212c04482e90e6e2c2c1d48e5521551cde4028b028807183447988f7103a209c1d28d828113093c57a8d470c9e2bf456f8a89139e27fc4c98ac315620ba42c680890e6e2a7c7e187e70f9e170487e84031605170e05f85c30a4d351e1278adf15862ac42878a8918f6093c6a38b089aeb1e4c6ba5121871249321c1c381070543760229120863b0b5418e509f8c4a427a66dc3c919b5425e31a80528507066c1414b438d222d0a336c5110cd9029e16d80a692771dbc86e415192760542610c7e718413dbe09f8f6e84ef00d413b43f1806e0fc249cc3191271341616b8d04978b10945e2489d86562272632c43918c93d2e03d909699b71d8c66d428380f60a0a373c6e71e9501be131806e853f0ba414f4db78c4e36da8b9c53922e53cce2da8f329f2f188c7cb4fab87863eaa7d8c6af1f613bd616b8ef49e5f0b5479740a78a2a029a31ec05b0c7944c63af9130a1bb198c86e51a1a3422d3a132c13704c9443616b910ca3a3157c88a50c1a1823ada80bc511202d34e610a8d389eaf0d648e84e7980fe3d5a23dc49d08f50fde1fb8e788a3f0a4428f4c7b85ae17046f18c5289df13bc31b40898112351c63d52519dce08141e48fe0a47f17dc837c1a30c713e5639882970ce135be3978b289a8f093c6c24c7b849e2052044c24f24c6093c04487fd0b1a1cdc461cbdf1add1cde4c989cf15ea2ac456f8ac314b22c2c81f850f05ae0ddc1d489ad12aa254c4ac88df109622944808d470ca2194c8598e85013a146c4614089849e022463d90fc8113093c931925120de49747ca92570e6e254c5c792050a1e4964044923ea4b30ea492c90ab1b1a296a87ec24f24ae43f493052658e0a004287ed26514b229743a387b714a243f438280111eea1fe2932cbdf03c22b0c5848b0b0a1e17043a38c7107fa2bac38286610dda39c415887f8a153025c8a4506fa0de093c854925d24c72a245ef8a44a4bb093c92b925d24c32b7c5ef8a4ea4bf378c8b2525d83c249645298a5914b6295452585c10c9e143c8b28c71128e0ff446b88df1096307c3db8f3d01620c5c673804524b60f2c7ba84ff1c6711a420e84db0a92036408b8e33036e05a42d4525b8ff20c3c3aa875322c149665ef82d715ea2b0c5848afd0a1e490471352579562494e5ef8a48a0df093c8379251a4ae494456f8a4f1782285a928d25324a22efc52c5257956249565248bc11421494616b9250a4a728845ef8a08a4a313245e08b08849f1e6c1274f638aae3d8c2ae524f954628446048a62919f15b42ab88cf0aa9492e6d088970ec9093e3ce824ea48f06a445b4a25944a2ad25c4cb890d2e1a3c51d4b89953a1a445164a2594ba2c345468ae3248e28922e7c4a70b9d0c7605e831d17113db62c18f6c9a6f0de462f8f5b12a616cc69b4d4b8752352a921c31906462822761ca5f1d86283291fcae30e6e2b6c6a9895288071084287916518e2251c20183ff11ae237c60f91a70a92061491f52418c9e378a638cc7122c93ce685287f8918f05a40ce434da272298c5088323154e2a8c5318a111af6225c604424f95da2b9454088c7069a200c577921f21f21fac7ad89530b6622941278f489a970de416b924c98130b741918c08939710742748464918f20341a6444d9b06272c1af434d869a3c921a7c94d105e3cd21a6c7a1069e)) (q (ReplayFast.packedGroup 6 0x188431288d91d520b2c03983288aa315b41a385511b62369c7888bc981ea3cb2100cc051792254c4ac8b8f12020802602c5c11486360450548f591ea22a25eecde514ed23d63d08bdc8403170460286370c721bd427481a9040223d25eecbdd0f3a223c40380110f623e1c6a785711e922aa474bd0411f8629ac294c2d507120ebc18c8b85171e224447385290fad02864a08b75128e226c4c389c513ee02845354d4f9306353c5558a6d1436294c7a28af69a9f260c7e38aad1422298c5598a491d2e0e246a74fc79306316c5764f87900e00443d88f49133a17a431086251f0e3d8e5318ab31ec6131a7c3cfc31cce29a44978f63875e477c0bec6f502f9399e2e08bef12822dd45e487ed13ce0e84754499d8d3e267210ec1ef043936066c08bee98b729ac50c8f4514a12f763ce8aa90022223c40387a117ba1e7462d8ad69b6315441a38b810aba3d8c18782050b620f04039813f213515461a38da70aa236c24cec99d1316399a7b7c5c11e6115461a38da70aa1316e57685c114323cc44a388d71ca629425eec34717ba316a6f2cde514b935e679d918f0fd92d965088ab314920e245b24d4783a608f24e0c5550aae351c2178d7893072a9c4c189c113e62b845348a17149e0ebc16a91209e8b0b542644f3b9942468a74bca110646298a72ac0711fc12e265c48af314721a7454c4d799af237b62d88f3b0b55379616a92449913155c7888c671911154631086250aa201c45c04db18c4218948724da7877e3c6a609d0bf182524265728ae71212304a6bac3190642289a6a8c1e50cc1353e1d792469a8f15542ab83f91af216c269bc3bf078232da0f8c28d03e133be2aa8e730b4d32262ab8f11131603da63ac2ad048131c61df83c100e20c4262ec291073d24ee148893a97bb03bc5ee4c5b8ae2354468183bf213d2fc66a880ef0692340c3108c371d2d2f36039831096ab00ec01e831080231e840084b4995ca28dc5768ae70d224602583c3c31dcd24164828af89603143c5a440e5818e0394057493b8e4245c45aa471d80ba016c38e41078726018409b8106920b2c345838b0114ee2904856893b0d222d0c4828c26979701c47968c7513cd037606e854896a73f1c3794b259b8e099a563c42320c92a3609b83728a2b0b5418c8515125500463ce879b00210b061608776802300445284973878e25ca541ca8312e632dc0fec1fd027e383a4b9c13d231625ca541c3c520e60f1c846497380f618a48c283bb892247520fec75f04c244c424886f280231ec47e180111026004455481fd150625fc260858d166e2b9455d8ad720762ba457389490a1e2c9c47c891715d22b9c4bf8c890a1a26a20fecaa90f6223cc55d8ad72076143c5f789471296235c46f89011ca6149c6a6923f016207f4535896107860c3c77c80d907760adc69585e91c7907f646f8ad713ee27144c38ae505aa212c329904112e62a342f481fd075635d2546c98b1ede428a541cb3d19b228a6653917092e70f143af8f1687773cb4314898a8547334c6e38f15015d07f618c889b11be3574743830103fa150a050c2d5075e0c6449583bb06021fac5ce80a1054524ae16a83af0632316a008c79b1e922004495897315de13742f487b111e628a49098011026e1bd42d78cdf06da0e847e1817d82fa2cda495c80112e61ec4479899d15de3f0c572892b1e9126762479145242525ce400879b0f6223cc5418633133a334c0ca81990336337c1b98dc70b5e0e7c02e816b015e25ca541c79b10023d243d888f313162bbc65b869f14533f0c572892ba08e40ec573892b194127ee16a8a6a8d3f477c3848ccf05da337c34f4167836e059c34f498b80f604f42d585b10962337c65385e706e205b47b7897392e6125400e826692e71244131807492e32a8c5538ab314c62ad45e5892b979e2fba479c0891f7d0876121823f055208723c9c59f0bba1f9489441598ca619443c983790b821f5c4a3894b11ae237c4808deb1736307c8d38da71a5618dc04a81590015234e2e0850f172a251c4a588d711be212c4808b9b1bd6307c6d38db305ca0b8c7428639103206a442680c0889b37945ca408988020224226861315122ac4561850f15ea17a446986510ca623cc47bc7cf1f8523ce58583a906ee0b5c4e789ff13262c247a28f43135a12ac2e5895512a6224c5c788a51b061cda469ccef16151136200844d15d62ac456180890bd21e8c306cadf15121834584444d88022b7c5588ac30a1e2a2463d8fc10899144e1a2900c889b2bac200c0890bd2100430985130f2a113454186510ca620245458a8d14f627a44b889af101a2a1c39687e912aa254c4498b8f07122cdc7698bef071e12ac39b48bf8f262aec5748c5d152d113640487950c26184430a86350bd2163422688bf131627ec6908af915ee0a545148f431e8a1fb42e485cb12a62e3c4528d8320c620ec44481c8917f16342f486350c26113445489ad12aa254c4498b8f114a1e7432986510f2a0ba457690f913ee27144c3897306fe31346c185c90e6d145613b8dec8a27099420088090112100430985e905ae18d42c6844d117e27bc563897d13762b147a183a906ee17242e589ad12aa254c449884b171e229428a85130a46360c1ae82f3106e06fc40f48bf8a1e33bc454c79d15dd19ae4e98a18889b0b5c4f68979156a) (ReplayFast.packedGroup 6 0x2841a38031086a23c2010c011101a0082018c06f1e5a2472010c79d1e921e6c00880210bd200c483c8aed15de2d048ce406f868e369a018c79d0c2a1e6c3088cb70f4200c4130806f17e224dc708829080df0dac1b981370b42169462e8bd280431e745548f4900de008453582d515de29ac8208abb0a1e212c1d789551a3d0086037879b0f3a1e8401083a10b9d0c6e26d8464804300443cd831b0f3a01bc2f18021001a2db437388ed00fe2f34457890f09b6169c86b8257117d243e27e857d0f3a43b41cd87bd08c923b63ce831b196e1e6c3ce88ed21ae094c45f48ed926a22fe1b5837501411b9e1a38ce51e963b9c5e688ae80df1e743d0879b002201bc1768443132e24dc15c82918e420a444b3847f8dce23d2221c2ed001a2db409b8fb9144e31746879109115d0bb602f85d305d91106022835120bd01be008879b0f3a1e84792806f074234dc8a6848f0ba6435c4b390e10e461bd45e78aee80df00443cd831b00421e743d0800d026e32cc0378441229a123c2e990d71f7231748734441996e098478b836b1e0a2d22037c34719ca0c3c8a686491eda30aa010c79b0f3a1e840088aed004217a4308861515de32dc45f803120f2243a018c3bf1e2e09847828bb7062a0c341a4899480431e6c3ce8aa915da1e847a480210bc62bbc83c8abb143a143c1d083af07122cdc0068b6d14d6251c09e88df01420d1c0188c77061d00c63ce834719ca3b9c457848b08fe106c1fd402180221e6c3ce8aed0f4201bc0108441088623b475b4021980a00c45f88997126e106c1308721051e0a444a890771d5e0082018cb6d16ca28940188c9f09e623b47828b32980b30145f88997126e106c1308721051e0a444a88eaf224d30165b68b65144a00c413184f321ae23b4782912280df00443cd879d15da1e8418d80310baa435c12d88ed1a6e01bc5b68c5d1a1e289c86648eda1ae096c2ea85d30b6623b4247806f18ba1bc2601d1e706d60dcc144919a870f29ac5768aef075e0e1a5f8c5d30912460c7088f2707a92f4e7518a7922f9280e32786dc937b1a44613499787aa185409e8df7137a09c249bd06d21c20f5486b861505d9173e5e98aee870f347c86f8952870b2b144cb8b0d140629d452d8a23126e1d941c38385113223543c085cf18052f763488e3897a741e48778aed179f41fc3f54937875e24da5e6c4fd08523bec876471d8e3a31725c0c50b081601e25b2c6150f8d2d265b6807f144e01dc599d075165b24f4546ca8d1a1d2bfe54b923b15c92b6e167827f05120daa0f7c28f03dd2b6603d807f05663c141b9836b166608f2556c28518ba0dc249bcac51566296c18e8a22926b2d3c12e82531ee601da498c25b1bb21bc245fca6b1552358c55d89550a1e294416a884b117e2b9248ec347170201cc187490fa33a25544a98bfd171e2cb2481ccb114c923b61d090e1242a1bd4391827797a62bba037d0d723fe327c512403985aa3bca018cb4f0b4e45341768a25002a01bc65a828d221100864818935126224cc487801f004200c4476893700722474347872d0842143c1d7892b04ee31aa513c4911d6e435c28f90e6944b22bc2488eb70ba6106c4b38951245a110a50ed0ef15fe1faa0bdc17b07bd26f6870825b0a3e0dc24cec2d5063238123e3c3bb027a2db48c58074877701ec03e83ba863704f41e08dc721ae0c6a050d07916922ba2008c0110142200431187c6930701c47f8483580ba016c390469f856e1bca1e9c987138a27dc41a417d807e00ec2ae40d59f5a0daa050c0a1049e17a406a879d0f6205f49048fc282fb25045ba89a115dd03563cd87a11e920044050824f0c4a18840be9067040203548ab420181de0d24100417d8f361e743d08f490022028412786250c4217a41a383d304120c340be831101de28948f68983241105f61d083d30d3e28948f6817d20d90f4e1e9915c913b0b2c10482408d3f03bc100cbcd1a0507e656c8af681ab420c4cf88d914190286447801101aa1e6c7a487a10f3a227405085e915de07e45768ad71af236f45e78f6e83f3189431085e90401028644e879b0f3a1e847a4801103f215b4447869f13822bb456b80ff15de36f47b790410a8202824c1c9471282235c5ba8f2919422ab456d8e53143923d68f8837083f3035444780110f621e6c7a487a10f3a227457688f515ae2bbc6de8e970ae207e247ac99d0bd218843128aef04032bb41008e671ec5227606a801117e21e743cd8aed1e9236f456b85c11b0228620fcc0d5180a0ebc44e8a53144e291c19e8a5503f21a5c3f58c31136922762e08d811436283c5038a1d0d2e227246cc5c11b0108065348a351d96293a06ac88f002223d43d08201156a2b8c46c879b0aa22c3453b89bd1bca188431280d491b308045718ab50022223c47a87a10f3615446a78bdd161908063ce8011111e23d43d087b104021e6c2a889bd0bd2188431280d513062d947e140d58ada1e841a8804511b20b2c0b3832916c6048415780e9206203524dec79b0ada1e846448f110aaa155c1a8898b085603a479689bd0596080c1944b6598b62aac5318f3b075e2d92100c011111e1b0447a856d0f421e743cd8f490aa2353c4c1869f0bd218843128f6304022bb234fc69f1e22155c4c58f2c9a9f1e6c2b687a106a201146a7869f1e22262c46c4d4f808a))) (q (q (ReplayFast.packedGroup 6 0xfc21682b301aa2892053c79b0042010427284e10cfe1acc35a8cf3232a01fc03e87a105da251410983d5014d0bb601087a1008213842728cf30cfe1374308807f00fa1f0c1768cd712ce28a425d90bb0dce424a176c6210c2201fc03e90870dce266c85d8ca719be099c7574041872e20340204277957629ac3b28a18814f32b42ef837520f22bb4221852880831ef4010839705da01043ce87a1003a289c03f807d10121ec41278291040e084c2d383d5219232b4053898a844f10ec7ae40a789fa233a020c02105da0e5c5138041210e1b9c8c880210d4e0e5c40487b116da2d3c1d085b3088641e413b8fc280830e5c404802105da1e8451384c100fe01f43d8858d049e0a440f985a70b6216cc2e990d7024604fc03c899707ce10dc1fd867f07fa1c8c26c822706ca06d410b8f490f3a3f0c83c8719083607b455487d3052615f42368947129a0da40208ccd061e03641c480a686cb16cc10680fd041a18d47a4879d083615f42368441165a0e241c242278cfe1c8c1fe812303e61e8431a87b106ea0d947a4879d083615f42368041165a011c10b8aa91f860d243eb830f128e253406c80a7814e2bbc76f88d7244a14ac1d9802310fe0ec44e289f715d228dc89b88430656089c0ea881e965b083402283850fae19ae4a3889315521c9c3354a27891e1d6491142ed872e2034176490584b61c24376451b8396073434084bd06d50bb6482839705da00843de801d1bda04f400a825d0f422024478836b003a287424a85a70b62175409e851a932f40147ae49058f7a241248ed1370eed24161768397101200842e7890f200a00fc48283f9085a435c8ea807b11e2265c3ce83971012435c12985d5123a0daa1c2cb0d14ea0ebc1c2491d80421a0439187a10f620dd46878a25123a0c5418683491ad128961568ad904760d44024499784a61e843d882a9042a082c3ce871903da0a4c4c5c375088624762ef90791f8614a62948fa5226e3262176c7bd05d914a65288aef14d6265c51b42ed85da098c1cb880900421ec48f1805b0f3a14a41d088f1027a16ac1b885b306ea24745a345298f8e14a4147919285db1ef417643bb92d612444b342ed872e202401082ed23c60eec4788b6d0a5224243878491002e1d6c4b343bb872e20248f1805b04b61ec41dd8b6500ea1dcc1d091ff0b660dd45a3879d123b1c8c7e18edf15dd243e09f891d169d0e5e010888f0d5a0e5c4c58be7121e01f47e5824e943b017466e49fb94d23a1c52749979c1a1faa4c5c021111e1ab4487874f052219fc2d8843723f9243e4478807072e0084356890f11e125c665385e704ce05bc7574945891e1d645af493789be136c60d491da3963142487c7a1131523c61c3807316ae1a0225ec2b90ed512de15a8688872f00841cb86ad097a244425b44bd872e201c5b680210d5a12f403e807f0e9e093c5f2867f086e01e410381cf195a0dcc09b86ad15b632343d08c5c91db41245708ac514ea38ac2a144bd80421ab425bc4b717ce0054006c13d001912de4038b6d00421ab44788909120a23b41fc91d50b621d4409b86810bce0aa425e84b70f21242601e803f0d0924162d385ab027a0e1c1fc803e91e32db42948745199e25ac09b8b7e91db201c65380210d5a1a1433f87511e0a099c09e87a12351233e2188fa08dcf10dc5984551a37e48c21cbc0210f3a0e5c2a8879b16da28a478e86e700fa10ec66b85550aba233c2b880f70f863062373c021072e1e6c5b6879d1e3a154451486e7119e1e844c58cdf1e4242d2467cca7232240141fd84b10bce46dc74046e796da1f1c6f7817d802e00540be4551969e169c2d58551087622fc26f90b7183605f22a8cb4f0b561e843cd8137027a154485a893506d6343c8c990050aaa1f0c2e745518b5604dc09e85a7169e3adc244817d1f72146e6879192872f146c3ce80210f3615441cb86e68aa31e6c2a8439799ae0e5c51445518f3a008428d85510dcd22fe03f807d1df6169a393c9fb14a115465a787591d6e13cc03c451b8f3a00843cd87a116da262c28d86b30aa228a466f852906d642d42e7825d1d11146e3cd879d0aa228a428d86e68aa31e6c3ce85510dcf2bbc6088aec8a532db43e38def002e005401f85288bc725c4524451b96da1e7401087c71bde005c28d45cf8d0a19fc15b876a8aa32db43ce80210f8e3adc28d86b30a5200fc279875b002914a67fd91328a3710f4899875b196d11fe3408211039e465c7d9444395ce2bbc3938ae888032aa455d8aef208e2b3a1c3c6851e0a19fa148c4df09b619fa127c68109c61a12010c02110060042037d2430a35008600887b11e920084200860f049d0086008880d004200442b4860f00de3c442ab83871e5a0a447ae842b0f3a1e847a4879b1552110c1d08e110b9e0bb48f190e112ce016c62e847e888729ac3078557070e3cb45b6844302fa178c820825d1806080c576852912090e1e09e819700190a463d0879b119e154407a8c37231224f4596836a80df0084008860f1eba15a43ce87a10f3633bc73985b30ba601bc40685b1027a0e1c8fa844280df004440680110042183c7ae8e730b6204f42b48cef21ae477420e85570f3a01bc1d08d3716ae0c2c84e894522462bfc57790ef121101be3cd860f1eba39cc2d8813d0ad233bc86b91dd0f3a1e841b5844306ea) (ReplayFast.packedGroup 6 0xa146178c6b16ca312c6284c6b80fa2892625c7f918960f241068fb309b61a0a628c2850ff230bc5b285b103262ec4625cc15079930de617828518621fe43a68b469863169c1488c3096472c8c03a4c318b56064c4784c2f8f52416a592cb05184e28fa3b2cc0914e9162603e8193079637b42d8801d07f23802193d079171e482c57642858f522c943a6879f0c2618a4313905b1f6630542c48faf0bae0b2404887910fee0a1415d821515d61edc51b832714d5162659286290c4e1d3482d8fb30f3e184c60a8b650a9f1d94025801b0a9e19fc34091030b5e0fd410a853f0282409c3d683530b12057408b4c21971e43145764c158ec63a32608ca6112ba28b23f9c7f317e130166178a8a97e3189c3148bf496cb2d945a0cb410f3e1a945e9c6b10d161eb482c46e78dce005a5e6c3c523892d963d48b410f3e1b24592851b0d162d1c2e88b7d0b4e2d3c09e8b499692059c10387611bfd2d268268b4896831e7c5a08bcd16ca1d343fc87a90f5a040c8448bcf8f6e2baa5b2cb410f522d945a34bcd8a360bf471e83c30ec244145e54b658a3617445be85a7027a0a4465b4b498f6647925a3c7a51dc92d0631386290c262c943a68fb30ffa1fdc3d68b3385da0e141b9836b026e317450e8b3181221e42596c20b19e12c963cf87a522212a362168464944f1ba424a8ded00ba1fc23b2c6270c521d92512c7f9032637b42d883f90cfd247603d87f9032637b42d8801d07f242423bac5df218a252447c891c81071dd4613808293a31d8479c47dd93a224945c787dd21a509b61369094933b26746cb49d18bbe24724cecefb126e478249fcad7226e286449f8a36933730ac18a49978c4e18a43fb8f1b22b9262e3138629002d25c61c4899c814341f405040298026005c014493b9caa3c1463a48cfa14a0f340398f0c912f036c403480994ea0e8c404487f81b606a41d1880690132a2c5708a751446296c9258ac4900f0c0444b8ffc8f9b22d44a387dd1e6d1f2e06a82910b611f0e3ad8e8c8ed71d6490a4765887a0e1a33dc20d068e19de7858c948cd729147618a7a8a9f0a441fc83868a5312446cb44bd8eb61bca08cc041023212de314847f878e00321a1c13d04ef0f1c1514119808220040208021096e046417e83c308fe09dc00d813f0a520db43138bcb0ff63e040fe8343083511fe1e183d104263d1c77c87cb0d0109de020811905fa008413b854f0c4e2f2c3e58f8084ef046417e8041004212f43138bcb0ec63d6208cc7bd0231059e00e8015087a1d8c4e84119808209dc313802108fe046400983c502cd11fe00a90730ec611fa08cc79d00821fec25b804104ee188c33b80fd0c4e008433d8763078a07f403b867f07f21a0417687a10416012c3b281190cd51d968d485ae823304dc65981191bb61f32335d07915da3d241b58b3706ea19aa33dc017121119de02082770c4e008432587f31f65192e3b18077085a19fa13bc4b70082008428d85290f7a09da2a7c0210d4e12dc29480210082146c65b8041004201e437387fb1e3914a601080410a36006409f8b4f002616c424784810ff625c228dc3c511a109de3ce87a1097a005401080410ec219fc21d80fd049e081c5f287f907421fec4a2829104ed046609b8cb3036e046213bd07900963d243df87c10b4e417c2d98aed0fa6251c44d8276897b01040108909097623c4468801689771d8421b867e896f200c0204441842a1a0a20dca1d19be192a151c07b072d05ae5f3801481af312c3f440a78972106a020c0410042029c356880701aa035c00e8be7002a185409e819b19a6462c3d08cdf143a305206bc0210082029c35680d5100e1e8406b87451a322414816813702d6185415189090922367466f8cd286cb0ebc53a41f194ca240c2a1416b91e211047d940d78042010405380d700f604f40cd839681af1ab406a88f101ae2424009816785da2eda06bc6ad01aa006c40684ba81ab1384272867e814f1e6c05380410bd200843d080d50f3a035c3e28167027a066c7b2918b06c9059e0108041014e1e8406a879d01ae1ad47a485e9002a464c12e876503e20dac61b852881af035c03d813d0336462c3b5847e81af23c400a919304ba1d94546851a81ab00843d080a70082035435384bd01ae1d9465b813d054601d42488d9d14521bac843867712a1035e25e80d50082421c14180210d661ad402587a1014e010431990b5096e153c8028553027e02bc3e2816711ea05ac08f80d6896f12dc01044bd8042035435380a7008212f433d87659bde1d6c13086f30b4a24ec47a467b8c2a32da25ec0410c2a008406a86a70f42029c2f490b5097a19ec1b287c5077e0c321b2caed06ca41f4840452995da0d9483c8b36897b03540109087096f029c02091b5096e2edc8198372896f12f425b40d581aa204a25dc633200a0e1a151c19903360a8a1cbcb2506e5035601080a7008218541c388f1072e11043ce80d488831d6c13086f3176e124401f43978c2a4704009890881ab008405380410c2a23c41c3860f0f4242d41768bb7007e0fd41fc838501aa07b41cb91771db243fa1cbc71920f201042f4836515da1f4c84085b306ea16bc149813700c2190c25f4385855a0aa4340436592822dd46108aee85db0abc159868081ab01040108615014e42d447883870f42082c79582b3176e)) (q (ReplayFast.packedGroup 6 0x15e44c68211823639ec0228352822703442bc808d0eaa18a431386230ffa1e7c1e28415026e097462e839f1bb6300c84382c9041e080c3c8835308be3a72015c6290c4e00ac3d48cb680571ea4068808d0056167c089879f0436188c2ed862915d6044c08a821104b2265408542118422314212cc345008a2272108c5791bb6263429d803da1ba0d4c08d402b811a1e7c0688211043600ac01e825915d511166048a20807b02343fe83990c4603443cf83c9007a26540f6c10b237100f62bc853f2206033c8278d81041e00f4104846503da12143c491b100c10966046879f0436188c068825918a109c611d802d05750876165805b1bae1e44231821d0406090212cc5790a7e440c6c0827084232f8435782110c9500ae3cf8aeb01a200ac29f86230af226541e2825906e60abc18a8c5084b3188c068802b0a7e15e44ca83c50c52189c3cf825919ca46e212cc0d1005614fc2bc8c50805709646ca802b11e909661e2808d0ffa033c12c8dc911e9096604680d10b4a044c12c427188d6011408a42598f3e2bac31183c50c52189c2898ce5022b3f1482a41139ad22f84108807681570b2c8d5408d811a2d1c30985d10b4e12243cf80d10f522df459e8573022604d48d080ab027614fc87987ad0ebe1fe408183c910922bac8448b110f69044e3d6808d168e184c5be80d10f521ffc2e88b3d1d6e044c3cf8573022a111413880750ee606240c88259204619345888aeb08be14f473d905522460814838444580e2005401f8ed50a6904560468b470c262df406887a90ffe174459e8eb702261e7c2b9853f1b2a32dc4b981930322408c5c18b1103c211142358115061e4212089c07b0ebe044c22c493f808a3732424c07311e221243444721927e2ba229acb112179015e3148627002a1d7c02b44538c52189c3ab913317e225ac2298bda88cf01f42478d9688b301ec0fe814082bf42247c4411380ba016c4b3872109224492085c3c92021028629a80a1015e03ec6cc82151af10286899896b08b22f6a046c0d1168e1744309857316fa1ea43ff85a7021631f4843807d09fa136c326846d02ba02343d6804505220284576410b968e184c2e885a70f3e03443d487ff20f22df42b9853f0f5a02c40af8d95021641a43f8807b036215d40c9864d0ff2140c56e801d085a119c79e811314b22c248e9908912dd119e827830f0cf20454235411396261ed4345868508d6011410b410b81a22d1c2e886130ae6169c29f8b7d0f5a3654238879f0f521ffc83c813d02264104588810b08ce2bf45818b0915ea474c3928b5a82171594085446796261ed2089c61316fa04f406885730ba214fc3d68d950b4e146c3738d93092a13f4218864d0226119a6c9c6130a3612042818d9317e9376626d83f91bd9142e2858db100c2478409880169b63017424280750281369e1e291ae926b24d47144b5b8db62d6c8404d938a3620c400a802908cd36061fc89b8894f129c25086369af311643404d69885a0fea6b1c04708d1353e06485790a7d34de4b991e49a3f3adc2d385ab091204c4667910699df1d1c670c9051fd10616328818499bf0a9c3764cdd8f562762666c6ef04fe1e42664c2a70f2132d65ef89e299630d041874a9d8d1a1a4c54e4c9fa3f61eda2bad22b21e1042e71e83c309be444c782830d19ca0c541ab810b0aea14fa646ca592166364c6704c898f3e35825b2c3c316c930c63bf8c9a83c70b340f18242985f2c6c5364c278f661edc8fd869323d52ffe58887b297a704fc4878cc90b62134c3c8827f05123aba5b2c2fd1c7a371c3aa8753027a2f2a5a0cc0514b52c8e5ef810293b31a4c54b47a5802a27622efc7f90792144a2a7c755078a1fe2068c79f1ac21ea4068854e8bb32f7c528454f8f5a153a2c4cae519262a5a2a7cae5152e29443498bfe8a272c4c3db428f859a090c1478790882b005412e907306d5059e1e4851281a31ea40688167082a36dc40286230a9e1d5c3cf85890bb63ebc2eb8ccf01221bb413f90530f2116266db902321821d5c2d385ab186212240c98787228e2fd220ac7a902ce034431190230a9e430420a8b470ba243ec5be855f032e3a4a2a7c7570c46146c8fb8b5117e9059e3d480d10c46059c3a68c9b0a9e01ec63586b10b11153e068854f02ce1d342ec85d70bbe1d9e311807f087627447f9899c8bbf326c03986230d1210e451385310aad17660b380d10e9a326c311879f17a630c22a7cb4102cd0eee09d8dec82cf03445a3862321f62df48e880ad032210ec21c8831007e289c8398c9a81a303440b385d10c262df459e8eb72046064c21e80731da9059e3d480d10eae2d940b3902321822d1c6db843d1daa19fc03982b50d621e1c0c983cb0dda1d9c12c821682cf03443ab8b650f3e189c3148bf100ae059c747854f050b1d5c4cc8491087a3b5415787870dd9059e313862902ce03443ab805717e22d943cf8285087a1e9400d8491237a0eea142d1b3070d03463d48c2f050a2d943cf85d90ba22df43ff85a7024630c446887f9100a1c8c3b09079064e338c90c8925027603442ef87b31606309c51e40d18ba22c8c1fc84850d0a0344106864d0aea31445849237151131467eb87b6986f1d3440a45d9986e1764628874d1dc931d634c8a9698a31e7c62887ad18e931de3fc89d111e131d66c58aea98a3) (q (ReplayFast.packedGroup 6 0x3ebc2cf863c80af1e7c3148627196a320201ec08d0ffa015c1cc80d1007a1024314862700523b443a3853d019e040c0dc80cb02e201dc2d2825f0de5040e068803d08221e7c575808d0052034476880cf0e8e028401e853d0fee040c09a80af01ce144a081c0d10812104404686290c4e1d1c229807704be467c107844480af034401e84110c4e023401487fd150500f63148627011a00a43a3803d1f5e015c3d4859f238e18f4845403d8f3e18a431387f7007a32044c589e3002600548cc87b6807b023406880291da200f4067cccf225500f63148029019e06e404687fd007a0e64311879f0f52032c07c81ed1e7a09ac20a40cb826a032a067c08d01a215e429f80cf199e44748bf40a18f16337a01ec6290c4e1e7c04680291ba607f4015cb1b179500a63d680d1005210342048411005602343cf811322e600f43a691130eaa1d4c2d385b10dd248642d985db21e611641aa90c321ea040c05082050629040e0228e7a807b044c068802908221e7c04687fd0056040c2d9803d04e21fe201ec029020614bc2ed811322e603442068409082200ac3cf808d04a21fe486181b7007a0f248538c1708aa117c02284e708b2168c7da899d061627e201ed0a5144e00f2081c029022602343fe80d108221e7c01585ab024608740819116843b034401580290b4e31f404684ff00fe01f426d84110f3e09442bc846d008a2f9422c411381a200a4204802b011a1e7c08991130eaa1d4c2d385b1121e3ebc09e8b650f49044e0688029081a1e7c04687fd0056094471e84630b66176c7d78539063614c401e821d02261fe2298ce3d011a1ff40688531078a3cb4809902701fa2ab45e945319c7a2db464d80fc88c700ac71e80d1005210443cf808d0ffa09442d38c7d09b60a4427f90130a62118c88b45318af211b40228aeb088b2c4c05540298f5200a21aac3bb182d00a6014879f04d62baa138c3a101f609ae1388a5081f72b7c52c8a891612288486d8e371b4102b61068fb4814302343fe879f0056087422240298f5203442bc80ad0bae176c01480a100561e7c046825101f615941358c1707961fe43a68783127e1162135c4ff08de1194022843108b103ee06885790f3e023412880fb0e9a1164022878308dd03ee0688029014200ac3cf808d04a209ac635845901f60d540c9850b9bb216c21aac02b0ff109ae1e687f8815b00a404687fd07320284015879f01a209442d385ab015a365429f8561185609ac1aa875319c604ec0c98315061e1dfc3c28357040a08ac73a850a86ab00ac2d580d1011a1e7c12880290b4e02b43d481230ffa1fe4081c3a1020609c456f8b0923a63234510427197822862135c0d1005616ac046879f04a200a42d3826b015b15e429f80ad019e41a43f881930aae1fe43c1874d187d00a63d4879f011a00ac0148faf16ca09c429a411387420d540814029814200ac3cf808d0ffa169c2d58b4f027a3bec0148add09be017c50e8015022611ae13389f480530344046879f04a200ac05080290ac209c43fe8e3d0ff2118e1d081032112314456f8b091586288453981a905aa225a1aacc5116122b0c5108c6d14e509c6015808d01a21e7c12880a10af200a47d78b6504e10c6e1e387f884e3144c5754113802e1e92014c5a70b562d3c09e8efb015a005424a803f005214144c840ad89fe0c6a050c79f011a00ac068807f00f61d5405085db015a48cc089801b18ce37b4834803d04d71ea429a421d81a215844e0403d836e15e401e41138f521e7c068808d04a21d54050807b005602b46cb85db0282376433f92330b661ff422c80fb01ee2dcc22240fb8af23442056c08d0056153a050c02b011a1d5403d807f0f3e034412887fd0b4e16ac3d487f905560f241e28fb120d214fc2bc835508b20874467814108c6006c73e879080571eb40158537014100ae04686270c5200ac00980d10142277409a8113015a346c881879f08221d546ed853301f607b429a42518d5e086a07dc4111cf6046c86e8455062e0d4c6cc8aeb01573f143da40a18f521eb404686270c5200ac00980a11f5e0b2400d8bcd0b4216cc3cf87fd0eaa188c2f480d10a6214ec05780ab01f60f2408a821b137211ac232804709d2082413883170f6e2b7c52c8a891a6a2c2208ac21517c102ae01580a10b4214ec05780d90a62189c314801300362f3404687fd0b661e7c3aa86230bd2034407380ab043626e423580451842045444c8a89190e28f2055c9c31d1e107461088dd0a96217456140a18c4e00ac3148013022603446a7808d0eaa006c00c86230f3e09441e481ed185602a42d7853f092a028402f8505043626e413584690156011a0f6c3c903d90946313802b0c52004c08980d11a9e188c04687fd0f3e3cf4128841595be29645448b09158629cc510908910fd094601580d11a9e3142089c01b011a1ff409f8ea3078a0db450e849480571eb4314862701a200ac2088cb701a200ac20484110f3e02343fe86230eaa01dc08985b30bb63ebc2d085390592094410787891bb61054222cc21113231445448ac3088a29ca3c4c3c52385083e1e4820f0575044e01580d1081201dc208879f0c46044c4ca85350ae70f248a1453598a22baa089c02b13ba03442048077011a1d54208879f0c46044c8b99087134a2f6c0ae841504b2116608a8aea882b) (ReplayFast.packedGroup 6 0x40c3af815122da29c451d913b172a0b74190808d128d05461bc80290042040c3af81510b822e544a3894b129a235c46f8901105e37ac61a863707fa30442748b6b1f410846019885882a329a451a82dd07460544778411594fe26bc4f48a8714fa454c108841d159e237446f88d5171e23f42778114842333cc540420383f2033c07e80290042040c3fd880103fa188c2f48b05158a2a2c53a8a3f0746080c20e8acf11ca20bc0ba8f48840700a401087fb0ebe33cc57641f9819e03f401480210ebe07e410a86810d4e2aa20fcc02901fa00840678801155e040c51781fd14f61fec55983790ebe298c89c82dd12ba05466c488b282071ad43e140fd8052188c07e81030bd2033c0fe88f3102a086c0a883c903f22af45ef87b314961a547ef8a3083f300a431180fd020617a406781fd11e6205410d820302a20f2417e81f9041e1ecc3db86930d2a0cbc1088cdd148d08465df82cb05f205641a6420f97be2a043d58a4483f307e48b78947177e2f7c46b88df1436294c60f8d2b0f6e08441a08fdf016203647454203805217a431180cf03fa23cc0a883c915561ecc3498695151e28bc12c8fdf24a9054612f8411040630bc0a887b30f6e1a54332832f16260d3466e4151959e1ecc3db8bbf11ba1a4c34a8325171e196c0a882f884072c6c52f4151a37e2e5208acb9b14fe2a1c54591531d0a37ac91f8637094e11841078d8682071ff407e81030f462c42081c0cf0052188c07e81fd0f6623ca07ec0290c46033c3af81fd0c4e17a407e87fd02062b7c5618ab115122c2428785c1172a25040a88115042a0a143404103819e3a3c3af87b30f6e1a2c1928681042a2c5207ec8150206188c58180cf0ebe189c10182150d121e4c07e8aea840700a455886231586143c0fe8a890ebe17a453981511162080c1aa8a3c840707f41018a8886ab082c10eccf115d5080e1d18175223d054646d8713158629cc2a183a3083a3b5488c81f319f628f2081c0cf0f661a2c3e187a71b1503f638586a114f210f2068cafd16122ac45618adf16063ab437b8ea51d42251c4a488df122e2b3c4d484250a19033e08188010206188c01480cf0436034407e88f302a22efc50987b716360ce45328259146105460678623005203f447980d10206086c2f4821d02a20ba410187b70f66084434a8bbf064a0d3416582f90c9e0564542434d8f6e2efc19282cb05f2234c5158a0d04b2297a194cb8f0f56482217cca3f1446096453a42cb946a285c12c8a6884232efc1928339143629b412c8a38841f1704742923f1d3d080e3db8b1b06720cec5318a2f04b228420a8c029019e188c07e821111e503f606884470c46033c08180290ede0a542f487fd01fa2bf456f8af515622c243278fbd0b822bd456189ff139e264c5f789471296237c693890102a22b3a083cbdf14961eac55d40fd82060f140688623019e086c3aa862904220d543d587b70f660c5c7e282cb041e314407e80450652078c12182af0406041c1b5805d05f23772108cd8b0f6e0c5c4cb8b1282a3108c21282db05b2375440c923f034623342df8e9a81a3040c3fe80cf0c460a542f480d10422264c4e78adf15862bd454f8b090b82469c46e88df171e23f43eb923f07160542108c211019e1eac2c4425193b22b92068c029019e0342108c623019e00a41088c2711e508763fe81028423033c08186230bd200a406887fd04222b7c5618af5153e2c248e98cba8423040c313821d0206188c3aa8d8b0f6e2c4c107c2091f9103465588aab19262a3a067c0290c46040c3aa86270bd2033c3528be71d1e1a043fe821501a21eac325821d24c63cf41088d8b15862964306820e8423362c55840d1819e1eac06841ed83da29ea068c6270c4618a408180cf0d4a0e1c3aa8681042a00a447887fd083a3a3c2f483531666084493181ed1b162b0c52c860d0a1e03420f6c34d1565033e08181ed04a22bac8aa80ce88232c6c532440d8f6e0c9453a43558eaa0f1409f8bb706da0a9c1c985050f22147c2598ea283db040c0f68aeb04e328dc6a28a9684bf2c6c531420f8a1e083c6c58a72843b006c014813f0ffa106c47a42118096188c01485850c52189c74e81b702ba059402e81691d1616bc907898c83db1ac460a410381961e7457480cb0052008408c87a10205023644d88df011a0bfa081c7630bd207b43598a8102063d6453583a30d02294489b81f306ee24e2107c3a31aea30b43cc841d11422f5c34141ed8ff62a5c5408ad714a22bb427a903b1a69044e1058f2a82071ad460a40d19586450453940cf8ec6033a065d1870195033e7468a36819720543d185d915d502360f9850f17b2150a02bc6b70d0d00f68e78aae8053023440287ad019e3ebc04680290e8e176c6678d2d238e16cc02b803d0f3e03443fe80cb020601d40f687f9074206341e58eb9022603ea0f6c7f9031a0f2c75c8c51022715e40648210820700a43cf80d1011a094402b80cf0e8e3ebc2ed8ccf020632d48f2410389fe123c66640cf8f5a00a459e8057007a02343a38d1f13c61e7c5ef91e4819733bc046405781a202340148ed100ae176c06740578f5a015c01e85ab024600a475b808d0e8e48cc0fe807b00fe034476887fd0f3e29645448b0914e60e8c80d86f5228d015e046803d00521d1c2ef403d8f5a00a40468057007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc04680fd05960ca41e58cb68a631d5c35786b10f0e10f43768ed508ff073c10b42cb811a0b2c3ae801f091e36ba165c7a3011a007c3fe803f05962ffc222d0230eae0f2c5fa42cb8f4602343fe82cb0eae2ffa165c2cb007e09241e6831b8fc21dca124c08d007e007c014824904ea11fc69b427584ea47941e38dbb06350926046803f003e0924231844488ff1d742478b3b0b62329c09b902f00c1118e17e83c31c8e1f1c5e54445849202342228db71029111622283c7007e2c6c4f344458492007c04683299c461fe213ac75d04e909263d1801f011a1ff401f824917fd09d62478b3b1c921f9412d86ee8493408c3ab83c717ea123c4a2921b16a507e62228af6820f04b41b0408d88c6007c0148107011a23cc0fc8a731c7a20543a9824883f300a404681071562118c56f8af515fa193c58485c103f23ef2124c03f003e11fc8f241f997de0b546938946811b02340838fba811b007c23182210742198c014810715862b7c5588b090b8200fc0fc88fb247e22cc44c8afd0a1e27fc4e7899314b22fbc4a3894111ae224c45185c31a9a023454480cb0796418c8f282490496091c260890c844330dc3fc40cb85ae29cc84491ef190a0e8c32b8220811b00a40838ab108c62c2456f85c114b22fbc4a388d71a9a2b0c28785c31126474c00f81f911f648fc459889913fe273c4c980cb0e9a38f43fc8a7321120e8416a8e87011a09d471a82970be624320fccb0900522ac42e08b8f2391041e0838537001a007c29a81f905f200fc3db87b3062e14c429f854b177e1eac03e850f003e07840148b1124123f144ec903b14320ca44a384ff008a237446b853a8a9714fc3d58ae48a7f1ecc3db801f03c247ec58c86931b1601f43db83170a1e007c5df832f1412295c5228a4f148e01141bc85c109fe1f5c4a388d711be14ee60f8c2501620ff471945318a761eac298453d8796403c0098b548a631edc8fd8b190a620cbc7ba8317177e0cbc92d8a088a771edc18b87b3162214ec65b826b0796496a29dcbbf196e28641e584608a7334845df83cb08c2286a29bc46317be485c576453588c60be462788150e9a14d423d87ab1b1514d63a687b717620ce451b45338ff20f2c6258b3a83f300a40fc400d85f20bf4231803f003e38f41e188150ea600321a1c343027a00746f645318a3e45a2297ce3d0ffa1da2294cb19193d0a06140826688ab109422a42c5858a1be43bb451f879641ac807908e8a1b2f7c52b446388c63612277c37705ae0e941248e9502e9131e58e820d08f6402c41844638f46118a23dc20d19e1118e3db832f0f4e294201bc3170ff21d848ae80371fd60c3c0758a06806f339c01b8a0888c303ac6584037841a402a007c0370066003c4dd44558be62b3a006c00d1795114e34c869b14590b4e103824e814f029c03c82070d12136c59740a7805222fc05386e681172ba40458a3685731d8465b40d195d231d457540cf8f7e155a01fc029007e008400f811900f61d8c46883c90f7a31da047c07b01a21c8c03f890f00ee3e7c20e89d5162219ba01fc453003e0b4c1e4808f0052114c5588adf1612170400f80cf05a60f145448b95129a20bc4a088a3128e226c1bc881515860e8453982dd06be3cd40918a21007e100c575403f8b620f1454482b5057201ec03f8ded1bb200fc5b9855503c2321c0878111119e28f2169c2d30ff1034600d80d088a7023c6c24203971e2294101408f803e023c3aa923305f3114c07e420386f23f8a047c815003e080c3fe82f90ebe023c03d807f0fbe442a047c4550ebe1fe4158808f20d9115603d852900ed0be617c845508bf1ecc3db8b11065e1eac52b445585f210563d98b190f6e2c443d591fa88232c6c7c942f985f2080c03d807f003e23443b182b5007e289c5b984330f460e2e5748c750f650be6067801f15820be458c8abc85f323441e484108407007c1e2838b04062052169c7551029080e00f87e3040503462158f9e819f0a5400f80290b1a150417c80cf05a62bd447981fd078a0e2c5848afd15622b7c4ff89cf0a822c0c0688ead1d4a1bdc2f985f71292209c48b88cb08f626a2169c01f05a610543aa923308a71edc3d58b12888b2c6458242d3803e0b4c3aa923301f9106e1928a6a882b0be440a438b8eaa1fe21aac8d10a361d8c1e482b5007e3f4c57587b30d1631da17cc7fd05f10d36186922f06290be66c287a305a7033c5ff42cb803e1fe2142c315061a0d0463380f884bf0b4c80f4203926a369c2ee41f9a4a61eac5544159995e28f201fc01b007e1a22067c541003e23441e482b50ec601fc067801b1fa62bac07ecb1b14d5033e2a088d1056a1d8c28d807b00fe1a24478803f0d163f4c825408f8e221f946af403f87f2365a00fc0290c4e18a4067898b0026005401f801f004232dc3538386803f18a431380cf125e188c7f28029098e17a464080fd1a42007c7878b1b1796023c0a8c15917be234a00fc0cf190203f43138629003e348208ac9e316f635b200fc6270c5200544c580131632007a07ec0cf0fe5007e3fe801e819f033c07e8115005200843af82151e7d04560fc80cf01fa00a401081030ff620043af81fd052a188c2f48203022a05449028a65158228c41bc8eea82a3080c01485e90c460a5406781fd0ebe03f401088010ff607e408a80290042) (ReplayFast.packedGroup 6 0x10f2082c029011a007c78e8723001a029c03e8119004200fc0b681311bda16c42d58485064e179c42d8169033a036407581410f4204120a0c327124a41e40a086850f4208340ac4141a0f21a2c35a8775164904c638c8191027604c45cb83d1073201d41fd8db100c20504110c6b50cf505b600680a70e4600a404690790042007c33e850b1b820644189834715d205663ee8aec826b00a40068801011a03ec53587f5014e01f408c8021003e04d454081590246142c2d885ab064e22646f6848505ba0e8c2f3868502d207cc0ce80d90609056683c8a6b20322bb209ac7bd001903ee00680a7003e03de3fc83cb00fa00a4010891d1449039e3598be4814f00a40068119007e029c1e687f510020234010801f1e3a1b9c07385b30b4e04d449b906a81cf00a40068021007e023400f8f1d0dce200478f8119014e0f343fa8a8101ee306c09a80fb09ce01e424085a30bce05b4057830b01ce1a0c35a8c2115da22cc1bc872081f7004c6f680fb1b2d04d638c8029023216ac2d380fb00f2120409a806102b21e841cc814082b300a408c80210d6a14ca0a0c1b504d903ee0098db1092903de014800d023202344008a81003e41e405383a10a16048c046800d1e92406c57640a7801a00a4010803f003e0ae43fc408d8ff60036046801f028203dc01f800d014e05648f280fb16e6065c194415980521d742478b91167a119c09a85e714021baa07dc0f7001a050401f801f23ca162c01f800d23ca03ec07b8adf00522ac40a08b090b82029c544808d003e29cc11b87471a3e0ca44e38b95087e25342a5882f1e6a288207dc0f7001a2b7c0148ab102822c242e080a71512023401f801f20461d5c21d83a1088a20545398b9506f20b744a088a306ba0914376870515d503de0068adf00522ac40a08b090b82029c544808d007e007c07b8f9919360e840ac8b731f2e122c11081e10a622e541bc900101de0c24185894d125a288407d882f035235ec1f08337057a28f40ee823a844303dc04680a702b23e5c240807d0ecd0566046801f014e03dc7cc8c9b001a00a40a0803f085e136c21d90b10b62377c1148aea81ef00340a080a70052023401f801f23ca0b2c64d815914e603d45b9855701ee07843b48c3115d614dc653853b085611446f68661027614d20acc08d007e00348f28adf00522ac40a08b090b82029c544815916e603b4510834f1729056600680a715120b7400f8adf00522ac40a08b090b822e541bc83a31282228c1af81230a1503de046801f007e00348f282cb02820882053c00d011a00fc00f80a71c7a03dc2cf801f007e029c046800d01ee118c0ac40f79c7a09d407b8e3d23ca14bc10dcfed1cbd029e006803f028209a405385a11a6d029e134800d15be00a4558814116121704539808d007e007c11b81590ea6326c1d087ab1f7e474c8448bef129a20bc1ee82bd014e38845b940a7814e136c26a821b0b621e4409b871484d300345754237902a05060068d84814f10ec21c91e5027a37b2006c08d007e007c18d80a7001a3e6464d85a5102a0e0c2df81e1028208a45b98f97200203bc185848109a6122c8f08585046e0744134827f04731c5c3c842378cbe077c6b14229803e3e641c185bf03c201f401f8029085e136c21a84d51b2e169c2d886e9194e00bc09a87150f221984167823704520c420a0c00d003e023418d8f99193616940538815070616fc0f0802900fa00fc78e85d716e63e5c80080ef06121204269858508d2011c0a085ab194e3e8c2f3871f02da08e20a0c04720d239dc0a08dd704731e4411c82fb04d5176e5c788a524122d022ebcf99193620541c185bf00fa00a421784db0b0a365c2d385b10dd200646538fa320d204d43d781b71dee0d0417d8117045a38ea2dfc07d08761d9c2408f968b4b007c046831b001a14c22d0d2651029167e3a988148a9f1a9433f40a78f46029a298cf99214a326a053c7fd014e2ffa07bc4df165d029e18d808d1afe10ec3b08b73203a023400f831b08762dcc03e803f13a2029c07b87e1169d029e21d855516e61d843fe807d01d215bc05386c90cfd0c6e046803f003e05f4298831b0a9e162e1e583288b0b00a42c584268a9f153c298801f007e02340be831b12e60ca4860819716e610fc2a58c508a9f14c400f803f011a05f418d802920461d5c0cb818d032620546a48b730aae16c42d5858b0912179c0b68f5f200a153c0258c1d022d153e1038e1c86371e8c18d87fd17fd152e0768df48a7f0d2c11d431b803e00fc046853102fa0c6c811453b8052142421f858b0f56198400e8fa903d114de07a8b7305963a4488b8d9d0cc20fe429aceb11cbd14c6046801f007e05f417c80f505963074187438185fa381a1a1cc3b14c10b2e0cb81930a162dca124d0031fda2dcc1e88f07200905f6009817c82b3023401f801f121e0d0c0be408d8052023412482cb11e61d5c0ac838111ee20520acc08d0492007c01482cb11e6408c86083a10eae2a245618ab115be00fc8f28445032e063453982dd11ee2c2440a8d890b8214c444c8b950d0219fc604894703e610f451088d7190a307c18b832101620562165c249011a007c1658535102a0e0e247875d08ce16c409a89c88703123c5ae921b1332350c34041fb870207ec1c14535811a14d4165801f06521eac5914535803e)) (q (ReplayFast.packedGroup 6 0x3457e87ff16122014581918d1f7d04ee01580cb8d562baa01bc01f0056479457e800d0c2620143ff8b0316121bdc01b81590596048c2ba8191027604f45b98a89200a40641e88a72806f00ac57e800d0ffe2c244028b030dee00a4558801f0c262b0c2878203151237cc4a3803715ea1da43279238806f00ac00687ff16122bf44028b030dee00a41018a891be6252447c8947112625041bc8ab11586143c00f91e502e627fc4e789930c26032c9088723047628f4163877904920b5c44991ef1a62195c01b424980563efa01bc32b1a4600dc17784ef09d602dc595423b879608348058feb1442296416b89d28197198c015800d0ffe2c2457e880516061bdc0148df3129a20bc4a089471136224c5588ac30a1e032c7df42038056007c25b91e483ef0034309820283131bec37e88368263003430990d08057007c0068805005605640c48afb02623e7400686130b7e05f458d82cb032204ec5378b7307a24012098c00d100a2bec0ac8613027e04f40be80f703da04c20c4c02b003e06240ac800d100a184c0fb81e10aea05f47cc8531193638fc0fc85670c8a01248af84db16e60c241858fe1046f2e243d941f9801a184c871842683ef056400686130b7e05f4165819102762e845b9856b200a0f44628418980560034309801f02b204f40be813f03da03dc0c4880503ee117a0f6c00d0c2607b20fbc00d011a107426d842f22be16cc62b894717fa30ec54c868d188503de21d8d7f07860232015c00d100a00ac3db832f06760c9419c8a57143e29c451d81f9098e2ba201bc2d723de0bbc05b8f00805700ac0068805003e1edc19c8415006e01f400686130ec227443d98c3b0d162ec451b8fcf145900de00686130f6e0c5c01b88050ed203dc7ff8982806f0ce419d832f0f661a2c0fb80370fea0f2c7d941f7864a07dc58942298dfe37e20fcc7ab17fd00ae0068805162e00ac00686130ec238f403e880503f2192432287b7062e3f5c74e8325234a29c4022834283f30034309802b0ec238f43db8b13234a007c03e90bb209a1d8400686130ff20b4c10381dd0d161adc0e88b4906d216b20fbc7ab14d500ae00f84b70055062600688050ffe06240fc41ed9c7a137c27191cd22bd062600687ff100a10340c487f515da07b48aa8a3e83db131c7f58a231782296a0c4c40d160a2bb423d8ec7147d029e16381f70b8a0f8a047c13f0f9500fe37b800d0c262e3c4898c571d6a26a200fc07b001a184c40287ff003e029c57e8b0916061bdc0ac8123007e2a246f99019129229cc48b83c92466234415b8af51e0e26a42388d96807f007c0ac800d0ffe029c584880516062bf437b80291562184c1e2851b007e023c09b8c9b15ea251c4a48e3f0e46193c46b889317fa23e448b8a211f1a26f436d8375147a11c47ef915f0e3a343c52c85b3239a274c05e841d0f2e14ac6218aeb02d30ff4345866082b3003430985ab0a164762047c0a714e600344028b030ffe2c2457e801f00f6184c1e2851b16da326c57a808d0c9e107401f894717fa2d0c6218a3d0d1e023c54f40a7803e00344028613014e38fc1e488d11f3a287c5ff87ab1782295a09ac1351609029e00f800d100a029c07b807b00fe00343098c65144e2e842b58c50826b2c7c57b40a7801a2014309851b014e2bec098d235163e2bc2053c00d100a1ffc309851b003e029c5798a7118c61a2c5888695153a28ec3d583c519360ab452b8bc1143e011456c40a7801a20143ff86130a3601ec00f83c516da023420e8131026a1a3462180a7120d04d600686130a3630ba098ca7515ee3de4582408d801a184c5b992270aa9007e014800d100a007c0468131026a05640448a5882b314a42864135801a184c91982b7079201ec03f828482630034309808d24660adc15987230792007c3ff880500f62db477c8373069a0c5c7a587b715fa2bd45848b0314b228f437b8bdc811b007c014800d0ffe20140468ab115fa2b0c5398af516122c0c287864f0dee04c454482dd1bc637ca098c01f011a2bd457e800d100a2c0c39287ff16121bdc3278a7300522ac4309803f1f1a251c4a48d27122e0b5436d8a5908e2410c1c940f7985e2c6c7c840a7971e00fa046c00d003e2014208403f801a184c62b8cbf0b660dd449a401f801a01ec03f861306a90036006879d001a007c0148021014e1d5c8118801011a046401f81051bbe3ae407b85ab0aae04c43e4868081ef00a40068119007e007c01080a720461d5c0468801020a377c07b86b30d0216ac098cca71452350c3764105888a123c66b8a010ed503de014800d003e008405387570232408c86080f7087a3d42053c00d0f3a029a07dc3791de238dc3ec40f7805204644e88020814f00a40068021003e029c07d82cb01ee092409a40fb81f61fd4082808d001a200405380290232008400f8f1d1e3e056409885b30b5606440c48ad7064e22640b485830f421f040b6ccb3023505a68a9913d03da17043b28a2282b301f40ac8a271ece37b20acc6b3085a19ec7d04131801a200400f8029011a3c7c78e810520f2029c03e8119004204c45138ded024606243d087c10f7e32cc08d8a8110121f3480c88d712061542098c6b3085a1efc232410581f61fd40068801014e01f404680290232008401f801f1e3a04d408285b30b563674098814187f2) (ReplayFast.packedGroup 6 0x34386870f1eee3df43794033806600d477089aa854b1fa415287ec86630f2c0094329808a3b8a145c28b05a10c9613f823c80e3141c361846c8027004c03891e486431fac67e8e08811f39642ff8d00802f0b5404740158bd63152009c015002e004c3ce88ae850b15f414241e1875e0c6416a81e0863717fc61942858d7e373a038c017002a004c3db8b1b06720cbc03889328053146401440e995c207e4142403b81da03a40b5803a86272ecc5f7430b8aa606641c343099f161a12127cb1d08720834355824f08f63c1c48483d113aa2f22175c4e308d907b623b87390db5079e4f8800d140905565c788d50a2238bc3e9852504fa05542548833104a015442888c112360c2418580c105d6079c0f688e68617001c202430991aa144429284a911c60ffc38181e70182026404b88e70da619b20f3c8d50a4a12a46a681e710310c162fa85eb14ee0034533430190562f0a17cc9e512da26ac5058a4314c6352c05e866b1c5a046453342d395de003456542cb9f6e3cb215ccab9158a16dc55b429396ea3b5a142ca2314ea2c3456981a90bde316476b42758bea2e9a124cd41001a04ee124813b154509b669f8f57221d09ae4af8ab684d30ebc53342498276327211dca1318722ae210ec61b0ad2155a066c0eb035a033408b42039b8e3c541b641fd968a2ac20fcccbd15a62b842da8ab283ef3434188830f0c36185c03941ed8caa1c0a0f3c2d90e06195c47341e187120cc20eec291092906d66a1869e82fb06640ac4179885a102c2344131880e005c214813082b318bc006863280870034021413b8a22143c55b413189f611a208ac1dd040a08fa087cc95041a3c2a082c2e91e9103de07490050d1103962ab80ed02f9032e1c482c71c2a0f72053c32d071216e444a408f865a0ebc611808d9136054a044ca891dea296201bc79f004100ae0bc8177060100a632a88e6803f190c6e6400d801a200c00686130052007c046802b0eba123c05387ff046620140ac8037011203dc52c4037803e023401580a7151200343ae87ff1612184c03f813b129a20bc3fc807d079a201458183a1020a11ec51e8175244100ae046800d0ffe0454014801f0c2600ac01b808f026100ae046800d0ffe2c2408a8a89003e29cc1d182dd021e479406580e5005607dc06c80ed1132301c1918a2081cb003404687ff022a032c01481308197043c00687ff022a007c30990231bbe3ae40658e631741032e046800d0ffe04545448b09100a2c0c539801f05ba0e8c3ab81f711663bc451e8899021e184c8118ddf218247945618c091442032c34081f3040e3a1c4b580e514b1032e04680ca821f023400687ff022a2a2453982dd07462c2401488051606007c309807b0ebe1fe40fb8073055622644598ef1147a06d40f081e70056036460383170646233c5108045021e109a0f3ca7315122b0c0448c0914b2288429f81e715d506d6046800d0ffe04545448b09100a2c0c00f82dd07461d7c0fb88b31de228f430987f900f601cc10e4115811a007c0fe8d36811b007c00688050ffe023403e807f014e391c1e6811508be0034309807f0eba041423d9155147505660068613124d04ee09d8df2829f13f465241159632045209dc6f519b1045600f808d001a20143ff8115003e023400686130eba08cc3ff88050f6e03dc8fd411580fe029c03e800d0c261d7472383cd020a11ec7e784530f6503de3d59214814f123c3ae800d0c262d7c8f185b1238e47f2046c00d100a007c30982f9007e023428f80a70f6e0cbc19d8a5708c2287a053c01720c1023e0068613007e00dc01580f502f9023600f82f916320232038cf2d00e20452046c00d0c2600fc01b87b70a7247ea01fc75f246500de81183c9088900ae006861317422dcc2b386451d6e10fa00fc03700562bf400688050ffe2c0c58486f7003e00fc0f68a890b7e37cc57a81f91292191448b921d22bd00fe00f815900562bf400687ff16122014581803700fa184c298813f011a03dc20e842f15ea2a7c01f868f120e310a00fc02b15fa00343ff8b09100a2c0c37b808f15ea1c940538a73003e28f434882c7137a1db464c892515120dd448989f5048a280a00fc02b0052023c00f813181123ef200fc02b15fa00dc006880516061ffc5848ac3011e2bd437b8725014e29cc00f8949122e280c122894717fa30a454f861307862db45758b81040a48a200fc02b001a1ffc5848afd100a2c0c37b803700fa007c8c68c571be629642d98a89067e42ec583904c814f00ac0148ab115fa00344028b030ffe2c24561808f15ea029c16a8fbe814f1c94327850f0dee212c48a89470261023e0158afd001a1ffc584880516061bdc01b86130ec21fe41d0808f07862a246f9894d105e029c51e81751f79029e3b0847b15d5023e0068613006e1d843fc802b100a1ffc03e801f0052429453980a70976023c169867f17ca1a0414881b509aa07cc0e581cf02760b5452c87ab0e32105c728902b07260a4a09dc02b001a29cc51e83210c2600dc3b087f907420bfc44c8b8f0405023e01b84bb001a184c3b087f9214a00ac047892c814f00ac5398ac30276029c16a8248814f00ac0068a73147a0c8430980370ec21fe41d08805160600a42608ab113fe273c31a8203128e253446b889b105e0c0417f8b4d029e037c05342038056))) (q (q (ReplayFast.packedGroup 6 0x3edc3578c951716065c00984110556227402b84570f211c3e3db83390dd203ac5d4832f14a11ba619d8a188c631894310801289a31c5c26882e90c6a267a268c71715de1ba455d84d102122b2a268c4d10c620cb450c46e98c6a40f47a185c10c1918c62688a191a5218363cf8aa889a325fc2bd8a6b10021834577413b81fe27dc4c389c512fe1dbc09d8a6b101a2b5c3cf88011552008481d8aef1596134476b413b82761ec43cf8aa900422b2c2dc87170c6219d61c48fbe8c632bbc1ad80d70bd234342c2457b901a200431843058b72055209dcae520822b9c37d86fd13ee27142c085710af6160c56b903b15762aa40108a970e1e143c2108acb0dd204ec58088dd11c2026446a88e3121637ac2cc83050d9e071433a4717900225fa389c6cf0b311c4600687a1023201044cf820e8e1f17d4224800d15dd1c36208861f01e51c2e21c843b01ea05ac07946f9868a1be2222c5590aaa03b4222403b887210ec01d46f981de2e2a09dc13b10d2222c374c44924190ce651b833906563d2457546e78dce064400c46e7a2b206440a146e597721cfc70b46e18d56010a36fc6051db51b261c48e2e8a972eac219854b16691afe05e86128d431a743be41e9839607a234fc6070e651a66219911489a305544a9429989a20a6441f44f9880a22f427c469387663242343c7351b51083e1078265151118c63cf8349040215c40778d030042156468684e1033618c233dc0f30ab9055646a81551c5919de1a280598ade01622fdc6df0dc21cac39485fa8cdb15ac686430580460c12046c319011919ae3f388ec8ccb0b5440340cb8656032a2bac1950ae91216196848483db193c0f642ad8eae2f92050c2ad01410a8e09c82a2827f00347d541338eae1baa03ac13300e904e609c807481e703cc03a40c5818a01d2064c0c900e9031e063807481a704fc03a4093812601d200dc01b01a5050e00d8142828b006c0a240198032050a07cc01901f1192e1e580728ab710bc2b7855a8c7b16d483742f985f22992319cad315c217ac5624627865a262200ac5170029173e5078a170b9e344a1b2c3651619188e0cf83e48bc7325c60645db8bfe3f322e7ca170bde28522d0c5c117ed151e2ab855d0ace10fa285c40b15191006009875917c90eee5f78f4883ef03bc0fb43278a76254a046c08d1d0d0c162cd859902960fac59f428b8f3a2ba2100c3490ae23434590820112ee0a2a100c571164210ec686819b04010a2e802855307a109d60cd88f084bf1acc2a84243848608fc04082a905a20a2c02f86f11eee097a0b6c4110d05044e534830514c904263cf8041804204240b680410e46044c13a404180420034454822100821e6c325880d064d09d635a8551001a2f94340867f040e10b403a83bb0c2a151a0b6c0210d6a189c0898bb1001a010401086b5021205b400982750c461e84313879b001a244433f87cb083a048c20042758d6a0d442c0861105221f2c2d386e920d2481a0b6c10906a2008435a800d00fa09d42c0880d036218543d085cf0a1606440b64275801a0084084865b0c4e1ad4020879b0f422bbc13a85e90c7a268213ac07d001a2bbc13686810cfe07cc20e843d07f2100409185a90b66178c2d0895512a6226c5c789fb04ea48122d0caef04da1682200c26d0bb6237420046278212008400680410f361c8c313880d082218cc325465b8ae203b4734464b95de2f5431ec953171e4824576463386a218be0758b8a8c4f0084110800d008222a4193c79b17aa0c9c4a945518aa22eaa084c7a10c4e0034020880d021118a600688a88c4f1e6c83c800d00822bb457784431ec22a02311c79b001a204a1ddc01b00fa0eea30fc4390cfd184e65e8ebc8c1b0ed46bb45f7869a166a2f9cbf71431177e2dc898880df490c0378a428bbb311471745d7960a288c5708c61154117165118a7514b62b84559923d151516fe3ae875f002516b609783728b4b405c50c453da0d614f22d1ca650a2e299a2d0cad7175a2aea057c0af00e9162e0b1836c8b0b259456545518ada1acc2198dad0a971394229453f950243e486283791d3114ee5c788e30fae166c1ba812306dd0c26184867e8a73292c67685f5001a297229bc287059d14d644d8c868a670b3c3c84531889e40d2294c61d0a5114be06c808e8a53187c009451f89c206640094519841a1ac433b450d868a402227dcc451be113be3a4874b002512ee6dc87d2896f16e456544b38dda1bcc2598492890b0e2476043d5877e386a1b8c5111595064e1b8836b03260f52240c72d1cfd0f161e383c5002511de3168012840732cc101403d956a2a9c552803d1df902d62888e2d0a4a3b3c05d80b51c61119e2db8db919510c967f0807b1275076e0ed832522451026216840908c9118e584916b1615117e2aa861708a7156418585548317062c326444581aa0e1a03cc4b31eee111203bc19b18fd01d603a807900ee004a222c6e50cfd10ae3a287070f2212b43754427963629da20bc20d0d6227f220acab10b722b42208c7510e9e004a206c4311385101e358821687ff2c2406b8b0a87c70d0468143838e9a35221aac57f008a01c21a7c5111e1102b61e483cb015a004a1a6c8b9128101660228d0d01de01640c78f18868711ec127820d163a2d5c0cb8310806b003401a86ed0dd63df402f8f76806b) (ReplayFast.packedGroup 6 0x15de2888d5288871f9c3ce84428adb1074661456395ca2b9c3928ae88a8b178c62b453f928e252c46b8901007a0dc4293453d8d6a040c3a289110c62347c00944d18f3a40ea190c6b717d10afe19582bf07621cf419044778dbe20fc39d89a28883030c00290a8886717f43008842881334ec2b784331b1e1aa4076855509ca3fea0b2c11d02ca376a1b7cf4918a2296218ec119041d0c1e2de883685571cc46b7427586ea0dfc1b5820e82ab0ddc18e40b58b7202d209dd179041d00e635a8bb0805316dc28b84670dae3c22007c00f00522bac01c813b143100e60148aeb0c1a00a4575800f0a420084565897f101a0aaa014c00f00b209d40aa803915de0034565830715ae16dc5ef8a51177e28641a58029152e01144bf86c301fa09641e1853d218a13fc4a3846d11be1074217835b9cd62aea13ac15517be29445df8a1900522a5c4bf80fd069601143618259022a1184009830f09fe42bc214846c82ab00e4577800d15960c1c56b85b717be29445df8a19069600a454b897f130e1dbc2bc856f04ea2aa455d85e916361fdc53589c513ee0c3c0aa80d911ba34aa13ac03915de0c1c56b8bdf14a225fc0148a97001e41041a585790ade2aa455d82751636234c5358a810786496a183c97f007220145774059867202aa01cc03915522efc50c8029152e003c4bf87b30f6e2c6c3458fc5062e0cbc5358a5106022b5c6c6805915750c0602281150a0e15fc422846f07ea031c857811c807300e43db429385b20762132c61b1e0505ee1d9817a8053111c00780290b122baa01cc32f0f5a2942014c293159600e413287a100521444306402994d629441c48a19001e4104014860c85a73a9c3eb42ab8d7e3d2201cc039157625fc2bd87a114a20a4c5658a190f3e3afc5544293801e00da01cc0391e9109d62fa85eb05a500e613a803908420a4c56b871715de40f4084873915950a4e406897e84eb111c0078aff0072003c820897f10022034577835b06022b5a132c00f0275066e31584768073003c572402985aa2e4c01c400f80522bac3cf802915d625fc4068ad7001e29ac0cd8aef15521e843888f6f15960a4c4a0419b92fe00a44008aea805303f4007c02904ea28dc19c836f12fe1ab4007867f12fe1e84528827504ca2aec0cd8aef083a203456b903d133e1ce41078acb050b1e7c08c4275801e0aaa0cdc97f04ea0f2c1e4801310022bac0cd87b684eb25fc400802915d62f7c5288feb050909961328307005225fc13a8d39062a0c3438583170d5a1ac457587b9146d09d613280f5061e1f0413280f5062a083451b830f062e0dbc014426584ea0c1c3e7843b0812004c1e583c10882083419c84d115ae099440844d181ea08745e74441801e1a02204c00f042a1a0413ac97f0d6209d43568aea84cb1e8413284d114a10fa630b861b00250dbe3dc8aea860f25fc00783071dba2baa183c97f001e09d4358820d0d0509d61428028801f25fc0078274850b28dc19c87b8801f25fc208800f157603d410087a11432294410e8ad709a2083c1e083150cfa156446c85631551003e183897f050a1e84528874d15de1c8c56b903d181e25544a9895911ae237c480913f0f3e2b5c2a0897f0ede2aa4388850f0b8216845cd800f02aa2b2a183c97f101a0a164bf827588221c3c575419b92fe1d3c7378338805325fc54b802902db1d3c2064029952e15142b68abb0e3e25fc3578029085a19fc1c387230e9a2bbc0cd87a1101a2b5c81e899f181e083c4a9895907822e3c480830f069228647b781a9155218ec2bb84e9081100a64bf8a970d5e00a40b684110882004a0b6c71f02da011c50c827514a20c1c1428bc115d50a164bf828504ca134456b430792fe1abc60c83c1054509d63d0819b8e1a2baa0b6c97f0d5e30642a2816d018e0d0418790cb04e905b64bf854502da29440cd830f06922f7c575419b8e3e25fc357819b04ea0f2c8dd4275882201cc341416d82da31c4187416d8d5e30640b68315042a0a8c009416d860e0f040b64029952e15142b68abb0e3e0ce451b897f0d5e1bd439687330a0e09d41a08a5103360f4418a8093042a19f40098791100a0af41678aef04fe0a24014813906dd00a61c48ae7138a261c4fb8a8121f214fc37d815305ae38244498ba31166331401481d6833725fc2bf85070d5e1bd41f483c103350fa620883e90025066e1d08a51071206c40cd83cb0c9a2bbc2d991651dbe25044518ae715021b44831427592fe1ccc2bf85070a8a1c7c19c86af0dea0c3c188867d00e6192c3c8827503620f0457782bd0c9a16cc29f47338a8a1c7c19c897f0d5e2b5c5e787a10692294418784d111e20f04107472d952e1c7c19c8a190e5a2f3c2b68abb15ae1e84528879f0e651ce628b85b717f6150a399caa90a1e170418985a08e5b25fc38f8339101a2f3a386c71f06721eda2a2c56d0e3e0ce44bf86af0e1a1074218842d0e5a30ac3db8aeb0f42294440680d915762b5c0be8ded159617ac28b85b717f61512396c0eb02d642ba386c56d0e3e0ce44bf86af0e1a03ac023867f0e461d3406c8abb12fe1cb41428bce8e5b2bbc04787b715962bac3cf87108e1b25fc20889c28adb25fc3578433183215b407a870c8adb10cc69e8a190ab215b45df8aea8e3f25fc37a8057068e1c6660e8aea855739bc4bf4057841a)) (q (ReplayFast.packedGroup 6 0x2e3c1bf87d71dde12ac2f9804d114a0b5c426885110c220941398d8315de0d841dc85930259041e448837f18f20144083833515d5041e16b88e7171e3bbc00786cb11220dfc17987d702ae12ac052802318f2019c2f98051009a22941748aeb138a2bbc6f090eb04e6360c673841706c22b9404b86530ca22084411886710a2222408381c99c5e030a052c067112201446008b0280cf014402688a511222e3c1bf82d71dde1f5c65f838f0956019c29080a50b7a072463c82f30046209441d88511112110419a8d60839302944528b8f06fe17cc3b78cbf071e1f5c77784ab009a16f4012883b111217ec2c9887900ce0b5c4738963053e35ca052c0670a422e3c1bf85f30fae3bbc255838f009a224417480a5039200940fd821f0666267c662835f8c6a35c20fdc0a503922e3c1bf87d7071e32fc45283b6814b01446b08067971e01340288601132617cc3b78ab103f622044308c4d161617d41bf87d71dde229444882d7053e02941798523016e019c473810706bd18062fa8b8f0be61dbc1c7837f197e1f5c45281c90c022ad414f83b7814a053488685fb037e386444240a5804a2e3c777837f0fae12ac1c78cbf009a229416b88251076079c43388791112239c0ec85fb014a0eda300c1c9004a2e3c777837f0fae12ac1c78cbf009a229444882d7189a07ec41d8861110221e42fd806705de0ccc0ec8005076f06fc8a54067971e31341bf87d71dde229416b8523016e239c096817f00cd07265c7837f0be61f5c77784ab071e32fc02688a511220b5c1748c7905e60c5c19a802302ae339c412883b106e219c42888890882148c05b88e700ce0e8408389d7214232547258af8820f0edc1dc81c9020d019e8318bbd00ce07222facb8f06fe01442f9876f0fae3bbc255838f197e0134452889105ae163471785bd082a2ad44bc89b7104a20ec41b885111120a7c2b18c7905e60cd42204563971e0dfc3eb85bd1dde12ac02688a505ae158c2fa45fb86fe0b5c1af910d053a34ca2f9cbdf0be517d60f388e68be72e3c1bf80510fae00346b0841480d301345c7837f1dde1f5c2de80690311176e5c78eef0d961ea4007406989560134452837f05ae01a42b188e680d3195c37e8068896f12dc55445d7939e264c59545918e8e1bb2034c8a51a161b5403445638b2614740df910c87a700345c7837f0fae1f3c0fc87a912f501a6092836080a3014440180690f3a2e3c56b8d1d1595079e13d8fef12c501463ce805115dd01960348051171e0dfc0328ad51c5e2ad2032c069171e1f3c401806480d30144314406780d204b2032c1f918a5018e5c78bef114a0ea45de814d166e12ac16b805311ce18d42c985cc80a301446de8b8f1c4e20346ac4051971e2fbc45283a9177a053459b84ab20c60b5c6c1804d11220dfc0288023012e20ec41b883310f22224427886100c631e419680c31f0a148c09680690392239a031c1bf03b22fbc0a683a905d20d6410f915b231a05d469988b100d21cd45ba812d0b221fba028c2ef05e60cac01281bf009f20ec2b1404d80a201340328067009e018c1e981e70f5227b20f3cb8f18a6079c18fc98f13fd079e2dc89f10b8227cc448837f05ae2f044ed81e70a1e148c4f782ef1c7e0c7c4f241e783ce277c16b837f0b722e3c77786f50f6227c444888d50bae02dc17981d313ee1b8468b86608baf0b5c4738b8f1dde0194031804d114a175c4328885025a072488645d785ae239c027889110ee258c60041e7971e16e40f38eef00ca018c02688a511220dfc16b833307520bbc8318bbd016e148c09688e710ce221c0e445a5844200822d0c345185515ee4548a4106662c2a2b1c87903b11516412883710ce207c1f58dfc8a0745dc8b0830e84d31fa413487ea86cb288c1b28a75158a1fac06d8955011e226c5698c09063909a62ed826889f7140c207846e89bf30941fe863713962b3a233c20f07df0dfc702430b81da0872170c6ed0de2137c24942df8b72082e2ff80d682cb0dac1e083bf002502b61d7894f231900a60148443100622a2014c16500521b12042c0ad1ed100a66ac8f250f9e00a43ce9078805302143d08f25111e00340b2879d15961124393802915cd021679287cf102602142b187bd0e463d645f287c107963d943fc40dd815a3faa042c1650ac60a2c22187bd111e003410587fb0f3e1e747a4824903f241e455d8aed0cc61f4c4a5890115ae021406e8df1153625d416f8a6081bb26044df8acd14ce1bdc391857b05aa251c4a4884b1136237c48b86570dae1b646ae867f0bf6107406e42df8bd632a40148467128e0b8416f88df07de150a105c88f0ff6158c0b2879f0442110c124888f001a0a2c6ac81f904160c2c3ce8ae6861707e41858a2f146228cc51f84fb1d490c2e27a82c70d3a0c2c5628ad30c6637c447d88ff11c623e42cc86cf0d410c2e37b854484172a6c4d989eb151e2a445498aa10e561ca459385eb0dee3a9425d894b08f211cc480863d107e22ea0b2c79d08862bbc3e087bd0f7e158c7a4879b0e4619fc21d88410d021e7c145800d1006178c0cd830b0416012c2d08165023d16860fc90790bae2b2c56b85a50b41178e33f843b0aae1fe40cb88f086e30dc42f945d791aa235c47d89470fa6175a2d0cab31422473c6f440fb8dee03ea2b1c79d0ac515ee5f7918d1361) (q (ReplayFast.packedGroup 6 0x226c77682f914e900ce107826d190600cc53a8a23156605545624033809e014444c924f1dfe00cc4b69121141501a61b2809b12a62e3c028831d018500e601681030d6a10e421d85510026012401c804d043a03c410387c11fc1013611080150f361e843cf86b50aa201240378f490f3a22a4081803d0232013464185c522c6081c0ed84d1176a0b446a3403d83f203a4798894b0a7e240401e80bd0b9d0136078806f0232446c64185c522c602bc26880b11c0900e6081801304421e7c3cd80150d6a1d144fe820701e2087401c81190c4a14f488d83cf205e231c2f340398f3603c410e87450f4201bc3cf81f901d2033c3cf87a11e921e6c7a98195015e02c41018c8308cd00b620e8221002a040c35a8351005a013434081f3040e00e440680690c3e3f9c2b8865b01da155c0ca818f015e047c0628231139210ac7bb40698f361e7c45480690f3e3d240a6889911ba3bb408981f0829b1e7c7a48b8f00a22fbc1078285197900e67a4879d115200e4096894711363bb4535412d8f361e7c3d08f490f3a1ec406d8119041e09b47e1805111323a1c53540db81862b4c53a8ac505aa0c6418d403980723f9a026c41d0f361e7c3d08f490f3a22a439187450eb2004c01c843d013625544a988df171e22940268119041e09b40288069180a47040918b7e809b0134061c4b71e61026e134811917a901a686a866a80731e6c076821d102500b61a886b5008a10b4218802d0e8a19f4192402d808a0d442c186b5020610048eb879f0f421e6c3ce80150d02081c7b58b63023a06b40d8820310262724667839b0dda0ca4738878e802b040c35a800d10061d5c01c867f0d0210740f9820701861fec00a879f06a22004034879d1e921e8406d809b005a07bc37640db841e1f9c124800d100607e457680511576226406d8fd10225041e2a188df15ae23f461a8a9680d3005435a875706a220043cf87fb0206030c401800d0f621e747a487a10f7e01a47e18abb0fce092400681f90eae19fc20e844901b7150c46e88df171e23f486c83891c5e2b2a034c0450802026c8eb802d0e35005635a87570ff6040c01c8681018607cc33f841d100600340968015158a2b845698a75020e1e8452d4015825a200c35a8757007219fc20e868103e6040c061800d002a2b2455b826b14ce01a43d08a4c80d306a444f80690bd20e848114015825a200c35a87570072040c061800d002a168c0898a690b6e06a431c88fb171e238c2cc847119521bd40994015825a200c35a810301860c8c00a8ab90a2e1ad408187570d02030c4018ab9025a036c33f841d03e6152447288a11dc23d2200ac12d0646200c35a8103018616dc00a814d047617a4811880107422b046308a9108020f1c5c6820e829b16dc00a88fb171e2fbc3d08a4a825b200c35a87570cfe107408180c30ff600345098a17142a288c2f587a10e722822083c5eb113d030e3ab819b0f7e178a052c19b2041026e022824280d30c64332404f809e0c7a033c07500c1018e18685a10629013e02787b680af185c7884053841a3872027c04f065e2782027c7ab13ed01365698cc3158900162b386988007014417485f300a62c2c001899f0c6a22441bf82d70af60bbc02b8a4103aa217c4eb802500ce01345c78eef0fae12ac0ab88251bc223bc03480c30b9a195439b40038be601440298b0b05d2087c0318005229e000a002c063043e17cc0298057004a01344528b8f06fe0b5c5718b711dde1f5c13d84ab104a219c083804f000a06fc8f940638be6014c0288b0b11222e3c1bf82e90fae453c6624053825a018c5c7837f0fae2244174909719ce014c04d80a4825b018c5c7837f0fae224410f812d065e3312096c3a9020f015c4529063037e013a031cb8f00a23bbc1bf87d70956015c13d802500ce013445282d7139e0ea48318bbd037e053441d882510662464477810711ce3454027821f00c5041e13d86d50e05030e02b8025171e3bbc1bf87d7095609ec02688330be60b5c174806911ce267c68a835e809f015c5c78eef04f60dfc3eb84ab009a009402740a5998a000e16b804d00ae00945c7837f0fae3bbc25581e711ce09ec41d88890c6a229444882ef0a4635c40528593000626dc2ed91488137015c5c78eef04f60dfc3eb84ab004a019c02688a511220b5c1d48333177a0bbc6628de104e6148c04d40a580ae2e3c777827b06fe1f5c2558025009a158c183409b8b2635c202bc89105ae0dfc179802318f2019c02688a5171e3bbc3eb84ab02ae026c06188251bc2219c4288057066a239c36a835d06c205fc04b81c90259015e0268067171e0dfc3eb8eef0956224416b82f30046055c0618de1013617cc02888a51616015c53988e7076a07ea02bc5f300a22c2c4e7804d00ce2e3c1bf87d71dde12ac44882d705e6008c083815701863784419809b0dea029463c8317114a0ea41959063177a231451e824b012e2bd45d286bb1032015c1a183e719e909ce5c78eef114a0b5c47383a903f71b5483140c39122300416b88a5171e360c2f9805107522c2a04dc10711220b5c1bf82f3171e1f5c0ab8eef18f2014402688a50a46026c0fd82731b060d840bf8593025a219442780c3066a341a0fdc09b0a46055c2558023104a21446aa410791220b5c1bf82f3171e1f5c0ab802318f2041c291809b1aaa) (ReplayFast.packedGroup 6 0x17043ce8abb06520d7a01ec033022600342298d590f3a3d24041801110020a2c3de85110b8200f455d8a6b083a0b5433f8757001e0d7c79189471296235c46f890101e1020e7a4879d0106044c00684531ab215c405288010f7a2344176828b0bd209d41318a968107044c0068d590b8202140738571014a01fc03d8763056a0ac447888011fee12cc041828a81cf02143ce8113001a114c2888d590b82004440087f50f7a0a2c33f841d007902163ce8033022600346ac85c10a421f3c3598015001e31cc4a388d70d66160c400828b002a097c00687f50f8219fc340843100e60f1c0c68197041e046c5b1900701f5020e35a86a700520d7c64b868b0d4e020a019c11301ce1fdc0738085069200cc3de80d50a05039e01980850692044c07387610662140a073c113029638f40198fd51ab217041108101129624040734083801e020a073c085022620041458d590066080400885c1186a0f2c1d080e7145a032c255414b8ff2044a042c033022602140a5823b99b6066a0a5c1130066323c0424105887640742ae41018f3a4312042c1050226021400684531c5e1e7483e40858226052c6ac85c112962404008823b0c6e13a431c8113128e00cc27a800d08a6144446b852507fa237c0808acf141e107435980851f41098e2e085dd1869052e400828a81e32b3c5cd83f11e65030609280f08067044c0198011001a114c2888d590b821e747a480c1071238bc4a088a311721664238814b07420f0c3fa820f18f6418c789904082970c3c06c8e2f128e237c7268aba81831e743d080c106920d1c6ac85c11e6225344178a5107121c82019c14b0f3a3d24089800d1ab2170429087cf062600ca0a5c113069215c40778d0d1a060c44315864a8183200408940978a22251c4a0894b11ae22e448085270b3630e474280970181044e6ac88a90a423d24089820f0232114c2f785110b8214845f783891282035c5ba88b9054a1b7c2cc859b099a0724431812b0c25044e7a48d9b0ede044c6ac85c10a42019471389531282052c45c8f4905ae1e743d088a9133e128c42382210b4a410422986cb0bde16642cd8263054a0fcc09485f90ca606fc4c381e682971e842908511133e169422941138f3a044a095c097029604aa1ddc02918920d7a089cd59115214842e0811308fe114c08c83bb041e09b44a68b8f175a20bc5358abb05ba3cd450c8571170a0c647aa44ab8f42291a23fc113115217bc8d643bb8a421f5c08c87a122c5044e2e08953171e0eea00ac0150225091e23c8473048e0c7209cc13906d901060168040850b06ac0aa8870800b00140104113801a1d5c340867f086210b425982af08fd04265848afd16062bd43278725128500e644181c88023004401c405182c21b9a01cc79d089100de05b80bf063900463e7800d102622a4142820f0022044c25586c1006e1e8405780511132254c776803903e61c8c4fe8cf1021112ae14284ab041d0046142820f002212ae0068c4080231e7c110801084831b0c282846e847f08fc1438240890f302c0be8159031e047a23bc34519a9119e3d58aca86031b0c18043d582c20f52194c9471296235c46f832888a71e74565443387f210ca220c93d1e9d10d60d48c46886710d48bd441780fe01ec0ac4401837e21f40ff43e780fe1d8c7e942b991c6237207dca65158a28c455f82b901f50f2602a88c0877301fc3a98532876f0f0c4cd8bae86630f24198439b81b233e21b8c91108223d6400943659e8229721b0c01307820e5a1afc00f0fa5059e07781671f4d0b0639882c0868744bc3db43358dfa1bec096433395be2b0c81f85eb001a2b42194c90109bd0bae26c82ea83e307c443343259696041a191ca4b0a2e293218fc31902a6226c168431d83b604b218dc90712162e3c4ab8ed30dbe06b4096404f809e175a186c04f1bc1036e06d804f0a890c1e06d804f08650c1606d804f06090be606d804f08ed0aae06d804f05550a6602780db0531023606d804f0119075e02780db03ad02d606d804f0169078606d804f03c1005e02780db002d062602781888423013c10842f381b6013c39b400b81b6002a174c0db009e4482173c04f01b624aa168c0db009e145214fc0db009e370a13dc0db009e352a139c04f01b6182a135c0db009e248a092c0db009e04920a9c04f01b6054a134c0db009e1cea131c0db009e247a121c0db009e2d6210ec0db0a3907ee0278dd4830f013c0c341f181b620820f7c0db1035079e06d881e83b7036c40c41c981b6013c59441bf81b6013c42141ad809e036c41f415781b6013c413415581b6013c41c406d81b6013c036414d809e20ea02ac04f00a904be027881c825b013c419410781b6205a081c697178503c606d82e681db15fc6b140e9a26a2a2206dc0db0f3a271206dc9cf0f6e27143d5832f134d033e58787b2815f14e4527406f84c6096c09c812f090e0182034c07b00fa05940c9404d862a0c3c1a28e12807b041c55d40399672044c3f4403383f20dc2016c79b002a1e7c11087a11e921e7445481030d6a00b468c867f0eb2004c019855108a615a42b8803d009a189478e895080671ad4016867f0e461a140f98221002a1e7c454809b12a62e3c096402d8f3600543cf82210f423d243ce86b5005a00e403788a900d21c8c34081f300660a1406d894711ae))))) (q (q (q (ReplayFast.packedGroup 6 0x141e1830f062e1eec58442278786088409a8e3d0542004c29484e109ae089c1b5816101ee153c38a82b0844f001409a8e3d0a520a8400984d709c20f0c110830f062e2c2466582b11cae19fa110c3c3001a0884002800d078601fc08c82af1df20c5c3db8b08826b0a841e18227026a0b441cb82b306e50b4600686e700b6058464589f4826b001458483c3062a0c3c78283170ea61d8409a422785420f0c0068141039e089c18a414186d605041b9422785423d1c57b82b300261d4c1684019844e05bc2c58019175d0b460028b09160a00341e182011df20c5c58f42a185a203ac15042d187860c541688e3d0506065476242d1800a0f0c1878317062a2c2416882a3040a0f4451f8d9115ed0b461e1831505c21d3433e8b1d160a28fc0028b090d360b42185c6610f561102170c01d07860c3c18a807b04320d1415042d1800a414215ac6ed00ce1baa158c005061e0c5410c8235045e1e4440a40f7800a03dc3fc415782ae2482150c00516122efc51140c1814611e423980c08517083c061828b0f6e0a4619784c48517001456f8a2114b22c241968b8c85031edc0c6427d800a203a13bc00d018509d64d6800312a509b60e68280807300e4126426384c237bc03c84bc84bf212c2ce81c107e6079a113c4e509b21932110c3970dce016c0b0846a82df05bc1cf4201839e014465641f799521f541c48a4e800b1e6c0028bea83e301f403d8360831b22a4585418b88f211cc18e417787c60cc4077862b0ab5052e16d81e6829327d471e8261033505060b080188277065413b411f8f5a07e2016c6bd0059046e321879082330594028c05106e502361c4808d05aa42e2037cebb05c1019e130825b00de004c2418e7900cd030e061846708a62b441978a4c82270a84200410187d219b207dc3ad039103de294881481cf01441b540c388a61edc56840ad8cae07ba052c4110ee102168e9810880cb1d143c840418332062a01ec06d1159001e2bb8ab08003001c000803c80671f4c3eb8ed304fa12a4186403183560f92016c1e51ac900ae0d083b3116d00a61d7808c800b00146de401185220502002c7a1002220340024021836203ac08f4005805200440158f490f3a200c4548021006600c418580a5002600143e288f105da09d4042802c800b0044015803106160084052801300660014014804b0b023d2440185210f9e01940208245055e0acc05680f7023a2e841018453041e09b42dc8d04815b0044015803106160084052801300820abc014893d0f3a464c8a89163001e00b2052c617044d021637a800f0dda28dc535872322e901067a4806504ea00440158021006200cc2c0879d100622a4020802d0dea1bb4007402d8022200c3ea8b8f0f3a00c4019802b0b023d2401688a880831d6c020908080cb1484008802b006200cc3ce85811e92200c45483cf0232030c020cb8f005900c601480110f3a200c0188084806700ac01480110b021e7440188a9069207dc018813a804300ac145802901fe3d243ce85210022200c4548021146e114c2dc80c31282032c1d7896115ca2dd41d08a6b0902340c55d402d806629aa014c02b0022203414585210f3a00a422983510b023d2440188a900820194572802d0442110c57380ad14d50196755894116ea251c44d89870a22120455d81f705a229aa020c02b0022203414585210f3a00a422983510b02001440188a90dea003c0168ae5243e01044a08b7509021fa455d85e903ee15542ab912d1ce610cc1ca920280831e74290802908a616e4798402b9e921e74290802b0052114c28885b9143202f429388d721d100ae7a4879d0a42286451b80bd0056235c4498e2d08a604647b8820e80571e7451b85210022200c7a48947189a22d4453879d130e22a43648bef166e114c2e4800f02321b2c10790f905ae36ac6c1830c800b1e74008880d000900a60208020800b0044401802b041e22a47a481490056083c7a482d700221484014800508a6200c2be87a122c622a4717894711262e3c4e98a1900660d440fb8a6a80533d24290801110061e8401588a9041e01940428953005200842c289ac81370b5c13d832d004e37444be4085827622a2014c8a9044200b4014809a80570044015880d0f4200c600888031152148408c84530b7214443e78f3112822dd445c8abb0bfe393c73f83bb0b32166c1d0872308e2048c375836d106a3172015c011101a148400887a10232114c2dc857d100622a40158a5117de2e3c02b803314d60994018403385aa0ebc924402b802215f401586b30a9500ae7a485210232114c2dc84470022200c454863515d22fbc4a08b75129223e451b82c701962b9490f83b307621a444de8b6f035a1dec37f84f6802b130c266882880231e843ce8d59022600342298033002a00442a08a510a221704572898714d61c9c798831912e213244a38941129a02dc44d884b117220bc328865303de079c42a8865010a166c052802b075a3ff2052c0e31e5e04aa042c8550bda17c40e480e31acd020e45c82f08023044c00684531ab200443ce8abb14a214442e08e1f128e25044a588d711be22e4480852d0a4e37ac6a68e4d0b3618e46d980f102ee212c63d812b05b207c201ec3c90809005601980151ab21e843ce8c5a802b00f435985830a9600446ac8113007a1acc2c18033002a) (ReplayFast.packedGroup 6 0x5140b840a39afa01266278790806700cc00287fd1612288400680c30f522ac435f8fbe806700144c987470e0a1bac2388051001a1b2c3b780490f5207f455880830ffa2c2404888eb111a235c4a580332049020e35c800d0ade020c25684d31eee0fdc6ad86610f5624f2041c56f0f220a9c13f82cf008a11b4237842f07ed01263a387050dd61ff40248005153e11c400680c315860ccc28b808315ea2fcc15c8091800a00340618ac30a2e0ccc5848cab0b31020e2a786a50021012600287470e0a1bac6be8051048a00340248a730ffa2c2465580830336098405082af151203a43c8877107460de41ae86bb114e14d451e40838e8e1c1437587f90106100c10783c71dd2004c042c48d09b6480c2ae4083800a1d1c3fc87fd16120de453982dd07421f5c4a088a306ba091457580518e0a1642024c0050e8e003454f8adf01de1ff45848cab00921fe41988aeb0e0a380c3754049800a1ff458482fd0fce264c2f4819b0fee059c14a83e3147a29648e987d7188e0cac0248947034e068c45988fb1126342431b84ed035a055409688ab06f60ef41614049800a00345c7880519561f5a00ac005001a0f0c0248015010a01441008082810b00141e1800d00fe046415780838e323be2040c00f03ed0176002881480a30e5c04080e680930f0c1878317002a00f63db802d800a2baa00ccadb0f210056002802d13ea0f0c00a8315055e09b46568ccb175e048c1878317026a1ea43d58049100a017410682350cc20ff400c803d0f6e474a024c0050f5600b44fa83c3002a09141878317026a021401683c3002a0c544fa82af0092004c3b080f680930f0c00a8315005a27d465682af04ce017c00687a9175e0c3c18b81350fce01f409c813b0106125c71e82490cfa0fec1fe80a2805b0f0c00a8315005a073c1578367072d00b601680490f561c72016c049002a00b402883c3062a19e410a80f680a3001400a8049078600b411a805106e60584091830f062e0c5409a800d0fce15d40a08143043201fc15b8659093238f440a85e90c7e190c25f87a907260352016c04907860dcc0b08375002a0c3c18b8315026a0244085820d067e08ac2ba839f01ee198400984e509c60ff42ae80cb005a00143db8afd15862c0c57a8b67153d032e00687e70492028e3db80050145024602483c306e6048c00a831500a2024406585751e0a38f42f483c3002a0c3c18b81350fce1eac3d480d5849203e2065c005078600540248051061e0c5c09a800d0fce0f4418583fd0f5209243db80a395fa2c0c20a8b27156102461e1800d00fa01fc0a082190ec2035471e405187860dcc18a800d01060504028807f1afe0862041c57504362d42028c00507860c547828f9b1c7901261e1837302c20dd400a8315026a003438a80510092020c02e819b003a0f440e581411c82198403e855d0aae114421f4083800a04d400a805102c21c54402812306ea0f0c1878315001a01fc03d8573056e0aa410a81431c7a12642f480cb01221a2c35c878d0cb210fc0418341072612fc2d987b315be10d45104083800a00340618357187a32f43eb87b31282020c55840918f22198425a80a30122113c2ac40cb85ee1102051c4b508ba0242024c80507860c54024805d056e105c71e4049900a0f0c1b98123062a00340e58141032a390433083fd0091017610c874d0a9e1a9471e84e105063eca028c1610e2a2014091837507860c3c18a810b041a08d4115866107fa0064024c7a9007b003406187e7197a09243eb89471282235c45c852519d6166a00cc19b0aae38f42ae84510ea6142200ac3c3001a0054028836a802b001400c83c3001a020403f82b3055e0a9c71e8ef900920db400a8805082e03cc3d5855301de28741ab84970d760fec205865d16610056002800d0786006404082b3055e01241b683751df20c5c71e85e9048a04d41ac88150c320054596805c802b001418b829505fa003406187e7021a0d043d482490f6e2bf40848b03147a296420a80a30d021bdc065868b097600540bf803c821b001418b807b178e0f9c02ec7b702110126002800d0786006404082b31c7a0a9c157807f22b21b9c02e8497021a105c11d855301de1ea41fd865f0816197432c809100921e4411e82372161043600c800d02460f0c04082af1df20c5c1598e3d0bd204d43f388050c321ea46158249068203e63db80a3800a00340618afd1606474c20a85f7197d02061cb826700b61b9a00cc3c3001a020412e8018810340a40a040198f56028c2948e3d04ae00341e182011df20204075810d022200640094081848a028c4028529010238f40e68257001a0f0c1008ef9062e04d407c8005001a0f0c1008ef906ae00747a3876104363fe435583b7087a08f40b7845708b6010207cc005010b1edc04240a3800a04d407c8e3d014603d42cf8012814704d400683c304023be418b81bb01b21edc002800d0186264c57e8ac319560ccc56f851719d2237446f88e31fba166c2cc86fd0da6239c63780a3031503e6002800d0786080477c831701b2030c2f48199033603e41a087b7158632ac52c8bef128e237c6744135800a0f0c0068b09054204d471e8221028209740e7819b062a3be407c8341068a362a110c3c304420c541138e61072d089e1108227000a2c240858a3f07860c5410a8af70d2a)) (q (ReplayFast.packedGroup 6 0x292a050c043018601245278a55026a0cec50491fb19ce048c050914f194617bc4ac80d712020f6c31c40a18186012452a80150142237409c9165128222e45228a4f0186193c4b48a4b064602bc735925f0486166c21182e30df61bf4092413b949e0cf400a80a111ba1ecc3348e6a80e3010c038833d100a3a0a021d1fb00863e0a038ca4b23f6339c0618323067628240388a5d100a3dfa038ca550c9e39fc2ff89551252237c52380450afe330c20e80711f05010e09a833b141247ec6738123062e00348a7813b028640e40218045108a141c2bf8dcd08de184426d84e3051e435c2d4864d02ba01842078a508287292c5278d8d028329243d485d8827738fc09cc677207104d652d832f010504ce0778345062100160028d6a800f00140034123800a057a045c0050115047e0028332821300140844119800a059a027c005009d04460028462821b00141ff40d1800a0342044c0050111042e00290ce81f300146934043800a010a079c005152903a600291d281cf001484440d5800a4052065c0051749031e00283568157001456f40a9800a2bf2051c00506a5025e0028a72812300145814087800a2042042c0050f5d020e0028b0880f3001454f4077800a2b0a037c0051561019e0028a5880a30014510404d800a2bd200dc0051621006600286cb003620143fe8019009a2bac3f38249001a07e4061876f130e2bb45548ad708922f7c5df830511f618e431b87b707b61f5c4a38941012e235c45c884d204a166446484a707d611f2026c00500362bac3d6801b0bb1012652d85b7149d006600d88050032012402880fd15ca1ecc4ec8bbf0cee2862024c747009a012478b8005009200643fe880500360034033807907c601bc50b8adf067602aa037c005009200343a3801b100a1ff400c87f90bd2019c037807907c601dc5848a89089a288203cc00508b101be00680c3003620143fe801900de01e42db8aec80f3001456f8a35149e3f148b3406f900a1ff4006811e80cf0014863806700de32aa033c06700df46940554067800a2a2451e8087190d0126026804920d90136002801900361d1c0cd87f9009a019c009819700de40dc363406f8e8e0134024800d00de3ddc02f84ad0a6501be3a380490dd5019e00280190092006c3a3842f09b6135436386ef0f2209fc1dc404d8e8e066c3fc804d00ce0f1402487470dd6241403c40678e8e066c3fc806f0e8e1fe400c87fd100a006c00680c300ce157203cc4d30771019e1d080ef00b2019a03bc85701550136002874703361fe41d0801900921ff4402801b001a030c345878d0d8e01347748077206e03bc3d98067800a28f4510833700cd01de0cd87f900df01dc1e6404d800a1b1c345819b0ff20e8400690370aaa01dc2b785610372004c0fc85e109ce1234079915901520f343d98005130a12342418adf161228840d482d306ea01ba00cc0490e8e003403c8ee91bde00645a8819b1fce013471e84071da9006600280490e8e01e477482b51bde04cc23887fd100a003400c80111b6a1ac476a8217175e0dd40418b09195602441a687d681071d1c024813301060066002804900f237bc3a38ee902661ff4402800d081a2f8435789c3055a10b41e283f71eee04e43fc842b143a12b400c851f031e08c411787ad0482161c0638cae8107313c008c0110cfd01e6024813308e21d1c37687fd100a003403c8d43055e073c02f8f771a321a2c358821701061ecc04240a1971e0034061916316e229fc1e98a4e810b00140068b09151232ac048834d1729020e0cd8e450ff101e6002801b20a627f2024c00d0e120124041878700f227f46a18b5c81070014006801b100a1ff4024808315d62bb43db8abb065e2b94540844915ae29440a887ad1551020e00280490e121c1c3fe801b0e8e020c57580fd010a0014077800d0f5e15945f1819b0fee3ddc0da8314810b03bc00683e31dee1fdc6a186f31eee1572041c00500362bac5df8a1880cf001456f8b0915122e345104049999e006c3a3805100ce012407e406780a2006c07e8051100a1bd43fe801b0e8e00340618e3d078617a40418067128e237c3db8317061e03646748aba81071ff400d8aec80cf1f4c08f81f680a3001400d8aea809b098c4888012809338f40a483d5033500ce36180450afe373200dc8050e8e1c143758051001a00cc00d80490ffa3ba403380830f5602143fc836d09ba05f450e8f770a9e013428940858786144a041c7470e0a01243fe801b0066020c375406f82e201ba041c471001a030c3f387a90f5609240fc80830bd213740ac8cd30b320dd4475888d11ae252c3eb8780810738f46284049809200cc3a387ab16461fe2024c01b00661d1c38286eb00a2003426e841707ee39c46278660803700cc3a387050dd6014400d80831afa02140508048810b1d1c38280510dd60214041800d033639c43fc80a307ee004c33081970d4a41ea051c7470ff21c1402886eb010a136c85280ef0ab902165a88ee904c2004c0cd808480371c143a387fd0dd60144006801b0ff2100c05183c3078e0da41b1801303721ea424684db090615742f0806f1f1e05c2051c74700361fe41d087fd001a1eac145401b8e0a1d1c3fe80330dd60144006862d033618ac0dc82610142095405186b90f521e442f084ad0f56124c03083990036) (q (ReplayFast.packedGroup 6 0x6b40b283350726368c03340ef81061f9c7a1820f0216371c09e801304a60b240b28375021a1c8c00282150575035e2878bd10bfe3d0c107810b01ae0dd41c6833501de254c4718dfb0b3503be15282f881af17fc10587d7031e250202dc02d0302202c0078c890b66060405486f50106016c01480d70026054c402804d031a0014088810b020a03bc02886450aaa1074323864f052a1bec37e806f17a21bd40a3815b056633220adcf5b0c9e144437d86fd02c62e7c0ad83270fd1056e37e86030c0a01b40d68889066a37141c68ed3017606944a4894b02b6245c2cb86e282c71444483831b0c0614ea0a3cbd10d161ae433780790636180c63441058c8a155a06bc181001e16cc07a80d7100a013404180a9031a0014088810b062a07cc33a87d7128e2ff45bb8b9e81af003c07a817300f632240c086f5010616cc0548bd101ae051c0d78163066a06741d0810b020a083c0c6837904d23b7a06bc6a500b600a404185b3033e12e433087ab1f7e074c1368d0f0cda05940288627041d016e2d9863500be016c0cf866d00a2035c322826481af09dc0c6805f0106150403780a900260a540a9804d000a193c088810b04a60dac1ba828d0726035c76f87d700ce0ecc4a380bd065a09cc46b889317fa0bbc3cb84cf0cde05a429541538d4a0dc2014c16f02e20182007c02d012e07dc091800f04ee03cc054818d191201bc7e0806705aa2f4437e86fb01d2054c01481e1112634c471a80bf05e5003e0078fc2832709fc1648192845702d403c400f845606340078c8900de144404b80a917a208bc36687ab05ce019a117c00f04560634644806f0b721eac07980e91dbd08ae0eb8227900a060210cc3f91b490236041809717a206340a98e5b1126023210bc80b03010616402818c823304642b24181844e06340548217030208620a4c0ab00de16d4288804d00ee047c07c882d030a23f46168f33084210940a44219809a193c0168fc30f521eac13b806f01d202920c0c227031a09dc10b802d01561bd43d587a91f863efc03781d70b6e1444352874d01d207e45f78bb5128e074c0c041dd8092066425881dc82bf004c0b582ed043105560aa815f0fb506561518397087206440ca855c844f1f9c01687a3010d00e614e8038844309ac72d421b8f5201ba10bc217191201ba10bc2171f8508660698372842f085c3e78086842f02ac7e18fbf0f9e1e5c3ca8c7b04130b541078015012d080637181fd88e2066a0c7c8b90e2501a603d826d00d1057e0af87511eb1057e0c7815f002507e603380e7065639bc43a410586621d8411d810483ef1eac01641d781521bdc04841cf80ce073600687b68397458c71740a58a22378c717407380e602920dcc777094a1dea02bc057002506d60d981710c99036e2f580da834f17ac39c40cd868203320d1c05b1261067e2c685e4818716bc061419b8b4e030a0ccc5ab0185034e06980c2832f122c0614137826e030a09ec13d0185063e31280c282ff1854061417d8c22030a0bcc60f018505c62ea80c282df174c06141678ba2030a0b0c48f0185057e31080c282bb124406141598912030a0aac01d08720c2206dc5b501e1008e01180da82a30ebc18f409b86ee026a0a7c7950649052625084f8806f008c01b40ed81da1192013c3410601009601281d68017009c00540dd8d6e037208ac33f02290516354850a82871aa40bc41418d86096202bc56700ad04ee3a6877082732d845e84133a3f60132092c3f50a6102be022857f004202ba064c4111cdd02be106804502650036197800c80e3011435b80c8801b339c0918317067628240578071024a291c022800d02671adc5c580c9113a0b2a092cce7024601c46498a531876294452b841108f502be6738123041a47ec81c812319ce083419d8a09001b003452b8b1923f501c603891fb065e40e48fd832f067628240068f8280e3048c197833b141203ac6738317171501262d880c2801b230c006404387820c3a006c135008600648a7800d0afe15bc2bc8a4f015e292a006c071008600648a781230092291400683650752030c2f48e4f170e292c3368a4e80e3010c00c914f026a048c67386c304b201c452786770bb2292c3d480af9b1a2922024c0430032453c09a8ce7008a1b0c0918317015e293c33b8a4b090e14e46c68c0f175a292439183d707b2311c0248ce1018502be0218019229e048c67386c304b2011418b80a10042141c42281251496278c147842909c204e41d08e4f23c6030a006c043001a048c67386c304b2011418b813306ca17a468680af0042141c42289e308de10a426d823324ca331c20c4133826a254c0388b8f149e45942e0814081930834190823f1c863252038c1250246339c19d8a09008647ec18b895512a6256c46b8b8f105e324c52380450afe00844f1807100323dfa038c4fd067628242bf8ce7008a048c02180a1149604d418b914f00e2302c0a7846d07fa10a426d813316be42bc08e80b101922e64524413982460c5c27990af023a03241014133948a458c8b283a91be616cc37a864d04fa067c3c882bd07c104960918ce7067628248fd83171926291c022857f00e2008417589e280e31af45284043867628246738123008601c4050c66d07d2082409940438086030c09a833b141247ec67381230142324c52386770276) (ReplayFast.packedGroup 6 0x1bf43278bd1122a251c4aa81051da6317c3f587e9098201ac2658335041e061c3718881048a37141268165173e071c1ba89071122274c7df4025831a19b402880830df61bf45e8802500c625545b7810480c7144433680510c9e2f4446b8bfd1096018c1328555030a004c217822a80c716e45e8856701de01e2012c083031a1bec37e8bd1052a00943028603020a06b446b8335017638b2012c0830b7219d408640079016020c02682fd01522f442f4861907d205e40c68005194225544a98bfd171e238c3d4806f000e14442dc86c902220bc42cc83bf018214ec0e282a705664174345811a800300b410d8227031a01dc2878181001e0104016880b0106018c2f480a90df61bf402682fd17a2001467b8101194225544a988df171e244c8d38ed3066a062443d88c9004a1904000402591d201dc327876f17a21a8c4da9101158e07140ff81e70536027c047849e800301dc0268ca112aa237c8d380790d72141c05a8b6b043e32844aa88df234e01e44a98b8f1da6224c2878cf70df61bf417e8bd108da011c07f800108461eac03380e906560b6401b82db004a0bd2000cca112a62e3c769833510a6255446f91a70a1e33dc2a68001013e0ecc0704063808202a40c0800f00b600b440582fd100a063400280630f5201bc43a818d00ee020c37d86fd009a193c5e881010132040c03c40998106063443a80b5041e01dc37d86fd009a193c5e884470a0e1ae406b841d08461094076810507fa102c46b80f90132396c4a98b8f1da606240ad81e705b63efa0adc50f0376017c2dc85248133083c0c680830df61bf45e883b1076609ac0d68941066a2dd404c8e7f0376017a06bcbd1009a020c37e86fb00ee0634080850f0c9e2e7c0fa815b020a035c07c415b831a2f4404186fd0df604045cf81f50a1e181c67b80d781ae0002080c90b17fa255c72e810481af06341d983b10a1e020c37e864f17a2026419a8bc5035902660c683b30106172c1c68ed3041604344a48607122e066c01c91e880031bec37e8e5b182625544a9895b11ae2ff45c7882f173e3b4c111822503ea0cd470483dd107a1f4404c80010a5502d603b804d0c9e2f441bc83a918be25544a9895b17fa2e3c41787a900de03e476982e505c60cd40ed8ac708462e7c111822507b9018e0c680830f5201bc031807f041d018e03b87ab01d20b7c0cc813d0336018c02f819702163392031c20503be07441b4806280ff317c4a980031f7d017e06981988083085c016807f0202079443a86a50f56019c195828700be1bd40c0800f016a01ec136807d03a60104041805b02c6086406b87a902ca066c0ad806e81af1a9404180d70235058e10b802d00fe1a9437a8181001e02d403d826d0082020c06b854e82b7177c107410180fe1bd40c0800f042e00b435280b500f609b402080830202035e3a6818d0e4601f47df816501ad02d62088e6f1eb2004c28085370f2101fe01686a5001e1bd433087a9016a054c0ad805f00fd02d610b802d0dea1ea404187ab01d2019c3528661001e060403e8c7d02c63ffc3b8854f03f206341098125016a1e4410782bd0752000c45983dc82c7085c01687ab00ce0104041800f0e461d340b1867d031e083c1e0836d03220c520c7c09d0319058e10b874d031a1c8c37a802d0d4a198403e8c7d0f56019c041800f183202d406bc20f013b000c04e40b580f601f410b802d0f5201bc020808300b6003c66983c1032a066c06b80768083085c01686a50106016c00781810dea1ea403780b50f5619841cc8a1d002a06340ad807d00f60f040b18041183206541cb807701ae04f2020c3f5024a19f4209831508a201020b1c6a51cde153c56d81250f21056e35284110a9e3d645f285ba816b00b4007828d016a1044080ce6f0ee21eac0f440b5801e085c016828d00f609b43d580b481af16e406b40b580fa0e641cf810b0b5901fe35284111cde153c7ac8be5213210dc7ec405b8302202c0c0805b0a02003c37a802d005e18fc05a402f80fe01f43a786a51f9e153c23d8791086e0b3c14386610f5200ba05ac02d0f520604054800f00b6089c026818d0c8a19240ad80790c9e020c37d86fd098201fc5e8806f020a235c46f8bfd02c61444425816900ee061405a810100a106160e28cb9173d05a62ff91a682c72f44054805b0982089c0c680830dfa1bec026806f020a235c2d98005005a060431a87ab010606345e8806701d2043476f83b1076609cc0d68da30669056e054804d0c9e089c0c6800501061bec37e802d0302016c28084c10b66003c31a8bd10f521ae40378111020a235c0ad87ab00ce03a40868edf07420ecc1018163076209cc23b8bf900a1058e260807f17a21bd443a82bf15b609cc0d687910a1e0cd427180bf1d9a11920adc5b300de1304288884b0f56020c0c68f5b00ce03a45f782db05b2043476f89490c0a0ec448b8039009e11e437141478a82020c0c687ab1f7e03a4196810d1dbe00ac1d88272820b251c4aa822081df144432788d717fa212c05a8525038a26d42258b9e80b7060431f805a81af02a4037800f01ae020a02dc181030a322402d8217010601dc03785b3001e060405480d702de00a48e4800f0152020c06b80ef0c0e18243f3850f128e250446b8105041e044436691ef1f7d04165e8810b1b8e04f4009829504a6)))) (q (q (ReplayFast.packedGroup 6 0x1c1401580770bfe145c3d4806f0b720b7c364872312821bac45c8ff480571c148ef804d17a23f0c1f487a900de14443648151128e025c46b802b005e09942b58e2d017a0142017d1df09de004c77486eb1ce6123433d402b8e0a477c02b4005809a2f447e180a9000200143278b371292250448b8b75140607b436d86df1942396c14e84790b1e06fc076859480531ae4283857f00660d54022834509c613ec14780610366018a012c0f5008500765ef8a5c802f01bc7e18d2900a10046043803d00721a943db8fc317a2019c0c6801100da0124012807700a205fc00b809700820072008c08700221edc107818d00ce3f0c01480510056069404d806e80573f0c033820f000622645e8802b0abe09ec037402b84ca040c1cd809680531edc01e80870072019c00881731f86083c001895311660b5c0c686a50c6a03fc04787a900ee01bc2878161075238244d6802b18bd00463db8fc300ce083c001895311660dfc16b818d17a200f401c80870c6a00a400885b302ce01bc08880bf075205ec70489ad04f600ae7fe82991d65004601c84110f6e3f0c03380031132063401e86a5010e00ac04b8f59002600f43528911002100ae0a38efe805310447e1820f0006254c459889906fe063435286630ede363c03b8fdb012e0ed467c8eff01be2f540468b9d052e03ba012c0490d4a1044015802502e200a438a802f02ba004a012c02b0822009403686a5002305f4008402b88221a94283802b005208e416482cd15b605b4039402b8a0e00ac0238143026d00ae0858fb702fa00ac103805e809301b435287a902aa05fc09e8065022e01240b88db5095e1c54330819f1a3201a2032c1b1027a05fc03e86a50a0e15fc0a281b50c9a1c540b780291b8e0f040ad8065092a01220aac6a5082205540178013004a05c4014871502bb0b243238790804b1044352801300da004401286a50e2a0e1408d402f80da1a94280817d002205c40148715047200bc0adc28903250046008819a82ab141c2bf8145026f05b409b410b9d1e004a036c6a502f224440858155026e04f408b81dd02e21d14382806c826f1a94039815e82171a943d4891102f2056c7478013027a045c0248171005212bc38a8d50811f15ac22f803b020500e6043803d034a06bc1ac87b71f862f44033818d009a01bc0ae80770a1e054404b804101520004002864f166e251c4a4894101f2245c5ba82d914061a4c72e87eb007209141d0826f06d60dcc09b8e2480831c14047804123be042c0098dc70052045a0aec7b71f8603a4026818d00ce06bc0438635007a15040bc815d01520004002864f166e06644a488b312a6245c0bd87eb0fd21b6c1d881b683332e3c48987d30db616cc0fe40338a0e00ca0aec7050082023c0bc8199009205c4014815d00da096c27790290a8d06be14081a5010e18d43db8067009a01bc0d7820e836f132c13941af9f86000c4a988b306fe0b5c5e880bf04f60ea462f817b07be2e743a08284834b1ea401e401d827a07c400e81dc832306440018a7a820323542dc8bf906090236080808c826b040409a41a382022bb200ac101002903de08080f68213040408441a18202080a088c1010221067e0808d0e81ab040406a419d820243da0cbc10112cd0656080827c810f0404043405d820201720c8c1011565063e0808ac4831304041ce418782ce066a0c2c3c31e96383a0c0cdb50d110096008802482cb19b4003416382020b5c10440bf8722172c05f8e0482c30e442e580bf16f1023e09b8ccf011d0216080808482b705e4697415980ee145c0558cff00dd015e2b3826500ad055e2888cd0829b15ac028414b8716030606087b2828f07cc3b84139827225a2064c3170522339c5c580eb0191049e737820d0e4614bc18a4117827a05fc0cc41018f460402086c32d065601440508874820b0a440508ce6820705e42ab40e789fa11b2038c32d01ce0cac028807110e904063d380fb8bb200b2077c1570e8503b616c814a81cb049c1d340e1874a2fb206bc1cf062e048c19580cb1df1023e047813d09dd034e52585ff06c901c61a2807081870c3c18883cb03d606dc11681168183022c06e801a81770f741ef81a1017500ae0cb802a8177069414f40b5875603ea04fc6cb00022f4436d82470db902662dc834e811f04dc04189cd01a5020e0ae86ea80ff08746df81e680d715ac035404182c2068c020406d8dd624140ac806080d70fa40724063808a1af427e857f19aa302c660405b8d5610ec222404180520584015c17d0335009609b80c2801f1a443468874800f0cb40284001800200b40eb8fc08003060401687a900de2014020818d000a1bd40c0800f00b600b440580010152020c37e80070cda014437d804d0c6a2f44012806311262ff4035802b173e417420e8555028e159c3e885cb00f2062434b88770f56019c242829313a500ae5e8806d122e0bf403f802a80db25244ab826b0fd500ae0cd84710c9e2f4404786e31112221414d81c3029a21f403681ff071a0cdc015406b8152003c02d8041009a00b437a81811016020c00086fd000e19b4028818d000a00940318bfd1126193c5e8806b12a62e3c4898ed3066a220404c8b9f00fe023a04cc41d083e15542b38078811f3714100406b898202a432786e50d16066c63e866103a612147df40638df6) (ReplayFast.packedGroup 6 0xd430e801e806b16fc01f87f9002600d407340258016073c0e68023005e003c18b832b10ea0cb40288031041e0b5c365804d000202447e180e904ee00a403780a50d9216e43288653128e250446b8893114603940128d4d1f8600040488003124a3b24329865117a2076c083837d025a1bfc160882909d6013a012c2d70e621cbc0128d57009d00c600083c3030a0c3c07b80eb0b7d003e005802f039a008c03b804d000202447e181cf04ee00e4347800f00f200ec03786c90b7200c44a3820f11ae0f0c5fc8009034200cc02885bf068a03ac0d88cae8077000401c87a9003500e601781cd004601dc026800101223f0c074800b039e09dc014806f0d9216e44a38949129a235c5fe88f9105e2fe40288031041e0f0c01987230b7e2b1c764817301d600e418780a51c0a0d14329803710ea0b1c0dc4039958e1e5416c82db1f2a19bc212804e8067000478b80f68063002c13b81cd1f8616e40118077039e0004364894711ae2fe44a6882f1282228c46f8517009a02440748bd105fa0b5c00680e501c2029405b86510ca601fc0fd81ef060e21546cf402f801609dc0e6802300ee145c02681cf000202a40b1801524820352014c1cd191100967e1872f0556013c44181291a664432011c1cd009a00040488fc301d2002c0e78277004a01bc36489471126007430c802902ca008a014c6190d1e01e4336805113a6058c01f8056804700040e68fc30016073c13b802500de1b244a4891711f2013404880e917a2008c0eb80a902c6005408480890e4a26a416280bf041e092c05b818a8047002c00e8619039a3f0c0e78277004a01bc364894717fa224c02680e90046083c71e87230b7e397c07a81f30ce219cc3ca841d13a605342ac4023803a18d400081cd1f86002c0e78277004a01bc364894d105e25044518947112616e4026809101d22f4416b8d25001a039405289d3016e194c028807f014221bc0118874804b073400581cf004a0cac196887502320142012c1cd009a00040488fc301d22f4400581cf04ee007409f8619041e15940018051116600940eb80a902120354044864f0e4a092c4a480b30172245c04f40258c32157c2aa8b8301ea000401f85bf00261fe426084db07421ea405d849b032d008e1638030803b000402e40178d0e2da434f81c8801700040ca400980de01dc28b80ab1f8600240018c7b11ba23ec06d4009823e01dc03785111f8602ac2db8bd11bd605642e18d4d00123f7425d88dd11f6127407883eb1e460b6400540098dfe1c0402a88c1080a00246d982b90045003616b83ee800f15ac02d806a800b0e3c1148c4d025d00060028123000e198c09a800d00ce07e4195832d0e461d143a6841110ea032c0288001031a14341e08f61041d003600281230192001e0038805000a048c0038019002a073c13b876f002e003409a8133065603a40b180ab0152083c43a832d0c9e000c02888dd003a01e4736807702320294037401d8cee1ea40a44017800e073c00c8277000a048c0429041001a04d4195808102c621d4196894700a204646e58076800f001400e8067000e005c00e8077009a06340338fc3010e001409182fd062e03fc1958875004a00a403c84210f5201bc2878bc5005e02a4000864f166e251c4a088df17fa03e45ba8f4d173e0b640898e5a805f01bc2878079178a108417e8705005e23744a98f4d02d2152402080d9041e317c39187410622020c1088205012500be5e88fc30ede000c0808041041d0096016801d800a0a4400e801714a6021c002812319ce00940149038804b294400ec32f0009005e0028123010e005c0868066802f021c00281050245001600281cf04ee00f43db801d0e9a153c20e8017100a01dc7e181a70155005e01e801d000a00643db80010152073c0b1827707060094402805100f23f0c0748bd10156005c59b896f0b6e06a432b8655129a02e40598bb51bce076c41784f104f204b2012c0ff007a00740028541027607cc3db8fc301d2006400080a9039e058c5e88277166e25bc4a3889b0702025c0d28e87060601bc0c180950b8e026469880ad10a9005e7e180e9002d007600280190f6e02a4026864f1f8603a40e7816304ee00f400bc0a5043500462db8aa6800b001400884270319004600281a5004a00443db8fc300ce01bc03b80f31c1500160d28025000a004401e8017005e00743528bb1163a2eec0938280805f1edc03b401d805e00740c6402f807a362c7e1806701d201bc03b86c905be251c39188df0ada153a015c4111fb5005e0d28011002e00940d28281000a004401e80330056034c10780390f6e00ba01cc19d1c9e063a019c6a517620d143178410805f01bc03b83a91c1500ae4a98b8f0056072c6c58fc2805706445244025807a001400880870f5200ac01780330072031c012803a807300cc01e8087000a00443d4802b005e00e401dc7b70272025c0798fc300ce0634028806f05aa0ba201cc3c1049d00ce01e8087000a00443d4802b005e005e3db8067002e083a017c07b0d4a2444035402b807a1a9448884110026054c1c388f102d6363c30f8e8f070a0bb402580a3005600bc019871500ea0dca019c6a50f220494185402f86de083c1a1801680571a9430f856b007604742ab80c50e2a046a002c011010e00f40d787b71f86019c0c680e9000a)) (q (ReplayFast.packedGroup 5 0x1e000818900c20bec06180eb026242ba002c0010012001413b87ad02ae001c904894711ae2aa429283fd11be01143618141019a004c27f8469083a0d6a004c19500021eac3db841b00021eac3db83170012146419c4009800200243d580fc8013002400087ab00b1002600087b700121eac37440098002021c01380030b11001e2dc8010800b05dc00040038f5600060048663039a019c003812306560cb443a80510df2000406b818d000a00b2000c20f00120734033800700020cac43a8123065a0144263802c800307340338fc30006254c003832b10ea048c004832d00a21be403b866301960004038818d000a0ea413a8c5f010a393c2f4811f0e4606040c34007800207340488fc301d2019c5e8800b031a09dc006809705aa003c1ac81a500de144471785b9017e251c4a0894d12e22ed444d88b9105e02f405b801d0c6a001c03b8d5d002e21d416383e5035621ac43788610256097a00bc1cd1f86002c0c68277034a01bc0748067001a025c16a8007014a01dc717894711ae16e410f801707da309200bc1cd00ce003404b82d51f8603a4005818d04ee069403785b9176a001c05281c11c5e251c44d80771aba007431a8971016e02f44a6882f017e2f440f781db10da21cc0d5827903b1001e00e81cd034a01bc0338001001a025c7e1800b031a09dc2dc8971017a014405880e91c5e2534417800f007a02440048619081215ac28d800710ea028c02582c70c460482007c1cd001a025c004800b031a09dc000809100ce3f0c331820f00060e8c44c88b302ea069403785b9131234140de8e86801b0734005818d04ee00040488fc301d2019c5e8800901f6003c10782d7000622cc1c080e100ee145c3d4806f1c5e16e405f80a7128200344c48051114622e405b84c701ca21d416381d507ca007431a81ab10d606b40ed85fd08ea1662007c00f0011001600481cd00ee0004048806717a23f0c3558bb10e46008410787a900de143c00f88dd11be2e3c4aa8005002d00860e68067013a3f0a00fc47b041a2c745dd841d1cc9003e1e180150eae00ca005c0010fce0652004c001001609dc0e78009024607347e18bd101d20244026809705aa00a403786c90b72029405f8947129225344b88bb50ca2194c44d88df11f220bc05b80bd00fe076c0f7886f10e62154007801f0d22199c08382ff1dc209e41d680b501c61154900401f8ca600840ec814f003e38e2010cf7b1d92007e39780b4801f1bfc38080368013002c0e78277000207347e18091009a008c017800f062e0cac196887500a200c4012802d0d161a3c03c80450f52494403786c9128e235c004857f0042) (q (ReplayFast.packedGroup 3 0x404580af01a100263d980050006006a003c00500b900061a08000800b000c0038019000a005407e40078006001c1388007001246943db4009800a001c02c80010d5e00ac1e08460800f00243d9800701f900260438001004e03f2003c00106961a2c0878250800b00043d587b70dd200043d5800100121edc00291a50296001413887b7000a00248d283170f661a2c7e2802b02da0f2c281400581fa001c1c58005100a0022003c0010012001440280dd019d0016002838b000a00240298588800b000400480c10346000402287b7062e1b0c0f18115001205043d682772412251c46b8aa91c5a02c4003800515ad) (ReplayFast.packedGroup 0 0xc01680030f6e1ba400180fd0f66002400380050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444596 : (runProg 6 (evenMask 217) (s2444596,get4 s2444596 0) p2444596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h50 h58 h59 h61 h122 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444596 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3295 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z4010,Z921,Z921⟩,Z1698,Z2395⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3517,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),(R Z4083 u50 50),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1880,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z528,Z3762,Z528,Z528⟩,⟨(R Z1345 u59 59),Z4161,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2045,Z2768⟩,⟨⟨(R u7 Z701 7),Z3921,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,Z2268,(R u128 Z2890 128)⟩⟩,⟨⟨⟨Z35,Z3323,Z35,Z35⟩,⟨Z952,Z4029,Z952,Z952⟩,Z1754,Z2419⟩,⟨⟨(R u1 Z383 1),Z3579,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1127 7),Z4111,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1918 6),(R Z2670 u50 50)⟩,⟨⟨Z579,Z3825,Z579,Z579⟩,(R u32 Z1380 32),Z2117,Z2805⟩,⟨⟨(R u32 Z745 32),Z3944,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1534,Z2306,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,⟨Z1002,Z4047,Z1002,Z1002⟩,Z1796,(R u128 Z2467 128)⟩,⟨⟨Z442,Z3641,Z442,Z442⟩,⟨(R u32 Z1172 32),Z4128,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1958,Z2691⟩,⟨⟨(R Z627 u69 69),Z3873,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,Z2170,Z2824⟩,⟨⟨(R u1 Z802 1),Z3963,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1572,Z2341,(R u128 (R u122 Z3091 122) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3441,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z4065,Z1045,Z1045⟩,Z1839,(R Z2590 u113 113)⟩,⟨⟨Z495,Z3721,Z495,Z495⟩,⟨(R u57 Z1232 57),Z4145,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2002 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1453 u61 61),Z2251,Z2849⟩,⟨⟨Z878,Z3983,Z878,Z878⟩,(R (R u32 Z1611 32) u64 64),Z2376,(R u128 (R u122 Z3196 122) 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 Z3302 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z929,Z4016,Z929,Z929⟩,Z1721,Z2401⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4087,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z553 u44 44),Z3787,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1354,Z4165,Z1354,Z1354⟩,Z2059,Z2783⟩,⟨⟨(R u71 Z714 71),(R Z3926 u50 50),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1494 32),Z2274,(R u128 Z2899 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3331,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z978,Z4033,Z978,Z978⟩,Z1773,Z2424⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1142 71),(R Z4116 u50 50),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨Z599,Z3829,Z599,Z599⟩,Z1385,(R (R Z2141 u44 44) u58 58),Z2809⟩,⟨⟨(R u32 Z758 32),Z3948,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1538 32),(R Z2324 u105 105),(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨Z189,Z3390,Z189,Z189⟩,⟨Z1019,Z4052,Z1019,Z1019⟩,Z1800,(R u128 Z2477 128)⟩,⟨⟨Z451,Z3661,Z451,Z451⟩,⟨Z1193,Z4132,Z1193,Z1193⟩,(R u7 Z1971 7),Z2699⟩,⟨⟨(R u6 Z635 6),Z3877,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1411,(R (R Z2194 u44 44) u59 59),Z2835⟩,⟨⟨(R u1 Z811 1),Z3968,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1578,Z2346,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3456,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1054 u69 69),Z4069,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1848,Z2600⟩,⟨⟨Z504,Z3735,Z504,Z504⟩,⟨Z1269,(R Z4149 u50 50),Z1269,Z1269⟩,Z2011,Z2742⟩,⟨⟨(R u70 Z674 70),Z3907,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2255,Z2855⟩,⟨⟨Z892,Z3987,Z892,Z892⟩,(R u1 Z1644 1),Z2382,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R Z3313 u96 96) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z937,Z4021,Z937,Z937⟩,Z1733,Z2410⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3564,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4103,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1895,Z2654⟩,⟨⟨Z563,Z3801,Z563,Z563⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2070 57),Z2787⟩,⟨⟨(R u71 Z723 71),Z3932,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2280,Z2908⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z983,Z4038,Z983,Z983⟩,Z1778,Z2432⟩,⟨⟨Z421,Z3614,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4120,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1940 70),Z2680⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,Z1389,(R u122 Z2155 122),Z2813⟩,⟨⟨Z772,Z3952,Z772,Z772⟩,(R u32 Z1543 32),(R (R Z2328 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3417,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1031,(R Z4056 u50 50),Z1031,Z1031⟩,Z1827,(R u57 Z2502 57)⟩,⟨⟨Z468,Z3696,Z468,Z468⟩,⟨(R Z1213 u96 96),Z4137,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1978 7),Z2704⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,Z2203,Z2839⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3974,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1583 u96 96),Z2356,Z3178⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3472,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4073,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1852,(R Z2616 u59 59)⟩,⟨⟨Z513,Z3749,Z513,Z513⟩,⟨(R Z1293 u58 58),Z4153,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2022,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,(R (R Z1479 u89 89) u125 125),Z2259,Z2860⟩,⟨⟨Z897,Z3997,Z897,Z897⟩,(R u1 Z1656 1),Z2386,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z947,(R Z4025 u50 50),Z947,Z947⟩,Z1744,Z2414⟩,⟨⟨(R u1 Z376 1),Z3574,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4107,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1904 u69 69),Z2664⟩,⟨⟨Z575,Z3816,Z575,Z575⟩,(R u32 Z1376 32),(R u57 Z2078 57),Z2800⟩,⟨⟨(R u71 Z730 71),Z3936,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1529 u96 96),(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z989,Z4042,Z989,Z989⟩,Z1786,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z433,Z3620,Z433,Z433⟩,⟨(R u71 Z1156 71),Z4124,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),Z2685⟩,⟨⟨Z618,Z3854,Z618,Z618⟩,(R u32 Z1393 32),Z2161,Z2818⟩,⟨⟨(R Z790 u96 96),Z3958,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1550,Z2335,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4060,Z1037,Z1037⟩,Z1833,(R u122 Z2581 122)⟩,⟨⟨Z474,Z3713,Z474,Z474⟩,⟨(R u57 Z1225 57),Z4141,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1994 71),Z2713⟩,⟨⟨(R u6 Z653 6),Z3885,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,(R (R Z2220 u105 105) u123 123),Z2844⟩,⟨⟨(R Z868 u50 50),Z3978,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u32 Z1593 32),Z2361,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3495,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4078,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1869,Z2627⟩,⟨⟨Z522,Z3758,Z522,Z522⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,Z2034,Z2757⟩,⟨⟨(R u7 Z694 7),Z3917,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1485 32),Z2264,(R Z2883 u64 64)⟩,⟨⟨Z907,(R Z4002 u50 50),Z907,Z907⟩,(R u65 Z1679 65),Z2390,(R (R Z3263 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 Z3296 128),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z4011,Z925,Z925⟩,Z1704,Z2396⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1881,(R Z2643 u113 113)⟩,⟨⟨Z530,Z3763,Z530,Z530⟩,⟨(R Z1346 u59 59),Z4162,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2048,(R Z2776 u50 50)⟩,⟨⟨(R u7 Z703 7),Z3923,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,Z2269,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3325,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z958,Z4030,Z958,Z958⟩,Z1760,Z2420⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1129 7),Z4113,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1920 6),(R Z2673 u50 50)⟩,⟨⟨Z580,Z3826,Z580,Z580⟩,(R u32 Z1381 32),Z2124,Z2806⟩,⟨⟨(R u32 Z749 32),Z3945,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1535 32),Z2311,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨Z1003,Z4048,Z1003,Z1003⟩,Z1797,(R u128 Z2469 128)⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,⟨(R u32 Z1174 32),Z4129,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1962 7),Z2692⟩,⟨⟨(R Z628 u69 69),Z3874,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R (R Z2191 u44 44) u59 59),Z2829⟩,⟨⟨(R u1 Z804 1),Z3964,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1573,Z2342,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3443,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1048,Z4066,Z1048,Z1048⟩,Z1843,Z2594⟩,⟨⟨Z496,Z3722,Z496,Z496⟩,⟨(R u57 Z1234 57),Z4146,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2003 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3904,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,Z2252,Z2850⟩,⟨⟨Z882,Z3984,Z882,Z882⟩,(R (R u32 Z1612 32) u64 64),Z2378,(R u128 (R u122 Z3197 122) 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 Z3304 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z931,Z4017,Z931,Z931⟩,Z1722,Z2404⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3553,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1889,Z2647⟩,⟨⟨Z556,Z3789,Z556,Z556⟩,⟨Z1365,Z4166,Z1365,Z1365⟩,Z2060,Z2784⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),Z2275,(R u128 Z2900 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3333,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z979,Z4034,Z979,Z979⟩,Z1774,Z2425⟩,⟨⟨(R u65 Z399 65),Z3610,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),Z4117,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R Z601 u5 5),Z3830,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1386 32),(R Z2142 u58 58),Z2810⟩,⟨⟨Z761,Z3949,Z761,Z761⟩,(R u32 Z1539 32),(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z190,Z3410,Z190,Z190⟩,⟨Z1022,Z4053,Z1022,Z1022⟩,Z1802,(R u128 Z2480 128)⟩,⟨⟨Z454,Z3670,Z454,Z454⟩,⟨Z1196,(R Z4133 u50 50),Z1196,Z1196⟩,(R u7 Z1973 7),Z2700⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R (R Z2195 u44 44) u59 59),Z2836⟩,⟨⟨(R u65 Z821 65),Z3971,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1579,Z2348,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3469,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1055 u69 69),(R Z4070 u50 50),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1849,Z2606⟩,⟨⟨Z506,Z3737,Z506,Z506⟩,⟨Z1275,(R Z4150 u50 50),Z1275,Z1275⟩,Z2014,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z676 70),Z3908,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),Z2256,Z2856⟩,⟨⟨Z894,Z3991,Z894,Z894⟩,(R u1 Z1647 1),Z2383,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R Z3314 u96 96) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z939,Z4022,Z939,Z939⟩,Z1741,Z2411⟩,⟨⟨Z368,Z3566,Z368,Z368⟩,⟨Z1105,Z4104,Z1105,Z1105⟩,(R Z1900 u69 69),Z2655⟩,⟨⟨Z564,Z3803,Z564,Z564⟩,(R Z1373 u123 123),(R u57 Z2072 57),Z2788⟩,⟨⟨(R u71 Z726 71),Z3933,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,Z2283,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z984,Z4039,Z984,Z984⟩,Z1780,Z2433⟩,⟨⟨Z424,Z3615,Z424,Z424⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),Z2681⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,Z1390,(R u122 Z2157 122),Z2814⟩,⟨⟨Z778,Z3955,Z778,Z778⟩,(R u32 Z1544 32),Z2329,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3422,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z4057,Z1032,Z1032⟩,Z1828,(R u57 Z2503 57)⟩,⟨⟨Z471,Z3707,Z471,Z471⟩,⟨(R Z1214 u96 96),Z4138,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z1988 71),Z2706⟩,⟨⟨(R u6 Z648 6),Z3882,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1423 u96 96),Z2214,Z2840⟩,⟨⟨Z845,Z3975,Z845,Z845⟩,(R Z1584 u96 96),Z2357,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3488,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1067 6),Z4074,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1860,(R Z2619 u59 59)⟩,⟨⟨Z516,Z3752,Z516,Z516⟩,⟨(R Z1294 u58 58),Z4154,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2025,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,(R (R Z1480 u89 89) u125 125),Z2260,Z2871⟩,⟨⟨Z898,Z3999,Z898,Z898⟩,(R u1 Z1659 1),Z2387,(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z949,Z4026,Z949,Z949⟩,Z1745,Z2415⟩,⟨⟨(R u1 Z377 1),Z3575,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4108,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1905,Z2665⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,Z1377,(R u57 Z2080 57),Z2801⟩,⟨⟨(R u71 Z732 71),Z3938,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1530 u96 96),(R Z2299 u61 61),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4044,Z999,Z999⟩,Z1789,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z434,Z3632,Z434,Z434⟩,⟨Z1158,(R Z4125 u50 50),Z1158,Z1158⟩,(R u70 Z1950 70),Z2686⟩,⟨⟨Z619,Z3861,Z619,Z619⟩,(R u32 Z1394 32),(R u122 Z2162 122),Z2820⟩,⟨⟨Z792,Z3959,Z792,Z792⟩,Z1553,Z2337,(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3433,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z4061,Z1039,Z1039⟩,Z1834,(R u122 Z2582 122)⟩,⟨⟨Z484,Z3716,Z484,Z484⟩,⟨(R u57 Z1226 57),Z4142,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1997 71),(R Z2721 u61 61)⟩,⟨⟨Z656,Z3886,Z656,Z656⟩,Z1433,(R Z2221 u123 123),Z2845⟩,⟨⟨Z872,Z3979,Z872,Z872⟩,(R u32 Z1599 32),Z2362,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3498,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4079,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1874 u5 5),Z2630⟩,⟨⟨Z525,Z3759,Z525,Z525⟩,⟨(R Z1316 u89 89),Z4158,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2038,Z2761⟩,⟨⟨(R u7 Z695 7),Z3918,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,Z2265,(R Z2884 u64 64)⟩,⟨⟨Z913,Z4003,Z913,Z913⟩,(R (R Z1687 u105 105) u113 113),Z2392,(R u128 Z3291 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z3298 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z926,Z4013,Z926,Z926⟩,(R Z1716 u50 50),Z2398⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1883,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z550 u44 44),Z3784,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R Z1348 u59 59),Z4163,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2049,Z2780⟩,⟨⟨(R u7 Z704 7),Z3924,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1492 32),Z2270,(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3327,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z960,Z4031,Z960,Z960⟩,Z1763,Z2421⟩,⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1130 7),Z4114,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨Z590,Z3827,Z590,Z590⟩,(R u32 Z1382 32),(R (R Z2138 u44 44) u58 58),Z2807⟩,⟨⟨(R u32 Z751 32),Z3946,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1536 32),Z2317,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨Z187,Z3386,Z187,Z187⟩,⟨Z1004,Z4049,Z1004,Z1004⟩,Z1798,(R u128 Z2473 128)⟩,⟨⟨Z448,Z3651,Z448,Z448⟩,⟨(R u32 Z1178 32),Z4130,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1965 7),Z2693⟩,⟨⟨(R Z632 u69 69),Z3875,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1409,(R Z2192 u44 44),Z2833⟩,⟨⟨(R u1 Z806 1),(R Z3965 u50 50),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,Z2343,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3445,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1051 u69 69),Z4067,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1846,Z2597⟩,⟨⟨Z501,Z3724,Z501,Z501⟩,⟨(R u57 Z1235 57),(R Z4147 u50 50),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨(R u70 Z670 70),Z3905,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,Z2253,Z2853⟩,⟨⟨Z884,Z3985,Z884,Z884⟩,(R (R u32 Z1613 32) u64 64),Z2380,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3307 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,Z4018,Z933,Z933⟩,Z1730,Z2406⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3559,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1890,Z2652⟩,⟨⟨Z559,Z3792,Z559,Z559⟩,⟨(R (R Z1370 u89 89) u123 123),Z4167,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2061,Z2785⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),Z2276,(R u128 Z2902 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z980,Z4036,Z980,Z980⟩,Z1775,Z2427⟩,⟨⟨(R u65 Z405 65),Z3611,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),Z4118,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1935 70),Z2678⟩,⟨⟨(R Z602 u5 5),Z3833,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1387 32),(R (R Z2143 u44 44) u58 58),Z2811⟩,⟨⟨Z766,Z3950,Z766,Z766⟩,(R u32 Z1540 32),(R Z2326 u125 125),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3412,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1820 u44 44),Z2483⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,⟨Z1202,Z4135,Z1202,Z1202⟩,(R u7 Z1974 7),Z2701⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1416,(R Z2196 u59 59),Z2837⟩,⟨⟨(R u65 Z824 65),Z3972,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1581 u96 96),Z2351,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3470,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z4071,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1850,Z2607⟩,⟨⟨Z507,Z3739,Z507,Z507⟩,⟨(R Z1291 u58 58),(R Z4151 u50 50),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2016,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z677 70),Z3909,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),Z2257,Z2857⟩,⟨⟨Z895,Z3993,Z895,Z895⟩,(R u1 Z1650 1),Z2384,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 (R Z3316 u96 96) 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z4023,Z942,Z942⟩,Z1742,Z2412⟩,⟨⟨(R u1 Z370 1),Z3569,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4105,Z1110,Z1110⟩,(R Z1901 u69 69),Z2656⟩,⟨⟨Z567,Z3805,Z567,Z567⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2074 57),Z2791⟩,⟨⟨(R u71 Z727 71),Z3934,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2287,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z986,Z4040,Z986,Z986⟩,Z1783,Z2435⟩,⟨⟨Z425,Z3616,Z425,Z425⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2682⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,Z1391,(R u122 Z2159 122),Z2815⟩,⟨⟨(R Z786 u96 96),Z3956,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1547,Z2330,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3424,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z4058,Z1034,Z1034⟩,Z1829,(R u57 Z2505 57)⟩,⟨⟨Z472,Z3708,Z472,Z472⟩,⟨(R u57 Z1220 57),Z4139,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1991 71),Z2707⟩,⟨⟨(R u6 Z650 6),Z3883,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1424 u96 96),(R (R Z2217 u105 105) u123 123),Z2841⟩,⟨⟨Z847,Z3976,Z847,Z847⟩,(R Z1585 u96 96),Z2359,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3489,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1069 6),Z4075,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1863,(R Z2620 u59 59)⟩,⟨⟨Z519,Z3756,Z519,Z519⟩,⟨(R Z1295 u58 58),Z4155,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2028,Z2753⟩,⟨⟨(R u7 Z688 7),Z3915,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2262,(R Z2880 u64 64)⟩,⟨⟨Z902,Z4000,Z902,Z902⟩,(R u65 Z1670 65),Z2388,(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z950,Z4027,Z950,Z950⟩,Z1746,Z2416⟩,⟨⟨(R u1 Z379 1),Z3577,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4109,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1912 6),Z2666⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,Z1378,(R u57 Z2081 57),Z2803⟩,⟨⟨Z735,Z3941,Z735,Z735⟩,(R Z1531 u96 96),(R Z2301 u61 61),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4045,Z1000,Z1000⟩,Z1794,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,⟨Z1163,Z4126,Z1163,Z1163⟩,(R u70 Z1951 70),Z2689⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,Z1395,(R u122 Z2163 122),Z2821⟩,⟨⟨(R u1 Z795 1),Z3960,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1560,Z2339,(R u128 (R u122 Z3089 122) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3434,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z4062,Z1041,Z1041⟩,Z1836,(R u122 Z2584 122)⟩,⟨⟨Z490,Z3718,Z490,Z490⟩,⟨(R u57 Z1229 57),Z4143,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z1999 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z661 70),Z3896,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1450 u61 61),(R (R Z2222 u105 105) u123 123),Z2846⟩,⟨⟨Z873,Z3980,Z873,Z873⟩,(R (R u32 Z1609 32) u64 64),Z2363,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4080,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1875 u5 5),Z2639⟩,⟨⟨Z526,Z3760,Z526,Z526⟩,⟨Z1322,Z4159,Z1322,Z1322⟩,Z2042,Z2762⟩,⟨⟨(R u7 Z697 7),Z3919,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,Z2266,(R Z2885 u64 64)⟩,⟨⟨Z916,Z4007,Z916,Z916⟩,Z1693,Z2393,(R u128 Z3292 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z3301 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z928,Z4015,Z928,Z928⟩,Z1720,Z2399⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,(R Z2645 u123 123)⟩,⟨⟨(R Z551 u44 44),Z3786,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1353,Z4164,Z1353,Z1353⟩,Z2054,Z2782⟩,⟨⟨(R u7 Z706 7),(R Z3925 u50 50),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1493 32),Z2272,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3328,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z972,Z4032,Z972,Z972⟩,Z1769,Z2422⟩,⟨⟨Z391,Z3593,Z391,Z391⟩,⟨(R u71 Z1139 71),Z4115,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨Z596,Z3828,Z596,Z596⟩,Z1384,(R (R Z2140 u44 44) u58 58),Z2808⟩,⟨⟨(R u32 Z755 32),Z3947,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1537 32),(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z188,Z3388,Z188,Z188⟩,⟨Z1013,Z4051,Z1013,Z1013⟩,Z1799,(R u128 Z2475 128)⟩,⟨⟨Z450,Z3654,Z450,Z450⟩,⟨(R u32 Z1181 32),Z4131,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1967 7),Z2697⟩,⟨⟨Z633,Z3876,Z633,Z633⟩,Z1410,(R (R Z2193 u44 44) u59 59),Z2834⟩,⟨⟨(R u1 Z809 1),(R Z3966 u50 50),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1576,Z2345,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3446,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1053 u69 69),Z4068,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1847,Z2598⟩,⟨⟨Z503,Z3733,Z503,Z503⟩,⟨Z1237,(R Z4148 u50 50),Z1237,Z1237⟩,Z2005,Z2736⟩,⟨⟨(R u70 Z673 70),Z3906,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2254,Z2854⟩,⟨⟨Z886,Z3986,Z886,Z886⟩,Z1640,Z2381,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 (R Z3312 u96 96) 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4020,Z935,Z935⟩,Z1731,Z2409⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3563,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4102,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1892,Z2653⟩,⟨⟨Z562,Z3795,Z562,Z562⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2067 57),Z2786⟩,⟨⟨(R u71 Z721 71),Z3931,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2278,(R u128 Z2905 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z982,Z4037,Z982,Z982⟩,Z1777,Z2430⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3613,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),Z4119,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1938 70),Z2679⟩,⟨⟨Z609,Z3835,Z609,Z609⟩,(R u32 Z1388 32),Z2154,Z2812⟩,⟨⟨Z769,Z3951,Z769,Z769⟩,(R u32 Z1541 32),(R (R Z2327 u105 105) u125 125),(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3415,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1027 u5 5),Z4055,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1826,(R u57 Z2499 57)⟩,⟨⟨Z460,Z3690,Z460,Z460⟩,⟨(R Z1210 u96 96),Z4136,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1976 7),Z2703⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1417,Z2201,Z2838⟩,⟨⟨(R u65 Z830 65),Z3973,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1582 u96 96),Z2353,Z3158⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3471,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z4072,Z1057,Z1057⟩,Z1851,(R Z2615 u59 59)⟩,⟨⟨Z510,Z3746,Z510,Z510⟩,⟨(R Z1292 u58 58),(R Z4152 u50 50),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2019,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3910,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2258,Z2859⟩,⟨⟨Z896,Z3995,Z896,Z896⟩,(R u1 Z1653 1),Z2385,(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z945,Z4024,Z945,Z945⟩,Z1743,Z2413⟩,⟨⟨(R u1 Z373 1),Z3572,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),(R Z4106 u50 50),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1902 u69 69),Z2657⟩,⟨⟨Z574,Z3806,Z574,Z574⟩,Z1375,(R u57 Z2076 57),Z2792⟩,⟨⟨(R u71 Z729 71),Z3935,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2291,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z988,(R Z4041 u50 50),Z988,Z988⟩,Z1784,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z431,Z3619,Z431,Z431⟩,⟨(R u71 Z1155 71),Z4123,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),Z2683⟩,⟨⟨Z616,Z3841,Z616,Z616⟩,(R u32 Z1392 32),(R u122 Z2160 122),Z2817⟩,⟨⟨(R Z789 u96 96),Z3957,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1549,Z2332,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3425,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4059,Z1035,Z1035⟩,Z1832,(R u57 Z2506 57)⟩,⟨⟨Z473,Z3710,Z473,Z473⟩,⟨(R u57 Z1223 57),(R Z4140 u50 50),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1993 71),Z2712⟩,⟨⟨(R u6 Z651 6),Z3884,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1427 u96 96),(R (R Z2219 u105 105) u123 123),Z2843⟩,⟨⟨Z856,Z3977,Z856,Z856⟩,(R u32 Z1588 32),Z2360,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3491,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4076,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1866,Z2626⟩,⟨⟨Z521,Z3757,Z521,Z521⟩,⟨Z1306,Z4156,Z1306,Z1306⟩,Z2033,Z2755⟩,⟨⟨(R u7 Z691 7),Z3916,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1482 32),Z2263,(R Z2881 u64 64)⟩,⟨⟨Z903,(R Z4001 u50 50),Z903,Z903⟩,(R u65 Z1673 65),Z2389,(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4028,Z951,Z951⟩,Z1752,Z2418⟩,⟨⟨(R u1 Z382 1),Z3578,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1126 7),Z4110,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1915 6),Z2667⟩,⟨⟨Z578,Z3824,Z578,Z578⟩,Z1379,(R u57 Z2083 57),Z2804⟩,⟨⟨Z739,Z3943,Z739,Z739⟩,(R Z1533 u96 96),Z2304,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4046,Z1001,Z1001⟩,Z1795,(R u128 Z2464 128)⟩,⟨⟨Z440,Z3635,Z440,Z440⟩,⟨(R u32 Z1168 32),Z4127,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1952,Z2690⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,Z1403,(R Z2165 u105 105),Z2823⟩,⟨⟨(R u1 Z798 1),Z3961,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1571,Z2340,(R u128 (R u122 Z3090 122) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3439,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z4063,Z1043,Z1043⟩,Z1838,(R u122 Z2587 122)⟩,⟨⟨Z493,Z3719,Z493,Z493⟩,⟨(R u57 Z1231 57),Z4144,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2000 71),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z664 70),Z3897,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1451 u61 61),Z2250,Z2847⟩,⟨⟨Z875,Z3981,Z875,Z875⟩,(R (R u32 Z1610 32) u64 64),Z2365,(R u128 (R u122 Z3195 122) 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3510,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1879,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z527,Z3761,Z527,Z527⟩,⟨(R Z1344 u59 59),Z4160,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2043,Z2767⟩,⟨⟨(R u7 Z700 7),Z3920,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,Z2267,(R u128 Z2887 128)⟩,⟨⟨Z919,Z4009,Z919,Z919⟩,Z1695,Z2394,(R u128 Z3293 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444596 ok2444596)
