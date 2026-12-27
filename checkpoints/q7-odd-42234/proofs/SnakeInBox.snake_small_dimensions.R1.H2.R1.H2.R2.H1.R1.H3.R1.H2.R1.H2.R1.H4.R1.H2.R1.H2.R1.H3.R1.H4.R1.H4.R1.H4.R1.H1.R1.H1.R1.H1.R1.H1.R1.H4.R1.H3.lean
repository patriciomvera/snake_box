import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2477936 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831877675) (lf 7969930299079227113608) (lf 130307430383788)) (node (node (lf 139273) (lf 136353804124246) (lf 139273) (lf 139273)) (lf 103366241058964) (lf 121510599237781) (lf 66528306077753)) (node (lf 84122774184073) (lf 279256166205636634) (lf 414381199000682522) (lf 1187845)) (node (lf 95119098552483) (lf 55530236715075) (lf 1908841) (lf 10201735192))) (node (node (node (lf 1122437) (lf 126456051843126) (lf 1122437) (lf 1122437)) (lf 7449468967) (lf 14027432139) (lf 1080995317645164718)) (node (node (lf 46732801155093) (lf 15436054630) (lf 46732801155093) (lf 46732801155093)) (lf 104465886920854) (lf 122610110881991) (lf 1153058409375531192)) (node (lf 50031738740763) (lf 1564735) (lf 6376087639) (lf 737285)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 57731139051561) (lf 14362484822))) (node (node (node (lf 7379382255801213173892) (lf 109964048269376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446957) (lf 14966972619) (lf 8892402629997261095088)) (node (lf 7822230220957885309060) (lf 66524279119913) (lf 5973401625) (lf 140753462083774)) (node (lf 10805829783) (lf 1581121) (lf 7181492323) (lf 10201653272)) (node (lf 8486322024707295297670) (lf 118210990497987) (lf 132506789388489) (lf 98966247473176))) (node (node (node (lf 253969) (lf 131954818023496) (lf 253969) (lf 253969)) (lf 3959857203) (lf 941365585509941392) (lf 8121131109)) (node (lf 100615985488019) (lf 106115288703145) (lf 119311441764505) (lf 3211535)) (node (lf 106113677910173) (lf 141300197728417) (lf 129757741613220) (lf 14362402902)) (node (lf 101716168335525) (lf 3837319128084159971396) (lf 68727060930667) (lf 11274764328)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 8560262142083443753096) (lf 62129856929871)) (node (node (lf 1187977) (lf 868442) (lf 1187977) (lf 1187977)) (lf 4353710855362368127014) (lf 120960776315028) (lf 4464643554372395663416)) (node (lf 101715094462601) (lf 33539064504365) (lf 6241869853) (lf 11275378728)) (node (lf 125906229436579) (lf 55531042086981) (lf 57731273498665) (lf 12080783412))) (node (node (node (lf 73735) (lf 12214829110) (lf 73735) (lf 73735)) (lf 16040468655) (lf 14027432133) (lf 4169459615997977296944)) (node (node (lf 99516071190675) (lf 136355548954736) (lf 99516071190675) (lf 99516071190675)) (lf 31339772813337) (lf 122060287959238) (lf 68727262117948)) (node (lf 10805813403) (lf 35738356211759) (lf 6376054815) (lf 15435874309)) (node (lf 96218610196643) (lf 8412670172896167501956) (lf 66527500509225) (lf 15302008932))) (node (node (node (lf 630801) (lf 125357211287616) (lf 630801) (lf 630801)) (lf 106114751783085) (lf 16040845519) (lf 974965)) (node (lf 30238650343447) (lf 66524816023577) (lf 5973385289) (lf 141303956250817)) (node (lf 12819095703) (lf 292768064398032928) (lf 1876069) (lf 12080701492)) (node (lf 22542605918217) (lf 127008023060679) (lf 128108474212521) (lf 109961363914776))) (node (node (node (lf 9961593105864873607174) (lf 14227816532) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 6107619411) (lf 8389566549)) (node (lf 6715326495144419672198) (lf 136901614280873) (lf 136903762026697) (lf 3277089)) (node (lf 864779649745649808) (lf 9445602264933595545776) (lf 4353927054535982596166) (lf 15301927012)) (node (lf 128104984289447) (lf 3837319128084159954952) (lf 68726792478765) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 12080611380) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 58829979607107) (lf 61030076833839)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 105015777091751) (lf 1761367) (lf 141303956185273)) (node (lf 119309428007061) (lf 35738221977645) (lf 6241820701) (lf 475141)) (node (lf 125906229502117) (lf 125907571876035) (lf 66527500755017) (lf 1187898))) (node (node (node (lf 1122439) (lf 14362001466) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 15906480325) (lf 141303419363565)) (node (lf 117110136283283) (lf 66524816023607) (lf 122060220711062) (lf 2105583)) (node (lf 14832378013) (lf 106115691372719) (lf 51683221241936) (lf 16107217008)) (node (lf 127005338443943) (lf 47834058006599) (lf 128108608659625) (lf 1187946))) (node (node (node (lf 1679505) (lf 136352327729216) (lf 1679505) (lf 1679505)) (lf 106114751766697) (lf 7583965263) (lf 974947)) (node (lf 47832447049751) (lf 101717107974297) (lf 48933972287513) (lf 3195139)) (node (lf 2214846489) (lf 141300197744829) (lf 4280113054993776934948) (lf 1105978)) (node (lf 26940786647049) (lf 127008023109831) (lf 136904835670185) (lf 125354526933016))) (node (node (node (lf 1302663) (lf 131955623329876) (lf 1302663) (lf 1302663)) (lf 4279914871868140961828) (lf 6107586579) (lf 7852433461)) (node (lf 1253401) (lf 136902151184537) (lf 1117012018962530504) (lf 3162439)) (node (lf 93469629776035) (lf 9445602263833815416992) (lf 4353927053985891008550) (lf 1106026)) (node (lf 128105521160357) (lf 119311039013063) (lf 68727060930605) (lf 11275157544)))) (node (node (node (node (lf 73733) (lf 116560447045686) (lf 73733) (lf 73733)) (lf 15906349229) (lf 13691871426) (lf 16175194319)) (node (node (lf 46730922074131) (lf 15301836900) (lf 46730922074131) (lf 46730922074131)) (lf 104465954168998) (lf 4353854988144777773078) (lf 140754200363192)) (node (lf 7969822186296669536392) (lf 106115557138605) (lf 14832795852) (lf 13422362629)) (node (lf 1368103) (lf 117111747322053) (lf 62129454227529) (lf 13422960712))) (node (node (node (lf 1122313) (lf 868410) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 14027448519) (lf 141303419347153)) (node (lf 117110136348821) (lf 35737953542185) (lf 66526426882133) (lf 17248805055)) (node (lf 8117414157133615939732) (lf 12953575583) (lf 51682952740896) (lf 1089660)) (node (lf 127005875298467) (lf 98530627489893313900199942) (lf 136904835915977) (lf 16644186232))) (node (node (node (lf 1417373) (lf 13422510152) (lf 1417373) (lf 1417373)) (lf 7084346957107568115856) (lf 114912858317001) (lf 811059)) (node (lf 118207768879251) (lf 136902151184567) (lf 8120901657) (lf 3195149)) (node (lf 4362346525) (lf 141300197744801) (lf 130307497435301) (lf 13422878792)) (node (lf 3837174991453258285064) (lf 8486466157489704943750) (lf 9150666052578913616040) (lf 136349643374616))) (node (node (node (lf 1695903) (lf 125358687682646) (lf 1695903) (lf 1695903)) (lf 103915996881045) (lf 4280059004650550607892) (lf 7986798679)) (node (lf 3246879172297385738248) (lf 9150449853405433594008) (lf 1117012018828214424) (lf 3252619)) (node (lf 29140078370853) (lf 13624713411) (lf 130857454854310) (lf 16644104312)) (node (lf 8560081976655523119240) (lf 119311039013061) (lf 132507057823917) (lf 100067638165556))))) (node (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (lf 58827831894059) (lf 8560226109437932765320) (lf 1080994217999302828)) (node (node (lf 270353) (lf 14362312790) (lf 270353) (lf 270353)) (lf 846777897163456660) (lf 119311307415701) (lf 545000433883349080)) (node (lf 101715094462613) (lf 1548349) (lf 1810525) (lf 1089553)) (node (lf 99517145063587) (lf 55531042021443) (lf 62129454243941) (lf 11274616849))) (node (node (node (lf 1220741) (lf 12214681654) (lf 1220741) (lf 1220741)) (lf 11879702699) (lf 13758980293) (lf 1974385)) (node (node (lf 46732801187861) (lf 16107044970) (lf 46732801187861) (lf 46732801187861)) (lf 1515577) (lf 122610110881943) (lf 68727329366077)) (node (lf 50031738707987) (lf 35738356244535) (lf 6376087631) (lf 1089626)) (node (lf 56628540153895) (lf 8412634141899923931268) (lf 66528037642313) (lf 737297))) (node (node (node (lf 7379454313395251101828) (lf 116561118134336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446953) (lf 16040714443) (lf 9445818464107209818288)) (node (lf 1237015) (lf 66524279119897) (lf 66526426882121) (lf 17249018097)) (node (lf 12819112095) (lf 2398355985748246003744) (lf 6913024035) (lf 11274616839)) (node (lf 1384489) (lf 127007083520195) (lf 132506789388457) (lf 100065759117336))) (node (node (node (lf 385041) (lf 136352864600136) (lf 385041) (lf 385041)) (lf 3557187619) (lf 1080978823360118928) (lf 8121131093)) (node (lf 118208171532435) (lf 106115288703129) (lf 136903762043081) (lf 3244303)) (node (lf 106113677910169) (lf 141300197695665) (lf 1062977070777794724) (lf 737287)) (node (lf 92919941079177) (lf 3246987285079943315464) (lf 62129722712141) (lf 105564391079976)))) (node (node (node (node (lf 1335431) (lf 12080463924) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 1663051) (lf 62129856929839)) (node (node (lf 1319057) (lf 16107044954) (lf 1319057) (lf 1319057)) (lf 4353710855362368126998) (lf 118761551593620) (lf 545000433077911608)) (node (lf 119307817394325) (lf 68723570860085) (lf 68725718605909) (lf 12080021509)) (node (lf 99517413531813) (lf 97926681115943859833552900) (lf 66528037642343) (lf 12214255633))) (node (node (node (lf 188423) (lf 12885426234) (lf 188423) (lf 188423)) (lf 12819226795) (lf 14832771277) (lf 508967238280806448)) (node (node (lf 117108257235091) (lf 16107143280) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136309) (lf 122060287959190) (lf 68726725247036)) (node (lf 14832345243) (lf 35738356211743) (lf 14967038159) (lf 15436128358)) (node (lf 100616656707747) (lf 1630279) (lf 132506789404901) (lf 15435874321))) (node (node (node (lf 9887797121271134814212) (lf 126456722931776) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751783081) (lf 8781650092566125297862) (lf 958563)) (node (lf 47830836387863) (lf 66524279021593) (lf 8120901717) (lf 141303889133760)) (node (lf 14966579351) (lf 292766964886405152) (lf 59930162274341) (lf 12214255623)) (node (lf 57727112241189) (lf 118211393151171) (lf 136905372803273) (lf 116558433779736))) (node (node (node (lf 1302673) (lf 125358553464916) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 5839151171) (lf 8389566517)) (node (lf 7895918115861830975622) (lf 136901614280857) (lf 119311307448473) (lf 3178801)) (node (lf 864779649745617040) (lf 9445602264933595545760) (lf 4353927054535982596134) (lf 15435874311)) (node (lf 128105521160359) (lf 114912455614661) (lf 68727060930661) (lf 11275026472)))) (node (node (node (node (lf 1597603) (lf 12214288438) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 113813212455107) (lf 16175194343)) (node (node (lf 10134659219) (lf 15301689444) (lf 10134659219) (lf 10134659219)) (lf 105015777091735) (lf 52232641372183) (lf 141303956054201)) (node (lf 6789122479188201341064) (lf 68723839311925) (lf 8389369933) (lf 1089594)) (node (lf 6641602578041397330052) (lf 117111747289283) (lf 66527500754985) (lf 12885426193))) (node (node (node (lf 1237127) (lf 737338) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 15906611405) (lf 132507192107217)) (node (lf 99516339658901) (lf 31339772715033) (lf 1777753) (lf 2105567)) (node (lf 12684861589) (lf 106115691372703) (lf 423388948413939744) (lf 16643981317)) (node (lf 127005875314855) (lf 56630151028807) (lf 136905372803303) (lf 16107044881))) (node (node (node (lf 1286277) (lf 12885917760) (lf 1286277) (lf 1286277)) (lf 132503030833321) (lf 62127843418185) (lf 974931)) (node (lf 84023517546408279781031942) (lf 136901614297269) (lf 66526426865689) (lf 3219847)) (node (lf 4362346527) (lf 106115691389105) (lf 4280131069392286416932) (lf 12885426183)) (node (lf 31338833158153) (lf 7896134315035445444742) (lf 8855486620552901755048) (lf 126454038577176))) (node (node (node (lf 1433735) (lf 136353669906516) (lf 1433735) (lf 1433735)) (lf 4279914871868140961812) (lf 1744981) (lf 8121147495)) (node (lf 48930482233367) (lf 136901614182553) (lf 977398781112287384) (lf 3211591)) (node (lf 1351717) (lf 4765294659) (lf 128108608413863) (lf 16107044871)) (node (lf 128104447385737) (lf 114912455614601) (lf 68726792429645) (lf 131952670539816)))) (node (node (node (node (lf 172037) (lf 117659958689846) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 6241755205) (lf 16175194287)) (node (node (lf 46732801122323) (lf 15435907174) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168982) (lf 4353827965996922093590) (lf 140754200232120)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 14832795804) (lf 13422862408)) (node (lf 30239321546787) (lf 125907840344261) (lf 62129454227497) (lf 14227767313))) (node (node (node (lf 40134926082057) (lf 16107044922) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 14966989007) (lf 132507057660081)) (node (lf 6641530511650192507012) (lf 35737953542169) (lf 48934106603545) (lf 1958111)) (node (lf 2214846487) (lf 12819292335) (lf 50583441113120) (lf 1187847)) (node (lf 127005875364007) (lf 98531217785703672605851654) (lf 136904835915945) (lf 1015825))) (node (node (node (lf 1679517) (lf 125357748158536) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 132505178595533) (lf 679987)) (node (lf 100615985504407) (lf 101717107875993) (lf 66526426767385) (lf 3244301)) (node (lf 4362346521) (lf 141300197728441) (lf 129757943210180) (lf 14227767303)) (node (lf 3837174995301750325256) (lf 1646665) (lf 61030211084363) (lf 10201563160))) (node (node (node (lf 1695919) (lf 126458199326806) (lf 1695919) (lf 1695919)) (lf 103366442524836) (lf 4280040988602572242964) (lf 7986798647)) (node (lf 3246879176145877778440) (lf 9150449853405433495704) (lf 52233044189259) (lf 3187075)) (node (lf 55528357437477) (lf 111063963566275) (lf 127558852591782) (lf 1015815)) (node (lf 8560118005452542083208) (lf 128107132035269) (lf 131957302001868) (lf 12080070708))))) (node (node (node (node (node (lf 1335429) (lf 12080332852) (lf 1335429) (lf 1335429)) (lf 96218878664867) (lf 8560262138234951729288) (lf 1957999)) (node (node (lf 401425) (lf 15301640282) (lf 401425) (lf 401425)) (lf 1499191) (lf 121510330671253) (lf 545000433883349048)) (node (lf 119307280507029) (lf 35738222026805) (lf 6241869909) (lf 1187973)) (node (lf 125905424130211) (lf 46734412161093) (lf 66527500755045) (lf 11275477032))) (node (node (node (lf 1351813) (lf 131953610063926) (lf 1351813) (lf 1351813)) (lf 11879702695) (lf 14832738507) (lf 508967238281003088)) (node (node (lf 83418980840616371454885892) (lf 16643981418) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 35737953558581) (lf 119311441649815) (lf 68727262249052)) (node (lf 87421711769747) (lf 35738356244527) (lf 6376087583) (lf 15301640197)) (node (lf 56628540137507) (lf 8412670170696942895236) (lf 66528037642281) (lf 1187930))) (node (node (node (lf 237585) (lf 117660629778496) (lf 237585) (lf 237585)) (lf 91880723694654925561987088) (lf 14966972615) (lf 9445818464106941382832)) (node (lf 30238247673875) (lf 35737953443865) (lf 48934106505241) (lf 17249018049)) (node (lf 14966595743) (lf 292768064666533936) (lf 7181459523) (lf 11275395112)) (node (lf 26940786663461) (lf 118211393167559) (lf 136904835899593) (lf 10201022488))) (node (node (node (lf 647185) (lf 13422788680) (lf 647185) (lf 647185)) (lf 3557187603) (lf 5839167571) (lf 8121131061)) (node (lf 118209782145171) (lf 136902151184565) (lf 119311441666201) (lf 3227925)) (node (lf 106113677893785) (lf 141300197630113) (lf 1892455) (lf 1106010)) (node (lf 128104447402149) (lf 3837319124235667931144) (lf 68726792478821) (lf 109962437656616)))) (node (node (node (node (lf 1597575) (lf 131953475846196) (lf 1597575) (lf 1597575)) (lf 12684992683) (lf 58829979623499) (lf 62129856897103)) (node (node (lf 1450129) (lf 16643981402) (lf 1450129) (lf 1450129)) (lf 4353683833214512447510) (lf 120960574849172) (lf 544999333566283832)) (node (lf 101715094446217) (lf 68723570860077) (lf 6241820749) (lf 12080685108)) (node (lf 125905692598437) (lf 112713432342723) (lf 62129454243913) (lf 12215001142))) (node (node (node (lf 319495) (lf 13422362682) (lf 319495) (lf 319495)) (lf 16040452267) (lf 15906513101) (lf 508967238012370992)) (node (node (lf 99516339626131) (lf 16644014200) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558569) (lf 118761685827734) (lf 563013732344234044)) (node (lf 10805813397) (lf 34638576148527) (lf 14967038111) (lf 868357)) (node (lf 127004935774371) (lf 47833655337027) (lf 136904835916005) (lf 15436226662))) (node (node (node (lf 1286289) (lf 12885770304) (lf 1286289) (lf 1286289)) (lf 132503030849705) (lf 1712209) (lf 958547)) (node (lf 47832447000599) (lf 106115288719541) (lf 5973385241) (lf 3162371)) (node (lf 14966841503) (lf 106115691421873) (lf 4280131071041755430980) (lf 12214919222)) (node (lf 57727649128487) (lf 127007486173379) (lf 136905372803241) (lf 117657945423896))) (node (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 5839151123) (lf 7852564565)) (node (lf 7896026205551489900678) (lf 106115288604825) (lf 136903762026649) (lf 3211569)) (node (lf 1335331) (lf 9445602264933595480224) (lf 4353900032388126785574) (lf 15436144742)) (node (lf 128104447402121) (lf 119310502125765) (lf 62129722662957) (lf 125355600674856)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 113263389532354) (lf 132507192058063)) (node (node (lf 84672462880915) (lf 131956697071716) (lf 84672462880915) (lf 84672462880915)) (lf 101717107859607) (lf 4353854988144777773126) (lf 136904835801273)) (node (lf 7969714099905612644488) (lf 68723839311917) (lf 8389369885) (lf 12885426181)) (node (lf 8412490009117514285188) (lf 125907840311491) (lf 57731273269289) (lf 12886089792))) (node (node (node (lf 1368199) (lf 15301640250) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 5436465223) (lf 132507192107185)) (node (lf 117108525703317) (lf 66524279136297) (lf 5973401685) (lf 2105535)) (node (lf 14832345237) (lf 12953575607) (lf 51683221241888) (lf 16644087928)) (node (lf 100617059360931) (lf 56630687899719) (lf 132506789404873) (lf 16107315312))) (node (node (node (lf 1417349) (lf 116561655005256) (lf 1417349) (lf 1417349)) (lf 132504104607917) (lf 7583965261) (lf 974899)) (node (lf 87421443301523) (lf 106115288719529) (lf 8120901705) (lf 3227907)) (node (lf 35736342732825) (lf 106115691323553) (lf 130307766132901) (lf 12886007872)) (node (lf 3837174995301750325284) (lf 8486430125394151096454) (lf 9150634525732254580904) (lf 10201415704))) (node (node (node (lf 1695879) (lf 14228095060) (lf 1695879) (lf 1695879)) (lf 4279896855820162596884) (lf 4280059004650550607940) (lf 8121147479)) (node (lf 3246771085906328846344) (lf 7084382990303170461848) (lf 1117012018962530456) (lf 3227975)) (node (lf 29139809902627) (lf 6644359235) (lf 131407143297191) (lf 16107233392)) (node (lf 6789194545579406164104) (lf 128107668906183) (lf 68726792429613) (lf 136350717116456)))) (node (node (node (node (lf 303109) (lf 12214550582) (lf 303109) (lf 303109)) (lf 1433647) (lf 7315497029) (lf 16040911055)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 101167352037526) (lf 4353854988144777674774) (lf 136904768684216)) (node (lf 7969822190145161560200) (lf 105565801250972) (lf 14832730268) (lf 14228168788)) (node (lf 56627600613411) (lf 125908377215173) (lf 66527500738633) (lf 14228267092))) (node (node (node (lf 110512261243017) (lf 16643981370) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605737) (lf 16040730831) (lf 9445818464107210014928)) (node (lf 7822122132367603810436) (lf 66524816023605) (lf 5973401673) (lf 1958079)) (node (lf 4228112407) (lf 12819292319) (lf 6913040483) (lf 1187975)) (node (lf 6715398561535624495238) (lf 98531217821735768159698950) (lf 128108608430249) (lf 1187964))) (node (node (node (lf 1679533) (lf 126457259802696) (lf 1679533) (lf 1679533)) (lf 8855301943827497320592) (lf 132505178595529) (lf 531488534281470002)) (node (lf 118208171548823) (lf 136901614297257) (lf 119311441764553) (lf 3260685)) (node (lf 87045020344130017658339344) (lf 106115557105825) (lf 129757943210148) (lf 14228185172)) (node (lf 3837174995301750308872) (lf 57729796874311) (lf 1941613) (lf 98967321215016))) (node (node (node (lf 927837191354318982) (lf 14362165334) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366442524820) (lf 4280059004650550493204) (lf 7986667575)) (node (lf 3246879176145877762056) (lf 9150449853405299277976) (lf 423388948615282762) (lf 3219847)) (node (lf 55528894308389) (lf 1613893) (lf 1071984270166769830) (lf 1106044)) (node (lf 8560118009301034123400) (lf 119310502109321) (lf 131957302001836) (lf 105565196386356))))) (node (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 11678351531) (lf 8560262142083443769480) (lf 62129856929895)) (node (node (lf 663569) (lf 15435874394) (lf 663569) (lf 663569)) (lf 2287648496959042666518) (lf 120960776315076) (lf 545000433883217976)) (node (lf 119307817394327) (lf 68723839311931) (lf 8389369947) (lf 10201636888)) (node (lf 99517413499043) (lf 55531042054213) (lf 57731273498697) (lf 12080021521))) (node (node (node (lf 1613957) (lf 136351656640566) (lf 1613957) (lf 1613957)) (lf 12819243183) (lf 15906480331) (lf 508967238281003056)) (node (node (lf 86321931657363) (lf 1015914) (lf 86321931657363) (lf 86321931657363)) (lf 31339772813353) (lf 122609976533143) (lf 68727262249020)) (node (lf 10604478619) (lf 35738356244511) (lf 6376054863) (lf 15301910628)) (node (lf 56628540203047) (lf 8412670172895966150788) (lf 62129453998121) (lf 15301640209))) (node (node (node (lf 368657) (lf 12885639232) (lf 368657) (lf 368657)) (lf 91882494649641645491191824) (lf 16040714439) (lf 9445818463007429755056)) (node (lf 47830433718291) (lf 66524816023593) (lf 66526426882073) (lf 17248952513)) (node (lf 14966579355) (lf 292768064666533920) (lf 7181459491) (lf 12080021511)) (node (lf 31338833174565) (lf 127007486189767) (lf 136904835899561) (lf 105563317338136))) (node (node (node (lf 385055) (lf 117661971955796) (lf 385055) (lf 385055)) (lf 3959873587) (lf 6107603027) (lf 8389566565)) (node (lf 118209782210711) (lf 101716973658265) (lf 136903762043033) (lf 3227927)) (node (lf 725166411895472272) (lf 7121298999747529801888) (lf 61029808365639) (lf 15301640199)) (node (lf 101716705222823) (lf 3837319128084159971336) (lf 68726792478797) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 136351522422836) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 58829979639883) (lf 61030076833871)) (node (node (lf 1712273) (lf 1015898) (lf 1712273) (lf 1712273)) (lf 4353710854812276670486) (lf 990910679573102740) (lf 141303956185305)) (node (lf 119307280490633) (lf 68723570860061) (lf 8389369941) (lf 12214902838)) (node (lf 125906229469349) (lf 117111478853827) (lf 62129454243881) (lf 475153))) (node (node (node (lf 581639) (lf 14227767354) (lf 581639) (lf 581639)) (lf 12819226791) (lf 14832738501) (lf 508966138500743216)) (node (lf 117108525670547) (lf 35737953558553) (lf 999917878962077846) (lf 563013732344234044)) (node (lf 12684894365) (lf 34638576148511) (lf 122609909481630) (lf 1089642)) (node (lf 100617059377319) (lf 56629748359235) (lf 128108608659657) (lf 868369))) (node (node (node (lf 1417361) (lf 131954281152576) (lf 1417361) (lf 1417361)) (lf 132504104607919) (lf 5436465225) (lf 958515)) (node (lf 47832446984211) (lf 101717107974313) (lf 66526426865737) (lf 3187075)) (node (lf 1318945) (lf 106115691421857) (lf 4280131071041755430948) (lf 475143)) (node (lf 57728185999399) (lf 127008023044291) (lf 132506789159081) (lf 10201284632))) (node (node (node (lf 1695889) (lf 14227947604) (lf 1695889) (lf 1695889)) (lf 2213861519564692815892) (lf 6107586627) (lf 7852564533)) (node (lf 7896026205551422750854) (lf 136902151184553) (lf 136903761928345) (lf 3178821)) (node (lf 11208532131) (lf 9445602264933327044768) (lf 4353927054535982366758) (lf 868359)) (node (lf 101716168319113) (lf 128106595147973) (lf 68727060930637) (lf 126455112319016)))) (node (node (node (node (lf 1089541) (lf 109963377180726) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 13826097355) (lf 132507192058031)) (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 105015642742935) (lf 3468384250458863616022) (lf 140754200363224)) (node (lf 7969822190145161576596) (lf 68723570810925) (lf 68725718556749) (lf 12885991488)) (node (lf 8412526040113556504708) (lf 125908377182403) (lf 66528037642341) (lf 13422362641))) (node (node (node (lf 1630343) (lf 15435874362) (lf 1630343) (lf 1630343)) (lf 35737416622121) (lf 14027448523) (lf 132507192074417)) (node (lf 117110136316053) (lf 66524279136281) (lf 48934106603593) (lf 17248936159)) (node (lf 14832607389) (lf 12953575599) (lf 51683221176352) (lf 1015813)) (node (lf 127005338427555) (lf 56630687948871) (lf 132506789404841) (lf 16643981329))) (node (node (node (lf 1679493) (lf 117661166649416) (lf 1679493) (lf 1679493)) (lf 132504104607913) (lf 7583965257) (lf 811091)) (node (lf 100615582834835) (lf 106115288719513) (lf 5973286937) (lf 3178765)) (node (lf 2214830105) (lf 141300197744817) (lf 128108474179749) (lf 13422362631)) (node (lf 3837138962656239321096) (lf 8486466157489772093574) (lf 9150666052579047833768) (lf 131951596797976))) (node (node (node (lf 1433759) (lf 14362034262) (lf 1433759) (lf 1433759)) (lf 4279914871868140847124) (lf 3394597273064513765396) (lf 8121147447)) (node (lf 3246879176145877778452) (lf 9150449853405433594024) (lf 1117012018962432152) (lf 3285391)) (node (lf 55528088969251) (lf 13356277955) (lf 130857454854342) (lf 16643981319)) (node (lf 8560118009301034123428) (lf 128106595147913) (lf 132507057823949) (lf 11275305000)))) (node (node (node (node (lf 565253) (lf 125356540198966) (lf 565253) (lf 565253)) (lf 7449485359) (lf 7315628109) (lf 16040911023)) (node (node (lf 46731190542357) (lf 136354877866086) (lf 46731190542357) (lf 46731190542357)) (lf 855785096552431766) (lf 4353854987594686316566) (lf 1153058409375531192)) (node (lf 50031738724379) (lf 103915929829532) (lf 1826911) (lf 14362386518)) (node (lf 30239724216359) (lf 125908377247941) (lf 66527500738601) (lf 14362001425))) (node (node (node (lf 6198790635083801870468) (lf 1015866) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695672361) (lf 13893198023) (lf 9445818464107210014896)) (node (lf 7822230220957683957892) (lf 31339638497305) (lf 8120901719) (lf 1827007)) (node (lf 6375596055) (lf 864796144030826654) (lf 7181475939) (lf 10200743943)) (node (lf 8486285992611741450374) (lf 113812943986883) (lf 136905372803301) (lf 92369177608216))) (node (node (node (lf 918828892453732484) (lf 13422641224) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691421747) (lf 132505178579145) (lf 8389599349)) (node (lf 118209782161559) (lf 136901614297241) (lf 136903762043093) (lf 3162383)) (node (lf 88521357631641) (lf 141300197728433) (lf 127558718357668) (lf 14362001415)) (node (lf 97318121824421) (lf 44535120453641) (lf 62129722712165) (lf 100066832859176))) (node (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 101167217803412) (lf 121510599237829) (lf 2039929)) (node (lf 88520954929301) (lf 279256166205636650) (lf 423388948615282714) (lf 1089543)) (node (lf 55528894341157) (lf 46734143692867) (lf 130857387475110) (lf 10200743953)) (node (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 131957301805228) (lf 109963242962996))))))
set_option maxRecDepth 524288 in
private def p2477936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb143c48a4f01f9297e51487b90a92291c3d084e70f02056c271879902e612cc52f878d14ca1e140be803b058a1e2407e82d3149d2996046808905ba07fa52fc67b14bd292651487b902e615242c08a490f6a291c3d084e30f32161c52fca430f5929262c0808d0112166c2cc87850f3207fc27182dd14921e8252ec661149719cc52f4a29896628a43ca866102e6292c52e87ad14bf16143414a5d8cc2297434482a305620b1c52f878c94bb198404680890b02167c52e87849497152433987ad14c61a2c2c085971495298e33b878d0ce61eb415182c714bf1e140468089036607d252cc2cd06e128a60b98a290f42297c3c2817d0b3e29643c486770f1a262c06f878114c30b2c3454a5f811a022452f86730cee1eb43c681b305aa07d252fc661011a0224341858114bb07fc52dc2a30d0d28a6330808d011219d452c87850d06160451481fe94b319842cf868287030e041d683e494af11ac3664a55816e09fa529c50306fa1232528c1a30ad9293e04b827e9437023c04685dd0bbe286a526c7ad1497290c3da4a498cfa1e32523c6790f5a16cc52146fd89c6137c3cc83870f3905560aa809d01ed1b4637e86d08dc31b840344a458756126a521c08f011a014402786130c021902520c0cd051928fe22b8624947b097c1454a3b82a60cac1a44a3985d207fa50cc08d01160af41558a190f2928de1828346946b19cc3444a33833215aa518c467145f141423a46d78dae012a516c53f011e02342ee85df0f6a191c30985810ad21eb2515c3030d5128a61518958944f07f40d9878c944b1194511c0a108f128862de82cb0f09287e2ce8a108d9f0b2434346cd8d9e1b3250ec3b50929286650c878c9437191c3da4a19866a0dba50bc3130d5128560508272942717843524a11870e1532478c0df11e1283e2f2854c941b05bc14a827e94170b54504c1b303f9281e21684290ab5281630b81b70af1280e16a829893970f444e54a0180260f3c2bb857b0c2e06f24f8c9f114021f942cd885a9403169c2cc87ec93ff185c32249fd8c261eb24fdc04f00a2023c300864693e327c444a49f98b020094013871b0b4227de2af872693eb0afc4f9c03b01f927c643085a10fe527be4f7885d0b421fba4f7c5870b121f924f6c4ab07e212c24f5c3370c361b024f4c61908ba19124f3c3c70aed2796309857693c716a44f0c2c70d15277e27084ac93bb16d42bc498d898626324edc4c312b12766191834693af199415e895893ab06a40fd49d383560a724e8c673139f164434149cd8b021a0a4e5c6150aed27263328684938f12cc34549c58cee1a124e1c5210a6927061d5857e937f16a434549bd83320a224ddc72d0bca1c924dcc59f0d0926de2d28684936b0bac34c49b383320a724d8c4e70d3926be175869c935b0bac34d49ab831e170c2ae49a9858625824d3c2e112b526962c5868a93470b8412b83669343168c345499f856e19dc343499d856e11f24cdc4570a71244e335891293330a8c34d499786ee0f524cac2d30d39264e2fb805e9323164c342498f873a156a4c6c6750d05262e19a8942931314844bb49878a7a15a24c2c3b5130714f42b64981836615e24bfc24303b925f6223864492f70f242bb4979845e01f24bbc5070a6925d62d9869692e70eac2b4497185a61a6a4b7c2e50d3525b6172894892d7197c46a496986060d1a4b3c5cb0d2d2596133828892c7174449b447d8cee257223bc4770c9a11f24b0c6650d0d257e209837a92bb197c343495b84ae0dba4acc6750d0d255e1cf805e92ab0b4c14d4953860e1aa24a8c393090d253e2dd894d85de1a624a5c4df0d39252626f869a923306cc14e401f803e006c48c494785ca1a624a2c4e30d2d250e166829a92831b1c1b7493f85de24f612b81fc92770b3c14e493988ae0fa200ec01d003609d249bc2e90d3924d61d583e49267063c13d49318a0e1aa2497c2d90d3109de338827484df09bc3278276925b184c2be492b85b21a6a494c3c9122d249e1ce8408924b16b434b492389d21a5a490c3ab0929247e17286c90d3124761e4857a8deb1be437a491b8cc61a2248cc46708f5245e26e84ac922b0b4c14e491384c20c2c13849118cda0e1c2a8490f8a7a153a486c39f09060a0418d890b8632017a484c4670cb9241e26f84aa920b157c2ae84310bf2017a481c55f0aba10c41d04233888e08ca480c61f088e01f247fc6630d0523f60d685bb0af508ce119807c91cb19ac47248fb834a069c46fc8df000123e60b9856091ef033414548f583460a22479c0cd093123c627284ac8dc31b8436cc04b0da71b4c36c48ef8c0e15aa366c6cd000123b6000804b0d9a1bec36b48eb89661a0a474c58b0d05239e2f588e586261a9a471c3c90951238633c856891bf01a436886fd0dc12376370806891b70ac434248d984ce1972346c2db02351a2e34686490d15235e06f84ac91ab162c339868491a706cc2bd48d18cc2165c34248cf8162122a466c18304fd232e05b848a91930e74463c18f0abd2316404858b1019230e15e88149183205416387de917f21b42c58870917b12fc26a8856917722e440a82bd0ff122e615582b10ff922de45a8897113e160c45448b5916a22442c58894916b16142cb889c916712fc43c48b19162132c25f8866916321cc25a8880915f1a0c330866310d5) (ReplayFast.packedGroup 6 0x2d063648974967f1b244b74b3d8b7e1a7259dc4dd11c52ce6047808d0bba191c2d587b10bca1ea259bc4b308f92b5e56b847c966b16142c887a90f3213745884b338f022cc606f878c965f063c0fa4b2d8c0e15a2557c673155d2a86130830515412cae2f58a10965318143124b2785da0d9a592c4d50d152c8e2c286610d092c8651f8798963f090c1a54aa7897a2a9a58ecaf10f112c6e2f287b0962316042c88b1096330d4413d4b178b5a15e258ac4db0d152c4e2e289269623249c3cc4b0f88d2148425f8494924f023c0448926961b12f41da845707c12c2e2d184cf11fd2c262df8646960f063c582c5b10abd2c0e3368a7a8dc71b8c0344b018b56156a57fc46909312bf6330854e944f0b2c513878495f711a4290849895f301ac39e80b7016203a257bc4010f312bd6189866b0d5d2bce265868695e3022c04482eb09da2b52577c0c309392bb623488f295d71b14046808b066a2ba616c836e95cf1e1450587ac95cb0ac423e4ae386161ab2570c65f15bf131c4ac4add82fa076256dc5eb0d49040e035873d0206024c0744ad9811e02242c0859f08120e743d44ad78116022415182ab056e1e243c084e115ab02dc08e4ad386262b4633586a8959f0b7c08d4acd80a2013428e4acb8b761e12564c6070a8215a2563c45709aa14c2562c25f04e12b0e26b853a9583022c04482a305620b243c6878101be138408d4abf81be277a367c4d90d9d2af6337817d121d2aee27389ac9573132c47f4ab78b66191255ac08f01122ace1e485b909c6101a558c4e30d392abe33184cb11d12ab62668a8a9557028413a4aa989922a9e22b8530954b13441c384769547097c32e4aa18cda2a7e0be8270953b090c1a24a9b8a7a197254cc08b01122a5e06f82d702352a5633184d30d112a4e06f811a9523198c26986ce943b19e450e4a8f88ca29ea546c37d08e92a2e0ad8534951319e42328a1c950f022c04482a305922a1608d8780950705f413a48f38cfa23ca540c24303b5289625d8671144929fe121862694f70e1c23a4a758bca153a526c46508e9291e046808905ba28220e8c4b303a213a43ce8a77145b143c3de41d183a21e620e9c53f145907463d881c50a7e07440e987b5145b177c2a74a1b819a1e320e9c1d30a92291c0e287b1011e023436186990b661eb41da890f0bba190c3028a2c83a707143d8853f0d261a5450d854e83a315242c085990b0e2932060c4b3012e03043c08a750f3a19b40e984e709de07443d041d38f721ec40e280c10f0229d43ce853f03a61e8427287990b3a24420e9c7b901821e0453a849109e203043c08a750f3a1194336809702221524259808f011a022439e804f0e0a29ec2c0859f0b0a074c3c287ad03fa05bc0cb80a9002a0f0c201837d08f529ee33a8549115d29d625984ed09c213ac3dc87a10f32198433a859d0d0529c628786a4818307142a4808f011a0144027804d0e0a03c41a187bd0c0229c43dc8a750b0229ec32387b50b32166c3cc878509d2030453ec2e90d3129ee53c850f0f3a13a43cc85990d861ed253cc6670d4929de232847894eb1ec429f81c50f7a199c2a74a718f7a199c5384a27811a022415182b7144d29c63d8853f0a92153c52fc5810b2e16145264a498b2e1a2a514c4650cb9287e0dc857a9337056c4cd46fd8a0a11e21a1c7b10bca1ef20e9c08d011216042cf81ff0f09072e3308a1e839316042a741c58f6228a43dc8a49038a07240e541d186861e620e5c53f02e6297c3c2817d0f121e5425981cb012e074c3d081d10f0213b4277879d0f3219b41a1c465070e11ea0e8c7950f0a072c04b81d30f4205cc25982c514e2030c066827b0f1a0c0c14d832102b60b1407e81d10685074e25984e309ce1e643c0815b00760b1407e41cb82e609fa0e4c1c50f2a292451487b909660a8c34a81d30f120ba416982eb0f0a1e343c087910646099c1458289019a06640e581c903461e843d684e30dfa1e641f28a73875615ea538c4b314df056c07b41d38d2a0a8c0b9808d011205f43c282dd03f21e340cc825f05120c8c3c841c594521ee40e282ef05ca1e140be8788838b292451487b902e61ec429f8a5f0f0a07142c0859b03a61a620e2ca290f720714532c6c50d31074e36487b4838b1ec40b9853f14521ee45248a5f0f0a1e442a4808d01160144027868f06de0c843de86010bca29942d985b90f6a1e6419a878d04ce074c14481c514cd074e25981d305661e04276879d070e24e2535c2670515299651487b90d1e1e1452487b10a7e023c04687ad14ca1ed432186050ad60cd40d1878c94cb1eb42f287850a7e181c2b581c50c4d297e046808903ea07fc0cc85810b9a16ec3da88ef0f59292651487b902e61ec4046808b0112292452f879514ca1e240be878505de07fc34785bb06de1eb433d83350f192996324853f05ca29943d086fd141e1ef2532c08d011619f43c683350d8a0dba52fca4914521ee40b987b10a7e297c3da85df14d629943c2817d048629a43c4879909c613bc3d0878102b619f4162834b0f1a0c0c536c2d304f529963248a650f1a19f43d086fd0a9929ae2ef8a6b0f3229a43c285bb0f5a181c51f4a6b89c616e43d086790f5929a61218a6788ae18ba52fca290f7205cc2a484b3148e1e8427184e70f321e040ad8a5f0b9a1a543c2817d0076)) (q (ReplayFast.packedGroup 6 0xcc2564c558fae1f4c5d887c881db052c0764c53898a23ca628c5071111313e06087a8941f2dec5074c4d8a7e153261acc351146179444a4c4b89ae312622b8c4780760f9a622c025004609fa621c14b01d5310662084d509b21f22620c7d909ae218a61fc399080130f61c78400984330a46104c3b8b36169444b40438112010a61cc26703360a3261bcc370fbe0abc3df4c37858a0ab43e14c358bc217ac4494c3389b21f42615cc23185617ac283888498631f3c066881c985f122c09a8486985b039414d4c2b98461a9c1858507100930a625f84d90f99309e25f8754984b141c3724c15801e3052611cb430d4a17ac4034c21910213043ec4c1f900612fc4074c1d806e00d42bf49d985460bac16987d7104a056c4ec4c1b8f820b7c3fc4c1982fa244a60bc5830fdd30560588ba384fe09f410a8194974313a447ac5b90d391df613082b9153d1de619182ad06891dd627487718b8a1a723b6c67b0ec91da60ad82c506951d961338323055a23d23b0c4c111e51d763368ba08eb312dc54440158e6200523aac71f0ec11d4638e875c8e9b1c5c3aa47498e1e1d3239cc7390ed11d1639a87648e5f1cbc3ac47418e361d4239ec70d0e911c8e38387408e0b1cac3a246f98e4e1cf237bc7090df11b9e38986f68dcb1c8c37342238e0a1b92018c021006101f61118ba280870084021403f804200fa020c02100810036006807c8017002c03e4009801201f200ac77500291d863b080148ebb1d7400a47558eaa00523a6c74d00291da63be80148ecb1de400a47598ee200523a8c75900291d263a480148e831d0400a47458eda005239ec76900291be63a280148def1d4400a46e78eca0052372c73d002901ce039801480e301c400a4037806e005201ac035002900c6018801480eb01d400a40338066005236ac6f70da9000637c80008dbb1be437346db8df21b92025c6db00951b5636e804a80031b540004c138b1616042c987f3031e16444308c11873a157a486c0271219264e33c8992976b17ac53c4ba18b0e2e82500c00d140123ee01688fa83e300dc0f84a9585862a52473c66711cd2eae33e8bb482ab0aec0aa49fb811a27ea34fc2f30d3d2af616b8baa9433162455e49eb8d8e27aa4ebc2a31431240625f89d6848f00dc480415d810a091a052c08302b9006e00d80a481a700ac06943b9805e0ee21dec02f07790eee01783ba981b17145584ba3811a3032523c08f1745265e01b899688c716ec52343d9806e0f621e9c03707a50f5e01b83d687ab00dc1ea43a5804e0e92021c0310085118604784608847023c23140bb804602ea05ec023017902fe01180be84b7023412d4259811a09620b5c08b02d500fe018803e808300c402041678116059a119c037046503a601980e881d700cc07540ed806603b20dec035037903be01980ee8743009c1d0425d811a09720b4c08b02d1070601a81c0837f00d40df43a7804e0e9a1d1c02707450ea601383a8832f00940cb4195804a06520c9c025032510562118414981f131c4794c0d84160972605c15b05760d1a604c03d0235301e46a886c980b165c3414c0387a215fa600c16506e12ffe224843b0c892ff631f843d0c8d2fee33288d497f323cc3e54bf783c6100a5fac03d023929ce0cc8a7297e706645ec4bf185de2f2a5f7c4d913512fb633586a68dbf0e6c2b140698dbe01a25f5c14f0a750e2e1f383e906e60e2a5f4c46909292f9e2f086a697cb141c4344be38c7e10b43224bd984be19f40668bd897c3171c34e46ed8a7a21aa368c6d100011b4e2838a12848b091402586d30dd92f7e2ef886e8d3f1744277869e97bb00f40894bdb875615da5ecc2a905192f5e28386a497ab05cc138454386061a9a0d2c67b034a150c2b54bd38ba2138c34f4bd18ba21a725e7c37d0aa12f361e084a89327264c2b44bcb8b8e1a625e4c5d115612f1e2e8869e978b11a443449938cae126a37dc39b0ab5124e249828c8bfb17e44c945fb8bf601742fe46f18df61bc25e1c1b305312f062cd8a7e977f204c33e8830977b19d433b881a977706e41504bb98c9a19245da4bb7829205344834bb5819a131424d41f187a610e4223864083df07c40f7840897670d6c1a882989763115c303858d175f17843124b238ce62c8a5d6c27f04f604cc05e4bab8666036c14d4ba98cf62e9e2a0865c974b20e4183884c9207240c013855e974710b42304ba18a7a28425cfc5410ad52e761338b9b86460a225ccc5cd14f92e5e0b981d8972b19b423a4b9384ce2e4633d88f492f300d44bc4b8f8cf619725c6c24d0c3619125c5c023004e122a5c4c4c908ce29ea5c3c4e312cd2e1605080fc9707098412f8812970319c4337886a921315044844b7f89be12225bec4690cb92dee29e853f11352de633e88d896ef05f42a746df8df61b7a20ac37908292dd644684e910b12dce1da8b718a422d8a5b7c023004e12325b6c6130f692dae25c88fe96d319843414b6784c209c25b2c0c309352d8e33c849496c3068c2b743e18b060f825afc6c30d2d2d76121862e95ef023c04483ab076a2bda5adc5830a992d662ad8465096a2a32589c4e916252d5e3348ada96ab19b45084b5389822a2a5a8c3070d552d3e33486a4969b169c5344b4b951a156a5a4c15b068d0f861c383e0968f1b1434d4b458bca1a925a1c30b15a1) (q (ReplayFast.packedGroup 6 0x142c5694df7846a066401080250b0207340fc8708946f0a941918a369beb05040774d1f8b761a72000c38300012856189866b1429149e2938d1e9be7028413b4df18a1e2d5a6f7c6c90b961a826f6c5cd1ba537ae01380250b02157a6f4c4b312b9379e26f8b8a99bf19c466f4ddd855634426ecc70f000e00140018dd90e8a000c00280070e7231646ee871c9bb31c4c0018007000a376439e8739184a2d0a4fbc581004e00942cb89f69bcb0aac6f1c6770d11361e2cd8d869bc302846bf4dd9804600946ec4ddd8cee37746884ddf8cf60ad44db4ddd85460aac6edcc450e193766172827e99df0c9c6774dd789ca12aa6eac521154d2dbe0d78331053d045600380050006140c2878b6f0ea103ce0a780c30046008425980f3022a1c1a6e9c021004a37326e8c6651371373e26587449b9b095c0ff4dcb8a061aa26e4c5771b8f15ec30b81bc9b8b00546e1c2431aad370602a8021004a36fe0fd81ff044a097213bc17d04ed36f60d1867b0ad536ee179869a9b7301e41ea4d1b8046008468d4a9f86262a7a6dbc2430ef136d625d88f29b67047408c814102d136c62348a1c9b5f056c29d4dad8b0e14f4470c3b511c136ae1da8c489b5317ac00a4da78cd2369628789528d5f0c4c3574da38a1e1aa26d0c4b51b3f11944794d9d855e23de33e88f69b37197c16589589b330bac6cbc0b704f9365602d80590c01364e33c849a9b1f19e46c74d91876a2eaa6c7c3b51b1b16542b64d8b86ee0f6224ec4c10a4e12726c4c18f0ab936163338313057205f46c24d878cde358a6c2c54f0cb209c26c1c2d305a230826c0c2d3053135fe338830b04e511ae3628c7e875b11ac1d6849a9afb06cc16e81fa9a431b2469049578912122c09b8956921731a44854d7b807a1012477c54111dd35e6005800d006533961608ce49aef12b422289969aeb13444fa4d73818633c2580c39f16010fa6043808107d21e5a6b8c37d1a9d35be04980ba9adb165c3f64d6b85861efa6b4c0a101f1359e108825a9acb0fbc1bb83a29ac705f40e94add805200b456e87669ac3021c042862c9abf07740be87a68be30b0415c8850877b135c1de45ef8be2357436b85130bde1a926aec515061e1aa22f8c30d0be21a9a6adc1db03b208240ae4d598b5a15726abc2c502b60d226aacc790d09238e2d7898e86b3238c1ac86f09aa7119c23a4d51873a35326a7c0970919353626e84869a9713842444d4989de1dc26a3c2bf142935161ce848a98d7021c6354d4389be32962d6869c959f046408d812d02d123d62dc897a87731bcc1dc48e381be139c08d46d589de23d21ddc0df09ce2b3a1bac3750775178e27188e288ab0c14652413b88ae33a2052c5350a6204ec05284550da9114e22985e30c493506284811f09fd27060cc89c09a7f06ec2bf4d3d836a0a621dec03b07ce0ef41f44d3b805e00a464687569a7316bc4bd4d3787560f9a69ac087010614ea1d8c44f07620f9a699c307169134c63c48009001a002c39e4be58a1e2f92697c131023934b668988691a57141c5a14d2980161bda693c00b0e89349606180fa9a4717ac4874d218b7e24ba68fc44f0a71347626f84ed0f99158e1ce85629a37037c08c4d19897e25625b3c39d090d0c265b3830902ea23b268bc397090d345621c863c847f17c411f86269a27143c5a14d1189962572687c15b0f8134361c383e49a1716d44bd4d09993a0f3c4814d07899a26a2682c3a10ac1302e1828c0a9a0713bc6534d0189ce324a67fc4e5079212b267ec1b907a233b20eec081010a077267dc87d18fe1f5267cc4e319110c26184817916cd33de2778c8899eb138c2044cf38c4e189411c8c6a99e3119424c4cef860a054c1a34ced801a002401a4ceb8076076a674c03b07d1339e2d5855c99cb05f45b34ce3879223c2670c0c301ed337e282846719b531fe2738c7e99bb115c26b853099b7133451143bd86e60ef266cc0df1251335e63b868499ab137c34b4cd38f561dac3704cd18b52216a667c03b199b056c07d4ccb85821a12664c4e1198f037c2554cc58abe156c10b81929987281c2304cc185ae1bc606f829a8ddf1bc43774cbf84861da265ec84105b2205a65dc5ad0b7e328c22b889c997318f465bc44d0a6132d65548856996706f4658c01302de240a657c465092932b625a84bd10a932ae2828aa8995315045bc4ca78b8a1a5a652c24305720d12651c5ad0b8a2172650c2f10d41327e22383d29243248464ec5ad0aed326e1cb837a993310e42304c978b661a6264ac4ed19270b7c34d4c9181860a6a647c4ed18fd323622b83e6991713a4644c5b90d2d321e04380830a71321629f865c990721e429088848f4b1e94006800900161b92640c19903b531fe178869a8dd30b6414d46d58daa1ba2286c50d071211d263ec8050a42200a63dc8690a42219a63ccc79058e0af43ee4c798fc60b043fe4c7798ee0ad416087f898ef1f7415587de98eb0b04343477d860a1df2639c507111931c6295852d001931be21d8445080d31b61918307068931ae22a84510dc131a605c831b04f91276066849c98cf319c3ef82cb0f85319e15b82b50f7d319641185e5103d318e26a87e498c317f402f839f0ac108b6116823102e1317e0db857e98bb16d42bb4c5b977a1a0a220c44508820dea62cc05700a614745b74c57806e) (ReplayFast.packedGroup 6 0x2c00680090e451cae12f867d0cde2a6a393c60710151c7e3ee88090ff21ff43b687fa8e3721ec5c988308483090437040038006242a389c0031af11c3600189568e13000c67e4707800633b2381c00318c101ce001807280e3000c0384033800600ca03ac00300e900d600180348cb3000c62b4037800600da2fec0031839144600185fc88f7000c5d643898006241202fc00300bd0c462348b7284ef084412e426f8b4a165c37b818f0df1098e096836c81e70aac4e2402785c22cba012c2d5053d008e06680f68043186c0df401788761182003c0a104ed00162e686a08007005c0038005000600846e78021002e03cc00380050006133425a87070eaa0b7c0114021802e001c00280030ea212cc5c54017804e1c9c0798007000a000c0108025002e1c1c16f82db04c5005e07980250042009c3938007000a000c00b870d05a60b3c13140178006001c00280170ea20c4439c826f0e560e2401387270cde00840038005000611ec3a2868b12b2167432c875488f7009c3938007000a000c6ed86f71b0a27e42748b8a8713009c3938007000a000c2f2872e870716dc4c043118006001c00280270e4e03cc01280210621005e0138727004a00840798007000a000c00b83118e9a0b6416a82638e8a1bdc0eac59f0d15005e05080270e4e00840ea802101420c4413180270e4e19bc00b847a84ef168413b4263804e1c9c0be866f0cb609d200bc0210142009c393831102fa19bc1c4838304ea009c393866f0e06005c32d826308f2144436b4311804e1c9c3378709000e001400180f3004a0b743a2826f0e5606cc01080270e4e1a2c4fb85810b2e16743aa87310e820f24496426f804a009c39380f3000e0014001871305ba1c6a0eac31102fe09ba0bdc23d02f6075238bc66f0ef91c4e003800500061bdc389871f0e2e1cd401387270cde23b239ac7350e1923b6013877d0e4d1cd60018007000a0094013872701e60b4c38d471f804e1c9c01280f3000e001400182d90e3729743a246ff81ce0a8232cc74109ba2e2a13bc17d04ee196448846e78cae11d2132c14106dd098e37f801704ca098c3664115818626ca029c5810d1500960038003000a311439e8739000e0014001811516861b9a010c007000a000c15180210ea200943a28c450e7a014c15e871680a7001c002800300421d440128745004e1c9c0298a5d0e09014e1518007000a000c0108751004a1d14622873d05821c246e980f2804b0a8c00380050006311439e80250e460afc15d87090e9a37b400a8de70e3e00140018007171613a438d80530e7101562348b7080a704546f58aa6804b13b45c5402381e6139c68d4021800a000c00382a31bb21cd4622873d18561c5c15c82bb0e121c1c6ed8705004223b470485d10e81008607980530046008419e8025052e05a4089402580aa008401281f503f617345a44e0981e60a6c06180df0e3e1194700c3b51b2530ae1518dd90e6a311407980270e4e19b4003800500060cd414d80c31c02037c38f8deb19e219e43958a650b661c4c00a8c2b0e71380607982a3066a0a6414d86c5000a000c0038c450e7a014c39182bf0e1223b40f4836f1bf705040b348ed85461a6436188ec9bd7001c00280030a421b926edc0f3004200946bec5bb1af9376615180270e4e03cc02a8021004a29743958ddb1bd61c240d981f503f6089c2c085b704ba376447f4deb9bb603cc003800500060b1c19a874c9bb703cc013872714ba1cac1518007000a000c5e1829b0dee167c16588ff0e0e19d406f87549bb303cc339872b1ba70cd45e14dc188ca126a5a4c22704b92c1618586a693ef12e44ac470f845e06fa02bc4d11ad1009e3878735004e009402b87310b7e157a02bc623004e00942b0805500ae17fa476c6c51b811c3e4fb872b004a009c2af85af0e36001c00280030e1e1bdc6f588ed164927de003800500061c3c37b88ed1bd619cc0138023000e0014001868b0d0a12cc331848b0ea123b615182c11bb51c3e003800500061c3c38288ed0ce61cf43328b050e9a2d246e9801513ee1a0a6e9c0f305aa170c6e94b4981e60b540038005000612cc6ec8d1b1691376600380050006309a5a4c72309a63802582c027004a2c142e1855e960b0014001800711da1cf4332870f0e0a0af446a801491db03cc01180250e3b0b3c13f470f804e009458240f3800e000c002870f0e4e1c743a280f3096638246f5868a8e1f001c00280030e3a1d14330870f0cee03cc2598e090d0d0dfe1bf88ec8e3b376438b870f000e00140018dfb000e000c002871d0e1a008c012827f05d61c8c14083031c1237645a4871681e71c3c07986770cf61cd43958e0b0e62383636189749c1703cc38786770e6a000c00380050e3a1c34011802504fe0ba437b82eb0e460a041818dd9197e1c5a079c003000a001c38780f304ce1b9a079cdd90e2e1c3c0038005000637ec0798e098e3a1c341518c449bef19a428586a881e71c743868dd90e2e008c003800500060094079873504fe0a04175830316921c8a079c70f05160a2438e870d1bb21c5c011802505020c0c1a3834501e637dc3454e0788ce142c23c49bd84be0a944de4e058486380e22b862c9c032e2c3a84dff89c2122a62cc5b70af11c766ec8717000e00140018c590e721c746fec50f15a537ee19186e69bf3)))) (q (q (ReplayFast.packedGroup 6 0x6f42018b2980260e9a060c1270f3a040c3cc8ab50f4211942dc81cb0f1213342a4808f011201442bb83c3074e10246b18b290b7215e42a481b905a603045d14d63824e1e740818799156a1e8423284cd08c62ca63c68e53019a3962521c0cd0e75153e047808900a215dc4bd83c309ea0e9c20441cb824e1e7405081030f3215243d881d10f720b0c0e587850b7a290c72741d18f3a19b42a4808f0112014455a85b90f42074472084088397049c3ce866d02061e642cf854e824f040c3cc8acd00da01ac03781cb0f7219843d88b29144206e40d987850b3e049c698854f82fa14fc047808d1ac6153c3da85dd0c2616d432041278a9201ac0268b6d044630540588295024e02525b6c38f189d2ca60e587b90f1a394408187991ca6136470e4acb92b21e8239dc25f0519072e08187990b7213a43de8667011e0224204837d0aa61ed43d8853f03961e142cd8e088397040c3cc85b909d21a5c36287950f7a2e842a987b500da01ac03782e911ce34c2081c0c50a922b341ed873b03961ed422b8acb0f722db43ca8dd30f0a16ec2318e550f7a1ec429f8b2b0f3a040c72d8b290aed396e03783d306ee313e2438c4f09192cae3338b2a9cab177c3d84dd3858a00ec5404b6d86862b2c3dc89050f0a2bac3c68e510d8a023404587910f7a199c72a878905ca150e2a1837095971cec56585490cfe0f6c0e58b6d0bb2374c3c68de3866a388a6e9c7bd09ae394423e4b6d8e76289c58a41cb8e76154c3dc81cb0d8e2b2e3ca8ab785922c52328c3150d4d072e2a987b90c26135c047808d0c8a16dc3c282cb011a023c30986430bba154c3dc86610e7619442a7854d03960df455b879c8ca3154c3dc86610ca21a2255bcacd038a121a39dc59d0b321ee4380c7b50aa71b0c55b40c58332154c3cc80c50b0216645b68578818b374c3c68e510aa61e6426b81991cb615e456585b30f7219846f1407f8e7601fc38080c9018a237a565c7b50aa61e6422b81991cb615fc1d585791ba61e3472884d707ce393401d8acb0f71396e2a987990c0a184c3da87b108ae177c3124dd38aa61e646e987b915d6118c3ca87850b42396c30286131c0a1ed272dc5530f32374c3dc84630f0a00ec2d084d7033215fc2bc83ab0b66391272acc190f79392e19a8a029ba7374c2a987990b3a2c526e9c2a305960b243c28dd30f29154e0cc85530f1a288672587b9144227743da8e551c9727743da8aeb08c616e43ca87850af2090c2cd86050f62177c31345538aa639440cc89dd0f6a033472587a10f3a2ad42668a490f71154e72885529cb30eac1e4849b0f41291655a85b90f4215ec2608a449ca30abc15982b70f2a1e1448287b88aa7394c0cc85530f3a133472b8e510f71395e3ce8ab50b721e842bd84651489394e33e86770f422ad43dc455393ba1ed42a981731ca6395672687b89ca727743da808f011a022427485b9081207e41be87850f7a1ec42cd86670bd631322a9c9dd0f6a023c0448e510f7213a42dc840906fa1ef43d886670bd6154a728c9dd1c9f1ed4726c4d91491074e2cb866103a5277630989dc9c97030c06689290f4139261718d969c8f0df46744e45991a1ed2721c011017539062038377074d35c62d9857687cb03f46b883e499b3132c26c84d50f3a1e0466c87989c7f025c07e4e3d8a7a15aa71dc7b90cc22a1e3428683096612fc5434e398a0e2d1271bc16f032938d616389b8963b19b43378b1d0f3926e633089b895f307fc0fe816f032d28ce519817082072b34046808900da013c0288b7109be2dfc1d1801306ee12b40818af90d3a065c2dd81c103e928865108a269c67025c13980b70f1138c632f86829c5b19ac7164e2f8bc229fa716c31304be09ca4c9c3b51325145e046808900da01ac037868312ba16042c8859d0b520a8c3d687a90f0a282c0ff878d031e0aac69843858cd2145c1c284749c57022c044804d023a046c04980be848308ec1204e298cd22932713c3030d592ade047808d0c262ada712c5ad0d31388e16a8bc295cf023404485810b1616945734e2183120a024bfc03b058a25fa70fc3070d4d2cce2d888d28aa714fc2a94a8785622a1c1648b330f41387633086869c3709fc049847a9c3329743dc4e178152044a0f5c2a103d60a6a70acd4d07b1384e0478089073a100a596c3ab1659273e4e787989c232c443414e0f870e1e62013c08d0116022403682a30226035c3c681c1056a0ac415587850f2a009c3c448eb91d6121a705cd9b0f01301632f8c04969f17845a74a718cd229c2704c5eb0a99283e3338a0e942319b42cc8a109bdb163451f4deb8a1e284a6f3c08d011206cc16d81fc9bb7022c044806d00d601bc08d82e711ca34c2493c5af124d2a1604580891509376608e811b012603ba6e7c8ff0f392a1615182cb1509362e05b84889af306b40fc4d1b880e362c2044cfd859a09f2676c2570c7d31862e68c5785ba1a62622c29d0e1e0a6a615c01101792eb613f827b02662eb260ec27f04f615742af813308622eb610c805e973716ec49b4b8b85d20bac01f4b73898a2872508c5df14212dc626f8486965f10cc09b805e93f316dc0d8857892af1b244ab836b02c2017a4abc6c9125b09541b4490b878615ea482c6c5129d23b63c6800b001200343a4477d84ae191a39ac853107e2e6c41447318f02) (q (ReplayFast.packedGroup 6 0x2ea0bacacd16e20f92028c1030f3201fc06087a90b6201b4035804f00de014451083d30aee184c2ff8d891a6205d43dc890506e1288603f8a21044603043d485b1159a0dcc51387b882eb184c0ba85a30f690dce1b986b319a9289e03f8103144e06cc3c6879909aa2b5a513ca2104461e6406087a90b620234044806f03fa15e42bd82a30c260f4c3da8acd144e1ee451cc4d51341289e1b986b719a9288606087a90b62023404481851af1249e0c78a388e0319ac5824553831e0b8413d43e581821ea40378acd07ca12341cb822307a623f21f2c0c10f5201341f284ed09062c1c05d43e581821ea42d8804d194a24dc17980ba86e72dfc0498906847313b40e4c2f30d39071632f86a4820701fc06087a90b6201b4035806f1626249c1ce8e1307921ee42758b070f421e04698867517dd01fe06087a90f0a01fc2c081030f5a07143dc85a90f322b6470983c9096613ac70587a0838b1e1403f81030f5a03043d48b130f32169c380410381821ea42c985950f722c4c3cc407f80fe1ee432f810282eb03043d4804f00a2181430985ff0f6a238c590407f8f0a03043d4806d009e014403f81750f5a16b40e283ab0af607240de816f0aba154c2ff41c981821ea458987990aa62bac3da8a690f2907163c2807f02ea1eb4380878501821ea45898799038a312c3c0417589be1e8406087a916261e640e2878109ae00ec1da8e4501821ea4589879909be1e841da8679011e02342df81750f2a1b2469086450f1a18145b0417581821ea45898799038a1e0456682c502b60ed426b803b07c901fe06087a90f0a01fc65287ad02ea2cf43da417581821ea45898799038a1e0426b803b159a115c67483e706fa2bdc5b887a080ff1e140e2878101821ea4589879900da01ac03782a3039216fc2d687b50f5a29a43ca82e505b234c43c6867b0346097c22b84d70076076c0ec828d19d20f9c11c817506e60ecc03f41c981821ea458987990f0a2d7c3da845703921abe3628696838b03043d4806d00d601bc57884ed1a6207143da85bf06860dc6472879486871b2465041c581821ea4589879908ae2d743ca81278d8a323a060c06f00da01ac0608781024e07145788d3114421b143ca87bd068623920e2c1270f7a0dc41a180c10f021e740e282eb0d3a1abc3c285d10b761e643ae87ac8d5f07140938a210d8a1e5436187b504861ef41b880c10f020bac34e85810686299c5e087990b721eb430387b0838b049c51087bd0f3a143c362879506860714036806b00de1abc6984a2180de01b40358a211a621ef40938acd038a03043c08371144e3254647869b0f1a12243ca82a304be0c4c7194a278f7a049c1b8806f00da01ac5108d310686071406087810f3a38ac28782f10d5e1e521b8c127038a03043c084b309da139c27783710f3928863de8127038a03043c08af1135a1e7425984e709de0dc628787a1151e1e620e5c4bf15f5049e037806d00d6049c69883710f7a17ac0e28b050f21049e09383710c461b2c0e587b9038a03043c089c50d0603043c086770cea1e343d0854381be262a1b8c7b5024e1b1c3ca81c50f72072c5438371024e1b1c3ca81cb0f7219dc33986750f1a1eb43d08cd90b6e28821b8c1270d8e1e540e587b901821e041b886770ce619d43c687ad0f42379c66c8a2086e3049c36387951c76072e3dc854914bd049e3dc81cb0b02165c09341cb8f7207140608781011a022c3de8b1b06e2072c1718542839703043c089c50f2a072c510c9e10f09271625984cb159a362c3ce41cb81821e0417381cb138a0ac43c681c501821e043418a5d0cea1eb43d089d78366037c14e49c581821e0434581cb89aa072c3cc43718f7a2c6c036806b00de34c44eb83710f2a07146c2878501821e043458a87120212cc33b87a11662376a1b8c06f00da01ac69889d7038a03043c0837105ae27121b8c08d0116013c026831f06e1286e0d58298938b27143c649fb801e02fa231c32314d5074617384eb016e2fd20e5c2e7011612cc2658bf5016e1e720e4cb5d0f29071606087810cc22c743dc412783a21ed2060c0c10f5a14f409387b50f7a199c0e28a1b0f7a199c58d81c903a107160e28acd0f7a1ec42f286670396049c3da80c10f5a14f42a4808f011201bc4fd879916da28840e8858108c61532510c7bd0cce049c3da80c10f5a286e36187b909b2292a4fdc7bd0f6217942a48667039603043d6853d0b0e15341be8c4e8a9f14845b9446386fa385420041cb8f3a19b409387b501821eb429e87bd03961b0c58d81d10b02172c707854c83a315244fd41cb8f3a13340608e190f59049e3de85eb0cce040e036806b00de2f5c3d240c5801e049a060c1030f3203043dc80c50b7a16d43c287b505963932093c16f08f5031606087b9024e040c3cc80f10a92289c2a786131c9d03060608d63018a118c728878c8183040c3cc81270182074404b879d156a1e8423281cb0f12152432a8e1d1ba615d45108a1b1489374e2dc808f011201b4028857b08060e9c0098dd30379387606081cb0f12040c3cc85b905d21ac434c40c582061e6455a87a1018a358c231878d1ca629026b1c1030f32049c0e8809703961e242a48d63144206e46e9c2d31745358e06081030f322ad43d085b9024e1e742668549011e022403680510f1a394c0668e570aea) (ReplayFast.packedGroup 6 0x34382406f804e002c004800d0e9901b64f3806b804e0024006800b0bf9014e0138978809f002c3834027809e0d04037806d00d6014c69883730f3203043d480270b8a17242e085af0f7231e43da8bfb0f59009e3de80270bba088c3ce850f00de01b403580531a622b4c027405185be3522027c7bd009e1ee403f80c10f520dcc3cc82a300a101fe037806d00d6014c69880c10f520dcc3cc804f0f722c4c3ce86710b8a1e5403f82d905e21e343c0825f0f7a009c2ee855d02e62aaa03fc04f00fe1ee2028cc0d0f4217144e2404f86e61e6406087a9009e1e142e480510f3a1e441114051809e1e143ca87bd004e177426580c10f520dcc3cc85c900de01b403580531a62023c046808900a20a8c15581fd0f1a06cc3d68aaf0f6a1b1c323405192ba11f4339878d00a21eb2027c1030f7a009c2ee82230f3a132c02981c301821ea4027855d032605bc037806d00d6014c69882c10cca31d44ac86730f4227f43d6422386e61e64060898f0f51040e037806d00d6014c69882c10cca0dcc3cc80c10f5217042d787b50f5a19cc4db408b873a1232029c05302061ee4516878501160b1c3ca408b82061ee40298a2d0f0a0b2c3c082a30f1203043d48a210f4219d452d808b03122954543879d1ae62a12045c08b02061ee40298a2d0f0a0ad43c682a306e61e6406087a900da088c1c88a5f0b5e289a542c3730f32160408187b900a628b43c28a210f4219d416587810f122a142758dce8117040c3dc8053145a1e141658781056a1e34151808b0112035c70b4a8781821ea43c8855c945b014c15183730f3203043d4808d0112063c2e481fe9443040c3dc805306e61e6415a82cb0f1a1e042728a988207014c151807f81821ea41b987990b8a040a029c0c10f520dcc3cc807f0f2a014c2e282e502071ef460689c50f41014e3c487b900a6040a0bac2cd1441040e3dc80c10f520dcc3cc87910ab605d408149fd86e624743cc417580fe1e540ba87bc80ff01fc3de47718332259203fc7710f1a01fc3dc86770f1225724e2c0270bba0dcc3cc80c10f52156c4fe8103873a1e7203fc0c10f520dcc3cc8b130b8a1e7403f87a113fa1ef203fc7710f1a040c3c2807f0f791e261b9879901821ea44e287b916261e7425a84cd0f421e041758c0c8ee30dcc3cc80c10f521e2425989c50f720b4c3b849c589b227143c0478981821ea41b987990f121ee4516839d0f7a009c2ee80530ab528b63de80270bba1e743c487b901821ea41b98799145a014c6c487851a221a2c33985a50f5a1ed43098d38945b1e743c487b90cc62b2a3c4c0c10f520dcc3cc8b1305a61e746068d490f421e040ad878893fb03043d480270cd2143c2ee8b588f63003c0c4847a8f13296c5168534822b03ec08a81d88a2f19ac18982a515890dce1b987b90f121e4436187b086e727f454387a10a2e1e5426a8372950f19d43de865f0a2e1e5454389fd8f121e44047808d0b0216444fe86408f6303043d4808f011a2c2228bc0c10f52145c047808d0d8a1ef43d880270bba178458487b494c7068c2a08d8e8a2f1ef4013851714c61ed228bc7bd004e1ee432f84d50d8e2ce43d686730a2d29ae283853094c717843d84a5f81821ea43c8855a94b701b4035806f0a421e923c4c7b50f621e242f087bc9497199463a4a45897a1a2a513c1bf14430cd414c49cf81be0b4414e49cd801e02ea4a0c6711555249e23d8e1b001e31123c8c5dd0f13009c3de43738d1603043d48ac1057a0b1c3ce87890f0a23fc0c78a6286e316fc48f417589960234045868b08fa1e341668ae7066a25043da407f81821ea43c88323009a34cc3da87810b7e139c5af405181821ea404680890b62282a013c02714e21e72026c3071b6d009e01387b9159a013403f8b7f0f4201443d6806f00da01ac0818d310cd619e4036806b00de1e943c883710f61013606087a9004e1ee403f817500de01b403581031a6219ac2e38acd00a21eb402680bb06e61e843d287910f6219e41b8c46904c22e9a0bac0c10f5204462e38238820703043d485c7011a0224493402780a21eb4036806b00de19cc1b88d31004e2fbc3c0402782ea014403f80c10f5204440c282230156009c08180c10f5205d403f8111030a088c02880ab004e1eb4339808b011237a408e411180de01b403583711a6205d402887ad00fe03043d4808d011227340558223022207fc0fa85c903561e643c684d5055611f2088c6730cbe03043d482a302222c4434249cd80fe2734151810385b61e340818b370911273602887ad0ce6197c03f808d0116022408e81ff096627321b8c07f01821ea40c7837111d702dc1f2c2e704fd0dc606087a900a21eb4339865f0f021364708878109b203043d4807f031e01443d686730cbe0dc42418a5b04fd0dc63c084d901821ea403f818f00a21eb4339865f139a157a0bac0510f5a19cc32f80c10f520e5c0ba8b35159a23aa0bac0c10f520e5c33f807f0206121c2468175031e02dc2af85c909ed05d606087a9072e040c24684870f4212fc00880510f5a19cc32f804d017613ac4e741038a060712028c07f01821ea4036806b00de040c0288011072e2c1c698866b02ea0dc456687b900de01b403580c10f522c1c69885b10abe05cc243848d09ee025c6f3878d04be0aac13a4371809a2b34243848d09c2))) (q (ReplayFast.packedGroup 6 0xe5c2098bad00bd096e107825a949300e40758093001e19d4339887b0f9a19fc6ca8a49108a0cd471187e9059617626cace450b02394442b8ae71b2a0f1c5374e518b0216742d488790fd2393e1678c4a9bc316f42be4d959c8a34fc2bf8d8d052a06cc5d14a498cea00e43e682c90cfe1766610868a83c710e41e9412984b207c201cc6750cfe0b4409481e30072036c06f8e451bba1c4c5248075037215e414c857f0b020cd41e3843910ae37847288e531c9e219c6cb827f042a060c35a8259063a17646ca86429ca7062413f4e518cea02dc4338e4f899e1a2a524c03901b604a416881e31bba1c4c06f83cd1492025c05b867510ce19fc329864911062f9445884789493078c01c80db1c8a15fc0d98a489c8b187430f8a6e9493078c009803901be036c09482d10aee15fc0dd8713149209fc13e8ba31c56155c4af4a498b0219d43f48013108a393c1638a488073078c09482d113160a7414d8919037606e419e803500a60f3430e85771c9a00e47228e4f9b2e09fc5d182150aae0c7409b848c9c8b19fc7224a498cfe22c434540398cea02dc0f182d1053a06ec09481b9006a0a6c19e8053079a39344c5884512321fa4163861d007212cc7278c5d1b1a21fc52488789c9f19fc278403983c60b4448c829d033206ec14d833d025206e401a8053079a393433a898b108a00e4059816902352eb60c88bad0ac100e633a87e9058e18741e685770b0200e40218c5d150221fa726cc71096139061e284ae83c719cc33a887b05a21bc419e833b00fe14ac19a884b01be273c0948cc7096212cc27283cb10ba00d40d589e30fdd04a6168800f01ae02a44c5829d05360cf47208c45012a04a40f1827e9c8b2e8c6c6804309e20462720c2d101ae0a7414d833d00a606cc4c580a9012a04a472083c70085390605480d7012a262c168829d05360cf4029861d0366003c09480430aee16bc5d14129822604a40b44e3b844a096a48dc5a9123538ce059827c9c570c6c18c805e9c3b26d44d684ef0ba538663648b869c2f11a43b04e1585be0b7401f4e1389be12a2708c5d109d20b7434e4e0f8ce619dc4104e0b859e2eb2704ce090f8e0ac43e14e0985920adc40a4e078faa0b244264df38a421d826f4c4e91bcf172c5af4ab58a0a2ad26f0c5790546377414c829d0d6a0cd4075888310fa21146f08881192a16cc4338be5169e21fa6f0c2a3057a0b1c40187e9030605c413d820d040d377619d8ddb83760a626e9c1850abd37460c1827a993f15e464f857a9b9f0b346344d9b837206ac2eb4d8d8b5e01b26bfc40d0dc135e63f482c7108935ce333866b100d358e151827f18ed351e6a387ed0b2622426a3c5850b3e1fba4abc8990b3e1fda013c02712ad2cbe0138b2e9717009c5c54bad804e2eb260ec02718391c4e01387128e1b009c3864709804e1c22381c0270e05002e013800a8013009c004400d804e0032638c02718e114460138510921b009c4864247804e091a1c4c027071100fe013803e8083009c0204233804e08ca02fc02700bd264633989909a5316d430a8d27878e15f2691c027009e0024006800b006e15f2684c61313ba15dc1e3805295270b6c5494ce584fe060c0194cdb825e365a66cc665057a2352001c0b7000529d629f8a7499a708540cb4ca185b61bc2643c217050131d6013800d1a4d313e0138c4f0a5a14ac0044c4f804e14b4295800b18e21d12625c027031e36242af84311759000e0138d9704fe000c5fdc215174f04dc18e4b6f824a02525b6c4a9096213940744b61804e003469449fd804e0a742bd89fd0af12d6e164868a91d319cc4744b5989562d1604980e8889f0ecc22783e6967b16042d485a50b26219445588a10c2625ea59cc23103792cde25e8a1c966b009c1ce8b670ab6157c6178433042e017a598c1a31b19001617786c9000924762de891c96570394150422d830a08b2590c07700f60f4c58ec01101d52c6e2f0880a962716ac2bc4b118b5e15e2584c3c50951279e2e789e696030adc3fc48db8cee236a57bc339066e34c2578c0e300e1280e0d78a0295d706b40fd4ae7837615e256cc44500a52b5e2878372959b1d643ff4acb9426202a562c7fb04ce1fe2560cbd710092ad625a85210a612aae41a817d0fc12a6641d85eb10692a3e3fe87f90f821fec543c2af150b0c8c6994a6f804e00243894a5f8a7a2d6a393c80d0e4e202252dc4370842108a52ac1af053128b605082bb14dd05ae0b4816b025a00f408c4a2791e61f6a510c027001600340048738942b0f64508c405080e10a41d349fd829208ca4fcc5050bf927de01e81fe93cf00f40fe49c58462013a4bcc8150f021f0a027c027009d2566013852d18e2002c00488ed006a00cc15047bd97ca1a923dcc5eb14311e2615f8df28e9b16b43c4451b8b061d3228cc51900b6146a052cc8701491ed62cc8a3e8f5b199c70447a98b322caa3d0c67512b91e761308d7e8f331364545479584c237823c8c66119c91e361608dd08f1334e468447298e52334a3c2c6771bb91e0615d8a148a4f12f429340f38cca03ca3a6c6671a451c1e2fb8b00893b19f424e4705898e366a2fec67119b50ec625e83b088fb19c46a343738cce2d12111c53f1421040e30b89f8818319a4703408f8cc627da046c2d516dd02262028439081101fe013800b0012) (q (ReplayFast.packedGroup 6 0x6f26b5c039177a1a2c25984a884e300e433b882904e219244098c651c3d271e29689c696df2cec494852d0a5629ba4e3c52b009d09c633b80391c1e16ac13882a3057a0b1c3fc8c4b0fbd09c613880391c1e2ef433b86131a722c9440b427180722ef470786770c2616ac2bb83cf139615e469c88170b521f7c08181ad11da1d2429680e30956271c13887f8938f16ac583818f12060e242418b6e84e319dc01c8e0f0c262ef42d589cb020623b44098829060e15dc1e78579035a1d2407186550c9209c41398173012e2dbc1c446758a0e2b4a339c5af166900e633a80390ce6200c418888306163a6c43b46738ce6271c0358a6118930cec19e86bd116a1c4c14b8e9694c31b0474282a11cce2922035c52d0a561afc35d8c5f00d5271e339867f0d6a1ac453089c7037634fc6ee8ae705420f24151858101be395259ec7db189222aa530ce4b0d661ad407384ab053612cc1518a61167a1fda530c6490072392c33986b50d66039c25584b305360a8c25883c914c235ac41988390a0e2b4c509882b1cba20ea6b5c6490072392c33986b50d66039c25584b305360a8c25883c914c23a042b9867f0caa0c2c5a187010bba35ac61a8bd50ab935ae72e82fd19922f92530c7dd137e1ffa4e3c0391c9619cc35886b30e261e6425884a90aee037c2598581138e1f7453087c0938f392c4e382c11ad5271e2c089c698bf06ec1508e7b094e317a751c4dd16693a86569884a9d3f192474ec31312612c2626e8b089c97392c339c673114200e440488370616221c74dc64912613a6619d833d001902ee2458c2f017531c663881af053d3a3e16d8e8e9c9719d474d81b31c96211474c8e9b0cea220c0d98c5910fe19241898be710f93a6e0d9867f1d023a6c3898c590676187c5dd8e230afe129c7344e9b83663a5a74cc0390cea200c48e87ff03663a0462c880d0b463a5c389833b1bba32841518b150f813a5e7408e7b06761af43cc857e9d2b0cd46504e93849607d2726c00d07963932748c5e111c9349e30e8d26923b06cc48e4e8f867a3a3606d829e98b3184c62c4e8b8bc21c02744c0a110561e744294e87879e00da742c0e71c8939ee74082a11656391473d80329d07134c26787c89d030cf437f4e7f8b522c9273ec5b10af537161e883330662371273dc3cf0afd39e60d982d50b6e39de4fe8e229ceb06144814e739936155c70d4e6f8b5239ba738c5df178139be26d8a609cdb03942584e6b8666014c166833114de0a726e2c00b0f31176630a861714dd03de322863d0426096201cc0390ce603dc19e85d901ce14b44c5829b059e37143e3884b0fc612ac25884b3079221042d48a609b8b03dc19e85d901ce0a844c58dc5067a14b403b80790cfe39ac3108e689cd714b419e867f1cce39a636586c09ccf14b407385750961371607b833d0bb2039c14d82cf0c9237143fb87e112d21faa72fc5110c81371607b85d901ce14b46e284b30955371607b833d0bb2039c14d82a3007219cc6e288370f8a184c6858e5f1059399618189309b8b00e43248dc50fb625a43e74dc58ce603dc2ec8dc5067a039c14d82a3110e184c68588591cbf16a458a4dc58bb203dc3248969067a039c14d82a3167b2cf434545d98cea220c07b833d0cea19cc43d8c030072371442289430296176472ec6130d8e1b022ecc6750f9a1fa4165867f10fe16942ec4e5b82b625da6e2c6750c9220c44b4887698070b3c5e14799879e0f4400480368e2706e4005861d180503de389832101ee262c01c86730f321f4c4258837059239723ccc713064203dc4c580390cea1e643e68845059237123aac00d0012002c3aa4dc5906234cc4414d95859e24623ccc0f713161c4c19d832100721e6449d8d95116a08cc30e86131c9a00240378b61001637143984d958d7e1c4a45ac4b107a201aa3ccc0530a562922389c0f70542262c01c86730cea192438980d30a3e06ec027852b0f9a211443b88830a0e1e62389c0f705360b3c15182a1131600e433a867f0e2606ec027861d0d821b2c52487e9116a1762524c1bb0e1212c245ac5810b52272c03688568e2719cc32480d3909622844438969106d024604880d281ef19cc6ca80f700721f4c52480e5116a0b24165884b0fde295445087130a56396c44e86491cc9112e209844b08520dea72dc6c71cb61b0245ac0f71b2a292407280390ce6397c42582cd053222d43638e5b0d8214ac537822506d20dbc72bc31b02cd22d66ca86730072397c42582cd0fa6136444e8e570d1622d42d289330fdd399644d86d3110d395e3398d9511420c0c3398d95113a192472b4e63890609fa72fcd951cbd39862d287ee9cbf19cc41b8649110e22844b4c307126103de3398d9500721f4c0618321066a0a4c425815b059213644b4827d012e03da4b4c84b059225a272ecd331141396e30d86190e2539662858a129caf2f9c44d4bcd94de03940da8bcd006509760fe81fb041e097252ac2cf14a9365652480391c8a36542bc857f07a20f245378ddd0546160433f8e5598821a2a71ccbe50d5136567228a4901ca00e43248295052e06ec0d981b90e261c24019852b0aee1b0425484b31b2a38e2728c47b017a01640ca4e398b02394453087d10fb61f3c71c87d49ca31fb43f887f71c721faa6cac52b095215dc33f8d390b561b2c27c8c691936) (ReplayFast.packedGroup 6 0xe444f867b104d3f7622b88549fb71f9c0d188189fb3202c569884c9faf00dc01984ae9fab22ac33388949fa7214c7e987da97032e04400866d100d3f4e25e899a9fa30db434883669efb20b43f2885d102e1d944204f079e0e3df44394fcf8a1e2062780cf0111313f362f28a189f970ad440c4fc989aa2152520c81914821f2a7b2cf65106929d60be8a749183230415882b50fc53f1e21d84490c853d9e30d86c71ecd332e01c8cca9f8b06dc0054f699ed21fda7d1cfa310e12c7e451884d163e1fc27e1c8490bca21327e0c4570c0e2eba7dfc50f10dd3ef601c84cb18092ae601c8ab89f77206433488289f733dfc6224fb789ae33a27dace2b04f53ece426882311361db43f8447d861611f27d8c835155620dc28d883a9f5f1fcc427876510493eb63f688490eda207a7d5cb4310113ea6425832310413e9e23284b517293e9638b8810995b32b442b84c910cd3e167c288829f47143c4554f478d523d1c3fd8ad310553e2e7a38f8b0ff53e864a988509f3f036c5374f9d8d521a945d285e11076254c4274f9b809e29bc14f4f99888a0f5258dcb1b10193e5e41f850f105d0096019803500493e56167827a9f2721ec47987d29f2321f447987d49f1f1f2c3f38cbf10853e364258b1f0fdd3e2e189882a92c300e44b042f785ee044a38dc83110362114191871a9f13205c50e88209f0f21b44338b3710a9098e09982629deb3bd479388ac9f0b143c4334f83909e0c8c4124f7b9ef620627c0c267104d3dfe04980329efb19844354f7b8646210a7bcc2ab05861f0a7bbc18103e93dd60c081709ee720ec5a1880c9ee3187c0d8857e9edf062c13d4f6d895a024c32c4f6b9106228450e8864958b2e0c56241b585360a6401981b514dd283e44b88a5141e22b26fac7d9099a21ca60ac11d182a37d408c4f6982fa20427b3c24f0c853d0e45687f710520ad47a14f65864621227b1cf410d520dcc5d24f6185ca09f2115c22b044e086a7afc81f0556201a7aec8230bc220927adc60714fd3d66362896e9eaf20f45a1880e9eab0ad44c84f219eaa3c843524f5596862b2e565880c817b0a0413d82d101793d4e09a813705013d4641880cd0f893d3e7158eb89e9b099c5d44f4b85a209fa7a4ca990d493d1e18583070ff93d1629e87ac9e87228445689910fed3d0641a895310913cfe715827c9e7b20fc79dc82910a622843b687f69e7312fc4414f379db6225c33388ac9e6b3bdc3524f33903e0adc3e848c38cf6230a796c83d114a3cb44564f318d52143c4378be710e119c679888750ce22042798c66b0cd22002794c8a51e5222b2797c4c309722152796c8a91d16203a38dc81b0e361fa2795ce2b050138a625a850f1c51302e4088c0b0fb53ca6431889f176222a2342c0390d093c9e331865f10e93c9605680949e47386c14e4f219072178441d4f1f901a20243ff8bb110153c7603d833e9b1f068c6c74f199ae63c62555caab0ff53c6e1668ba29e332264337881092bb00e44ae4f178d9224aa78ac00d00121962789c4a914de03941e580369e230ddc1e94f0f907a1c044074f0d85ce09f2785c0090029230e0d188ee917322e441382a510a122e645c88c29e13210c15888189e0f19b433188969e0b22644538f0391561fdc780cd8710213b4676888ac9dff00e455c887496d721d45b588829aab00e46aa43fb87f610a41d443ef80b6017418e43a587de0ddc1d24ef99df23bf632f866b101d3bee25083d29df322b433288108aa319bc2a84ef7986a226445385df115538d63f48e3510893bd632f866910e53b3676688990cda21d2779c33d0676002a778c8bd10c612f44404eef80721a0a776c86f10e221b43f388751086090c3038eeb8bc2189a774c119023604b405f4ee180723b844404c5b8cbe316a773ce2b1dcb0b3413d4ee3906211944174ee1807219e444f4edf8a1e21aa76ec6831db7197c330889894eb199c53a4ed9807238c276bcc790d153b5644f88ff10d92da601c8b689ba30ba46e84ed385d209ea62acc550fa92dee5bd88930a822242768c8a9114a3b244394ecf913220443fb878d80721e32459c8b3112d074e45588ad114e074c44c4ecd8cce19a44354ecb9d9612d426087ca9d97219c26687cc9d93143c5a74ec79d8e19f433d887a9d8f206c33c88209d8b00e4413867d11013b0e21483a09d8316cc4f24ebf80b6017418f4ebd823a2f840214ebb8b82263a579c03915e52376196832f11b93ae60c782e1050504fe0a88535027e03ea75bc1a10c2215aa688c0391a213ad6198836e9d67095c2db81fc9d630da41b682d702cd3abe336854c946b198451a4a4d949a11d423388769d5b0e342018eab88420dea754c05f1c5638ca575c18315d53a9e2178e2a9d4b170c6254e9b8aee15fc2d881bc9d2f038c2584e7b89c2362a33bc18b050509c625484ab07a2037453740398cee00e41388825105239ec2f088229cf700e433b881d105219245eb4e559426208a707c5eb17ad37862d885789ad70b1c54e4d63816e37fa5dec3c91bc109c633b8039177a383c13888150c26395472e89eb067223b445a83d1139615fc25485810b6e06f4007816f01d204146b18d6a9cab19dc01c8bbd1c1e184c6858271102a1b1c296852b11da20741278e550b56330c4ff4e55807219dc41188290a0e0dcc40f4e4b845e))))) (q (q (q (ReplayFast.packedGroup 6 0x171c1749074a20f24540298954a20b0b745e850a3a14622743f785a710b9440e4208bb11099440616e8bcaa1ff0b745e950fd9a4a12c287dc8a310be42ec3ea50f9854a0ab43ee4a3d854a28f287bc4e321eb174434b49d381be274a1d4c431075143ce029829ca1e300cc01a829ca1df0dbc1b4812f02cd43b625a8a76929b1b242e6894ca1d70bc427950e985e23524554885ca1cf17745384ed385e23522135c18f1da5000632e847504d609a400050e58d862e62821c853114e1fdc3038bc0963f21348218b1e9eb7163c7ad50e388be191a37dc5f70df5438602d80590bfd437e02c8191071143762e390949c0716347014349862632fa11dc32904760d2286dc55b06fa38a2316c457048218b286cc5150a26090286bc1570a6905fe2c1817ea1ab13bc0e4c5d10391434e16f90d189de172c34e50cf95a62112866c5c9189541d60c7909d1f9f07fc0fd8225038139ce33490749b4b3b2c3348da51ce6119447988151f9e254a829c85320a61fda865c18f1c352f1e1778bc6a193173484950c78b1a2382862c645148f291c31f50c385e213bc6f750c1801200340058740a17f0bcc5e550bd8c0e21ba62bc5d118ad3e162e584ef16bd10b621684229ce73e144a98844921f09440c689f68bdb0e6c02f417f8bda05fc4874bcd81ce2f321bcc3791ce542ee26b899aa0c7003c8314c5f8676317a85cc58f1185246e01c891aa16f187c57340a5896a0292679cd6119e539ce1bb8e72a14b0b3485250b5855a2a020dac2cd03690576042815c8d0700e43414cd78072335a71ac0391c69272601c89c898bf187c62f4ebd9a923af24acc52b12b1308e6b98c22961700e45854da9801a36a22a6c6670a991436336850c9dbb00e476e4eb78a823ada598c67b166128b62668a2c9a1316d46844c05807230124dbc039136d2a5601c8a948d9f00e4367501184a24042587c039161d42ce3318af29a0f00e46834a358b0a28d2858c4330bfd42be25e8310937300e44dc4bef80722fba384c1bb0e11292e01c8a4a952300e454849a9807226a2344c0390d111a1e01c868691ff00e447f48d180722342848c3412121280e1988a02917309b445c4efb888a3bea597c219165d27de17689f68697020c042834a82a7054c29a50ad91d2213a0d3c611034e2e7a7eec7cb1fba36ba7c9cf93104142ae0828c448f6b177c3da50a989de1a5a853c64717fa1182852c18f1f2a0d7c0ff50a3a14616542c687f2a14721842c787e4a14342740c781ff03f6092c0e0509f831e3e5252bc46d14ad42760c48c1ca137068c39d4f979f2e3b8c84cc5fd0ff5425e1788698a12b063c1748c1ca1270bcc3505091a0f20abc3e0508f815209f2846c18f07c9422e0c489029b4b36943e3508985d63522843c1a303b542163e383230f85420e1798d48a1033dec40c88430f960abc83fc8431a661f2a83ec2d30d3141ee40487d310ba1fbc003c2bf000d36761918d9ca0f30a9415487c69b3b099c6ce507790d6200460c87e6a0df210c7bd906f103141d62878f46a0e7085402f50719e8e20fa837c2af1a6541b64a98842a0d70bc42798696a0d316543f650679f5e20ea832c8070bbe202a831c0e5188941862778c92a0bf0a9c15f87c2a0bb38bc43e505b94fe1ff282cc717109d415e03b833320ab06fc6c050538eda20a2785c00b1e15414653f88409f673ecc41c4b6596ca3112827cf7f1745409e0049026949f05cc5274c15816e0bac2768c1488fb098423e504d82de00d20dace6b0369412e00880e8a09312e4438504780721972822c2a7101d28a67708a289f5f3ebc44e47658eca226a821c15b0fa941060c7871ca07f21ec303887ea07b023c4224f1d80f23c7281dc5810d0922be01c88ae883f106c20f5039909e0c144065037888e110c1bd80748c4301e403b8620a06b160477750338286052408d4f419e8240c635286a9153217ac183884e9b5300240058da90df13cfe1708f3ea05f0cdc19c8a20a05b09441b34b6b80722daa815c82f1fb6259440c4e31807216047184ad795ae2292814c7ab201e1e5a813c00b001a1be2544c85b112221ac5448878867f01e403d8619067e1b027dfcf631f2e3b7c7df85e51c3e2b5c421502585da0dba811c0d9006502960528cf0a04323cc413501f89b21f0280ec7fb05861f1280dc4d90fb53a9e6b190131d4e392280cc44d0c493a4e0d48e92a02f04b4097827ca02b1f143e389530fb5404e2758d8a945328a4440501185c2062c0fa402585aa286c6168024a01f021c040879f076a0f9a806c841099e210a805c0a907c9402626c877e96c3020c04283488ca300245b04435886a15a22a6c5f50ca1107e20f854ca00f00bc016856ca00b0f0401b4e839d061f2c26d8854a00739ac14d4bad80ba2eb2705ce0b07de3e52800c2c705921efa7ffc0b109191d963f888230eca21327fec0d700653fee05982829eab1fcc7aa889c9ff31ffc15588169fef2004155881891f323e44894ff585820b2c3e04ff38fc20ad44094ff190ca0ed444146438c321b0222dc45b0c853fbe1718ea898eb002463a491b899e246a341c6830d16197c7f6c7f705961f6a7f5c487091a02dc27b415d80d21bac0ae4fc989963f227f4c2c713213f9e1728ba29fcb115c42b4fe390a20c4c40742f780860bda7f0cabd1f353e867d0883c9fbf) (q (ReplayFast.packedGroup 6 0x22b46f88896a4870414176827ea48341042e490a0a47f2f94282888ea47b48ec0fe8367052e070291dc07b00ee092c0fe805306cd48e6176803d17ea101c2028165085219de715867700bd0f660e0807b00ee0f6291bc03301de48d60c181ab03f50f661ec801101dd2b5e56b91a124672f9479a4ad795ae21ca756c3c31d5948c65e181b313f908de11b83251aad48be2d7855aa45b0e74617522ba28a1902914c2e518d1489e088804319b702e417584ed19b604721fcd2250ab601ec11483f90c7948962ad8bfd0c8e0fe61fc8cc2a447177453343ad8b1a0eb2910c3131539487e335826d1e8d487641987011009486e40987010ff148661708c4aa42f135443052158b6223f2909c8450972210a908c2af0fb13c2e0068f0a927729bc027893aa41f16c46c4520d8bce17a4025472f801a0024005872ea4171f8c16587c6a41321bc25c887ca40f0a8c4ae51f9a3f221c2902c871109e2a443eb52038b261a22812c163204947268e4887ea0ef41dc417520190ea20bc40c8871009a1f9a8ffc5bb14f92b5e56b8896a3fb17e432051fb90ea21c4602886aa3f31f5c683880ca3ef16ac2bb51f59096217470287ee9f573eac45051f389b2132c3e551f1835a31626ebc0dd1bad47be7e48eeea3db20ec41a8c05107d47ae4fb91e982de07028f3c81b0556200a8f2c825055620328f1c0a920813a6619e8e991d1f00248784247966606cc6f08e8f048d37860d98de091f7036c47d4dc1805e00ac6e0875ea3c320e419188229ecb3d9440f51df8b4616943f251b582b61f226b6cc3b115246d444a4c3b987635b43fa51dda32222a48c9c8950b3a21828c8d1932322218a5b6c01116d9476e264853aa3b3132c41751938b2e464a5b6c3c116d937ae44e88a11bd6226a316c389031a017a229c4530c59475e2d688fc927734c449d8650a3ab2d5c42451d390762abc41b51d19c3e20ba18fc36906de38ac10c812f063d473e45791cda33a21748e5c59d11212b5e56b88aca39319f44124caf8a7e2de24e0c67d0512270465751c785a637728c0c5bd230111b6236885d0b4622728e2c20f0c81470e22e8640a38306cc6934d7b89d635ea8dfcd470d0946f60dd89dca377144475d51b985b600f412651b7807a346a8dac59f0fe5458e8b1884a990f2cbc64348bb917222ec4074dd38b92374a580cf7916021f028d9c80f107a1c0445651b18b5e44aa604c2ed181146be0c48560a35b301400a51ab86061aaa8d4c5810d05303e326865f11061f6c607882894af22ac406830b107517be52b85ee98d7054463551a7914e14fc44c51a587860dea8d1c80d0b2e201a6ecc5971ddd0d6e1ad83611bb112764328883130a22621dbc3b709394686450919f91d222aa87ec64d1439264e32f88e891f70b4414d48f785461a22236c58b0b2221821d6c3b5019a2eac1d689930cae196c236860d0ada23dc19588fa87bf0eac1ef90fc84a7094c0c581fea33b16142c8885aa337164476c51998b0a0af44e45197849e431221fc2e71895105621f84150ab6438489651959c121a1a8c9c5a310b546462cc8896a31f22ac2cb8898a31b210440b8db70fc9462e4558ac710c946264068a670ffd2c9e0b18b26a30f229444b85e5115946162ce859f0fc9460e0d88de0a30306c42be517f8d86325a8b3c8ab22ce213a8bed175109d45ee0d9825ca2f30ae43df517797621fc28baca17101945ce2a08b30825b05a409691718262122286cc4570a4e14e429d8a670a5243628b7c89d104a19ec833516d8156122a8b5c66710f145a62748962a2cf1f5c4128a871075410e77b90431141302e41f8c0b10a545962768dbaa08722ac8218898a2c71f4c43d88371b3a20828b0c84b108a21043f18d8f102943d627490f492471714491515f8bc228fa8aecd8f076a195c5d54dab8982163c6d5515b9136361c40446e9866a1ba2691c5b31a4545661e988fc8743240c662819300ba0e828abc1b305ba27f45e15155905a20ec2d387e09ca339445d14c4d870e31328a9c5dd0ab63bda691c6131a45454617586d4a29f405c0b44b3d8fee2cf4432514d8c3a0f342bb514b8d9224ba084c109007d43ae8758698a29328140055147888a11242bb5145845208942bc4a419482219a8a1c875096a220a8a0c2f10da944fe47e8053046615e289ec035006e15ea781cf03113144ee403825f103d44de16e8bc291fb15ec4e28576888716ec1e988fd226d10fe221843f0aed44e62bc84470af544de1e980350af544d625b8b94a267160c7a2512f908a44bc40a506984ee07fa4f7c9ef10b641a4448513180263312897cda10f8d41ee83d8890a25b44ac2ad842700bd44ae2af82170ab543be0c882809ee70bcc5f04c2398463dca3d7c24f066243ba396c72d0ede1ebc37051298e4a1d9c3d386e08e7b00dc01984b08e471d4437b86f90e921c8c3c4873c8e8300543a08bb10e5d449e1548940a24b07040fe50f381be0b7c87986f0849b0934891c1af03f9414e829883ea233228444c853d223144862e6910ca23f191c31e822904b11e2612f8788800f21d43ed881111321fdc0038864a23b1794405511b81ce29ba88cc5871221445e88b8855099a1f2288bc4c909ae1f2a88ac5110ab5444e56987f8a223101c20284290845443e17589b0a21b0bcc4d8510b90861f2c1578818a213) (ReplayFast.packedGroup 6 0x16ec8ab434f9dee2f5a115d033229d074e25984ef09da218443883870cda1414526410b829614ba06bc90f0bd903560fe81fb04a2065a05ec98116660ccc119403585da00f406a83fb017a16f49218aeb069e017c06b82571d6627dc085804f02c6044c054803507864132085c45f1e9e1854218864081af0d5418180bd0b7a08ac054810b02e6242c06b84ef09d6074a1aac2ed211e08ae1fd834f00be02f4176803d0b7a2bac06b84ef09660d541cd838d04550d5605e82ed007a16f457580d709de12cc583822b07f60d3c02f803d017a16f4756434f817a16f41b241c192be003205ec0d709de13ac25982ed007a02f404b9241248e0d3c12b81c113cd0d3e01e82ed017a025c92080d709de22dc25984eb2489094e43a8883111e14144e1422b8e721d148d686f8838309f405e80970216077c06a82ed17ba058c06b84e5069e0d844a1824b00f608c429786c0821703541768bdd05060d744fb40bd81ae139427584ef09660354176803d017a0fd41f8810b248208ac12b898b0d8e2e34125410b81ae02f41f683f509ca13ac27784b305da00f4054810b04a6231c1d2818304f200dc1df800d03820d540fe41c183be0d6c0e043a589de139427584b306aa27da05ec0bd01ff172421f40bd81ae0fec1d280bd00f6139427584ef0966035407f83551316092a1fdc0d505da02cc0b28bdc874b0bb486680d5007a0bb40b1811300ee035c27284eb09de12cc07f835513ee092c13c835b86662c9a1aac2570455092e176803d23d607f205ec0d709ca13ac27784b305da00f405e80a90012490433b824b01fe07f44e2822b08be1904218840284a7035401e82ed0226092c91d827913ed02f606b84e509d613bc25980bd0b9203fe2e7822a817b00f417680ff01ae139427584ef0966035401a822b031e42844fb808d017a0d347cd403585da00f4129805f05da00f412b845f13ce100c1c6803481af0354176803d023210dc6048097016e02a40b180d706b603fc1fd8355074a0d541ad80d51812058c01e82ed023202dc2de92152486003450843a5874a346c20291110852094c02f43a58b92173c2e883a486ab035401e82ed023202a406b8c0902c60d6c07f83fb016e025c22385d106a9111e06a8c09007a0bb408c80a9086e02dc06b835b02c603fc1fd80370786003404680971a363f3c850818b00be117c53283a487f712bc1e08fd686b7035c06a8e4106b610dc01e85bd078e101c22c805f06cb062c12889f686b701ec06a8c0902c60bb401e83fb0ba2441434f835b06ca374489243fb81aa00f41768119015202dc04b835507f610fc1d243fb85da00f412b845d03fa27dc203816f077e00d21d2c8b1045722dc1154355916216042e4822b9dba22c477a83d910e5035e06a803d05da046405b80d718de111421d85810b92173c2de85d108023c1c1be898b0a563f7c4588eef1daa22a44568f45112d035e06a8c0902c600f41768119015214bc07f900501aa30240b180d681ff060c749800a81af12b429740d581fe146c06b83550b923a9c06e80d90b9e0bb401e85fb01aa00cc2328183074a3a4c537852b0951035628d843706aa037c75380d501ae172401e801307820fec200838d1c56017c0c590110456070221bc2ed016610860b28bf487f70fec1bd8421086e105a07fc35501ba036428d82ed007a111c23283c108023aac07f473d9152227c47788a481ff146c17680ff17ea059433b40ff85da02cc07f902c88cb00cc0c18e9314de0f1420084591f69111e1aa80dd01be036406a82ed007a111c07f816508ca29bc33b838d0066060c749446580f63394009838d0382404402f444786aa035c2e4837d0ba203542c0851b05da2fd4059902d071a3dfc0c18ea71e0e09ec1818a0f1c723bfa1aac51b06aa02dc2459013085e3cfa1aac0d501ae17447708581018622c41aa886715f621a21aac8b111fe0d521ecc1d1247e11e21aac88d15f622020e8c46708ca21da06bc0d50a360bb401e80d700f2037406d8163214207441aa801314290d5606b851b05da058c5fa803d01aa037406d8fcf029209e44d181d12142258c78388b115ad035e06a851b05da00f44ea8bf524720f6453783c518de0efc2239237001e035c0e081fd06ca0d5436043d98a3648e406a82ed007a092c4fb81fd030606bc1ec80d90782129c39e49d581aa146c176803d016e02a405980ff13aa3dfc91e8405077e0f0453780ef0496448a4eac013030642744ea800b246e0f14508523d9efe0e34715805f04a248f206ac51b05da00f42de924301aa29bc1e39239080e02a421e898112f603ba06ac5bd05da00f4575851b01aa05240b1807117ea0f0c0598407080a10a4816ce2b205a017a921c1b1049607f27a7c3c708b2100a485d2491e9d146e28d85bd09d6041427784b305da242c14189f7060638ac12b924324930e6c5835243a49a226445588ad0b2e3b72485c4ef0a3616f4176803d15d613ac0b9818f24860c0c924824b03be242a924c5bd03fa06c49248339029639740e9c1d3249b3c1c71c524b91162bec43f52499c8a01b2921c10505da09f2485cd2714de035448580708a3700f417681052482041c27284eb09de12cc9218173248e146c12b86c713d2279c4d3833900a5146e77088b71dba3b5445488ad0a36225a923c5810b9e491676e88a910e6))) (q (ReplayFast.packedGroup 6 0x1bdc8b28bab0e6124fe691807f0012002c006869f0cb21d541da829f166223b234fc7a5001a002c004869f0df21d44336838704de28c234fc00b001a002449f829f11da00dc34f85bf00fe261469890950e5e1b0c2a086510b2a0f6c52386051b792616005800d00121e943a889850a161ce24c2c00b001a002439c893f15a601ba49fc00b001a002436487a5130a247c698893f0eaa33543a88a2108ce142c63f85fd0e6124fe3d2829f11da002c0068009127e43046f490c30ea21cc4517c5211b4124fe4c2829f11da348c03f804f001a002c0048031127e1944364915d212e1cc24c2c04f001a002c0048031127e194414f88ed1a4601fc0d1867b0b02172c2df90c10df228bc4c28754945f003400580090b7e1be42e590c10f4a09bc32c8a210ea23b34233850b14f524fe2e6893e927b0e1c517454f89d20efa14fc54f14de013c16c8335053d153e004800b001a292c32c8755127a1cc46918de90f4a01fc86084690a9d196626f8658949701bc537804f122a34c4006800b00121d446fe8a20927b0b7c5e0493b8a421d62137c00d0016002449d8c270e6209bc16f90f084df309c3988a4b1e160024005800d096624ec49e86590eaa09bc476867d1a4637a43618b5f1b7601fc86085bf0ca2068c1da89830df1309e004800b001a12cc32c8fd6978300340058e8e94972f0486084b3001a002c004865914952f06311893b0966002c0068009006e00c46138bc10d2244425e0c93b127a12cc006800b0012248c87a8c890df2194403f8a21178224ec2598f5920212f065108623127a24ec491800d001600242598c890df236a403f90f50ca201bc5e086070e5d40463dc8d30984f24ec2598c27168e01ba802cd870e5d309e6138731127a002c0068009006e29bc48b8fd789821d52613c341096600340058009006229bc567493d801600340048751127a12d43aa493d801a12cc004800b0cb124ee63a893b09aa430249dcc7500160034004803714de309c26589170ea109be259800b001a002401b80310b0224ec03f893d18ea16142c8826e927b24ec03f85810966002c0068009006e00c47eb80150b1a24f27ebc4b31d6716045af4a4b897a1d5249ed111218124ee004804f0016003401b85810af509be81390c1080a0e742658750836b197c4ae81b5127601ba0daceef0b020a8c006800b001200c402781b500fe23a42c98f0b127a1bda0dac581054600340058009006229bc02781b50dee3acc0fd801504de34c415589190e9106d6006800b0012292c15a8d31036a1d2249dc00d001600244ae8ae5058e0af449d87489f6b13547774f9b85be418435c829a9edf0ba48bf4f4589163c962178b7e9aa747a40ff4aeb941e354c44747358e6a20fc1338828948f431457580f681b3037406c91490065242e48591450c2e291a783c4a7029623f276ad14711fa052c2564eaf85ca36044a18eab8372024a0a1c2eb07761bc40a1914e9d2f21a4447838d16ad2ce664e8b2b967215ea2ecccff1a1603742ec422d96660f3c0d985b122723784595913d177608b488d4cf5981a2e2c67a4e9389ae36ba72fc2dd17c13946290881c9b5f115c6d74e4188d22dca714cf5d0d4937462768cdb1ac6362c65cc42f0a390fc664e83cf1a7216b43a6816f03c20e821b9c3730a3e45fc17482d30b66247c3618b5f0c261b047608f1d227e01dc07b83f1218a2bae230805d04b10dce57580e3197222141b98888997316cc5758b5f0966184c3618bd70bba32e26e4c0590a39371e4fe82989aef1f6c54588529a37199c5eb4a4f949e03f2575caeb19cb0b4c8bf4ccf9106141c43b40939746024c7284c71a09e00446214aeba1ca16cc48f838d22fe1b0c5af82a305d6335463284b30cfe141c5754c658fb620a44478bc588ca220a5d9c013193d2e3600983771b912bae5ba88770f9e211c3f58c31199d2b5e1c38e2893470f4c0f1807b1345259e183887483a3259c0e88866945731944144a15910a223c2f28888942330c443b4a0f90ca0e1c44c49ff90ce1f2c4b388f293ab0e1c2d08eae81c7038c30991f681c71b0c2d980e30312157c86e8a050026247c34b83ed120633540f183d31347185407b40e38d86038a4b3c1d1178923be2468b2f04f9038e07185b3123e41f453e88ef07860f34661890b0c2603da071c5b321ba038c361907d0d2e23bc4d184e912cd268e0f183d3121606f489c49678b664374361907d11de1a5c4da80e309e60fc448581bd13b9242e8a289fe91df371c8fb474580f6096234fd1f70c2a475a071c5b3227a272c47780e311fa00244e283c9228a1b0c86240e38b66272c86e90df123e01dc07182590d3e1d1469c8cc31cbd23be2d986130af11d160928f248d3f038c2ba81bd1d2e05344aa415f81b6057c05981128cef173449b45098a122d122f6cf6f00bd146e26f8d77120d142603c814b132e384a05dc48b0176024c00889071f3212b2232c0cd0cfa130457d444789da45b21d6c67b098a0eb221bc66b0d49100e0c8805e87f705bc64f43f581860a321dfc6c912cd0e9628490d6871b2f94447850510e90d9635c8c7084570fdc02141f38b761a620f2c2df1b32325405b84ed11d61a740f281f305322ecc115811c86bb22ac28385491faa0d745158d9886bb22ac2838fd505be21c4876809704fa0d6e1818df686ab) (q (ReplayFast.packedGroup 6 0x21d289ec87322621f9c1ef88711086090c436858f0dca44f44374ca789c6329a89eceeb10e90f7e36183df0d2e16fc76643dfa27e452427387cb22621f9c436913d10aa12cc325881905662cc43388ecd071a0dc4421815b0a6a14ec28f83dea29321a4433886d227a42bc42a513f8ce23b342df907ca27b44c443684ef09c6172c520907d0ce129063e58a410fcd44c68988ecc89f73a4c0ad84fb0a7144c689e8871226221bc3388875071a063c2f091ab1f2944f689886c3220144c633885c705d241d489882e90b8e41d440c8bc910ce00f43e5846510d144c62e38041221e219c42a8869215e21b2893c5a702e625fa520cfdb10320acc3278649148144969008842a24716ec88651078c9623824bec3d303c625f2878c4450296002a746c2db1d1943b62748b34a1d7066439d50d7a27215ec64f8f11226118362d690eb124910d62c1860d086a1892860c46908ce220c66a8874a17b161434250a1a22e2e1c7655097816a04dc244509589da0bac05b8118a11f0f448a38e12a0af13b4178869ca0ab195c233888b111e21643d48884a09b082c408502d8416216a813cbc9008140462fe87d6971321845c48894a00b14b40054fff90aa21a46ea88669faf20343e087fd1d261ffa057c0af00e13dd612f91269ba7130c76e4419884e105c20c807b002606fc35a82988d2b0b4c6228077029241521c2c4e70d2a137c3d885ad0d1e249c82b819106fe0cd46c08e3b06dd0dfe80b8166813319a423384d1018211d41c2809f01320dfa0c1c339066e002a0c0c39d1ba500c60c080311ee901f60c1807502e201f40fc4fa19f4222b27b8c7d7098e21fa467c3a3119e01c279fc4ad1e0e12a278acdf5096619cc6204c878912321c8584f0b8aba156c0c8839f00bd37d68f98df49d7316bc747d14711f9385e2d88c4a8bf717ec4424dcd835a05c2301c05b00b20c6c0598eb90c0522be41282b70fad17ee2cb888a8bdb3a3c457407380ea10c42198fff160e0b8403981ad030617ec2db825703ed01ce039807508622c1c21382e100e2469470b80b704f201042fd85b71b9901ce170827d04f602c40c185ed00e301c403945ed85c209ec0c1827d0162365c03a8431160e10cc21391a506f6121c74385ed0bf53a3e8c891928bdb0b848bf84f680eb0b846348e2b0bd901ce03a80730015385e170827d1e7e2cbc218848c9c1f133c3444d538b9a13b463080411aa607f26f3c8730a16223230bc6170c2a002a6ddc3c91ee22dba6d4cef71e42141c90e4c5d878e3172698c837109620846ce87d29a471b144974c899106333c63acad31005309e442859b0fd5309644c859b0fed2f7e445880d0cea22aa5e0c7f717ae1faa5d5c52b0a5a0f248c0800a966721ac2cb887095870b443784a93890e12241cc80b900bd292e32f8684945f16743424a218b521a1249fc4d90d0d23b63098d0a8f4b1354343475582de06f23a8c5a90d111d2626588428007362c6b1842f000508ce19d833d2382002a0b5c03d198e037c549814502d508b66f0822d03662ccc119814905391d0606e89288e7316747da4731805600b439d874a8e5f12fc29a47238b8e299237cc33d00151bde42387eb0e2e2212372d0bd10e11a7e21884868cb30e1c3e4465185a609f2221c7d51112385c411429f88ae2ad2137c4df079216e459d822b98de4442105c6671c1d07b60ad8ac2836b443c2738143139e037c0f6822b095d01fe42d85df10bd01be5ef886a806f167c53a400b801231d4137800a8063082c0fc401588ce17f2006c00918ea09bc0da400b836a2882004c01521820a7c005800d001200dc018807f22221e94005800d0012005486084e90ea2141427787310ca21d54290846904de29bc027806e80ff00340058009002a43042e2829f0e72003400580090df230946d48a7880df367c2fe8749122a34c200ac01500fe19443aa90af0f4900560058009001a0f6c328801508861bda00ac00b0012003414f8015006e475c37c86510eaa19643d2872f0a4242ec03787a50ca21d540058009001a0a7c00a8a6f1b0e1194698898b0e911966005800d001219643a8873100160034004803723ae070c34f8d31001a002c004803723ae1be414f900500291a7e328800d001600240188a6f220e305232cc00b0012003414f801508ae19443aa8ab50dc919460058009001a0a7c00a826f006e19643a8869f09c6139c860873108ae1c8c2c0874123ae16ec37c8651070e33a23a0c00b001a002439c800d0d3e002c004829f00fe138c3a047238e461a7c273873109c64304005800d001219643a8829f002a09bc3d285051b5e299403747238d3e002c004800d053e005427190c108ae139c39886590ea209bc391806f02b61e94282853a8e471a7c34a88ed09ce138c004800b001a196417782e507421c8a476c00b001a0024878869f09ce1cc4005800d001219643a88a6f009e245469880a109c6430413782d905ba01bc328815b13e91a7e0058f14853f28bc34f90c11bd20a7c476875500160034004869f21821d4452584ef127e1cc2525c69f1bce4302517c69f2182172c2718b5e927f28bc3d2469f8f4a0024005800d0d3e19643aa8469053e23b4137893f204e16fc5af84ed0e62261629088f2927f1e94691807f0012002c006869f0cb21d541da8469053e1b0c476853d127e) (ReplayFast.packedGroup 6 0x3a1a7d1c4e711ae0f44663814d21e533361628ccc9d3f15cc6c04e879d0e129c5dd41098212227433c887f007222a433d882509c6222c7d18971125620344278e9f11553e8e01c88a91116192436288ab1f46171444a90318a0e40c27d1c88b007222a445585070d8a213c084889d0cf221fc33d882509c62654569880c821300e445481092392138c5cd88ab101a49c47d186731ded472608480391152241442790d5239249e4708927a821300e4454927509d22e8493c826f021224a293ac039115216e493a91c91a46213c93c84ef24f721fc445852110e214143eb815b096614d293cc039115216e48e48d23109e26545ef5275807249cc4544fa3807222a443892750d8a22ac7d1927795a6213a93ac88b007222a467c889d0cf620946808cdf0fad49ce2dc8448a4e319ac937cbd7111510de2f08436a4db336c2768db3816e36ca6a9c5cd05de0014364825709d2354c03d90c4a2d745ac441526b89be19da5d9ca0906ae300a06acbb301a9065e2dd82dd032d424684887c30ff20aec40a526994561fe4933c8e510293946728881a9afb13b41798d1e889311244bd41979afa28241078196a4cb15e40f386449f2f3e5c3e2526385ba347a466c2e9119949861e78576a4bf0bcc0f9525d927621f292ad25510b1496e061873aa4b316fc5af525782e6240a73ac5c71ce949565c087eaa4a72f945694659a22e01bc2fe84750cb21f42928c7d7101a1e5441d5179a49e1f1c8bc87c0a49f493c15f82bb0fc5493e3fe82c50fb92a86550886ca49b0e347eb5249862a0262744c8430f8e3a243fe52478bfa21d2922c7d717621f52920c8ab10a61f6c91fce9310c948f60378f46844720341118806a123424483c87fca04f171c886910905d2409a4fcc7d3110e27e440451aba35620ca91cccdf0ff935fe2078d7ea46f135c3e25225a15e20c2621c29b05324894621423181d608c4912c00f037d3a667798e9895432024448884b0fde20dc15c8aa0a43b2214233886aa42b1fac23387e6a403211440d87e910f61db4418496d90ee25b440246578cae11a442c87eb103a363c44351f3903611a440e51eb88ce47a61c384c917291e263c4881ca383206c4708816a31320c42349188a36b21e440f87d115da2212657c469195d1e2644287eb100a1f3c3c48868a35b20142338800a3571fec4178cdf0f89464e3f085a11059025604a8070a3131fec41888350e5620da898c8f30f810386233913080670384019513180de1972888d13110cd40de11882250c7d0fe691283f90ab9112627185b90792178c2248f3e9d0b138c67c85b907921adc34e84af1d0a391406e82f49c77090c31187ff0b4e4622111c7ff04462002209c0e701be039414b81bb03721c2400580711c8a15dc8fb8379175a0dec71d84131c56017c80b83669ff701c40058d8d072240da3d7c0770f5d1bee2e086fa8c0310cc10b85110c013eee127833706dd3bd6320835f0c793b363f885e50fd93ad61518c7718f21f7416187bf066a1bc43f587e9066a12fc01c8c9199222bea635c24f1d69196632c87ca96572cac2bb4b6585ce3fea338c0c315f501be0378ef48cc714d4635853080df3b343388b6521122d942e2911109c630341698fbb00de19a48c9803f0fee198c311864b0c922acc11588a10756163c528511180de19a43ed8883097644445b285c51c09464e5b285c505d22f846068a6500de19a425990d5227b1f6c888d13d10a52d96037866910ca2d94441866314d2223a6dfc2e9031e483c0ff82131b7d2d9603786692222214c4328b65221e1f6c3319191871a3a4a888cb651c0b0b945324b6580de19a443286630c4616b42e388a10fee44445b28e0505ca2d1c1c28fbb22db42e44534e0580de19a42e387f70b5a22842c0885300de19a43ed82c50076198c4bf8a8102e606640d18e051f752d96037866910ca44443ed84d10b8e1fdc2d688a10c9a192c32488831b1e0ed47dd82d30f622d92888c06f0cd216b445088652222220c25b83b500de19a44478055114144462e380430b5a2aec175911106b2050a888c06f0cd2229c3fb88a10cc642e47dd4d2f816634ba6dfc18f1b7d08ae11584a89567138c2e28ab3079234e421e9110a117004c84551578a0a3a4a8a7c82b0f8a36bc416513fa36a2102331c06f0cd2198c4554a7d8b8e29f2331c6631d993b0e23287da8cc744fc7dd806f0cd23b0c33188ad111e1b0c7c28b8722932f143ed513f80de19a476186710cc622b42df8d21132a014442984b309c61f6c89ec15b04a53b0e03786690cc622b43618ec29e4f0b1408a4ec380de19a43388663115a038c45085bf227e26d4020910906e2414a1fcc3f9041e0962520c2590c81259e05982d104f902b6056807087bf0fac761406f9e4e21cc1ef806f10e219c40718ecc80df01bc33843a1998a1a6417a8cf716720e841e68f1080df20bc52083df10e601bc4b3506f8bc22d424b3c7cb108641bc1aa89671f1d41be837887480df01bc434887307be443c8a8886710aa29a61c68dd480df290442183df10e616042dc85ad0b7621540378a690fcd44c647988189c0b0b4c7914b818b4e3812520c87307be1b1476685ad128e19c21efc87310da44c489e83df1702138c2778a411a4617147664b818d8a3d6434b85c517010f7e43983df10aa21c4436886f1762)))) (q (q (ReplayFast.packedGroup 6 0x379a20ace99115222b445285e10b0220f4794889f082a3cb46398b5110a23cc43fa85a710c60e744c7912b0abe4694858818900e21232798c0731b113ca674c88a90b0216342c788630fea0e742af818f1e593a6644088a9115a22942f08581112e22dc61d8f370a7e3a644139231059e46ca74cc88d08d22de441e4de79bce1a92741c18f160e3624241839f050208642ff4e75806639be07280949cdb0b549184e3991164634174869b0966137c43f835d15d930b622b88aa96ef199c5714a91897a4362000c66d0001296e54f914e888f3a1c2234a498cde2dda1ecc47307b125fe0378e38875b0abc1d64417a146105a24cc49109311ef62608538886b14f421a4739a3b247b22f6c06f1e6113e633f85ec88f711cc8504419857248820d3c06f0f7904960098e7481d3198439c40b18cf6069a038c0b100e103960928070817f039403840a7814e01c2055c0ab00e102a605480708023004405f400f801e03a2075c00f01d5105e3f787d310ba22744bf884a882734143d884130a5a14ac4e3837f00a611ec6ee8225053630b401f84a3094e01c4359897106de105c1c8840508020dec2e08a5a882f0e340378a4888273414037841308f613e414d80e7001627146ee86c1082e106436386c3071a29267d0901514921fbc737885c949301bc52487e715221f8a524c59305961a1220ccd05222e10646828a4917ca01bc7948e4d8d8a3e72524c8ad0fb622ac43286c5071a36bc4294419a1463a0c3414417882613e414d80e7138a1b04616800b1bba34143d8807108f630341e08bcd072212cc1bd8419082e156c37d85810d063b4227cc33d00a511ee0c781af1c363a6414d44139a0a1ec403c807b08260f147368ffb08f6063c0df441380f601e468287b109f2039470d8071031e0f2c0df84a91c8a45342598c9d0b02104c3418a489b371f6c5e5c7f71cde2192524c851107a22b41838d9a89f33414020807b00f21ec44c584ab149231140c7827b09f22f2c872868f20d1366e44688731bee22b2682cac301be273c19a833d0676393402989c7095612bc52484e71a0a06fc8f180709a0b0624729909d1b3609ec059851107de3412257c3c509ca12ba940c06f0d0d07de940889c83eb06140fa81f70b920102941c8d525031a142c987f282a714140a94b5b96b61f6a346c03d0d1949fe4478521110549f642b867910b949d62348521093149c629084571baa14e4283907ea46f141c6ea51c988d226128c6c0c10fad45d62e290eca1e7202457a884aa12b01bc23a507f90a6056c3ed492b8d8a24aa828ca3f20a12f7e5ef884ea0e728fc3ab8cf2a0c721643e48df3102d41663358bd69f13333c5a144999d8e3e4c7c48499143a03343e44d31986e1c6c50e8d30986f30dc3e387e3056620527c1c8ab10761f5c4278f831a6540c68c6882ca01721d483f882e949b0df45264ee98a1e2aa260acbef0fa52a7e91b882c94f74274056827c942f0a8c57048cf80de40d2466c4cb08f10d76290888a83172a7c406410987260dea060c1d3113a0424430888b018212cc273835c8183062c0e9888b0212218444e80c106bb0c4443f40c1818243ca0c5c18b10e2042426488608183042443080c110fe074c81840c1831621c408488610992222c455850b08ce01bc06085c714f62252060c35d104a11ac0608267107503060e9889d021221840c58871111622ac412884f0fe637e440682eb055a068c02184c90182074c44e867b012e0fd408c435d86ba074c0c5888b10e222ac285806f0212111c72f8b88888f037c16f804320c6050c774418b911623340c5880d20b22094093884f054a111c084886103a62274857887f221a1fcc0d188ce919b049c427818b101a23342e388950cde3a7445548cd824e213c223818b101a4164412810903a61fcc44e81a3054a2332467c89d119b19ec430873b215e030c28d887e888f13b424385031156062c406866b024e285c427418b89da02dc245810920b203bc22380b705d613b44758d97119a062c0388393212e017a223c4ed001e0044223900b1b16063c21788ce81df02dc175804319b603bc6e88c15073e365c839827e81df425417584ed15aa05042238d6301dd4166276905922ea232c406517585be13b45a383a191560e8493b5067816e3d2a82cc10903a63e6c43f886120632274857888a9f37037c28d4cb189da1a7254fcd2b1075042608484ef06bb0bc45a34109a1aa04220dac2ad04be2a7a084c88b0212014444a8cb1101a0d7443f80df1f3606d2658c7f31076042402890591129042608481d320cd0e86283888a83a722ac81883a1109e49c41788e25112a222c0e9869a874349c4818834123920e847ea91748743249485f85ad1a0613b44da83a11962435a8bac88b0a0e49d41759174a4eb49c493c887124ea49ee27785b90d4149e6276869aa4eb222c2838b88a393222c283927105be32540378871239213bc7128b88a4e3222c45585070d8a213c41d927109da01bc4a9527191561b1442791c990760c1c445850715a622ac283880d05d632947ea86a8a063222c8e485ad112a22ac7ea92710d8a40c2938c8ab239216ec3f985ad112a160427389ad101a29d445151c989ce43ce34b910f101a22ac44586c50cea213a7d1c013079e2ce2742c5b91d0a25ea743c2df09ce331c46b8fa3185a) (q (ReplayFast.packedGroup 6 0x20b423b84e710622b5c41a8aa50d92183256bc83f02762b5c4174aa5907e04ec03786391196000223bc7c5105a12cc23b48c387e22c5a23bcad5105604ec41780010b66247c3fd80a10c7211dc552837d106a34842af88c310252b5641f813b00de18e4000834111970dcc7a3442d905618e4569413b91960004482813b00022e2c56a803f177e10162d684e9073a101420483c708592efe416813b107600045c585ad0c721b144198cd51baa20c209dc001171616b456a813b0ff61b24690854f129a325c66a8813177e435c1518f5121d52e2e09d87fb107e20d45c5883b0a9e25348c990690fc12e2e41a813b0ff620fc2f5866b0c721a9256ac001027613b431c88cb191e0bc43648ca5107e3c647a448cba31204ee000813b119629e66be915101dd232e46582e510562e2c09d8813000229e441d80e3107e20d454fc66706e529e63e286390002188c72b883104de4252465c7c5119604ec409869b09be395c41848cb80022e84416917f10761f1431c86c506c33a4c415413b80020b4c465836109062e848bf8b9b22aa1f840b487c506fa20b441d8a9f02750d8600082d3174205a402087c5119645fc13e827f042a0d842598a790b7647fc6018a0917662d2253cc82d1076115c1be87e122aa33a21b0c2d304fe09f410a8ba1173632940ca80130e223c941d1416985a62e846be84ed192a02dc6cc80430232336c56a80db06c205a2465ca7909da232a53cc00105a62e84416917f107618e43e28a7909be20c4419852119b92a661698299122a052458e471185a606e43884a7980020b4c8bf8639194a20d441f8a9914f12d761628a808e230a6448a814901d518e64198507107d0efe2d38b5c813f05bc0c94001813e20bc4198505013e20cc388882b0c721f140ad882f099a14d429088310a76113400083bf0b8a119c03791ab08ea0df467a47118c72027c38882e523551c4600083bf0b8a299231cc3bf000218e484487fa8c730efc00080511026027c417883308ce01bc41b8b83175220e21dfc09f106620bc2828711107618e41df882b105a027c419882f106e24ec4188ebd1f42111e27384469d7b3a4c3e24beb944a1fea388c0010b7e18e47d8809f105e20cc41f850b077e48f231cc3bf013e20bc419806f0a0a41c4416809f105e13244198505106e119c03780010c7220ec22b8711127620c452dc4e708f2025c1758beb1d791c4631c883b077e027c41788330a0a296a31cc3bf105620b404f882f1066141441b88130cf6119c03780010e221e3c3a785bf0d8620fc4da87c51072150432e8df704d249221dfc0010c7220ec04f8833105e20fc285882d08ce01bc2648ffb0f8a0dc41df48c382e63dd231cc82d107220dc5d8883e813f000441b809f0fc2230c31c82d91a421dd441d8ffb0f8a46cc26f892aa36746cc41646399056230c00091890c72478e2df8fb18d8641f231cc83b0c7220fc04f8043105a20dc41985071f6220c46e887c5153e36ba8c4c833107e46243fd414f829e0eea31cc8c3013e000402884e912460e742e2803f0812101421c842d0c72263a8ecc409080a10e4216c42d131d46ce6d58830a31319ac86ccf8b1261230e86c8813013e20dc3f0883b0b1e230c41c514f8176496c28d50d99026027c3f08001106e16fc3618de916be335441684ed106245743e2434389da0d0a04fc09f05d21fec41f866b05de3e2c49888329caf1194419409f8002171c4a5883100021dd4416809f092212f4419811124e9027e0008e5f1c22044426f882d1062000472f84b305ba1c8c850883324e220ea000c8351066027c0008e5721431b0c6304001813e20cc000881321421b0c87285cd19aa4622850c833106a395e72b883aa12b3a4c416506994ea20e204fc833107e141c41a8667013e3d8a7e6c0fb01fa030c04b851b0915027e0008fcd105a13a404f883e9f9b20dc0008fcd1076049c3e286c50fc20f6c6d585d319aa20c27e6c6c5106a1f846f4883f105a3ec441884df12de20e47e687fa9f6342bc4194f9786fa02ea511c51f120d0efe51187fa800341a44198835107e000404f84ef09c620fc417820b1076172c48f8f96813f1b144b78bc7077e3ec2000c833105e20fc285906900de000404f86c31e81143625984ef09c61f14418817b82b6270a04fc6990097172c7a04001906620bc037883700960ba400087e0809720fc419882f0a1648f2000c8350b1220ac41f850b08ce14f4388878f0e9e0bac16987c5102619ec0d184cd058a0004286847902f6027c0255069906620bc41a882d212a1414834882ea12b13244165069870e119c84a4ffb906e049c417883308d63b4c418893b10593e86419883f0a0e20ec41588371ff620d454c8fa10ff643543338a5f105a0df485791eb1062358c4174ffb8b8e420c886922510593e8641d88e7107d3ca633289b69da3168c3424e9983660a82741c4e312c600fc2dc83c90455395e105883e9bcf167c7774dcd84ae1b1c19a898b1b12269c0a08e569b130cd416a836896cb0e2418d8b64990f0af44684c3b8b6202f4711443f85b613940b54415830a373203ec5811da210546f388a918763a8c43185a70fea3cb47418b07072e362421f8b07190e01041cf8071035a01f261dd1dd1b7630ea6f3c5811152227c45b858d1d46218a20ac8a9115a22942f0841500de) (ReplayFast.packedGroup 6 0x39c1ab491987e60f240138929095a20e42718d11230d0fce1f9891d105d0fce61a85dd049a0b748c382db142e1432126c1b31a5216d45e189190292002c30b8227049a46041f986409717374c4ae8581054648c40134943a33a472a1c9c4d51db90b5603a8a0305aa250c50d80e7017e002c1e5839312bd2ce644885e511352c661858a1515af19ac4984aab804e2a966a38a4a94b3452c52349d78d920bc464b492d8b0241f23bec5810efa351a134c65d04d202623a8cc3506e61b9e33f91870ea21b9a409c6c321911d464488c3505e20bcc16f8fad08ed1b9e8c386e7243a224461a86c30d3612cc27384ef190620bc50e88308dcf30d42fac6c324f1175601387511d99116e19c8e5c86af185c93080be86a30b6c4eb434d895a12a406e8e8e81b30f3c1e880d8838f041444985f50e5904162f485e52251009e77b82a3004e1b9c0e38ecd102604148c382b51456175455e8617069a2b0c4a18ddb053220bc00581b91ffa0f342bb8c5d0b02374c418434d9dee175401381c71d9a04148c382b514561b9c4098abd0c2e0a8c2ee8e6b06a212ec41885a9069a365c41c84cf1db90d36715834d08b50d4637381c71d9a04148c382b51456204c2ea8e6b1dee009c55e8617054617741a883571b2e296449685b5238524b641c88b1125a3b3252cc1c7004e204c1518ecd020a461c15a8a2b0dce0d446cb88390baa037c6e284ad19fe12cc496c8310b5223fa2eac813038e3b340829187056a28ac373802705463bdc2ee892d1586273c387816f1632273c561870f02de1f1406f85d5069a09ea2eacbfd1f8e12bc2ea492d838e04148c38d47105e3b7408284bf230d24461cc848a905f21f42f28878820b204c0e386e7004e0a8c77b90c30d9231fc418810501de20e450a850b22fe32b40e8806f08ea0e1c4174105a2fe3c5c488898b020a283419a8d80922342ac7f34813838e3b3437382a31dee20ac16091870d92325c0e380270dce3bdc766882b0582461c36482a324f220e4861883118fe35cc50a81d10a16244443c84b7102524462f28387226a21f241cc86f0bca21aa418c85f0bca216a417cc831511204e23a838710f2320c50e8890893b1b2464b41c78dce009c1518ef7234e22643fb81c710223da4160918721861b2443292790b42244443a41c78fee1b9c01382a31dee127451582b5230e430c07786c922fe27bc43a8abb1d8e071a198c3310666002a3e2ce6b1585127677b82a3004e1b9c3e2918700720cd44c58a151586030c4418f3915f5071e4508865093a071c88c47c5a1861b248bf8865192a1f1445046e7804e0a8c77b86e70fee214c16382b9230e20448bf90d11142010c432926d0d861f1643a8abb110649fc3ac46e7804e0a8c77b8ecd0dce212416382b9230e20ac8bf90d11122010c42d926d243a1f1434d8abb096621e46418a1c8f8b1b0c77b46e79d9a009c1518ef70bca213416382b9230e20ac8bf90d10086217c373926d10dd1b9e2f2889b1dee285436185f995764972013c7c51d9a14341628fc30bf228ac3e2850d1d9a0afc41582cb230e0a8c77b86c9125e3c5c64b85cb09660cd46c089550186009c71b882f124e179426f889b10fa1b9c42f402780ba0c640138812905f1f14766850d0596461c77b82bf0bf228ac364892f0b96216c1518c97112220ac19a89550186360478b84b31c6e249c26f86e710f120ae88e88068f8b17e451587f70fb60b1442983350f89204e364831904aa0dfc52c47c58fb61fdc16288531dee0b2c8c386c9057e204415187c5063224b23e2c5f914561fdc3ed82cb230e0afc40889550186360477b82c510a61b2483e85cb10ca25c425982a322fe228471b8e1b09be220c373c3b51b2618e62348a148bf317e43fb82b30fb517e676682b30a1b1f542f287d0897716d422e863c885b184c2d58ce70d8e2c4c81b875486c317e475d417b8cca3bba09dc2df0da90006000817b0b7210b44098d23105620fc09d8361132a494c3fd4361800205ec2dc842d1026348c41588330c72143214fc2dd045905ee419882d02f610b44098477107604ec4178639000220fc65587a90a4220d441885ad1d0e348c1b087c482f705ec41a853f107105ee2168813000216b4691829f02f620c4271891d132a3a120bdc42d10260a7c02887c5000216b4691882b106604ec4178639097605ea14fc82d0dce0a7c41846e7885a204c00085ad1a4620ac23b883b0c723a1c75e442d827620bc0378639000210b42d685b9106a20b41c384c90dce000421685b9105a11dc41d85bb0fc216b441a813b105e27542ef8838885b2a942168ad7128d10b609d882f085a1f1455588310c722faa56bc6c515492b5627183c9045600fc1778d1e95572aac41a8477107604ec417863916ae20fa555caa515562ace177872295572a9423b883b000210b4555882d08ae04ec41787c5099a0a143f08fa322aa00ec559908b1a6e2ce2559c13b120605cc21687c5105e3dd43fd4aab981a2acc177803e954b20fc09d847700de18e47ce442d800210b43fd910f22a220c4416829f88ee20ec09d882f053e20ca216c83f085a1a861788a6488ef2a9423b80010b6604ec417891f0d9200143fd86a1124a2aac17882d90f8a3dd44094477800216cc09d882f0c7211dc27784e30f8a3b8c56a882b123e426223bc0010276))) (q (ReplayFast.packedGroup 6 0x26ee80f9194935f0c4c0378be7062621bc6fb8888806306b40184981831a07e24a1ce43139a3db2493cb4520960e8c24548398eda0002418c86518a61f6a417c7ed009a2122415c5ad0c26316464e81e11e22157a409c85f0ea317847ad46e7a0be1f0415987f88c7f1f743f387950f7d18de86b863700f601dc0db915923ae0ddc66246379966435a2fac7ff10aa1e543e4447d90de1f54405847d0fe1026628580988ae3295c35644938cf2068c24985708aa3068c5ce43f38b762602132c005027e452c78b894d09be06d62d986c905b21ebc19a86e90532310c0df86c101d618dc1324005801a207c4118005036909a61d58986800b1b2400285b3129e322c4a387df102e1fe42d08a74800b1b2441080050b0e162440b87df09d22f1a002c8210d9214fc13487df0b9a00146a98cd509d218148e04269904237a440b881d215e206c0d08a190ff106d640f8667027e1f0c40a8269054606d417a87df02b60dcc41083f31bd2205a1f9c03b09ae03ec061881d0a0e42bc29a8a23103506d60da8269a2fe09a41f9881b0a1b137c361869a87e7205c41090af103909a62e584e90d3906d61749268827f003409f81b52186205486880f105d6239460d41b5827e207c078800d102e17d417882f305d620543ef8c1b0b42361209fc6c31929003661a8269106215448c383f30a1a00348698a2a801b15448c3800d07e61434373866704d220c409f8fc30c7e20ac0da90d51d9918fe2a8918707e61434134883109de30d42e589ae87e709a44188c350aa2461c1f98de910710fce50a850b027e3f0c5698551230e30d43618a1508ce09a441885cb105641f45c38a2b105e0fcc3b04639943e2c246eb800a8aa304fc50a85070cbe3d8a28bc2e71b6513160548ffd023111de16d816a84d30f6c0068055230e250c79b8fb4844315b4110856882fb0b446cb4055827e3f0c50a80551ae63a74415405580aa20bc13484df02f909a661a86771d9a1314515813f1f86279461a876d08ed05f650a88390a1627942628a2b0cf626ec037846702fa143452c87a7001a2dec3b388930bd209a20bec055105e30d4273817d10561b0c4d6417d801a1b9c2628a2b027e3f0c0be854b0a2d05f64f2800d0dce161c02a882f09ce2dec61a855102fa204c76644c58c7213144158a15027e19d47e1463980aa20bc09f84df0bf301bc7df44c5986a1b0c4b8447b89be0b7c16980ba80ab27941da84bd00aa28521f9c521142904fe31f9187027e285a0e3c0cd213504fe09f863f230e30d417281c7106213a46f741c7986a18fc8c3813f034220bc1ed83430a1a13140e343438d9232541a185cd01dd071e61a863f230e04fc0d0882f0bf2279431c8a1c8343137c59f413f8bf230d431f91870d92279400683f300de20e450a850b15c20b9423d883109922c6444987510a1a247c5cc85811d9a009c01d813f089e0e940e381a1016207645158173124d11ee31f918715c220e450a84670bf230d436485cb21862e1c83e850d08f620bc4798a2a963320e450a8b038a1647aa570c63f230e20ac41c8d1300012aae59f80ba8bf330d431f9187142a11dc2fc8521163220bc4158a9789be3d6252cc4d1160517e650a806f186a18fc8c386c908ee179428689e5001a0fcc29185250a422c64417882b170e0b9487288311d9a009c4f7803b1262357418181c704f606845cb45e5942a18fc8c38c350d922794006812721861b9c41c88310bca17e4570463f93ca18fc418919d072527b60558118933b0f041c78d7a8efb139401e91b9152e058c6638c6f001518fe32f800d186a17743638a150a0e18fc41784bf0a423bbc65b877c8c7f30d431f89eb0d8e197c00685dd133a1df47778ab90d0a136441c80270a1a095c2e78cc90495267661a863f13d611740058dd713da143407384d9133a28aa31fca150a0e30d4363800d0bba29642268b39105e287c127861b0c7e173c5554b398a3e12fc2984a59986a1b1c00685dd0efa3d9c50f882f097e3b7250fc52b200927960068b3892b3009c342474189661a22351c6a3068d17ce27689748bab0bd464b400d986a17548c385b30d8611dc58c882b22fe26d428682a3186a17548c385b3001a28ac58c882b123e2a147e145d58baa3f0c0068a2b15ca30d426c84bf099613542f9850d105e20e441887410c2d175661a86130baa30d42ee85f30d8e33b4013895c8be730d425f84d5105e342c41845d5986a16dc013858114950fce2f985e711250d5e25e8be8801b003441789e506ae30d42ee85d5067a0cec0058959230e130c1f9895c92b316cc3618d151d8117564f2835707b630d42ee89590baa16cc3618ec10c7e11148a2838314b117561ab800d105e461c2618f3713ca30d41c185d492b3003441789e506ae0f6c61a86c10d863bc45c59186801b279461a800d142a141c50f8f3712b239747b14959850a317c4ac4a1f8d8601ac360400d943e0f4419d833d00192b8658c882a94430a5c2bf4a1f986a279450f8d71230d287e61a89e50afa009c76683570cbe28822bec5b7036615f24f2c61318690fce61a86150706009a1abc831143e0d5c41783f3004e04ec4f29186943f20c41ab882f07e6009c2868a1f15c2461a50fcc3519ca285e4158b190001125e2908469092d279625f895c923316d44f24357986a16d41e48a1f1232) (q (ReplayFast.packedGroup 6 0x3dcc2f745ed963213bc42f45719076181c3ea8cdb0ae230e4749885f03162e9467a87270bda13a48b489951f6533d641d857119b62b4c61c45719076336c0c58e050ae2000241bc89b187220ec30385e119b62d4441b4cdb98a2141c303888699672b4c7488c50949319d4524883b0c0a1c9c3e087fd1636448c47a8e3b0fb92926283818b0c0a03c4524872712f63f5a524c83b0a0e10dc7ec49c397562cea41dc18b111622ac283883b101a270c69192769387062c41d89c311562034335888b0a0e463441282a922fa4634362800119aa1e5443849c39116463443f8bdf1a46292241dc88b031622ac283918d1c0a213c0ad883b132a12cc65989c310fd32ce0c5883b05a63814455888b0a0e252c655c06f1f3920ee0c58e051156463441d8825150e213a638c825109e0abc7c145518cf61542623c5a7188d2f6e5ed83e69873213c426860710951b96372886c971314145c441eb83d621825bbd18d16ab222c43f8a4988ca209203fc86110be1f9442d807f0ffe14fc5244b4d900a1f0423287f89633181c372925d11112a9e430889d111636c443f45ef9122224c30388948317062c2d68ef70bde229c449866718a21a922f7cb4d031616b477b85bb195618142f7888f113222ac8d387f710ca275443a81270fb61fdc44c8d8710223d6426f888316ee29d623288288bdf062c2d685bb0bde2c643f945ef831616b477b85ef0c9614fc4b6cbd7110917be0c585ad195617bc5aa88608bdf2d340c585ad1dee17bc8c687a98f52082c3e88127034d1ea644287cf0f52049c43445ef8c0a000436285ad0b7616040788a75154e1e8c3908763110a199c6c38e97100a25b42488b77103a2844159867d187217bc5bc4b7785ca1b145bb4aa78b5a1b4c03786671ae63d6428384df10f2320c5534a758c0a225444589d509ae21c46388a75101931c607886c51eb20b9426f887f0a4211a4479882516ef0cd44c5871118e21b025a6c18b0b5a2d344518cb3114d2d360c585ad1dee16ec5bb8b4d17833c645e08c4398863c0428388851b0e201264bc8470a0e214a621cf1914263c025bbc8ab1faa49ba5a6c18b0b5a32ac2dd8a5b94b61fdc58cc7eb04161fb252dcef70ace21945a688528acf159c2838847169a21622b3c567163221222b3c56714b63a4c5aad02d10b1296e3e8820b0f9d159e02181a709470bac936418b995631bc0c581eb0946171c021856714b6226c443884b0bc2141c74990f316aa2ddc3e94a5b88ae010c3038889109a314474987d515a6202c5bb806f10de119c264893b14b621f25bbc4ed05d6489c6d94567894632ac0c581eb18de159c44d88870002141c5aa8fab1eb2137c6ea903e96ab17840d345678b8e07ac2c086070fe222243628c510002115c5aa806f10de119c264893b10fa33ec235803b08fa3d641c288230cf6099c32e856707cd2d5600086070fe207ac09387d51b5621f426f8f590ae32d0c39344a3831631bc64b8607196507ae42e860710bd062e6378cab231a228c430889d1116141c26b85710316174c7ea8f410c0a24ac19a86c50d82147c0f584a31b6240fa0c5c571018218142e3818b12560b6419a86c50d820a6c0a584a30a5e01ec621418ba31a32ac43085c70fe600ec637857109ae213c0ad82c50742062c46c8d251889236671f8e528317062c44543a187420b4c406457198de20942b888d9038645ba46cc88b0a0e1fcc2e38cda8ae32274655886118de222c28388a30a82160436280010ae21fcc2e38ef7112a2d544388e3916ee1c9a2b8c0010682227433d88a30a82183c3088861231a1dcc637803b03460acc6c7887f11b215c42f48965065e05740ed48d980de19ac26f8f59101915c64308001114622742a08d8f10fe19ec637888b0a0e2364233887109be3d642b84cab995616e4637888b0a0e171466dcfd51e6932de49582d9066a1b1427186c118860a6c03d810a995717142dc8c6f195632ce449820b111132ae2e285b918de181c64bc8910416221a637c8a11156181c4534c5f9db61a1262cc5ad1f45314e2de8a08986b21344278e8b0ff9306e26f85ad0b8a02ea386c27f03221c3413e42458cbe214a10fc6250c5e082410f824497d714844234bbf873a17145c5c4e923b12c661058846926b135c07889350d06214249ac5ad1632038c49a837d167333142af855b02de18c458b4b198fc6214c1ed884f15c2181442685e120a12b86427845709ae1f8c01d8d37193924d626b87e30076038c92789350b5a1f8c8fb857b0c6206645cb855c94b30e5c2b04a578fbe205c5c08814945733fc27280dd1d7212a2511c90b148d279627389250d6612aa4ddc93d101e3be44dd493d85ea1fe449e87c10ffa27943ff917f101a20144088a198a0e3a4a4f2c5b917421a7440084b309c6200c63e8d9e927b0bd43e087f913ca20148d6893d14321ffc6068df3100528663e087fd13ca2004268893d100a0bd42828daf101a285e2df86c30d3124f64f291ad100a200403787c1100e285c3ff84d11279285e17a8a171006138c50c4a1793ca46b440287f91be61f024f2c7dd0ff20bd43fe90f913ca285c2748a19900e1a742e5880d209a201250bc7f90fba1ff487c82f513ca20243e087ff22ba200c26f869d0d361b0c2e949e59012068c3e087750ffe165401d915d1006252c2df8a811019) (ReplayFast.packedGroup 6 0x322c3d486c5062b346c42442918e9a01fc0f5883b05221fc43f585210a0e0c543ef813b16a61efa18ac5e108ca1efc8a890590fb90a46148874d1076062c18a86e50bba178477b90db10dd1b961488315034e1d3218ac74d107601fc0f587a922a23bdc6b9831511ce2b0218acd7312d90a4614883410e9a01fc0f5883b186e1b943d48ef7062a292452dc667147722143e88465103d0c5662885070c16182444286670486141c28a85130f461c843b1881d0d4e0c5436b8a3b00d1292641d874d1caa289c50987d4944f119449aca1311111b963a6806f17ca1b92221c4430ec224862f08bd70f9d1b961a08f9c85231d341a0807f03d6062c30286e506760cf40058d8d1a4e0a445d085f88dcb07ac03f860503161d342bb857915ce01b41e181b90066255449087a90dc924863a6806f17ca3c823a6c07f03c207ac41d818b0e9a229c691813b20fe094c5d08e1105a638543fb8811177e361c44c425382761f6c2608252906f08cc601474d8e9a11a4447474d8c0a07ac0f0807f105249fc33e874d193a0eac3d4914309291ea627486728e9b229c0f0927f111e07ac03f874d174213a43d484c10fb607241758f028f5320a43d4826d1e064354513474d911e20a443a874d0f5320448a88ec28e9b20a41368da11e0643543ed43bf9106219c5ab887880ff01fc0c5883b03c20efc42b8ccf108a1d3440187a91d261f323a6c8451966220a1dfc9350c0a062c41d81eb03c21d3441b83bf114e2194414888f24fe30b425e867d0f5224847818ab51afa21d23d4c2eb19621ea21dfc837107607ac3a683bf10be21642f08bd700de19ac6be80ef0ffd0efe41d81eb00fe07845248837246e0efc3d44a49908e210464b8dd4906f24d403f883b0e9a418c5248837108d292641d807f03c22924529c86524fe3f4a524c74d1492266e4cd881c949320ec03f874d126a20dc831493580fe20ec0f581e10e9a19340e891f3126a11a4423888f077e266e3e78989950e20ca1dfc8890bc2216422b8d7d077e1faa49ac87d1106333c50948f590ae1f344cd88448e9b07843a6883b0f530e343d488f51112375443e48f5871a01bc50988831baa223a3d4c85f10aa2d3c432474d80fe07840c583f10e9a21043e4885710b22194260815b13111d3603f8605031607ac1f883f303c220ec3d4874d0f9a1f3c41bc4bd24e11ea603f87c7107601fc3f185a7109a07ac3028ae114b63bdc5e0474d89ae20ec22b860503d60fcc0f0815b0e9a1fa43f587898a4214e23a6c83b09ae115c0f5818b0c0a00ec2f145ed858a00ec2d3815b09ae115c07e8ce91d26025c52945e38b4e2f6a1f8c2df196101fe0f0818b00fe088e362906b14c901fe0f58905031607ac82b81e1107601fc11182d90c0a15e464e82e50a7e3c4403d87550aba177482b83f10f821f3c82c87da8a7f157c0b78cc487e30b9416c86050af206641a083f110ae32f45ec87fe87e31b1449284b30c0a32741d5845707e2311c3f443f18c0a15e40cc83f10fbe2f643ee43f188ae0eac62342238316299203fc07f1076088c3ea87d10a7e177c3d487da844701fc0f0883b03160fc43f887ed0bbe088c3f5866f17ae1fda03fc9f10316381403f43f193e207ac41d818b0c0a00ec22b84d717b5088e3628e051a461a5c40188050ff231f42598aec83c3062c0f083f103d607842f182f103160b6456a822305de0b9441d806f0f12001c00086d308f9178e0c58a6503c1088e0c581e104460fc63628cd4844718140c581eb03c215e453282e507e107860f581e10446062c4d886051a72252c1c69241031607844a5838d1955088e0c581e1129626c434e84e31dee20ec259838d00de088c3e588431d262152111c6a515d507860f081eb031618143a682230ae30fc42bc42238e9a07841c685ed0ae207ac3028ef7106e178c11188f520aa196247ac87515ea210a2f1cbab0bc520de3a68ef70ae22f0441d474d83c217b441d857103d6062c30288f505d20b4c1c68c9d0e9a15e43aa822f106e1acc2508696906f15e40cc80011a720ba416982a30d821a4c41b84ab018624d247ac2e90bda20ec0f58e8314b51b9678c8da88acf30d442941e1831633540f086b3120d07860f5818b0c0a49840008579033223d466a85ed107615c415180c3052a07847bf81ad05ea24d44d788530fc61b942f08566935f0a1c414881d1432205a143c323050d24d63e19085050f099c14341e189be07ac0c5860524c2000447a857919aa17b42b8883b16fe122c281842f0a3a0e8c870855d03c220dc3ed87c70f8601343df48378dca41bc91f46e590821f8c2d38934836f06dc81145ed8c0a07ac17982eb0ae2062c930883b0bda1f8c3728c428bdb18140f582f305d615c40c59261107617b440887f71b0e2264372cc9d0af20f444f280dd1f8a408a2f7cc6d000117b62b8883b0bc20bac17981eb1d0e0a8c7c585ed153a3a443ee45ed80020c8c90d4571909a22242b882eb1492229a2b8c571114e31447ec45718faa20ec42682d305d21fc412191e11aad07ae637883b0316336c0f588371c0a3eac00041eb9076336c0c586070ae22c6403781eb1c0a3c820f5c83b0c0e062c2b88b190dca336c2f690d50bde07aa2f6c83b0c0e30e40c5857116323ecc4d78727221e17b44ca4b199962049c17982df1f6517be58c8b5709ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x110c3bf879b014227d236ac06100c6011c0328045009200dc394808501020a9c84341c780c2018c0238065008a012401b87290b96430c70c914b0efe417c3cf8ec7038e1e2a315c78700c2018c0238065008a012401b872909663c5c3c582a70cf6068c31590c31c321dfc521879e8c570184031804700ca011402480370e5212cc78b878b03461e1c153808501021e5c2ca81da8c530d2c3c981c30c561e5c0218cdb06961e4c31583710c5118ae2e58e048c530184031804700ca011402480370e5244a429e858906961e4c3cb900f03421e6c00689d48697070c1a08d590f0e0d2c15182c50efe4344021926d0f361e8c3148df686970d2c314c3070f1d12de0418087096613a41c6853a87cf0b4c60e43df8f3e12dc80741058bc218aa01bc047009201840318065008a041489480370f6e167c67d8105006e1edc023804900c2018c03280452252167c3308685058e34943c941d79a361e7a01bc047009201840318065008a0414894803702e6075c0ee859b0b421ecc3cb87bb07be2e1c645879f1a361e6a1efc7bb0d9234543c98d590f0d075e02380650092018c02280610e5a04148948085010e075c2c085b30f6601fc2ef862883af0a8c023804900c2018c0328045020a44a40eb859b22fe1eca0ebc03702e6021404081d703320a8c34e84b3020a070c04080870af644e41d583e70f2e2e8436a877f057e0acc16287870f162b843c94105820a1e5c1ef87b719021ecc03f85a71ac132061ef8c810f6d34de3c98d2d86260d2a640c7bb0b5a020c0438b5f0f4612cc48cc5070a750f7e08287970b520f7c69647a18cbe1eea1efc1050f2e00dc15182c1056a0b1c16587870f161e4c3bf81891316377455e80df1ffa002c3cf914d098638c43dd4105806e041448c83de8a67184c64e43df8b5e05cc04383df0f6e1ea43cd84490f3e2ad43d143df8f6616bc2d28085010215ec0cc81d6820b0f24082879b0f3e020c04387a30a0a148425a8532820b04143d98085010e238c2ee83df1abe1eda1efc1050f660f1c01b81730b4a021404081dd03ae0a8c15a82c703321e2c3c98331053104161e185af006e070c08287b701c61ea430985790a7e05bc2ac83df238a064a082cc8111c614443dd839d07921e7c1e185af006e070c4ee816f198a02b4245810509661e82640c79b0f7600dc37d83c31ae21e1c0c8818900be02b4688810585460b1c13e831b0f2500de02380650092018c02280610e5a34dc3c381050f6e1eec01b8c810f4d35c61608d10990304143db8d370f0e0b0433287bb136e1ecc2d5855f190216a43cb839d1a221e6a640c1050f6e34dc3c382c10cca26dc3d985ab010a02043098c810af133fe3328cfe820b1eec69b8787008e01940248063008a018439681050cd62f5c3d14d5f80fe18aa68dc4b51a35356618982b906950416032806300c2012402285dd1ab2041269bcd370f6e357c3d98d150f75357e02380650092018c02280610e5a188c03f8085010e18ac6b085dd0bbe16042ae87a69a6f011c024806100c601940228d5f22521eec32f8d371bcd357e3dd8d371c62481c60e4d379a6e0b1c6a94ccb899e136c6654d5399ea1e4a69bc67f010a34b42c0859f0f4e3c5460e82e305a21e4c3c587bb18da1e3a696ca4b0f75349e00686a49a4b3bbc67ac4cb09aa136425f879b0f2e33d43bf4d1b8a1e34d268ac06500c601840248045008e0dcc0718667225133fe16089b699f71e1c1608d5e99eb3a9c3cf4cdb8992135c25e879b0efe37443cf4ccb8f3602dc3bf4cbd8cbe332a65cc2f3016e365c6c5848b212e32e2533c5eb14cd32ae2e38c4a91bf1ddc39988de98df170c6764c5185ae0cd44f586c10c323f82623c39f214d2f861778be0988709b437387df05521efa61cc8471a42207220ec5b719d9106e20e841b0d5930d64e7870f0de12f6e2748bd097830e3c721848a96c7121423f870c88a311442918530880313746b18d4d091630bc01f807100be0f042004b4f8b463ed20a9c52502a52d1615e86849633376c7cf829a95db02ac2454ae186623aba56ac39b08112aae5f28952944f2bc4737440188561002062c0c5012525b62888f0a924f02dc386492192a6000241dc0970ca11d3665280e316820bd22f7c14b168a3d12221c4df16822aaa1fac4df1c2612b40a58926855b0fd428d429185d22f82114c4bd16c5032e2e2839d129604346ff40c78196031c46f41eb87e62824114917a83c301ec788407f83c20a44441829103c221f403f81eb1076062c2f08443108a0ab440d8c8905a62e840d344438d8a38140008c8b0d32200c433914105461e543e643ed809a0002156c1e1052221141f687e9055a20ec12185ee87db0784148883b00fe211443e85e107da45a40d343ed9966200a148c2910e9a01fc0f5883b03162b0422182e9144e0fb440e85071ca90fb60c581eb00fe1d34148844305d2289c179883b12420fb45eb896c944f01bc3d48f1892432484513850719662012490c9210fa9110e0c581eb00fe0a44560874d03c220ec5d0806f03a22f9486a8e550886148451387ce958308cc89b46e597ca284a148c74d00fe0a4437283ed83d620ec0c586050bba178477b884d193a48bc36283ed0d2d2926691884c8dcb1d34148807f03d6062c372896d908e1b147028001191634b440246e5834e) (q (ReplayFast.packedGroup 6 0xa4015818f077641044758757012e1cfc26d80f88c5f1d4c3bb82c905621cfc3a58ac30d72332224fc3df0eee1a1434385810b2212cc24f447787be1ddc3b1862f0b161dcc36384768c5f0f7c3bb86650c5e2d143a9462f8d8e1dcc1ef87770cca0d2c3af8685155e2d3c5f782ab05821d6c3ab873f0e9614dc3a144d38b922cd225bc4b309aa16043ad849f966a1d5a1efc3df0ece1b0c3b1877b04161dca1b2c44506ca0f521efc3df0e8e1b143b184778ef619d43a943df87be1d0c01680290d861b143b987530b1e11dc5ae873e88ef0f7c3a186c30ee6163c1a5875f21121d5c0218dd10eb6132469d443d8e7e2b0c3a543e9999a1d4a1efc77b0d8a1d8c3a9850721ba2b4c3a34271892209c21a5c76308d219e4015802f0a42127a138c4b91b8107762c2898283af260c3b3410585820762043c5af079225ec1ff843d1e7d0216455880d18864942041cf2f10ae133c43340658b02156c45b40638b9e33b2030d0c508721912024c55f06ee240a023c50716a5011650f8270803300dc00c80290dc100de041877f010a1e7c0308063008e01940228049020a1ca40ee87b7006e1e0c3d190d5215e1e5a041c0850f3e020c04381d6810b1eec01b878303ba1edc04282e90f0e0a8c1a58d36810b07743db80370f060214032806300c20124022804707be252c5e485810b8e17343dd87972252299c3d943df8f361e8c28283df096e1e5a1efc1dd0f6e00dc5e4878286970184031804700ca011402481050e5207743db80370f060bbc39186c522522f4c3cb858712921e6c1c384c907d1041608287ba83af0f7c3de410586961e4c0ee87b703ae45fc08241d783ba1edc01b878305460ba46968786820b1ecc0ee87b7006e1e0c2dd810508ee1e6c269879712f6075a269c7a30a0e1ecc08284770f3612de041808723b511de0ee87b70f4600dc3c185bb1afa252c3bf879f08ca0fcc3c54105810a019403180610092011404380470c0a0414396434b83ba1edc01b89050f050776023804900c2018c0328045069644a433081dd08ee2bcc3cd4477808e0124030806300ca01141a5912908ee16743cb85850f5619843c4879f0792160426e834d201212da23bc047009201840318065008a0d2c89486610c5d0d2e0ee834b0f0e199434387a70f661e3c2d1879709a61eac25984770efe1e843cf84b90da91e861e48a2a8f1f0d2c3c386650c5f077434244d386961e1c33287a70c5e1eca23bc0370f06172425984d3166a1e6a1a5c7a70f6619fc01b878300ca018c0308049008a011c1a5879305c21e8425b84770f2e00d478a862f0e5111de01b8783031e332c13f434b86961e2c23b83230f1d1e9e01b87830b861eec32f87b90f121e6c3cf87a71d461e5a464c4dd24591ee60ee8d108f4f135425b4789897e12da36ac6730f35165e12b85968c5f077446a462b8b9223222cbc2ed13cd11de0ee8b608697165c01b8783069612cc26c84d5097e1dfc3cb84770f3d0d2e1a5862b0f0d165e1a587870cca165c25b462b8cca12da314c38f185e2f022cbc0370f0612fc26a84cb0f3e1e5c3cd90090a6f037c65089171992111419844b783ba1a1a1a5c34b03ba1a2c2c080370f060b3c1a581dd0d0e198462587a687bf14843d143bb859e43321a5d009069612fc3cf434b896600dc3c182cf19ea13541dd41dd806e1e0c15181dd0f260b24158877f0f160d2c25984bf09aa1e7c1ddc16b0f2d0d2e0ee879305621e2c15e878705921dfc1a5879f1586273c19d89c719920e3469a434b8f46020c043878883bb1eec1a587b3054600dc3c183bb0f0e0b0c155877f0f16077476c84b3097e1354265879f0f2e1e6c06f89d311ae00f41e089ec877700dc3c1834b0f6633d460287a7031e0a8c76c858118390d2e3dd834b0f0e0aac3c58665006e1e0c12b86c71b1239943d1434b8f4633d43dd85071a69077601b87830b2e162c3d38c3b0f55071e1288f76810301bc34240378f7602043db865f00c2018c0238065008a012401b87290b261a1477782c1058e354c3c3414589da33241dd8145025902063dd80810f3e1e8c04180870a0e148429b408183ba1e1c0e187a30a0e02041a58d3481031e8c2838081038e1ecc0308063008e01940228049181a2ed4894408183ba1e1c0308063008e01940228049006e1ca40e387b30b1e021404082a305a6076c0d1878a86971e5c0218cda83bb070c0ee8797038e1ecc0308063008e01940228049006e1ca42c786d50f160d2c25b86290f360f7c49584468c53071c3d9806100c6011c0328045009200dc394858f03ba1e5c314879f097a403a314c06100c6011c0328045009200dc39481c70f66163c36a878b096e07741a58083010e3e6c66384870a3e140c29b44b780c2018c0238065008a012401b8729038e1ecc2c781dd06961e5c13680830efe12dc3cd84d707d23e5c81444b7814235d21a5c0370102020c259902909ce137c3bf879b057e2e120eec4b7038e1ecc1a587a70b8a0184031804700ca011402480370e52163c0ee81730f660214043862f0bba15720eec1c70f660d2c3d385c500c2018c0238065008a012401b87290b1e0774151869c86970184031804700ca011402480370f721ca20e3c34b0f261b240308063008e01940228049006e1ca404186290f0e18ac0e387970b2a0fa4814837d18fe) (ReplayFast.packedGroup 6 0x75e37d90df1fdd04ee3ad80570eee04ec3a181dd0e960ad415281d70ebe05ac3b5875b02761d0c02b8777099623b43b985a511fd07761ef874702761d0c0eb875f0eb6015c3bb816b0ed607741f0875709960fa40ea876687d30f2469c85af0c3a15ec73388fc87c3075c3af813b0e860f7c3a381dd07c21d6a0eec0570eee077416383350ea50f8602b891b0eed0f7e09d87430eb6015c3bb82c11a221dea152c91b0ead04ee0eb875f0eb6015c3bb816b0ed600a4015813b0e8e132c1528757123a09c439f8f791ad10a96152813b0e8e05ac3b5875b00de015c3bb82870ee6184c2ce87671bc21d2c3c2877a854b01bc3ad80570eee132c09d874703ae1d7c0b5876b152a1cfc1a88de50e950a1e02b8b4f0eed04ee0b5876b03ae1d7c09d891d0e96015c3bb82710e7e0adc037893e84e316f41e484e5069904ee3ad82710ec6119c03780570eee1d5c267813b08e909c6282876283af1d6c02b8777007209c209dc16b0ed60df41c38b070ecd015e02b875302d61dac0eb87570b72381436287630e8e322c3ad8cdf0e7e0bc493d405783ae1d5c02b875f02d61dac016802b02761d2c33e82870e7e45443a3825f054a0a3214fc02b15f61d8a143c0290056056c15784c101f504ee143875b02d61dac0eb87570b72015c3af8029005612d409d874722a21cfc6668ac10e8504ee143875b03ae1d5c0b5876b005628b409d873e850f05ac3b581d70eae16e402b875f005200ac70883f10e861cfc2608ccc83af015c3af802b005e12f424b876280af05ac3b58029005e075c3b3829f19f21d5c1ef873f00ae1d0c2d083e1050e1d6a1f0c3e10ea60f7c39f80570e860b140b5876b053e33e43ab81d70ece1684016802909be25d424f405787c20f7c39f816b0ed60a7c67c8757005200ac8ff85bb06aa1d1c66a909100ae1d6a1f0c16b0ed60a7c4a7816b0ed60a7c67c875703ae1d9c014802f0e8616841f084b309be34343ad43e182d61dac14f8cf90eae075c3b385a107be1cfc4b78747057e2b721efc16b0ed60a7c67c875703ae1d9c74384e715761d2c3a383e10e860a9c1ef43e18b76424a1efc5a115b90a7e0eb87670ef6199c0b5876b053e1dcc36483730ea61d1c33a8762853f075c3b3877b0bd6199c5eb8762850f134468641d783ae0a1c16c875302d61dac743873f053e1d0c2d684490eae00a4015834b89ae3332143c77b0e960a1c0eb816b0ed616b41a586c30c2633542b8434b8e961d8c14387470cd61dcc369876e850f075c151802d00560b943a982870e9d075e3b1816b0ed632942d689b10e7e252c3ad806f096630343ab81d70a0a119c0b5876b19be11d43a3837d01c62c1c3b985a70e85075e606816b0ed632942598d3b22fe1dca0b5c34b0ebe075c0b583df0cf61d2c680873f07c2329c88087570e86135c2ca83e90d3216fc69d877287d305ac0eb834b0ebe0f84653875707be19ec3a591010e86340439f84d7005200ac16c83e887c305ac1ef867b0e961d9c1f087430b1211dc15182d315ba1d1a23bc16b0ec60d2c3af81d712921a6c3ad84e30a0a47ac3ab43e182d60f7c0eb834b0ebe19ec3a58d01005e318416e90ff0ee6252488b875708ae0f843ad43df82d6075c1a5875f07be11dc3b385870b121d5c87b874288ef0d2c3af816b03ae0f7c2c08cd50eb600a40158ca70d321a5c3ab82a30966139c2ca873f0e8629f46b4874687bf401c2a0876e82d71ddc0b5865f0ef505ae3bb803906961d7c0b583df0e7e12dc23b85430e9600b4015828d04ce1d3a2a1c2d7066a1bc223bc34b0ebe11dc3a182b505821d2c2a1874688ef0d2c3af81d70ede150401c84770e960aac3a380350dbe4674803447781be11dc62844b787be1cfc3bb834b0ebe1d4c25b82b1058e1d2c3a1843f0eae1dec317c59109aa3b6225bc77716461d9c8598687096e1a121efc77702d60f7c49f443d8a56190a1efc0f1056e0b0c16482cb0e961d1c3a98dcd0e8505ae3b9816b0e7e1364474416b86961d7c0b5874325060b0416382b50e8e1d4c2a1874a82d71dcc1ef87570b160d2c3af84e50d0a0a8c21e874b01be12ac0b58477811a287a21ec68511b60aac3a980350e8d0f7e5a7877283bb0b2c15a843c83af18bc0eb81dd08ee1d1c1ef877706961d7c557875b1d4e1cfc3bd84d9132518be0eb86d507be1ddc3ab84d51a75075e36a83df0eee00e4016802f03ae0f7c3bb81dd0ee61dec32f86d508ee1d1c39186e10eae18bc0c887290d720e441cd839d00be3fbc53d8df511ed1ae623b87470c5e06240c886e10eae077436f86d507be1ddc1a586b90ebd1ca623b87470c5e06240c886e10eae077436f86d507be1ddc1a5875f1c560e6c35cc40115721d6a317c6e10eae077423b87470c5e1ae2391c3df0eee1dcc3bd865f0daa17047da87568d7311dc3a383df0eee1dec32f86d504f60a8c35c46e187be1ddc3bd865f0daa3ed236fc2e11266170c0c7831b07111b560ee84770e8e0f7c3bb85810b1616442c985850ee61d5c3a18767031e0b84499862f9c5617dc36f41dd83ba1dea24fca810ee507761ef8777007200b401781dd093e1d4c23b874707be1ddc1a5875f0ece18bc15182c905621cfc682874a8c5f127c317875a8d730f7c34287768c5f0f7c8598776893f0f7c3bb865f08ee1d1c1a5875f0c5e2c8c24f876689b7))) (q (ReplayFast.packedGroup 6 0x43341058896890b31dc3fa9045104d077627081dc88ff200c234880488ef1bb443644638412057204cc1a300760acc0ec81db034a082404c44538a7a2de2063c363049100de01b88de805300a401b80c6843f00dc10f444d806e00a46bf44278052198a04cc029006e02621d6c0370759108e01b920c87ff00a401b845287c700dc0148a90848300a401b824082bb00a40ae43e1806e00a446e4309806e00a418443c7805233ca1d3c0290da10d8e01486cc853f00a401b86e280d300dc0148068850700dc36c4249806e1b5a0cacbeb108904e68c28cd10fd9045e447889910ca1f6c43a8467141e13445ca4101a31a261443f40eb922a360419e80ea810f207c3ef89d5102d02067c0883c80cb3bcc14c402f8d321a6c27185d2805704e4753802b010201947158035005604e475381010df604e4272803500563a9c0328e2b02020e6c043802f0b4a164c44e4101860601bc080868500de17ec49889568203176414f40a98d8e3eea032c2e304f602a402e81391d4e01bc015803505c619fc08081950f420e6c14383c106f61bec2138064820304e4753802b006a06240b78101053e0f2435d857e8203062409c8ea700de1394015803509520f248df40a982720d8c1718101143e0cdc054816500be092435983688153287c19b852b09ca3a9c01a82e306d60d9c36382490846017c05981170506129c1ff83a7213a0e4405443a796520652080c4e51d4e0b8c2548dd716da12ac1e29023001642744f583a708461024080827c86c7160409c8ea700de00ac34242a59c66017a14fc06f237d02a60549023022d077681184aa80cb019434241398056077409c4287815209f2116d04910fd077605b84eb1c9205ae4888e2a827719fc34389b9116504e633f88b12501015e0378057020b1fa44db887e80af01bc04786850fce1694438402b820a392401582b51032132c0378056820b00ac15a83031052197c498881c80af2ae46f385810b4a207c0eb8824805700d401587e70996015c171827d012e00d401587e700de1fac90a86fc80af00ac017c0350fee0c0c3f3806f1b4500ae01a84eb016e39241818e2b0fee0e6432f8dcb091d00a602b8777045a1d4c014810503ba00ac3a582b5056e1d0c01a873e805704ec0ee8139020a0a8c01480570eee1dec32f822d0ea605ac3b5802b0e7e0b2c3a18073187609343b38dd90ee500ae0ee813b027200a402b8777045a1d4c01c802b005e3a9c3af876308d2126a0eec105054600a4116875300ae1ddc0b5876b0e8e0b0415587430e9616f40d98e768273015c3bb8139097e1d7a09cc13b020a00a4116875300ae1ddc0b5876b09b21cfc753829f19c631da082c1050e86015c3bb877b0cbe1a1c26c829f0e7d041609c802900ae1ddc3bd865f0b3e1d9c68c83e08053015c3bb877b0cbe08b43a9813b02d61dac3ab8029050e1d1c03987430b52077402b87770eae05ac3b58029045a1d4c09d82870e8e01cc3a185a9020a1dcc3bd865f05460b2c15a873f0e96419c63486011cf60f1a143c2a5020a1dcc1168753050e1d0c12b816b0ed616dc02b877700720d8c0208a0b0e610d8e082877302d61dac02b87770eae0a9409c859d0ece08b43a982870e8600e405e8730854b04143b9822d0ea60a1c3a1816b0ed6015c3bb82ab1cf21d2a143c75700ae1ddc3bd865f0b520b040eec4d50d1104e602b877714961dea082c05708c61dda014c0570eee1dec32f8757050e00a2016c19116c61582014c77300521d5c3b3805701d21dda014c75700ae1ddc0b5876b005200bc2d58ce70ab60df426a802d0c2e04e4082844d07c5041609d816b0ed616ac2ad839719ce1c1c116875308ee18f432082a504ae0d8c02f8a7b032500b63ab81dd027605ac3b585ab0ab60e5c6738707045a1d4c03c8cc308ee04e40168747020a3c2a016c173045a1d4c09d8139005a1d0c0c6805f020b0584082447782d61dac2d5822d0ea6184c77a413982e606140c48743005a1d1a082c0af01ca04e2016c0570eee00b401485a90209077609d816b0ed616ac2ad848508fe077423b875683bb08b43a9813b00ae1ddc151870d0e8e0b04161874303ba1cfa23bc0570eee13544ae877a854b015c3bb84d502d61dac2d590df031a1d1c3a182c10549118e3ab84d50b4634ea1f0c13b0ebe05ac3b585af1d450a7e02b877702d61dac25f829e845b015c3bb8039045a1d2c158802b08c61d3a1efc2b1136d0a7e3af84d504e21d5a116c0570eee0a7c3af816b0ed608b426a84d90eae338c39f422d845a1d0c014802b07be333439f43df80ae1ddc14f875f045a1d0c163816b0ed6338c1ef429f80ae1ddc01c84bf053d0f7e4df8756854b015c4df8776845b05ac3b582a50b6208b439f82db06a2312c3af874700ae24043bb422d854a015c3bb82c9045a131c09d80570eee26a426d8746845b015c3bb82c902d61dac3af822d059e1d1c332893e854b015c3bb8767054a1d5c2ce866102d61dac1ef8d95168a1d1a1efc0570eee0a943ab859d0cc20f7c55b873e87bf015c3bb80df078f26343af42a580ae1ddc330816b0ed606cc2de82a507be0f1c1f0873f05b627f458c43e18ebe015c3bb82c915bd0f7e0b5876b0b7a234a152c16b123a1daa0eec16b0ed616dc02b8777017a1d2c1558747031e2d9205ec5b703660e0c05e8e8d0c2d) (q (ReplayFast.packedGroup 6 0x1c1c86f805f01721ca4246812b09ee280459584a501290e261a2858100de193436684dd0966220424b88f283f314cc0f78efd0b0201bc0c78c1103f108d67a9851c83f314cc0f78efd068a1f64413858100de01040fc8f3110a208d44408d9d107908d677e858100fa01bc5838397031e0f7408190df0712272c103800b082a289a0fcc1ef0a6616041a28efd20ea0b84428818f107a209c19182a30c9231b411a877103f10f7603780b9071107be1f690dd0a660fb4398806f022219ac2c0864d0c921ff43e081ef02b62d7c25984e909be1ffc4018c7d0a720f7424a41ef87da14cc398806f022219ac3e087fd100a141c0f7880309821d2a0f7c66b00de1604406811109be252c3a787ff073a353446481ee8e9f19ac40285070f823a4c3fe474b80de04443e0815b18fa14d2398c06f022219ac2c0864d05de25345f08775129612cc34087ff101a1f042c688090e621fe43a1c74310051cc617792308d030444177877500822fc426390a522110fb6299866b0b0201bc1f684b309d2137c27687310e8e381434047478c9a247c8a588030f821fe43a1cc7d11e51cc603783ed09da13a4299866b068a1d0c34087470fca1cc43f9474780de13b426f84e90966160432686490e8e41f435a895501861d2c2d3924a8e9712cc037864916ea2bec42b47478e8e169c83188568e8f2d543eb474380de137c274866b0b021b0c3a187dd0ffe165440490d70c2614fc8fb839713451d0e27684df09d21604071907d0e861efc3f487eb08ca1f7a3a1c72f0e7e16543e48b7508ca205a39fc7d3110e1194410472f90ae165443d45639082169c42741e180de156c2ae83970312327c59581e10ea90fb62c0869d0a6619ac2b18eb30d02265417582e50e5e1cc43f2881707da2102398c5a708ae1f8c3df87eb02b6135c48c472f8fae213c412872d950e0002394c06f185e25b2340c7dd0ffe169c40645638b021b32299c581068a01bc456853311421a0439485630fee165459a88648ac7160434e88a10d0201bc5af88ab0b1a21941ce8487185e07be28e839d086610ac0f785628e530d144568533114201bc27484df09da21944418ff10fb616542c687f7115642845dc88288d0301bc78c88990b06161c2c48fd510ca1fdc27486768a670d14456806f0a663c6444c868109d221942d085990fee3dbc7ea46819e3216045cd8c2516be3f52299c345115a160434085330dfb01bc1a288ad10221bf45f081110e51084e10989808e53214c1a288ad24c620a483f8a37107d1c8e2488a528dfb01bc08884e909be220c35c88ab120a294a35cd17f0d86184c41591f708724992299c6811022160403787f70d7213a426f886521ae169c29f88ab072e14cc03784e909da1f6c26f83d300f61bf40de8d210d86268a37ec199110606e45ec88288d7316045af86b8832701648fe820f0711005e67391f70af205bc0c98f7f041e47f40f8801709551bb6492806f0a2218c405a80af0af206e43a646b98fee01bc45585a70ce62192340c58100de038c45584c70fee169c43284e90d99131e0c78b9b05d2398c583434580de192433f865f0cc23be444c84c710ca1ae42c086810b52168c2c887f7115622840c786d719ce20a428880730172214c1f28281008220fc1818323068a08d40fc81990e691ae632f86b90fb61bb441484c710ca135415b868a8d73197c37688290cc2226433f8ef900de02dc37e82a3056a1ae413f46fd8cbe131c37ccb2510c91bb632f84c710ca135433088990cfe3be403782d510a61be405b90410dd91be642984d516b51bb64f087f68dc702dc16884e10e191b8630983ab23ed1b5e2e18e4e85ab19fc77c865f0cc2226403782cd18d2100c16a86d70cfe3be432f8661113201bc1668c6908060b541cf848d0a0641045e587db1ac649fc8c5440388063b9a16ac06f0cbe198444c867f1df202dc1cf83351b36063c7ca8561165e0b547f546d780de0b34634851102ea410467e8e530dae38ac246870708563d9c0df46d78dae01ba36cc05900b601bc2458fef09ed1b5e1cf8e2b21de017a36ac33b0df1198e597848c8aab02e479544c7898e197c330889900de0e7433f8ef90cc61b342c085550b921b4405b8281165e123a368c7db09b21a0a366cb3500dd198e32f84c70cc22264037839d0cfe3be425984dd09d649fc3318c0f07761fdc34185a51156123405c85108d73063c3fb46638cbe01bc26e927f110613ac263850309022cbc331865f20fe1cba331c67f1df233f460746438fee36f441444c78cbe01bc330889911c6228433f8ef90c021fdc2c9839d0cc6017435c81890802220c32180b70fb6131c34146438cbe19fc77c806f0cc22264300839d11c622843fb85930c86122a35cc65f00de198444c839d0ac1198e32f8661113201bc1ce85610cbe01bc330889911c6228433f8ef90c021fdc2c9839d0322017c6178643896613ac3414601831e17242b143c18782326a2bdc9cb0c2e2b9c00545718b461ffa26dc65f111d13463e984c710f512de704895c894f1b1c19a86c0893f1a946ae849b8bd2179c12444979102148444643c7873a147c45684dd1d4635342548c2f091612ac2e4851d078210cc7bf85610312203c6b7883d11f2037c242424198e622342f0862300fa1ccc5d7845710c63bac1e382410fea21445a1880f05c2) (ReplayFast.packedGroup 6 0x1bc26f840b033606de49286b1008a27940db8b16828f005c03784df028e448407792591e31051e03784df028e17345af4147802e01bc26f814704f20eac70683598ef21e7c01b864b0c9229443b9427980de137c25683f50bde12a20a3c06f01eb137c92c401780de137c2f68e5f008609e407a8d210b7e26544a5828f0f561ecc01d84d706b2005c28d80c3199a1eea00bc06f0b7e252c1ac8397073e137c4ca8e5f0af6272c0738bb70dfe3cfc2558bbb0aea051c04a86ed002d0d6603785bf19aa137c4ca8e5f167211ea13cc06f028a31fc16f835881eb01bc26f85ed1cbe00dc07a82d91a8609e414787ab0f6602ec1be8fb708ae0a2a13cc06f05b2252c26f840b0f4e1c3405c80e702ce100c1cf8487086615840c48279017e326c1e58e6b001636041128fd081eb17b42b385030f7201bc26f87b705164634427886105a61e9c386815b0076135c061809701e91ede2b385030f6e1eac3d98e930f77214c33587fc8f6f01fc2f685670a061ee403784df05a626544b88d430d66384c1d587b68f7301bc26f8e5f0f7e1f943f98e930fc5159e03784df0bda397c01b86490ace0b4c4b88d430d66384c1d587b90fe61fc456487ee8f7301bc26f856712e21acc70983ab00fe0b4c2f689951a862dfc68b80710f6e4634427886102b60b1401d84d711b11ede3db88651082204c65147b7806e192c3248b810ad2212a3d9c7db0cd61f023d5c8650cd61ffa2b3c06f09be17b472f828b051e00dc03f80010ed6159c5c088648f47056c79345ed8f4617b44328fd5006e3bdc3d545ed9e3201bc3d18fd509be1e9c06f8971132a1e1c1aa892b0bd91eae03f8a3e8f0f199c78c80370c921dcc35a8d8103321e1a3d1c06f09be3c643d380c3132a16cc0d0926b0ef2010c0a287a30cce1f4442d8849069700ec1a547a7895624544aa84ad029a2b623d1c06f09be1f6c432885320fe00ec26b82c51f9913ee27d88528f3f207c33388288f3742bc40d4797903a36ac283881b1d26137c7ac88148f2719343ed88a110ca220c93f8b728e9719ac283874b0ff91e3e326878b91422194441927f14391e2605f8c448f0f224c3c2c18b173d1e0e038869516391dfe2178d6507e91dee5bf8b71012e338428d475f8c9a19ac3e0875f10051de63fb86670fd91dbe32580370edd1dde33387d08ee7224433388a08ee3202c3938eea8edf01fc6de476b8cd62c6c82d476789da0bac4934763898212623afcc7d0ec11d6e29088588eaf19247d7475394ae209227dc45709f51d3e2958b088e8b125c50e47439ea6147421985608e6301ec30c8a408e5301746e446d98076068c159803703b11b365a8883c8c7b01c424445ed8cce216c42487ed0fa2166e2f6806e8ac73f5403786670fa21fb442481dd1d0617b442d41dd8cce207c0ee87d08a6701bc26f916b09da13a452d8722882b223c3358804871301ec03b915886bf01bc088864d0cd62a3c3e087ff0ff22f8426b84df0e850a3e3fb866b0fb90a2e455866b101909663f6866f0fb9081e402866f110907e63e68e9310ad07c61ae887e83df09e424641eb89c201120f1c5630fc5032e0658bbe839f11943ec419f816e3c3203ec07d0b36305a03ec7f30b12227201bc58100de14cc33380371e6e3c6403e881f02e20ba44a58cb122d61f44333819e82e3199c03e881f1e6e3c643f6817105d61f440e7889513e2163c4488e8303bb067c8b541cf9e323cdc0b8807d0b020736333881f0cce01bc17587d1033e21e43618cd4833f119444241718b0201bc34e84e913de45fc4f8407d9e6e3c642c0806f132a13a403e89ef19ca27c203ec66700de16044ca84e910b60fc4020907d05a6439444a858d11222ecc0f540378a6616040f78efd006e393c29981ef1dfa00dc2c0834508161fd403e88630b4e1654454889f00de1c1c86f805f0172067c1cb817119ce062473a857b22b2185c03d91f703c607c431e825906be33f20b8c06f072e1c1c86f805f017215648338f53091213dc2bd80771cea081c0dc8170833f01bc38390df00be02e4394855f0ab612340c48b2f12ce13dc2bd8e7503370f3c64d407d868a07bc2998efd0b0201bc0cd80b9131e144403e419b868a07bc03785330b021b3427587d909ba125c259839d006e12342ad81138a060d1477e8b2f19fa2a2c42840378a6607bc77e858100de07e4067803701a313ac36640cf816e423201bc34503de218c2998efd00de07e42c087f50b4e1654454889f0e0e437c0e68189006e156c1cb8fef019e078435981dc819f447c853874508c100de03781f90b020d140f788630fea169c45485331dfa165444f90df039a1c1c02f80430ab222944468411081e20f40378efd1ac6220405b848d0262209c01b83230db2214201bcefd00de02dc3278649006e0a8c0e7811301860a3a01bc64f0c920a24145819b033e033c0688036839b1fd40378efd016e209c327864904fe20f415182e310a20c8c1838289039a1de20fcc34503de209c2998efd0b0201bc3ec81f90fea0e2443185a70b2a22a444f870721be017c05c83ed04fe3cac17d43ed9dfa01bc38390df00be02e40c483ed072e156420a848909ee272c5958461144e1e6430b922a882b01bc0c483ed072e156438390df00be02e45b1812b05f602540f089cb15e22cac23087990c2e093c32043ed80de)))) (q (q (ReplayFast.packedGroup 6 0x17041b086fb1df22cd47f784b30fb2125c089902081ef0d1400b88270fb23cdc77c88ad00de19344318d91113e1c1c2d583ed07ba3caa023c345002e20f41a280171152011c1938323064a0d1400b888d081e0a7c36e8f371df2209c07e811301ee218a089c345002e22342908f371df222b403785c1073a263c59a8511096613ac05c87d90226123207ec345002e01bc41386d70fea220437180fd03bb170475140fd802e0d143ec8863188200ec048c15b058a333404880fc808f0d1400b888d115a0c1c02340f7802e3cdc1a2888d0c9a19242908b37097a227c3708494808f0d1400b87330c9e0c0417f811f0242080c100844c802f01bc00b917509d23c647ac8017008e172c2dc806f22ea3c648b4800102120b4c07b8111a02636643948ba6821304247ea40f781ee005c02385cb0b7201bc8ba8f1922d213a434d86b502222a4c5d3827b1c6e36040ee9042822301bc00b9175008e172c03f85b90ee63c6427480370c961924394848709120e3c038818704f6083451940f7802e011c2e5806f22ea3f542dc8f1922d213a43a7800101ee04263cf90430cce20ba07bc9710f4e1b543598bcd1b01011e00b806f22ea3c648b484e90d2e2654023927306b20eac35984a8808f01bc00b91751e3213a434e82eb132a07746324017806e01bc00b80470f563c6407b81270f66135c084866b02220a2c03f8b1b147d04462df87468213011c03780f7024e1ecc00b88831e3210543c985ad1a46119413c40f7808e042414787ab006e03dc145807f0ed62e0442940f78212011c78c87ab082a005c03792590d8616fc276869907f20bd42fb80f7022219ac40190af1011044608480471e3216fc037925909da1b0c34c82f507f217dc07b80170f2503de30986c31d822b9c64c80f68213011c78c8ab30f5601bc08887b309ae171c20a80170e963c6437e8792808f00dc02390dd21ca0fcc2554047802e00dc0f0804710ae220c8b5887d23c601fc8af887e808f078416980470966005c084917f0d8641f42df84ab0ee61e3c0a8c667215e2212084c017006e01fc11f927f0212065429081f10fd638bc4444109802e08fc93f804700de13b403f8151006e0424883835c84b714843e7423f808e01bc276807f02a200dc12d823f0fb61f548af918c84b71fdc3f9915f0fe108fe03f804700de13b40a884b321fa08fc45088ab111e49c4084c01700de011c27681e10e220b4c2058e05131605d412d85ad0ae638ac084904e847f00dc03f804700de13b40a884b321fa0d74333803b03c20b4c02384b3006e08fc44a85ad1a460f9c42781730f4508fe03f8037147e01fc77b85e1170216b45244151896600dc1a2806f0e321f243ad88650fca217c5ba88610a0e178429a83a5047e054483941e180de011c27684b30c9a0a240f088170f921d6c47941e18512078470280470966005c1af8e510f3e16b487e882086bf0a240f082e500de011c27680370c9a0d7c23d8d910ee612741f9c07f1faa3bdc51f435f9c0a01bc02384ed002e00dc32583710b5a01fc3c988e106bb22748af889a851307847028017103645ac3f483710b5a1dbc43d41e180de011c2768001002e31940f082890f9a2a1c40d428983c2005c037804709da12cc6328289103a394472d87c283c3005c000806f008e13b463281e506ba00dc325916101c616b40f0807f07e6459a144c017000201bc2768c6503ca0d74000832300de13b461b84b30c9e19343248a870f9e14846988289092a16b453941e5902e1f245438840808f000400b806f0c9a3d64023835f03ca0d7492c916709320fd4831449990362114441804d0fd10fd67ac806f008e0d7c00b81e506ba49648b3872300fe0fd42b38bb11f650fd600b806f008e0d7c7ac81e506ba49648b3807f006e16b40f083f38bba28fa1aed16b095612f46328667190646d20f2c06f06be19dc86e8b9b00fe459c3b984ab1dee37b2023c01700de0b4c4ca89710d861ac402383f303ca32ac3c38792808f0b4c4b886b50536030c361807f132a3d6400b806f0086128c1fa85ad0f260d743e488570eb62104023885886bb0d7442287e9170221fa1aec64d097a0d74700856686bb0d7455343f5806e3f543bc8ef720a1096e388835519ca0b4c205806f1ec23b94241807106f62a641e681bb200639ac005825b02820d9a1afc4ed197203ba0a3c763093212f43e4401780de137c0a383f506be005c3d987ab0a1202ec1be828f00760a2c01b84d71271142614787b300763c64145806f09be00dc2d6908f1e7e0eac26b8c8c84f320a433587f8802f0d7c1fa8147002e01bc26f8f5900fe000413c87570a12159c3a981a30fee45dc3f24567806e47d2284cc37006e19247be873522be1d9213cc01707ea0d7c03784df1eb230dc000814704f2193c32489250d621acc58b89070332030c1468c370f8620944d7881489f7142428d44ad8dea0a7a255c8650cce216a23dc7770fb509e60378279028e0d7c1fa801709be3d643bc8fd50ac621943ed859b10a509e600b83f504f20eac1ac835f87ea051c00b806f09be00dc325864906be43745cd82790ee60eac03f856886bf051c03784df1e322f843d583f50f660a2c00b84d7082a0d7c27d43f580de137c1fa811119723c621fac01700de03bc78c806f024e01bc00b80ef07ea3cf4335871e87eb) (q (ReplayFast.packedGroup 6 0x49ac5b8888f11160df489941f381aa20148b480f103c2140c0f9821b10ee08965b884fb16fd086e06a880505d209240f98887103a1c8436290e5108e0eb444541f381aa201417482490b76252c43b888f013a22147b7888b0b321c842f586c504aa211a06ac6c3013a03c41368225110e0d5440e85bb03e621dc445821b108e0bbc5d0804117e60352112c1f310ee078404e88850e421b0c44585830d8a223c42385130a2a17ac0ad822505ba0f8c12442258576056c43b867901e220745088a3d06520cac260866f02fe03ec1db8018841b06644c141f383c2140c26f8b7116fe223c1be809703e6221c11f809d110a19bc2f58a5e83e7498c68f881d05460bbc716884683c308342dd8887044a21a40f090f510b207cc120420d844a21a40f090f510b207cc44591650f9e1a64177823483e7089443481e122ca1f3c4a68c61111e211c4c4881c83c307cc40281e10d92083444741e1911e02740f9820703c1092633f885916ea2f420f9c1f30d860924445425582b60f8a124c09d110a223c333893483e70894434916910b20ba40f98b99110e0906447809d110a222c2f5807f1bd908fe361888a844b089444742359d26211a112c09d110a19b4693420d95a20c4c42341e1813a221456d888a813b02740f086c5108d078604e867f0d86083440281e110b217148448235007e08945ba839d23b108f6895855b0812281c2ff4235841a20140f088592112171404e86c30682258c174818f22d21ec40cd83fd0abd0786106880521ba0274361888b046a221c1068805044a1d9c3e784d702b61fac01d82c51b5e140c11e868f0d22345c11f881d03c223643c4423f858a00ec121858d210d08f61068805044a1d9c3e787eb00760274361888b046a221c2c68237103a068c85a4237a24e0f9a11ac20d100a08943b387cf09ae0f6c020809d0d86222c22b83410b5a36fc3f5803b0d62178a112c09d0d86222c447838d00de24d2087c125031e0a440cd8041021e0f9210dccb3111d083604e888f0d8632cc445420180a2139c72f8043028a111a0cdc18f0b8e0ba40fd81ff044a36fc13b8a6d1f9d02760cd8847041a16fc4478833060e02741008876813b066c423820d111e20cc183821b0f9e056c2df869905462d7c25988890cfe1c84543881d2202478c3f5880504c21e044348b7513ea1da467782370a4e027411e80690492126c2898af48437066c423820d111e16fc5af89b509da494c402420d8436223c419819b108e1f3c1068a87103908360cd8847111e222c44485e100fe44043f58243041a189c4968804843701fc445819b108e42fc6819254841b0d2444742038eda1faa100ccd512fd066e0cd8887040221641a08889040630e44458bb1111d080e444820110b22fc43f5819b110e165410181a30cf6201470283710f09066e100819a840b2224445807f0b4e457a101c20110b22fc43f588870b2a19ec0d182a7111215044198965173e15b4190860500fe0ed436085bf10ee287c29591968403248c6818ca70b8a1f3c43b8e05100a21a41c68a2483c336ac43b419b97e216b44a3892f1c4a0bc43e7881d100a066c66a887717e6435a0cdcbf10b5a251c4978e2505460bc4402881d04be1f3c434860d18b2240c0b98940822701ec03b852e81ef0fec2ae4037915a31cc27e4017868a005c01b88a480cf0acc5c84047939a123201bc037008e005c1a2806f1e6e019c303889f01ee12cc3398ef081ef0d1400b8047107a22b463985e11df201bc07b87d916a21aac42883031c9103de1a28017008e019c41e88ad18e6223430585e1006e125c399864d1a82109c18686aa80cf011c1a28017115a178477c8037092e1ccc037888d18e620f4207840d16a21aac4288303061e0c3472482410fb230840338426806f0d1400b8047022607843118037081601bc32586491df2080442880f70abe156c895818921621234038819b19362cb444f4201808e0d1400b88ad0bc231cc36640f7822601bc1cf837d008e0d1400b8ef901ee218c22b80371c5601d472487f50fb2310467441e1802e3cdc1a2801701ee011c0f0888d081e103400b8ef9068a227c2d887f50a92218c248806f040608046b18d8b073e155c11a4201868a005c43184570e6600dc03784730fb23104100420388ae12441a280170e6600dc0378473096613843ec820180760ef4377838a83c30d1400b804701ee218c5d888ac81ef005c205806f09ba044c1ce83c116ce122c77c807103121d0a023c017068a01bc45480f7008e077408940fd9a162cec49485b50c2a3c1a023c345002e218c07b804710a222a4205806f1df23cdc07e889f0dbe1fd40f0805b00ba0e7c3818d6302e606243ec86d9104e0b344c5878901ce326c1e581670d8e31ac00541e1802e3cdc77c8345008e21440378201068a005c02388511df201bc7158e490fb222a479b80fd0dbe1fd444f886301ee209c36c81731e5602e4288805f0ac209544868397043601c41028c4f095236e45ac40fd802e3cdc77c8345115a01bc38385ab00ea38ac86f8e4900be02e47958cfd07d903de1a28017008e2144454806f110203f40898ef903c2227c38385ab00ea38ac86f8e4900be373c07b4201859a31a420141e1868a005c43188810c9a3bc43a24113802e3cda07ec0171e6e0d1400b8881008e2144454806f0c9a) (ReplayFast.packedGroup 6 0x814364854f173212741b88c8f030e27bc0c582650cf6068c0008267173e1814360832100ce096c3e64205840605c47ac8e0509d216040b581f10bc201fc31281571fc9080e63e800104060034380420398fa05c428f86c500020984093816b1566248c0c38203027634840c58ec71ca2310c2a081a317220c84360860509261cbc2b5420398fa0004185866b02d62f9c0f84171822a1b0c0b841fd873a2e2a0fdc307000107860c785bb126e36fc2af84c707fa043a0e6cb1d1efd069e2d981cd22fd04560b88115032a147c0f08187034e3944000833f0d3207ec3608839031607342bc82f5045e33dc52341fb9ca206540c386130eda062a0e6c0e3039a0dca0d3c11520fa000400c81fb0d2e078464a9179050a061c0ca84e90966055c2928523034e347442b8325007602420fdc11520fa01bc5f28f4683c300040b88c611ca204540ca83230d320a8c17981a782ae34cc3e6418b82ae21ea0c3c1570fd105c60b88195003200040bfc50716a105de8b58bd682e307c42f0816b90fa055e2908018822b0064290850702ae16fc8b58d26812304540484157832a000400c85070a4207c45a885eb1906171c2c087e90316417209dc13b1cb9055683082d91a46315c0da829905361884118413b866e0ce400585b31d82342424e914d06a625f2030c2570b6e01842bb413786724092098d051147e1f9208cc84f05622092082c0ab20460462018c0b505da1082014c4bf0cfe308445888bd096600a40188c1f1b1600ac05b848b073a21e471a80f3807a0b9c69785168063206c155810500621fa4332813a806300c4079411b910621e443f820b10ed045636e829e8063206c08d887b022a00f41c783990262017c09b8489006202aa09bc39902621ca402f4131816a1224281813111062fd4568831305da211208dc2ab020a21e42c289c8822b0aac33285cf0b7a21fc46a887a81e7206c12f82ab020a21e42458097023600f42438c2f022a35ec204842b00be03cc2c2887b078600c4576411b8cca2a0c3f441158b0203cc40d41058cca2cd42e485c1020900a633f88b1184222f425980290236307c08a81370b822cd209bc7e90f1a21e208ac87f00521fa408a8845058e19fc45e88b11842046c7948c1e823712cc6c58d83124e02dc6cb8f4b1746122c09b81870732017a08ac67f1162308445e84b3022a307c72480b702d5045608a887900521e343f441158cfe308416b887f00521fa445884b3124e33fc60f4029917a00a42e488790b9e21fc43b820b110500a6014867f1162308445e84b3022a0272014c67f184222f445884b3016a45c4014409d807a0b6c04e800b035e035402f8399081210ac24341158cfe308445e803d05b622c4259903301b63a6408d811910f62cd40b180b710f221148cc8c1e81f7036c346409d807a0b6c04e805f01120e3c06a81ab1ffa27b206ac1fb041e07f204ec39908b21022014c2db17e9006644780291116027444285eb01f600643f5807f01aa29fc42340d58052222c04e88850bd6069c06a88051eb200a400c87eb0cfe08145ba40d58052222406a888a805300643f58029100a045442382b900522014447801902aa1faa08ac029100a00643f581150f9e0afc4478155813a221460c8832822b11ac04e8885218621640938869070e0e347d388768053223c04e888502aa221c0148e050b96216408a87cf024e21a400085e50eb904560148e050b9621640aa8887003203c408a8877036a195c6c8881c822b00a470285cb10b20274442888f0cce03ec0d0886911122854626402982aa221c04e8885111e199c36180fb00321fac390884702ae172c42c800102e220744b882d3096605fc3e7802910ee137c55540298cf20ed401d815b058a14f408a8ccd07620e041108177005105fe42380010032055c2e58043111e0274442866709462aaa0b8c00102aa221c00c820282af223c36189b520fa266a0aac09d110a2a7c44740fb80321fac04e8885184e16244458887111e05c407d8373100903ee04e8019184e222c3f588850b4221643618589110e3e143e78de919f207441c685fd10d1035604e88850032361c3f5402380fe39c200cc019071a078200cc0190f9e08e42e6888b013a22142c082f30492223c2f58a3f00321f3c11c85cd00fd006606a90f510b2083444380191732090200cc09d110a083444380d521ea216400c82dd18c2252443b807f1b59006604e8207100a221406a90f510b2083444385870a7a135c07881e10a06070c390881d0436222c22b822510ee006420f8b0d06fa353c154825f004609d40ab854b043d00660ad8457103a0aa42c3853d09ae03c4618817f083e149c29c823b02aa03ec294801884370834443881d0cf60aa404e888501aa43d442c84d701e207842e6894d111e335442385130a2a21dc508815b147a0ca4195854d0a4e006407d420d81aa253c1aa8847103a1cb444741f380fe1ed206ac0f101aa20141749169008207cc1068f6f0b76300c5d98a09044e45ea106c1f301aa2014174824903c2140c04e8885110e14f42c3888f0cce083438e8173179e1232106c88701aa2014078916900820ba412481f3043621dc1da8679013a22142c382350b9a48d4038820d153108d644380d5100a0ba4124821b10ee0274442853d111601fc863421b813a221444381e10a06))) (q (ReplayFast.packedGroup 6 0x53402940078032001c0d28015105200bc93f888308d2043484187610fb5043608680151052054c3628f3c805f0694017800709c62cd40d2800709c6005408681550392409c3ed81f1102105560d28007194e1b143fb80151052043445081a3005e2ac4151867b0e6900560d2802f000e006402887db02aa07cc5588e1505a620445df801483e7001c0d2802f21da001c0d280510fb6220c260802f03e505560178007034a01443ed80190d8637a48f190c102a907ce691913c834b00bc00381f30fb6069427184e924fe220c1c688751b4220a46918aad10a5069644c810d114200bc00383db00322d7c34e807f040e0ba416e88111e3220a412f820d08de11c40d284691105069644c88ab1dee1cdc248867b0b06261c0d28435074e0ee2106c67b1535081e086802f0d2e1b145af904283e700bc00384ef1f0a435434e82eb1e090436003820d22a207cc361802f21aa3c14086806f040d0436003820d22a207cc361810d1e0908360f986c3005e001c00c87db041a3a0c441820f09d2265453a420f800e07cc361820d1d06220c362907f04a63192106c1f30fb6001c408820d03e20f243618e1316de09bc35b9181007d0836106838d0032220c3ed8a75000e2e840f986c3005e2b0470a84051e0908363ed8883098249fc0f986c51aed07ce0178007191633e41c6887524fe220c0f987db1b4220a483e8a25102107ce67b800682ab20441c6924682a7006401780070d2e138c2779148805f001c2dc85d10b9622843fb88ab005e45b441440938a7a36f2017c0070b72172c2e885c501261b1416c9061005e045e65b83350d8a0552050c16f037d024e00385b91142214c2e887f70b9622ac2e288a71dee3d6a003c01910ca054c003927f110611a425e8093014221940038883097a0064234927f02a6045c7b581859a461b0c3098ec115ce291c0acc3cd1345045e0a986c30d320a8c34b80a10fee00044538865000e220c25e927f1052099c08b82f109da214c43a832314c6228430989c0822f001c63240a18032001c441846924fe054c36185cd21421a6441482f31061024e2d98f6a800f054c049861b143e1864005815903ce1b0c35e8001014217342df8f3b1a02039c4838955000d0286000815302b2079c45088530d86028400c409382a605640f388a110a61b0c00c80010126028666a90c10d2e1a64037838d10ea12cc27387db01421fdc0c28a0f08e9028615184790142204416985511051024e0a981590d8616fc04986bf03e60cfc680820d071a045a106c9490526241a049c1530b9a16fc0ac800110a61b0c3608a1f041a22643fb8fa51a020b4c4aa89491a7a024a106c1530b9a05640f38f3c83e7054c2e6815903ce228436a905283cf1b0c2d9861322fe272c2bc890b218a079c523418d8d86184c4ba86c109423b020acc1530d86056445085b312ea272c7608613205e1284360415982a61b0c63f856502b2137c66a844324b224ac3bf822482b3054c3618c7f0fb600641c6887508ce05641b885fd102105661c681530d8631fc08b4153915621940a9818d02b106de6b3836a82a721940a988530d8a049c178806f071a21d426481b71142389457541b78032054c429812710ea119c43284c90d8a159463f878a82a721940a988a1003206dc93f88831fe211a411441b782a62284453854100fe2194455858d068230b40db81850402190a0dbc07f11563bdc312415391560d040a98d7d036e1fdc0218899094620446c388a682a722ac43281530fee06140acc89903e6229a0a9c865185a22ac1c68875099214ec0ac801902a611442d38737114e01fc1ff418d915606143fb88650fb60634429907f041a06dc8c8420d858a219426b88ab114236bc6d58503071a1dec441418d8fb622ac0c287f710ca0064362820d102238140c682e51eb222840008dab110625241c288a700de21d441484671e99083636288650fb6135c0c287f71156169c616826d041a22846d5888303e233547238c1a841b006400a81b7830a1fdc43288ab0b4e30b40c685ad036e220c86b84bd0a7e0df41068ce90fb508362d681b7030a063486b853f072e0e2443287f71156169c09383f110a61d5412192230ab906de2d6818509be423c79f83ab079e06dc3fb88651156169c3ed84d7167906362d681850fee219470280e310a622ac616818d0ece1f6c01d84d7046e31942f186b119a9063607188ab0b5a3814429886500320e3474987db221e375444141858b8e063488687db030a21d400c90dd19be20420c6c019030a21d42338865099249fc7b5888300320614432838d0b8e1ae46ea88aa830b00640c2888308d249fc43285c704721f6c26b8f6b030a171c11c820c830b21942e382390fb6135c559907f1296335426f82e90d8630b429c92410a3e140c4838b71091235bc87085c704720e7c1cb8ab30aba06140c6805f015e083c66a8b7f0d86140c920420f90ca1f6c26b801924fe220c2348f6b041b220c55985c70d72294c455420790ea0e347698d031d0a450c526853f0d622c42086c8e3073a1dd45df84e9236200fc08690b1091d07c600c8015871a005443a418780260f3474d417180be38ac09a827c82d705c40f8818700de1b940b5417182e2061c5f28001040e0dc45a18c7c840f061c102cbe5040701bc693418782d605c428f820305ca) (q (ReplayFast.packedGroup 6 0x1a6425984e70ffe0a8c3e0847506fa2a3c55987dd034600ec2ca8b970abd026e00e850f0cd22b2a00ec1551ce62acc02580a508d6310c3628ca708e6445c0cb801908ce143c3348b83003a000418587950f3a18fc2fa847d0f86028c04d917308ea0ebc20d8308832f02142878ea1014a021400c846708d627e20aac1c902aa065c025801908ce19a40f0881f22762ea444941e18032119c287820b018240420e4c197010a0064448820b1139065e0aa80a5010a012c3618b7b1706065c5c381c908d62534006907b0cf6021a0e4c0a50d8602140aa850f00322dec0258b83032e2e1c2338473041a196433d91211541065e00c84670cd219720aac0a50032119c2878807041620343618b8723d21ffa052c085009600640b58ec702aa03c40cb81e10c46046c0e4850f15a6082c39280a483c3065c0aa80190a1e03040f0820510f2211486191eb10ad08160f081550182065c025808502d60064102821f215e143c8f58890843f087c42e90c31095087e00c8467043e430c424872b1029087e00c846710b61cac40b420590123e1456641e182aa030404280190a1e31d411b88091f0a073685787fe832f055428781971006073406085bf0d42433a0e6c1971006055428790cf034b05ac2878ed31969065e0aa808502d6143c0cb81a5039a37f4874884a839b021423980c10b7e1a84929884a834b065c0aa804b010a3b1c0b58019215e143c0d280c11f0a16fc3508ad31081069607880191bfa029438a8ed30e31029625a84670a1e19a423c850f0146029418b8df6832f0554042816b003220240cb87fd215e1ffc7c280c121aa20243ee858f04861dc20cbced315990556025816b032e05540cb8cdf0031065e04287d300963b1c33481970a821f520cbc01908ce1f0c55187c0810b087c2d6819701c6073423980851d960064233850f0cd22a34287866922a61a920cbc085032e11cc362860d039a00642398ecb08ce143c334847506fa439c9174197832e0734042816b0096143c0d2893c832f0734042816b0096143c10f8ab303c244bc569819683c3038c0f04085810a087a092ccf909c60f2425486b71755021604285bb0892021455985bb039a01040f38dbf0096424400c847300023a247c1924d158a04944bc4085843e16b4042418d87a20f3c77d81830d81003e309818d06720cdc35f8ec10f32003c45a4085840a1b140008473039a012c702847d1c4a230c3098ec90109088e369884c840b073401f822303ce0812111c5b919f2138c1e486c3045507360e69141039a454473941cd839a11cc11a80c10d86184c2d9818d24be088c36091470226291a11ac6230a1e19a411a86a11f3908d628786690469073635a81cc846f0c4c11b42358b5a349a0e6c50f0cd211cc67b81cd08d6183469341cd809633dc92f81cd040b143c3348f9c839b184c2d989d71e3a288a025c04b0d6608d2025c04b039a0b7c2398e25040908d602581cd05be08d430e86d5163108d60e682df009619a40008235066a08ec712917f001a387c114423b846a0cd428786690d863e7211ac50f0cd21b043618e4c839b012c0e6806b046208d410786c50d8108d6239804b039a086c73942318c3a187c0058e671d01086e8e38a1f18920b4c1aa89551b02104c755420f8daa07ee1e88a2109610736025850f0cd211cc0e688cb1f39073616c892b09e616e4532404b839a083c02586c3043607ec23984f3022e143c3348f40839b083c025869303f6086c00c847304621ec46fb830304fa09ac6228695039908c6107821b03f611cc27981171ce5012e02582d3041e0a8c10d81fb08e613cc08b850f0cd200044a98e888097086c0fd8473041e13cc08b850f0cd21a642e2804a83f7083c16f84ef046208dc18181fb10820cd4362836b020e1ba2118c20f09de12cc10d816b08e608d47748231151108de6fb8018846b2c0c00c41178d8a315c08b423185be285c060420f803237dc10d892b041e08c4117c01903f608ba118c92b060605ac00c84670a1e19a41188aa9046a337c18987c700a2210211ac235099a2ab423c883b0ff908d611a84b514ee025c32887ff00a21f0211ac7cd00a2215a118d18d155a213a107cf1704361b0c4b8816b003211cc8508c9322f23b2c1078e88845f213c10588488453143c8ea884e844f039c0df84b100260f5210dc21b043f143c3348d268437086c23582008437006404c821b0b8a303469182d324721f1a10dc0990436087c55982211095087e10d80190cd2087c44e86d31135087e23980990436087c1108d2312560e14000847d044e2ec478f87e5057e17d2113c80d24a20afc3f94221a206213a04cc0990031087e92287c88437478c6908e72841f143c6fc8d0f0a69083640b91eb103d081e3348b8883e71fe4569881483e3209456d881e8393082c40341a595a644ba0cbc7c102ab200c6d087f8813307ec6fb401f88e62f943628f5909e631fc17286990c4625bc1c28e2508e6006403784b3003e188c03f80190b8a1604239806f0c461a945098deb1eba1f5442f80990fe104962828323024a05548ab8dc30fc905561a0847300de4052092c3410c461414239804102aa04940cd87c11686001a0aac323055e34cc003415391221fbc8ad889c829b137c36484430efe1a5a086ca99209d00be17785bb1766065a00ac445053a) (ReplayFast.packedGroup 6 0x5cc2ee8d6f1df23a64562818d01da22b44088b0104e903b60768b011102073c44640ed8d0e3c3a072c5af131e011c2888b3509d20e74583818109d63a8c081816103e20f0c05780e51cea02547628ac5018603b40a486131626063472e819911760a320f8c0470b5e0e742af898f23ee39f43198bf682c3185c6c640478b5e0e742af804702c205bc4ee416182c2011c2d78ea3166a13a4275839d198a263c28880b9091a2cbc13e820705f505862d7898f008e14441ce81f102c2184c8de8cc523ee317400580b9078639d20b0c5af131e011c2888b3509d613a41ce855f031206e450282fd162634a4005833102c218c431a82630cc60db2023c0470b5e0e742af81892362263c85890e1091a44b48d28070808f16bc59a84eb073a46c44c78cc52162438402341f380521a1a0f8c5af1b8e0e748d885af0abe263c0d981b9013e2cd4275803f11de02e40388ead00bd079e14b89fc83a73cc40678e08831b12cc0028827103a053427584dd0f86206c4d487f91052197c2838bd70e0a349c2ee86010fbd053640b814d104a001441381d3169d0536002814d09ee205c40e84b3104e20a432f850703ce1b1c0f888210c2606348fb8d2683e312cc41480052336209a0f3c005096e209a0a6c4b309c205320e9c005104e197c414414d9036205c0028827029a1f7c2d48c5b105105360028827102e03a440f80cf0ff219944808b4f131a205441285910d8e208409fc61300c104962838ac6800b20a4092881d103e08ac1058005104904ee0a68224824b08ac0929175102d049640e822b0276208409285bf0d8633543cd4125824a1f7c09d882110522074283822b027e1f0c412879704f238a209dc13b0c46074c09d822b0c461b1403f81250fbe322c40b85a710523d7451f413b904a20a400e88190c2604ea0e9c829024a04fc412803f0fbe1f0c00e8819045216b40fe88170076135c22b85e30c0a295a09dc0051052007440c85b3024a04fc071874d0f521c1c64e8b13193214fc0c98b8d013e3bec67385dd1052007440c8125027e1d3426f80e303a61b2409d41d38ff2499c4144125827e1f0c0928e51103613040e98825129a20a440a815b03e214d20e9c82903a6087c40f41d3803a20640e984c70ff2188c0e98905103a3d7440a850715e904960e98125120a20740f38815104a20a400e8f5d0a0e087c40c8af5103e137c14887f883a7074c41481f18a0e00620e9c1d303e607c4414822b204e49ac114c81f043e20920f8c13f0f8608dc0e9c1f1045604fc17781d317b639440a3881a83e308ac09f87c303e20bbc4a68bdb104a205c0e98e5119b9074e11584df03a507c6414822b045205ac32681f3204e49ac0f841f383e620a2114c815105208ac09f87c30452135c40b9169222508a609f82290f8508de40d84c11ca208a6545881483a70bbc5a3413f845604fc3fc8229024e205209fc1d304561d9c40e881f027e03bc2e58825041620a209fc22b0ece207c05b813f03a61a442c084ed0b9a347c41288210a7a122c1be87ad105108a641486751039074e11584ed04521a7209fc22b09da323c4d68697102a1fe409f88170b96340c412881f11ce20a209fc829045613b48b287df191e205434b81d3104204fc2df88250ea2208a09fc1d307b608ac276869722ca04fc2e94235876a0d5a0e9c22b09da26b43fc8c8f102a1a5c2d981d30b5a239c40f422b90320074414422985d61fe41788815105220741898279126108862e68238843f082c40e420d915a20a44cf87da840f184c5898e4b037a044c72e4205802e13f20f0c2a318960726800920a834b2ffc0054197859633aa0aac15510da007445041559096065c3e988871142141c0aa41979096221c3b388090cea22820aac8a1003a21b40aa84b309ae21746518b3482ab056c44e801d10da14d429d8e9302d632ec42e84df1669043e26c895c814b0bb460040a3908a2104857884a813342bc00c4087992e487a042cd9111210046008902280971b9c62187dc803f16b431b401d8096007404380a3003e03043eb808509c63d646384085810e012c00f8825010a227433d80a3003a026481387f32146068c03f8b9f1145026600f8087040e006200fc0990146021c00e80850096143c03f8ec910be226c5ab8893204e1fc400f8b810441007e04280a3003a012c813809908d6007a04cc0a3010e0074042804b0032138c4b18f590132212c40a87e3041619ec2c781a3109242242e2803f04560eac03f856e8147043c052804b02d6028a087c10f014a19a400e80870a1e0bac6a48f40821f02940258085003a021c0b58155000211cc0cb810f24020694774885c834b1d646d38840832f369c11440a5832e00747ac80a509de38142c086690032012c04280870002119c03f81a512760d720d2c81710ba3d3442f4197814a012c043816b02aa143c23981a5077d029600e8f591c0a0064025808702d6055423984f30b8a02946f88a3a82ab0064233887f104a03046da87d6814b082c43c4087803a1b0c0438b8702d6172c7028f850096028e00084731b49021e00e800121ca0214025801908ce19a40518b7b001a021c1338b8f11221fbc4ea885c814716fc00e837124b21b0c87290e707f1026e3b687c6803b0214025801908ce143c33480a502aa00743fc880901361b0c92c85bf170e))))) (q (q (q (ReplayFast.packedGroup 6 0xa1441c828705121b0c09d80870f8e03bc3fe4289801a00642e986af06290a1e41c9259231a42e462a8127109909de26f81a30cf6000407882b3150e032413c803b04ee21347ac914f101509e626f800104ce21047ac82ad017509de13b81a304f2181c30780690dd6356a13cc1a30cf62e7a13bc00104ce0cb45c8413d8346070c000867b050a21f442b872f027a200c07787cd05662a1c26b803b1f82113c0648eb704ed032613380c9051909de03486eb0346356a09ec5410346070c33d800104ce0a14153873b17222e7438d8b31016242e409e8127076601a43e686eb0076356a13ac845032a212c3e38e41108109ce00e800684df1cfc43d413b98fe04ea135cbd70031024e049889481cb445c003838d003a039207bc0f721ae0e240de425f8be61752126c1e3108221348af884e840b1efc23287e8815f02bc51341fd8a6214d422b913e839b00345eb41b18fa232143ea41518a0a210a0a4c4330d3d040e0e6880281e745ac3b98151095503b6326820481cb210c7ee8870818f000441e40bd88221034063401981da20140818885111e00640a480f2803320cc0fe881d111e02f4081888501da201400c888d01ca211c54387cf016e06c44ae41fd83fa223a079c0f3110d090626e8d44847f13ac6a24237a046277a0d8c019111a12cc26a8d4510b103ce05e8019111a03948598237047e21a425984d509b2097c2c988590f9e03cc3f5418195861b5406f852b095d040e00c888d036221a426580e5108e040c158881d02920602081c1b10032040c4464239878a002a0fec019111a21a405e8d1083630064446888f017a09344478019111a03b407480bd100a0064446885901f6043c3e740ed81ca03b442341618cca1e92072c019111a08e4443888f017a03940b0895c81cb08e444381fd0032223c05e888d143e187c07291831a721fac73f885881cb08e444381fd143e187c00c888f01ca2014446888510660c2c3c8823f0fd606c412041fd803207f20b0c019111a132c0b08868847308e444742658cca2d3a131c665045508e607288050032223405e88330616344443482390a062b4212fc019111a13540148d5110b108e600c888d046e08fc26a80290b0a21646a8888481cb0064446888f017a08e4072895c8473052411c888e84b701bc77740e58032223426a84d901c908e611f8887003208e444642558f5e287a11cc2390b16222a11cc019111a221c2c285930472221211dc2cd053108ce01c8a350b0a0a8c4d98b9e83fb223c05e81fc82c3006444684d500522cec42c4149803222340a4806b005208ca0a4c255029206cc3f58019111a223c32f86851a2208ec4344149803222340a4888b0c26129c589888f110a3b6c05e8019111a26e434381610fd505260a48255817a223a0a4c019111a234412a90b30292221212ac859003222342d184db0d09094e1be8a5e849b26e43f54249815601c417e42338466223a120c019111a167c2c2859d0fd6221c5de8858847f0064446865f017a1a1211dc019111a16a42c9859f10b2221c045888484731b7c3f5423780322234119c0bd12b9087e166833106ce0dfc0a0900283cf254431e418194ba221a05ec0bd003222340f387eb05960b1c15a881d030222142cf82330fd6006444688850b3e211c3e7865f016e419c78d816f139e081e0148eee8303006444681e70fd60b2c3e780bd0546197c0c08303043e081c434421f8cbe368a0c0c0bd003222340f387eb056a2074163884705961f3c151865f030209f413d896702fa025c0c4840310d20a1c1ca83d9186a037c3e28ac31b8a110425841e7803202f4446865f043e21a40f38885046e207415882b70472211c3e78859031e006444684cb11fe2d3c2c08b65111508de05e81e7110a087c1c6818f1f2a0c0c00c888d0cbe1aa20f3c0bd0546006444682370b0216742c28859110e08e440e8c0303ce365211cc019111a0ac415b8847006a1f3a11bc019111a087c119cab910d1087e00c80bd111a087c42c8237103a0adc3e780cf046508de10f88590032223432f8237169e222a11bc0bd0032223410f88590dae08ce0748884843f02f400c82a3111a03ec3e784d905920adc423881d0776221410f888b046e221c2c28232846f01cc126423380323b64446421f8032223405e80fb0f9e0adc40e83bb09b2188c2fd8edc81f700d427580f3202502f600c888d100a0af416082ab05861fac3e7821f00322074423888d017a02742c085c91dba14dc014409d89d600c404e816301f502f600c881d108e223432f88590466221c0748b4f017908ce00c888d0c5e2162115c4d513a102f644580bd110908a62d1898c843f21a46898832840f00644468927096613ac77785a910b107f644681f1805225720e7c0290d11060600c888d099613644348e490f9d058600c888d09aa216400c888d0052136421f87ce8293022c4344103a16621a2076c0ed003222344198305057a19941a0868717de1a1485984b309aa1f3c434885904c20064446866504e6025c6a288850dee1614138888681db0064446890110ed039642c802b0f9d022e04585af06422cd4275839d008e2c1c4c784e909663a8c2ee8ef90d7a08cc8c18d8d031a0ce40768c0a811716bc4c780e521c216bc59a84eb073a011c583898f23620394858808b012e13a42598ea30abe) (q (ReplayFast.packedGroup 6 0x1f41268c8901eb12f409d40eb8e2e225203ec0550032008c0038bdf02d6141c0fe4055809a01f436185b31bd2335402a90a103090156003807d0b661b0c66a85f31bd2006428380231f160004002825f03ca1d7c35c80550d59028e38b87d080fb013400380011bd21b0c05184b309be13b403e8c61000a3b1c0f280eb01de0ed408a407d804601f411a80871375028e00380190a0e008c7c592591ae6026e00686ac80fb008c0518c950469008e000807d05d6008c86880070136007413b402380fa03d40888273004601f417580f509de1a742c090d51dd903d604d838d01e9040665681d110ce31ec50e40f5813601f406080f5221e09cc7ff40f58136008c2c080f5000e007477640f58b8e026c00c806f069e001a04dc07d094613b465c804280fb000404d81c301ea01f400c80071dee05fc11040f5a1ca026a03ec09b05d201f402085c7213a066a079c4d710ad03ae4258a870fa5026e03e8023020203d4075826f004601f4003810101ea03ac00280190a0e069c04d80ee81d7001c08091e3001a008c03e80190a0e03d407981a705a60434075816f1c4e29b2080c07d004604040a7818b0261040600380190046007403e90a31dda04240808861215e05dc43f4101800e141c03e8023020205dc0fc82748203001c03e8491020242bc09dc4c10f91042600380190286000203ec07d02120b4c3ba804c821301f48ba813a80fb01f4011884b0002001c3b9800d1c3d01f600c827300fa013427489950b96001c77b8507045e1aaa03ec07d05d245a44b18bc90f9612cc0e88c7b222101f603e87e30fce37a40118001021205a203ec005034619ec000802303623d947bd8de900fa01fc71e41b1986e00045c980048277001c09d801d2215069e037801d20da000204dc0050002458c10284650135050e00281e5215e03ba098c84b10ba227485d87d28203141c0b590af03fa2182026c06f02020002011c023000e0074098804d10ae219c0b580e303621f3443f84d711e90136098804d0b76010c0d382d30286086c03584df129212a435a8e9e834f04c402685bb008606c4003801d034e128c89241a7809a16ec00c85ad0362001c2b1816903c50136003801d0002443c0d3804d05d2252c84041a7a21e0b4c4a5821a809b443c0d88c370276252c02681a683c7088c42741a7826221040d881e3109e001c03f915f10990136003800500020c1c54387bf009a27620b4c0070a0e248209dc007003a00047bd900a826345442dc81311d06069c5584131a2a2001c00e80230002219c42287cd17420a8c1698a850009008e000802300de0406003838d003a41b2011c01901c6008c324867d000a339400385071f39038e0b48a788047038c25984c1097a2e6c3e387d50f7e1f240d8808b231a008c3e840e380321244071810106aa0b4c672871117422e8c03f809702621f1c8c682930f7d04c603f813110921fb444a8b8110b504c64f8807f02ae0a4487d815b026204ec3f989f310c104c62ef81308523213442785df062a001a080c0e3003211a4248800505221194080429181c6055c24891b50362001400c846902ae12444798f91040a1f1c011918c81c7006423481570922131c071804700fe0a4400288f3040a1f1c8c6829397021f22148c5ad20fa1ad433889548363069c8bf40238c46008a080c001000a099c00c8b9b1ede040429981b0834f001c16981a6830b16cc0c2410d97461e0c62240eb922a03ac0864115803211a43618007022a125211ac019000208d4404828f9a56001a11ac235100600047c48006846b00642908679046a14843e484c102b625dc003428d860a32fa051c0a300310a268bc84df0176146c06182430922053c077800501ea03943f9918d06962182143c0f5054645e410084470ba632c2072c28701ea111c07242878086051400080f5214601fc00383070262178458f42438ffa021c003417781ea090c427918d02b6218409d87f302ee0d1c190895501860d2a121c2d30086050c0a780f52146090c00c800701ca2524359807f109a088c70985410c9225ca121c2430086050c3df87e50032286400342438086050c0a780f504f21f2403f82431c0505de0bb800084f3090c000876902ef0c1c003414f81ea010c44e8177029e09e4404414f8fde212c0008305057232fc7c6814f0fa509e60bb885d0fde212c07a804302860b4c3e98417058a056c26b803b149d05de07a889d0fde212c0008fa902aa174c121800108aa355c404910f0fa503d60bb800701ea007413b800082ef001c00e800102ee09de0378aab108505de00380430002137c09e8dd102ee212c3f787d3058a1b0c5428971000905de286813d09220b4c0778004827b001c7c58f191262006209dd18d058a1fca077c0ef027a04ec26f801902ee3d645a382ef0fe21fcc003828f0da505de09d8019000e0884003850702ed088600c884d109e021c3f185e10ffa437418a4177800e00040bb8b51000e0a1477b902715a62c6a0bbc7f120de1fca09dc4df0002006414286c324b22d7c003813b0b9a1f8c3bc8968827b03bc00087e9027a25348728221000e21144019079150a1f3209ec87d000221fc09e8845000e333c837413d90fe1fa443e8019156621e42ef8177000d03be00381a30cf6000409e80ef01e20acc54382770b2a09e2077c4df0386) (ReplayFast.packedGroup 6 0xdc423b8623222e0d04000886f089e012c0028fdb0cf60acc6de861103b2076c8158209065e0572025c009001e1b245cc837105ca262c0628174803f01bc438801900a221ba007c0650096011c1ed8009000224140078005000e007440087e7054e01f448985ad0146007a007c0090d8a012c16c8e25000e003c032806f2465003e02585b300ca011c1ed8009093a2d048a582f1001e13ca04dc1b706dd024e5a180878a0e0062032c00700ca35cc0e6801880cb0024362804707b6012c00485ad20ae335449284b3125e00145f890d700ca006429f839701ee177482c800680cb200c63e847f2261012e025806480a31b4c003404b84e6012c028804707b60024235911680cb09cc025880100de00040328007071a0c2c04d406584e6012c028886d000e20040238009068200042358ab308fa1f2c3f38bb10b2a00ec15f8871089e34840028fdb0cf602c406481db03b205e40ae405190da011c1ed81008097006400385070096011c00481270002021c0498051215e0192049c0091a4642840da40878096011c1ed80050046012c00c800702d60024093804707b611a40a340659686200a028c0190a0e011c43d8dd51139012e26f8491008e0f6c00486c5024e24ac66a80bb000a08943bf80ef0a064964404889b000e10dc44e4047808e012c139885480970024362804b000a418400482d914ca24ac2dc84e3022d012e03280090d8a011c02885d10b72172c043804b1eb2387400384b3003a05ac4ff404b808e019402885d100121b1403e8285009613bc4cc40878012138c5a3804700ca014400486c509c625bc2e882a300fb01f4003405180121b14854894500a101f600e907680a30744028406580121b140238ed30b8a329c00481d11a460014028c0071d9600740b5805080ab002416c829b1bf62ba2028cbf910cd011e023805109d2002400086c51eb22d1c5e389230546015440187e9010e21e202ac4e900121b1434b85811916248c5e38f59125600142a7807f02a6015404987f280ab13a4004854f1eb21b145e389231916054c02a82590fda1fc42ef825309d200243628bc71eb2248c3f6892b000a153c0938c8b02a619ec03f86970b0230bc2458269128501562748009125600142a78f590d8a2f1c4918c8b02a62dec03f86970b0236f2028c0470012215c26f892b0d8a0014028897501de2172028c009008e215c26f885f1eb2006443080070f561b4a023c009008e0144274892a80a3011c003805100120b6424e88610032348c2d6902c80a3002409380f5092249f4004804705b2006419a8c90809b082c00c40478012049c02384e90012153c000800722ea00647ac8108808f001433e80f50f92033457d8018804703bc43d400980a2008c02a880d008e200c004804d00322d3486a87ff08ae2ad44008d7d01d62022026c04d008e002402a802300322ddc03e80650116001c7c585072062375440181031089019600080230012001403287fd0fc6212415380879832001a032c0550046011c0048b77000a43e406580550046011c000800916ee001400c83051b6e0964032407d80fa01540118047000200245bb880910963ea422a87ee80fb008c00480190aca001c38f866b02d2021a026c07d000d011e023804c80fb007403e88428147316492b40478146011c2488009000a03942b280ee81cb039400c8007020700041828ad681cb008c404802301ca011c01187ff00aa203489180070f82286400c40e580aa2034004800521f2032e3ee800700120014000832300463e2c54e407d80120014000832300aa008c00e8871100210643f34047808e040a032d0d9000d011e011806f008e17447518f18808f01bc00480550046011c4a582f501963c62023c0230b8a3c62004c273008e008c000807d00120194400884310da0c1474383551f1d019602380e500d608c47098907041e1b041e883cf01ce02fc389870900ca1a4485b40e5801201f402a8023000220244258155060a03943e9815b057604547c640e5808e01541f8810d0222174a004c07d00aa2274438804700aa01ac709890707a2039c00483a11bb901f602a80230002006403e9039000e0a2c498407d81ca045403e8842822b011c011801900aa137c72f80071dee3c645eb407d80fa115c023856507b6039408887cb071a07b2088c2dd01be139c46b8cc706ca1a6a072c07d07b615940238023050e015412180e501820a2443841038032001c01190d880fb01f40118565020604f2086c04707e205141fb8abe8207015402384df0046397c100803f177e0a2203ec565008e0154438885509c644143f3858f00aa3bb2023c0510046011c1398800808f008c0238e1100fa01443ff80eb8046200c63e847f166d01f6023835500462024028c001051e0062023c05500460004023807d01460064003805110121fbc0aa82b918322242028c0070a0e00044a9800700463c6433580510205028e011824280fb008c121802300fa1f0402a880d04f21f7203ec07d0046011c0008261003208d4051846922ea1fbc3f682590cf22a6a051c023008e0154000823522ea028c075828d000101f602a80230002200c3e688450fd20a3443f404780aa008c000801900fa011c086407d8002006402a802300fa16b4086c0070213141c61140f381ea03cc3e6407d80aa008c1f8800700fe))) (q (ReplayFast.packedGroup 6 0xaec40682b90d8e0cd4065826f13d63fd4005829b0fba05044ad42bd8576203415c86c7066a054c065854304461a1c151829b0f5e446a15dc3350c46054c06582bf0576090c77782bd0d090afe06580290196188c0a98eef034a16042d280db054648c43ee42bb85761ffc06583350c46054c1f4880901b63bbc46a82bd84460a8c37842bb8196054c5a741a581962574408410b8196001408982a30d8e042c58081b704ae04dc0d2410b866a0ae4085829a85730cd436380cb0c320abc21e843b088a00a40a98eef0d0e160432282570aee03542c98808855f186425342ad943e039c78941d38b62074a154c5af03ad061e30e818682bf0b440af42a780260f3c595409b813603d214fc07b1215074e72781d2853b1b4407a42999b3603d2001c4e100050a5e8fd80cc85271ce406342919d9e03d2147c06b14c1028e05180e2851b170c31641978b52065a0c3c07b030d0a2e2e7877c8513305405e40d78b92035a143d1d3018d09e65b580f484ef3bfc07a403189d600c213ac5bd106d09ce2de8e6c84df1b1c62842698c2a12ea131c61518b9097e2e4890e84b3406c07a42538c262c4a08cc11901ed093626880bc84932ccc06642459e7203d2121d1a3019508d68f380e48463484c088422fa31e03d2112d01d018d088e80f80ca84433fe4077421b9ebe02ea107cff7019908367f980c68413381c084420592ae03d2100cc33017506be6318116832b22fc06640db918a032a06aceb5022d013e30b8382800b31e40e182a3014e0af416186650f8e0014425804f109e02145a78840810b00f42de80d4809f070c63c80a7057a001442580098c260e0a002c0a7057a00141318840800b029c15e82c30f8e199463c81c3087e00a481a8c790386029c15e82c30f8e10fc33282a3032a06bc00280c301b629bc01485650072021485640058012029c63c81c3057a0b0c3e382a300f200f4567843f0052199452e8eef000a2122004c19518f2070c0d7804f18f2070c05382bd058600243e34195814e0af416187c70546070c63c8665053a08048dc843f0052159401c80c301b629bc042c45d032a2114678808509d6210a100c43f005242b2042c03d0b9e0214203807907562bbc56740d58366314c06a8b491785029e0f68019014e07f60a98f4683f33aec1ce84eb185e14420f6c81101ea0af442941e99f9213e2023d023008d0006000824883cb000410641e380020f1a0e1c001117506de0008484836b00046b641b18002125a040c0010101069e00091dc8343000478a419f800237d20cdc0010e79062e0009186830b0004514417f80023f7a0bcc00105ed05de0008fe282df00047f5416b800222e20b4c0011e6d05760008f2c82af00047a1415580023d5a0a9c0011df1053e0008ee0828f00047784145800239a20a1c0010be104f60008c1e82770004620413180023082093c00109e1046e00082fa822f00043fa411580021cca088c00110a1043600084f482130004452410380020be2080c001104d03de00088a881eb000445640ef8002218a075c00109ed0396000888081c7000445840cd800221ca065c001101d031600087d8818300042eb40bd8002227a05dc001112d02c600088b6814f141c408409b9fe2026a051c0011bea10fc7e4409b961e220a00ec01d1cf502660148ed8812b161476c40858b9e46da03fc0011c12209c908885080fb01bc8f74037800200644408469092e00da032c001115a00e400c851f143e00a457f888280ab00046fa895c80a30004365404b9e721a1a023c0a7012900be309857c8047186c005401f80021ccc41e88a50246047c05e401d833e2fec475400f800209144284005800221442c987e3000203fc3fe84eb108621440028d1110a5002603c86d505b60a6a003c4eb1669001615e8853192e3e2c33286a88003011c1ed800f003a001c0718041009600240178023000e003c02891ff000a00bc025804707b6007c03f8019000227c477b8a3f10fe228c44a8fd5195d01463628008805f003c00380090b5a3812011c711004600bc4a74023801e007400380e30096007c00482e50e223c6c03886c513160cd48e38b1d0282026a003c0190046012c43d8047003e227491b8006809700240078a970039008e025801f008e008c00385950012003c00e82e50d8a252443f8fc110f9012e04c80468047008c0238009001e007400c8f59215e3472011c01d0012003c172802300960064362846912921fa2025c0230012003c00e804b003e0024007801d05ca006436284691292046a011c0f10aca0024007801d05ca011c1ed80230d8a38140778949000a1fa40ba833503d248a402a404b8b8e1a02011c04702ae2cda00fc0190012003c172917f003a011c1ed83430d922e6448f8371034206d4002802308d2007c04287d08047002400e804707b6003c1a181a1123e1b245cc81b5000a0b948bf8022803f001c004801d008e0f6c00783430342247c3648b99036a0b948bf8b3f096605ac7c980070cce002400e804707b6003c1a181a1123e1b245cc81b5000a0b948bf800108a603ba00ec009001e0b9402383db003e012c364917f000e2aec00e816b03a23e1a025c01f0182011c003801d0096219c53480188097007c2358008803f09cc004800f05ca007c8bf87cb008e1b245cc87e7007621b41ed891f0b02) (q (ReplayFast.packedGroup 6 0x1b7c0df8175171e0402048c019022203d42838091038e06c407640918032056405d819301ea077c0a980470122031a023cd63072e011a048c4910a0e04442ee80c5039604ac07882850dae045c02e80ef151600ec292852302b60c94048415b82b61a8a095c111018a2a1c080404789c2358c6c5842f0a3a3d4c0958189008d046e13e8281031e046a0efc01901ea141c0ef41e1957e3e646644193832603d20c2c0cd00de06120efc1c70221064e08880cd0032141403781c6813f056405d85dd03de07042d58ce704a6184c2ad91f7013e10e40f0409f832619040ef809e840b0df451841ef82b202ec2ee826d001e07040dcd20f0b56339c12986130ab6062472581bd23ee06e48a2864103c30fac66141d58f2a0312070c0e1019903c6078811100fe0b1436b8116839703c475d813a805b00b408880f50032193c28381c792a6031a0e0c1c701e9017626e839d1a9a46bc617840100ba1472016c65502b202ec2ee802d0382031c0408261019603d40e389ab0032072c2a180e515f6030c4c541cb85ae033426480e301de2b0c4e785c10552427438741c1805a196c0ac80bb0bba031c040826105ae032c63489270dc612cc27580f51e1603940d880ef038e16ac50e80bc83772964038402d805a02020b5c45f15a900b6016818b019500b60b580f5038e056405d85dd04da0b3428c802d18d206ea0b5c0f5038e193c0ac80bb0316032c0b58303063238ac18d81c11b4603320e0c39f03de1c0a0ddc5dd13560b34363800f02ea1ebc0df80a10e061ec20c5c261018d05ae07a81c702b202ec1668cfd04f606240b587af13163dfc0c59017066a0daa0c5c4030df60e546158d1702de039c25281c082d703d436381c682b315240c541458966331c071414386623ac205fc0cb02d6050c1c18116815b17f40624079801a226400680790b0a228203cc661040d00ce2a184a7059a1b1c12a400f834a003c0fd8c03051e1ac40e581fb180601ac2ee8d390066094c2d581b91cba06ec86f8cc3148100ce69c81fb00d600cc03c823b028901e60fd8ac30342300c03581bb0016039c4c584b10ae607840e38298806707ec561806b00f201ec1e887130afe15dc2588295017e104c1bc844b175a017c6348144801f06940ac8c0303aa00cc056807900f618746c680290bba06e4007865f1806074611b8eee801f300c44188ab0fee219426189bf04520b1c16a800e837318740e891f6806706940ac81d5180600cc056c00d02d2081401381ce806717740d281b90c3e002c01985af245e0e441cd855d031202b2019c1a502b206e430f800b11f606842ee8c030066075411b868283c308dc0f0868a846f477c3f985a910c106e60d28159180607540dc8d3f0aee002c2c088fb03421a0a0dcc1b900162b9c0dd8ddb0b5e0a841688b2083731774601803303aa23ec0d081b91e2246a48a941b98b5e48bc58883c3073615740dc80ad832202b2019c61304a647dc2d58ae70372156c86f800b06ee3c4401983eb131629020eac5dd01ea062c0e3861304a647dc2d58ae70372156c86f837703a20f4c00586fb015b017c0568e7483a3111421c8e5d03a105662ee81a5066a1b5419d86b50d7a0cf40ea80f50316071c9078d8d02b1075636a833d0d7a1ad419d8335064217740d281d5241e36340ac8237047a21f42f08882847b08f42f08ba5109a35ac3f8423da3be214c3fb8865058e291211bc5dd241e00a411b884e82b347dc2d5815883ab177477b800d113209a41c1888310ca1fdc01384c303a908de3f989e310c107ee36a861d00d607ea111c1b504b5085609187cc83a3483c2d590df0e61072e0c5800d02d208144ac41c78212178407b41a5814e00c40658005034a1ffc0e3903b014e06943ff81c70062032c00281f3014e06943ff81c70062032c00283c901961a1c259834d0445071e037808b1e31069606584d50062001409ec1530d0d048e01c81ca814f032c4048123100e161478c86850062029a091c8090246054c0658031000a204452585910d0e42cc3ff822303f22002091c0db019600c4085c00502a61a12018c0cb02a60ae4085880d169e1ffc09184b3044604f42658801034a036c66b803d00620e742e4823c8063032c0a982b9021620345a787ff0246088c09e84cb1002069406d8cd7006200f440488d5054618e4259803910161c9c8328ac90756074461e8c3f046e017c0d481c683a3042c0658153057220345a787ff0246088c09e84cb1002069406d9018834b09c404581b519ad048e15c810b0196054c4068b4f0ffe23a44048eef0486069458081b704e2022c0e8880118fa200c3fc80191016048c3fd413f9e9e002a091c505019604fc2a28547042a048c27f42158a0a032c38583a70de62c3c2288374827f099c823410b82a6032c09f810b100e085434386851372088c09e85850fba09c44044215821604fc36382b901960a8c58081b704ae00f42e789e913ee2be457b821506d1042e09f85c10572054c065810b05761a1c58081b704c6095c30d824a8577032c09e84cb1d462002131c5c10d8e0ae415181b704ae31bc4f48be315ee0c7a085c13f0b821b1c065861311da022c131880310022bdc047810b0d8104fe36382b902a6032c3ff84d504561a1c404813f036d0ae615d880d02a6032c15e80291dde1a1c2c0810b0546) (ReplayFast.packedGroup 6 0x6a4082409f8b0a317a025c0190096027c44c404b91a2012c06bc019013f05a40e6404b809e05a4455861305221a142ce88651386012a046c6130d8e1072027c0d7009e0514400886b10ea21c464388430f1a027c3f3829711a221540cf80e3011a014a0a2c04f028a02c455c4145809e051440082490306014c0eb80db06a2038c76e4183828a21ac02788d110e10516027814511323b7c6118292828b013c0c181b3000a05140f441b39a22013c1178276830720447de880c828b014c13980da823f06d4342404f809e035e07a80cd0a1e032c0b480d681d3005c352404f823e013c43580e910a9013e08f8169030600140298145100e216c06d804f045622420a2c183000a014c08f821701b6013c8e68fc911fd013e0a280410366013c1998e8c842f03a43ff40618c261b1c0304183823e3f24107411f8306001410b880701b60b0c2e782570fa2047c36381370045085e0c1800500a60a8c0d280db0586173c12b8273042e1b1c19a8d891436334c4fb8a5d0fa5085e0cf828b01c5060e0b4821b10d6083c10b81828437132c1074217833e1764071411f84ae0bb408f421382d21a2206bc01701ad083e0b48686828b095c2db8a0a802b12cc0cf814511ae037c16b8015198104768e6807c81670b8c0b280b30239082e2368eee83ff08dc12d41ef80de079e7e4868683c708dc34241df827605520edc19f0d0d025e1988b18811b037c4788097011a08e20ebc7cb058620020e5c13b1ddd071e1c78e430919070e43884cf10c103567fa80d4838302f4034c54100d106b65bc80c6833b0b3c0c78413139e3c8a0cdc2cf1c2d064e3f3899110d906362c987e6830b067c6718fc8830742f4436417b936e1fba0b6c16d109e20544258ddf0fc505b60b688d510420f7c3f7416d9eaa2092042c08500ad058e42588d5109d00064e68e430001057609d8686810b0b6c042415b846e3b5c6aa84c30cca1ffa0acc0b10d0905564b0868b0ae220320a1c581034e393c11b407185362954073800b1436079c0388483094a257a09fc14f033504ae05c920f0b622c1c1cf839700be01c40d6821282533b54254412182a6037600b80c7160a03d2008c5cf04be07e402f81650021025e0b180dc80a7014c00b8096812703d40658093018d047e01e85cf15f2085c0ff411581ea03bc07b81b1028e115c535405380a60aac0d2401189ca00f408a80dd023a002c00881332475037606e811589ca302207cc61f2305035e57180c6812f014c0d282ab01ea054c1354053838606dc08087f91602025c029882504ae170c00c86c7026e008c2ee8829020219945eb40238d8e095c6768bfd0045027e26a8c0480a7014c110810104ca1fe204bc21b00a608840748100802327ec008405382022c040db81c30546025c12b85cf0b2e1b1c09b89e9138a2f8c029831f19d9025e00c8101036e479441480970996027c40c409782022c0441481c3012e05940b191e5036e00f43fc82a3180a086c12f85c901ae017c0bd858b1042490c09f40978032040407c91e5036e20a404b809f813e082c10d4097803220a4283809702021fe4332820f08ce233207cc101036e0a8c5fa8bdd09ca030c091823481e3163c2c5811681b709b416080d480db18ac03640bb9dde036c056828880db022c0038153034a01b405d815d01e2022c0488007049a2572078c15d017602440a9800711aa3dc434340bb811606940a9800700da05740d282c30faa1f5c2f08701044902b616188e90fad001e2e48006813f17240c68b3480db03d403688a081231724751406d8fb622ac16188d480cf16ac30b838323ee2b9c0368f11079a04a2016c0a10ac1007e50e80ee803700ec15981da800300047dc40178382006400b80cd0a0a119c04886c702120564016809f0176177400d85c1003e095c36f8ced17fa032c30d818300164094056401f8176170407a806f017a15042ee801f00ce06140658543018e06dc2ae830b17a9019e2ee80bb003e17040eb40378df6437c754401f8b820064066850500de067c00c84671695006e08480f50032005c066846700de02443638159005a027c05e854101761774077801f0bb600dc08b8595171e238408080e50a86006c06340378d8e019a00fc0f50d8e00dc00f80678b86095c2ad86470852429a00fc0c700321b1c05e890902fe0cd4660801b803e031450f86bb0f5e00cc15187950195005e048810902b200b404f80190176177407a85e90bce141c00d801702a61b7c75d8037008e03140638117002e193405e8019022a03b4280851f0a46047c00f828302020f84033405b8d8e10f400f8a1f0a5a1aec7b3824f0066118402d8ebf028501a65be80e4803700640488159017603d428381090d8e027c05e81150bba006c28f81b10a4a148c0f180c7004203bc08b8595003e05fc75b8069093d007e4f582af0016089c740401b803202440ac8109013e007c329846908de11c400d80e480433aec2e18257188e156a00dc5dd01763aec07780c7003203d42838473017a150408a81551686357424f80470dbe108c1b180c50276045c36d816d0076067400d802102020acc06480f901862cc41d583b3096201a410e8a1e804300cc0108174803f03d404880c70032141c08485e9013e02f42a0802d02b202ec08a84fd09fe350400f812102da113410e8155017a)))) (q (q (ReplayFast.packedGroup 6 0xf4000884f0062168c420808b108640f40038005007a0004008884f0062168c420808b108616943f182711a0e1f1a000c0a70242029c008804b0026000402580a70032089c0088019014e33646fc88708097001c002801102a6058a009c8a119b222aa000c0010026014a000c011000e0014000815302d9004e0038005007a02440038011000a054c00a4001800e00140a981f30026001c002815303b6001c002803d0026004402581df000e354412081350001012e0098007000a00f4008809103bd004e003800502a607cc0258007000a004c0c94031800e042a009c03d00c6332455f844503c2265c009803080c700f40a9903b1d45012e0258053800e0014100404b800e00140088153087e0052003c007012500c600880c1198900967688856800f012c029815303e600940258153000e00c2027c153006309640f240078022001c0258053004a22ac0a98031002222ac0a98271136e1fda025c0251022018c0c14031969e2192012c011000e0094018805303be014c02581530116076a022c029009d00c619a8031000e01ac1008335004a00c400880071c46036c02583e903bd0096008802500c6014c022802902a90116003806300a6012c012803100220554259804501f208dc65e81ae80c7001c018833500c601ae71180da809f00440aa4025800e054c012805300961e840f94025806200440038de301b6012c0458ce300ad001e0088153000e00944508259233d0096012809d000e0094580806a804b001c01880250512013c06a80f11495009601880070022054c03582c30fa6009409880ac804b0cd4003801102a6009405d84b3033e18a409d406b8062001c144896b007a00440a9806a800f001c03b809c809f0044027409d836e054c04e817b036e00440a99282813b06dc008815303ed01de003803101b6018e0a9854303e5013e44e87f30b2632f2003c01102a6018c0298007009d01ae343802909961354035400780620064031800700a6054c343803d0022054c25984cb09aa01ac03b84d3180d01de2368a4a80d72184048887080c700640188e95000f00a40088153234200a4008806b00c6141c008800704b606545a1828680d702c476e4063805200440a9820a809f228446a88aa802b11b43424011809e004400a80050c2602fa00ac153002a013c00880531cf2036c0d2404f8022069400c804f000a07b40bb8ad6809f013c00881a50032054c03180db03a9018e008805305461b1c19a82571b120dbc75f812f0519013e00c801102a6013c0e681ec809f069400c815303aa004402983350d8e069415182c301b6095c6c48ebf063e013c8e6805b0fa204ec5b4405b84ae1b1c2a1826f026e3f1c297404f8022014c0d280db0d8e095c6c48ebf05460cd41b7812f0a3a0c7c02782c300b6071c03187d30faa1f440b380250c0a30a40a0823280b7173c04e4021835607d2008c0110072024a00ac0dd0349004600a80f5002205dc00b8bed034900560a981f3002a054c476815d002a004447681530042079c04f861323ee16ac06c926111da1384022807701f2281409680ab02f100860a9806b19920614343401582a607cc00a815303b6005404f8153004200fc0ae80238b821374120839d1aa204d4204845f0a39008600a815302ba051404f40158022054c0118021004600440d28019002a016c18980a5036621b2052cdf7014900560118011034a006404f8015044a02a200ac5c10029008e0d2809f0046075c0fc816110c902a633a884a804700440d28019004619d402dc7490279008e04f85c3002204141cf828d016a352c28181fc8043214c4508fe90fed00561ce81048023069404f81530022005407280190362008430991f707562fa4071808b028d008600c81090316070200ac15303e600460d280190042004407a8017018e0334185850b00b500460108015034a1b1c00c809f02a602a401188751142119c28284cb240611d42fe87f706fa086c3ed85c304ae0bb42ad886513d217dc00840a98d8e16ac12988ed00c20a9c14f87551205008e010815303b6008400a809f02a6008c0548d1110d902a668880a5831a292a011c6c70b86095c1768137004614440b280a90496079a010c1a50032008407a8017018e141c185805b82a61ab407a4021813e077436380210b56272c14f8a1f08b6002a010c09f03ba1b1c0a9815d03ba13840d482570042144484b80a4802b069400c815300b6005407a8017018e0334185850b0d590056100805b02a6150c06580150d0d016e0d2801902a6016c0eac0f5002e08a202dc153013e06940f9801900b617740ea80f50453031c2838ae283ab150c0ee815c80b707743638335051e008402d40cb8196075406342279bf221b2112c153042e35520eac0cd03aa03d2110cecb0279087643a808f811e220a10dc5911c1d085e2c985910fc906d60da80cc8403054c0f941d7a16621d20c9c15315e6054c0c941b5802e29c20d9c15315e506a6342868709aa06bc2c9885c83072fbc3ed410589c204120a2c5c31d4504166179114813f00f406b80f4807b05a4025809f112200f446a8894807b027c4038899001a00f44728848807b05a40f9809f00962244027816918be16046a3919d007a0804343403d89ba095c01e82ed0b2e02744ce8104813f012c0b48019013e073445041058496) (q (ReplayFast.packedGroup 6 0x23a04ecd79097208c4041c2c70fcd01ce42982c70fed007600e800080c7197c35640398fa60adc410402390320adc3e5400d800213846c58d63085e01d2003c00d00c6220c03988650986001c4d088aa800f00340318073000e008c01c82530332020c39a8093800216ac04e808d085a422c0c485110bee1552041c00111062194261819b012501ce00680630046001c045821c80c700340318865010628e445540418002483c03980408107001c006802300c6219426a8083012726fc3fb40838002184c2d5926123ee483c0c791f101f2144402480af0f31018e00380230f42022c0d092808047003444c802311a222aa011c00d000e22640b480230c2622640b489b90d0e1fdc259824507922eac2544023945e2192006c00d0046197c00380630106024c031c007001a018c052c0050002177400781b880ab015435240418002066c9078b07019e4384218804100be04ac10c811a81270034011865f000e078c00080cf0125020e00086850d0e160411b84b3222e020c1a6818f0091025e000848d0912155c486408d813a16ac3638253008e023201ec001059a027402185ab007a025c4e58126813b00042d59218811b0a7c0de4057800201cc046400d80ae0034011865f1496027470f88410b3a212202bc0570002003432f86a70606392401180a4813b20b42ce883480af07bc011c007004602740458057000e02743d0809280af015c0008007013a03fc049409d80460274054865f12ba1a14116824911a212e443c40a9813a001c32f83c912ba1a14259819f0b020d3204ec0230cbe047c0038dbb03e1024e0d0895c80ab054428591d08047001c01181f10bb20152023c0010c260b344c584a71bba052c8788e8e8047001c07e81f0802b0004166841302e9001e0038023002a228445582591349005632f8007002a024c011c00700462284455858b008e1be404f8276808f001c01188ab114205a446a4023800e011c011865f2506027204fc001016e08fa023c65f000e011c00a408580020b8c05b827f032231a47f78f0b073e23ba023c001008e00ac04481f0808f008c552403f82ea262c00080b7141a3c6a011c65f000e0054000865f000e03fc0ac4007808e228401f87f70b260a74023803f0fee001c73f8864800f001c01f80470b82008c0ab80d100dd008e003803f008e008c0448091043901960c08000807f011c01188a1007e1f6c12c8065010a21942c88b14810b170c3ed8853003201dc41480851d464724441408580de1b3a032c047007e0964107403f8002011c00c800701fe063c2e180cf0abe01bc43a8fc90409001e0238006804700041a08047114220fc3118039004621942c884d5007e1b7c3fb80650fb600ec0428829034603244b2832d013d029e2278eb708c5027e22781d908c6065a042c4d51142164400c8033010a220c29090fc80cb219426a8019014e00441888882807f13542c8821280470004450801900ca1f6c12c809f0dbe1fdc01f80451052029c0118bc4814f01bc901404580021b7c0198025808a009204fc8a100ca096451a889880cb0004015898b0a8609bc061811300c9011e023809f014b04ec4ae409f808e024e0f88a4b0b0201ac751805480ef393c0004047949601dc03581f1000200640238089013a164404980ff1f9221045728816813b197c06940938b261f843f183070149024600082d120ce05f405b818917f6311424683971ff9023e75280008113000416880471a0901de000806b0dbe01dc0188089011e164c08787d2811f000403586df00ee00c4044810f0f7d02260008037005501de03b865f011e02240e7408f8cbe01dc09d86888113000403586df007e197c011819f0d11021601981ce80ef0004171806b0cbe01dc01580850e82249a042c65f1f921a2203bc65f0a86073a035c00d00c7006428381c480670004363833502ea262c01980e7087a2712001c0010966095c17086c70052000c03a813b0292173c87140538002262c19a86c71b9a269c02d8075020e0522028c0010b02164c2c58e4f0fe5013e1dd8000809700047858561031e0302022c001059a31a48dd403d80020b3484e80b30a22100c2ad8395098900962e08037021a00fc0b58001006e00fc2e082cd1c56100c53d839108120224012855a806f000416685c1006d00c610b885d0b521fba012c63b043d004e0008d5108660172008c00105c61384493400782d2228485e8898800b09b4000c093034a001c0028013004a21d4047803d0022004c4558001006216942d187f710ca09c4027403d802600444558007000200140a986850b4a168c3fb891d10c9004e00380050022054c0098313004a00f4025868717ce482201ec0250026011401e80310b4637f442a403d8002001c002803d02a616bc1e48687096604a2022c025000e001401e80010022054c8fc86870f42070a012c025000e001401e800101160112012c001000e001401e808b004a004c01c801100a200c42c082370b4603e440b882d03d60c8c0818041137a0972028c007000a00440a992170d0d00960128051000e00140008011027a08840428082804b014c0038005007a000404580510022054c012868702b6091c0794053800e001401e800101160144008815310fe276c4304051800e000400881fb00a20a3a025cdfd10e1004e0088007000a) (ReplayFast.packedGroup 6 0x1c00680030202042430385410032002c002800300da0204070400b822e03c46de4001804a00340018109017a0004003cbb101dd00060068003000a02f4014804f01e2004c0cc813f000e013c00a8001073a13745b3814900160082006c005000603da004c003002d00160018025036a00940018005022200340148019014a141c0074005801a00a404585ab000a1c1c004801d0119003e0638b51004900360018025001a044400c8507002e2d44063400d8006042400c801b001a003c001810100de039423480bd0a8206b2007c00300360034071801901ca11a40d88029017a011400f400d8006006c006814f0052003c08480bd0046020401280030362006428380ed000601a2011c0070045006e0018019017a04242a08033010205fc0708003017a00a40078117006604040d1817f018e0d0408486230022077406280ef02760acc064803b0b2a0acc0d1801b014e0762014c169004f000c01280190a0e03a2012c00301e9003608989ea800b0014288800c80030174000402182e2000200ece210001004e0ba8000801f1b7c000400d9e160002005cbad000100267158000800f0b34000400581720002001c001000e0a8c0018005039201fc004800b0cbe063c820909f1c1604cc181831d04220084104800d001e2f9c902400f8b8601da006c1bb0001002e06b8009800a000c003885305921f6a002c00500060064003800900162304039865f001a00740608013001e02ca00ec005000e000c005800d118201cc32f8019003a004c018800f801e015200ec001000e000c005800d0106002403980190546170437d90df06b60a92009c00b000e0a8c00480031182003404e8d050001003600080070006002c03988c100120a8c048809f124e419c0be86e3008612cc0c88bfb063a3b640b7815f02861564033400b8002002406780ff001a002c43a88ab16162192005c0010006003400480ff019e001c00981190016096c2d1881705622102005c00b0006001c267900d0562205a009c001001a002407f80cf033606742368098801b002404780068017000c78480068013001c0048027000601cc0b4826a8013001c001800901ae02a2004c00b001207a40058009034e000c0b4801d040d00260058003001a028c00491ce801b0004005800320ce05f400e817307de2fec014816f07460ddc01791cd16f601e476c8afd1131002e00080fb04ea019400588991142161413c400b800203ec2fc8003801a000c003800b18ce3fb432f82a3004a00ac009813b03a100ae00080070546000c0058c67001a05d4209802a80270004003800b00060a8c633800d18d2100c009802b8002001c001800b18ce262c06180190246085416587e8804b00040ba86c700661ebc01280230f6202340df4023800205d463484030a221c1c1cf802c801b001c001800b00d63fb2005c00100060064003800b004602b44c5808901860032011c001000e000c0118035017600ac05f84cf0cbe002c01b8b4f016900de049803111fd00d6011800b00060224014803503fe00040058abd1316001c15180371bba39146c64037806a002c001803700a202cc44e403780160224014802304b500d6001800b011200a40118037007a00c412d40238002197c00580030032001c15180b7013e249c0088e530046083405f814d056a1fa42348521024a1fcc04987f119521fba011c0010022027c05b898b02ea01640428ffd073e025c212837b0ae606fc03d83d6801700040018019000e002c056898b0186037c006c1231105002e000800b0006001c006802b017604e455c400d8002002c001898b01be00a411180011316037c014800b0006001c1378027022600344678046801b000400c81750a0e000c00382a3014209ec181806280170004001800b005604e40038393017d002e01f80008007001c0058003001a02ac0118035000200641ad8552806b001c006800b003202ac00180230a16080a006c00b0006003401c804b0002063c01a858108da231c2ae80491206180c21881871c56017c47e825106722c9a025c001000600d403e4039800200d4006800303d1003600080350006018436f811c8007000400580070006074c06786df007201b460980070156197c0e540038016001c0018057001a22bc7998053000e002c0068f330006015c45780ab1b7604ec602400d8002000c02b8035001a069c05740038016001c001804b115e01347994053800e02ac0148c04809b001c005804d0155012e00080030016006401a800d0096026c450404b805202c462d40038016001c001804b007202ac04a8f328097000401a91cd00063b72005c001000e0a8c4c5800b0096432c029404b8002002c6e6800705460cd46f18c6900ea014c82083bb0096120403880ea80a7014c00580011bc6373405880ae80a700046f1800b1b9a02c400382a3066a286c501898b055a12cc76e400b8002001c15183351436262c6f1803501be3ff4005846d0052096c000898b01be00a46f1803508da033c76e400b8002280c55e800b006a014c36f805b04de0ea4220409d813a096a041c0831085030642782c70fe502fe3f282b5102d02ee7e587e6816b209415a87f280b3000420180591fdd02ce0288e60815f00a476e404b873e052402540ad8fee0ad441440ab90520adc3ed40a990a60ac4414408f8546))) (q (ReplayFast.packedGroup 2 0x14001800d001600643058609002a00a40208117002e12440778011018a115c66e83bd0a4a12b200bc087004900560078025001a000c00c80010052022c009c06f1cb20332007c0030211002e2b280018002002401280030032141c0638003004a001e5a88110800300940068003017a0424014800102fe) (q (ReplayFast.packedGroup 1 0x3bc01485a7022e010400940078032001400180c7002a0454001800d00120054077802700de001c0058a3e800f00940018009002e001a005c00f0002) (ReplayFast.packedGroup 0 0xe001400c800f001a00940008003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477936 : (runProg 6 (evenMask 217) (s2477936,get4 s2477936 0) p2477936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h64 h112 h122 h123 h125 h127 h181
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477936 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4052,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1013,Z1847,(R (R Z2804 u117 117) u126 126)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4129,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2156,Z3067⟩,⟨Z555,(R (R Z1451 u61 61) u157 157),(R (R Z2301 u61 61) u173 173),Z3900⟩,⟨Z872,Z1696,Z2647,Z3980⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4071,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1129 7),(R u70 Z1935 70),(R Z2855 u117 117)⟩,⟨⟨Z437,(R Z4156 u126 126),Z437,Z437⟩,(R (R Z1374 u89 89) u123 123),Z2201,(R Z3104 u122 122)⟩,⟨Z596,Z1534,(R u48 Z2383 48),(R Z3921 u109 109)⟩,⟨Z905,Z1741,Z2663,Z3996⟩⟩,⟨⟨⟨Z189,Z4090,Z189,Z189⟩,Z1178,(R u71 Z1999 71),Z2908⟩,⟨Z473,Z1390,(R u48 Z2230 48),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R u71 Z717 71),Z1587,(R u57 Z2499 57),Z3944⟩,⟨Z950,Z1774,Z2685,Z4016⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4109,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1223 57),(R Z2059 u112 112),(R u57 Z2948 57)⟩,⟨Z512,Z1412,Z2253,Z3384⟩,⟨Z768,Z1629,(R (R Z2592 u113 113) u122 122),Z3960⟩,⟨Z979,(R Z1820 u164 164),Z2755,(R Z4034 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1069 6),Z1851,Z2809⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z4135 u109 109) u117 117),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1344 u155 155),(R (R Z2166 u105 105) u122 122),(R Z3076 u188 188)⟩,⟨Z561,Z1486,(R u48 Z2333 48),Z3906⟩,⟨Z880,Z1710,Z2651,Z3984⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4075 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1146 71),(R u70 Z1944 70),(R Z2882 u184 184)⟩,⟨⟨Z450,Z4162,Z450,Z450⟩,Z1378,(R (R Z2217 u105 105) u123 123),(R (R (R Z3181 u61 61) u64 64) u190 190)⟩,⟨(R u70 Z661 70),Z1539,(R u48 Z2389 48),Z3927⟩,⟨Z925,Z1745,Z2667,Z4002⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4095,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1191,(R u71 Z2004 71),(R u57 Z2914 57)⟩,⟨Z480,Z1394,(R u48 Z2234 48),Z3308⟩,⟨(R u71 Z729 71),(R (R Z1612 u64 64) u160 160),Z2541,Z3948⟩,⟨Z954,Z1780,Z2689,Z4020⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4114 u109 109),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1231 57),(R u57 Z2076 57),(R u57 Z2952 57)⟩,⟨Z521,Z1416,Z2263,Z3472⟩,⟨(R Z789 u112 112),Z1635,(R Z2615 u179 179),Z3966⟩,⟨Z984,(R Z1825 u164 164),Z2762,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4061 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),Z1869,Z2819⟩,⟨⟨(R u1 Z370 1),Z4147,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1353,Z2170,Z3096⟩,⟨Z569,Z1492,(R u48 Z2342 48),(R Z3911 u93 93)⟩,⟨Z889,Z1722,Z2655,(R Z3988 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4080 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2887⟩,⟨Z457,Z1382,(R (R Z2222 u105 105) u123 123),(R u127 (R u125 Z3239 125) 127)⟩,⟨(R u70 Z674 70),Z1565,(R (R (R u48 Z2456 48) u64 64) u176 176),Z3932⟩,⟨Z931,Z1751,Z2677,(R Z4006 u117 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4099,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1200,(R u48 Z2019 48),(R u57 Z2920 57)⟩,⟨Z493,Z1404,Z2238,Z3319⟩,⟨(R u48 Z746 48),Z1617,(R Z2565 u178 178),(R Z3952 u93 93)⟩,⟨Z963,Z1789,Z2693,Z4025⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4119,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1291 u154 154),(R u57 Z2083 57),(R u57 Z2956 57)⟩,⟨Z527,Z1420,(R Z2270 u112 112),Z3642⟩,⟨(R (R Z840 u89 89) u113 113),Z1639,(R Z2620 u179 179),(R Z3970 u117 117)⟩,⟨Z992,Z1830,Z2768,(R Z4043 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4066,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),(R (R (R Z1903 u69 69) u109 109) u117 117),(R u127 Z2840 127)⟩,⟨⟨Z425,(R Z4151 u126 126),Z425,Z425⟩,(R (R Z1370 u89 89) u123 123),(R Z2193 u171 171),(R (R Z3100 u122 122) u123 123)⟩,⟨Z577,Z1518,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3915⟩,⟨Z898,Z1730,Z2659,Z3992⟩⟩,⟨⟨⟨Z141,(R (R Z4085 u93 93) u117 117),Z141,Z141⟩,Z1170,(R u71 Z1991 71),Z2899⟩,⟨Z466,Z1386,Z2226,(R u127 Z3247 127)⟩,⟨Z682,(R u127 Z1570 127),(R (R (R u48 Z2460 48) u64 64) u176 176),(R Z3936 u126 126)⟩,⟨Z939,Z1768,Z2681,Z4010⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4104 u109 109),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1210,Z2038,(R u57 Z2927 57)⟩,⟨Z504,Z1408,(R u48 Z2242 48),Z3373⟩,⟨(R u48 Z755 48),Z1623,Z2586,Z3956⟩,⟨(R Z975 u148 148),Z1798,Z2699,Z4029⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4125,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1312,(R Z2140 u170 170),(R u57 Z3013 57)⟩,⟨(R Z551 u140 140),Z1424,(R Z2275 u112 112),Z3854⟩,⟨Z856,(R u65 Z1673 65),(R (R Z2642 u113 113) u123 123),Z3974⟩,⟨Z1000,Z1836,Z2792,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4053,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,Z1848,(R Z2805 u126 126)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4130 u126 126),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1321 u122 122),Z2158,(R (R Z3073 u64 64) u188 188)⟩,⟨Z556,Z1481,Z2329,Z3901⟩,⟨Z873,Z1701,Z2648,Z3981⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4072 u117 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1139 71),(R u70 Z1938 70),Z2859⟩,⟨⟨Z440,(R Z4158 u117 117),Z440,Z440⟩,Z1375,Z2203,Z3176⟩,⟨Z599,Z1535,(R u48 Z2384 48),(R Z3922 u109 109)⟩,⟨Z907,Z1742,Z2664,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z190,Z4091,Z190,Z190⟩,Z1181,(R u71 Z2000 71),Z2909⟩,⟨Z474,Z1391,Z2231,(R u127 Z3295 127)⟩,⟨(R u71 Z720 71),(R Z1608 u160 160),(R u57 Z2503 57),Z3945⟩,⟨Z951,Z1775,Z2686,Z4017⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4110,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1225 57),(R Z2061 u112 112),(R u57 Z2949 57)⟩,⟨Z513,Z1413,Z2257,Z3385⟩,⟨Z771,Z1631,(R Z2593 u122 122),(R Z3961 u109 109)⟩,⟨Z980,(R Z1821 u164 164),Z2756,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4058 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1086 70),Z1852,Z2810⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4136 u109 109),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1345 u155 155),(R (R Z2167 u105 105) u122 122),(R (R Z3077 u64 64) u188 188)⟩,⟨Z566,Z1488,Z2335,Z3907⟩,⟨Z882,Z1718,Z2652,Z3985⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4077 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),(R u70 Z1946 70),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z451,(R Z4163 u126 126),Z451,Z451⟩,Z1379,(R (R Z2219 u105 105) u123 123),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩,⟨(R u70 Z668 70),Z1540,(R u127 Z2425 127),Z3928⟩,⟨Z926,Z1746,Z2674,Z4003⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4096,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1194,Z2005,(R u57 Z2916 57)⟩,⟨Z481,Z1395,(R u48 Z2235 48),(R (R Z3316 u112 112) u126 126)⟩,⟨(R u71 Z730 71),(R (R Z1613 u64 64) u160 160),Z2560,Z3949⟩,⟨Z955,Z1783,Z2690,Z4021⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4116,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1232 57),(R u57 Z2078 57),(R u57 Z2953 57)⟩,⟨Z522,Z1417,Z2264,Z3545⟩,⟨(R Z790 u112 112),Z1636,(R Z2616 u179 179),Z3967⟩,⟨Z986,Z1826,Z2764,(R Z4039 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4063 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),Z1879,(R u127 Z2837 127)⟩,⟨⟨(R u65 Z396 65),(R Z4148 u117 117),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1354,Z2188,Z3097⟩,⟨Z574,Z1494,(R u48 Z2343 48),(R Z3912 u93 93)⟩,⟨Z892,Z1724,Z2656,Z3989⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4081 u93 93) u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2888⟩,⟨Z459,Z1383,Z2223,(R u127 (R u125 Z3240 125) 127)⟩,⟨(R u70 Z676 70),Z1566,(R (R u48 Z2457 48) u176 176),Z3933⟩,⟨Z933,Z1752,Z2678,Z4007⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4100 u126 126),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1202,Z2023,(R u57 Z2921 57)⟩,⟨Z500,Z1405,Z2239,Z3320⟩,⟨(R u48 Z749 48),Z1618,(R Z2566 u178 178),Z3953⟩,⟨Z965,Z1794,Z2696,Z4026⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4120,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1292 u154 154),Z2117,(R u57 Z3001 57)⟩,⟨Z534,Z1421,(R Z2271 u112 112),Z3644⟩,⟨Z845,(R u1 Z1644 1),Z2630,Z3971⟩,⟨Z993,Z1832,Z2770,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4067,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,(R u6 Z1923 6),(R u127 Z2841 127)⟩,⟨⟨Z431,(R Z4153 u117 117),Z431,Z431⟩,(R (R Z1371 u89 89) u123 123),(R Z2194 u171 171),(R (R Z3101 u122 122) u123 123)⟩,⟨Z578,Z1519,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3916⟩,⟨Z900,Z1731,Z2660,Z3993⟩⟩,⟨⟨⟨Z161,(R Z4086 u93 93),Z161,Z161⟩,Z1172,(R u71 Z1993 71),Z2901⟩,⟨Z468,Z1387,Z2227,(R u127 (R u125 Z3251 125) 127)⟩,⟨(R u7 Z691 7),(R u127 Z1578 127),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3940⟩,⟨Z942,Z1769,Z2682,(R Z4011 u126 126)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4106,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,Z2040,(R u57 Z2928 57)⟩,⟨Z506,Z1409,Z2243,Z3375⟩,⟨(R u48 Z758 48),Z1626,(R (R Z2588 u113 113) u122 122),Z3957⟩,⟨(R Z976 u148 148),Z1799,Z2703,(R Z4030 u126 126)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4126,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1317 u89 89) u122 122),(R Z2141 u170 170),(R u57 Z3014 57)⟩,⟨(R Z552 u140 140),Z1426,Z2278,Z3866⟩,⟨Z858,(R (R Z1687 u105 105) u113 113),(R (R Z2644 u113 113) u123 123),(R Z3975 u126 126)⟩,⟨Z1001,Z1837,(R (R Z2800 u117 117) u126 126),(R Z4049 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4054 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1031,Z1849,Z2806⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4133 u109 109),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1322,Z2161,(R (R Z3074 u64 64) u188 188)⟩,⟨Z557,Z1482,(R u48 Z2330 48),Z3902⟩,⟨Z875,Z1704,Z2649,Z3982⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4073,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z446,(R Z4159 u117 117),Z446,Z446⟩,Z1376,Z2205,(R (R (R Z3179 u61 61) u64 64) u190 190)⟩,⟨Z607,Z1536,(R u48 Z2386 48),Z3925⟩,⟨Z913,Z1743,Z2665,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4092,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1184,(R u71 Z2002 71),Z2910⟩,⟨Z477,Z1392,Z2232,(R u127 Z3297 127)⟩,⟨(R u71 Z721 71),(R (R Z1609 u64 64) u160 160),(R u57 Z2505 57),Z3946⟩,⟨Z952,Z1777,Z2687,(R Z4018 u93 93)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4111 u126 126),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1226 57),(R u57 Z2067 57),(R u57 Z2950 57)⟩,⟨Z516,Z1414,Z2258,Z3415⟩,⟨Z777,Z1633,Z2594,(R Z3962 u109 109)⟩,⟨Z981,(R Z1823 u164 164),Z2758,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4059,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1091 70),Z1860,Z2812⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4137 u109 109),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1346 u155 155),(R (R Z2168 u105 105) u122 122),(R (R Z3078 u64 64) u188 188)⟩,⟨Z567,Z1490,(R u48 Z2340 48),Z3908⟩,⟨Z884,Z1720,Z2653,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4078 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),(R u70 Z1947 70),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z453,(R Z4165 u126 126),Z453,Z453⟩,Z1380,(R (R Z2220 u105 105) u123 123),(R (R Z3183 u61 61) u190 190)⟩,⟨(R u70 Z670 70),Z1545,(R u127 Z2427 127),(R Z3929 u117 117)⟩,⟨Z928,Z1748,Z2675,Z4004⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4097 u117 117),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1196,Z2011,(R u57 Z2917 57)⟩,⟨Z484,Z1402,(R u48 Z2236 48),Z3317⟩,⟨(R u71 Z732 71),Z1615,(R Z2562 u178 178),Z3950⟩,⟨Z958,Z1784,Z2691,Z4022⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4117,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1269,(R u57 Z2080 57),(R u57 Z2954 57)⟩,⟨Z525,Z1418,Z2265,Z3546⟩,⟨Z792,Z1637,(R Z2618 u179 179),Z3968⟩,⟨Z987,Z1827,Z2766,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4064,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),(R (R Z1901 u69 69) u117 117),Z2838⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4149,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1356,(R Z2191 u171 171),Z3098⟩,⟨Z575,Z1496,(R u48 Z2345 48),Z3913⟩,⟨Z894,Z1725,Z2657,Z3990⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4083 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1163,(R u7 Z1965 7),Z2889⟩,⟨Z460,Z1384,(R u48 Z2224 48),(R u127 (R u125 Z3241 125) 127)⟩,⟨(R u70 Z677 70),(R u127 Z1567 127),(R (R (R u48 Z2458 48) u64 64) u176 176),Z3934⟩,⟨Z935,Z1754,Z2679,Z4008⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4102,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1204,(R u48 Z2025 48),(R u57 Z2922 57)⟩,⟨Z501,Z1406,(R u48 Z2240 48),Z3321⟩,⟨Z751,Z1621,Z2580,Z3954⟩,⟨(R Z973 u148 148),Z1795,Z2697,(R Z4027 u117 117)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4121 u126 126),(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1293 u154 154),(R Z2138 u170 170),(R u57 Z3002 57)⟩,⟨(R Z549 u140 140),Z1422,(R Z2272 u112 112),Z3645⟩,⟨Z847,(R u1 Z1656 1),Z2639,Z3972⟩,⟨Z998,Z1833,Z2771,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4068 u109 109),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R u6 Z1924 6),(R u127 Z2849 127)⟩,⟨⟨Z433,Z4154,Z433,Z433⟩,(R (R Z1372 u89 89) u123 123),(R Z2195 u171 171),(R (R Z3102 u122 122) u123 123)⟩,⟨Z579,(R (R Z1531 u93 93) u126 126),(R (R (R Z2379 u109 109) u112 112) u126 126),Z3918⟩,⟨Z902,Z1733,Z2661,Z3994⟩⟩,⟨⟨⟨Z187,(R Z4087 u93 93),Z187,Z187⟩,Z1174,(R u71 Z1994 71),Z2906⟩,⟨Z469,Z1388,(R u48 Z2228 48),(R u127 (R u125 Z3252 125) 127)⟩,⟨(R u7 Z703 7),(R u127 Z1579 127),(R u57 Z2490 57),Z3942⟩,⟨Z945,Z1772,Z2683,(R Z4012 u126 126)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4107,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1213,Z2043,(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨Z507,Z1410,Z2251,Z3376⟩,⟨Z760,Z1627,(R (R Z2589 u113 113) u122 122),Z3958⟩,⟨(R Z977 u148 148),Z1805,Z2753,Z4032⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4127 u117 117),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1318 u89 89) u122 122),(R Z2143 u170 170),(R u57 Z3015 57)⟩,⟨(R Z553 u140 140),Z1427,(R (R Z2297 u61 61) u173 173),Z3868⟩,⟨Z860,Z1693,(R Z2645 u123 123),(R Z3976 u126 126)⟩,⟨Z1002,Z1840,(R (R Z2801 u117 117) u126 126),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1054 u69 69) u93 93) u117 117),Z1850,Z2807⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4134 u109 109),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1343 u155 155),(R (R Z2164 u105 105) u122 122),(R (R Z3075 u64 64) u188 188)⟩,⟨Z560,Z1485,(R u48 Z2332 48),Z3904⟩,⟨Z876,Z1707,Z2650,Z3983⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4074,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1144 71),(R u70 Z1941 70),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z448,(R (R Z4160 u117 117) u126 126),Z448,Z448⟩,Z1377,Z2214,(R (R (R Z3180 u61 61) u64 64) u190 190)⟩,⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z1537,(R u48 Z2387 48),Z3926⟩,⟨Z916,Z1744,Z2666,Z4001⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4093 u109 109),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1187,(R u71 Z2003 71),Z2911⟩,⟨Z478,Z1393,Z2233,(R u127 Z3299 127)⟩,⟨(R u71 Z727 71),(R (R Z1610 u64 64) u160 160),(R u57 Z2506 57),Z3947⟩,⟨Z953,Z1778,Z2688,Z4019⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4113,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1229 57),(R u57 Z2070 57),(R u57 Z2951 57)⟩,⟨Z519,Z1415,Z2259,Z3425⟩,⟨(R Z787 u112 112),Z1634,Z2606,Z3965⟩,⟨Z982,(R Z1824 u164 164),Z2761,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),Z1866,Z2818⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z4138 u109 109) u126 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1348 u155 155),(R Z2169 u122 122),Z3095⟩,⟨Z568,Z1491,(R u48 Z2341 48),Z3910⟩,⟨Z886,Z1721,Z2654,(R Z3987 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4079 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R (R Z2885 u64 64) u184 184)⟩,⟨Z454,Z1381,(R Z2221 u123 123),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u70 Z673 70),Z1546,(R (R Z2430 u109 109) u112 112),(R Z3930 u117 117)⟩,⟨Z929,Z1749,Z2676,(R Z4005 u117 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4098,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1198,(R u48 Z2016 48),(R u57 Z2918 57)⟩,⟨Z490,Z1403,Z2237,Z3318⟩,⟨Z739,Z1616,(R Z2563 u178 178),(R Z3951 u93 93)⟩,⟨Z960,Z1786,Z2692,(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4118 u117 117),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1290 u154 154),(R u57 Z2081 57),(R u57 Z2955 57)⟩,⟨Z526,Z1419,Z2269,Z3632⟩,⟨(R u65 Z821 65),Z1638,(R Z2619 u179 179),(R Z3969 u117 117)⟩,⟨Z991,Z1828,Z2767,Z4042⟩⟩⟩,⟨⟨⟨⟨Z35,Z4065,Z35,Z35⟩,(R u70 Z1102 70),(R (R (R Z1902 u69 69) u109 109) u117 117),Z2839⟩,⟨⟨Z421,Z4150,Z421,Z421⟩,Z1365,(R Z2192 u171 171),(R (R Z3099 u122 122) u123 123)⟩,⟨Z576,Z1499,Z2346,Z3914⟩,⟨Z896,Z1727,Z2658,Z3991⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4084 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1168,(R u71 Z1988 71),Z2892⟩,⟨Z463,Z1385,Z2225,(R u127 Z3245 127)⟩,⟨(R u70 Z679 70),(R u127 Z1569 127),(R (R (R u48 Z2459 48) u64 64) u176 176),(R Z3935 u126 126)⟩,⟨Z937,Z1763,Z2680,Z4009⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4103,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1207,(R u48 Z2028 48),(R u57 Z2926 57)⟩,⟨Z503,Z1407,(R u48 Z2241 48),Z3372⟩,⟨(R u48 Z752 48),Z1622,Z2583,Z3955⟩,⟨(R Z974 u148 148),Z1797,Z2698,Z4028⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4123 u109 109),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1295 u154 154),(R Z2139 u170 170),(R u57 Z3003 57)⟩,⟨(R Z550 u140 140),Z1423,(R Z2274 u112 112),Z3823⟩,⟨Z849,(R u65 Z1670 65),(R (R Z2641 u113 113) u123 123),Z3973⟩,⟨Z999,Z1835,Z2791,(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4070,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R u6 Z1925 6),(R u127 Z2850 127)⟩,⟨⟨Z434,Z4155,Z434,Z434⟩,(R Z1373 u123 123),(R Z2196 u171 171),(R Z3103 u123 123)⟩,⟨Z590,(R (R Z1532 u93 93) u126 126),Z2382,Z3920⟩,⟨Z903,Z1736,Z2662,Z3995⟩⟩,⟨⟨⟨Z188,(R (R Z4088 u93 93) u126 126),Z188,Z188⟩,Z1176,(R u71 Z1997 71),Z2907⟩,⟨Z472,Z1389,(R u48 Z2229 48),(R u127 (R u125 Z3253 125) 127)⟩,⟨(R u7 Z704 7),(R Z1581 u93 93),(R u57 Z2493 57),Z3943⟩,⟨Z947,Z1773,Z2684,Z4015⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4108 u117 117),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1220 57),Z2049,(R u57 Z2947 57)⟩,⟨Z510,Z1411,Z2252,Z3382⟩,⟨Z766,Z1628,(R (R Z2591 u113 113) u122 122),Z3959⟩,⟨Z978,Z1806,Z2754,Z4033⟩⟩,⟨⟨⟨Z315,Z4128,Z315,Z315⟩,(R (R Z1319 u89 89) u122 122),Z2154,Z3052⟩,⟨Z554,(R (R Z1450 u61 61) u157 157),(R (R Z2299 u61 61) u173 173),Z3897⟩,⟨Z863,Z1695,(R (R Z2646 u113 113) u123 123),Z3979⟩,⟨Z1003,Z1846,(R (R Z2803 u117 117) u126 126),Z4051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477936 ok2477936)
