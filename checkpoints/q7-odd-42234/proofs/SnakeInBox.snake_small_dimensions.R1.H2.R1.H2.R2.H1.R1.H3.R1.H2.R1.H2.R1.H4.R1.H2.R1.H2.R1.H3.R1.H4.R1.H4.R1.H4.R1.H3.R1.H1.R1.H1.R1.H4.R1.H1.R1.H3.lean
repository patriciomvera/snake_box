import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15436775526) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 663629) (lf 576530578674532414)) (node (lf 927837191354318982) (lf 66524279136309) (lf 66526426767385) (lf 3178833)) (node (lf 120407194837147) (lf 851282596235411612) (lf 4722803383716721393744) (lf 15033171975)) (node (lf 55528894341157) (lf 8412670170696942895236) (lf 130857655943338) (lf 123156577386536))) (node (node (node (lf 565253) (lf 128657491050586) (lf 565253) (lf 565253)) (lf 7449485359) (lf 14027448519) (lf 70927023611969)) (node (lf 29138736029715) (lf 101717107974313) (lf 122610379350219) (lf 1106053)) (node (lf 10805813397) (lf 140200686117023) (lf 6778560549) (lf 11274616849)) (node (lf 88859811084653856798556166) (lf 127008023060679) (lf 17114718439) (lf 12080611380))) (node (node (node (lf 79791760533807327459983364) (lf 136354877866086) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11215841098488869093392) (lf 14027432137) (lf 3219847)) (node (lf 47832446984211) (lf 9150449853405433495704) (lf 123709890977949) (lf 15301640197)) (node (lf 10671579287) (lf 4722659250934311747616) (lf 130857387475110) (lf 15033573472)) (node (lf 1384489) (lf 114912455614661) (lf 17248936113) (lf 117660227125306))) (node (node (lf 1679517) (lf 846777897163456660) (lf 48384350666774) (lf 3326223)) (node (lf 1253401) (lf 68723570860085) (lf 123710025195679) (lf 11275395112)) (node (lf 123708011454617) (lf 4765294659) (lf 15638257833) (lf 109961363914776)) (node (lf 8560081976655523119240) (lf 8560262142083443769480) (lf 2039929) (lf 12885917760)))) (node (node (node (node (lf 1597573) (lf 17047388286) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 14832738507) (lf 140754603065566)) (node (lf 663569) (lf 66524279136297) (lf 123709622509769) (lf 3277151)) (node (lf 102815008776339) (lf 35738356211759) (lf 4722803382616941264928) (lf 15435874311)) (node (lf 6641602578041397330052) (lf 47833655337027) (lf 8389435469) (lf 11275305000))) (node (node (node (lf 1613957) (lf 125359358771296) (lf 1613957) (lf 1613957)) (lf 11879702699) (lf 14966972619) (lf 70926620958785)) (node (lf 117108257235091) (lf 136902151184567) (lf 122060556427466) (lf 11275378728)) (node (lf 14832607389) (lf 140200551866543) (lf 128108474179749) (lf 12215001142)) (node (lf 100617059377319) (lf 127008023109831) (lf 17114718383) (lf 14228570166))) (node (node (node (lf 7379454313395251101828) (lf 15704490090) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702697) (lf 14832836821) (lf 3260681)) (node (lf 100615985504407) (lf 105016045559979) (lf 123709890928797) (lf 15704342533)) (node (lf 14966579351) (lf 141300197744829) (lf 57731273498665) (lf 15704342545)) (node (lf 3837174995301750325284) (lf 114912455614601) (lf 140753462165680) (lf 126456320278586))) (node (node (lf 385041) (lf 30790016876566) (lf 122060287959190) (lf 3277077)) (node (lf 101715094462613) (lf 68723570810909) (lf 140202833862863) (lf 12214919222)) (node (lf 8265006124671490523280) (lf 13624729795) (lf 15638241449) (lf 125354526933016)) (node (lf 1400875) (lf 12175328519692063703115) (lf 1024107) (lf 119860189937736)))) (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 990906280989769924) (lf 1153061708313116862)) (node (lf 1712273) (lf 66524816023605) (lf 123709622493337) (lf 3285391)) (node (lf 837756402579759250) (lf 106115691405495) (lf 123710025179297) (lf 16643981319)) (node (lf 8412526040113757855876) (lf 56630687883331) (lf 69826438324327) (lf 105565196386356))) (node (node (node (lf 319495) (lf 15033401440) (lf 319495) (lf 319495)) (lf 11745452199) (lf 16040845519) (lf 141304358772929)) (node (lf 117108525703317) (lf 106115288703145) (lf 122060489179290) (lf 12885991488)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 60480119693382) (lf 12886089792)) (node (lf 127005338427555) (lf 8486466157489704943750) (lf 140203773485263) (lf 125356540198966))) (node (node (node (lf 368669) (lf 17046683772) (lf 368669) (lf 368669)) (lf 12953460905) (lf 14832804037) (lf 3260685)) (node (lf 118208171532435) (lf 104466222637226) (lf 53332690034775) (lf 1089660)) (node (lf 53330676293663) (lf 141300197728441) (lf 66527500738633) (lf 1015825)) (node (lf 3837174995301750308872) (lf 114912455598217) (lf 140753059315888) (lf 139650460008506))) (node (node (lf 1433745) (lf 104465954168982) (lf 53332287348809) (lf 3309863)) (node (lf 6789122479188201341064) (lf 106115557187741) (lf 122610245099679) (lf 13422362631)) (node (lf 11476967587) (lf 55530505183301) (lf 9150634525732254580904) (lf 98967321215016)) (node (lf 129204361732267) (lf 129207314784459) (lf 1040475) (lf 128656283091016)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 12684992677) (lf 7449731143) (lf 70927023841377)) (node (lf 10403094675) (lf 35737953443865) (lf 8265118743802991411352) (lf 3187075)) (node (lf 10805813403) (lf 106115691372719) (lf 9445746397716005191840) (lf 17046683655)) (node (lf 56628003266595) (lf 118210990497987) (lf 16040943847) (lf 123157382692916))) (node (node (node (lf 1368199) (lf 136354743648356) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 53331750395977) (lf 1157564758855778496)) (node (lf 1237015) (lf 136902151184553) (lf 53332555816989) (lf 14362386518)) (node (lf 10805829787) (lf 1581121) (lf 130857454854342) (lf 14362001425)) (node (lf 8486285992611741450374) (lf 3837319128084159971396) (lf 9372022478413690945710) (lf 139650191573046))) (node (node (lf 1286277) (lf 32989107363860) (lf 990910679573102740) (lf 3211535)) (node (lf 7895918115861830975622) (lf 104466155389082) (lf 105785658223678075989245982) (lf 1187975)) (node (lf 106113677910169) (lf 9445602264933595480224) (lf 15638257893) (lf 92369177608216)) (node (lf 128105521160359) (lf 8560262142083443769540) (lf 1876181) (lf 123158187999296))) (node (node (lf 1695879) (lf 1515577) (lf 48934106505241) (lf 3227973)) (node (lf 7969822190145161576584) (lf 106115557138589) (lf 140202699579551) (lf 14362001415)) (node (lf 55528088969251) (lf 117111747322053) (lf 15973834954) (lf 109962437656616)) (node (lf 102816082649251) (lf 129207314768067) (lf 745531) (lf 14363033686))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15705210986) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 630853) (lf 141304358887647)) (node (lf 139273) (lf 35737953558569) (lf 123709622509781) (lf 3211601)) (node (lf 102814874558611) (lf 864795044384964764) (lf 4722803383716721393696) (lf 15033491552)) (node (lf 95119098552483) (lf 8412670172895966150788) (lf 8389484645) (lf 125355600674856))) (node (node (node (lf 1122437) (lf 136354072559706) (lf 1122437) (lf 1122437)) (lf 4228243495) (lf 14966989007) (lf 70926889590881)) (node (lf 29139004497941) (lf 101717107974297) (lf 122610379350171) (lf 1089553)) (node (lf 12684894365) (lf 105015911309487) (lf 57181383196708) (lf 12080021521)) (node (lf 96218610196643) (lf 118211393151171) (lf 16040911055) (lf 139650057355316))) (node (node (node (lf 110512261243017) (lf 15436054630) (lf 110512261243017) (lf 110512261243017)) (lf 97318524526761) (lf 15101206733) (lf 3350935)) (node (lf 47832447049751) (lf 9150449853405299277976) (lf 121510733455565) (lf 15301910628)) (node (lf 12819095707) (lf 4722659250934043246624) (lf 1908841) (lf 15301640209)) (node (lf 26940786663461) (lf 128106595147973) (lf 17248886993) (lf 119859250413626))) (node (node (lf 1679533) (lf 1499191) (lf 423386749323493398) (lf 3178773)) (node (lf 3246879176145877778452) (lf 35738221977645) (lf 123710025162959) (lf 12080021511)) (node (lf 7084274890716363292816) (lf 40686628405315) (lf 128108608430249) (lf 117657945423896)) (node (lf 8560118005452542083208) (lf 8560262142083443753096) (lf 16711884985) (lf 139650862661696)))) (node (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 14027432133) (lf 140754603065534)) (node (lf 1187977) (lf 66524279136281) (lf 123709622509721) (lf 3318163)) (node (lf 120407194820755) (lf 35738356211743) (lf 123710025212065) (lf 15436144742)) (node (lf 8412490009117514285188) (lf 47834058006599) (lf 8389435437) (lf 139649252048936))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 16040714443) (lf 17249067257)) (node (lf 99516339626131) (lf 101717107875993) (lf 999920078253801626) (lf 12080685108)) (node (lf 8117414157133615939732) (lf 140200551866527) (lf 127558718357668) (lf 12482723857)) (node (lf 127005338443943) (lf 7896134315035445444742) (lf 140203773485287) (lf 117659958689846))) (node (node (node (lf 237585) (lf 139653681234026) (lf 237585) (lf 237585)) (lf 12953460911) (lf 121510599237781) (lf 3178765)) (node (lf 118208171548823) (lf 105016045559963) (lf 1008927827197264028) (lf 15704563818)) (node (lf 14966841503) (lf 106115691389105) (lf 66527500755017) (lf 15704662122)) (node (lf 3837138962656239321096) (lf 128107668906183) (lf 130857454665904) (lf 128655343566906))) (node (node (lf 647185) (lf 105015777091751) (lf 118761685827734) (lf 3162395)) (node (lf 101715631349911) (lf 95509714830349899919622172) (lf 140202833862815) (lf 12483354682)) (node (lf 2617548835) (lf 111063963566275) (lf 16712016073) (lf 128653061865496)) (node (lf 25841543503907) (lf 120410416455883) (lf 1024091) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 128657222615126) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 1695823) (lf 140203706269886)) (node (lf 1204243) (lf 31339638497305) (lf 119311307448473) (lf 3309935)) (node (lf 981871590655615122) (lf 106115691405487) (lf 123710025113761) (lf 16644104312)) (node (lf 1368103) (lf 56630687948871) (lf 61030076833871) (lf 14228553780))) (node (node (node (lf 581639) (lf 139653010145376) (lf 581639) (lf 581639)) (lf 12819226795) (lf 8781650092566125297862) (lf 17249018081)) (node (lf 117110136316053) (lf 106115288703129) (lf 1810525) (lf 13422862408)) (node (lf 4228112407) (lf 9371810785588751483038) (lf 60480119693350) (lf 13422362641)) (node (lf 127005875298467) (lf 1646665) (lf 140203773485231) (lf 128655075131446))) (node (node (lf 9887797121271134814212) (lf 7084346957107568115856) (lf 121510330671253) (lf 3293453)) (node (lf 118209782145171) (lf 104466222637210) (lf 53332690001999) (lf 17046683653)) (node (lf 53330676293661) (lf 141300197728433) (lf 66527500738601) (lf 1187964)) (node (lf 128104447402149) (lf 128107668906181) (lf 2040037) (lf 14228652096))) (node (node (lf 1695889) (lf 101167352037526) (lf 66526963769431) (lf 3178801)) (node (lf 7969714099905612644488) (lf 103916399665325) (lf 140202699612367) (lf 13422878792)) (node (lf 11476983971) (lf 11953832472922519257092) (lf 1925227) (lf 100066832859176)) (node (lf 102815948431523) (lf 120410416439491) (lf 1040443) (lf 136352864600136)))) (node (node (node (node (lf 73733) (lf 123159932829786) (lf 73733) (lf 73733)) (lf 846773498580123812) (lf 7449862223) (lf 70927023841345)) (node (lf 10403111059) (lf 66524816023593) (lf 9150593986187843240088) (lf 3219847)) (node (lf 10537361557) (lf 106115691372703) (lf 9445746397716005126304) (lf 17046757502)) (node (lf 56628540137507) (lf 127007083520195) (lf 17114718443) (lf 125356405981236))) (node (node (node (lf 1630343) (lf 15301836900) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 12396576851988690042896) (lf 3162371)) (node (lf 47830433718291) (lf 136902151184537) (lf 68725987057741) (lf 14630469637)) (node (lf 10805829783) (lf 35738356260913) (lf 130857454854310) (lf 14630469649)) (node (lf 8486322021408760414342) (lf 3837319124235667931144) (lf 17248936169) (lf 105565599039546))) (node (node (lf 1417349) (lf 30789882642452) (lf 1761367) (lf 3244303)) (node (lf 7896026202252887867526) (lf 1548349) (lf 123710025195735) (lf 10200743943)) (node (lf 123708011454623) (lf 9445602264933327044768) (lf 128108608659625) (lf 98966247473176)) (node (lf 128104447402121) (lf 7969930299079227113608) (lf 1876149) (lf 125357211287616))) (node (node (lf 1433759) (lf 35737953558581) (lf 66526426882073) (lf 3342661)) (node (lf 7969822190145161560200) (lf 7084401006900703232156) (lf 8265145767599913156766) (lf 14362402902)) (node (lf 55528894275619) (lf 125908377215173) (lf 15973834922) (lf 14228455464)) (node (lf 129204361715875) (lf 981897982156300482) (lf 1024093) (lf 14631469146))))) (node (node (node (node (node (lf 1204357) (lf 16644735096) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 14027432139) (lf 141304358756543)) (node (lf 270353) (lf 35737953558553) (lf 119311441764553) (lf 3342673)) (node (lf 120407060603027) (lf 1564735) (lf 4722803383716721328160) (lf 15301640199)) (node (lf 99517413531813) (lf 8412670172896167501956) (lf 7181475917) (lf 126455112319016))) (node (node (node (lf 1220741) (lf 14630748250) (lf 1220741) (lf 1220741)) (lf 7449468967) (lf 16040730831) (lf 70926889590849)) (node (lf 10182728842672787832836) (lf 106115288719529) (lf 121510733373595) (lf 1187973)) (node (lf 12684861589) (lf 105015911309471) (lf 15638241477) (lf 12080783412)) (node (lf 100616656707747) (lf 127007486173379) (lf 16040911023) (lf 102266795671606))) (node (node (node (lf 6198790635083801870468) (lf 139653412798566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702701) (lf 15101206729) (lf 3178761)) (node (lf 100615582834835) (lf 1531963) (lf 121510733455517) (lf 15435874309)) (node (lf 14966579355) (lf 4722659249834531618848) (lf 66527500755045) (lf 15302008932)) (node (lf 57727649128487) (lf 119311039013063) (lf 17248886961) (lf 123157785346106))) (node (node (lf 918828892453732484) (lf 34088619008038) (lf 122609976533143) (lf 3195157)) (node (lf 3246879176145877778440) (lf 35738221977629) (lf 140202833862871) (lf 12080701492)) (node (lf 8265006124671624773776) (lf 13356277955) (lf 16712016101) (lf 119856968712216)) (node (lf 8560118009301034123400) (lf 1663051) (lf 1153058409375531192) (lf 14228717640)))) (node (node (node (node (lf 1335431) (lf 123159664394326) (lf 1335431) (lf 1335431)) (lf 368677) (lf 14832771277) (lf 140754602934462)) (node (lf 1319057) (lf 35737953542185) (lf 119311441666201) (lf 3342701)) (node (lf 120409073901723) (lf 69823350956087) (lf 123710025179345) (lf 15704342535)) (node (lf 8412526037914533249156) (lf 56630151028807) (lf 1639378441197944876) (lf 100067638165556))) (node (node (node (lf 73735) (lf 128657893703776) (lf 73735) (lf 73735)) (lf 12819243183) (lf 14966972615) (lf 17249067233)) (node (lf 117108525670547) (lf 136901614297257) (lf 122060556427418) (lf 12214902838)) (node (lf 1302559) (lf 140200551833775) (lf 1892455) (lf 12483436602)) (node (lf 127005875314855) (lf 8486430125394151096454) (lf 131407411994831) (lf 119858981978166))) (node (node (node (lf 368657) (lf 16644014200) (lf 368657) (lf 368657)) (lf 11879686313) (lf 14564368581) (lf 3195149)) (node (lf 118209782161559) (lf 103916399583387) (lf 1008927826794610844) (lf 16644087928)) (node (lf 8191210140627843104918) (lf 106115691323553) (lf 66527500754985) (lf 16643981329)) (node (lf 3837174991453258285064) (lf 119310502125705) (lf 140753461969072) (lf 136351925076026))) (node (node (lf 9961593105864873607174) (lf 105015642742935) (lf 122060220711062) (lf 3211559)) (node (lf 119307817394327) (lf 106115557187765) (lf 122610245099727) (lf 12885426183)) (node (lf 23092294615075) (lf 1613893) (lf 16712016041) (lf 136349643374616)) (node (lf 96218878664867) (lf 129206509478091) (lf 1024059) (lf 125357748158536)))) (node (node (node (node (lf 1597603) (lf 136353804124246) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 5436465223) (lf 2105473)) (node (lf 1543675923) (lf 66524279119913) (lf 136903762026649) (lf 3342703)) (node (lf 4093878293) (lf 106115691405471) (lf 9445746397716005191888) (lf 1015815)) (node (lf 56628003282983) (lf 98530627489893313900199942) (lf 13503584176538450182190) (lf 117659824472116))) (node (node (node (lf 1122439) (lf 126459138850916) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 1712209) (lf 17249018049)) (node (lf 6641530511650192507012) (lf 101716973658265) (lf 53332555817037) (lf 1736709)) (node (lf 6375596055) (lf 9371810785588483047582) (lf 57181517430822) (lf 1736721)) (node (lf 127005875364007) (lf 44535120453701) (lf 140203773452495) (lf 136351656640566))) (node (node (lf 1286289) (lf 1482805) (lf 14832803989) (lf 3326221)) (node (lf 118209782210711) (lf 855787295844155546) (lf 69825498701911) (lf 17046741118)) (node (lf 53330676293657) (lf 9445602264933595545776) (lf 57731139051561) (lf 17046683665)) (node (lf 101716705222823) (lf 128106595131529) (lf 2040021) (lf 117660629778496))) (node (node (lf 1302663) (lf 855785096552431766) (lf 53332287348761) (lf 3277117)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 140202699612319) (lf 1736711)) (node (lf 93469629776035) (lf 117111478853827) (lf 909419) (lf 102265856147496)) (node (lf 129204227498147) (lf 129206509461699) (lf 876635) (lf 13422788680)))) (node (node (node (node (lf 172037) (lf 125358956118106) (lf 172037) (lf 172037)) (lf 3288719399) (lf 4058707078566841499718) (lf 70927023808609)) (node (lf 84672462880915) (lf 66524816023577) (lf 9150593986187843141784) (lf 1105925)) (node (lf 12684861595) (lf 140200686117047) (lf 9445746397715736690848) (lf 10200743953)) (node (lf 56628540203047) (lf 118211393167559) (lf 16040943823) (lf 128654940913716))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 14027448521) (lf 3187075)) (node (lf 47830836387863) (lf 9150449853405433594024) (lf 123709890978005) (lf 14630821978)) (node (lf 12819112095) (lf 35738356260897) (lf 1071984270166769830) (lf 14630920282)) (node (lf 8486322024707362447494) (lf 3837319128084159971336) (lf 16040927441) (lf 109963645616186))) (node (node (lf 1679493) (lf 270246767524872212) (lf 51682952798278) (lf 3260687)) (node (lf 7896026205551489900678) (lf 35738222026805) (lf 123710025195727) (lf 10201653272)) (node (lf 106113677893785) (lf 9445602263833815416992) (lf 16712016103) (lf 100065759117336)) (node (lf 6789194545579406164104) (lf 8560226109437932765320) (lf 1745077) (lf 128655746220096))) (node (node (lf 1695903) (lf 31339772813353) (lf 66526963769417) (lf 3227975)) (node (lf 10404368998033204142098) (lf 864795044787683500) (lf 9371954918370892693662) (lf 14630469639)) (node (lf 29140078370853) (lf 7822338331541218279556) (lf 130857655943338) (lf 117659019165736)) (node (lf 129205167055019) (lf 1053955576194228418) (lf 1024061) (lf 15034122336))))) (node (node (node (node (node (lf 1335429) (lf 1736828) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 13758980293) (lf 140203773386943)) (node (lf 401425) (lf 66524816023607) (lf 119311441764505) (lf 3211615)) (node (lf 120409073885339) (lf 35738356244535) (lf 4722803383716452892704) (lf 15301927012)) (node (lf 125905692598437) (lf 1630279) (lf 7181475885) (lf 128654135607336))) (node (node (node (lf 1351813) (lf 139652607492186) (lf 1351813) (lf 1351813)) (lf 7449600047) (lf 13893198023) (lf 70926889394241)) (node (lf 86321931657363) (lf 106115288719513) (lf 122610245001371) (lf 10201636888)) (node (lf 14832345237) (lf 140200551866551) (lf 15638241445) (lf 12214255633)) (node (lf 127004935774371) (lf 127008023044291) (lf 17114718415) (lf 105565330604086))) (node (node (node (lf 7379382255801213173892) (lf 136355146301546) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 8265082710607389065360) (lf 3227913)) (node (lf 118207768879251) (lf 279256166205571098) (lf 123709890928845) (lf 15436128358)) (node (lf 12819095703) (lf 106115691421873) (lf 57731273498697) (lf 15435874321)) (node (lf 2066251531580122365960) (lf 128107132035271) (lf 140753462165712) (lf 125356808634426))) (node (node (lf 253969) (lf 34088619008022) (lf 122060287959238) (lf 3227925)) (node (lf 3246879176145877762056) (lf 68723839311925) (lf 123710025162911) (lf 12214255623)) (node (lf 8265006124671624741008) (lf 13624713411) (lf 15638241481) (lf 123155503644696)) (node (lf 8560118009301034107016) (lf 58829040083011) (lf 1040509) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 125358687682646) (lf 1597575) (lf 1597575)) (lf 499757) (lf 14832738501) (lf 1153061708313116862)) (node (lf 1450129) (lf 35737953542169) (lf 123709622493385) (lf 3211631)) (node (lf 120409073868947) (lf 69823216705591) (lf 141302345490649) (lf 15704580202)) (node (lf 8412526040113556504708) (lf 56630687899719) (lf 1957999) (lf 102266661453876))) (node (node (node (lf 188423) (lf 136354475212896) (lf 188423) (lf 188423)) (lf 16040468655) (lf 16040714439) (lf 17249067201)) (node (lf 99516339658901) (lf 136901614297241) (lf 120960977551514) (lf 12483338298)) (node (lf 2214846487) (lf 140200551833759) (lf 61029808136231) (lf 12885426193)) (node (lf 100617059360931) (lf 8486466157489772093574) (lf 131407411994799) (lf 123157516910646))) (node (node (node (lf 630801) (lf 139654620758136) (lf 630801) (lf 630801)) (lf 12953460909) (lf 14564368533) (lf 3244301)) (node (lf 100615985488019) (lf 105015911211163) (lf 1826911) (lf 1015813)) (node (lf 1318945) (lf 141300197744817) (lf 57731273269289) (lf 16644186232)) (node (lf 3837174995301750325256) (lf 128107132035269) (lf 1153052362061512880) (lf 12483264570))) (node (node (lf 1302673) (lf 104465954168998) (lf 1777753) (lf 3227943)) (node (lf 119309428007063) (lf 106115557187757) (lf 140202699612375) (lf 12886007872)) (node (lf 11208532131) (lf 55530236715075) (lf 15638012073) (lf 10201563160)) (node (lf 102816082665643) (lf 129206375243971) (lf 1040491) (lf 126457259802696)))) (node (node (node (node (lf 873787397950718084) (lf 14362312790) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 6376005711) (lf 70927023841401)) (node (lf 10134659219) (lf 66524279119897) (lf 136903761928345) (lf 3252619)) (node (lf 6241361941) (lf 140200686117051) (lf 8302034753247350751392) (lf 1106044)) (node (lf 56628540153895) (lf 113812943986883) (lf 13503584176538449985582) (lf 119858847760436))) (node (node (node (lf 1237127) (lf 128658162139236) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 53331750412361) (lf 17248821441)) (node (lf 7822230220957683957892) (lf 106115288604825) (lf 68725987057755) (lf 1736837)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 128108608413863) (lf 1736849)) (node (lf 6715398561535624495238) (lf 48933166964805) (lf 140203773452463) (lf 12214829110))) (node (node (lf 1417361) (lf 32989107363876) (lf 14295802005) (lf 3162383)) (node (lf 6715326495144419672198) (lf 103366643761306) (lf 52232909938719) (lf 1105937)) (node (lf 106113677910173) (lf 9445602264933595545760) (lf 66527500509225) (lf 17046839422)) (node (lf 101716168335497) (lf 119311039013001) (lf 2039989) (lf 119859653066816))) (node (node (lf 1433735) (lf 104465886920854) (lf 66526426882121) (lf 3350935)) (node (lf 7969822186296669536392) (lf 106115557138605) (lf 140202699579599) (lf 1736839)) (node (lf 1351717) (lf 117111747289283) (lf 131407411765419) (lf 105564391079976)) (node (lf 129205167038635) (lf 129207314800843) (lf 876603) (lf 139651399532616)))) (node (node (node (node (lf 303109) (lf 126458467762266) (lf 303109) (lf 303109)) (lf 4228259887) (lf 14027448523) (lf 70927023808577)) (node (lf 1220629) (lf 66524279021593) (lf 1794139) (lf 1089543)) (node (lf 14832345243) (lf 140200686117039) (lf 9445746396616225063072) (lf 10201735192)) (node (lf 88858040197222780681601030) (lf 127007486189767) (lf 16040943791) (lf 136351522422836))) (node (node (node (lf 79790579942186610048679940) (lf 128658296356966) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1450033) (lf 15101206735) (lf 3195139)) (node (lf 47832447000599) (lf 9150449853405433594008) (lf 123709890977997) (lf 15033475168)) (node (lf 14966595743) (lf 4722659250934311747632) (lf 127558852591782) (lf 15033171985)) (node (lf 8486322024707295297670) (lf 3837319128084159954952) (lf 17248936145) (lf 14228602938))) (node (node (lf 1417373) (lf 12685090997) (lf 51682952798230) (lf 3293455)) (node (lf 7896026205551422750854) (lf 68723839311931) (lf 140202833862875) (lf 11274616839)) (node (lf 123708011454621) (lf 1597507) (lf 15638257865) (lf 102264782405656)) (node (lf 8560118009301034123428) (lf 8560262138234951729288) (lf 136354744402100) (lf 136352327729216))) (node (node (lf 1695919) (lf 31339772813337) (lf 66526963769369) (lf 3162443)) (node (lf 102815008792731) (lf 864795044787683484) (lf 1843297) (lf 14630838362)) (node (lf 55528894308389) (lf 8412634141899923931268) (lf 15772237994) (lf 119858042454056)) (node (lf 129205167022243) (lf 5436448837) (lf 2089087) (lf 15302557796))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c00b46978dc2005a348c6eb002d1a2e37f80168cef1b6400b46678dae005a03bc077002d01d603a8016807700ec00b40398072005a01ac035002d00ae01580168ccb1a7400b407980f2005a01bc037002d014e33b805280db1a2c03646558d221952328c6910ca1192634886488cbf1a5c33346478d2e191a32ec69b0cc901b632f806c8cab197403640538caa014a327c64f00a5194632880528c2311dc48c419b805e066a1cac03b122d0b0631482c086a30c9c1a843738c5e1842120c0870481029600e80a4834300c40d0419f8062067a020c0330729008601083728037006c020403f803600fa21dc08908751fbe1098934888f00a43f743b180760ec21d5c03b07550ebe01d83ae875b00ec1d6438180520e02024c0350091094e0488446816b009405a4163811e094a046c08d02c5059e0468166808b00d40224169811a05a2023c035008d21e601d887881af00dc06b40d9806e036206ec03701b9036e01b80da837b00e40de41b7807206da06fc03701bd0df6014837c8323009c0c84165811a05920ddc039037506fe01c81be837300e40dc438380520e0a1bfc02906fd0e160148384831f009c0c7418b804e062a0c6c027031906260138188816f009405b4909880e242217fc02905fd254e23d88e0851f0554147834092a304a4266894f80c60c0a4a6c3f70951252e1fb8578929310c421185ce884b172421285d0928f0fdc2d6857884ff09fc43749458bce20224a1c10d05a525060f7823c927f0514169491f8b1e247a32bc65700d9089e113822504c9028e05182e904b124f621385788ca7014c3458652927712dc3fd4679827e0d6a31fc4db08cd000e31f8002843f014c1b9864f0d2e19e210ec21f043a099249cc1fd05a124de16d82d0816f026408d80b6926b05c40c7493382e60b42498c583100524be404892d8bce201a495c1ff05a124a62778612924f10d41ed492584a21722491c637088a173a490c617100d247e0c98532923b08c42bd467380da195c339491b835a09ba48cc38f08c5245e1d58421085e172a48ac4d30a0e105422e49138a8a14d2488c30704c9228601c88a0921f16a4486c3290c15242e11685cc8d331c4c04046578d32195a484c36707f9241e268845c920b179c3a9490381721182480c32704ed23fe0ff857e91fb0fe42bc48fb8a9223ba3a2c3870e8923e6140826691ef02e423648dd8026026c46c474591ba15e231ec63d0e8923d6133819b04c9196e32d806c91e7004c08788d891e302e413348df91be1d2a472c58f0c150b0623f88e481670af405982c091df05fc29148ed8b7615e233ec67d00d923ae0bf825691d3033415380f891cf033407c48e582aa140a471c0b908bd238605f845e91bf166c2e648dd8b1e14c246dc58f0c1123661fe84b091af0ff425748d58b2214c2469c5910a650eee1b783890775234605f88cf860e099a31fc69b0c7d23360a9864d8c9a01b2105c20b04120d12465c0bf04d123260aa8506918f0b741a048c58522230e16e82568c97192c029463d8bb21cda31dc63d0c7523061c7845c8cff1a6433f42ff86ce101c1c142fd85fe017c17e48bf8b4a06c429d48b5875222d23f7c40f07051de63bc87ef0aaa1e123bcc5470a921de2308c31f0b52184245ec31d0c1922ee1cf85389173121c23548b78abe14ea0d2c1a504e522d62d1853890ef166c43b488f871e14c2330c2b1111d190e03686430cc122ce18282709163043c25848af821e0b62456c2e7068122ae1888270915306b429d48a7864e0b4a452c4f70b6a1822451c19304ed228611b8080913f136c234489d888a15bc2e8466b8ce61a64335489b89ca18321a8c27106a20b4a44cc4ed112f0fdc25848958b42182a449c25106b50bb618b82ec9123120c2728468911f09441ae488d87f212c2445c4bd0959007e010801f0a452226277846c8cdf1a5c337441b8726117420d8530910f0e1c22e451d89ce147233ec65b0d2e19f2442c38f0775220e242846a910318c424484e50a3921fe170825690fb09f412d4879885e21e243dc1ff0b0121e611d808090ef18ac30446598cb220b42f4883090e3065c299419b818603040cd486d865613e430946599062196443681fd03fe07dc3a087030d7e179c2f5883310360fe41fb83f1002e02040328871021e0cac09482d290eb0b4c0a584ac90e3196443681fd03fe1d0438186bf0bce17ac419881b07f221c400b8873821e12b2437c0bf04cd21ae0cb82648cb321bc43587410e0620c42f5881b021a1962435c7030e8221ac43984b1103617c441982d30656196632c857890e721ac43681fd10e6206c2f888330af2181c16948738e821c0c438886e90d721b40fe87410e060b344358833106217ac40d84b110e313d4279808090db1c0c3a0886b106621b432c857a90db21ac419886d06560b62436c7410e0621b4086857b0cb221be435883290db206c2f5883090d7179c41846598b6616c4040464d8cb2190602986410c9918ee31d800290d30fe42bf48678006014c31d86990c9521961fb886389e612a2176c2ed05a5218616784ac8337066c0ce885f800601b431f869b0cb1217632c806c90b702e404f809c90b30d9c2bc47a785221e9a3f5c7eb101a11f43f347eb88e611dc3f5485790aa1e9c148878c90ab0a04143879090a720143fc84730ff9) (ReplayFast.packedGroup 6 0x1a441688a230c25068633781a0946b07f419482d893ff280c4ff80f289ff13fc35b40c384f60c2c0618266946718b430441c5847e064c01180270a8607140f086a894570e2c22e48c784f60c1c4634a23846a02042d8820294071ab422d8a0f0d6209ec0048007000a02e406f814104ce051c18389b385a61a424cfc029004615bc50144ff81461a9c0048007000a1244368870f097a286a20bc029004a120c22c40a38d6e105c35f8009000e00143568a0f0d6209ec351869f0052009400c84ff0d1612f4368845905ce11bc24784830bb21acc35c86c3017e162c12b80a1014609a41c4858902d6219a38bc2e70da113fe0048007000a12ee2f586d0882f001400380090da20024003800514321b843568a0f0d6218a40aa84ff04f60954351869f00b6016400c82e701460c0c12b828f0dde082c182830706120c2c34882d105a6105c25d87170c8204342ec885d144625c220bc1550c5211fc351869f00320b04284841713652656269899e892f28ac36642bb8576125c31a8994946306dc29d4a0f941e1b54516c5e71459288e2098a228ceb04342564651856e2782175c2eb0ca219d2517c4930d6d28b60048007000a1b42515c5d50ddd2786012802313c128a636a8a278be61aba507ca0f1442289c18f83210102258c3658a17800a001c00486d10d6e176450b4a27941e2896317860a944707f40404a21941e287e31786088d571aac2ee86b6943b043450f84b0941f28745074a1f8aee0b6250ec009000e0014190862f0c1a13d436880050012001c50dc5eb0d1528662ea86b6942f160c3614a158642284e317860c9423176435b4a0f8b52169c0404a0d890e035a505c48d08d128262db8080940f07f42bd4a05861a09924fec023004e27f2501c44507c52806275808093ff053c1a049fd84a2079a4fdc69d11f61a5a0e4c197039127e60128023133127de475869693eb10a425740c9804a008c0ac80c901e127ce09f816490bf153c29a439387220e4c42f43b186ca0ec24f8c2d9042a0c0a4f7c2d3042a0b62111c26704460c2c32b49ed8bda19643e247418e82003400586e493d712b42588129081201924f4c2e104b1279e0a080d68447099c111826887130e2423040a1814209624f2c04307bd278e006800f006d27860b080fa93bf0a5447549dd8b3214ea23cc48108f220521dfc08901060efc39949db8886147a4ecc0970169275e12785cc93ab1d0c4e9c5d90e6927460b08518939f0e3c3f249cd805a00c4382817f039907460e8817f0e851a16029868493971e6c2ec879293930d9c4e3c40706fd191e323864e938b0e2422e411782a6045c28149c3930a1ce24e0c9c10951197e32f80a49383051425749bf8236026405a49bd890a11a24ddc5d9107526e604480850a112636162875d131926de21b838b077926d6056812a9367100432649b1880a094a4d7c2df02aa0d02392c7250016003c00686bc935b176440449ab88e620624d4c5d5101104de09b84d310b9269e2a48522934b003434b49a3801a1b8221cc4bb0871268604a845e933f10dc283499d8baa1cd24cdc5d50de9266606680f6932f17643a149958ad617924c9c1730401006e00d81cc93230b7414741d18106021c0e84221844208940e4498f83ea15ea4c6c5f310a1262e007800b007126262ea8806930f10a448443a18742157c346c5990a7116362c680530d190ede3a387090c990ed61db83b50a0126162438983819a11a221cc4390a012606066827082fb05f412b497f8cc602924bec2530ba125ee04480850a0d1cf639e800f00160034345477192f60a6c148877092f71ddc14a879092f325e414482950f1925e63b882810ee51bee16e86fa92ef07c42be497589ee13e40074423884610b41f04973860e0b7c19f49718d36160c36c496f817e118a4b6c7b30b061ec24b5c235047205d24b4c1b10a81259e2c1884692cb07fc2bd4963885215e24b0c55f0a71257e2f685e90f95257601d803708d5256e0a480dc92b310b41d849578bd617a44104955828a04423b3c84b0b0620f23aec5ed0bce1f423acc14901b11c4e1bc83da85331d9c389408b8292037a024c08b00910a0e1418773050a1d62141c29905061d7249ac0110462080402b800a8fdf1ec4381878c8ecf1fbc406847b0ecd24662f589178bda1f0a3f7c47308fe1d8a38dc6e508e6005a38bc68b096e1b92389c82f102a11d43b6470f804a00a422c470b80c20442383c03b007215020c4c17103111c0e0bf887e8dff12842bc46fb851a23aa37bc3f906d5062610981888de70c1c141886a802f1ae400b46ef8d6e1bda375c6b10ddd1ba635686e88da31b4437f46e58d7e1bca370c6cd0dd51b7636a86e48db31b2c37046d78d661b7235ec6ab0db11a9635386d68d3b1b1c34e469b8d861a6a34bc6a90d2d1a4635786908d171af434540818d4a020233bc6a50ced199e3518666806b008c01a402b8d3e00aa332c0190cc91a8601387ee8093008c024404580460112023c023008d006e041801a807f020c01f401b805a006a01fc02d007d02063508080801f003c040400d801a0202005c00b0101005e37d80168def1bdc00b46ef8dde005a374c6e9002d1bfe38b80168de71c0c00b46eb8e26005a372c71b002d1b8638780168dbb1bcc00b46d98dca005a36bc6dd002d1a7638580168d37)) (q (ReplayFast.packedGroup 6 0x1400480010da217b434883110bd6179c34586d509de284a136c65b000103260138001019202e432e40c9804e09b433786bf000203240048007000a286435c8a2d0daa0c74137865106361a2a337c49113c10c6e0048007000a1b843598a210002133c2798611010206d4363426d8012001c002802700020c6c337875904da1b4450986208cdf009c000865d91561974138431b80020014137827306360362334ca190d99198e36585830da1197618e8a288cb7121c4fc464980020c941918080804f1adc2ea8026807f0c9c3054027800e00140048649004e178c20b40278c92002400280070dc2009c50886c30da2160c36c865b0c420004197832d010200fc2d88a328cb7001400085e70daa09c43ac862d0c1919260048005000e1b8401386a50bba1af435886bf02aa192436884ff00020b9c45983408c931afc0048005000e009c35285dd0d7a1ac432483050da20b9c14746498002001400480070bba009c13a801701aa1b4417dc007000a002402d80590606286c50886c30012001c00285830db217b434882d103fa020417d86218bce1b5213ac007000a002402d805908b603640a381410da20c0c16985ed0d5d009e50886c3000e001400485dd0d7a1ac427f8001004a008c13a86c70c42124432480f10da20b9c013891b13ed009e50886c309fe00040118009000e0014013830504da0cfc11f81dd13ed1946268845e8c93000402c80ed02ca04f41384621800e00140048059004a008c3104275800e00140048059004a008c13a862181f603dc387813b02ca178e25e850994361b4213aca110d86009401184910926121c35986b9071e244c0c98275120603c213ac00100b203b40b2813d04e913fe0048007000a1bbc2ea86e10bba1af427f82910d6113fe0048007000a1bbc2ea86e104f2177435e82970d4e0a543548a110d86008c01384ff0d3a151412881dd032614d42848493090e1acc1c786b88a1328443618009000e001437785d50dc213fc34e854504f2177435e82950d52008c01382970d4e09440ee81930a6a0e1c2f186bf000200a401280fb13f21c3c0a786b909660e3c28489270dad13fe13c8009000e001437785d50dc2177435e82950d52000427f891a8bc7124432844ff863a1b540008311144d070e0038a090385132e1fb859d0af11256254833d886215e217dc5b109e6184a171c6130b761832104c3270c25070e11c81b8834302e4455417d8c5e0c74305416b88de002400380050d721c6c23d86510d4d04de0b582568147016402e84cb094613d42798a35010100fe2748a0080031aac01f86ad141e1ac400086d5061a13fc35f8621026d00fe01f817d141e1ac435680010daa0c3427f86bf0c42028c353827b00b200940118267017203c40a782fb02c905f60d0813d01461a9c0118025028e05f20d0ca0f09fe19bc05186a700b20094011800502ca037c0bec0f301e200fe0be85e30d66283c35886ad00021b54186803e82fb028c51786a68003283c12a84ff000a002400381c30d2200040d080a30d4e0094011817d01e6178c07841a180b601640b2813d0cc500060028009000e070c34884ff0d7e028c3538a0f0d62095402d8059004a008c3708629000204dc182817d0cd203ca0beca0f0cde1ae412a805b00b20c0c50141378d5a13fc05186a7141e1ac413d8059004a008c13380b9092a03ca000c0010d6d0296171817c80a30b8c12b8209067d00063568a0f0d6219bc35c84ff0d7e002400380050dc211cc13d80c301461a9c351869f09261acc01f83090c92014400080c104d2117c23084d3071e068432d405188e618a4351869f00a204dc515885c80a31a8c34f865d014a26543398050814b054c19e80a504b1014632e8009000e001402880a50e2e0962028c05105ca09041a2464984aa283c0e082bd000a002400381c30d2200fc18284ff01461a9c02d8059004a008c32480b901e219a60b28663827228da324c0050012001c01f83050d5a19bc35c84ff0d7e1b842398a0f0d6209ec13481970d8e117c26785a10c2500fe35684ff0d7e002400380050dc2283c358862904f6028c353825500b20094011826701720b1401f81c1057a03c424ac14f02ca04f417dc13913650b1631481c585ca054c1a0403f941e1ac40048007000a1c5c33786b90d5a283c358827b09fe1afc239862904ce030413280c301461a8c34f8259007e0cfa0e1c6ad0cde1ae427f86bf01461a9c50786b104f61a8c34f8009000e001418382dd0dde0b14237849509261b8435986290682054c0a8825704b20994133833f012a070c01fc1c5043a029433186690cae192401f89b6858b001400480070dde17543708a0f04aa016c02c82c505f61ac416e86ad060e19bc35c84ff0d7e028c353827b004a008c31489fe8cdf028c3538a0f09fe19bc0658a3d0d6d26ce50786b10d5a09ec0048007000a0d0446382db136528f602c80250046121c07989f308d119be0048007000a19bc36a8a3b8bce1b4251cc5610a7519be05186a709fe19bc27786b700b200a4012805d090e132c22c4a3786060b4a478c1fd05b1191e323803e8cdf283c27f805902ca028c353825500b60c0c33788f1090e1ada478ca0f0d62028c35386ad04f6009401188f101e5288e13d8266941316d4504466f941e1ac4356805b0012001c0028305060e) (q (ReplayFast.packedGroup 6 0x17239bc14701391cc64a5879685530aa40a4814b04e11cb610881628a27144c2e647298b061e7238fc40907f91c5e3e3817f0ee91c3e3f787728e0f051c19846fb896212a408f81108dab017c26646cd81360442365c0550c1a1a9c30446c78f221e343ad878f050a0c1c34a46c580aa002c03b46c392761ff235fc2ff096212a408f840f099904860b281670242010c07b46b9824a0c0a35bc2330af51ace19686b18b66182a357c39d08cd151e1c785470a611ab637d87888d570154006800f00161b42354c22d03c91a9e0a388788d4b010c0f24239847201d602a80748d47015427c8975001a002c0e18039006e09da34fc5ff13191a5631389ae876f1b141db40a5851a0292342c471136d1a0e218896284d7169413546778b561502310c231132505c62138620801305c400446738136279a338c055001a002c007869c8c870154006800b001e1baa31ec8bb07130154005800f001a00a2187c0a901390bee02a88a080eb003403a4179861e0992048c2e7011f09ec12b407382a22332038c2910ce501be193826e80af0334151827280ab18f41c48055120a18ac3ab405582f20e243a9808f0b7624143ab85830e9615ec476862f0e621d3c038806f00ae0154039872506060a4417385eb0bda096439e872d07f207fc3218677114e1ca4169830510b6099a047c9050eae0244047858305f6172a336c4a705a50e263a9890507121d5a334c59b0c5e198e18b860a8c93168445b46458c721732321c06f00aa190c00881ff0221190e03880570cee043c100462186d20eb22f1c48708d116b6152891a8a130fe425444ff84ee07641384497821e0b5a174c2e904ad105e342843a87631a0c21d4393821e12ba1c4c091011e160c46f42fb8b361d2a0bcc5dd0e6d025e07d80f9012e037a060c3e107620f8a00dc269018202fc13281330a660e3c11383930cae05e4322801a85eb21644e342af85e60bd401342ad8c861a52150c3290b66184a13ac4f1021612b2136c445091e1452135c561035614ea112c3210c1908862db8213863e182a0e1c729001a002c00786e8832b05ac3f0861f10a105ae30b86250fc5044e4fa84ac81c71c7c006800f00161a9205ac27b04c9028e09280b4810321ac408407986c21172000c00113d501de00089e280eb00044c54065800201da02ec00100e900de000803680b7000403c4039800200e202cc00112b900ee000803a80530004383402780020192012c49301e5008e20383fa8013084c10040078502095a002c195044214ca001c0bf01c500060038005001200043688a0f0d62189424b40018d56000c013866904f211bc000802500460024003800505220a5414b86eb0d521a9c4cc816a804f000c0028009000e1bbc014846f14221b0c000802702fe1aa44cf86b30baa1b8423b8481002e1a9c155826c804f001400480070dde000c237870f142e1b6436880270c4100a60008009000e001435f85d50dc21c6c23f86a704da03341538a3c804f009c43f86ae804f166c00083270c16184c31680a2800728443618009000e001433180050012001c50886c30002009c01486a705461af4155869702fe0a9c35882af0dc2231434880030d8e016413586490b5a24f42a04059800a00240038a110d86000401380290d4e0a8c35e82ab0d2e05fc15386b1055e1b84462869100061b1c02d805900ba251c0708081021a28da070c5af140d01760028009000e28443618001004e00a435382a30d7a0aac34b817f054e1ac415786e1118a1a4400186c700b2017407082d3022601f41fd819e81c3000401380290d4e0a8c153805b00b20c0a06ac5ab0c1500a635580050012001c37780e100520354368419f8b3215e206ac33904aa000c363802714221b0c0008009000e00142c186d90b32035409bc561115103562ea82c280530014004800714221b0c000802709fe1bac152869702fe095c0048007000a17f4368400380061ada00cc38f120d000e0028009000e142400186bf0012001c0028001004e070c15086bd05561a9450786b10da20b9c14783050032035435c82750012001400380270002070c15586a5141e1ac40aa8a110d860ab437085450052008c13b819303b2244c29983870b1e0f7421a8507099e135430986d481ab1ac4003800500121af435f86d105ce0a3c182800105f6121406a84f108d1006650786b1000e00140048001004e070c15086bd00061afc15586a50da20b9c14783050a5a006417d807d01aa13c4050c3ad08d900663598a0f0d62001c00280090002009c0e182a10d7a000c35f82ab0d4a284436182ad0dc21b44173828f060a1ae413a838f1146244a001ca110d86002400380050002009c0e182ad0dc2151415086bd05561a940e08a0f0d6213fc13186a30d3e00642f184170e1e1ae424786b3071e244c29882250da20b9c0508137033e19b433880030712106c460813500d9178e0048007000a178a0e1c009000e001437785d5000a002400386ef0d2e283c358802709fe284436180010da2070c15186bd0d1705fc339c2e704ad070e0e180268cdf137c51941c38bba0b0a064c0d504ed009e0138001145a1b5418e827104de0324317860b0c1a05240e140c9804e03242b789fc86370c6c0dc40c981921ada32ec11109590c6e11c891c8193009c18d80c88cb71124256431b800e) (ReplayFast.packedGroup 6 0x21cc52484a894ab002c214839294a7003c3bec00b0ddd02063d580810ef929464c8876e949f26343e84a4d80fe0cc2102c2050226186c0878a490eae187419488631497003c3854a4992120d9c02d4a478e2e1e3a522c28104b1290e3db87a11483205c13f876e946f0f0c51b4205840a187251fc9e1107d28de1b283aa8b23026c06c44ab9092164442142058226186c0a1820509e6181c30284df0816242c51b440b879e102c12942058956186c08984a91212101c215836700fe0dfc02d8205020a009c2ee86090b8a15bc317818d05fa086a3d3c18d043512ae08984ab0c3a0bfc3d78863146d12ae25585f684f71e9c3da827b0fbd1e9e42a87a68237046c2574a37801e1cc6005870b92e21aaa08dc00f00161c2c1c140998132046a2fbc95f0f9e17dc42446ad8f421ab43f04191879e102c1c2411382261d5c00686b7032114a63ed82e70f3506460c881130eae0034255c3290c390df60c1821a8323044c3ab800d04660bec0c8852902e9064635b837d00f608dc11984ab02ea004430d811100be17742b78190895701ec00a801106fe0184088861a86fb044c00a8731146e14a451f800d021a052c255890907e2159c1be4a3f846e28f60fc817494730ca4195800c946f1cc408982ff0952052c006832911fe187650c861c8e6314943984a278eba17cc3e746b784761ada398c01507060bfc03087308c3b187442847cb8c6e1732398c7310f5f052c0a184aa8e6300445134195865e0cb40064113832a1ebc398811306f61f2c1fb857913c612a23e5ca2b0d3e1f3c3e385830f95046e08d81108227149408947eb8fd61fcc40a8471105d186630c884f14722142089c07d032a0054008837f00c2044408947318f5e06541b684f310ca12a41f58a3706f6177439885430ade257c41d88ef0f1128de00a852506fd1ebe2928a368f031ebc3c04a398c4620ca51bc19500fa0bfc008801507060184513c111095d06562928a270baa065246ac38f11a91e1629185830f3a05fc3c34195944e28e421488ff0f0a065230ec5e7146d186630e86191099187630b861d106128e6513878509520fdc0caca39145505ae0b581949473286451bc5ef109128ce42388390b0621323c2c11300fe00542a1832710c60fac1bf855f0ade06f43c24a2f8c5a14523c2c327059e0c141b685dd0e6205d40bb87850a4620e43c187b112f221aa513c015144e28b62b585650701289e292801506da150c1c182ff0702018c205855f0ade289a515c76710a1289e47f807f095e12a416784dd09e610c4513817502ee2864514c5231075289e0de831114411e163c288ef1069186630c882e9443058c3224a1b9076210c3c488fb0f4128662f385e9109526ae41989ab109d285e148886a942314941c14a0f88160df2504c02713cf0fc42bc49db855e216a33ec14702820b6220cc1410136037a18cc5450a65091e00689e6826718dc4ed4041848e0c641ad401b832e14cc20c801b04d209941138041026619f230dc113121212ba17ac2f50af105ae0b587df0c36213a501c1f50afd2806268847308b927fe2d5861293fb0344236464782a60554323446589f213dc03a40c9836a09dc064846512d11abe24286ae93f306a413b49f7865a0cbc007495d900e24c649887fe8747003c1d1895c934b0cbc0678276914f168451c450f874e00ea064c0c904ee229c4d2850f006d032619780c893eb08e429f49eb8ab614fa2d6c5410b461694006450f874e1502139c2730b591436287850d0b99279e005800f0db9278e218814b047600324f0c5831069272e2d0862f0c1d271e1fc88cc936f0e9c1d4800b007526ce007800b001a005a03bc5a90b4e01da4d7c421075526962da85b70d8925764ae846c93470c84305499f921e182c2d386c485f3171410d42f785f20bdc0134999895a12a408383f1004d265602283da83f707ec00649938b8614624c5c2f105de009a037c32700de184c13b82ab0eb125d62ce859f0015258e24f891880ab01543c1854d106901562a285530f09000602a800080ef015403b400d80aa0032005c0550015003e02a800e92bb01544ba404580aa0112023c055008d21e602a8878804f0154013420f80aa0b4416981f7020e009a0c0c181041e095a4a3c05500ea002c007800d007614f2473c2ab11cd24fe02a84c50986009a075c26f01d609da49ec055001e268a34cc05509e613d434c482b8c1608e413b47af8f5e065c415493b80aa139444d8609065621e423342af80aa0aba20bc501022e105a353c055001e2692139c05504e614fc353853a924f12c444484a90d9b047c366491b829624fa264c055098e1324013490788e22302482c4c3095d240e26a88e091bf237c42885eb104d237e2f385f1104923362bf8579046a080245dc055001a002c0078690916f0c1c14388f4916708cc1004195832a213242fc19710bd22ae213836907f522a600a83f50405229e0698276914716dc30946cd82821b323abc14b0ead22862ac853a90ff1cc43d185e70f41216e08382d6902307dc2bd47ef845a172a352c56f0d491dce05480c701e903e609080f88eaf050c25647318f421cc42cd85e90f391cc63d0873106561d5a398c7a10ee61cc4392477386521d5a398c9cb0e621e823abc5ed0f1d1cc62c1879d0bd61cc23a9c4e90e9f169c304474b81a2)))) (q (q (ReplayFast.packedGroup 6 0x244c4b685e911c10f560cf8367079e18721e9c1ef05a10f3e4e08495070729a400743818c56243a0cfc19f0aca15ac1c0419f81d60e0c336819f14de101c4e4419f8cda044c075838307aa1884292819f0ec215c41e783d28c4323fc2538a9c87a70db44e484070c4214541e946219392129c16c81f703fa15dc01382f1024a0f4c3108a548cdb0e0c075811312560f541c180eb022627ec2cd866d0af127ee4fd8407041d27ee1c98a5a939312bc166857e8a2b13d40878a3514a90f56254840714de14943b0838301d626640fb84ad021a12a41fb819f02260db4168887304320f4c4b2896b00190f4e35e89fb0d350f0e2cd86128707187451b852501d6044c548810d070615bc4e48863001a16a40fc81a3049208f21c1c0eb146e14940cf8761022615c41e983d507860f3c5358a490a2a2a44083810d06da29d42d481f905a20b6c53b81650606018c1228383047a064c0d78419143629c422b80f30b060a0c465c7b1101e232c3b44a778b5218bc53b4a4982261dd251bc0eb1492261c1c986d9146e17bc36e4a3781d6149452489870726019453a419f946e14942af8561033d28de29280eb0abe29ec51b861c9547148c2c18a7894e3211c41b879d0f0e1ecc0bf8006946f157c4e4839310c616842778a3714e229d2550ca2f0362003254fc1f302e923be35e869b11de1a5a0e9c1d3047929e653c8788953b07fc16c47618bba1d82533c7db0b061f723b0ca670ec12a6e0068a2f12d608ac2e64a99801a06bc51747618a4a03ac3b083930dde23fc4ae4a3d9006160c4034a2f947a0032516c4df145d1f9e2cd8a088ec3149417f43818baa0e02075c0eb0baa28b407546ad8d5a20ea075c52501d51bce3bd86f30f5109be26d84a881d309bc074827688f31d8423c847b0fcd2a5e27084ad088e04e42dd85bd0a3512561fb8494867b0fdc19e4a958f460a443f14a9387ee13742544a91895a12bc2798908951f011c15f81dc91c3204c470876a951b002c0828a2090bf0af407847ab871e217a040c7c10f561f5418380809517188c3554a458af62914544c05f020a01941004a8792f61cfa542c38914e325a40144a698af208d42bf4a6184621502522ca7314431f1c013498d8b6625da4bcc7b1148a1e6a463c18302e903de01280f7056e05923e3c5b30eef07c42bd459194e206a41378277055616423bac61309521d8e21589088e0707ec2bd40eb81d60bd2310c9c107e201ec22384ad0292138404e86211441111e080810b0c42009a17ac98d0eba1f3a16fc2df0d5505162548145095d067e4e4819f0ae103ae0758451088d0b7e00586a7117624f4392869b14c2277a075c5f70b36044c51280eb022617dc3b182f507a60f0c53583cf0a2a15bc1ea859b06da189c4a6857905c60bfc27a84a70bba115c17e82bd0e06025c095895b141202744c786bd05be1baa381c2bd029e059c07b80b90e061f343da87df118e1e7a381c9790e061f1c3ba8a47134e1f22381c70f04ce0c1c3ed87770e061e42310c98f00b903ae08985f70ec60bd41e983cf0a2a15bc432859b02fa0b8c30584f511da15ec17f84a70bba115c17e80eb1412263c0f8831b14d103ae02f812b0c4203ac0b342df8d2e1a6c34882df13be1b8217ac5f70b360bd2541c817108623043fa47638abe03544e488ec828b051404c47618ec611dc3b04a818b4a092c3e54a7f8b06210a53ec85504f61e3253dc9c906fe103c2544a7982fe1e8253bc24b0b9929d627984f50f5d29ce00581108a2b137c3168515097a111a4a6c7cf109a1e243db87e105120c1c4a64a7180ea29a6362827694a317744ae491390761fd4421884d102e0e3c48948698f9e20c43f08a510f411b1e3638798822714940894433846608b410d4191865213cc007411383221144089420583ee15fa0c8c20514d20d9c1b28191086629c425882cf10d21872538c20514d20d9c1b281910866052c30e86b710b21674007443386520cac00784f30b4e10ca534c11308a229a2537c5690ade0dfa536c83f0f0e21ac3d9482f8bce091a3ecc4ef14d621e430446278c4e20c442686290fc1189e3ec87df0c4e20ba3ecc6230c4a1f62535c4ef08cd29a60898a678a4a111a532c1470d890816292820494c717b43e6411b80260fe408d4a578982009a341c98d0f7d08162fb8113040a128452b814b08a2111c341800e840b044c228820494c30b8416f879085071dc414187de929b1edc421886b0f11242e2f687c6866f1adc19b48cd8476242a3d7c6ab001e00343abc00b12e1181e4188473102d081622382ff0026046e258811f02860442089c5250c0e25343ab811b14c21ebc52a8205022623341ba8a5b94761b72466c9c91199181e4a68757023629843d78a55040a044c1b6860709e621642bc89c914b61a6a530c75702360814089850910e6298436e806500b6179c3554a61840a046c4cc8a5f83ee166c2bd494d8236081417f88cd8afe0b3c257411b8a4a046a34fc94d0015046e3d782050eae297c34f811b0d06002a34fc4a907ee22ec34f82468237044c102811b0eae297c46683750eba1b42466c9c9095e044402f88cc94bf1ebc102875710ca297645d85ed0d55296e007800b0a86148c2b7869702fe29662ee87248f5f1adc102411b85fe1ebc52b849505fe046a52bc23b0af1081629282049493) (ReplayFast.packedGroup 6 0x25da0eec92101490616158818503b9029630e89c9144e09bc556825b014a15bc2a185e7108620c423e80eb0e8a2a0c13a82eb0da22a740868a3a84eb2ab413785e7106211f412d8543014a15bc496884301d61d1454183050c02163c1a489650da221cc13a8a55062618e4087887304ea0e4c44c8a5507e2094c4664349906212cc49f8501049a07dc4c784350da217343228349092d09be556892d04b602942b7863f0bce09bc541463f897a136c2418a9284df12f42378477102e09bc0b8863e956302240418739071e0ef2556c0a50ade179c3fa4a97897e0944158863705ee0d5225fc443097d096e12d89c88bc7178c54746e183ee125c10d86e084b7096c30e4a9384de05c42334a3b899628ec00649c7802a271a375c6eb0c8628ee2cf870292eb18dc330425b84b6289a3a2c3f90e8a0daa3bbc5ed0f891a7e02f8063097a222c2848a97022225d43bb869e8437060c0fa821a93270adc0b0835c8f9317b43e4485f8c6e056c33047bd8bda1ef2085c10b099629ca12dc8e110be096a48fc3f111fd231e1f88127004d217e052856f10be247c55684cf022a07dc4c9898f156a231a4c9c4cf022a2ac412681f700c62ae451d810f1422125c25882ef04320fdc31c82530b9a23344ba8737064a02a40df8a8e923f133c55c84bd11162a4c439810d156628ea42fc543014a133c42f891f1332133c55c899303fe07f455d84cd07e212c408786ee9577049c08384b107ee1bbc39bca110e6e002a4c9c993156e13324c9c10713252ae61fc84cb0dd203ea55bc3f10afd276e4ed8026923f122c2848873100207dc377898f123e231a42fc4cf11c2029442f85de956b163c0c9831895671ba4006485f90be2ac6179824d03ee061410d40a5814a2722201c10d13de16f219cc96511fa1b82175c10f1422226416c84f103fa002a052c8e1014a096e2f3883a822b24fc4cc40a5955a187449680a5067217cc2f386cf0ea21e242ee87a114f20a544d3818104b6095c201811505d52abe4c5820e814b15cc2f386cf0ea21e243f085dd0f4229e40524aad8bce210a555c3f108820de42618410955302140438342954f204449f458d80161a9a052c29b04ae02944d382e508061632552c3f10882104225fc0eb097d2a46157820e945f07dc01344bf87e212fc208493d806600c429a41d1852a0742495c92b09961ba416b8143001904e61f88410811b04e408c808c9267014c03c867b004109b625e826c90c713842564861818a00da310c46d079611a2205c48108ee1dbc40b880709b612f420545bd927e12b2293c32b064e0ca40058862837b159c2b488e10b7a176429385db0c420c141948327065606f452d8113127a13cc43081748c4303ac2a182e309e613d45488621001a28bc48781f9126618bc16c8a7b820e0c0a310c4f309de0ebc27a8aa50c4218bc4878a5514df003c377462189be13bc2678303020e0b6410182310c4209dc05c87f90fd6118c53788008c4329ec3108800954b0b441698203021e2a8e2538a9b86d60192548c4ef09e60ebc4f7810f094e0dac37781f302ea064c53dc8010a6a29be4e787f894b72954439493d87e6003c0e186710d4e1b1436b803b11121eac00b4863860a0ca4195811287e70fcc4314113838619c449e81130d4d16f62b488e10bb2149c2ed85bd0f5229bc317895114b60c14193887f0a4a09ec2f48a6c94df1ea4487874f14de254418b82e3094613d416c800d040529be3a78a5b060a0c9c1958a3914dd1d3e279874e94df243c101849705ae0bfc251874f001d296e16984a305c516f6031848b09be18b41718609121e0c14193832b0b7a169c54d88f3001e0bfa52bc7f5071e205a524c5a70b9928de19283230019285e16c823d021a0032508c10f10e627bc16984b1127e1ea409489fb881213324ebc10d000327bc00082d291c323844d649c98bce21324c9c12905ad2556005893c927314243684913801a003c00589b308ee1b5a470c5d91259232e0068a5290d715ec0fb885f8f5226623f2c6b712711ea625f8a568f2705c423646e98b3e281a050c00f0d8a02821f9c3f300b51b561f9800e8917018c36a440b8916058420546bf93ae009a292c8430f1221343f087b7142e1e82260c21906050bfe374869d0dc21a5c089c28910d503ee007810d096103ae089866d01f6103c089852505fe03ac35f84c1004e08144ae47618092217a336c8070bda1efa310c77b032e1ea22b5c217047915063f8847d1059145e10a857e867b262c16a40eb822603ac292895c81d703ac07d84a1067a29a4007811309ea24ba089c45101f503ae07d811301d6103c508844d894627bc49f419f83e60b6207dc19f06ce03ec254438589ba138400740fb833e0d9c22680fb0ad615940098517070a01844aa84ae889b03ec0cf8367079e2704226861c8a2f175407d444d89e60e0400740fb833e0d9c07d84a88817264c28b42c3858609c21eac7e508fa1ff207dc19f06ce0f3c07d85f684871e4c0bf877a81f7067c1b384af020e0f3c1ea84ef09be2704279800f081614941b2811314ee16a44f982430a82064c11881b512ba157c2b0804906da150c1bb82d105b60abc53882bd08ae113407d82831546232a121c52512ba149453b89f30b52133c1ba83770fd615c4013824303de08f40c981d903b606a420c845701e2)) (q (ReplayFast.packedGroup 6 0x9c25fc105015a1164095849302cd12ae0f882f885df0984555848f0082166c177850910ca12b424dc44714762912177c04105c6098449f80410156123c17e856f0b36263c0c682f903e2046c0c584cb00160cbc177894c891f010431682610b36091c2b78115099e13d42778a3b154e14541e386d70dca1a744838016822b166c4088114848f098405580410ee2091c49f89990a2a0f1c43284f50dd628ec35e869b0d2e1a2c368440b879e13cc12943d580c2018c3f343cf8b3618221e3c3f9079d0c06334804085df17b452382eb8f1e01c43dd42618156177a123ca5f0081065600582fe81571774055418b84c21b4208fc32b0c121d3c0c8877c8217182c3a78194815f13bc30440ab85d601042cd811f015618bc0ae8a3b015e15bc12885cd021601844328252821719a4085415d864213d430740af80820bac05580eb023e15c455282f7048e02bc022866900be271c2cd83010af502be02f82b3015e05740c54247815603ac08f8571154a0104317859b0d7e009c21e83c7131e1bdc31789a30c160c7c3be40ab823e0bac020859b048e0bbc030805f138e15ec205856f07aa123c37780ab15121bbc256809d099e13bc05c87f908c6273c400440b8082166c2bd824705de017c4e38061023e03ac175840b091e01142b8805f060322cc180440b85de017c020859b0af6091c4e38061023e102c247ca3b09ea111c256440b815e017c1008a8900ca0274062880106af1f4c37987be86030104171860b125225642e1830085df091c08f804102171f9c2cd898f099615e43e383f90dde042c00584f5095909862f68690848f047c020859b048e018402f81071522276c51a832b0af207fc52d83f90ddd091e020859b10221f9a0c5c62f0cc209841ab818b064228ea107c32b1472294a08fc80705d601042f687bf05de018408f8129041e28d426582470656294a1a4c7bd0fe90cde40688170f821a543ea40c7818e00da180c49b07b50bbe24587e685d701042cd866e84eb08c40b981be848f07fc42d4215821e016a0eec305126d061610c87e482d71d7c2f6876e808305ac47080410a8621440c2856f03ba03ac10a875d108a1fdc41984cf04ea214427684f1048e0c4c3b387450b3e0bac4b286dc842b0104428875d0082238441e816b099e06142b787f703ba20cc42888450c72085413ac907103108562c1884b09da13c412382490b3e07f42e689b10af9077602088510eba01040b584dd09c2091c42888e10dd21d9a0c2c041149e23842b883b300821e2c428816b099e20f4422884f0da61d542a1821503ba09d42ee87a3145605fc14a8aab0b12162c4c580eb0a461d140c28819135601e410fc2e9043d061627684f10309077610a804111c215c4428816b09ba13842228247049607743b3421591c201043c58851107a213c3f1829b1012177434587a282d70104527804110a205ac47082ef0ece21cc10a85091316247c36e42ef808221440b588e1101224fc3b382ef03ee2ae419b82d682d70104470883d108a05ac18082750bba0bf2180c85105b6160c425884f1012045410c821705e62ae43d18a950602213c42885831096045455c8063097a18e412c8257013e05fc3c5856f066e12c41fb82530b9a163c2cf8319048e1cdc0c98a9f00b90cde252810f14061b72180c8730dba19d451d416b808221440b5875c84eb0104404416b91c201040b588510ece085643985090dba07fc495416b90a228ac2f687d102d62ae410a8a3b030a1b741fb88b0842b043410a85bd043707dc16b4215821a0b4c16b814703fe1b7404e84b1024e27ea0c2ca3b048e1b740fe849682d71ea40b581f70b3a167c123810d05ad05ae0fb8ab9131e125c36e411d90b6041c052c23305a501064708041014a18640b58185023a201451984e109ba2554125859f097a03ac2868459024a15ec10a8a0883bb167c3e5411d80822134470883912ce0104052861902d6061408e8804830b02940b5861911c2010441c88410c2a150c10d81dd09b61374270881512aa092c18085710fe6264c023818511aa211a0c2c4e109ba255412589930eda136c40a818504ea1e7c1ae8359054a0c1413f87b48603138426e8955097a2134222848f0a3e259c13ac24b0b3e144a0eec0a50c32086c020884d02d6238441c861504da15c44b38251097a12fc0ee84ad04ea057c34f802684eb09441ae8359054a050c19b421b808220120c2c251097e2a5c4ba885f05f6057c0c2802683bb077428486e1133107763d48ab90dc101060ee80a50c2e185447085430c3205ac42182750ae21fd410d830109b6205c02084ab111d010627084dd0d56136c40b84cf0fea102c12884bf0b3e0bdc28987a100821dbc15b86b706b501061c7851106b60104182827f0f6d0c0610d80a502d6185c30c861503ba09d43fa88430a860d2408ec4bf1116262c17b811d0d3e0c0210dc0a502d6185c30c861503ba238413a87f5081615c4128884313261dbc10d84cf09b6137427088170d560e3c288835d06aa08ec2894511854a25bc3db421b814a185c0b586150c3223840ee82750ae21fd4421854304360d26255888f0c7e205a10dc617097a289c12888730436266213ac4bd0ade09b4222848f099e136c28f881702c21dbc23d845d01d60e1c28881611329086e10d893884df003c3a0425b8b3e) (q (ReplayFast.packedGroup 6 0x17b44264005800a1ffc002801714790016002826100de010405583170042001431785430b06210c3c4805309e613d40494053917a183c3db858f10e10086002804100de18bc05785430ade02ac18b858310861fd440b88e5111d0016020806f0c5e02bc00b8543107e204c00284df04da06543f84005802e0104037862f109202bc40988370bfe150c4168473023e15c41d985dd107e1e1c2c586c90e921e743c2829502fe0ba400285890c82014c347867b00420d8420d85970a61047e020806f0c5e005c2a180af102620fc2b787f1111e163c33185f682271d1c558873280df01bc3ff801700de28f203cc327133e20aa037c5dd008201bc05780ab002e01e4089811f076615bc0a987fe82bb0034007869a82a7137c0c584cf100613d427981530966243c52a800d14dd054e3fc88010d6a1cd43e987fd04861dec28185010b0e269c0a983ff1265047e2a1804100de01e408984f509e602bc05581e9121e182c006811e822702ac037815d0ade0104171830506520c9c195874f0016044a0aec04100de02bc055854305c60cac3a781e90c1102be27780af02b9024e48786aa80f3005c020806f00f202ac4878a7480f3150c03c856f008202ac00b82410b4e149c1714079808201bc0c080170a8601e426f8093107e1fc40ca881280f301040378181002e1fac03c84cf05ba17a454140798a86010403781810fd602ac00b80790127024c162883a8127010403781810a8627842c187ed032a203a03cc837107e21243ce87dd105a1fc4409888f0522163c2c5860f04120c1416e84d303e101be00b8a51002e257402080930c0a13bc27a84f3099e16ec31680ab002e150c03783b30ade087c1d982610ee213bc26785830d9e1d443f088310f42205c53c858708e628a42c28079004219ec02982e5022e097210fc771106e21243ce87490d9220b43c388130f0a162c0bf847300f2162410f406f8082150c2b887eb150e01bc16e8a8313c20b7c36087ed101e1ec4447838f138a18440cdc593033614d216fc54305890b7641f87f11182204a037c59109fe27bc16982d90d8a24fc1818231095e0184037801307f9024e00b8a51012615bc02080ab0b76005c2a1824184120904130858310861edc3c4857510e10906424879d04271f741738a708127005c52885df0082150c05585bb042621cc00b84ad095204340b8809304820b141304241906e21242c582408127024c23382091419084e00b895d0b8a16ec020862d0156005c49f82070426177412042c78fc220c43db881702721dba162c58310861fd440b82478aea223a120c62d0fd616ec2a1820905c629f418283290656090412382618bd220ea123c5830d9e1c543a888430fc220c43fa86ab0f6e1e8440b838f058a104c06180b5033a23d432b836f06c60f9c3254241907e204c20d81f0842724fc020886d1252082418283290bba028420982070ae229f40f885e900821f843db87a104ce02d405c8193012611a423683a30962121c0878a8f030600ea0f8c837107e21243ce87490e1a1b243ee882d0f6622b42c480b5033a01ca057c0af0c421d3c17185a914c907a62c785a90ce20034005800f1366223c36b41d394e6003c46c415d89de02bc3a782e30b520574050419591b6223a0c6c5a9065a182a0c5c46f10a629ac27786cb08d1060627780af0e9e0b8c2d4815d0fb21214050415d89de051c0a18093096104e60aa80028157005c2fb40938c421e4a00fc96500c9005e00b83010082166c00b862f02ba28ec13080ab07aa007c1e388650c12137c049856f01da02b435540ed8c5e084a056c00b11761c94353869b05c2277a049c0410c5e166c2b8840b04a2173200fc0410c5e0f542cd815d147612f426286bf081615bc21e86ff02ba22f43078305063e046c0ca401784c202ac020859b003e02bc04982470ade02b41e388650c12133c27a84df0a2a28ec3f586d70dd6199c35e86e500561a6c33280170da20a44173825704b206042c489c502f6045c4d08866815b166c25e893f0986102c12685cc812701040558261003e024c05683c709ea28ec26f84f307aa166c07580ed0ade0b7c51d818d05fa0f1c0328139097e1f9a09cc2fd0b3610cc30540ed8ae2094c2e6824914b902b62cd86fe812701041e7801f84c203ac05580410b3618b42e1848f05fa0bbc2b8801f09e613d427786051476024c1e3813914ba01940c58027020a02b422c812b093a03b404e418b8b8a12ac0f881d281fb17b445d409389ea13cc49f84a1131a143200fc48f0b8603ac020859b003e142443284ad0272126a00fc543091e0bbc05580410c5a15c40e082fd04c203ac2cd849f127e081c4c784db0a22007c42187e10f9e1e8441882dd052223143a2817703160be404981e905c604b4182832f067e0d0416387b7043a054c07e866b0481007e2a18041015603ac130862d091e0bbc2b881c10b3624fc4c784db0a2201f410383490eee1f2448585ed08fa007c2c482eb0f1e1eec3a2829103160eb429082e30e560c1445689fd0c8e22143e0451189961432175c5ed05d51436005800f0315136e130893f091e02ac02082fd095605dc1e1832d14fa136c3f087cf11861e8226dc5ed0bfa1e3c00387a485df0104055848f05fa18b413080eb0b3615bc17784f309ea28ec0c686ff078e0b7c55580650956) (ReplayFast.packedGroup 6 0x228a037c5b5074a14e201cc0b7024e1384037855d007213c415c814b021a01ec154861d0b322a74518412780de02dc2ae833d024e22fc0064127807201bc2ae8635016e0cf4310812709fa0e9c0b1827f068e1bba093c33d047200341154039816e01bc2ae833d0072005445f800d09c204340a5891b153a175c4a8821511ad00e603780b70aba0cf42eb82d50b321a344088a09020e08bc09388fd00710d263f0830d0f6d08be0b1822f128d0b5603780b705aa01ec086814b04690b562ae833d02c60b5401c800b068f05a445742d58aba0cf4009800f05aa16940d98592867b10b4218853885ab13f42878620824f05240a5812684ff13f44db8620846b111c16c422f8b5e07f42c088af07f200ea115c4e1070a002c01c41b3845e08ac29d4169846208d429d410b8f3603ee40787b104fe1da205bc06f016e18742cc886a8127043c0498872816f01bc2ae80fb02d2004400a88bf021601f42d188b50c0218f429c81a7036605cc4d78049066a037c2eb86350b9e0d341a583470bca0b5c05b8498842b01844a7416980de157408585a30c3214e425883a50429042e07d806f0aba042a049c09311e5042e0b183150bae042a0b1c62105f621e429d40fb80de15740b188b501f5058e508806f0aba05a403e807f0b46180431e8539074a108402d81a7069215740b1839482d301bc2ae80fb81f605a431a8a1100de1574315803905aa122c19e800f0473092c2d285c881f701bc2ae80fb02d322fc4eb800c81b7036c0b4814c81f72844037855d0c5600e416a823906d203ec25885a5020e14ec266822b081a172a01cc039007614fa16ac4a9095a04343108369007508e6245806f0aba14fc29c85a50472080c08685d712a20b52319c619095118ae50882dd01c2003c006803b13ea2a12310c53f047214e230cc42b084e14e2300c53b085e14fa2e9c10d028e00022e8c42707b1173650b82d105b2085c53d43018ef20c043f645bb901e1fb441a87b10f561e0a180c3011069164e31985c882c7058c108821705a10f4e1e980268b0f08a42bd4585840a1ea216ec2dd021a284454e805c85bb01ec03e82dc8ae30c5c306456d849617222b2c5830a9f1b2438687490c99152636087050e861932293c03b006e11b2204c31303fa2adc557433d80fa01ec086805d01f6080c204833c8a3f09240d481e4814b029416b4513831e078a1cec46708d2144c1ce86730a2b12c438f84ac8a27119c23483690ce612c2288c46702e212a20d2c0cd0349136e1fb84ae897f003452543a3803e003451c83a2895713d40a9449b87261b72247c0750d8a24040e142ad855a165a223c9ef040501be2e9806e87030e04315874f041e232c27a860c882b0cac1d142e985d20e8c0ae801f803e043c51a43a3821a2a741d142e9865228e4195800f05d10e8e03d84f502a60b761fc80fa803f16cc0fe801f07f21602107c329041d098641f867103cf16cc5034127923627bc35c809c80df01bc497412382ca048c08e410b80f6043425684b10812254424584cd05ae049c223810b07fa0054101410b87f207fc02e406f8bc2042c1c0862b13121d3c03784f5119501be31583810c1a21dc51c832b05b9014e31780530e9e1a64130806e80a718bc029860c83c7079c0f1822b037d0d2631a85c6803b105400e410b8216201215cc635057209444a484fd029619e2085c80106920e8c0854479863e1ac21d1c7bf074613cc27a88cb063e18ac03744758016003c00686d682170d24085898886af09342e4410b8f7e0e8c23a84f309ea18ac2cd860b02160cc411685c90ada0d5a085c59b0d66042c4fb877c88eb174c49844178c5a0f3a1a4c3491009006e2a4801a803b007420b40f7808603da064c32d019111c62d580d5114a182427c86b70711105e4bd8416888f043c39b40f7892603da064c5b7019110ce27b86a2884b13bc493440b88ea240a00fc5b3003d07c627581f08237046c28441918296064200cc471003109ee243877284ab095413d43ff8bc211e21f4c07f1151008e1b38022868b0214043834486c70e441b1845d09a60fa21f3c5d1084a094a1a4c5d306910f5611c81e4874717cc404436f8f6e1e2453c887c86c30c1c142886e86930bd443b893113110976005800f0df6097403084090cb90ce63f089910f4102de05b80f08603153c3c142ef8026097425842eb860a09fa174c00b0d350b8635687ce82bb002c0ae42c5858a1754170416f82de00e2150c2a108d10b8616282e110ee1a0a170c2c50baa0b142b2895c8543119c0b882a085bf29fc41f42dd8016003c4b842c58bee001430a83cf00810a8625486cd0961098618f832112a9097621583fc8487204c437876a82731f143dd87a50f8204e43af424180fa293210fc32d0c2507c63188224837b026c46e84b1081212b20cac703151a01920c5c5b11295047e0a18612815f0fc42234005800a0104057811f09e613d42ec81bd0dd22acc529411f80820014057811f037a166c1508181957215ec26581ff0efa054e1958a1100b9047e0208115037902be00285d90cd9024e20484b08043176c3d04005800a010401080930d321ba451940ab8d3216a41948339089a1452049c04105c60104002802106520cac4aa884d1072132c4b3405386420c7c029406f8b52182a029c74f12a9008600280178f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x6463db802910861fd42a587a10fc217540028191060a149405a88f9049a064c05c85e283231edc01488430baa24a4306858f0b8214c42998871070e064c3c480ef88da119c54780ef03bd026e04d85f682e3093c1f3409b8baa00a40308077127e130c04d8317000a18bc127860f0b4e25f2061c10f01260bbc258841f0b96084410b8496813717543f5809b064e177401485ff0bb2030a04dc02900c2026a0a0c263041227bc2d485a7021a123a04dc5d90c26163c04d40c38136050451f82030226299c42b893d0bd2204c3ce87b30186106c11382ac8283210c40b87f51092080c123409b813628fc2f488130fe2151c41b409b9086205c3fa8203111d01de0308029095212b40b881910a2211b4243809b028219cc03b82090bed07d6317806103d312b450981430c12169c12e41918bee01840c8819b8c5e15c20c8c5d90baa177403084a9032212b408686d5020e21cc01481e90412066c18282cb059e09fc1f583f3004e07d4126837c840715142a587ec83eb215c2dd85250b0629b20f4c5a704fd066e0308612832316a401485d5000a0184254807f13621fbc30941198b520ca430940618baa13cc27a84df00c2130c12981190c4e29dc0b141198052175400284df09e601842618253127e06442d48118832313d427982b90016003435585e90db1018603085f6816f215c19e82590e51018626f84f509e6175403080b702c701e434c40b780c218544874079951609ba030c5d500c2018e2ec8a3280c313bc27a84f3005201843178317121e182c33889b308ea163c1c780b680c301844c3861b072617642ee81070052175400284ef09be13d4279806304c60c9c03c8591091e180c180816304a60464013416386da0ddc10a814511dd018e01485d5000a13bc26f87eb09ea13cc267819b150e058c0318253004e0dfc08c82b880c70ddc10a814512e101862ec84df09de17542ee8029000a13cc1d784f500c2098c03c848f0c06018c12981b3023309142e5406380c6085408c406189be13bc2ea85dd005200143f584f3075e13d42678a8702c6066c0308459093a064412981b300be172c4f98245049a1b143b041b389e6009c08385cb0b8e12bc30283fd05b208a415c419189ea13cc0318215028a046415c8756823313cc27a81450652029408781b280c300a427784f309ea175426f85dd0336001403082530322009c08c85cb049a0af20cdc5a903d205742a28670832313cc0838125095e029415c83fc8233094c26787eb150e058c0138119009209342e585a9001a0aa2030c029099e13bc2ea84df0fd62a1c0b1800509e60ebc27a806100c608540a2819b02320afc05481b3032225c20d9c2d305a2129c54d82028337011c15480a9154602920b1c8430d9e205c3fa88490f6e0e3c2a58611111e27140cd411982c6094c013811900aa09341ea83308233058c12981e9066204620b1c063042a05142898118828b00340fc8a3905a1046607d85ba816f152c29840298bb200a408c84710c5e132c31684ef13fe02dc08d83050c2a16ac2ea8145127e130c129857b131e1adc10885270712172c2ee832f027a158415e827b0506054e0b581530d8e17b42fe871704ad054e41883390f9d051626589ff023616ac25484ad07e2050c0ca8388816f16ac27780b7129621b41c441198bee00a42d084ef016e06cc4368389075211b4233848701ab19cc32d4029828a00a425e84df1116219428489ff02860eac17d8676805305142d5802901aa27fc08d84cb075619dc29c82fb046e15840a1832f0af616f40fa81b681ab05142d580290baa13cc27a81530dfe07bc13581190b5603541fc83ab123a19da06ac16311da08cc06a4213902e1f841b087b6828b00a42fb4119845e0124009822b0a7214ec0a284af06ca06d422c81110832177415e849d023203c20f7c62f044105be4af82e0805300a42d5801f02a6252c4ff832b0711054e27984f50711049e29480fb84261ca2037ca710bd21edc41d87a114f2001a014c5a1024e02dc03782e30656182431683170baa00a426281650ab20c140d9856100921774224887f057a025c07d821314821eda014c4a9095a21cc08382cb059e1b541c48029084e0fac2d6802702de0be2093c06f0ab213cc27a812702a624fc25081ef0e620d1e194844c83df16840c882b903de091411e80eb0a6e0daa0a9c4f509e6049c037855902a61cc448780650c5e043c1c980a507fa177410a415380de16840c882b9112a17142e18153094e0da453082d882a703ac1b584af082214dc0838941004d01be2ea8153016e06cc2d086090c2618b4317832b128e01bc31985d9128e0c14262893f02ca0d1c00880df0a7611542ee887f0326069c3b080fb04261edc05a87e08427160c109434780b6043c258841f084e14f40db8331849a172a0d9c0b704c6082419385b50806123a0a9c4f309ea137c2d08153128e18bc30285dd02d206cc168821506610cf641d852912f10cc612985ca85ab1c3c3d2422f89e613d41174153921a251a06ec013021e054c06e88730896027206dc32b021a036a15cc4f309ea003a154c00b001e00d211cc01f09561af4392810f04710906120833105f61aa213fc00d0e1508e62798896845f0eac310422b8c320da431041638b5e160201cc3810071049e00a800d075616dc4b440b78652) (ReplayFast.packedGroup 6 0x22c06b8889011b05ac4af81348117124c4f240618022046201ec01106e616a403d85d50052001425685d90c2608b419683290132116424982bf02de09041eb85ca802317740468451002100162af8004802317642ee84f309ea00f400585a90baa023449f8245014613cc27a803d001602340098347094612cc2ea84ef099e00a42248455013a004414c895b00c200144ac83d9086a022a030c1b50c91004601e808d0892004427984f50016004c1a3893f0baa13bc01480b3000a256403040b385fa09142af816904d61e9a031c32d00c502863cf87cd102a1f7c3da876d04aa2342046c4f3007a13d400585f7002600a4087839306520b4c1fe844114ee085201ec5dd0079022e4af808c807b13d42798029007a0dec3d78029007a0dd41bd85d509de16a403280a1098a24fc2518453048a07b405980b70116028e0f7862f0145022e4f9808b057e05bc122856f0346060c0ef40b78652067a059c32d035e08f2050c5a90baa02840f7862f0496028e00285c8814300f4014837500ca17dc30d85d50b5200a41bd836d09ea13cc1948145020e07e416d84c10b9a2a840d781a3143617a4538408b8926022c03bc0f5004a010c15e403d89ea13cc01e82b90d56003436c858300ed00f62ec803d0bed026e15580430a3d025e07b82bd01e900f61a385a901da00f42fb406381ba0b0a030c3df008605ba01ec5d51466175401484f309ea025c22c8061000a13bc249875908de0ca42d484cf007a02944f782d905b608540fc86a1046206cc13b843507ae0afc0f18a71013620a43b488c90fb500f62778029012e11642498759065213d427985d5007a1644161403d805213cc27a809708b201842ea83290b5200f4032814503f20b6c2e681a300dd00f601484930baa0afc2538005065216a400a836b078a0f3403181bb0822041c01e40638662144a030c5a900c625841b48060812f025c4df80a30149025e19480b1012e27c405240978162113c04f84f509e613bc01485d5094e01840028a33012e01944ac814507be0b6c2608043153229c419e809b8b0629e405040978baa28cc253801506d60e1c277832909ea13cc04b859101d201540c9809a812f0e1c2ea84ef094e02c422784f502460ca42d48029016e06ec05980970792104401ec03d004e0b342b540b78baa001427780b1089e027c19484f509e600a412480430182110401e82db098207840c9809b02e202dc4dd41718a8a0b7a04dc535013501860308649036201920a9c26905aa1eda075c0eb02d215ea09cc4f509e600342d986fe826b084c3e7411f83161054005411d84aa215c3cf411b894e29a206ec32d13f1000e42b8003027227a416340038f321d6c3c6879500061e4206ac42706d21452057c029090a124c00880dc81431e8400387b6800705541428002813720d453f8260811b1404418406380ca2a140d883cb0a7501861cd836a807b04741e940298baa00a4426809b14c500a60318061005218541e7402980c6018420b85dd013600a42ea800500c2166c031803d1252046c05083ad011a051c44440a18b3621941fb893f084a1084038408d80c2018c2cd8929023600a41508487075a0284444832d01a900f6030859b00c600f430940498a12023201ec0610b3600a42ea80050136176401e807d00c60c1408d8321027a050c19781470b7a02bc42b898f00920bfc15e8153015203c201ec06109960184031803d0136166c30986b701f900f62ea87eb0052210c3fa8817071e00f403080630052210c3fa854b0baa00142cd8535023e064c03e806100c600a4421859b096216f405783f9131e1e2402e8197134a1eda057c4b10b7a26c4198403d8baa018403180291086026c3e78831000a26ec3fa838f0a9614d40c9803d09961aaa01ec7f50a961c543a886cf0f420dcc3f088c502ee29e412481e103be00f402382ab07761a1445b87b6813701840318114811b12a405784ac80ef17640ae406380c2137c01485d509de1fac267806300ee02343de88c10bda1f02046c7f51182205a03bc7c91085018e27a84f309de133c03140718afa08442e54063803e11d433888c11365018603080630c2a01c403b83730ae204d203bc06100e212f4254888b00c61854046407180c2018c047807700c2018c2ea80710c4d01de2ea806100c61854313808f00520b1403b408f8c2a17542b8862680c7018c047806106e6026c09ac1350b4e285412e41358c621822077c49113a1026e3188570811f018403184bd0952222c316808d811a110c21f83fd0c1216a436a81430c190236316888b097a28b428d8491011901de49f84c302e101c61b981f480c701c42ea806280e3177404d8061005201c41b9862f0c1a1d3c19080a080e301dc04d8061005201c422482a080e301dc04d893f00c2050404785d900e217a42a04071805217540028061147e080c2f487f1106e1e743ee87b301f601c41268521026a05dc07741358b1e24a42e58305086a02d429783b881df14c42998387032603ba047c06100ee24fc014809b02821754259884310621fd442487e10f42152c14887b7032204d40bb883b011e061c2928789067607220a0c327028104d63f087a105221fd401488430a961c543a886cf08b6081c2ff849f0f6e06440bb808f0a460b941b886410c961a1c2ba8531071a0ed4111813509b1)) (q (ReplayFast.packedGroup 6 0x11ac0404035811a2554237800f001a002c01a80590e3500d6237800d001e002c01d8035011e024c02c8912812711141ed408f88de0034007800b011e038c23d80591365023e338836d001e003400585dd0e4a023c48985670ade1a6c47d858c811f0034007800b00761b1445c408d92aa0034007800b00761b1404684751226120437788b901c502364aa846f001a003c005803b006a1b141f084450e36220c3774081801a003c005803b006a244c38d84450abe0f8203fc8df0c3a24fc2cc881080ab015440b40798252103c1b38517004d01de1e3849a80eb000c3d687d71042166c0be40718e76000c3aa406f8bd61ee400187ac80ab1dbc02a87b680c7050c199405f8852011202ac40b10a1014e40e88250b062082024c9ef0d720b4a022c149005501063618806805713ec00184fc8053000c020401f92c61d7400187c2802f04c409782668023156429c40058196282a001c003000a19b2004c197039d001600280090022000c00b85b1041e2874465401780220024001818080271a4c2cb401189ea13cc0048003119500260018005003e19b2002c003100617a440340038052000c26f862d04d9000e008859b0006185400280130c11001600880030c2a175423c8626800700442cd80290baa0014024893f000618bc02240038bba012449f80110b36263c47e800900061754014811500aa017400b802b090a0344234402b8c260c1409e832f0e0e215c02f886900a605ac19b80bf0055017e24980a900ed015600885d5005200140018009009204542cd893f00aa263c2864055887a0fdc03840498022219400480030b36012435580fd0022000c08a4009805200445558009098a2882029c2670f6e00ae2f687a48013004403d8003095a14242cd807f00522aac0ca40038baa00a400280110b3613bc27984f50006002434c82b9128e26cc4ac802a808b093c2e4402b8012166c52c817d038617540148005128e19c4317802b06da0dec0ae85450a4605fc492858c80570034154802907be124c07182eb0c1500263178478800717740088009000624fc250825a8013002427a84f314b9000e00482fd0052000c1ba84f509e60044555859b08ae2884015816700aa04ac03284a703f61602015c01100522aac001800906ea175427a84f30b3600ac3cf87cd0fbe28ec0ca8065061e02e40628255119e1ed2015c01100522aac510805f0b36161c001845700120bf41ba837b0baa13d427984ef099e001451d85cb032a15ec0758065031e10d41e8812b061e24d40a780b9018a078442b81530f0202042398506801300a4001837506f60db427a84f309de133c2ea80050022166c2b9849f0156007c1d1811f05d208e438d848f128e09bc35589b30ce2190c332802b0cce21541738259000e16242c58117134205ec325867f06c618ea001c4f509e6175401480050022166c0228003127e04e42ec84a111fa096c2be869900ea1aac1548009042207840564003808a13d42798a5d005200445558a2109ea00440298167008a0bf427785d500aa036403180a105320bf4001809f023604aa02ac1051369014e014849308b202c43e387e6808b13d427984ef099e17540148005002202ac00f83a3023e0ae4137864305521c6c01d83dd07be10d424988c901c5004e27a84f30baa058a008c5d50022189c30a8013098a130c0298373011e01542d3804480c3039438e40558022175450f86268027175400886270c2a004c029837303d1014e2ea80110c4e13cc27a805300aa16a403c405589ea13cc2ea86270c2a014c305831f00f1004e008808f0baa0044313861509e613d4029890f00f100462ee80110baa00a4002801300aa018422884a880c318bc3b18909087a171a012c043004901562fb802900260dd41bd801100aa1d8c2d485a70962024c086827e80ab00a4009837906f61754008800504120154262893f08a60264037809701660184309406f841200a403783290d8a1abc06180de80df0824508892901bd015600882090052004c1bd836d0baa001425484ad1212109c30c810d020e10f4357841900aa1dd4030c30500c21e7c40a876d0f6a0954437406190ae042c521896d0b06090a02ac493012e0f8404f8043143628cc02a87850679011611281d2807b035425840138bee00442ec819b002600442ea8029000a018404684c5127e0504059803d008a169c06d84be808b175401480050022023449f8141007a01840098099008900f601480af0079011649f8005097e10f4198804507ba0e7c1cb803b03e628cc03782db024e0b441828524811b004c00884a9095a21cc086808d085612fa046c0290baa00140088013095a041c08688730952018425f843d07d6109c01383dd06620112030c0110baa00a40028493007a0184086832b013212c430680d50b7e0f6201ec093021e00f42584061802200a42ea80050026124c030893f0282131404640998656184a046c49302ca12fc21e83e30086023435782bd013e037c07a408d94660cf407d836f0f41018625484ad10e6043436a803d001a0ff401d82a908821c4a01ec43d0ba1004e2ea8011005201fc03d85a906e600f42628061043e028c00981bd0a2a026404b808d016700a4242839c812f05942498096814717642ea8029000a16a401e807b0022018437d84c50222035410f837302de) (q (ReplayFast.packedGroup 6 0x1c9c0208083010a02fa031c0d900c60346068872e81b3018c39781910e4601040b1875081af188c3a8406393a6018a030c0b900c1018e031873f01ae0c4404d40d780121c8415287510c6e002439085ed0e5609441aa835b1316056c221818d01bd026e39580818bda1d42031c75100121c84152804101060214031871d08fe17b439581a101c9018e31180850112026c0bd87550312141a02bc4d109aa01c2020c0090e4209e406b873f03161cbc14e82870e3a1c9c020846f08e611f439c80810e6501060c5872f050e1c9c031875500060a44391829d0e3a035c39f862901b21ce40468057065a11944c2804101b90366031807103161cbc06b873f0c52021404484d10a0d018e0c5872f01ae1cfc31480850112018c06c873880c7062c39782910e460a1c393829d0e3a035c13c80090e4201ac0348067009e012c0268057035a0edc031854b02361cca031c06700d20134035804b009e0024390818b0e5e0a1c393829d0e3a0a443918057035a0edc13c81a50352064c04685ff01ae1cfc31480850112234c3a485f10a0e26e439d84cf096602b403184ac83171d440c8872305021c9c14b871d01ae1cfc0bd8755031606260c487348317035c39f81910e460a5c38e82810e4e188c4bd809b80121c8423e809b0ade1cca04dc0090e4211cc23e873901361cca0c4c4cf09aa270a0bdc5ff02e717ac03841438c4612dc4dc40dd81ae26e439f40d784f2002439080dd0e4e0a0414582870e461c74397816104a200340c582f70ea2035c091c5e70ea9035e221863701ae0c840a140dd8246037438e412383221c8c148872f00121c8431b800d02460c443aa85f30e5505a630b87508277002439085430ab6044a06ec2970329036626a850680130024062c5e70ea100263a8899d0e9a0374311873f0c4a1cbc30a875500ce01a4026806b0096013c06283b70a9a021c04180d90e4e0a2400440358e9a120423d87330e721cd4222889109ca1abc4408373027600d206ec1950eaa019c034804d00d6012c02780c5076e26743a6854d010e020c14a85ed02d2073c395872703260c9c13b81630e5e18bc06e857082d3019c034804d00d6012c02780c5076e021c041827d0011058e1738344818b0134035804f00d2012c03380c502b3153c3a8858313a903463128750818b064406240bf817e0392062c189031e07042cc816301a2065c3a1852b0bb2228434681690af221640b98407018a22ac2e5815902f6093c1004197832e1c8a068c16303121c8c0c781c100d601a4033804f0096013406881970a9103462cc852b0bb21a3442c80c501a205620cbc18f13ba064c0bf80870106071c0e5828d052a0a4c2aa872f0e9a1c7415d8732831307040c48162831f063c0cac7230323177439a418f93a615743a6854303a101de03b85ed0fa1063605b87ca83170acc06d407780ee20220a2c3f90b0a0f1a03bc40900ee0fc41fb898b028a002a03bc8ff00ed061e1828a2482470a5414082970e421c9c38e8251063a048a0c1c6f50bb21c120c0c0030df905f600189ac82f7132c374800b062a246c16e41718ac200a20b7c563035a09ca0b5c3f1155d053648d814c814304a409280a107f2027207dc4bd021a218a03bc0fb00ed059e2bd857f08560fea0b2c2d1064a0c8c00541638b3215ea0aec15d014a12b4257842900150576086887482b305a439685ca81c7030407140f984762992071c0e30c1902f626b80bd08bd031e124807b00861a940d180c701f1001605786af000a002a045c39906ea022a04dc48d0086026c47481591306108c00540af89ee02ba0a1c143001505563168153921e030430440df8bce037c515413989d604e20a2c315128504de0a2813681bf000c06f414f8ac206b429e41458b42179c51541438c5e29220a0c4f109da002a09cc321139504d631b84e309ce023c2b6800a8263138c095412f8c5e1684331412b89060ea423340738a02140c2008072801b058431b800c824f056c28e40cb8852032a091c161054e0d6a090c09f0139047e2ea87be803f007c3e7411b891a020208cc0c10c1901de001807680ff01fc17a41158b5615e2081c1490ba5016e081805a8213042402d40d381a6016a053c0a700b502a6054805a821f043c02d40cd8c621acc0664111900e17ac3fd410b904a20c42688816820b0d24428410190621f840aa876e81fb2a744f1887a81f7081449f405580aa20c207bc003101103b61d3853881d7037c074c0030c39038e195800a81bf255c42485f5104903760a4899e819f01f403d85b8813b027402d4037819e00da06dc1610c6e0d7206cc18d0199035e125831f06b503561908753001503462e583530b8d033645e81f109d2002a065c14b005503161e08a0e818313a406040c3886200aa060c4eb001502de2ce859f001502ce19188f081630b5c1688143066902be27c800a815b1424439805a80cb07fc16b405d862a002a02dc05d00b6019400540ab8b32172c051c4050af1028608084ae81331a840f0409793160c541ac4093835a15844ee408f8b4a168c005408d85462602040c04313060334473813f0241003e017803104d21b9a006c2b71125002e006800f00161b4441780030e7a003c006800b097501662b0853e8077094431b889c806b0034007800b0dde2554237800d001e002c01d86c5006a) (ReplayFast.packedGroup 6 0x37c02a4061821a0b4c4f783f1153a0284013405b821e12ba007c81f11821fa2003c00f000e01ca00dc00f000e006a02cc00f0c75015e007800710b9013e003800f0cad013600780070ca9012e007800700d900ee00386528067001c3274031800e1902017c0b70af100b62f3806e801f01840168279005e003c376899b0e22013438486e3052a0a0436f816f0dcd00b6016802f00961be438a804d0e120e8406f402d805a1c044cd871108e60162016c6f50bb200cc36f899b0e2200c401687050aa6073c11f802f0e2a003c376804d0e12037c2af8599124500ce017800f00761bb2017c6f113361c4437a802d0066012c38285510bba1b8c01786f900ce1c0423e83bd086a018c027805b00ad019e378804b0dea1774371802f0df21c1400786ed009a1c2403381350ac2015e36f817f00ad019e378804b0dea177401786f900d2110c241800f0dda18dc026870908ce11a41d3837f00ce03bc28c845902be2762033c04d0e120e9c034844300ce1c5437a84c9097a22ac035808f0af2037a035c7150e96280c50c406980d21bd4241800f0dda18dc02687091502049c005402f93361c44017803308ee1182034c6f5009a04c438440678dea003c376804d0e1204e4272812b06e6002a031c715009a1c242cc85830e19013e00786ed13361c44018802d0b8e172c11f834f04a21b7c0e78295009e1b8a02bc99b0e2200c40168557052a0732007c99b0e22015c3738287001d01862ee86f480af266c38880610dbe0a6c37a85d90dea266c38887050aa6273402b4061809601343848715012604da02dc04d0ac21c2202cc02f0066118c32884d503021c62027c29f0512013a02bc5dd0dc501364cd804c809f1b6c04686e6809b1c4449e85450305012e2ec86f4803f007c48c85f9104901060ff81f7021203fc1f78026806b01ec03e81650161003613b827105560c6a004c5ed023d001e003899d0e99001e003873f01ae00d2003c04d009e019c034806b0096274c2a480070aa21ccc004872102f60134027806700d201ac02589d30a92001c2a88733088a150c020800d0eaa18b42e34041809a013c033806900d6012c4e98549000e15143a385a10eaa003630f80e2800f00d40688035000e035c39f400780821d5401a8615000e003411b80d4801b002439080350c2a01043aa803b0e660134027806700d201ac0258895001a226c1db83ff156101060b48035806a0134027806700d201ac0258158806b0104026804f00ce01a4035804b13a61524003819300c61c9c01a83b70632163c02b872f00b21cac0bc8265030e1d5202cc04d009e019c034806b0096274c2a48007032600d41db83190b1e018c4b28a07037d015e0208007032600d403182750e4e24441a2816303ba1caa01ac041000e064c0318727010a02242cc80350e5e244407181630e561d54038830501ba02043094035800e064c0318727008200d4395817904ca1d54182862f112900d600487210ac20944055868d0b32001c0d381ab1022262c01380350e7e015c39c80ed136e016c18a81570e96053201ac63702be173c04b8082800f001c3a8861702e5001e0048721000e158439a8997000e14ec3a8800700d601a4033804f009601342cc8564800f01640c480350e66001c240871d0e6a11bc04580610e7d020e21f800a80c3002439082b702c2094406d80611316026a030c4c70265016601a8733000e120438e808b0e7e018c393830500121c84006872f061a0c1c3aa80dd0e55001e01a873300ce01a4026806b0096013c1db854b01161cfc031872700c203143aa80dd0e5601641828307000e1cba02cc0630e4e022c39f80c50eaa016439c84e5006a1ccc2a58089010601041de8387008f23dc1334007806a01041df836d0e66022404183bd070e016439c808b0e7e018c39380090e42021400682510c6e1c7402380e703c2079404f817705621c8c00382db0e6a0d6424184670a161162030c06700d20134035804b009e016439c808b0e7e1784004872100521cec2b4854900c213942f8875480b300d4399847708b60024390808300d601a4033804f0096022402680870a92154408983bd070e0162043c0350e6611dc22d80090e42020c035806900ce013c0258089009a04ec04c83bd0a961d1c4ee88a7010e153a04cc0090e420e1c1c789eb0e8d022e02b80350e6611f44bd84cf13aa018639c80350e6601040418085011215441de8735070e119c243806108d9015e239805712f5021e2f78754806b00d406b873f00121c8401d80d0806b00d439780bf0e7e038c038875500121c842b78041010e02141a183050e6a1764072846f08fe11cc38e87390086022c00280c7049216a411e82b50131039639f81430ea1038e0318727061a058a05fc72f017e1d4206ec62d02aa243c2d380e2817f018c3938041010e02141a18973060a0c3439587550c5a243c08c4081899e1d4439f84b70a0900d63a880090e42046c38e80810e5601040418085006a02e406e80e4806b0024390811b0e3a021404480350e7e056c28380bf099e1ce44de8734806b1c742f08637031600d4091418b8e3a02fc39c8489113e24ec46f411b84a2046a06ec15b01b906260b1872e82f700ec397416380822aa20adc0090e42094423e847f0e661c7408dc2b70d49037601d873e81b3016c01340bf80c6)))) (q (q (ReplayFast.packedGroup 6 0x1ea449f80170016226442980130051005e0a581470962231c04e401380060bd400782d703ee057449f8944801f000400182f5006a000c17a800112ca000c17a80010026179c0248215001e02b426d80170166002c0a5814900cd005e26d80ad0006179c3d187e3005a20440138125013a02e40a4800b03fa0b641828a22801f000c00985e70f460bd40008049006e003c16d8017007607dc4f7809f0afa0c1404e83f7017219f400580b311f200b2024c00300ed00de00180130bce003c01b8077152900de001800105ea00d64f382ae8027000c00982f5006a0abc1f88905100d00d6000800305ea00d4059804b006e027402482c9064a015201bc00900060bd4000804b01662134430803701a61dbc005881709b611ec014404b90f62a741fb8a36806b1f843d0800100060bd408287b7006a259404e80398172288a01ac049059215ea000c00900060bd401a83f107ee15dc16c82d70d6e017407c807505b60abc0058001064a04742568129002e130401c809d013e24b401dc00304b21e8a01cc00900060bd454f80390bce05f42ef40398012064c08e88510fc228143db40358962000c17a820501fa016c49f892e8063000c17a83f9095e081449f8806803b12942bc800305ea00c408784a5021a0e0c00182f50062043c2528107085e0072018c4a5000623fc17a40298052000c17a8031021e129443d403180060bd44b28009005212cc42680130fc200c41fb88990962205c26784dd10620b043b7803311c60272019c0a9100d00c600182f5140e002a014c00305ea0fe40148031102e0fe400182f5111a133c019814b05a601e4443836a8067223400182f511fa0514061403187f200bc4468a69028100be1fc800305ea00a6086802e803b1bdc2078205004d004e00182f50026136c257805d02d5004e00e8806800f0024426876f0fc20a7440b847b0d9e000c00280130c4e20c4080810b058212e425a80bd08be2454500850701760e1c014884311820e44003843b04161a040278059033207ac0b640298b42053a009c00301ba007a004c9890026002200ec4c3127e262c10d40138baa004a00bc1290605004e01c89890bd60012007c9a9109d00160028824800f00c41d840058ff601f42fd8029104601bc01a881b00a61f5c314800505ce237c2f489571232179c02b803b003a1fa403080130e7a001c26782090f5a005c007881f13fe04541828427016a064c33b400f8a960144026804b0d121a4c26c8597111d001e002805700a61f5c0148823006a206c314806f007600743f4806105ce095c106825911be17a448c85e70d7610e408b80070066003c02882090f59004e002805700a61f5c0148823006a206c314806f007600743f4806105ce096446f85e91232179c436880b0026133c21c8117120e00ca009c8df123221b4405832b025a17a44ab85e700de014c3eb8029104608244ff87ad103e01442a5804b0026223a030c029104600d440d80530fae18a446f8919082610dc005850110da134c405405791be166c4ab401d80a61f5c173806f0052208c01a881b0c52096446f8919007600741828327065622b40e2833f051e1eb439e8151043a018c2098068803b00ec46f8957003a202c05783c2803b255c02987d70052208c01a881b0c5201bc00283b305ce095c106825911be0f0c267850108ba100400e403b92ae281c48c400591be255c48c8035103600a4411847d08fe00f43fd87e9000a1d92007c029104614b401a881b08fa0ecc26780af001e202a019c029104600d440d80530fae18a4148882105ce01ac3e188270d76207c030811501c21eb41f280910066005c1068305061200ec01883c300ae1a4c26780af086e202c1c58595083900160f3800480a7209448b88df0ff619a42ec805280c301ac3e1812f00e2133c030880b0052208c01a803d11c61f5c03687970ff62094173806b0f860c9c0378277035a1dfc2ec88eb103901c603885a1041101f62ee879680f728bc0b340758476052c218800a80e715e4020c1fd03ee010400583ed07d2036202ec31300b901c648b8824806b00d4412406f8ff6177401488230f2e0a4414085e900ea237a036c5dd0ff501ae2f6882480d3013c4bf4035806a2462028c19d0612099200bc30b002e0d0201ac8df12ae18b42cd803480670a1c12c805111f20a3c01980950cbd015602a857c80c702541334061819202ba02ac3f7001500f601e847313da181a01ec03d101617ac40b403d800620642f38816806b054c46f40298baa1fea00ac60b019615e2008c7f5106211f424f881702162a0c50085a1070e0042000c035002a043403d810300520c540008061046900a600180fb0baa040c2ee8035002a1764086863900ce0c140a5813d064a12b42de888d007a1154224805508ce018c01480cf01be0d5c2924063800614fc2af81710ec2018a02ac10d006a00542ee810300ce052c2568449111a00f4192846700a9019e086807b13de0b4c11a80a10605015601a85d5000603ec08185dd0bb204340a5813d095a223422a844900d6018a01ac5d901f6043400180e900ce12b42de89ef03ee04f40a38325062a00d417982190baa1154224857b013a11a42c78175032601ac02a85e700fe01a2035c0f501e6075c15e4069909e20f418c884480cf03a40a5814900c3113403089c080c7) (ReplayFast.packedGroup 4 0x237a009c0010006007c039857a802309c413b81b909fe07542e5400b8002002c30988de801700240008579003e15ec0fe88df0656002c1f683f500f600142f582090f6e213418b87e1050e109c18280030082011c40b826710de02e400b876e801f000400285eb003e237c2bd857903fa003c3f0801104121edc009886d0c26176c00583050f42109c01c846c8027002400080050bd6003c3f0884d11be007c00882090f6e0a1c2bd80030af201040fe8013060a0cac00583f507da01ec2ed8267148602e400bc0a70139004e00088df0c26004600088df003e15ec0fe80af018215e4214802b0656008c00285eb001e000c02082d305b6008400480050bd621343f088df0522095c0bb852b0ace0042007c001003e15ec0fe88df002602bc00740138002237c00f83170c25003e0048001000a17ac426801f11be15ec001857900820bb43d081fd001e1edc14080c1085200ac022891b05b6262c1f7812104b1003e18b8263041200fc06683510866017a001c00112ca007a000c00305ea0004007810f03fe15ec000800305ea003c087810d020e007448f8495004e002c0c2896a801f00bc000c00f0006000401885e707f212bc44682f5089a03da007c00107f212bc44680750dfd0006004800305ea000400780a505a60b5c03281f702ba)) (q (ReplayFast.packedGroup 3 0x15ec0fe80af0182005426780050bd6213440b8659140215e4214802b065607dc1f78027008a0d7c009800f1076000c367852d0032295c00387b712a6006c3b78789001204fc48d8125055e00942ef400786a209dc0068007037100462bc80090002237c00f800b002600142f58a35015e205c42680c1007a1964267800f1076000c367842900460fec015804501460cac09f891b002e28041c3801d10860044541801907221edc4a9876f00361e2402183db0926044200dc28900350076004884d000a28041c38a350a7219dc00e87b706a209c412f8214803b0024426826312a606dc3b781d903b600cc07840178c16) (q (ReplayFast.packedGroup 1 0x15e4214802b03ee0fbc0138369000a17ac007883b109a000c421853912360b6c17882af0fc21e84148856114f2095a001c0090016000446f801f0022) (ReplayFast.packedGroup 0 0xeb0002237c2cd80090016000446f801f002215ec0fe80af0182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h42 h54 h58 h59 h61 h120 h122 h126 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4117 u42 42),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1051 u69 69),(R u54 (R u6 Z1921 6) 54),(R (R Z3236 u59 59) u191 191)⟩,⟨(R u71 (R Z314 u69 69) 71),Z1379,Z2243,Z3689⟩,⟨Z610,(R Z1532 u126 126),(R Z2456 u176 176),Z3963⟩,⟨Z863,Z1743,(R (R Z2752 u113 113) u125 125),Z4040⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4135,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R u71 Z1991 71),Z3274⟩,⟨Z424,Z1403,Z2304,Z3898⟩,⟨(R u70 Z670 70),Z1570,(R u54 Z2560 54),Z3981⟩,⟨Z921,Z1780,(R u120 Z2837 120),(R Z4061 u126 126)⟩⟩,⟨⟨⟨Z163,Z4155,Z163,Z163⟩,(R Z1186 u56 56),(R u120 Z2049 120),Z3320⟩,⟨Z490,Z1426,Z2359,Z3925⟩,⟨(R u71 Z723 71),(R Z1610 u160 160),(R (R Z2646 u113 113) u123 123),Z4000⟩,⟨Z951,Z1826,(R u120 Z2894 120),Z4080⟩⟩,⟨⟨(R u70 Z278 70),(R Z1316 u89 89),(R (R (R Z2194 u41 41) u59 59) u171 171),Z3390⟩,⟨Z527,Z1488,Z2412,Z3946⟩,⟨Z784,(R u1 Z1644 1),(R u120 Z2680 120),Z4020⟩,⟨Z1000,Z1850,Z3052,(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4122 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1069 6),(R u70 Z1940 70),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 (R u6 Z319 6) 7),Z1384,Z2254,Z3754⟩,⟨Z618,Z1539,(R Z2461 u176 176),Z3967⟩,⟨Z892,Z1748,(R u54 Z2770 54),(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4140,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1139 71),(R u71 Z1999 71),Z3283⟩,⟨Z451,Z1408,(R (R Z2323 u105 105) u125 125),Z3906⟩,⟨(R u70 Z679 70),Z1575,Z2583,Z3986⟩,⟨Z929,Z1789,(R u120 Z2841 120),(R Z4066 u42 42)⟩⟩,⟨⟨⟨Z190,(R Z4160 u126 126),Z190,Z190⟩,(R u120 Z1196 120),(R u122 Z2155 122),Z3355⟩,⟨Z506,Z1456,Z2368,Z3929⟩,⟨(R u71 Z730 71),Z1617,Z2651,Z4005⟩,⟨(R Z973 u148 148),Z1832,(R u120 (R Z2907 u118 118) 120),Z4084⟩⟩,⟨⟨(R u7 Z286 7),(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R Z2219 u105 105) u123 123),Z3417⟩,⟨Z556,Z1500,Z2416,Z3950⟩,⟨Z791,(R u65 Z1679 65),(R u120 Z2686 120),Z4025⟩,⟨Z1004,(R Z1876 u5 5),(R u61 (R u57 Z3110 57) 61),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R Z1952 u118 118),(R Z3262 u123 123)⟩,⟨(R u71 (R u70 Z345 70) 71),Z1388,Z2262,Z3823⟩,⟨(R Z627 u69 69),Z1561,Z2468,Z3973⟩,⟨Z897,Z1760,Z2817,Z4050⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4145 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),(R u71 Z2004 71),Z3300⟩,⟨Z460,Z1412,(R (R Z2328 u105 105) u125 125),Z3914⟩,⟨(R u7 Z694 7),Z1581,(R (R (R Z2615 u49 49) u59 59) u179 179),Z3990⟩,⟨Z937,Z1798,Z2846,Z4070⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z4167 u126 126),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u120 Z1207 120),(R u122 Z2160 122),Z3376⟩,⟨Z513,(R (R Z1476 u89 89) u125 125),Z2383,(R Z3936 u126 126)⟩,⟨Z749,Z1626,Z2661,(R Z4011 u126 126)⟩,⟨(R Z977 u148 148),Z1838,(R u120 (R Z2911 u118 118) 120),Z4089⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1371 u89 89) u123 123),Z2228,Z3505⟩,⟨Z574,Z1510,Z2421,Z3955⟩,⟨(R u65 Z824 65),Z1705,Z2697,Z4032⟩,⟨Z1034,Z1886,(R u61 (R u57 Z3117 57) 61),Z4108⟩⟩⟩,⟨⟨⟨⟨Z35,Z4131,Z35,Z35⟩,(R u70 Z1100 70),(R u7 Z1977 7),Z3267⟩,⟨(R u65 Z399 65),Z1392,Z2271,Z3866⟩,⟨(R u70 Z661 70),Z1565,Z2484,Z3977⟩,⟨Z911,Z1774,(R u120 Z2833 120),Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4150,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),Z2022,(R Z3313 u126 126)⟩,⟨Z474,Z1419,Z2333,Z3920⟩,⟨(R u71 Z714 71),Z1587,(R (R Z2641 u113 113) u123 123),Z3995⟩,⟨Z947,(R Z1820 u164 164),Z2858,Z4076⟩⟩,⟨⟨(R u70 Z274 70),(R (R (R Z1292 u25 25) u58 58) u154 154),(R Z2165 u105 105),Z3384⟩,⟨Z522,(R (R Z1480 u89 89) u125 125),Z2408,Z3942⟩,⟨Z771,Z1637,(R u120 Z2674 120),Z4015⟩,⟨Z986,Z1846,(R u122 (R u121 Z2980 121) 122),Z4094⟩⟩,⟨⟨(R u71 Z310 71),Z1375,Z2232,Z3635⟩,⟨Z578,Z1519,Z2427,Z3959⟩,⟨Z849,Z1730,(R (R (R Z2747 u113 113) u118 118) u125 125),Z4036⟩,⟨Z1041,Z1895,(R u61 (R u57 Z3124 57) 61),(R Z4113 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4118 u42 42),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1053 u69 69),(R u54 (R u6 Z1924 6) 54),Z3245⟩,⟨(R u7 (R u6 Z316 6) 7),Z1380,Z2250,Z3690⟩,⟨Z612,(R Z1533 u126 126),(R Z2458 u176 176),Z3964⟩,⟨Z872,Z1744,(R u54 Z2758 54),Z4041⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4137,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1127 7),(R u71 Z1993 71),Z3276⟩,⟨Z433,Z1404,Z2306,Z3901⟩,⟨(R u70 Z673 70),Z1571,(R (R (R Z2565 u49 49) u58 58) u178 178),Z3983⟩,⟨Z925,Z1783,(R u120 Z2838 120),Z4062⟩⟩,⟨⟨⟨Z187,(R Z4156 u126 126),Z187,Z187⟩,Z1190,(R u120 Z2051 120),Z3328⟩,⟨Z493,Z1427,Z2360,Z3926⟩,⟨(R u71 Z726 71),(R Z1612 u160 160),Z2647,Z4001⟩,⟨Z952,Z1828,(R u120 Z2902 120),Z4081⟩⟩,⟨⟨(R u70 Z279 70),Z1322,(R (R Z2195 u59 59) u171 171),Z3412⟩,⟨(R Z550 u140 140),Z1492,Z2413,Z3947⟩,⟨Z786,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2683,Z4022⟩,⟨Z1001,Z1851,(R u122 Z3094 122),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),(R u70 Z1944 70),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1385,Z2256,Z3756⟩,⟨Z619,Z1540,Z2465,Z3968⟩,⟨Z894,Z1751,(R u54 Z2771 54),Z4047⟩⟩,⟨⟨⟨Z88,Z4141,Z88,Z88⟩,(R u71 Z1142 71),(R u71 Z2000 71),(R u120 Z3295 120)⟩,⟨Z453,Z1409,(R Z2324 u105 105),Z3908⟩,⟨Z682,Z1576,(R (R Z2590 u113 113) u118 118),Z3987⟩,⟨Z931,Z1794,Z2843,Z4067⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4161,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u120 Z1198 120),Z2156,Z3372⟩,⟨Z507,Z1457,(R Z2379 u126 126),Z3930⟩,⟨(R u71 Z732 71),Z1618,Z2655,Z4006⟩,⟨(R Z974 u148 148),Z1833,(R u120 (R Z2908 u118 118) 120),Z4085⟩⟩,⟨⟨(R u7 Z287 7),Z1353,(R (R Z2220 u105 105) u123 123),Z3441⟩,⟨Z559,Z1505,Z2418,Z3952⟩,⟨(R u1 Z795 1),(R (R Z1687 u105 105) u113 113),(R u120 Z2690 120),Z4027⟩,⟨Z1005,Z1880,(R u61 (R u57 Z3111 57) 61),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),Z1958,(R (R Z3263 u123 123) u125 125)⟩,⟨Z368,Z1389,Z2264,Z3824⟩,⟨(R Z628 u69 69),Z1562,Z2470,Z3974⟩,⟨Z898,Z1763,Z2818,(R Z4052 u42 42)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4146,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),Z2005,(R u120 Z3307 120)⟩,⟨Z463,Z1413,Z2329,Z3916⟩,⟨(R u7 Z703 7),Z1584,(R (R (R Z2616 u49 49) u59 59) u179 179),Z3991⟩,⟨Z939,Z1799,Z2847,Z4072⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1210,Z2161,Z3378⟩,⟨Z516,(R (R Z1477 u89 89) u125 125),Z2387,Z3937⟩,⟨Z755,Z1628,Z2662,(R Z4012 u126 126)⟩,⟨Z981,Z1839,(R u122 (R u121 Z2974 121) 122),(R Z4091 u42 42)⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1372 u89 89) u123 123),Z2229,Z3545⟩,⟨Z575,Z1512,Z2422,Z3956⟩,⟨(R u65 Z830 65),(R Z1715 u42 42),Z2700,Z4033⟩,⟨Z1035,Z1889,(R u61 (R u57 Z3118 57) 61),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4132,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1105 u118 118),(R u7 Z1978 7),Z3268⟩,⟨(R u65 Z405 65),Z1393,Z2272,Z3868⟩,⟨(R u70 Z664 70),Z1566,Z2485,Z3978⟩,⟨Z913,Z1775,(R u120 Z2834 120),Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4151 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),(R Z2034 u56 56),Z3317⟩,⟨Z478,Z1420,Z2343,Z3921⟩,⟨(R u71 Z717 71),Z1589,(R (R Z2642 u113 113) u123 123),Z3997⟩,⟨Z948,(R Z1823 u164 164),(R u120 Z2890 120),Z4077⟩⟩,⟨⟨(R u70 Z275 70),(R (R (R Z1293 u25 25) u58 58) u154 154),Z2170,Z3385⟩,⟨Z524,Z1481,Z2409,Z3943⟩,⟨Z775,Z1638,Z2677,Z4016⟩,⟨Z987,Z1847,(R u122 (R u121 Z2981 121) 122),Z4095⟩⟩,⟨⟨(R u71 Z311 71),Z1376,Z2233,Z3641⟩,⟨Z579,Z1528,Z2430,Z3960⟩,⟨Z854,Z1733,(R (R (R Z2748 u113 113) u118 118) u125 125),(R Z4037 u42 42)⟩,⟨Z1043,(R Z1900 u69 69),(R u61 (R u54 Z3166 54) 61),(R Z4114 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4120 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1056 u69 69),(R u70 Z1935 70),Z3247⟩,⟨(R u7 (R u6 Z317 6) 7),Z1381,Z2251,Z3696⟩,⟨Z613,Z1534,(R Z2459 u176 176),Z3965⟩,⟨Z882,Z1745,(R u54 Z2759 54),Z4042⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4138 u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1129 7),(R u71 Z1994 71),Z3277⟩,⟨(R Z443 u42 42),Z1406,Z2311,Z3902⟩,⟨(R u70 Z676 70),Z1572,(R u122 Z2581 122),Z3984⟩,⟨Z926,Z1784,(R u120 Z2839 120),Z4063⟩⟩,⟨⟨⟨Z188,Z4157,Z188,Z188⟩,(R u120 Z1193 120),(R u120 Z2054 120),Z3351⟩,⟨Z503,Z1428,Z2362,Z3927⟩,⟨(R u71 Z727 71),(R Z1613 u160 160),Z2649,Z4002⟩,⟨Z958,Z1830,(R u120 Z2903 120),Z4082⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z1344 u25 25) u59 59) u155 155),Z2214,Z3413⟩,⟨(R Z552 u140 140),Z1493,Z2414,Z3948⟩,⟨Z789,(R u65 Z1670 65),(R u120 Z2684 120),Z4023⟩,⟨Z1002,Z1852,(R Z3103 u123 123),(R Z4102 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u54 (R u6 Z1076 6) 54),(R u70 Z1946 70),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 (R u70 Z343 70) 71),Z1386,Z2258,Z3817⟩,⟨Z622,Z1541,Z2466,Z3969⟩,⟨Z895,Z1752,(R (R u54 Z2777 54) u56 56),Z4048⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4142,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),(R u71 Z2002 71),(R u120 Z3298 120)⟩,⟨Z454,Z1410,(R (R Z2325 u105 105) u125 125),Z3910⟩,⟨Z686,Z1578,Z2594,Z3988⟩,⟨Z933,Z1795,Z2844,Z4068⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4165 u126 126),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u120 Z1202 120),(R u122 Z2157 122),Z3373⟩,⟨Z510,Z1462,(R Z2381 u126 126),Z3934⟩,⟨Z735,Z1621,Z2656,Z4009⟩,⟨(R Z975 u148 148),Z1834,(R u120 (R Z2909 u118 118) 120),Z4087⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1365,(R (R Z2222 u105 105) u123 123),Z3500⟩,⟨Z560,Z1508,Z2419,Z3953⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1693,(R u120 Z2691 120),Z4029⟩,⟨Z1031,Z1881,(R u61 (R u57 Z3112 57) 61),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4129,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),(R u7 Z1965 7),Z3264⟩,⟨(R u1 Z370 1),Z1390,Z2265,Z3825⟩,⟨(R u6 Z650 6),Z1563,Z2482,(R Z3975 u126 126)⟩,⟨Z905,Z1768,(R Z2828 u56 56),Z4053⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4147,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),Z2011,(R u120 Z3308 120)⟩,⟨Z468,Z1415,Z2331,(R Z3917 u42 42)⟩,⟨(R u7 Z704 7),Z1585,(R (R (R Z2618 u49 49) u59 59) u179 179),(R Z3993 u42 42)⟩,⟨Z942,Z1800,Z2849,Z4074⟩⟩,⟨⟨(R u70 Z271 70),Z1269,(R u122 Z2162 122),Z3380⟩,⟨Z519,(R Z1478 u125 125),Z2388,Z3938⟩,⟨Z758,Z1635,Z2663,Z4013⟩,⟨Z982,Z1841,(R u122 (R u121 Z2975 121) 122),Z4092⟩⟩,⟨⟨(R u71 Z308 71),(R Z1373 u123 123),Z2230,Z3602⟩,⟨Z576,Z1513,Z2424,(R Z3957 u42 42)⟩,⟨(R (R Z840 u89 89) u113 113),Z1721,(R u61 (R u54 Z2702 54) 61),Z4034⟩,⟨Z1037,Z1890,(R u61 (R u57 Z3122 57) 61),(R Z4111 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4133,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1116 7),(R Z1979 u167 167),Z3270⟩,⟨(R (R Z417 u89 89) u105 105),Z1394,Z2274,Z3896⟩,⟨(R u70 Z667 70),Z1567,Z2486,Z3979⟩,⟨Z916,Z1777,(R u120 Z2835 120),Z4058⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1158,(R u120 Z2043 120),Z3318⟩,⟨Z481,Z1423,Z2356,Z3922⟩,⟨(R u71 Z720 71),Z1590,(R Z2643 u113 113),Z3998⟩,⟨Z949,(R Z1824 u164 164),(R u120 Z2891 120),Z4078⟩⟩,⟨⟨(R u70 Z276 70),(R (R Z1295 u58 58) u154 154),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3386⟩,⟨Z525,Z1482,Z2410,Z3944⟩,⟨Z777,Z1639,(R u120 Z2678 120),Z4017⟩,⟨Z998,Z1848,(R u122 (R u121 Z2982 121) 122),Z4097⟩⟩,⟨⟨(R u71 Z312 71),Z1377,Z2240,Z3645⟩,⟨(R Z602 u5 5),(R Z1529 u126 126),Z2433,Z3961⟩,⟨Z856,Z1741,(R (R Z2750 u118 118) u125 125),Z4038⟩,⟨Z1045,(R Z1901 u69 69),(R u61 (R u54 Z3167 54) 61),(R Z4115 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4121 u42 42) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1057,(R u70 Z1938 70),Z3257⟩,⟨(R u7 (R u6 Z318 6) 7),Z1382,Z2253,Z3752⟩,⟨Z616,Z1535,(R Z2460 u176 176),Z3966⟩,⟨Z884,Z1746,(R u54 Z2760 54),Z4043⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4139,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1130 7),(R u71 Z1997 71),Z3280⟩,⟨Z448,Z1407,Z2317,Z3904⟩,⟨(R u70 Z677 70),Z1573,(R u122 Z2582 122),Z3985⟩,⟨Z928,Z1786,(R u120 Z2840 120),Z4064⟩⟩,⟨⟨⟨Z189,Z4159,Z189,Z189⟩,Z1194,Z2059,Z3353⟩,⟨Z504,(R (R Z1449 u25 25) u157 157),Z2366,Z3928⟩,⟨(R u71 Z729 71),Z1615,Z2650,Z4003⟩,⟨(R Z972 u148 148),Z1831,(R u120 (R Z2906 u118 118) 120),Z4083⟩⟩,⟨⟨(R u7 Z285 7),(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R Z2217 u105 105) u123 123),Z3415⟩,⟨(R Z553 u140 140),Z1494,Z2415,Z3949⟩,⟨Z790,(R u65 Z1673 65),(R u120 Z2685 120),Z4024⟩,⟨Z1003,Z1858,(R u61 (R u57 Z3106 57) 61),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u54 (R u6 Z1077 6) 54),(R u70 Z1949 70),(R Z3261 u125 125)⟩,⟨(R u71 (R u70 Z344 70) 71),Z1387,Z2260,Z3820⟩,⟨Z625,Z1547,Z2467,Z3970⟩,⟨Z896,Z1754,Z2806,Z4049⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4144,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1146 71),(R u71 Z2003 71),(R u120 Z3299 120)⟩,⟨Z459,Z1411,(R (R Z2327 u105 105) u125 125),Z3912⟩,⟨(R u7 Z691 7),Z1579,Z2613,Z3989⟩,⟨Z935,Z1797,Z2845,Z4069⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4166,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u120 Z1204 120),(R u122 Z2159 122),Z3375⟩,⟨Z512,Z1468,Z2382,(R Z3935 u126 126)⟩,⟨Z739,Z1622,Z2657,Z4010⟩,⟨(R Z976 u148 148),Z1837,(R u120 Z2910 120),(R Z4088 u126 126)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1370 u89 89) u123 123),Z2223,Z3501⟩,⟨Z563,Z1509,Z2420,Z3954⟩,⟨(R u65 Z821 65),Z1696,(R u120 Z2692 120),(R Z4030 u126 126)⟩,⟨Z1032,Z1884,(R u61 (R u57 Z3116 57) 61),Z4107⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4130 u126 126),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1097 70),(R u7 Z1967 7),Z3265⟩,⟨(R u65 Z396 65),Z1391,Z2269,Z3854⟩,⟨(R u6 Z651 6),Z1564,Z2483,(R Z3976 u126 126)⟩,⟨Z907,Z1773,(R Z2830 u56 56),Z4054⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4148,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),Z2016,(R u120 Z3310 120)⟩,⟨Z472,Z1418,Z2332,(R Z3918 u42 42)⟩,⟨(R u7 Z706 7),Z1586,Z2630,(R Z3994 u42 42)⟩,⟨Z945,Z1801,Z2850,(R Z4075 u126 126)⟩⟩,⟨⟨(R u70 Z272 70),(R (R (R Z1291 u25 25) u58 58) u154 154),(R u122 Z2163 122),Z3382⟩,⟨Z521,(R (R Z1479 u89 89) u125 125),Z2395,Z3941⟩,⟨Z768,Z1636,Z2667,Z4014⟩,⟨Z985,Z1843,(R u122 (R u121 Z2976 121) 122),Z4093⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1374 u89 89) u123 123),Z2231,Z3613⟩,⟨Z577,Z1518,Z2425,(R Z3958 u42 42)⟩,⟨Z845,Z1724,Z2742,Z4035⟩,⟨Z1039,Z1892,(R u61 (R u57 Z3123 57) 61),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4134,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1118 7),(R u71 Z1988 71),Z3271⟩,⟨Z421,Z1395,Z2276,Z3897⟩,⟨(R u70 Z668 70),Z1569,Z2487,Z3980⟩,⟨Z919,Z1778,(R u120 Z2836 120),Z4060⟩⟩,⟨⟨⟨Z162,Z4153,Z162,Z162⟩,Z1163,(R u120 Z2045 120),Z3319⟩,⟨Z484,Z1424,Z2357,Z3924⟩,⟨(R u71 Z721 71),(R Z1609 u160 160),(R (R Z2644 u113 113) u123 123),Z3999⟩,⟨Z950,(R Z1825 u164 164),(R u120 Z2893 120),(R Z4079 u42 42)⟩⟩,⟨⟨(R u70 Z277 70),(R u122 Z1308 122),(R (R (R Z2193 u41 41) u59 59) u171 171),Z3388⟩,⟨Z526,Z1485,Z2411,Z3945⟩,⟨Z781,Z1640,(R u120 Z2679 120),Z4018⟩,⟨Z999,Z1849,(R (R u122 Z2998 122) u126 126),Z4099⟩⟩,⟨⟨(R u71 Z313 71),Z1378,Z2242,Z3661⟩,⟨Z609,(R Z1530 u126 126),Z2435,Z3962⟩,⟨Z860,Z1742,(R (R (R Z2751 u113 113) u118 118) u125 125),Z4039⟩,⟨Z1048,(R u6 Z1918 6),Z3211,(R Z4116 u42 42)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)
