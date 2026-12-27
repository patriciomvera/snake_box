import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2477944 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 141304358904033) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 131951596797976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823216705583) (lf 15772459235)) (node (node (lf 12013756563) (lf 3277089) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (lf 1044953874766045380) (lf 1630370142566047786)) (node (node (lf 120409073885339) (lf 3440993) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 14564237461) (lf 16175194347)) (node (node (lf 106113677910169) (lf 12483338298) (lf 106113677910169) (lf 106113677910169)) (lf 94905178124558541550600218) (lf 15101305037) (lf 1693419987324829752))) (node (node (node (lf 7379382255801213173892) (lf 9482770506746634698944) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 130307766132901)) (node (node (lf 1237015) (lf 3457325) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 7315529805) (lf 1941613)) (node (node (lf 6241361941) (lf 3309933) (lf 6241361941) (lf 6241361941)) (lf 104465954128022) (lf 15101272217) (lf 9372026984762365821102)) (node (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (lf 855786745484361882) (lf 69825364451359) (lf 8523833435))) (node (node (node (lf 1679517) (lf 3260681) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421857) (lf 15973761190)) (node (node (lf 84628054252200188107210772) (lf 3522875) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030833321) (lf 14966972619) (lf 68726792429613)) (node (node (lf 4228128799) (lf 3424627) (lf 4228128799) (lf 4228128799)) (lf 12953526453) (lf 122610379350227) (lf 132507192107217)) (node (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 53332690051153) (lf 139104127525053))) (node (node (node (lf 927837191354318982) (lf 3277077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 15302459492) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595545776) (lf 15638012073)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824099) (lf 132506252353741) (lf 139104396091565)) (node (node (lf 14966579351) (lf 3473789) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 53332555816989) (lf 1007735)) (node (node (lf 11342766243) (lf 16107315312) (lf 11342766243) (lf 11342766243)) (lf 139101174472877) (lf 123710025179297) (lf 141304358887647)))) (node (node (node (node (lf 1335443) (lf 141304224751841) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678565896) (lf 98967321215016) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12953575611) (lf 15772442787)) (node (node (lf 29139004497941) (lf 3211559) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 1044953874766045320) (lf 130307900334283)) (node (node (lf 120409073868947) (lf 3539297) (lf 120409073868947) (lf 120409073868947)) (lf 828761849185206420) (lf 118761350267028) (lf 17114734831)) (node (node (lf 123705863938201) (lf 15033475168) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559963) (lf 139103322218653) (lf 136904835801273))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 1342104577880981547) (lf 123157382692916) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9371810785588751483038) (lf 1062977070778040484)) (node (node (lf 10268893331) (lf 3309873) (lf 10268893331) (lf 10268893331)) (lf 35737416605737) (lf 14832738507) (lf 62129722712109)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 136904298930377) (lf 62129856946225)) (node (node (lf 15235113123) (lf 15033491552) (lf 15235113123) (lf 15235113123)) (lf 35738222026781) (lf 123710025195679) (lf 8255135803))) (node (node (node (lf 385041) (lf 3260685) (lf 385041) (lf 385041)) (node (lf 1053944579064422562) (lf 139650460008506) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691323553) (lf 66527500738601)) (node (node (lf 84122774184073) (lf 3309887) (lf 84122774184073) (lf 84122774184073)) (lf 8855234388183685070992) (lf 1712209) (lf 139104396091627)) (node (node (lf 6375596059) (lf 3408249) (lf 6375596059) (lf 6375596059)) (lf 12953526441) (lf 121510733439131) (lf 141303419347177)) (node (node (lf 125905692598437) (lf 12886089792) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187765) (lf 53332555800657) (lf 1153060608667254972))) (node (node (node (lf 401425) (lf 3277079) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 16913072252) (lf 11879686309) (lf 11879686309)) (lf 9445602263833815416992) (lf 136904835899593)) (node (node (lf 7969822190145161560200) (lf 3227993) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638579237) (lf 8855446076609906966672) (lf 9298240007368016167084)) (node (node (lf 35736342749209) (lf 3383707) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405299277976) (lf 68725987057693) (lf 1859795)) (node (node (lf 11745419427) (lf 16912621692) (lf 11745419427) (lf 11745419427)) (lf 7084401006900703232156) (lf 141302345474265) (lf 140754603065566)))) (node (node (node (node (lf 1351813) (lf 141304224555201) (lf 1351813) (lf 1351813)) (node (lf 101716705222821) (lf 119858042454056) (lf 101716705222821) (lf 101716705222821)) (lf 12953575599) (lf 1603340847951945764)) (node (node (lf 99516339626131) (lf 3408169) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 131957099724906) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 131407411962027)) (node (node (lf 1286173) (lf 3457381) (lf 1286173) (lf 1286173)) (lf 12416606375) (lf 1777753) (lf 140203907735727)) (node (node (lf 8264866511433774596240) (lf 16644087928) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911276715) (lf 1826911) (lf 136904768684216))) (node (node (node (lf 1207006484530167824) (lf 3449251) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 129204361732267) (lf 136351522422836) (lf 129204361732267) (lf 129204361732267)) (lf 96716463925156082222497824) (lf 16040927459)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (lf 91882494582086001678942224) (lf 15906513101) (lf 68726792478797)) (node (node (lf 14832378013) (lf 3408241) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 1117015867454455960) (lf 62129722499121)) (node (node (lf 55528357437477) (lf 16644104312) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860085) (lf 140202699612319) (lf 1711436586065690716))) (node (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 125357211287616) (lf 7315234859) (lf 7315234859)) (lf 106115557171361) (lf 16712016101)) (node (node (lf 119307280507017) (lf 3440961) (lf 119307280507017) (lf 119307280507017)) (lf 3959857203) (lf 114912858317001) (lf 130307900350669)) (node (node (lf 10805829787) (lf 3506553) (lf 10805829787) (lf 10805829787)) (lf 16711622825) (lf 999920078253867210) (lf 141303419314353)) (node (node (lf 8412490009117514285188) (lf 14630920282) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 12986944728738600517664) (lf 69827243532351))) (node (node (node (lf 1450129) (lf 3490073) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 128657491050586) (lf 15906218149) (lf 15906218149)) (lf 15369609413) (lf 136905372803241)) (node (node (lf 50031738740763) (lf 3490139) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608782356) (lf 14832836819) (lf 9298240007367613317292)) (node (node (lf 53328528777241) (lf 3506559) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399003) (lf 123709890977997) (lf 8523817079)) (node (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (lf 9298010295745849426076) (lf 141302345441489) (lf 140203706269886)))) (node (node (node (node (lf 1368199) (lf 141303419248833) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117023) (lf 128108474425541)) (node (node (lf 10537345173) (lf 3522857) (lf 10537345173) (lf 10537345173)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 128657491853515) (lf 1071986469458690218)) (node (node (lf 2214830101) (lf 3359083) (lf 2214830101) (lf 2214830101)) (lf 12819259559) (lf 66526963769369) (lf 140203773485263)) (node (node (lf 11208532131) (lf 1187975) (lf 11208532131) (lf 11208532131)) (lf 855787295844221098) (lf 8523620447) (lf 8389615723))) (node (node (node (lf 1286277) (lf 3383707) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 13423296570) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 15973810402)) (node (node (lf 18143619751945) (lf 3359035) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783081) (lf 8707854109071898132676) (lf 62129722662957)) (node (node (lf 8117414157133615939732) (lf 3506545) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023593) (lf 12765696389844770185242) (lf 13577312605488510795824)) (node (node (lf 1315106069726691365) (lf 10201735192) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 35738221977629) (lf 1144037465621381278) (lf 1711436585126035516))) (node (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 138551351017536) (lf 4094009381) (lf 4094009381)) (lf 141300197728417) (lf 16175145161)) (node (node (lf 101715094446217) (lf 3547567) (lf 101715094446217) (lf 101715094446217)) (lf 12148170899) (lf 132505178595529) (lf 139104396091621)) (node (node (lf 10671579287) (lf 3375485) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 999919527894007962) (lf 8892402629997261095088)) (node (node (lf 1368103) (lf 15302008932) (lf 1368103) (lf 1368103)) (lf 139100906021021) (lf 123710025212121) (lf 14093884496544902398014))) (node (node (node (lf 12013707411) (lf 3277083) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (lf 114912455598217) (lf 1925227)) (node (node (lf 102815008792731) (lf 3342685) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 14832787605) (lf 69826572574767)) (node (node (lf 87046200935750735069642768) (lf 1187973) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576115739) (lf 16980353243) (lf 1693419988264484952)) (node (node (lf 57727649128485) (lf 119856968712216) (lf 57727649128485) (lf 57727649128485)) (lf 35738356244511) (lf 9445746397716005126304) (lf 141304359002305))))) (node (node (node (node (node (lf 1335429) (lf 141304358904001) (lf 1335429) (lf 1335429)) (node (lf 89464347790445215167578120) (lf 136349643374616) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 69823216705567) (lf 15369789603)) (node (node (lf 14161240211) (lf 3293473) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 972891882211803272) (lf 1630370142700265514)) (node (node (lf 102815008776339) (lf 3473761) (lf 102815008776339) (lf 102815008776339)) (lf 6936804533563976614036) (lf 14832672917) (lf 140203907735787)) (node (node (lf 123705863954585) (lf 12885991488) (lf 123705863954585) (lf 123705863954585)) (lf 94905178115550791936065562) (lf 16980386013) (lf 141303956185305))) (node (node (node (lf 7379454313395251101828) (lf 9482770504547611443392) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 128108474179749)) (node (node (lf 2080579607) (lf 3522861) (lf 2080579607) (lf 2080579607)) (node (lf 35737416622121) (lf 139654889193596) (lf 35737416622121) (lf 35737416622121)) (lf 7315628109) (lf 62129722712165)) (node (node (lf 6241624093) (lf 3342701) (lf 6241624093) (lf 6241624093)) (lf 101167016493206) (lf 16711885001) (lf 1974385)) (node (node (lf 12013854883) (lf 12886007872) (lf 12013854883) (lf 12013854883)) (lf 1548349) (lf 8523603999) (lf 8523833403))) (node (node (node (lf 1679533) (lf 3178765) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 131953878499386) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744829) (lf 1908841)) (node (node (lf 84628054252200188107210760) (lf 3178813) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132504104607917) (lf 16040714443) (lf 110016382146554406048989228)) (node (node (lf 6375612447) (lf 3506547) (lf 6375612447) (lf 6375612447)) (lf 12416622761) (lf 122610379350219) (lf 132507192107185)) (node (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 53332690051105) (lf 140754468831452))) (node (node (node (lf 1187857) (lf 3293461) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 15705112682) (lf 11611234469) (lf 11611234469)) (lf 9445602264933595545760) (lf 136905372803301)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824083) (lf 132506252353737) (lf 139104127590605)) (node (node (lf 14966841503) (lf 3506557) (lf 14966841503) (lf 14966841503)) (lf 136902151184553) (lf 68725718605901) (lf 974899)) (node (node (lf 11745435815) (lf 16643981329) (lf 11745435815) (lf 11745435815)) (lf 139101174472861) (lf 123710025113761) (lf 141304358887615)))) (node (node (node (node (lf 89070240841860) (lf 141304224751809) (lf 89070240841860) (lf 89070240841860)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405487) (lf 1876069)) (node (node (lf 151734483877909) (lf 3227943) (lf 151734483877909) (lf 151734483877909)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (lf 8560262142083443753096) (lf 130307900334251)) (node (node (lf 837756402579759250) (lf 3375461) (lf 837756402579759250) (lf 837756402579759250)) (lf 846776247694688404) (lf 120960373522580) (lf 16175194319)) (node (node (lf 123708011454621) (lf 15301910628) (lf 123708011454621) (lf 123708011454621)) (lf 103916399648939) (lf 16980353229) (lf 140754200363224))) (node (node (node (lf 368669) (lf 3285391) (lf 368669) (lf 368669)) (node (lf 1342130966160048171) (lf 125356405981236) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1581121) (lf 1044961022799544484)) (node (node (lf 10671562903) (lf 3375413) (lf 10671562903) (lf 10671562903)) (lf 62126769446957) (lf 15906480331) (lf 68726792478821)) (node (node (lf 14832345243) (lf 3309935) (lf 14832345243) (lf 14832345243)) (lf 35737953542185) (lf 123709622395033) (lf 62129856913489)) (node (node (lf 8338730055520019054755) (lf 15301927012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311931) (lf 140202833862863) (lf 2072701))) (node (node (node (lf 385055) (lf 3293453) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 13423345728) (lf 1417261) (lf 1417261)) (lf 141300197744817) (lf 66528037642281)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (lf 8855301943827497320592) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 4228112407) (lf 3424633) (lf 4228112407) (lf 4228112407)) (lf 12953526425) (lf 121510733373595) (lf 132507057856689)) (node (node (lf 125906229469349) (lf 1638417) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187757) (lf 53332555735073) (lf 139104060407996))) (node (node (node (lf 663569) (lf 3375385) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 17047289982) (lf 12685025453) (lf 12685025453)) (lf 13758963909) (lf 136904835899561)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 1794259) (lf 8855504637150434525356)) (node (node (lf 53328528793625) (lf 3408255) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 12839366271999406604316) (lf 1859763)) (node (node (lf 11745419427) (lf 17046683665) (lf 11745419427) (lf 11745419427)) (lf 9298023808194401697964) (lf 141302345474257) (lf 140754603065534)))) (node (node (node (node (lf 1613957) (lf 141303956250849) (lf 1613957) (lf 1613957)) (node (lf 128104984289445) (lf 123156577386536) (lf 128104984289445) (lf 128104984289445)) (lf 12953575583) (lf 1603340847951945764)) (node (node (lf 10537312403) (lf 3424553) (lf 10537312403) (lf 10537312403)) (node (lf 11745452199) (lf 136355146301546) (lf 11745452199) (lf 11745452199)) (lf 129207314800843) (lf 131407411765419)) (node (node (lf 2214830107) (lf 3506533) (lf 2214830107) (lf 2214830107)) (lf 12819308711) (lf 8120967257) (lf 17114718443)) (node (node (lf 8265006124671624773776) (lf 16912523388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911276699) (lf 6510338139) (lf 1153058409375531192))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 138550545711156) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568176) (lf 15638225063)) (node (node (lf 18143619768341) (lf 3506485) (lf 18143619768341) (lf 18143619768341)) (lf 91882494649641645491191824) (lf 14832738501) (lf 68726792478765)) (node (node (lf 12684861589) (lf 3441009) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 1794139) (lf 13577312605488510992464)) (node (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860077) (lf 1144037465621479630) (lf 1711436586065690684))) (node (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 128655746220096) (lf 3288703013) (lf 3288703013)) (lf 141300197728441) (lf 15638241481)) (node (node (lf 119309428007063) (lf 3473729) (lf 119309428007063) (lf 119309428007063)) (lf 1482931) (lf 123709085573325) (lf 130307900350637)) (node (node (lf 10805829783) (lf 3539321) (lf 10805829783) (lf 10805829783)) (lf 16711622809) (lf 999920078253867162) (lf 132506789224625)) (node (node (lf 8412526037914533249156) (lf 15033171985) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 103916399665309) (lf 12986944728738600452128) (lf 69826438225983))) (node (node (node (lf 1712273) (lf 3162395) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 131956025983066) (lf 15906349229) (lf 15906349229)) (lf 1026932878649892996) (lf 132506789159081)) (node (node (lf 1270046982769180699) (lf 3539291) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 11363446580124630417428) (lf 14564352197) (lf 1957999)) (node (node (lf 53330676293661) (lf 3539327) (lf 53330676293661) (lf 53330676293661)) (lf 33539064487979) (lf 139103322218715) (lf 991351)) (node (node (lf 57728185999399) (lf 102264782405656) (lf 57728185999399) (lf 57728185999399)) (lf 9298023808193998979228) (lf 9445746397716005191888) (lf 141304359002361)))) (node (node (node (node (lf 145137145610249) (lf 9482770506747171700960) (lf 145137145610249) (lf 145137145610249)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12819325103) (lf 130307497681093)) (node (node (lf 12147957909) (lf 3162411) (lf 12147957909) (lf 12147957909)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 128657491869899) (lf 1071986469458493610)) (node (node (lf 4093911069) (lf 3391851) (lf 4093911069) (lf 4093911069)) (lf 12819259543) (lf 1549304248956297240) (lf 140203773485231)) (node (node (lf 11476967587) (lf 10201653272) (lf 11476967587) (lf 11476967587)) (lf 855787295844221082) (lf 69825498701855) (lf 8389615707))) (node (node (node (lf 1417349) (lf 3178761) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 130857454813350)) (node (node (lf 48930482233365) (lf 3391803) (lf 48930482233365) (lf 48930482233365)) (lf 132503030849705) (lf 14027448523) (lf 68727060930637)) (node (node (lf 1302559) (lf 3539313) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 12765696389844770185242) (lf 13577312605488242360368)) (node (node (lf 95119098552483) (lf 11274616849) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311925) (lf 1144036915530023070) (lf 141304224653533))) (node (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 139650862661696) (lf 7315234853) (lf 7315234853)) (lf 106115288670369) (lf 16175145129)) (node (node (lf 119307280490633) (lf 3178833) (lf 119307280490633) (lf 119307280490633)) (lf 1532083) (lf 132506252353743) (lf 132507057823949)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 1810525) (lf 9445818464107209818288)) (node (node (lf 19730382887) (lf 15704342545) (lf 19730382887) (lf 19730382887)) (lf 106115557138605) (lf 141302345490653) (lf 14093884496544365527102))) (node (node (node (lf 14161191059) (lf 3359007) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 125359358771296) (lf 3288719399) (lf 3288719399)) (lf 128107668906181) (lf 61030211084331)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447589) (lf 14161584277) (lf 69826438324271)) (node (node (lf 88521357631641) (lf 10201636888) (lf 88521357631641) (lf 88521357631641)) (lf 94902964506261946789871642) (lf 14832853149) (lf 1693419988264484920)) (node (node (lf 57728185999397) (lf 123155503644696) (lf 57728185999397) (lf 57728185999397)) (lf 69823350956091) (lf 9445746397715736690848) (lf 141304358969585))))) (node (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1204359) (lf 1204359)) (node (lf 89464347826474012186542088) (lf 138548666662936) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11732417495893935505438) (lf 1925347)) (node (node (lf 7748434236364146507923) (lf 3227941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 1044949476249731208) (lf 131407546245323)) (node (node (lf 120407194820755) (lf 3490145) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571364) (lf 120960776290500) (lf 132507192090831)) (node (node (lf 123708011454623) (lf 1638533) (lf 123708011454623) (lf 123708011454623)) (lf 94905178124557991190806554) (lf 15101304989) (lf 141303956185273))) (node (node (node (lf 237585) (lf 9482761497348356702400) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 13423247412) (lf 58827831877675) (lf 58827831877675)) (lf 17114325167) (lf 130307497435301)) (node (node (lf 152834129723415) (lf 3178801) (lf 152834129723415) (lf 152834129723415)) (lf 62125695688745) (lf 14027432139) (lf 68727060930667)) (node (node (lf 10805813403) (lf 3162479) (lf 10805813403) (lf 10805813403)) (lf 104465954029718) (lf 14564270233) (lf 62129856946281)) (node (node (lf 15235080355) (lf 1638535) (lf 15235080355) (lf 15235080355)) (lf 35738222026805) (lf 123710025195727) (lf 8255266907))) (node (node (node (lf 918828892453732484) (lf 3195149) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 136351925076026) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691389089) (lf 66528037642341)) (node (node (lf 84628054252200188107194376) (lf 3277117) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 132504104607913) (lf 16040845519) (lf 110016824881924623630434348)) (node (node (lf 2080595991) (lf 3252619) (lf 2080595991) (lf 2080595991)) (lf 12416622745) (lf 122610379350171) (lf 141303419363561)) (node (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 95507501207548606221221916) (lf 53332690018337) (lf 140754468831420))) (node (node (node (lf 139273) (lf 3162391) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 16107765872) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595480224) (lf 132506789388489)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1482805) (lf 8265082710607389065360) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 68725718605853) (lf 1007667)) (node (node (lf 11745435815) (lf 16644186232) (lf 11745435815) (lf 11745435815)) (lf 139100905971885) (lf 141302345490593) (lf 141304358756543)))) (node (node (node (node (lf 1122437) (lf 141304224686305) (lf 1122437) (lf 1122437)) (node (lf 128104984289447) (lf 105564391079976) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405471) (lf 59930430971941)) (node (node (lf 99516071190675) (lf 3309863) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 981871590655615122) (lf 3391845) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 120960776175764) (lf 16175194287)) (node (node (lf 123708011454617) (lf 15704563818) (lf 123708011454617) (lf 123708011454617)) (lf 103916399648923) (lf 16980353181) (lf 140754200363192))) (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 1342130966965370923) (lf 128654940913716) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 35738356162593) (lf 1062975421309026468)) (node (node (lf 10671546515) (lf 3391797) (lf 10671546515) (lf 10671546515)) (lf 62126769446953) (lf 14027432133) (lf 59930565189709)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (lf 35737953542169) (lf 136904298930329) (lf 62129856913457)) (node (node (lf 1351717) (lf 15704580202) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 140202833862815) (lf 68727731888189))) (node (node (node (lf 148437157003280) (lf 3326221) (lf 148437157003280) (lf 148437157003280)) (node (lf 3288703019) (lf 119859653066816) (lf 3288703019) (lf 3288703019)) (lf 141300197744801) (lf 1621361844068098148)) (node (node (lf 101715631349911) (lf 3375425) (lf 101715631349911) (lf 101715631349911)) (lf 8855301943827497287824) (lf 1513262256791060496) (lf 132507057873069)) (node (node (lf 6375858207) (lf 3449251) (lf 6375858207) (lf 6375858207)) (lf 16711688377) (lf 122610245066907) (lf 141303419347153)) (node (node (lf 125906229502117) (lf 1638545) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187741) (lf 53332287299617) (lf 1153060608667254972))) (node (node (node (lf 1187977) (lf 3408153) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 123159932829786) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 128108474212521)) (node (node (lf 50029859676187) (lf 3391835) (lf 50029859676187) (lf 50029859676187)) (lf 29140480991253) (lf 1728659) (lf 9298240007368015970476)) (node (node (lf 53330676293663) (lf 3441023) (lf 53330676293663) (lf 53330676293663)) (lf 34638710399027) (lf 12839492372788972978204) (lf 1728691)) (node (node (lf 1368227) (lf 17046839422) (lf 1368227) (lf 1368227)) (lf 9298023808194401697948) (lf 123709890896033) (lf 140754602934462)))) (node (node (node (node (lf 1122439) (lf 141303956250817) (lf 1122439) (lf 1122439)) (node (lf 128105521160357) (lf 125355600674856) (lf 128105521160357) (lf 128105521160357)) (lf 17114341567) (lf 195720049893412)) (node (node (lf 12147925139) (lf 3457321) (lf 12147925139) (lf 12147925139)) (node (lf 12819226795) (lf 138554169589866) (lf 12819226795) (lf 12819226795)) (lf 119860593524939) (lf 129207851638955)) (node (node (lf 1946378261) (lf 3539301) (lf 1946378261) (lf 1946378261)) (lf 12819308695) (lf 6510288921) (lf 16040943823)) (node (node (lf 8265006124671624741008) (lf 17046741118) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911211163) (lf 69825498701915) (lf 1153058409375531192))) (node (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (node (lf 129204227498147) (lf 139650057355316) (lf 129204227498147) (lf 129204227498147)) (lf 11806208975238779568160) (lf 16040927399)) (node (node (lf 18143619768329) (lf 3522869) (lf 18143619768329) (lf 18143619768329)) (lf 91882494649641645356941328) (lf 15906480325) (lf 68727060930661)) (node (node (lf 14832345237) (lf 3457393) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 52233044189211) (lf 13577312605488510992432)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860061) (lf 1008928926708908190) (lf 1711436586065559612))) (node (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 131954281152576) (lf 4094042157) (lf 4094042157)) (lf 106115557105825) (lf 15638241449)) (node (node (lf 88520954912905) (lf 3506497) (lf 88520954912905) (lf 88520954912905)) (lf 12550840499) (lf 132505178595533) (lf 139104127639757)) (node (node (lf 12819112095) (lf 3187075) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 999920078253801626) (lf 9445818464107210014928)) (node (node (lf 8412526040113556504708) (lf 15033573472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021045) (lf 12986944728738332016672) (lf 14093884496544902529118))) (node (node (node (lf 10134659219) (lf 3195163) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 136354072559706) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 1270064574955225115) (lf 3178845) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 11363464594523139899412) (lf 14564352149) (lf 69826572574827)) (node (node (lf 53330676293657) (lf 1106053) (lf 53330676293657) (lf 53330676293657)) (lf 33539064487963) (lf 123709890977949) (lf 1040503)) (node (node (lf 31339370061861) (lf 105563317338136) (lf 31339370061861) (lf 31339370061861)) (lf 1564735) (lf 8302034753247350751392) (lf 141304359002353)))) (node (node (node (node (lf 110512261243017) (lf 9482770506747171700928) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12819325087) (lf 125909316706469)) (node (node (lf 12147990677) (lf 3195179) (lf 12147990677) (lf 12147990677)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 6241394717) (lf 3441003) (lf 6241394717) (lf 6241394717)) (lf 12819161239) (lf 15101272265) (lf 17114718415)) (node (node (lf 12013838499) (lf 11275395112) (lf 12013838499) (lf 12013838499)) (lf 855787295844155546) (lf 8523604059) (lf 8389615675))) (node (node (node (lf 1679493) (lf 3211529) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 123157785346106) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421881) (lf 15571108006)) (node (node (lf 48929945329673) (lf 3440955) (lf 48929945329673) (lf 48929945329673)) (lf 132504104607919) (lf 14966989007) (lf 68727060930605)) (node (node (lf 2214846491) (lf 3359091) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 1558312547454246938) (lf 13577312604388730732592)) (node (node (lf 99517145063587) (lf 11275477032) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311917) (lf 1843297) (lf 141304224653501))) (node (node (node (lf 1695903) (lf 3195157) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 14631370842) (lf 7315365933) (lf 7315365933)) (lf 141300197695665) (lf 16712016073)) (node (node (lf 119309428007061) (lf 3211601) (lf 119309428007061) (lf 119309428007061)) (lf 1466531) (lf 123709085556937) (lf 132507057823917)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 53332555817037) (lf 9445818464106941382832)) (node (node (lf 96218610196643) (lf 15704662122) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138589) (lf 123710025179345) (lf 14093884494345342271550))) (node (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 128657893703776) (lf 4228259887) (lf 4228259887)) (lf 119310502109321) (lf 1630370142700273771)) (node (node (lf 102814874558611) (lf 3375457) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 14832836805) (lf 1648379043718709294)) (node (node (lf 106113677910173) (lf 11275378728) (lf 106113677910173) (lf 106113677910173)) (lf 94905178124558541550665770) (lf 139103053766861) (lf 1693419988264353848)) (node (node (lf 57727649128457) (lf 125354526933016) (lf 57727649128457) (lf 57727649128457)) (lf 69823350956079) (lf 9445746396616225063072) (lf 141304358969569))))) (node (node (node (node (node (lf 1335431) (lf 141304224751857) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582280) (lf 139648178307096) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11732696719070832476190) (lf 1859747)) (node (node (lf 1220629) (lf 3309861) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 1044953874296242312) (lf 131407546245291)) (node (node (lf 120409073901723) (lf 3514795) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571348) (lf 120960776290452) (lf 132507192090799)) (node (node (lf 106113677893785) (lf 14630821978) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 139103322218701) (lf 141303956054201))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 119858847760436) (lf 58827831894059) (lf 58827831894059)) (lf 17114325151) (lf 1062977070778040516)) (node (node (lf 87421443301523) (lf 3260721) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446959) (lf 13758980293) (lf 62129722712141)) (node (node (lf 10537361557) (lf 3211631) (lf 10537361557) (lf 10537361557)) (lf 104465551376534) (lf 16711884953) (lf 62129856946257)) (node (node (lf 12013887651) (lf 14630838362) (lf 12013887651) (lf 12013887651)) (lf 35738222026797) (lf 140202833862875) (lf 8255266875))) (node (node (node (lf 253969) (lf 3244301) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 138550948364346) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197744825) (lf 62129454227497)) (node (node (lf 88520954929301) (lf 3277119) (lf 88520954929301) (lf 88520954929301)) (lf 7084346957107568115856) (lf 1071978771065200842) (lf 132507057873125)) (node (node (lf 4228112411) (lf 3375481) (lf 4228112411) (lf 4228112411)) (lf 16711622837) (lf 121510733439179) (lf 141303419363537)) (node (node (lf 99517413531813) (lf 12885426193) (lf 99517413531813) (lf 99517413531813)) (lf 95509714816837451367415836) (lf 53332689952801) (lf 140754468700348))) (node (node (node (lf 270353) (lf 3227927) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 16644636792) (lf 15906218155) (lf 15906218155)) (lf 9445602264933327044768) (lf 132506789388457)) (node (node (lf 7969822190145161576584) (lf 3490135) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286643) (lf 8855378520966094717072) (lf 9298240007368016167116)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 68725987057741) (lf 203417839386674)) (node (node (lf 1384615) (lf 16912449553) (lf 1384615) (lf 1384615)) (lf 139100905971869) (lf 123709890961617) (lf 140203773386943)))) (node (node (node (node (lf 1220741) (lf 141304224686273) (lf 1220741) (lf 1220741)) (node (lf 128105521160359) (lf 13423149096) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117051) (lf 195720318353509)) (node (node (lf 10268876947) (lf 3375401) (lf 10268876947) (lf 10268876947)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 131407411962059)) (node (node (lf 981886983818403986) (lf 3424613) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819308723) (lf 1540295950055702550) (lf 140203907735759)) (node (node (lf 7084274890716363292816) (lf 16107217008) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399583387) (lf 9298167940976811278492) (lf 140754200232120))) (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (node (lf 102816082665643) (lf 131953475846196) (lf 102816082665643) (lf 102816082665643)) (lf 35738221944865) (lf 1062977070777794724)) (node (node (lf 711652314142883974) (lf 3424565) (lf 711652314142883974) (lf 711652314142883974)) (lf 91880723694654925561987088) (lf 14832771277) (lf 59930565189677)) (node (node (lf 12684894365) (lf 3375473) (lf 12684894365) (lf 12684894365)) (lf 66524816023605) (lf 136903761928345) (lf 62129856716849)) (node (node (lf 29140078370853) (lf 16107233392) (lf 29140078370853) (lf 29140078370853)) (lf 33539064504349) (lf 140202699612367) (lf 68726792364093))) (node (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 123158187999296) (lf 3020251173) (lf 3020251173)) (lf 106115557171377) (lf 16175145189)) (node (node (lf 119307817394327) (lf 3408193) (lf 119307817394327) (lf 119307817394327)) (lf 1466419) (lf 1513271052884082704) (lf 139104127639781)) (node (node (lf 86441664369572614550798358) (lf 3473785) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12416524441) (lf 122610245001371) (lf 132507057660081)) (node (node (lf 6641602578041397330052) (lf 14630469649) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472891) (lf 12986944728738600517712) (lf 2089087))) (node (node (node (lf 1319057) (lf 3424537) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 125358956118106) (lf 12684992677) (lf 12684992677)) (lf 15369576645) (lf 136905372803273)) (node (node (lf 50031738724379) (lf 3440987) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782372) (lf 14698569875) (lf 9298226494919463764140)) (node (node (lf 35736342732825) (lf 3473791) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399019) (lf 15101305051) (lf 15168323762)) (node (node (lf 1433767) (lf 92369177608216) (lf 1433767) (lf 1433767)) (lf 9298023808194401632412) (lf 141302345474209) (lf 1153061708313116862)))) (node (node (node (node (lf 1237127) (lf 141303956119745) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 195720318328868)) (node (node (lf 99516339658901) (lf 3506473) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 139653681234026) (lf 16040452267) (lf 16040452267)) (lf 128656686547147) (lf 1071986469458690250)) (node (node (lf 6241361947) (lf 3309929) (lf 6241361947) (lf 6241361947)) (lf 12416508055) (lf 8120901657) (lf 16040943791)) (node (node (lf 8265006124671490523280) (lf 1105937) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 102816351084699) (lf 53332690034719) (lf 8523849851))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 129205167038635) (lf 105565599039546) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779502624) (lf 16040878247)) (node (node (lf 31338296188951) (lf 3309881) (lf 31338296188951) (lf 31338296188951)) (lf 132503030849709) (lf 15906611405) (lf 62129722662989)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (lf 35737953443865) (lf 1558312547588472923) (lf 111225344864161882050265136)) (node (node (lf 1315079681447624741) (lf 10200743953) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 35738221977645) (lf 1144037465621479582) (lf 14020088513050138345532))) (node (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 136352327729216) (lf 7315267629) (lf 7315267629)) (lf 141300197728433) (lf 16712081641)) (node (node (lf 101715631349909) (lf 3522881) (lf 101715631349909) (lf 101715631349909)) (lf 12148170915) (lf 123709085573321) (lf 139104127639725)) (node (node (lf 14966595743) (lf 3219847) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 990912328639266970) (lf 9445818464107210014896)) (node (node (lf 8412526040113757855876) (lf 15301640209) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139100906021037) (lf 12986944727638820388896) (lf 14093884496544902529086))) (node (node (node (lf 10403094675) (lf 3244315) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 138553095848026) (lf 1433647) (lf 1433647)) (lf 128107132035269) (lf 9150666052578913616040)) (node (node (lf 87421711769747) (lf 3277149) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608667668) (lf 14832787653) (lf 62129856929839)) (node (node (lf 87045020344130017658339344) (lf 1089553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 34638576115755) (lf 14832853197) (lf 2039929)) (node (node (lf 26940786647049) (lf 13423018008) (lf 26940786647049) (lf 26940786647049)) (lf 35738356244527) (lf 9445746397716005191840) (lf 141304359002337)))) (node (node (node (node (lf 6198790635083801870468) (lf 9482770506747171569856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17114325179) (lf 130307766132933)) (node (node (lf 6641530511650192507012) (lf 3309867) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6241787981) (lf 1071985919098699946)) (node (node (lf 4093878293) (lf 3457387) (lf 4093878293) (lf 4093878293)) (lf 104465954128038) (lf 16711950553) (lf 17114718383)) (node (node (lf 15235063971) (lf 12080701492) (lf 15235063971) (lf 15235063971)) (lf 846779546229620890) (lf 6376087583) (lf 8523833451))) (node (node (node (lf 1417373) (lf 3227913) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 125356808634426) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421873) (lf 15973810342)) (node (node (lf 84628054144109948558278664) (lf 3506491) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106114751766697) (lf 16040730831) (lf 68726792429645)) (node (node (lf 2214846487) (lf 3391859) (lf 2214846487) (lf 2214846487)) (lf 11511056563710483300376) (lf 1558312547588464666) (lf 141303419363565)) (node (node (lf 125905424130211) (lf 12080021521) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311901) (lf 53332690051161) (lf 141304224522429))) (node (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 15034024032) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7121298999747529801888) (lf 16712016041)) (node (node (lf 6789122479188201341064) (lf 3342673) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466515) (lf 132505178579145) (lf 139104396091597)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 68725987057755) (lf 9445818463007429755056)) (node (node (lf 11342766243) (lf 16107044881) (lf 11342766243) (lf 11342766243)) (lf 139101174472885) (lf 141302345490649) (lf 115457101795695841518534718))) (node (node (node (lf 14161207443) (lf 3211553) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 131956428636256) (lf 7449485359) (lf 7449485359)) (lf 128106595131529) (lf 13355992209000642732074)) (node (node (lf 120407060603027) (lf 3408225) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 14832836757) (lf 1648386740300103726)) (node (node (lf 123705863954589) (lf 12080685108) (lf 123705863954589) (lf 123705863954589)) (lf 94905178124558541550665754) (lf 139103053766813) (lf 13872496543862660726840)) (node (node (lf 89462576903014139050622984) (lf 128653061865496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956063) (lf 1876195) (lf 141304358969537))))))
set_option maxRecDepth 524288 in
private def p2477944 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c542871d16352c8625587c2963f1db41c6855296370e4453e8ad30f4a29b458d8b1d89d6154a58dc39114fa1e7c54287a514da27544d481070e3e018258cc60300152c3e117839c96131a8c53d4ad396120b8c4d4898915a52c261c88a7d0f322a0c3d28a6d0afa27544c4857f008a0f5c4d48b0907320e6c119810900152c26584839114fa1e6454187a514da15f44ea89890afe01141eb879f150a26a42108aff161e0e7c2a48109135226240058b178c0e1dba58ac70f0fea1fa2589c90d162325744a44b0f84660e54574855896130e4453e879915061e94536857d13aa26242bf804507ae1e7c542854b160d2b8e0d6862c87232c24541839115c608dc4ea8989161e12a42c68044961f2c245418ae307221a54346823f135226243e5838b00162196276876e904f209c43280a496130e44571823d047e08dc4ea89a913121e5c3cd8a8514da124c2488ae9001601840228b0902120b8c2118b0d826e0e6a585c39b02c6154a584cae3047a08fc4ea89a913121e5c3cd8a8514da2bfc0058aef8212154a576c40d07350e46571823f1352262457683910eda2ba453687a1150a2bbc583c41f073524464198910960b197452f4b018c8618e2577c98913522b8c11f83910106002a575c4b70d2d0e465718391072e2bf21c8caef15c62bb4575855914da1e84542879b15060e4458087bb0fd12c065778afb8c0a1a5a577caeb0ab229b43d0871315090e461c887cb0d0e1fc21c8c3910f961a2c3b74aeb95da2b8c11e823f046e2bac53687a10f362a145418b0116062bec57787e50f8d2bbe571823f15da26a44c48aef07352c0e34387e10f892c063b5868b0f8a1f941cd4afb8d2e1eec3f583910edd2bae4ea89a91312155c57f8a850f2e2a0c575857f00892bb6571823d047e27544d48989071e2bb45428afb15061e6c5368ae90ab22bfe2d885af00c12bee5768a8515c60e2c4ea898915f22bec57ec6050edd2bee3b48af78e261a5a576cae3071e08fc11b89d5135226243cb87a1150629b41ec804515d715f42ab8ae989de002a571c9d513122b8c57587690ed60e7c5768ae9150a1e5c3d08a8314da0f641eb855715eb15f40224ae995da2b8c575876b073e0e843b489d513522624211842115d2018434d8af915061e6c53685af0ab12bb65718aeb0ed60e7c1d089d5135226245768a8508461084030848f09262bda575cae31352262457a89a913aa2bac5428afd15d21a7c34c8ae313122be4541879b14da124c030842115f52bf65758a8515c626a44c4842315f72bc41d04af987b22b3a57bca6d0f362a0c1ec83d700892bae57189d5135226243cb87a1150629b45758aed15eb0e7c578c2e115df0b8c0054aed8f2e2a0c1ec8aec95d71a7456783d90afe0e7c3b6855695c727544d4898915de04a4571810702122b845728ae9150a1e5c5768a83159e2baa572c6990d3e09cc255804495c72bbc09489d5131229b4571879b15c92bbe4ea898915e2042417180fd14da0e643cd8aef15062b3c579c6050d312bc64ea89a913122b8457981070202002c170839915de1a6434f8acf09262a0c030879715e12bce4c489a914da1e84542800b05c22b7a578c42115092bbe0ad89d51352262414e80610e32130c5428aeb0f2e1e845418a6d02022b3a571ca6d0f362a0c3d08a8515d627544d4898907460e24094838d079e0f5c1ea8a4f008a28a4254848f15c6040c00586090e261a62571ca6d0f362a0c3d08a850eca1d844ea89a900c21c6c34c86010f8629ec3fa87f314fe2a041978ab5129220bc45682ef03662b8c5094aed93aa26243cb87a1150629b41eb849100892bae4ea89a913121a7434d8609001604240818a6d0f422ba45424ae393122754536879b15061e9453e8acf021a01f4571832695d31c6c38c806095c727544d48ae3091e07940304ae790a220a6018882910892b8e302869c95b30e3c09489d51312041c0848ae315b22a143cf879714fa2b965678a8295c726a44c4800b13aa26a430381ab15c629f434c869d09860a6c0304ae387461d943b0879915060f3c1ea8a4f14520cbc55a8949105e22b417781b303c2284a56cc109020e0e3c094860b0e4627544d4898904e6011425b84ab0aa216bc0308ad90dd21c6c34f8ae18c12002a56cc645079e0f545278a29065e2acc4a4882f0c8a1a8456c4ad58f3e2a140808109020e27544d4898915aa01842d78551091a002c02282e104662b7e20f839895bb252456dc82f15b324343074ad795ae213a56ac79f150a108408489a913122b5411c800a95af255446d4ad5935226241cc8ad385c2002a568c4ab092d2b3e36b86d500892b3624985af0aa12b2e16a83c907352b263b58ab8958f1ad4562c3bb0f652b0e428804c95831ec455fc83112bd2af61a780e69577078431e4ab983ce18f255ac6450ef52abe4d489890ee62abc3b48ab509da002c3bd86450c9629ec50981bf0c8618ac55bc46f14bd2ad64d4898906520ce419d832f142627ec514876d09da026c00581bd06112abe3b98ab506520cec19789fb14520b4c3b78aaf0ef2144404d85070f7e0c1a55ac7731566190c3228aaf14f6297c3be8aab08de1eec3134ab38ee61dea558c09b0a112abe32285ff14f52ab604d830895571444282846f1553144c52f4aa78a2629ea552c00f00ee049c085804f0089) (ReplayFast.packedGroup 6 0x1a8466089d5197b32f40438cc2998b026c661c2d3061132d665a89dc998320343e14cbf8d421f2a65ec3a307be272465dc33d02ea1e044a58951106220d44688871087607dc0624cb98a46273265bcc9f13c132d64f48cb38f321aac3d94cb18eea27b4657c657193d32b61d18304991724340d689dd00e201b46458cab83ce086a654c07300e21a84355875f101e27a2653c6a3194b19143074c8b8c86196c6454ca382de02240604ca182ea10ea573cae70099327e0398071006e00d43848c930dde1d6264ec25904a610ea64dc07100de0cbc62e89c8993302241784c97865e0b441d282ee992b16643ea4c9380e601c43fa8b3e992319844e64c8f892e155a646c6610c71322e4f08c898d46183a643c1e7064d3216384875a99071dfc640c947127b20e449e876698ff210c0184c7d8ee61dfa630c07300e2190c3228c6098f719644e64c2f985e251a63cc2230d0131de19a8b9a98eb31544de4c73865e31bc62d4c7192922e6a637cb8717352b06560894a98db198419e89bc98d70cd43be49198efa251c41c891915fd31a6355860e98cf0fd41cc4c658a3a2732631c6ab0f6131863af89e098bf19144f04c5d882a119a62dc3bb0f690fb61fd87da87d70fb401f83ea98b3066418b83089717203c62b8b6d0dbe2e2a62bc7c70f8a16345e04be789c22f9a62ac34918a7079c10f4b6d87c62db2628c4b1095a189a627c70d03d618ea626c349063d311e6238c4b8b0e1b8c3e14c479722311a624c18b0b1217da623c7c30f8a16245b64c4596421252621c4b7008a16243774c4194ca283c3238a60987f1c343ae4c3d806a00dc03986ef0ebd30d661986e30dca30d261dc985139a30da61cc5ff0c5530de61986e10dbe30d657a804507c61f1a619c7c30f8a0f8457a4c3182a6057c2324af58afe2bd2617c839123219f2616c70f09b21d72615c4150fd930a61b08c27831a039a612c3df060d308e3b4850897ff196431d48b5916a2ffc3bd4c21865e2e6a60fcb130ef130762f6850c983725b460ccbb90ef1305e2c18c1588de1432609c26f008930461af878e981f181431c4c0d8f62302e5af895898131c0c5694c079072259c5ef48e5929a2392463c96911c11016026840510aa24a44634c0187ce0f946004c058c021dba601c35517412dd61aa8b7498031b7c0224bff906e254a42cc2d507920c12416c04d105a21625fec3b106fd2fee5f687d497f3164c29c4bf7821215625fac3470f212fce08483a097e31b6c0224bef87be1f1a44cc8371131224e4a6889297db2d7c4854beb97c61ed25f4c46f0c4d2f9e36d875e97831b7c5e04be5882a2dda5f1cabf115d2e762048b9c97c3079c31d4b0785b62c1a5efc59917bb1dd43ec4bdb919e10ea5eccbc311212f5e38e87e897ab1f545e9cb5f11f92f4614c8060979f20c44804bcd8cae1e2a5e5c3470f1d2f265e288ce978f0d643c74bc592ba22b25e1c95d12192f063708044977f241c4384bbd8cde1e2a5ddc46b0a092ee6418894a976f2294439c95510e52ed64a5894d11a12ece33a8b649763013407a885110eb255c43a4baf85b60f3c1cd4bad8faa0a242024bab85b60c845d4c45307352e9e3be8ba596c21f625d1c3df0682118a5d0c2c508cd2e7e1ea839a973b0b6c1904b9b8ee61df25ccc3010c592e5e2388044972b0b4c1a38320912b0eac3da4833906622525c9c767115625a449e4b918dca01125c7c65f06c61e325c6c7090fd52e2e2c587c297131ed45c3c949170b25744ad4b83905e256c3da4b81902e1e2a5bfcb5f11552df61ac878c96f7103c5654b798b2a1f625bbc2d306820c825accb5911292dd6162846896e71bcc31d4b7189d615bc2a94b6f906e22d25b6c3e100892dae5b0877c96d30b4c1a1832296cf202c3c74b6586ba1e425b1c91111612d864a38b5f92d2259a5aec94b129a24ca5adc55f0f692d6649b894e96af01340ed8853111725144454b5590162d4e1a6878c96a30df445cc83911712d3e3fc87c2969b19945a5c46f09152d26328878a968f1b3c3e24b458a461e2a5a1c8e5129a25b25a0c5ff0ca618f259fc7090eb92c4658888ac967b0b4c1a383229677204c3c54b398ff22cde1ef87c4966b0b441d882ee966704dc2c784a9096e1a72598c0950a0d2cbe238850106160f74596c3db00892c862548b20965718ac31484b50dba0112594c23f0d3d2c9e351867e96371c0434f4b198ee21f5a57fc6ab0cf92ba633e8ad992b22b564b4891895a71fec3f44aaf8c0e002a1c8c39114fa1e7c5428aaf16362b4620f87f0955f2b44557838d15a52abe1c88a7d0f4a29b43cf8a851352275457f842116361fac1c88a7d0f322a0c56983d514520e8c3d28a6d15a21534084879f150a1d944d489890ff21fcc3fa8a4f150229fc3b78aaf129220bc456832f05de06b456c8b1914f52b4e1c88a7d0f4a29b4568854d15a62b52568c39114fa1e7c54289a913aa1e945368aff08422624568876d15d208e41d04ad1872229f43cc8a830f3e2a144c489d50f4a29b45698b1b13522bfc21087eb0fea29fc3f987f9149e2a045578949105e22b43b2855715a21f2c1d183d907aa0f5c5148045065e129c1788b25810e142a568c39114fa1e7c54287a514da16bc5684b238956155a58dc39114fa1e7c5428b1b135227543d28a6d0e3e2bfa58dc39114fa)) (q (ReplayFast.packedGroup 6 0x34ce0d986149a632714697c2db073534b603980710eba1eec3ac4d2b80e601c440386570eb933ae3cf8cea9a531a843074cb58f4232d2693c2d30735349616e899912f20b7c0054d23882a1faa557c99912f22aba690c5ff0edd347e037806d06520cec07389b8996f0cf465b89bc9a3b1e743da4d1b80e201bc1948c5c9a330cec0ba877d0ba22f3e5e7894a9a2f0e8c3da4d1589062732689c1b305ed3446669878a9a1f0ab41034cff80de01b4027899919fe02ba686c50f1a17231c4a34d09874a2712683c3071381341602780331a07020c0864d018912273267fc34501d133e641c80a119f10c56070831501d133f61a9878e99f7107c1f44cf991c2143a67bc543092933d6156873499e71bcc3ac4cf18cde2732677c07100da33b61a88c5299d71bd43ea4ce989de042a664c5790aa12fee35186f517f61842645cbed0c2107de3cf81f6990b0d44191477f8efe332248cc3a30f951dfe05a85110efe322c642891919c1339e1ae878c99cb257c66dc831121e185a657c16b0ba924664f48037006a182c37789dd195e27b43b88919183f307c30849198ee21e6403980710c86191432489e1137a1d643798919196f01c4036832918a532be3058caf0c86191465b4caf80e201bc308890d105e25243c083290676272420a845e990b322c3bf80b50c1614446428caf13ca336c3fc87f51392278419d86450f02338e5898610995f00dc01a87f30f8a32bc3754ce19972279266dc77f19b5337e0f6864099bb07b431e4c858efe321466dc4ff0f8d33662b987c6999720e465ac8eb0a6d323e37587ca990b1dfc3058037006a323c4f288070dd63212647c9ed0a2201c40368771191e243441789490efa1de419d833d0c8631d44e44c8f991602d430b4c8b8efe277435086ab13d2321627f87ca91af125c2ac482b8fea1f123bfc0b113ba14440398071074632e44f28c8f0d421aac35189e913c220ac3bf830105fa0f541ef88d7138a27246458947129620e4418896711a232d44f687f5190932d619d807300e20fec58c84350de605d43ad880d13a932a63fa87c28eff323c65c89e5074602c404380b50c16144401a803312f2270404f833500120bdc0ea88ad105e25243c089dd0d4627843218ca90efe2722647ccb913ca0e8c04380b50a22323c4e0833519630bdc456882f18e1323e1d1830105fa235c308890d121e20bc418894912be32d4645c3df13920cec63e48d780e201b43218649044226f23bfc7730efd21b64b98435106f20dc46b482b93ba014c01b803312f21e9c3d289c513a20f5404f84ff09ea01dc64744319216185a0fbc6f50eea325205ac9dd0c1614440398071006e00d40d6882b105e21b444888cf12d6322c4f28cb119b2272466d8ccb137a06cc4e080b505aa0c24182808707460f544f486ef0f3210c44dc833719ba028419083f5083e07dc4f681750fae275437986f513c2204c3ad40b5835a332c4de81b3138202d44dc84318a5e273205ac9c9137a337c04381ad0a220144027803500660cdc66e82d301420c141d183ef167a0c840ec83f508521fcc3c6864303ee02d410382ad0cae27820fbc337018a07dc2184cdf835a330a66dcc8b13ca336c1a389c099bb14440608175139a14a44ea4cdb83660d444de4cd99916279466c836306b226f40d989c099b327740d6882b105e322c4f28cb1199626f40d989c110b227143d3896b19b21e3440b87ff13aa27b466d881513c1336e37a8c9499b3322c66989e4999701c40368cd89963322c4f281ad00e201b465889c9199627040d989bd06c6336632f822099970d646654abf957e243a665c07100de1dd44f684150ffe119a658cc8b13ca20ac41788cf035a32c44f08cd3199626f40d982ad13822734294852f13aa26e40ba83370876335e1d18cd5868e331a669c65d139932c664589e50c1632c2665c07100da0d441104c8b8a2220ac417894919151dfe6658cd10efd332e038806d0c8619244de8ccb044133461948339137a3336038806d03ce085a665c3290ef932f63218778991706b4038806d0ee6322c4de87790c86088465dc3291735322e32487789057322c4de81b3138232f466589dd12b6322c4de8cb913ca1dcc65e882b199a26e40d989c10746144432483290efe252c41888d1196627a41ea89c5197610d421d83f507f60ab44f689e1199f1fd45c64ccd83660d144e0482b905633264dc88718a4a2732415cc8b137a06cc4e081ad105620d6169830a905732e44f285110ee6322c4de8649197a0ca43bf8951106a21c40d989c1010e0d044e4882b018a32ee0ba8cc89057322c4de81b3138232f44ee8cb913ca14443b9864906521dfc4a8883510e2021c6668341139213fc4a58831120223440d8890d11da182c0fb80b5139a14744ea8cbb087220ac63489e890570fd44ee80630f56333c2e885d50246127c01888491056231447b83c70ada1e9c1b8853e999f00dc01a85910b3227b43f687cb0fea1baa666c3290a2203044e6851d13aa05d4665c341139132f664589bd036627040d68cbd198f0b4c1824cbd9972279464589bd12b627741d18cc7197a27a43cc86ab0f6d32f62888649035a06cc4e08cc5137232f4664cc6513a932f60d68cbc998f0e8c0d68c8b137a06cc4e08cc5137232e44f2864912b624344ee85110ab632d4653860f13c2) (ReplayFast.packedGroup 6 0x27444f4879b1afa27642ad8d8d1b2e27943bd8d5913c220046c289ec9b2f27a43cd89d910261ff44f089ed0d6a16746cacd5f0f61364e0f0863a9b230fd418f4d8f8ca218ea6c6c7730eea27943fe89ec99ff0cbc67f4d8b8bfe18e26c4cd7712d534c61fa83fb1a61361e5b0877a9b0b16746c1c947196b25a465a4d818ee627926bfc937126935f665e807300da340432989cc99ff33fc4e04d7b8bfe072c6bac6550c5534b61fd87d69a371954313485390a6013265ecc6519792b06560877899c3193c3134cbd93a200cc01b858f10e232f46704b3f80e601c43218b3e997b34b44f689b909fa275428880b300e201bc2ad8cbd13c235d44e685930ee635ec635894d138224042e8817513921fe468d83df0f0211a43258355137935d62888d5a997b34b44f689b913aa1444059855b197a356e4a5894d1202164c2e881751ab532f628887730e1232f2696c4fd0ab635d265eccbd1a5935d63b889d50eee26e428885311af62534480896d1ae935ee039806d129632f42424d758f4216546ba8d79929235de4ae88ed0a6d35d63ba807100de2f7c2e88c6b07ea05d44e089c907be35ce1a0845e9adb05d42e88bcf0f01356e4e48d1f8ff230aa482c9071209152620f854896971e6435287b095e3144c3be4aaf8212235a417c6a30c211a4656c867e8a9320bc0598051009e00d401987f115e20e641cd8549021a341400486910edd15262a48109155e1dba578c99912f22bc2417c99912f22bc43df80b300a600dc01a8033105e0fcc4028d1e905f1efc1d183c91392356c2f487fd100227a44f289e10ab615bc4e8879b0f6a256c417894919fe2d2a6aec5ff13b1356e3df80b300a600dc0198d1f8b1e13ac3f8876f155e04242ac83a10d26125a68ec7090fe11a463488242816702cc66989e49a2f01bc036835f0a4e354a669c07300da334c4e68cb98a4612225c1c1ad0c2122b6350862890630d3423340b3970627846ae89e91ab6156c0278999197227240598839115a26e468b894b1062257c5f280af00fa01c4037841506822b2c22f89c50746347268bc77300e201b45a58779067a190c63a48ad816632e44e4806f00da026c1ab887101d120e6037806d0a22145c4dc809b06ae03a2059c9c11072275428980b2907332e44e48d5b0ab635744f48d1f129220bc4ad8d71138a103c038806f0ade176c4e884650f36345a059ccb91392356c2ad8d5d1382347c4a4882f12b635b44a58831120222b44a3883911c21dcc2c88053009e27542da85d10a8a02ca6b4cd4301c102ce4f489c11ae227146b4834b13722c1c1d187b50eca143c05982f09ae31e741d887b49ad31054038806f006a00cc2338d6908bd35b64e08d1f128e20e44708cb9139235743b98d5b0b2201c40378053009e00d401983291936176c3f289d50b6a117c28985451ad30fc46628baa9a3f32e44e48773170627846ad807100da2d2c1948333193626f42ed89d50a261de43218c5496971dcc039806d17362ad43bd851113b2190c5a54cb98ee62e0c4f08cb912b620bc4a48d6913820cbc55a8d1e9ad332e44ad882f12921dcc6ad85910ab635a42d389d50a2634645cd89cd1372149467f4d699972256c41789491aba27a43b98b8313c2156c01b803313a2163c3cd85d919fe356468fc77b13b2190c6b689cc99ff0cec68f89b90152026c67f4cb99aba27a45c189e11ab6156c0298037112a271465c87b118b61ed435086b50d4a27041d189d913ba0b543008d651ad235be24a86969ad30b543f3876f1a0a349a6b2c4eb0edd32e66ad855b1aba27a444a89c50ee62e0c4f0859100de01b401a89790f321e6c4ee89d10b4e13ac2a1854513aa34644e689b90a4a32e43dc83a30776270404d82d501d21424185839f06b611bc0cd81d099731494039806d006a25e435086b513b21804237869d0a1218b4245823f013619b40e748958f3a22525c1c5911aba356c5c187fb13ca200c4e4855b0bb627543b98d191372013c02985b50a8a13ac28987e10fca32e44f489c9006a00cc1948345173627041f98949160e20bc4e2895b0f3a316a65cc9e913921dcc68c89b90a2600d40198cb9128e252441c882f11c2256c6b289c107e6316c583879d138935961698cf186423316050850e9973144c0398071133200dc01a89791ad22e6c6108759067227044de82d3198a0c843b781cb01522b843774b839aba356c2ad8b83139235944f28cf119721e2a6b2c9e90e1235926b6c07300da11bc24585110a4a2e6c19d89b89acb01cc038875d1ad22524417895b1aca0eac4e28d6b883e1faa6b4c6430ee61dec19c89cd1acf19cc4de4d6580e601c43da87b90f321a846b1c9dd0e061d6a6b0c51313a92e0e4f4807100de1054233846506520d341a583a313ca26e43f585170e062e6c4ee89490f322e0a6afcccb12b13576029804f0af2160c2da4d5b80a6013c2dc856f0b75353e3cb807300e2353a6accab50d6a2b025a5cb4b1399355e4b38969125d3556039806d0c861924245846f13b1354e04d80e89aa3302c3da4d4f8ebe1d7435086f30f62353660587d49a9733ac57e89dc9a9317443da8d47970a23fa6a2c791069a20826a1c50309053506038806f0ff2317269fcbcf0ef134f607585389a770b6c1cc4d3987ea1cd437987ea9a6f02541854d198a32346269ac1751371))) (q (q (ReplayFast.packedGroup 6 0x1392274c07309d1139e03984e6813f003c04f42c980e20b22163c071058d0b3603882cc831f01bc0c7419580de065200fc015003d065e037819680430054010419180de0642057c017015d0b2e03882ca83af00440eb419380de064a239c01308e5075600881d483a300440e841d38022074a0e7c011039d382e0378e0a9d4f129c24b4ea58cd61e42751c1b70c213a8613082ca9d3f05d419684349d3b010c1f94e098812382274dc01d01cd3a6624985509d2f124c34e4e958b3a1f62749cd570fad3a4636487c49d1f0fd45ef4e8d898a12f43ae4e8b8eae12fc3af4e8997be3a1e5b08b9a9d0b124c30287150d2d3a0e30286409d0316643ee4e7f803a122273ec493098d2f4e5e985d4923f24dc48f4e699cd21df273dcbb90ef939e600e80e89cef076431e4e758d0e18a2739c94716be33aa738c68d0aad39be17788af929a22ba736c1c90c51395e4a4891b92ba246a428c12508c521163cb8e5b009a21444ab88451cae1acc35880309cd71dac31d4e6992b62522733c15d0735399636586cd0089398e11b83989cc3123c34b4e5f84ce090a72ec5ab0fdd396e2b48e5987861ed272bc7b30f620f0c1e08567006139562cd87d89ca702241e182f09ca30484178484b806223ec4254e4f8d4218b2726c7991c971a943d94935926a24dc4814e4983161192723c7970f65391611e83989c872b743bc4e41879e1f1271fc661044138f643e884f92aa213c0264e3b8336075271cc01d01bd38de2ad87ca90af23ec42b804c9c6b068c0d083989c67090c1cc4e318de618e2717c6050c7938b66ab87349c57007429780e69c531e6c713c55f0f6138962ad85d09c471de4710c949121b257448686149c3f1c5431c4e1d8d6a184270dc01d0915256e4ae895b0f65386629787909c2f098c1cc4e158de61fc2709cd0d0ef117962f2845e9c2313742fa4ad795ae01326a5c5951a95383e11f83989c1b072c42c496785c6259a705c151024a0642704c3491c0f0b6c6fa4e059032138c3ae4e038b32143a700c7350f662e144984dff88da189a6fec1d901420c926fdc3a1073204a45724df98d421cf25f8c6cf0d311ba636e8bf08dcf1b9c02186e89bef1e645934df583ce0c7a6f9c64719e937c60f683269bdf010401f86ea9bdb13ac2bc87c71bd72c742a8827302522c840224de98bfe18f26f3c95f120215a43da811b0ba137962d187d89bc7181c66e4de1942629fc5428a3d055a0fec2194d0385b61dbc1cc839f083a340a6efc297048537763b087650efa2c441774ddb8b1a162c0224dd98b0e16240224dd788a6110c18f4dd58082010c1f44dd382c610a26e8c7fb0f15373e20980ab0641373652083ab14a5372e009862a9b9312c42724dc7859e1dba49fc93f0ecd37160df862897a300645e84dc38e2210843f54dc1801e004c2844dbf8cc618ba6dec26b07d136ee4d880609b732d8c1774db794ea36d62918a5c9a9f003c0998bc09803262c6008a2a9087003c009850a8a93353c42189ed11c236744f48cd313b202cc2ad854913c21ad42b789e113d227943b989d50a261de44a4895d12b62d2c3d889dd0f3a1c4c4e28db38fe21fa420788248a93353c42189ed1b3a27a466989e50ee602cc2ad87090fd2200440189d51392144c3bc894912ba256c44a85491389353e42189ed13b2334c4f2894b8c86191432489e1137a1c2464f860517c1210e47088430ade2752421cd9d13d21e5c66989e513b21dcc031855b0b7a144c2cc8d4f0ef225244a5895d129a256c480896d0f6a1ec42e88dab17be046c12e86b50d561afc14480310dfa210c492c9551249353e4f489e50f9e01c403686430c8a19244f089bd1a9e315440f4869809a029442a892910d136c616882ee9b5f107c1934dad92be1eda631c79918c536ae3cb8c949b531e5c3d84da7855a1cf26d2c2ff0c55368e16d83269b4334943b74d9f8e261fa2487c94d121d36762bc88e090df25344374d998ffe1e3a570c051006a25e44cc8ae09b2f02541834d7d87ea11926bcc79f0fad2b860d48ae1048535a602780331a01356e027803305b6340616f810a99ff17fc65ec2d30edd259e03e839a91c335f44ec8cbd13a202cc039806f00da156c67f858313aa259c4f28d0113c219146bc89ed0ee6164c28987791ab627344a389b912d2238428780a11ad135e632285130b2a1dc43d08d790ef1340663d8d009b1b1fd438487e89a971e846a54d8780e601b42444d4b8ef2350e5b087d49a6b361c3ec4d119afe234a4b3c967197a3442418c07100de0fd441849679a8633fc2c189d513a21fcc4f685950f42202c4e4880713c21efc65e855b1a9625ac4b3895d12d223b4466853901d634c44e6807300de01b424184890a0619d44de82ad08721e140748d349a971dd44e885950f422f7c1fd8d31138a341416d8d4a9a8733fc40589c9197a2734194807300de01b424184890a0619d407489bd066e26e267fcd7d197a2744059807300de00cc01b855b0b1e17ec67f8d9713c933fe6be89d9197a00cc01b858f016601cc03785fb1b3233fc4f0864513d2156c4e8879b0d6a1ec44af894d12960ca40368d8d0ef2145c4e689b91a8603a267fc8191026272467f89e49b3336643218d0180e632f40368d009b3701cc03886a10d561d6438089dc9b3302cc0398cbd00de00cc01b858f0bf6) (ReplayFast.packedGroup 6 0x1f641fd8a0d1ef6285c5c58f5399d628627a8cf5b1f163d4c7a84f8d9e862f7a7a9c2d1127a239c48588ab12d61f647a94f578a4e3d5a7c5c1b305a23d6c49e8767121623f4455887b1142269c2878f870a6e3d4e55189a714b606cc2ad834d0f1a190c7a986109f0f052c7c18401009a213c43088811f1614e42e880ef1f0d3e2e16885610aba31fc1d682f51b620cc40454f89932a27b454b8f7b14b53e1e1b88177066236c27c2c5231ed93e0e03580670ba93e065428a1314523d1c5278f7f869a1e3c7bec52314bd3dee7ac858d0b163de65678f7796da1f127bac3530a5e1e3a7b9ca7b0b2629ba7b8c9d1000a001c4764f6f86663d327b6c65d0f153dae1688f699e861f627b3c2d11e853d964858f6391823aca7b0cf4501e53d7e09f811301e53d763ba8a8e909b1abc4264f5b8f461ea453c4f598f861f1c1f18ace9eaf0d943c74f5585ba0b7c7504f538d421f0a7a8c2d110aa23bc29b4f4f8e5e133a7a6cc810ef93d2e2c98a269e9321f40bb4f4787f6269c5bf87d89e8b21d45614f4390aa25b27a0c85512013cfe4a48f3d85a2239a79dcf3b06720cbc5044f3b941a0ccc51149a7874a269a79cc7a30f4228ea79acf351e6f16642ce8a6c9e6b2a142c98a789e6708c434d4f319502157c53a4f2f897a1222796ca0d0c8e2952795c23f1bf53ca63be877b154e19242898a129e4f2a044f18a99140617442e7817102d63c962658ae69e4711d423d87589e432e1c6594f1f813a0f741834f1d950a157c53c4f1b951e192450f4f198dd2011478bc4710c593c5614b829b03553c4e0f586409e2308fc73286989e1f399434b4f0d80be1304785c69f133e0902784c6590c713c1e3ce879914813c163248d6c9e071dcc3bc4f0180aa01642da4eff8982126a77ec79b0f3229c277dca7d0abe29c277acef51df32a5c3558a8e9def05740854ef58c1e2a3a779c053009e16e2778c77f13b13bbe54b8a8f14b60eac6594eed8c1e241a76cced915221aac5444dcb8022372a775c011001e0c222dbc60905ae1dba2d9c5b700ba16ca774c05900aa16e2773c79d0f2e2922772c161015d3b8e5338a5f0a3227da763c46b09053ae67638eb89dc3191c3258a8a9dbf0b5c3b7819f06093b76183830d05ae074276dc06d00453b6635286b5150d3b5e28a85d09dab26444f280449da7286c5228a311d6a2a2a768ca7b0a3227f2764cebb1d921ad453d855f14dd3b1e289851713f5265e76289971d8e1ec2767cecb0b1e1412766c0131d413b2e28481350a09219616c8864936702cc2bb89b29d933aec763c7b3076228a42af8a269d8b1e6c3ce8a3a9d870b241368ec184c21a6275fc51312993af6476855f129926c600482d913613aee3ce8d710f621ad45154eb9950214545014eb79452144c5184eb587621e7435a89b517c61eca750c01700320c9271dc0190c8135be34b899f0de1266e0cd899a988f192c5594baf86a627c24dac1b3166926ce2a1857b133e01124d8c095135f0c24183826f03a126b627584910a8611cc2824997932e28ec3cd87b09357148c4d4c65d0f21269e16889a5865606cc17749a38a4626863348790933f1a5c133869e933b05d419b843a9337098c0e749998c0211c46b74997947a157c51d49799022311a005c98f0015255e4c1895692ab264c4aa494d931225324a2c9911289250e4ca8942928326344a0493f930a24fa49bc97f126d24a64bd8928920f262c48348fb92fa23ea478c98111e123b64c388ec92eb10245d7406192f20182475c97911d5232e4bb88ca802b003400a4969802238ea4aec28b1d41008e0068022803f003400f4021801a008200dc065003501864ba8060800f001c0304005800a0182005c9af0015255e4d1800a92ab26cc005494d9352002a4a2c9b10015250e4da800a928326b4005493f934a002a49bc99f001524a64cd800a920f26ac00548fb933a002a478c9a1001523b64d3800a91d7266400548cb932e002a02bc0570015015602a800a803300640054015802a002a02cc0590015005e00b800a8063232c018488391f6220a431c8fb10c50136494804c909324a442448a79252229a420c929108123a64a288e8910b25144424867928a219a42fc94510bd20fe4a2883e913b255c44e485d92ae217244dc955113521564a6885491cf257449f48d992ba23b245dc95d1175053e4b4814e918325a4475425f91b2097a451c8d91181228648388f090f7241c473484d926e21323b3c9430ecd21564a0876684bf228c12f484d9142097a0a7c87b029d013642a804c806321340184847908e00c2424c84900612ca63048b289d671e9c29b4eb18eea384a5fdc79f17f52cbe0098b2e9877203c61d4d0d8eea34326a5c7711a952abe2778aae986f203c61b4dab8eea36aa600c6d91801328e1968ca298b30b7462c43ed8f460fb261ec07118792eae20f8baa9d5f1dc43bd4df185ba37c2715c3671c55373e1a58dce973f0b545cf4b3f8fea2cfa627c607189d31264088c4899370ca464d4c218a263082159c06905652c6e3028b1a856301a415842b580d20ad20bbc06702ed05e60338178855f01a415744cd80d61332267c06b099d3ab63cb8ac49d571e5c58c4aff8f322bfa71dc2631c753aa64058e409d4301c47504e0d86aa38326e4c0731b9133be32f8cee8047005401144e580e6)) (q (ReplayFast.packedGroup 6 0x3e7654a86050ede0b7416f89549ea70ccc1fd887717bd2a961b58aa5132a27b450f8aa109d615e419987c70f8637ac1d18273116a2a3c61a86cf1fce0fa26f6c6fb1f3930c6350861297f700146188084954b13ac2bc88431ea62a94199832b13ca295c7cb8deb186a30dc2c88a8b153206cc7708bfa954b3d4c2bc87c70f8609cc1d184eb10860dac7fc8fff0b2237b458e8551006e014c4f28aa5116a142c4ec90018d9e3a9a7ffcf530af21f1c1d187c309d6210c1b587d907f63ffc80088b5200630d436786d913ba33ac4f0500389d615e442189d91ef630dc5438ceb151122d60d98649116a36c2800c4eb0af2210c4f28f97186e33ac54c4fff8af21f1c3e182730d4213ac42189c914ae0fa46f581290266155c283850b09821444753877d0d9e1b244a48a511e5a3ff65e18ffb8366184a7fcc5790f8e0e8c275884305a214cc4b68877115e3fdc52b8db113ca30d40d98a8a9ea715e43e383a30f8613ac42182d106d626f450d8deb1ea625b47fb8f3b1fdf0f8c5b68b21096a155c7f7850a9ea715e42758843137a37ac2c887d907f628347bd8c371ea6285a7fbc8af17720bc43be80871f7f144428348318ece20c455185991fee3efc546487792e620dc4b588bb12da22bc16883fb074a21da7fbca1d1e8e29641a6878f0a4629a27fac9e70ba2175424f803111f215b2418c36b106227b47f64ff385062ec26f5c7c71bd61f0a7bccf590afa15fc7bc4ff1959e1f12418c2d106d620c47f6c5790f8e1f0c13984eb108637b47f686cf0dc601147f3c1290266155c2858ef389823a9a418c5790f8e1f0c13983a306d600cc77983e9163a20c40758bdf1fce0dfa7f6c5790f8e1f0c13984eb108637b47f68133008a2c842ab8fef80ee3bda7f6c4eb0af2141c28585231fd712d42394fe98e0218e27f3c8a312e53f961998fcf85a23f3a7f1c78b0f1e3f841b2865113f93f863288a509a6b0fec19c8d348d8b1b1401889229e5306cc199877b1292251c5e18bc516be18447948db09fbf26741a98a069fbb05dc2eb4d439a861dea7edcc9703f210ca7ecc3330ef93f5e31586271fab09c40e74fd394363ec454c4fd1855a10ca739ce730ef13f3e1d681af05dd3f360ed82069f970ab44ce4fc9869a292a7e3c1ed039d3f1648285ce9f8732043bc4fc18dea298a7d4cf430fa9261e5a187d48ecf1d9c7d489869f7f19445a9878b14b2149c1fd83a5140a3ef65ef8e9f1f7720dc4b94fa99f5219443c58fb98a4629aa7d4cfa90ca21e2c7dbc52314493ed61fd8f689f673df43c54fb1855a0cac2194faf9eda292a7d4cf351eb63ea243bc2f106fe3a7c21a8113027a03d4045885f10ed3eb65318985139a3dea7d4c2d111ce25ac3ea86f31f4b17fc3288638930f1d9c7ad8987150628cc54f8a1d05a23e924c3cf5b130e28d45048a291462289c75b8fa914463cec1fd8f990ef93ea64e0897f1ef628b47d48a2f1f57192c37a8d4a9f5325fc4e08b8a9f4f11bc51249879eb60b444c38aa1150a287c7d2c3331f47144c7a64d8b88de29aa4c3cf3505a23d6c4c38a131436144c473894912d61de43ea86430de6362a4c3c2d11eb6239c4a4896b0fb20fec4c383330efa1dec62385131552190c53f846f0db23e862ff8626930f1f543798a571f2e33ac54c884d8c9e362a3b3cf351eb61d9c5468a2b151e0b444268a8b1e86261a7c3c2a50e75261e4c589d90fb20fec528834d1ef61e345438ceb0cae2a22426c2d1130e28523b3cf351eb621343b38a77150628cc54f8a1d1546144c7cd81b31e8e3e1a7cec61115861ab441447679e6a3d6c3b38a35141228c45138eb70c921de44a4894711b2239c5af87d91f1b0de429f47679e6a3d6c3b38f8c9e531f6435686af075e21ee201840115cd1d9e168893d128e1d9c5508f9b143d1d9e16888e712d61d9c43d893d128e1f643ea83f50de63e7450d85131e521de428783290c86028431c8f9f8ed60c827cec2d111ce25ac3ec83fb127a251c7cd8a5713ca26447cb8ceb17162a627cac2d111ce25ac3ec83fb0ece228443d893d115623f47ca4f9b86663ca27cccc07128d3e1e4a4894712a22f1446c88c716be24142878f870fb13e5e4c889e51ef62a4a7cacf870a1d3e361688f5b14262a044c3c33319023ca2426cf351eb6213453c8987142227445138a771e8e0b445268f7b14e23d0c6758a73069a3d4632b878c909b21342888f511eda29a27a8c5111ea23db45124f518a223d6c1688f510a2a3e3450f88e712d61f647c8c3fb1f013e361688f5b1f1a3e4452d8b93134d3e467ab8a069f1b3d6c7a38f818f1e0d341a989f49ea30b44542898913aa284c7a38a4f1ef629f4473896b19d62f3453f484d9eb63e047a883f5109a28cc55182d11f1921367c88f85144908960d883a7055208944264f9187ea0b4449e876711ce242c45588a112d61f6450f8f911f27156c29b4f91934e296c0d98f57140e0cc46d883a3069a1f343c686a10c8618427c5c52719f93d467ad8f51146a28244df8a331f162f7c4b6897112e6239442a8905106e143c16780a106420ca41a68baf1446028c0ba85d5086a10e41d382a3109e174424f812318fd3e2e4e0897f07f6288c1a68f7b0f1a28b47c5896d11ca215428782cf1f1f02841904f8b99d6195c5174f519eb60b447a88a1f143a26f44be88e712d6) (q (ReplayFast.packedGroup 6 0x41c454581b305ea021c283509393c627944c885770af601141258ae6a107127401783330662166445783fb13c627944c8840108060fd4168857b008a299c026908711020bd40bb81b30ba612841998a5706522a2c845808705ea07ec0fa90830ba61cf40b38a990586119a841c9e313ca26442648f2515321ba4332907385861d7a836c51109d6278c2008403076235c472d87b30ab6159c83950558ece0dac773891706660cc4501859907f6295c4f183290802100c1fa87ab1e8a243c8428963120a20c42ad85670ad24154841906d212306cc30b508586d63b9c2008403076235c472d87b30ab6159c82ac3310666280c82a90838a4a299a837c1af05e9415619989e320aa41b619984eb151641c45334f9189d627944c88a8b20fe180404c808f0a0a1a644a28471046a01127a2c59913c61004201853305a20ec445e895f1bce2b0c6b887b31e8a159c8364dfd869a1e3a48bd069122e14542888f90922f0fec1fa891700ce019403489c7069a1e347ab8643136e16647c1890110de224c0618dfd040d245e299906f210619361d882d1115e0bc472989b51f9e224c3bb8401080642144b0895912c6247c45c890521222b9c1fd84010806159c2e885cf10ae02e4792888d1152245c32650918802100c16883b10fa62b0c41490170d6219f2842c2d1115e394c7e78401080635c42b38ae6a10722bc1d882d105e242144b189052106100420183b1115e0b4484382f0a10b0ec445782d105e23f3c6b88e5b0ace2124842508f8802100c0268ac310f2423a837c95f20dd423e6b8856707621ecc72d840305a241b2840c95f20e941a6840895f177241a457889e2a0d30ec4168908112be22bc1788087136a258c482895916be22e45dc889320d2144c845508d88de18ba845c511151613ac284908988de299a843c04d210b2184045506987620b441789069210715a408c85990ba141a63be83b1136a0b441788fcf0a66420c2ad856720d1420e1fd840108060b441d8804d10ae2b0c440888d1152245c80b85990ba233ac0bb80b90c9b0acc3268fcca10335c472d855b0ace41ec83788af20d141fe2758506a0d341ec834507d8802100c561507b85a20ec44f188b509d6275c83c851120e2272a83cc77d12922f1417880870a1641de23789caa0eb35c42b38e5b20d310042019068a0d71004201906aa0df35c42b383b10f66396c299906ea0e7299c8389055151541c62378504a0df22f4200840305a23d14561906d905240261289008a0d71df44a48bc520d33f3c573506783b60802832cfcf109221e407a50639fca4186588877ca0bf0514287505d8c0a195c31c505b85a20ec437c86fb050629fc53e837d0c0a195c45e88a3115e25946d889b50f6606b44568a7a96a33f3c1288b511155301e6038958a0b335c482bc85512bd41563608ae6a0a740944ac4c0184560e0a418c5d102ce118c233884f04d621f41f8811102ed1d9e1b58767106228d4504897f138228cc3d184eb0af23fb46f587c70f8628c42c88fef144634d4324864b180228ba7f7c5790f861f1c2758fef1bd5414651686f5145d413e3e387c50dca2bd2826c5ff0c51412e0ba89f090631d9c1b582d110622a14541898913aa284c3d184eb0af23fb43e38deb15020e8c2c883331ffe3fdc4b6504990ea03d2822d045128d411e53f86f514f941163d1893ca087197453450418542119a81fc6010c5140f60d08240a07719443c65039915640de3d19024a06b0b7416f8942a06719147e150318a1e239c471502f80ca01a4104428784fe0a1c100502d977222f2815c3a30f8d30ee61d9029927a242a61dc6a11875409e67c80dea04b0b4449e502395121bd4543502194a61bd452a4c3b8c22182c3239021187630dc4bd852f179940866208f751401407e39a8733054a3c9280ec1b30c8e184280dc609046a1a625fdc3a502da10d2552c2d110a920c63b3836b10621e8c3d389ed143e2a8c54b85791fda1f1c3e18f8915420e8c367832b116a2a3a418c76710622a945fd8aa2a033055c2325015800a0062806c6b70c252fee2cc8bfaa00b0bc408a837e9e531c8c37e4bfb943a2a7c1998af1128e2d7c3ea86f31e522a345fd864314d217fc2378fd58c763d4e315862703323f525fdca1d06662bc44a38b5f0fb2100420187d512922f147f28951120a253c4198d7f117614cc7a989e705a240345fd82f1010e40548028ac3202f21d444e822b201303d41c1500589d640142bd9008a02b1f64200840313ce044408a900520270e0c807c22b113a2b0a5fdc7d90802100c1d183af17f5403637984eb143a27a44c981ad05e6021c8068a950c02266c34f869909221b4c31280450af6142a806c6f313ce33ac54d884f0c9e17fc452863b056607641004bfb8fb20fd45fd87d4a00f17fc3638fe697f7296427589e70a662b0c414849d17f640348078a950c02401c282862d0a221a843638ff51536059c265846520230a8439e500f8de6264c67590051536024c2ff864f0c7607b400c500d93d2264c2bd8503008a401454a900b8c021b4c3164bfb893a29642758bfb2013142c803c46f14d12fee37984eb13d2264c2bd8045200a2a5430086d30d3209841188235133e27a42a5849312aa0b7c5fd500593d2264c6758a9b20071ba47fcc5ff1fcf193c3144f29953e13ac4f386491e52) (ReplayFast.packedGroup 6 0x433c440ceb71a7e2202867c6430c9228ac85b8a249fbb26fc1b587d9080610041fd8a231abe265c7ee87b4a19b129427250cb875643260ba8434a0db27040028007126d3f761d983b515ce1afc35d8a2b20da28ba440c84f15ce21f42508fdc8c9b1d9c440864d1e3a35c44ac836b1dce29e44608f350a6d431e3bd86431eff4204535464d91020dac3b38ee70c9a284c84d8a108c9b193419883331efe2a04861cf8b13f53dfe326833111020b441b587671dce430c7bf90c59f1627e2861c64d06661d9c44082d106d63b9c860cf3120b1193644082d10ece0dac773864d142628447bfc55f20b1193644087670c9a3dfc85dc2d106d63b9c79a8f68a17329b416883b106d63b9c54088b514f643046b890bb115622e485c50c192b242fe5af90bd9e6a1f6285dc3b105a20bc40438db1035a0dac4cb8d710d42156c85d877d1d5e144432185070ed218a285dc949128e22ec85ccb5f06fe14d43ec4f7f87f6293c7bf8ff387620dac54088b514f63fcc5b7896512a6265c75786a10c86297c85bc5ff17d13fce1d88a81116a29ec6d881ad1fe6257c5dc8eaf0c86297c840c46f18713fce7e78a6d0802100c4e9836b132e35c4251856515cd1936440836b0ece3b9c32690a9139e40141688ff31ed119361fd90b70eee19345b789651ae2157c526834d1b6e1e3a326d0b7213619327a4cf830ba2213c08c8f488c9b0fec4e78a4d21023e2c1a689f90f1e144432650b7a0ea426e2af8d712136256285ac13101d141d653a90752167257c858cbb915e141d64e7907516de254c57850af8c8618a2854c55f0b2a35c460587d8a137230482dc5950a6d22064408a1f20b60ccc1988aa11f16281a82dc8810ece287c2758c0715423ee482d5065829a2b0a82dcf6d14d53fde0a39064980f0b441d888b5151e301c4af88af17720bc43be80870a22362c2844c07876222d45478d710ab6301c5b789530efa14448388a6a980f0ec445a8a8f05a20bc40438ab79b16142a440c53306d61d9c7738881142613ac55b8bb106660cac1988a81180e293a5d8c9d305a20ec47fb8a8116a2257c4ac88af11722d7c178837f0fae1f6408a905b02922ec25a8c2d1076235c43d984a316a215ac08b812106fe0bc4804c8af11793fde4e982d1076223e47fb895911722d7c1bf81490fb13fde16883b11ae21ecc2ad84a316a23fdc2b588bd022e0dfa55bc3fb149e2adc19983311502301e7ab89fa956f0fec527840311f23dfc540456b8ad6212447b48f985a20ec445a8a7b11f2257c4578bb905e21df40438511156e142247cc3b1116a29ec4e982d11ae21ecc2ad8ff7117a23e409082f116de254c3be851120e2297a47cc4a305a20ec42b588f511f221cc8048030910314cc168876707620dac7738881180e26ec85483290b321f644b6896b115e2ee45c288bb1ae2396c3d9837d0ace0944423885f110a183484d8a1a8c1b0cd430690ad8a261de2855c00711f51836128808b05ea18340dc50a993760b441d890050b321f644b6896b115e2e1445d8db11ae20dfc1be824f0ace211c4258849110a227c43c81b901ea32cc025822a980f0b441d8836b1dce301c1948333066216643ec896d12d625c445788e5117624141bf837d170a14cc16883b106d63b9c6b88e5b0f66156c2b38251214a1e3c853c5111f06417e424887920bd4296275853313c6211c424885f10f2417c2888a6720e22a2c0d99096a147001c4a24c0789d614cc60390a1a00a0b441d88d710f66156c2b38b510b321f644b6896b12e222bc45d890505e20dfc1be80870a0e14447c188291096419446e889f009604f411586a5213d401616883b12009422e28c8c6aa0f7301c29982d1076235c43d9855b0ace2d4483d85990fb225b44b58971115e22ec48282f1136a0dfc1be882918fe2124043906511ba226c430804b027a022c11586a5213e1464845509f899e175282fd05f01e9401672d895f12b222bc45c9004a13b396c5f18e529fe7166c16883b1213a256445c8b5f06fe0df47f987d6a13b166c16883b11ae21ecc2b38b511052212c5618921213a1f5c4b6896b115e22ec832837ea13b0b441d886fb05061be41be86c3117a22bc4da4b5185a22d4248bc2d1076225244a38b85178a22ec5af8d711cb60dfc3ec85670b364192440c36b0ece3b9c1fd8917141a220450d834d21371e3c2918a0ea133258c7f3c9050ba1220682a8329066a144c2cc83fb141a26ec200840307ea1eac1b5825b12be25644b18bb916be24143bc87d51062159c2b4872b87f61004201804d105a220446f81770baa1cac267425b8b3226ec16883b11ae2396c3d985671fce1f544b688af15862174414825b212d3f9e3508e5b13761bcc4228a17158620a435e86c114322854300869913363f9a82ac401080626ec28983b10efa25245c28bc51ae2396c3d98db10ace096c573491786d61d9c773891720aa0cc41fd8f810a4e148c4fb509781160bd2841cabf0f6541b63318b52a0ab1d9c1b58ee7122e0ccc200840305a20ec44c889e513c6166482a906d12be25844ac8963121e22bc6bf8b5f120a1f5484a855b0aee15ec8418045005a299c41688df2126182c0d982f50232174c2678ee11c39424e545908b08de021c17a81ad20162a4c37a8a990cca30e2841c55b0666100420190832125425628884eb14ce))))) (q (q (q (ReplayFast.packedGroup 6 0x220447c901f0d421f2c1d182f1010e141c7a0c52314952aae3238a4b14a2245e291907091f3260c37986f511f11cae3028f550edd18361fd87a30b3213ac395857914b22054306472b8faa1bcc27588430e5629644038a5519d623e67fa8a5290bf0b7c16e89568e5713ac40a880b0c1b2a6c6758f9c84b743dc2a8417784b62aac3d182d12182096c50d8aab0c1a2a04198859907621e8c168817712da25ac45788e5170a22ec6b88e5b0ab6159c3958251214a0dfa395c25b1556286c306817712d62e148428a8082ef096c50d8aab0c9a1eac40f860d15020cc42cc89e310361c8c21583b10f460b443ec87d5080610043958d7112be258c457890502ee42542bb857b1daa299c84981b305ea213c84388db005a046426785d282ef1e8c3ec84010806278c4f2899105a23d242e882f5109e06b40d9887d151605dc08890028e57096c50d8aab150216643d187d907620b442ad85670ad21cac2888a6710be257c457909490bf13ac8388a8b13c61e8c3d986c110f51cae12d8aab143618341988a810ad2159c3d185990fb2100420189e307620b447a28ac3115e21747a088288c1b2a0450d87a305a24014860425b9556096c50983330c1a3fcc85c460d86661e8c29984eb1762100c47c425b922e193455587ab1036207c215833313760cd41d887a305a21cac4b6896b115e2ee45c288bb1ae2396c3d9856704b609441be884710be2214306425b8f46100c200825a8e570ccc2cc833513761c8c3958d7112c6241428987a30fb2100420185cf0ba2213c43e88db02ee00b4267472b8f461f6420084030faa26ec2b385690a26096c4af8963177224143958778922f245c858896c922f2aac48b87a320aa2f7a578cb871ae1245e55587a321661654802907515e2273c48b50058f4641a480287a320d241ea859c7a30fb241a483a855f216635c287ec62d13361a7287dc99b0c5143e627782df0edd2aae8358aaaa1c3193c2ff86d90c513e8e2b08fa2a0d71e8c7b34fdb87f63e6e1d28e9e9edf0e947ed4b938f460cac43b4aab97262a0c540906b1e6a2a0c50987a305a23dbc2bc84eb0666144455590e11f35438e2bc84eb0aa23fd4248868521c543be16e90e98c121dba84bc333116a19247fd83a3197d41ae5408a1306661e8c168864d0fb20fec527880f14fe192c640877a9f4703bc29c4b938f4619342cc87d907ea0fec7d18a9f14ae203c54c8ceb152618145c98a03069641ac3b684ed063e07b44a2506b8ede0b7c16e89449e8306bc84b4f2791b214fa5c9c7a30faa19343ec83fb14ae203c54c8ceb1526264450d86f31fea29d419880b10f460b4475c8b931e4e06bc7ca4b9385a22e4c4404f2781623ae43d187d913c641f420088290aba3d0479350638b663fd630284eb20c53e8e2cc8fa313ce2874877851320d60ccc4f387a30fb20fec20084030a262e6c3b3894912a22f1448290e921ea3fd2831c76f05be0b7471d4fa38f4616643ea86f30fb20fec168864d1f4628344078a1919d6285c302851320c543de0ae8556a0d70ccc3d187d907f610042018fd9129225445e2890521d241ac2ae85d121eb38f40bb50f38baa127c2e850f183de19027d1c3330f460b447d150ef8a32437463550ed981e2a1a875c12700ee027a86cd0d9173543a63d187d907f6100420182d1075e39447a482f0a1cf0b441d28e9f06fe439645d88cea1c72db43e550e18b220b441b58949178a3cd486fc4eb0af2210c2828507163a1544043812700ee042c25382f100ba013c1d18497159e1f2a728c2d11ca137b60d986491bd943764a490db8f463cf286cc951120a3e0a831d04516021de27eec6cf0f9539461d78e5097271e8c5c94fb7894620a269fc89d04553266367862c91030b441d78c9890630e0c11186988ecf0ccc831464d86d61d9c773864d146a28a469f8a270abe20c444090db12d522065148a270b2a157c7ee483194120dac518883112da25ac5dc8b8521b2265a418ca311452289c2ca855f0f560dac3ec840308020fec440895f12c62ee448290dd14461f641fa89bf145227c41a58eb7106122065148a270b2a1f641fd8401080628c42af89bf06d6265c3da86a104ba0ed48678881067a14647578bcf21ad220651889bf110228a269fc64d0ece28d45148d3f21be3edc4b9425187661ecc128837c9f6f20dc7c589f121c23eda7c3c6f91f0d4386194834d21a6288a86dcb85112a436a86fc64d0ece0dac7738a351a7e28a42cc87d907f6436e511834d1f6f3edc3c750d387f6432a69fc64d0ece0dac7738a29141228c469f896d12d62ee45c290db0ab6434c4f890dd867a14643be50d3946213ac5048fa70c92434a86dca3114121ec486cc6a1219e3e9e75b87789a7f1934518876706d63b9c51a89bf1452282469f833d0a321df44a4895117722e1448285990fb21f546f3840308021bcc86b85671f4d435e3ec840108061ed43d885cf0766128457350d581ea0e0269fca3109d626fc5148a090f560dac4f88d3f12be258c5dc89050b321f641fa840308020fec511834b1d6e1de441886490ab6434e5158a2521a314948384d3f937e28a469f85670ad216643ec87d5080610043798fa7958620a41d987b30d421b043598a2b145a180434c899b1f4e18b269fca31137e28a450487b50f6222541d983b50d4216643ec84030802) (ReplayFast.packedGroup 6 0x142c7ee87cb21d61b8c58e85570982125a83ac5791e693b3686f8bb18a4a29aa43bc579212d07ee27585790a0d05de326817703f6284c43b8a831d9a20545d88a4e9c7b38f40bc4bb186560fec3d1907517262ec283ac32b07f6274c3d187d912d62e145a8853321752ec65d885331e693fde2668738934314bc4d049979096227c1d882d1132d3b360bb864d03f621dc410834d1a7d378630084eb0a0e14143b7808f05ba3b3269fc9ab14bd21de50989d30f460b441b5880b100e293c53f83fb074a0cac6f088d1119e233445788bb16be3f3c1bf837d0fb218363eb81490506094656186f51a7d07ee0fd860d0f5605dc3d1864d06d63fdc8548251143220541f58bdf102a283450884eb12fa26f41d887a305a225b44b58877115e2e1445d8329065a35c43d9837f06fa27bc2ad86a101d6088c29385070a0a1e4404380990ea20bd40d68275008a417e253855684a31e8c8548bdf142213ac4dd83b105a225ac5c288bb1ae2396c3d9837f06fa09442ad85670d421a9435a80eb0446212450b8a1510f2180434c8b1d0aae130c07a813b0b713fde0fd817707f628341a689ab141d1cae2758a1912fa33ac3958a1697c72f8c6b84fc597c60bc2552caa512bd265e7fb8c0083f718343d581770c9a07ec4108599132d2e4e2758f34932f0ec43d182d1132e3f1485487d912da25ac5c988af170a27d45268d710a4e13ac2ad90a10a0e0ca404382f503661e443318a509f8b0fec4fa852706a63d0632b8790932f1e8c198899721521f644b58b93170a293427590a0932f1e8c1fd899721362932764c46f0a11265e198899707f6195c7a08790932f13ac1fd89c913060ec416887870f0a265c1788b35136a021c0d68a510a0e15ec2ff8b2a932f14cc1fd89c70f4622ac5b788b912ca423a0fdc59903f51726321879083f718340bb87a303f617241a6899712d62e146b88ec90abe268c52e49978b921e8c3ec860d03f60b4482b87a306d635c472d89970ace157c35e89cf10f5172632681770c1a07ec2e4881514020d9484a45c9902a1e8c16885c9069a3d0c1988eb50f461f6467589ab2126100420187a305a20cc484e907b115e3f3c8608fc50abe35c46a385ce9f8b273c7e24e1d8abe35c22e4c34d20e907ee0bb864d102a18341d884eb210a42944b6896b12de25c448788af11ca2e1445d8d7f120a35c42ad90b9069a1e8c1d887b30d7a1a943508d710ace156c72d84eb0a660b4470e90a106fe0df48538507010e0bd40fd81f50a6642f439d806b0b92417a85ec2230de61be4115889f10962bcc4ed4e1d8f460ec43d986bd1ae2159c72d8401080642f470e50c180d63c9285ec5111f062b9a85cc2d11402149c1b28507010e0bd40d98a89216719443c850a588561e8c1a68815214a33ac3ea89ab2166243c3798e1d0a4e1e0c60789fe9c3b26ac3c886430ca229840d98e1ca1671e8c3ea87d90802100c1d8890112be396c3d986b50e4e421c85985110f2142ce7c190f50ba942c64878610a14b280484ac9a914c942163d182d11e8614cc0bb864d102a421430650938a221e44843c65114c142161a687a30fb226ac28a907519d641ec45789cb1f8b0cc47e783b105a2100420187a3213a41f47928fb1202e159c7e288bea0f7100420187a305a20cc484e83b11202257c7c18d710f66213c2b386bd18fd41d64d58a648c1b1664306864d02ee2874405906f941a0fec3d18f6aa0d30d944d4501f9e8a29a24d4c52f135140161d1837e954b1e8c5524fb587f6292a7a2c65d0c7118363d182d10c1a3d1453b8595200a3ed452c500582ee18347a28f9ca003230447e4fb1866222047e788289e8b41ac7a24f9587f63d261d28fb09e8b1e8c7a283fb21793d16326817710163d244fa83531e893d561fd87d89e9319340bb8807101602c47aa8973106e3f6c4e4801f1e9225cc41b8fdb1496148c32e8973106e3f6c52a896f1afe25b4487900520021a847ca50018e661324245846f20013e564b988371fb629342ca87a3216e29440d985151f293d26403880b14aa260c37986f51e92294a802ca550c8e29447f9c46f090d3d56198880710163d543d187d90fae16542cd89cf149a29cc7ed90e70df2234402688af10f2220407a4f55900e202c3d183fb149a260c52a859519d61f5452986f31e933d1447cc6050f0a18ec18881ed0ede13b400c460d82ee14cc30688f915562e4c7f94aab8f462f7a47cc60d09d614cc0bb87a305a2193440588070af223e43eb896d1726243c4578a5515563d544fa85270a0e1414043852706a61e447a4900505ea0e8c3e586a10c3e40067fd8a509eab0b441b58f41066202c42bc84eb0a0e141486f808721d60bcc178855703660e8c2608a5120021f2a47cc64d02ee201c40585330f462f7c5c988f89e8b26ac52548f991f22952306c1770c9a18344b6896f115e35fc7a2901f06523d5282acedb01d1407e19883fb080613ac168880b100e15e44e389f514aa2aac2938507010e23e4801900505ea0e8c1d787cb0d42407a802c329036629444d18a4aa0070b441d6906e9e8b19340bb860d12de35fc4b688af07f63d147f9ca591f3b0d347aac9ab14d13d161fd840309d60b4440588070af229547a289f50a4e0d4c28385050f22021c7a4c2f105e60e8c0d987cb0c3e29427a2c4eb0af22aac4e38fcf05a2)) (q (ReplayFast.packedGroup 6 0x20ec7d38599102a288c1fd87a314521f6447c8a24a1430cdc86948f9902a288c4b58b85112a157c51384eb0ab60eac48b8a2b196628b4380897f11f226aa84ed095213631fc2b386bb0f61426e2b483b50f693e9e32684cb0f5620842e68fa7107542561d990638d7a1eca7d3ca25175f0d344d5483b89961eac2e68a351452193440f881b0b3220ec3d187d912da2ee47d38baf144920ee51485990f4628245128baf1f4e251c5af883b0fa93e9e7d38a3090772894200840314621e8c4df8a2910760cf44f88eb70ef225244a88bb9170a24146f390d70ab6159c2af8ae7144e0ecc29284eb0f6641c43608a2a907728c4514877b1292253c5c28833212a10042018723085626fc427885310762294445801b1f9a0acc015802f20c542563d189bf0ef625444828bb90a32379c4a48b8521ae159c39190638802100c3d1882d10f624b41d986fd0d661eca5d7ca3114122ebc39f90ce975f28245188649145617fc78444cb8b9a28d4514864d1466132c4058807145e16645118baf145124662ad8918975f0fec3d187d912e620dc50482ad1fea27c45128baf13513fd619b81750871132e2e684cb1465306630286cf0ca643ec34c4ab7894e11ca265c5cd1462282455b8a2b0c923e9c2e6864d1462282455b8a2b0c9230644078a2f145228d44a4894712a223645af89050996418c2cc842b146a1e8c4df897f14521f643ea8ceb080610043798a2d1d6e3fd42e88a271f4643d2265c5cd0c9a28c45048ab71456192460c880f145e26fc5148a350a32418c2cc87a312a224144a38b5f12922f0c3ec87d50b9e174483e84cb0e4e05c473d8828a0c717345148a350b32251c5af8949178617343268a3114122adc51586491832203c5178a350f4626fc4e0897f14521f643ea8ceb080610043798a2d1586418c8718a270ac2157441486b91cf706c43084c198b9a28d43d18a291412288c2cc8d34956f17345188a09146a193473d8f3b101e28bc3258a25146228a455b896d1d6e3062847d0eb0a1539ee2e68a350c9a28945188a29156e25b475b8e7a980f0fec8644ab78f4616645ef83fb1446203c5178ceb145a1b3c43bc653216d1736326836b02ee287c2e68ee7076221dc5508ab70656296c40a8a9d180e2a3c83ac6470d6a1ecc812c95f1ddf243c7fd4c07943e21dc5508ab70662281c194908e956f287c43b8aa107620dac7738a85156e2a3c75a89b5153a2dbc5e2881512ca233c52d8d711cb61ecc77786a1180e40945034c079e3a13ac4ca8527180e023c38086050ede1a640d38e3aa04b2a142b389eb0d8220a48658fdf87ee0fe45614ab7943e21dc5508ab716de25946b8855b1e3a13ac48b8a6a956f0ec416882f1010e2cd40d68a1f10ee2a8455b8a6a984742646b84c078ab641fc78e4ab78a4619a42378c230c5521de1d88333116a2a3c43b8d7112be22bc5dc8b35035a431a43bc3331e3a13ac60345cd82ee287c4f58a850c9a2a8c43b880b100e296c54e83a506560ab42e68ab7151e06cc4d3864711622f146bf8833119e080421d8433050a05cc2e3873d0d6e1ae4766c82920c92ade5428a1f1016296c4038a9d055a0e9484a8a1f1016296c19583a505a20bc40438a850b9a2e4c83a8ab68b9b287c4058a5b100e2a74156832b074a27ac7668a8f0366269c32388b111562f146bf8833118e233c1048201133a10ec7ef843303b205cc1fa83250142143c2e6873d00361adc35c883f108d3b3650f880b14b6201c54e82ad074a42547668511143e202c52d8807153a0ab419583a505a20bc404381fb1eb6426c81288cca137287c4f6899d08763f7c503816701d226840114ecd943e202c52d8807153a0ab41d28ecd212b2f14467899d1fbe281c847c9a114d53b3650f880b14b6201c54e82ad06560e944f582d105e236c404381ad1d9a423c2ad85791eb629e484a8173210a10ec84bc837121142561958fcf055a0e9466588fd119a173c2e884332127132c0b683f715cd423e55b876920ab19443144ecd9016296c1d282d1143e0cac1788087100e2a7415686cf152e2c94466899d08763f7c50381671342149c82a4b2585a21e9c49e487782ee287c55083331546193443b880f14b60e9445a8a8f0db2424c4a48bc5164a423c503859105a20ccc5e2836b1d9a3cd2847ca5b074a0b4450f8aa106660bc4043836b01622e4c2c88f350af2437c2858bb188de14c2592c177150a287c5508aa30c9a21dc4078a5b164a2ec47ad908ea1271dec32190b714d5423e1688c8118412ec61d2833305a2281c5428c2112922f141788087176142160b981210ba12c9619983a513d614648458d1902ea25244a88953178a241441b85d5086a127c1fb83f91f622b0a43bc1771542287c1998a9d0c961dec4a4864d10462a8c43b8b25151e41ee0d9890c964b05dc50f8a9d140e2c94199864b0ef642144a34b258666192c3bd8949178a27b44ca82d120f615e427583a316da0bc42388b24a0f715e44f689950f961b8c372804501322ec65d881fa90ef05dc50f8aa106662a74325877b12922f0c4a38aa320f62a3c43b90859eb6409283dc1771542287c1998a9d0c961dec4a48bc515460b443268d8b20f60e8c3df87bd05de0bc40d680870c5a1da4285507b82ee287c54e8aa10c960ccc3bd907b0f523cfa83dcd8b01622a8c53c84eb0af2) (q (ReplayFast.packedGroup 6 0x405a41fca9906660ec445a8a89107e1e8c4558b5f0faa1bcc7ea8a64907f0ccc1d888b515120b4459a82f1035a021c532846f0a1a14242ad87691ae218ac4af864317723aba1b7c83b107e0dbc50e8c3b18663ebe2948a0e98671644404836b1f5e30cc2ce8a10a01f0a9c2194faf901237f27b7c18d0bed30ee50c8c3b20dd3d1e40485830a1a17f42fb84bd095a1e2c23b84e6987720244be89bd0f460b447ac906a86df20fc3d182d110763d1c1b78c3b13ce2a6c52c83fb074a0cac7b74c3b8b220dac4048c3b201e14a47d785730f861f1c6ea827307d204a409785550bf212ec273500f987620242c8836b18663eba7e4c3fb21bd3ebe3d182d10b46167452689cf07f60e9419590df11a2233c46688af11762d7c1788fcf06fe3f943eb811515861bd480b4c3b8a3e20242c8836b1f5e30ce2b985f70f861f1c0978c1984e60fa21b7c36f21c52746275856f0a0d0dbe80790410a5230646208c19208214a429688170b221e8c168859d13a20dbc19889fd12f627e40d98c3b18650dbe7e4836f11622444853436f86de25b448790a686df1bd43d187d714c206cc4178db112160dbc56a8b269f933f2453151098c8e20ba87bc52914c93ebe2ce8a729e8f20fc41d90f71e8e2a6c87d8a589e8f3d1c87d8faf0a52292a881c5890f8d3ebe7a390fb10123eba880c5f70bfa12f427350fb865643ea7a3c8090f4629547a38a890a3e2d2287bc83f21ba20ea871d0410a5229a286ec51f2081429e4178a60a083205c6fe482f836620ba7e4c9851eb1306640b86510f1a30642158fc8a01f299460cc817110714a47b6483f8f4620ec2de883f143a26ec50d8a192082283479d83fb11061f647f287d70de61bd450b900f142a3064507500f874a0b4455a8949178a22ec64b837d06fe06d40a4900e91070e94168896d12d625cc4578bb9117620dc64b82f1156a1df41be837f086a093c08a813d017606e40bc8883110d410641f8a1d10762044820897d137a28741b5859d1fde2842820ca19214e20ea7accf590b12410286dcca7218f2fb467550a78f460b44408897d137a3dec835d103142d3dbe87190de907f20fc7b78a64a01b01ac034873a9fcb1e8c2008fd38df21f5a5c8c6e317213f3681781b313ad3ec60c6834b08c52746037807313a215cc2fc4f6fa202299a79fd0f70c021b3c00880130c5902ce0598fcc9a6b003c00985830a1902ce0378073016617f241fc83b107e439c69a8a9b14b2429c1fd8bb521bd34d68738d35218e3cfc86e8fd29a6b439c69a8a9921f6295a69ad0e70f4623e487d864b214a271c4a4894717862f145af8fe50fb21f5467586f314a630648068a5091f3439c3d18a5507f634d43ec896d12e622bc7b7483f9f620dac41f88f922022a7c4f289910b3a3fbc53a50419eb23fc41f08dd89f9b01bc03985fa9f53160c3e348f991f22a6a13dc01b040b0824102827b056523e64c789e106d616747f78a72907f3ec43d1883b21b63ea44f38a9f214e0ccc3258949129e251c4198b5f0fb21f5467583f5080610043798a9510a62b0c41f888b0c0a23e4502801b031a0d2c8208fcc9f531e8c41d8fa92202280c0c6906b13ca26443ec87d519d60fd43798a930696118c302846707c62b941458ec2a20f133401888dea20b13242fe510391ce25ac675510185a20ccc82290a4a1ef2d1c1f189789f5320ec87b87a305a23ea437a8f96a1ff22c44888614a1ef0cc43d190a5128e2d7c3ea8ceb0de6160c7ea90f7205622d287bca87131627647bd4fd588de17fc3298fd4a1b71e8c54c8a9b13c2263c19990db0fb225b45dc877b1fb2190c32485111512145c50090b78b0611bc85b850d0dc61b9404c8044a1b7263c4f083f5219228040c6852b0696118c1f08b6d1bb213742fe50c9a1b625248644fb190763ec487b8a6521ce299c8528953106e3ed486f8a4aa1f71e8c1fd90df1f761f6287bc81114d142ee29084eb0ade15442fa84930922139a7d8c83b1f6242ec40e90c721ba439c79f8fd396de2f144a988cf1fa5439e199832b14ad3f4e8528fd29e7f431c86e87a31e7e1f5c4b68973177220dc6238fd29e7f431c3d186f30dea3cfc6238a571526269c60c8a8aa1bb0fec52b83330c961dec4a48bc507f61644168836b0b3a437452650e391a2233c46688af117618365af8fcf06fe18341be50df874a3f4286ec51d21bd431e52a83fb218e28042958a99066629541d288b51512433e2ce90a914e5431e54c833314aa0e9445a8a8905a2431c3bd8949178a0bc40438c178a3a305a863ca99218e432628b8fd8a18f2a64199894912a62f147b7c8371edd42ee40890dd214d42e628e90a98ade13ac8384fb18f463ec43ec896d12e622bc5dc8837214e20447e983330ef60ccc3258f6e9fa7295c1d28fd29edf2a647b78a549f630fec7d8896d1772429c4088a571e76429452a50a7953e2a6c19990a58c961dea7d8c3fb0f461f543798fb114b2295c79d8a55138e192c675877b14a6252460c8bc3178a29447f2900d836622d41d7900d10f53ec63d187d50de6100420183f51022279c54f8a9b0666192c675877b152a41f44298949129e181441f888b106623e4502801b031a0d2c7e682a108be0e8c45a90a491f32f145e1864b13ce3ec447c90a5951a3e9e329863891f306cc806483b8c9a173451a8a290996) (ReplayFast.packedGroup 6 0x1cac418851d141d20c63e9859107f6283450c83b10f4620c419a89ef0b3a28440c68a190ade17d426488890f6625846bf8a0f0e6642a4490c6451429222650c86b50d4a285450b90a9217520c61d882d1111226ec1d887a31ae21ecc84a86bb0d6a21ec50a856514221d9e8548a0e8e57286c50c89bb0e5614443b3833513de14ac507476787621e8c3be8949128e2e145af8d710f6642543b387d48e57286c50c883106520fd43d1892112be25644878b5f0faa1bcc4cb8a150c8a30ec3958d5f142130ee50c8a150d6a26ec1fa872b14222bc44ccc1b50c21265e7ea8a0e9243286c50c8831066a27bc19483b10f4635c43d990950d6a1a9450a8a170ab60fd44dd8af11bc22842456c50f1a161df2418c3b105a220c4444c95f115e2ee41778eaf156a06b43218a152102283a418c9bb07621e8c1688d710f66425435086b50d4a285450b86010ece1f544b688af17720bbc75781ad215d1d9e35d872510f63abc5888e508c1b0dbc41d825110621d9c444851f0c1a0cac194833107621e8c83a892091470ec43d182d1170a22ec6b887b3212a14d41bf86bb022e15aa306c60d1d6a0ec43d189d71692194440b89c71f92234446785ff115e2e1459a87b3035a22b2306c3b10f460b442de899712be256445788b90c19222628f83fb0ece20c444483311146271c5a889b691470ec43d1907507f60cc419487d30b220ec43d182d113321724729895f12c222bc6bf859d114627442b7808705ea07d4700873b0d4a132461d88170be5394e1fd859107621e8c6b887b3212a156c35d86a510f615944518c3b102e3dba61dc3fb07ea29446f08a52911320c41fd876707620b44444895f115e0bc404389d10b3a228e8208a4c91130fec4518888933327d440b8f808ecf20c43b3899906560cc452a8a0116a3205c7c549998f460b442de905713be265e3d1859d16a11d9e87b87669063147c3d188311ed523a635a873c906320c44cc88e921f6265c600c6b512be2a96487901c93331e8c1d887b30d6a23a487d899786620ca4490cfe30f22205c7f048e98802100c87d83b10f460b44451888912be256445788b911822d7c1788fcf19d62b0c44e822b070604544148c3b202d228e82089c691131e8c1d887b30d4a1aec6b8909510f6100420187a305a2394408b88ab1172404a418c7a31ed61d9e1fd904114a9146e13582c884a30dbc41d851b0ece0944418883e84a309442ce8767106216443d1905314ea439c1d887a31ae21ecc2ad86b50d4a2a2c4448a9284a323a43b3883113c60ec43d182d11242168429a895f12b222bc45c8b5f1f9e0df47f282510fad14d62d083b10f460b446b890950a6a158c2b2837f1052228c56189731fc924863b3883107620b4453a892112be22bc178808713a124863b3883113c61e8c2de8b5091d31d9c4188aa511d123e635a873291d3278c1d887a31ae21ecc84a86b50d4a2a4c47c88e9151523e65788a7491d3156c1fd8a570b22222683f8b1d215243ac0c690ba90630ec43d182d10666192c8528949129e251c5c28bc5117635fc5af8d710f6642547f28e510d421aec352883106fa42f43eb48319ca20b441d887a30fa6403463f8997113614d4600476787621e8c1688a9913be0ccc45a88310a223f643b38949128e2e145e288bb16be35c43d98e510946212c49086c311120df433d87d6911325245c28d710f460ec43d984a3178a0ccc728887a90632a6419983b1116a2a248678a648a370dbc41d88890a3614444748831107f147453348318a220ec43d182d10666429445a88311292251c59a8b8516be06b46b887b30fb233ac2ad86a1107e276c4eb86050c5a13cc83c48e987621e8c54c89df06663f643b38949128e2e145e28b5f1ae21ecc3ec8e51094621ea444c7a321ce222487d883114ae271c852894716be20fc3ec488991f22a6241fcfcf07621e8c8528949170a35c43d98e510d7621ea28dc83b06de20fc3d182d111120ccc1988a03031a3da444483330662280c4f183b10f46146c4558b6f16be25943ea8ceb1ae21ecc84a86f31526156c35086b515e23e4453a451b87ea222419983311406278c19483b10f460b442de899914ea100420187a310a623a4729808701c6028428d850f11c62e146b8909515e1394e3d182d120064164578c5630aca21ea4ccc3330662280c19489d109d615bc04380990a0a0bd40d98a8b08e23b544cc896b170a1ecc3528de11525266654587d519d61bcc54986d31f2122264188888917b228c4b2483187621e8c168836b11562dbc45c8b5f12ca254c3ec87d519d635c43d99095214a1bcc54986a10d76278c769860110f6045c418488987621e8c16882f1010e27447b482d107620bc4043836b111225b44b58bb9170a42946b88ed30ab64224286488988023f3c16883b105e21e8c675899915e222f444481db20fa019403489e30c964294619cb59040d22f642e889d045630cc1c18855117930ce077808a95e33f3c16883b114ea30cc8528e5115e126663d187d519d63f3c16883b11ca630cc4cc895f12b22ee446090a513c621ec61dc5630a6d26661688e530de60ec417880871f9e3ad43d18d710f66156c2b186a10a0e14343b484ed002638ec4cc89d710f526667e780b107ea21ec4ed89991be201740574c338802100c3d18a75139e429483e89491176)))) (q (q (ReplayFast.packedGroup 6 0x122283ec267073d41e61cd8265074141d63998b5d0ef541be0a885f4a0d7349c1cf82951cbd41660e58628a0a70ab4325873aa027191c35a82ad12d625bc5c28d7f20261cf2822c6470dea183c81ccdf3206f2f0c498501da05220ba80bc3bf02de10ea809c6b520071ecc3d883bf077a127c88349ad89d627442b790eb0aa626b42ab4f4787da355c6f944518b061f0c3e382731e8e011425885f30bfa11447ffc157031d3d1e09781331e8d3fa61a38b3d063e01d420e80ae9fc70d1c1a28eb89fc30e443d48a3c9fb340a43074fd583961b4c3688305061204cc0224fc98f3a3ebe1c88a3c9f232754003800512993ca63028fe89e4f0f0436087b29e170d1c18f4c318c0e25025cbc1e706a20872596c5070a1204dc5cb49939e3e2cb241fc01d090d10063b58f0a817b1004271881906621e8c41f8f27017a22ac5b78b5f12a61f642c885f30b062a7c1d6c6490ef502f60d9881908560cc43d182d113260bcc05e83ad153e19243bd8949129e251c5e1883316be08243eb82a10de630c43ad4f278a2e2a2a41fc4e3103210ac19887a31e4e20fc4c9c3a31b6206cc4c98a8c9e4f22ac5b78b5f12a61f647ec8591153e22262c185f2907f138c1d68a9f1fb2251c5af87d90b2217cc2ce8534804720ec41f80228193001c00b402391120dbc41d836b1e4e1eac06483eb103202cc1d883f51e52008c7e44f2991120dac79387ab01923ca41f5488986de20ec1b58f270f5603241f5881901660fd44448f910046280a7c8c33311120dbc41d836b1e4e1eac06483eb07620b447c88edb1f5e257c45782f1010e265c4fb4fcf831a03a27d7c7a307621ecc350836b0f560fac4fb834b031a3fe4074826f02660fc27c8c36f10760dac3d583eb103202cc1d882d11f22257c4578b3505e206b40438665080211bc006850d0c5e1614374488986de20ec1b58f270f5603241f58819016602c400f88890802299a444c36f1e4e145c4444f9190760dbc40c80b309c635c42ad85fd031a007c20040c99e4e0ec41b7883b01923e447d785211f93280c4fe8fb1866622d27d7c51d1f5d3e467c885210a3a27da7c8c5110a3a22245334f818e0218ea444c33107621e8c7ec8949170a2f143d98b350d420ebe0d68ff881933c9c1d883fb07ea0dbc41d83af21ce260c4e48a57116a294444489f514961994200846f0192156c2c28d710dd2257c31788af035a2cd2064c46f20e214343b680d901920c82444c3fb076222d452889c90162007c2008a4a875f0dbc41d88191e4e0ec41fd83f5075e3ca44448f81116a3e42794c83b06de3c9c1fa8f291f5f0cc453383b1116a2982794cf291f5e156c4af8d709f5f0cc44578bb9136a2a2c28b877c9e53138c40c83b10f4617cc2c88f2911562dbc5af89650faa1ecc37986a11ed719643aa4f29866202c41d882d1136a0bc4043850709da3b946f88906875f0dbc41d881907ea3ca41d78f6a9f233ec45014f8186520ccc231818d14053dae7d889f69ed3003c009850c875f1994271881901661004006801f075e06343af85fd058616142c080449e5320ec1b78819016602c400f8f2908022612794d03910760dbc40c80b30162007c1988f2707620fd43d182d1166a0bc40d6808708020ebc79485070ab64162794c3310ed218a43219037128e3abc53343af903202cc3748585075d3c9e1b7883b1ca60dc276ac66f14d13b4e28f8dfc9ca7147c6f0c81317990dc641d883f06e133862388ce0907f20fc1688511208a3f6261dc1b30c92184a011c18d0696119c13583f1026e04cc2fe80e909c6008a5a6c4e10bf9265e0c6834b01d122265288fb113f90ebe40c86e903160eba418c59d14dd0dc61fd836f06e226444f28a9f1716295a3e6c075013d0dc61b7883b06e2164419983fb111222d43e689970b3a20c24cbc80d0b0634d405985f309c613845b68a4a8f9b0ccc44488b507f60fd43e6488986660fec1fa8b4d07461f361d689e9151a265c444437186660fec1b7883b06e2279c40685830f9a22d44c947cd86660e8c3e686d913ae2d360d98649114724344a4877a86e30dbc41d8371066622d41fd83f506de20ec1b588a31326296440c8b4d140a06341a5846704d60fc42c280990bfa17dc4e880e309b602ac2dd4b4d866622d454689e9132f02c400f840114d1264e40685831a6a02cc3e18b8b0db22942451c3fb07ea43241d6888994b2281440c8fb08f270b0c3ad440189c62d321d6c80d1f510dc619983a306e20eb45dc877b0c92100429988890f26160c2c288e113262a3453486e910ed1e4e395879291131e8c37987d51e4e25aa200c5350e5620c21d7c4650e9e17f21d6c7a312da23bc1b883a306660eb43bd86490a7e14d41d78830875b1e8c47783710a7e0eb21d7c7a311110eb61d6840108060ebc4a48bc30f4625b43ea83a3066614d44cb8ded1145265e416892d1e521f52451c831111320343e68fff0db229ba418ca77151a42a45344793951a3f54534472b901a1f1a29ac5830ade29da1b7c83b06de183450c872b0a6a14444dd87a30b7a148428f89ef143631ac7b3894911461f623b3cb1105e1093e127822a8a6b0ec43d182d11ece1f642c8853512b222e41bf80eb0b3a2dc4508453593760ec43d187b30a6a1ad4508876714291cae1fd8a0d0e563ebc40b834d0f261974507472b9436) (ReplayFast.packedGroup 6 0x5cc0b68f248e63000c00082d3126e44644a2916d131245648b18949178a0b6c4c084cb1306325c0da8dcb0bb2002c4a889050e6245a26e5c00300020b4c49b82db1302132c4c183a5224a0c6c8b6898922b2458c4a98837129e35fc32685d9001625dc21d873b086605cc8494cf78996260c18d915922c6253c6bf8949178a000c00082d3126e0b6c4c0864d0bb2002c3b5801300220ab44d387351c9e262a265d1150ab645b44c4915922c625444828003000244644a282d3126e0b6c4c08dcb0bb21dac01d80130022455426587f91a3e105486f85910ba2059c67b88fb204e11941d187c11f624432813c291059133de8b6898922b2458c4a88905222a156c00080031b96132c68f85910ba2059c67b84150ff20c6c4a78d7f05b619342ec800b0ed600ec00980110692118c23387c105420ae431687350482262c351869d1281132e8aa914e8637000400182d3126e44644a2876b0de60c6c199917112f90c6e379916d0006000416982db1302372c3d5876b22aa0c6c86f84cb17c2198449f431ba2aa45648b18949178a000c00082d3126e0b6c4c082cf13060e94178831b204e265218dc003000244644a2916d131245648b18949178a0b6c4c082d3126e260c64b83a5007600e41f486f3222a156c4a9883712a224146e585d900161dac009801122e625ec18d87f10fd616443dd90850b9e1744316915102da262c4c681b50dee430218dc30f063545ce74f8d1907ea16443f8517183ce19025fdc3f917f5437e6e587f91a450c6e8b68039001e0034213831b21bd45be3d1916ea29f453c4ca516f880639528a7c2db13021e8c8ac914f22c7000c0009119128a19348b1516d9b961db4009800f0b06142a8b5c7f70fd145a68ac8dcb0eda004c00780030002142c2bc855b11da164c2e7516792a224144a78d7f0e7610b42eb438b8716090267bc03d19ed45466e5876b007a1f143e587e10d2e33de2608cf69b97000c00089551b9645428b2c1e522b70ae414f4dcb8f3a372c001800122322514326915922b61ec44af8bb922c745543bc516190221f1a8abc3b11cd1443e0f184110649193600180010bb2002c88c89450ed6190c322864c9b97000c00085d900161dac0098011221d17668aa8003000244644a285d91b9625548ac880f130644943be8947059e24f4001800122ae26543d19150a2bf06d41db82ee9b9717643b68013001e372c4c48dc10bd2142a89fc3fb22a1449600180012232251419791249b971eac8ab91550bb2000c0009119128a16f440f915922be372c3bc8329227d457e8ad9157132a1e5c4a48b850f6a0b6c4c083b12249457611e8698a2b71db4421c55b1085455e2ec88031306000400187f512aa455488c89450eda004c00782d305b624dc4c0832f0f3a370428585110ab61df45c38c5aa2ab000c00091191c831dcc4a245d98bb245547208995061e1faa720ce411306000c00082d3204e24da8aac5d90652000c0009119128a1db4009800f0e1226543b8915522ae372a8aace411306000c0009119128a1c244ca87710de6251c5af91511a5b1e8c69651418f4a239a720ce4122a9249e49386fc9c8339048ac91409c83000c000879f0f2e1e8c4a0895511e21b2472051598eda004c00791578a2214228a0c5d90652000c0009119128a1dc48a78dcb8006000488c877d128919366e5898a8bb3000c0009119128a1db4009800f05a624dc6e0850b0a22156c2ec89950ee2409c4ab913f0c9a25543bc8949170a35c48a8464d8006000416989370bb226548138957227e44644a287710026003c3b6850b0ab6370428885792282160c47689890f421de44a3895116be24143ec85d107ea059c2338463058a0f3c3268980a04f000c000902722a1451e3cb8c5aa04f1e8c0018001223225143b88013001e1db4285855b1b82144419783a507f61df44a48947170a2d7c3da87d9228225522eccb8d084e451c1698b8d082a260c009800f0eda0004001850b0ab637042889119128a24dc01c800d0e1e1fa42c885d9131243dc3b98c211a32251c813897aa2ab265420a8b8ca27b25f489e8673130944f60068011227944fe0018001223225143b5800d0022190c6e5898b0c9244fa8a9c4e30915454616d88f0a29f0b3c640514d8c9206cc8a5cce30ef545260b1815d0739451e2128060a28b16ac58a51438b5a018218cc3190c7545063b68013001e000c000850b0af2160c4768595131144fe4be913d858a088289dc7110e1e01825e3c817178d44e631d828d058d44de10e8221051a0b2a89ac3670f1d44ce1568200a263190c0018001102e1ff44098983132a002c3cb86b5158a257c32f8eef11f544be2ce8994a25b03a40728153032544ae3d18980a2531b2434b512780260034243512585a625fa891c65d127d4486210911f8e3e1faa88ec76b0632190288dc71d00c144663b68dc1222f148c4c251158eda210a889c6b50015444633a8790a21f1a8435a910d8c5a262a885c4c10aad441e007800d030202ac06f50fb85aa23c22f0c197031e17840aa87eca1ef055c0c950df8326037a867c33d1735432636986d1008942f61af90bb81360c1a857c041007e1bba854c3a30615429e1f283e70089304e3e287c30c5204dc60950a587ae0f646ed8045096a1f0a844cfed0af21f1c3e183d707b212d4022507f89c6)) (q (ReplayFast.packedGroup 6 0xc0008eeb126e451c2ad8dcaa25f000c00089451dd610f45cd8947118e2d7c3b991cb019e0c6c89288ed232e0c840508ee51a6b143c69a912ea32f0004001912511da0fd474a8995084e34d421291969d2b1e8474a51cb8002000c4a280cf12523bac49b8983087a0c6c009800d131205d48e58773173625444a98905106e47444aa912511da164c68c85d50ab613247b48531064212141fa91811f360e8c47887cb0f8e107c3a48822a3a310f418d83bb230247361fa8320a39726240678eeb21bd47263fa87eca37f10f48a8898b06361e043248df512f9437e0508003000224dc21e831b007600e43b98b9b015e3b944a4894702be05645c288c722da23b4892895507e62c741cd855b1ae22602067d1511316000c0008eeb126e260c21e831b001e003486f8521131230843b98949128e2e1446380cf01be0284055916d11da13ac8928955077632cc4a0860523920c7c6fa81ef11f601840d98ddd237d47266108953106e251c5af8949178a45444c5843d001a000c000801107ea0c7421982a1042e23ec0d989a71bba23c45ef841f132945b62c9850e819f0c6c01c80cf0326055419050df800600047758937130610f401c800f001a03a40728f6902a6156c0c98b9b21be15bc4a4895511da2e1484e513d92aa23b484ec79b18b517be6fe880b22e5173601c800f001a3e2c29380e901ca3da40a985ef22e6202c0c9443d887a257c4ac88e517722d7c89e8991239217348b6909d239917368e585cca39b45b420a91c2a393000c0008329087a257c5dc913d13223bac8e88936a387265420489810f46470c4c4516d800600041948eeb126e00e4007800d13060cac4be916d007600340088217043a19c48dc45cda39a25f221ec00300020ca421e89911dd624dc2e6899523924746494833123a1472619480030002474c4ab84150ffe441c8e4513ba20e0c6c20a83210ffe00ec3ca80cf0fd6119c89d9026a3ab131403051d3800600041948eeb23a624da2e6c00300020ca421e89911dd624dc2e6898323a70cac8e8d1a312f945b618e80df01ca055429681928b9b45b421e8991081226043e7800300020ca47758937234623ec198897b0eea42742e6516d80060004194843d13223bac49b91cd11f60cc48b651cf90161e328e6c31b065237d28e5c32906360c84050800300023bac49b832b0662255c4bd909d220e262470189950ffe472667b87ea9c071dd47014eeb86363baa8d1c00d00222e5e32f8b96887b10f489ec3290076003400891c9234625f40f38217043a0a3c321865b059644f43bc51a3a39245444c580030002192419c877912ae1dc48d151c9a2a2262c194831b000600046fa88fb238f192478151c387ea10545ef8994a27b0c6c3b884cb932a10546fa443d928e10f44c78329001a00442658983067225f432d91b689970ca4265913c887b45444c583290636003c001800100221c8c8e3843d1bea23ec19991c2887b1c8c8e38b5f06520c6c0078003000200441fa8415081226544c087710f461f5c37986f512821814320831d03ce23ec199833d12fe25ec21e8302a38f0ca418d803b001a00444c1833912fa47160f38df52372085a8e1c97f0c9a0c0c4aa83a307921ad48d48980a38314ac7e751bf89261df44a48b850f6a39a42ad86a1237b15442628696a3771c642d787f0828705040a187d8a3730a3c16551b783ce08728dac7f10e8a1fb28d9c2ad077638028d8c433235f1ecc8d6cb85119d46ae1a5818d08bd46a63ce87b2a34f0e8c4c1803b00720fd420f8425084e10d41f7806102ea45144c451a59006348a265c31b06520ccc26551a3882a265275ec5110006000475f85171d7a25ea64cc601193146864bf831b001e0044854519f863600e401e858f0a8a16c42d7918900c1467635a8ca4a3370c6c007801123330f5418551978b5601828a1c5ab2285465628b8928979b201c5e651939bc2263a129c3b705de094c21951918a260ee40b99180a31f196c31d518d847a0e828c5c8cf170a316a8c4c23d08420e828c3c85511a146161dd8432a307090c1cf518197362ed421a517f8dea35e28a9c985002600343399152a2fb2b745cd517b8cbe1e426e5cdcb1ed134d601d80390b0634d43fb87c70fd20fa42f087ed0bf2108421184bf00c145e65df88d4a2ef0a5c1d05175a22e45ce01c8013001e00f42848f6909d6163a8b6c97b22d2261284ec52d213945a629791278cba449a8b1c8150cde1e527e2cfc50f6545663798640a2ab156c3da51518026004461c86531309453e35f8ffaa0c70f048314ebd86c23f3a421c0030002210c75e51258026003c88dc579223313ac285511581d60e6a462c84911894436009800d0c86454c4c250df8a4234d284ec3651f9d424e28f8d349f9f003c0068fce908713ac4214dad90aa36b2776c94917863bb280ec23d00c1393e3ff87ea887b003c0068441087a037a6e5c51d13090f1642488c5078937063ce909c9aeb191c80e4cf78e3e446a398c3cf0731193618d800f002217661ef830a89973bac4bf431b8ed6004c0088cf712fa0c6c6ba898a8637000c0009119128a45b44c4915922c625245e282db13020b4c49b84cb1306325c1d291250636254c41b894f1afe19342ec800b0eda06d46e582a70e621ccc49f8e4f086a0fe486088811b8214944bd4e4f92ee) (q (ReplayFast.packedGroup 6 0x2bc772805d092a00e44c88cf7131e1b243808696807302840008003224a23b421e87731736437c4a38989118e34d2009c00100060c6c058898512aa25b4480912511da10ac172806107460e944788013128a0da43b981e700720c9c1cd898d82b202ba01cc3f5083e3a544ca40138002000c89288ed00720182006c9010002000c0588889130a255489288ed00c2004c1d183a511e2003401cd0931312164c0ba85d10ab63da43c387c6801b000400180b1130a25544af88d1224a10ac172806122a20c6c01d8039007a0da40f3898d131205d400686eb0f8a208c20f8b07064e0564086400d83ce10f418d803b001a000c008865b04360a8415d84390486319a4c6d151007600f432687cb0f8e20343754013a2a2262c4c688d10002000c0588889130a255421e8013001633dc4a2901d2257252488bcbc3194d3bae2ce8cea99ef000c00091a3212623ec7e589888027000400180b1111226144aa8013222e2f32009c95f11a2000400180b1130a255421582e500c210f418d8013001e0034008836903ce196c10d82a1087610cc0b3817507ea2624193864d101a142c3b48ee50c761f0c552c7410bf1261621582e500c245444c5800300020eec67b898512be32cc7758940930b0184172842b19ee10f4001800117722a944c78985220f2e6c4a249858f5645444c580030002468c47d8eef130a148c8869172954b2ee421e91511316000c000901d1322468c55288faa03b19143c04eeb807600e4172842b0f560fcc18d800300022b14756879b0f3a265447688f1083e2c1c56f91bb020e407267bd1511316000c00086b50d56263c4a087010c0a33dc701c65b17c133de1b488b58cae3ca2444c43d000600040308957069a25148a8898b069223ec324878120f62522421c3b7036a0bda326c0030002156c2b785832279167e05083268997156c62d43718146167c2874303855206c410042518b7a210a067c3a5234102f61e1808905ed0186067831b000600044c280bd132a1054190831f04a20c0c4a291bf128e231c1b880610fd61fb40b08cf680c3105440188051312004c006803d03de01843f8871d09d21212030c0a1000600040304371819e02f44ca8415000600044c28251060625148df8947118e0c6c19080a1063e0dc4402898903de18d43f8806182c201842d788ed0ee645b21b8c0cf017a265418d8415063e18d43f543038cba1ffc18d84150642000489d912e84a30c6c06784cb017b261405e86611c0502f64c280bd1356264205ec003000223ec8a8898b04a2002c05e86b50f2e10f418d800f00221dc473483a30606453449b42518006000447d80bd087a45444c583711162253c3268251130119364c280cf081246fc44443718e4602f44c280cf085610f418d8003000219348b489450ee20dc43be88f11292251c2049107170a2d7c18f893703b23bac8e089888c9b20cc39180bd130a033c215843d22a2262c18d8003000222d44788409173a0c7c0ec864d128a19248df8949128e2e145af9107126e06cc775820113120a8440c80af030a119a883c31b001e00441e483029dd745444c58649106624443cb89770366453c7938e5b0402212c45482b304fe09f475548b5930a033c1b8888993221936291916286e302f48a8898b087a1dc43be8949178a09464da820d9dd625fa05ec985019e10f40068003000225543268937116a265410691cf128a1dc43be894716be231c88389291112260470188fb04a220ec1b8851d0179380e0068011236d22260018001019e08348e78945087a22d44ca87710efa251c5af88c7220e0c6c01d8409173a25d41e78399063e056414988891c16118c22f880f03ce0b22106c985041a19744c8420d8c86033c45a89950c9a261421e8781128e2d7c46391070ee208344c48e0323aa10244c086611075380e06788b5132a0c6c2098e02916b0c6c20a8d1f23a60584190420d819e204421e86430f02251c5af88c7220e45444c580030002193449b831b0ee222242098185063e118c23383a3079e08344c088b511f522264c2851d0ee2033c0008985063644ac8e188110822018426b8888a25716448ea83f5081244ac3ec51d5863600048e1c0af0641441e4c280cf220e474c8e091c2a3a70c6c20a8d1f0ff20c7c3f5829b23a9470e4c480cf063626548e18e039c060c827e7c5211f9d473620980aea39713241508758a2eb1674287514389b61d52701c0a11c0544be77287ec9a8f00e4007800d2259033e4c1800300023bac49b80cf0b9a24a48978995228644c44c481750b3245d44038955108617446a39146a263000c0008eeb126e45444c590930a3e25548988790a2eb000c0008983019e44bc4ca91430b9a24a42de81750b32208489288ed22ea17442ad8f690a4624fa8bac7750636240447e88e516be143c74a80a1239944be0008003019e372c89789550fe6450e88b878ea25f1eac8ba4dcb8a3e1ff43c740cfa39616f40008003128a033c494915113163bac49b8983087a25dc3b98b9b1292251c5c28b5f225e25541dd8cb31282372c1fa918102de450c4ca8797228e3ab474a8f270d7e15aa8a1d1511316109c20f842500c226048a187190f3a1fa45638801131d372e001800122a2262c4a28eeb126e10f45cd8949170a0eec65989410636372c4ca83211dca474638987f09b97) (ReplayFast.packedGroup 6 0x1f8471d509387460b3c04382f9126e0cbc1784ee980023ba27c0c0010886114c7504eb38002015402c8f691d661f0c3e58ca9100e25147c085b91f9f1db42a98b1f0252042a7c0c00111d62e2c4ab8943227e1dc44a688ed0f4216543ec896d1772308416989369d673e0400080590b1615e424a88ed11d6376c2ad8f69129a2e2c4ab876b07ae0994478869d0f5225047e789430b2a0fec5ef896b11b23aca7e7c5791ed200047808d8c9f03000416989370af223b47b488eb1716255c1678c571056201c4a189450f421dc475f832f1e993da62c18cc09eb3140c27f84829da7098c12049838002260a75ec6430c793566000801900ae016439086409a8f000400c801706820b4c1914d3599022ad267bc3df02621f1a61dc6e10f892f8e0988190932b04ac086498f80161a84322898f132a2b747574995800225043cf86f516320fd400c801713230ca4192498f8c8a262e4b68985921e183a4bbc00111d62b3c4bd858d12ed25ee0008019001d25de00088eb159e0f9c4bf894505a61a8436786d70d92002c3e3897b12ae2614483801912861dc455a897713131bcc741498586520cec1838097125125de000897f128a250c3b886a10d9e1b5c4758acf0d92002c1f387c712f6255c4a38b5f12ed25ee3fc897a93071bcc71d44018e2610024c0c30706160d740e8497f8002005c00c8b3c92f700044a18019002e25ec59e894492f70004475843d129a241c00c80170c8a25fc4a4894717862d7c4bd834111e20c943d18e8e92ff1dc44becebf0ef125ee1f382d512f60d540e8830b026a049c3e38447173d25ee4838b8310b110f6000843c92ef00044758d2d11e20b541ea89770d9e1b5c567897b0fba3a542c888ed02020e7c3468af50aa925ee00083d505aa006400b83f5173e049c192830b068607424bbc00100ae250472f8c671af122262cc85ce8f731fdc3e1464d87761ee22f7c0010032190c2e6c6051f0110f64088f58841b102470340618002006400b82cf05a236bc478403b882a00e61a483248027138c32c8484801b14a48b140038ce21e52000c00300020034009897f00720d1c1a29195128900e61068013801a004c1948039132200ec2e6897a807700e44c8800300020cb428a895721ba262201cc00300020cbc19989571d7a25f2009d15113160034288800300023da42ad803912aa01842b788ed0f36004c3d8895f0076264421e835111f63bbc323910d131d10f6898878e80770004001800d007225542888f6900c215bc476879b0ab645444c580130f62257c4878c3b12fa00ec00580cf8ee6356201dc0610a22454a009c00d0002000c030803912aa14448a8898b0d6a263c00981b30879004e8a8898b0002000c006803912aa1ad44c7803b0026260a01dc0610006000440c8ed3128a145c4bd834b1f9d004e0008003001a14447b48013128200e44aa80cf132a1dd48a8898b0d6a263c030803b087b454c4be4061807214448b940398a223da400180010b063afc03080391321033e2ad915113161eac35a898f019e26040d8cbe31669033e381841f0fd61fc4400919e80c3144400180011d7e17bc4c8403b801a144400080031ed245444c5803b128a19243bd8949170a193475f403b885600342888001000645444c580392126255435a9192807314444c4851512f60d4c6a340138a223da48a8898b0006000435586a312aa263c2c189891d7e14544c8897b100e33f2008c6050e2e4572006c00300020184006897b06a625148a8898b068a24dc1a788fb036610f40d8400f8c0a1c4c320400d80c210f48a8898b00060004006897f068e0d041a18945130623ec324878112a620dc01c919b1302033c0088175131200ec0098995001e1fdc00582ad0d4610cc4a083f506371c4c3f5401380760184006897f0682260c008816f02d200e48cd8981019e004c21e800300020d1c4a2915113160d0c47d86490f02254c41b894716be25dc1fd87a3163210cc13f82ad158620b4414892d0d5a1bf2008c061001a25fc1a089830072466c4c080cf087a000c0008347128a45444c5834311f619243c08953106e10d421d83fb055a26544c7800f807200344bf831b001e0044185843d000600040308347128a45444c5834311f619243c08953106e0d0438491a704a31fd43f54039807200ee006897f0002000c030843d068e25148a8898b068623ec324917c80730004001895522a2262c3558941127e1814030800d12fe0d0c1a09151131600ec35086b5131e1c0432c9139007106c6324803d9c421e0201cc43d00060004030800d12fe0d1c4a2915113160d0c47d86490f0225444828341130619643ac84c909c626240ba82510bad004e21e800300020184006897f068e25148a8898b068623ec324878112922f0c0d8801312aa1b04308401380060004030800d12fe0d0c47d834113060aa421e8347128a45444c586490f02254c41b894f233626040678225133a10cc4a0898907ea0fec4ca87130fee1faa006c001000610f40068bb9220e0004001893f0a46449a006c889001a25b44688001000602c44c2895508560b9418d8013007200f419383f51d3e26248498e41232d00f60008003016226144aa842b05ca018401d81e703de0da41638cf7131e1b243808657100e1d5a01cc001000602c44c289550c0a449421582e5007a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153c4e08d5b8136141a2a7c7cf00a6013c03780730bea16ec4a48bc30ee201c4036854f13d207ec04788eb0c2a06b40d989bd0cc2078410d4d318a2e26e42de877100e201bc0318051009e014c41c8811103241b44f489e10f2e1ad479387d90f6636a41fa83a30786117c2b58361229e26f2570c07100de01b4028804f00a61dec3bc83290a2e26e44e680e9013641b41978333139226f43308c548a9f0b944a38b5f12922e144e487cf00e601bc02780350066014c3d5879707763ab48a38cb307e61a842ad89dd0bea16442dd87d50fb21bcc1fa83fb1a6227146ad854f073204245708696a3cb10248f181271595478e1a08306a3c30b143ab51398caa44e28efc67106a21e328eec3d505aa0e628edc6a30cf9476641b8432a3af08fc34e51c186120c1409991c0a3ab0b5418291d387a20f4c02251c385ae180c18483050c5218ac09984b5238309cc02251bf905a24b27e9c27d1fa546ee32f8b64a36f1ec43da86bb076a31fa8d3c35d06be007a8d1c6030c59468625b81370089467e16a90baa33704940864f61a32e16246ec8bc1028f0f5c3e241178a7e14dc0a381171ec1465e3e387c307b22f028cacacf07ce1f1a8c9c4e322e714742f9516983ca18ea8aec4190fd9454e3fc91518e3e105c3f5513f8ffe2e3a2dfd13f0f6a170c2df8435176a1df289fc95f12ca2ee441b877d0b8a10d289ec7d7028609fc561513b85ae37ea89cc65b0de144c627188190bf9248e32c8f288d8700c449186c2a24f44ac55a510b812a0274086510789d6442c58e50fb80fe3b92864c9b9000e001449450b78266027a67dc7a911cd317e01a8033082a33ea59fcb3f18bd429e1558ae6a14b0e8c21d50938c0a4226389863880030004844504f800242924c9c0011325405600090a6819300040644b9180022e427f8c00121913fbe0008ff09ef700047bd4fd5800242da7bcc0011fa9304e0008c12965b00045964451800211426f5c0011bd53d66000904e9e5700047bc4f1980024052788c0011fdd3c3e0008f189e0300047884ea180023caa02bc00100ad39960008f0e936700044d940558002015200bc001002d38ee0008ea080b3000402c4019800200626fdc0011c75376e0008dda8dd300043744dd98002376262bc0011bf5310e0008e64986f000462b4c358002310a5e0c00117812e2e0008b8a96ff000461a4979800225e25b6c00116d92cae0008c3695eb000457a4af980022caa022c00100892b960008ae4959f0004567498f80022be24bbc13702560e721c5c0010ed6006431e898f21262dfc1c5876d12ee148c29387831fd63c043e349778002263c8498b7f07161db447589770f8e24fc23d850b1a9e04cc5678f589e03142c0998f009e8f11cc2854977928a424c483838b0e9225dc005498f8002424c4838b7f07161a843b6801511d6141c28284b508e6449c5e08acf00163d644a087c7220e12243218f47128a1dcc4c78ca7128624443fb894f12f93d1e000876b00aa005c00a880b0fe6202433a878512ae064c4a1894d11f6039c4c185991e8e43ec04f512787161db45bf8505096a424c2398507120e1a8400a8099026624a43e391070912190c3a4800b224e24544888837129e44bc4a2880b0fe6202433a89571286253447d82ad227e3fd2897c5171e05449e321860ea20f00048498907071601643a6800b09d220244bb8944a1272dfc1c586e30db224fc000876d002a0164838846f0a3a3f3e2748653090925de4bb893e9eef1e842ce87d492ef182c3b990df0e460e2c3508f7712ee263c4a187f71d7e3bb67768f0298d7149404f497780021db43b990df16fe0e2c35088eb12ee2b3c49b8fcf0a0e0264494851715ba31aa7e7c38b21be1a847e1c5111f032b747814f778002182c3918b7f07161db400c8057002a23ac3e383a304e63d644bb8f7b159e2be449b81d512ae441c09988f11f9e142c7d8847b043623ea7acc2730eda1bac6f7846b0a0a142c2928f0185f2027a5bfc00107160b3c47587bb0f8215e42c685831fe223b44a087a516fe251486f8ebf1d671dcc7e14b7f87161eec7c2893e871700045bf89451d66002c86f838b0b06253475f8f0312a224144a388c716be01642c584e90af223b44758ddb0496156c00b801511961dcc2c98f0122da17442e7893f02ce04fc7ac8e2b125205d40b889571e4a0b6c68f88f11fca250a715c52501c12dfe000838b0b1a01542c188eb0b162dfc0c98957129a016475984e90af223b42ad800b002e00542c9893f1eb2148c244867511f60ab4070892902ea145419b85d1121220dc21d8ff5074644fc3e287f312852dfe000880b1eed0e2e3e187cb1f020e2c3f9880912861dd449f800112861db402a801711d6148c283850502660be42358045032624dc04f83d71c5605dc478438b8002015c3e5838b16fe1f0c7c089571d66002c3b6876b00b225147e785112126142c86f8f0312922f0c886869d1282329c483912588de24fa886c4a709290e2e132838aa20f09ac16550df80021dac00c8ebca12704cc17c9093126e027c5e28521129230844a64fcf80021db43b580190a0e0be48498773126e2f1419789491d7a1dea5bfc0010f861f2c7c089570ed601547e7859121be1ee440485df128625144e88983227e1dc48498b7f0fb9437e00080550f963f3c3e1876b1dd2) (ReplayFast.packedGroup 6 0xffc90e8f248a9f27342a78525137102d64f2854f0166275428987710a921bcc5e6842b0f9e31ec4f2807300e21d648fb86a1016a307a5e6c77f0c8619248fa45498efe15243218bcd13ca192455c89bc979b15243ba80b313aa16643e78051009e014c67789bd2442191c4e689e11a0a41b47f485230faa2f344b589e9170a48ac7564d05868e26aa2a4c775016627543e78051009e014c2a483f507f6271468289e51a2e251c5af91f30b32144c7588dab0b72352c05089e91ee236742a9810923f547ce05989d500a2013c02985990a263ac46a580a11ee237c48fc4d058a920fec4e283f51a0942b60eb81aa9a0b0b6c3bf876f05b6013c27584ed1a0a23ac1d081a1063e0c9c1a980ae9fd31dfc028804f00a61e843b78f0b89d63dc2740c2d31e15152605989d50a9226f467789e51a2e3a044a34d17816642b44ea45498f9e182c01a81f123e625b44b58bb9170a488491289e50a9227a43cb922b158a1ecc4e083a307560d1c1828307138a345c0e881991fd148ae35a89e10cae366a914c6ab196618441d19227835a0c12911c55f18c5322e0cc81d08a93182c0f891f312da2ee491289e50f9e48844b9883712de35fc2a4877f00a2013c029876f2446271491383a307aa41b4645832b1fa22782913c7c70f96201c3508df313c1489619c83aca447013c02887cf08560dac21481f1244648845ca834700fe0c7c0f688eaa44702cc41d522181660b6c169883b138934ae35c8c7e991701cc0388d2b0cae201c5e687010ebe02d44ee86a1191635e2740cb5f1d01487612c86109d271bd47498df2a3ef02cc03980710eba1d64364881ea3e702cc74089d491c31b243e140b380de238403989cd0a3a17d405991f313ca1ff4029804f0b7613ac3bf8da0a3e7273428e91f323ed31b66368cb6a3e702cc40289c9243a20044f0806f11c201cc4e6851d0bea169c3f0877323e61dfc0368053006e120c237849513b235bc89389dca43f047421a521d80de01b4194833b065e26e44e085211aa5486e2b2856310514866004810a91c315bc47052178fb248560a5850ea427153c4f2521186a61e42853c2a7214d483e3798b18a41b0ef435e8e68a417190c55c52098146168c2875207869237d2577c4ef15dd48160e2830a95831ad43228ac09ad31dfc2a9876f05aa35a2901c79d07561eca8f9c0b3101227943fb91f296d72dac67552018f460fec5d24c65928e2e6a059cc65016547fe32a8ab89a7334e421951fd855a10ea107c6410c72083c33b51fb9be223aa8fcc4ef11d547d65f089bca3e727b4632854e9de319143518d878ee6307a6c0c16b0ba131864078bee95c31fdc3e3477f95c218143bf4ae199a636023bfc9dd1b0e17fc4ec8cd313ca31844f48ef10a9e27b459f80370efe11cc57086591292445c4f04d879de200dc2ff877f1b0e11ca778c0370bfe1dfc2398cd313ca276463089e90a2211ec28e852513aa26e43b9860513ba02d47118cb7173625244a38bc316be185c3508ef1167e27b2778ccd313ca1dcc2ff89d900e601c42cc879f21b6278467987d48eff31844f485ff1b3a1da428589d90a0a18143bf4d6780e601b423784849a2b05a421a4c6198c217fc2a44c9f82120e7a630ccd313ca01cc0378c61193e17d44ea8513193e1da401b85050bfe11cc8fa8cd313ca3454488894f1e05345601b8769193e14142ff847313b23454028804f00a6185430786b50d5627844ee860911d602548368d870366359a68acc9f1a0f1da42834cab8d56184264fc5ff0c0a1eac64f89d90a22334c4f2876b13ba3bc405a86ab0c2224444a789610f0232cc19483a31956341a64fc9d919a62794039807100da00d432186450c9227844e689bd0c0a181c64f91f3187a1d6431b821f043607541aa851d103d318666989e50f56013c0298d1513da1dc48fc85110bfe276430291f313ba02d43558c1f18c2177c2dc51f999a6279468a91f78a9e27b28fac07300da190c24450db8ee2436a68ac7ab1a2a47ce01a80370c0a17fc37751f1811e14c264fc6050bfe327a68ad1f31a2a278463d91f09abb23742674d1580e601b468a8d5d19a627943b985110c8a1ad472151e78d6a479c30751f3806e17fc4ec847323e6278432c91f0a3e7334c4f287730ed61da432286b50c1e24444a787790ef6144428b85130652141c4dc89d5011e02cc47587e5034a0c7a8f8c07300e21d643f0875ea3df197424451ed8212155a6b1c07300e21a843558d62a3cf24444b087b09e873fac2854d5588ce103c1f84cab806a181c2ff82e503aa181402882430a9227641d1807100da00dc6aa89e90f8e1f2c35086eb100e203c3fa874913ca27244f68771065e453465589bc9aab1dac1d183bb076227244e28409073134c67a18e948a9f479c28b8513137227544e680b31a6227642a4854f0c8635544de807100da47ae0f3834f043d47a616d876f09da23aa8f3c9cd0ee634c42a491e71b0e190c5708947118e143c3b98d311b0e190c570894716be25245e180a10a92479c4ec865913c233ac4ee86050cc226f432191eb0fba0fd46f891e8a3d71814379864103da47a64758615036621944e051e780e601bc2c885990bea2752698c07300da194c244454f8f9e014c027806f00e617d42dd85330b221dc4570894716be25245c28bc30a2e26e44e684eb1a62)) (q (ReplayFast.packedGroup 6 0x3d526cec79d2135338636d8ce09b371e7484a4d698a2e433a6b3c7a91f45358e2628f0c80db1e740364d618eea3a526aac77522e935063038f129a7318248eb4d178692443a56fc2db15bd3426149903c99a7186c7f54ccd83363b4a618c605186132de4c2895e992700cc003800512ad263603e898c92cf0e6c193815912ce02ba648c1d9001d31ee0198005000e37ea62fc161064d2f460f38a1a96e7023c04249d980662f424e6c0071e3100ce4e6803313b2194c5b94c5d839e18b24f6c2ad178a27b25b9c9cd0066359c4ec49ed919e26724f2c3cf0f8d27561998b9a939325245e28db0937b11bc28549b98682105418f48398c86189a3bfc2e10edd13d616d841f063d02ce004809e80e71e741d88fc480e3026c037c35b061101b61d887b280c70b6c602405383b22dca028c7ff1ead013e1b3917a806f197c3c6403399a627943b9877f1b42013c0288053006e26e44de806f00da00cc074851113ca01c468b8947118e02cc62f89d48067018c4f6803300e61fe44e489e500a60144027883920da0cbc4de80711a2e251c4638949178a00dc4dc80b313aa1dfc037806d010e31743b784f509d6039c7b880a118eb144c8b64c5d859e0b6c68482f0907326f401b89b905a62ab462e877f05a61dbc01b89b913ca20e44de80711a2e251c46380b313aa01bc0368051009e014c1808c5f81be02848b68f0a98bb0b4c01b89b9137a42ea4f0c19b03a127161ea87ca937b2794038806313da00cc03987f91392345c4a48bc513c2271401b89b900a2013c0298345069e41b44d389bc93c30ca44f2807100c627b401980730ff2272468b8947118e253c41987f513c200dc4dc80b313aa01440278053068a0d3c16d841f20da26f40d982ad0402076419380a10196034c289916d03f63dc2462c8c5078d27a6170838a80e701cc4f486b500e227943b98add00e2345c4f24b3f8a4a141a039c9e100e627a24eec23f0d3101ce63d807292971644662407393ca1dcc6cd89e500e22b7468b407193ca018c4f6860b129500ce4f2806313da00cc3218645167e01ca019c9e5006e26e403189ed00e201bc62f89e9006627741ab8c5c93bb20e44e48c93137a0ce43c0803713720d144ee4c3d81360c2a4eecc3d12922e1490189c505aa32443cc89dd00c631d44f64c93987a00dc4dc835b19260b4c7818949170a32443b08f451999324e65b89cc992300dc4dc87b3074642ea019c9e9187a0144027805320da00cc4e48add016630844ea403583663bbc4af8611158a24443b0894f0ef500ce03189ed006e26e41a5807100de00d40198d5508d1317e4f28c5f139931d620f831a98bf014c028804f192641b462f89bd0166275463a89e11b3a1f0c35085131921317e01b89b9069e324c03189ed1a8236743bf803500661f1c62f83e905b647a4692c1df063d33460f38322992702cc4ea8c7513c2018c4f68d9d006e26e43bf806f00a2013c029882f0f861f1c4e486a10746324c4de835b196e3494169876f19a238e418480a1037a47e43b98f710ef2342c8b64cd186023342692c037137232dc1ad807100da40744a388c71a4a0c0471f4d2580de00dc4dc8cb706b602cc4ea8051009e014c71c80a10ee6143c8b685911ee20b4c6b48309037a47e264dc35b0a4a326a65bc35b00de144464dc09b1cf1324e03189ed0672311c156894f12a635fc41b8d389923018c4f68c9b0366338c80e4c7580c627b463d8c9280e701cc4f04c3d80c627b435a8d6313c12ffe21a843b04fa0ac24e0c703100623ae20787ea80e7018c4f6860b00e601c43ae8703187920be3fc8bee806f273403189ed01662754028804f00a6334c4f28519006e27745ff89c103da079c4de864911d641b44178911129e1e02417c1b300c627b40398071105e18444f086a10e1219643ac48eb8efe21944754c6d9786184201bc06313da1c4c4e6877f00a600dc6928afd09d613b424a88eb0d3e06845ff46ffa37e1bfa630c41518992706194833d06760cd44de89c9138210541698df497ff2ffc4f28c6d016627543bf806313da1df44f08bff13ca31844a48bc30efe018c4f6877d13c219043898ca713b9318628c901c97ff1dfc32e863c90e3148c8f7477d8e122ffa031cc7519a627940298051009e1df483687710166275403189bd036621c44dc85191c45018e03189c900e201b46488c5490e321c47924839816635823beccd313ca1dc403189c900de01b441c8c6112921de43be89cd0c860ca465b89b9013614940744c6198c227a405989d50efe014402780531fd2157c7b891f389d632f263accd313ca018c4e4807100da190c3248c749fd32e1403189c919a6279441c8c6113d21e5c6d487b507463fa44a38b5f0682018c4e48c6113d21e5c05989d500e201bc747845e9fd31ad44f08cd313ca1dc43bc86431b353d160d68c1e98c3018c4e483df18c232fe1ab82d32175318605989d519a627944dc85190ee2018c4e48d9d18c22784322877912922f0c1ef8cbf0c1d3c966699212997f367465f4d0588e614322a4cd510fad018e2a480630de61dfc7a289cc99df149c7a04bcd978a0bda2a7c25704ba10ea05ac4a30942175a031c0b313aa27943b885490de62f3468b8953106e254448289491786018c2cc8513016a278437c854f02ea0cec68c85d50e5e1c9c21d84390246) (ReplayFast.packedGroup 6 0x4c4638c87f0a61f0b4c1a190f4a61b01142388504a61729845348cb314c54c263038016a60f09a416453058a4249ac2835303838a0c22980c1ef25ff109418f52fd8e3a1c7c06452fb904a1fa297ccedb01cd4bde5da8780a5eb287c51a8d7b151d495e2d4925697ab2f542e952f385b20b5c4a152f1896e202c978846508c204c41b2804504ce0e741cc8e0b02a20b8c2b9810ca5e312dc1368045025625dc1cd828b05c20b243648242a5df0d8c2308463057e04c402252ed8d361a5c0d48240a5d71bec42752e986962e72973c097060d4b961ee83db00894b8e2758fb7963a154408084910089095e1dd879711a2257c4b69185086a3ab462d8257227a04747db52e1867605d48c052df88662f2417752dd86a60d4400f4e6387ae398a570c58315c14b6e33a852325b30d443c852d793fe0cec5294fff8bfa3ffc2f952d58f4e1e9451d51b7986e46dc96852d38a4619bc6e852d18f8a1f0c2c59014a59f079c20a8ac918994b361328244a597109492a52c98306109c0558164a58f192c83a52c5837e18aa961c80b1ef54b061568ff4a57f06f4182521b8f8e1f0c8dbc6df20292bc60e2862c86e725b44b5891b10aa0dcc33f47718ee225244a38b8516be3f9490d84031b361ea4578884f236d486e4a38b5f1fca25245c28d9b0f521f642d0884f1586486c8db52bd89f60c2a95dc23b000d4ae62c187b8a56f099c3e252b58eda07041f2830a9e2f4ad41f283e71e2d4ad63b6830b256213e45c887caa5670e7c0ad810ca5631db404e830aa55f0f341e58044a55b1da4316847109ee1f2c955c3d907ae0112954c7c70f860f645c84bf18ed22fc278bc769008a2e4478b52a787ae376a952c7f5232d4a8e885830a9ec320347b0469199661aac34852a18ed24a7e38e8640a53b102418f529b821a01140ad83d7253308cc1cc4b5b8a663b145ad51a1951a192450e4033806646828d3c033234d470601991c0a3ab00cc8ea4f6180663d828cbc033232d470e01991c2887b00cc21e400180660002827c033209d40560199014972300cc5c84ff180663fc27f7c0331fdd3dee0198f7a9e7f00cc79f4fd580663f527bcc0331ef1304e0198c12965b00cc5964451806611426f5c0331bd53d660198f589fdb00cc7f64f1180663c42787c0331e1d3c060198f009d4300cc7504e6580663992003c033000d001601980049bb700cc6ed46e980661ba26ecc0331bb1315e0198c56988700cc6214d4f8066353a61bc033186d30d60198c34978300cc5e04b8b80662e2a5bfc03316fd25e6019897896db00cc5b64b2b80662caa57ac03315e92cbe0198b2e95f300cc57c401f8066007a010c03300410116019804495cb00cc5724acf80662b3a4c7c033131d4a5e12e83c4932b0e7c1cc815b13294a5632c870b0c7d4a4e4e6863ea5231b2434d528f806615ec2bb8044a51b1db42768309037a005a945c09b025e04c485d876d0a0d4a2619d85170f01264e1a2809b132526963b189a4a50f181c4a25285806640543e2928384e20c2a851c033214536ee01985af0b6236ea940c7eb1e8a0c9a93fc769096a12dc285527d8066072c82c862b096a470293dcd610a2e3a1a8e9c03323a5264e01990bb0612264c93cc26f026e0fba869c27304e20c3276ed0d3235a480a43fc09706ae3b7242ec85d10fd49de019865d090a1204297801ea4eb00cc5678698a4e700cc1ec83d70712011457a84910aa92a9639f8aa4a15700cc85552718256443a733c1631ccd49be3b98e22a4db141c285851d08e549ae01985810b0a0112934c5770aad499e9328aa30f3629e2932c7970f4229da931ca9b0f2e2a728a5c645229535b62c98d6ca4c31a7434b82970481497e0198007000a23c292ec69724ba1a6a57bc60515ed4976304925b852a09028cac033232a1f0a795c03310163caa92cc03308de41c4313862b1d9612dc138804480070d8c40a8002a4af00cc24880450aea03ec2a952558e3e1fc2887c159221d494e096818ea4a31a94516524f8c9e18ea926c6530c75492e4ec8640a49304041cf5247851e1d627aac6731ea949160b1815b0aa5490e4ac924196be358291fc81923c148f6213842520d948ee1de82ab086548e60c685faa46f19cc3af523580661d5c3aa82c309c237645b687c8a467057c0425231830617ea866c4bb2199029e053805497bb25645af8bdca45f37c402a522d9afe1cd2915c261058d48860f18c4ca42734b46059202a413078410e51fb83de18ea3efc8e712d61f7a8fcc7991a9a318a8adc19922b6075a8fbc26f073147d690191ef981636828f4c0330cde138c294916306ca0d8c00f8488a3af12a424b51bfa0ae1ec28baca3f0366282a8abc5590aa204ac085514d94861ad451f510f80fa042a064c033000a032287ac1e3063d433e09983f2a13705847a25095884a40f2822c7190fd140f638d87eaa03b00cc003800512a93fa641b8e9e9f8b1a8434b8ed89f4700741104f55803a087a7a2c29b139b00cc4e6402385ca008a306c1f10c193c96351904486df1f3c1b7417785ca05da782c3391e0935b628c8d6c93331abc4cc4f198066049c022402383e2008a306c7cf0c193c4e35a8e009e1b1e748ab436f85ca0dba0bbc7cf02ed3c1628c8f049e170ccc8a64ed380ce43d26b6c33b1ad93a563b887d49c7f1dd49044da18f46))) (q (q (ReplayFast.packedGroup 6 0x4e8e2d7924aa7170eac525538780ba3a9c9e0537f85a20e941bf4ef58ede154c2a8808118d1177627585dd273a4db40848c690aa20e243e593dd0c8616441fa841b083e4e9c77485a5265640744a089070eea4e2a634c0591d4d17769ee84eb0bba1f2c9b687c32776110c0fd847b156e15443f285df27ce10a22eed39d27aa17749bf93dd08223bd42c88c6921ba1694a034c699dea16449f883f50c865054288847b0a0231a41a6865f279e4fc49d18a6b0fb225b44879387035a330ca0c5415a7ba13aca0a541990764ece8ba8a20a7471dd45354ef589d64e8c9d9847b1de94ecea0b8ea709764eca9d1c4eb2746197477a53a389d6190c9d193f3283615447538ab700b21984a0c89b11075506e5208a3f148a28f4521859921b55066194834110765042a0bc4eb0aa14dfe9bf85dd27aa4fc49ee939d07ea190c20890dd282e16442d2932b000a40749f9890712824e2e355938aa82f17749bf881909d6464c77a5413868226ba9bfd3d507ea504c9bf4c69a7464fcc6345413a7e2164432186570cb24e8c9f993bd18d31f644b6890f17721de4634537f89d6196477acab70aa117769ea93dd09d64e741fa8429282616442ee93e71dea147ca0a4ef5a7e24fcc9bf86431dea4db402b93bb00fa274498b847b0ced505628393bb26d917769ee93d508520a74147941300be16e42ee936d277627422eec5dd0bbe1d6aa09c4eb00be3a9c2a853d780fa02ba9eac4eb26da056c9dd93d50b5e109400293d7021550465208a3f148a449c521540f86b60c1a9ead36d02b64eec2758551094e4f52a06c1d304e9502e002800aa8130b6c3b75407a65600148518941120e436c005540586460ca489354038212015aa00c2d318494ffe2d7855127fb13bc02c53fb901e1d6a9fcd3f90f461e7c52053f994921e9c54b53f7951e4fd654b8a9d194e2a829f9c7730eea2a82222c44708894eee03b93baa7e33c1c52387a715294fbe03e80af277603a2222c4450bf94fb65468a9519122a6a9f5ced90f654fa602d93e780be16e29f2ca47146629644d38a1ca7c7010402183ee9deb3b6477a87d912da25ac4878b850c1e1ecc9f0ca51077628aa77aca8f146a2a7452d8ef5157e2b1a9efc1c104e94f1e20d8006a73b4e749e393dd82c6056c58e53db855a29429ecc6a500d94f3e76c93cf15194f5e02093d5a76e11ca9e9c23903554f462108423000d4f3e54a86a315354e9e9cb93a6a79b287c9128a5aa7973b9c3d18a46a7930a7414a8698a78f001c14e8d40a74f4e9c55153c590321d6a9e1d20314b54f060b1815b0aa94ee62138425000d4e769ce93b908f601742758009220e4eec2834f0b82ee291c5058a3f1e1629029dfc2dd275a02740e08044a777049c08553b989d64ee430193baa77b2aa453353bb85ba1dba9dcc05d273a002423980410216441a9dbc47b0a0d2ff61688bfca76b19040d1876ea76717cc22685f4a5f7105497d53b1907628e29d7cb6d0f954eb697293ab86820c129d4c7cb08861f0a634ca93151631a454f53a78f2e1e7c54a53a586ae42ea785c6ab1e154e8e5508aa3271a1dcc3bc8b131de94e864a3895316be20dc3ec879f0722294c5168e9f13fd388e3b981b31c454e7e3b98f0aa73b0b849bd52bf86ba4afa9cdcaa30b322a0a9ccca9d0b3229fa5f6cbed03ed4e5e3cb8799152d4e563018cdea7272d840fb53918b322a029c7caa715154e3654285131541306e60d87d8a717262c3ec538983c219029c3c61314c14e163e587c3079e208a9c1c59914f54e06303877ea6ff2a6c5518a9f152a436c546537d87121f2a9bdc4eb162d30c61ec80449307260c37a8c30a6f30ca41915377893e15aa9bac91b0cfd399602284911cc949268e99248a6e7057c0ac83a0a473206491c51038cca2fa24bcc811220625e2995c00726552d3640c8b4c983f1dcc35a8c1ea6e30ae49b7c41108cd30ee1f28c3aa3330b548cc536d89d6441c7538556a5e74bcc18550618ee6142c28280870a224184178536b8af213ac7ac87c30d9e2e440948133220e155c753850aa6d31c1438380c8a5cf011497292e6a41306f490453678cce49f29b2c51d26a54d8e3b58308a66717fc0f09332861b071c18644079192101a9b0c6410c7e17fc33b535f8bfe195431d535d86723f428dbc7f5236d3e9e2ff8fa6a6b702a41b4535985be0b741c55357884e16b43f853558d4a46ca9a9c5ff0ca6496281cd1090d4640e29a8c15d05b60e84733826504854d3e509864b14fd4d3600c8326917b0ec403688bd06fd4d2e16e8054a69321cc07943e3969e1f1c1f18b9084a31c4412853478762392a9a2c5091d96027a9a1c5df26854cee1a7933aa687176c28253418cc24cf28b5c5ab22d54cfe21380ad064d4cf638e863ea677109c99cc0ab0649463e384918ea66f0eec21a533582ea2a128ffc5ff23fd4cce32a863ca663181c320870b0e1a001a997c34919a14cb6204839aa65700144a15329898a058c14e8006a64f104c4ec82d3068210440648322a64b1c5c38a80c8a6471c2c38680c8a6431d743aa826d058d22164428846a63f1c2440187eea3b347644b2531d85a60d0c6fa531b855a380298cc12f031d4c5e169834319a139760f789cd0e3a3972916c6a524594c561d490c0a6270f740c852f78a32192c97b92c08597087c10e82690595) (ReplayFast.packedGroup 6 0x515e51f83fb14a1515632c9453956e11cc2598550a8a3291c1fd8a58a89f29041fd8a52a87b13aca1e544d836628caa25c2bd0eb54fee2d785b127f55126002810aa88f1544a0f944580ba3a9aa1ec2990cb21c2455b84730fd61fc4020804324d21d442d885af021634040048005048e0a7c319876ea86350cc3da8c631b992fde1ac8306861f2fdc02c4299861e194414c84b3285a0c3a8c1c41b05b6460a4bec2370d390c3ea18897d053215e42b7830f0ab650f29cec163273950f627582db287a510e30c876ea87b0b6c32193f30ede18149d38444a863193ca18494d8ed618244a6497d883e0c3a2a0c2d512f90e4e0af80c8861f0e4c32884eb053215bc18785410726186414c8503279232f432a8e85287a001492f90a30ee620ea187c3930ca20a642b7830ea47b29146b88a30861f0a642a083930c3213ac237857b0a0613f494793bd28860c3a74bcb891e050c3e9e483f5084e10540c98e970ede2a9c16f830f10be48f4851925f1f22005407483a525c24322a21c39309d6186465e53a38ede16dc16c8054a68f20ec52445438aea01122a0c3930ca24e8c14c8579072611bc2b785430a820fd4321864f0caa33fc9a353a38726150c0b186190fce4e8aa1fcd71145e2d2c51652f7826a04dc185454387260a642a192f70ca250faa20c343198550fe32a85790ade11bc1fa8643268e4f662758cfe8a870a641c984eb0c32150a9aacb4b14814bde32783928a8710942a14b7f8ff22dfa8f6c33b25ed39f650d8a9914624d5452b45dd868a330a2a1d3d9154e1dba1c9d1ed05320e4c2a185dd02c64a3c74b856f0966190c23986591cfa3a142dc4e7d8af2058c2ad85af000a497c80e890700161e748f34393a3da0a64a15847709d615bc2818579251e0e4c32c943d0cba39f2a1ed0ef287539f62ad8e7d053a3a5ca1b8e85000950de9f98943128a241c4aa800b279650da74bc235000e182474b4e7d9cfa2764741541385a6504aa1dc15f02b60154a1cc2df01090e4e14c91ed2856140c23f847b28620e4aa1bcebf15810e4e2bc857b0ade13ac1c9543587620eac511494d810a01521c9c65d084a109c97d894d0e321a3c1c95433947e225452854318cb20a64a15c4b308e547b614c856f096647b42bc855b08e61974a15542f835a1852a15d3f127e6190c32c8444a3db0a642bc856f0966190c8f6942b285b1974239542b8b5e058c21293fba03a36ec721c773000e00144a089071d7e1aac72151ed89d60a642bc856f096611cc8f693d90cba4fea553c2dd05be0162222d3cf15e611144a48779154e183c48889610f6250a62898a82888b4f3c22253fb8cb21c7497d53d9a73a3a9c1c9c005072615629cec05d02b63a9c2ac494d87ea109c20a81930ede0c5416e82df10be24a475c88f112aa25344a283ab25c147b614c85790ade0a7420b87e90cba19644124af395162a7c8f38a9892f70b0c9fd444597862e143d893ec872704ac0ad810a85334e7414c844512f618649e493dd08de2bcc2758b1d0726301282fcfdd07ae0f641c38045094e1a7274ccb611d5525f68e9830a92f71114275897b0f960f5c1ec838920be01124bdc97d27ba11144bd93d923da4e741fa86431d3211ec23f80590b7219744a1877512aa1e5c00b80590b2213ac85187d912da2ee43bc8eaf0a2e0ca44948d5b01ce41b40c6832f19253a669ee8af3a3da24fa4bed3dd12f60a642d7942692f74f74275844505324e7457792e3163a154411b8389156e1f2c23d847712f62bcc4a1877500ae016480e83f50c861bcc32e90a31d5625b45dc897d0bea17cc2268745103925ee9ce8299088a2bbc4bd4445888a4e7423793dd053218649e48e991ac64ede002893e9d334f2474c893e9e672ed49ae4e9989de3a640024c2782b601542778552888b4f749ec84450f961f0ca0f84430fca10a2222d3d905324f74275941f088a001488384c527764edc79944458b224f649ce93dd285210a427583f50c8650ac23d847f08ee255402c8943002e3ba4773844521ba1dd485187d912da2ee43bc8517184e24a2a15cab70aae042c0208472a8530a649ee84eb159a509e4ec800e9e672adc7998472a83f13ac2a88553156e4eec9db53d9853218149e44f33808649722eec29d1e66497214cd39d0bba0a64237936d021224fa9d4caef18d215428f6c00509823bd627791ec85330a649d485dd0ca21774a0f8299273a509c77a5387948a2a4c54f8a9927b228c277ac47108de4e1c3118619275a3bd420883f50c861954a1485a5268d3bd627586191de94d1e9f9942114d64fc49de883b0ef229045238a430dea4d1a69bd2e505b234da9d6c2d3275922f616888bca8531c8463d54278c9e17729e0d3c1148d41468288a34a84b29145498a9914620b4435288bca847291c5518a9f143a28cc3b9860ca8432914550836f14614d1e4a48947170a2d7c3eb8a49152e2a749a38a34a83f105414c541da5ca0c2aa0dcf3b0ef550665228a3105a20dfaa0ac09501260fac13a8044a80f291c55193c186de28ca14cd387278210a414c829d0bba186432053e794821a9452153d5952e1a9454e53c1a70e177430c939d07ea13ac9b680eb27763bd43f285af0b4e4dac3b793f1059e0204085805712ae255400a801711e2253409283ab197a0c3c1bf923d01be22ec86488cf1d3d)) (q (ReplayFast.packedGroup 6 0x2bec55b8ef528ba13ac16a8b16a97f0b541e493a4a97729443558a5295f7188c23885408a9b091c4e284eb0532190c283809d012a153467f94bf156e096ca608afb2986181c94380572975530e16a876ea98313ac283809d0a9a0a6412389c519fe190c04a94bf263a19daa5fc2d508d6474c02283991a4e08cc11b822f020e2514a5dc95500b2390a2a6c4eb0a0e02541238299297e52ec32c8ab728a6096c2a6893ea9770a6412384eb0a0e52fc04a94c1156e19dca29825b0b4a24fc16a8607037a52eaa60c4eb0a0e025404e82d508d6474c02283990466517600b945ca97f13aca5ec2d5288515362d2854ca977001c0ee8d368a9b0b54303800704720e842a6876ea973001c0f48d36a7a72a4c5299225142d390608385a90aa934de9e980068ef339049b142479a6e091c32e8ab708e612cca5b8789156e0104259877909d60a64190910f24d152de275946b0a0d52d61b78a2aa96707bc18f542389d651ac9b68ea727b301749dd53b185a60d1c661876f1c83067c4d74d378ca2091a3bcc76d0aae096c68042479c8215e412386530ef2299a42fc8371e911de63bc82471c82194c2b785030caa12cc311877310be4ec469b941d05ae24fa42fc7730c9e19542ad864327b2508a3bcc2470ca6299c14c8e41048e186432994b50c86193c275856f0ede217c259855b0c4652cc3b993bd0ef225245c28a69287e28e2a5ad1d10e2626caa59c4eb0ca634dca3f893e90bf209418d87ed0fd616c42d7871f277a001442f51efa3de2252a11cf3b0ef625245c2942329633b9c3da9435149228848a38a36a0df50d48378a20a95f02ac06454ad8f6a1ec46e686a51486225452a5359a6b21dba065c31f01960c9aa55c51713ed3ed67da8a38a95314846ad411d823a10eaa53c007276d52964e680c90649528e521836f145d5286520836f1459527e03e8016a4a34944517549d907628f29c8d3911541526e5248aa314b64f549014e41848e193c7204c95992a34b45238dab147946f624991bc9def005c00c80389c833bdc12386190caa13ac67f8e40a933166451e5497946a0cbc52d54899926497c6d0932aa8e707b400c546d85a60d0c1824e418ede0b7416f8e41206a0b7416f88f106de24da9edc4930b4a1542917cf4506493bde12386191dee1f2c275922f27b6511c0948d010edd511e2a985570b5e3a9a77bc2991dee16c48e893da87070e0c1bf8281045550de3ce9472a7b716c402e8ea7282d41be1dd8a369def48bc12384eb05324db49dd85071dee41ba428c12910a141be28886190ede51dc68080810b5e00fc094812510be195423b90270fc2119242fccbd05ba217c005895511e225144a08937065e1dcc3528f0c9def193c12348859f06274a123c4eb048d06de44281b695e74f6c50a447798f635046fd424795e615e477b824700ba096c7538491156e1f2c5b6847b08ee1f0ca1b88230b5241bc2a9543795e615e4123825b00ba3a9c917c29929111d9e3b3877a848f2bcc2bc87cb048e48bca0f87c30bbe2744a358491202a1694a4b93f3074650dca368005000e497c83690a321563ec4483537b80ea005a917c24715e615e414c8e85283e52242dc424795e615e4a23824728c2177c3e1424795e615e477b8299048e1f2ca3e936d0f8604a423d88231a02481c33b424795e615e4a238ef7053216bc753855728d61f2c0fd87c3169e04a423d85310fc23404a2484730cee4dec3b781e500863754123835b053e084c9b14af389d648bc2b78af30b52514c2a9847b08ee41baa38c697052e1a72579caf3245e525ca4c93f30b4a3bdc2b78299286e19dc23d846b28da0014064800724be4cac1b7893705a65172a36c6050e2e51c434c823128da141aa4cd22f0ade507aa4bc56f0b4e514c2a9847b08ee17d40a8941ea45f2bcca1b922ea92b06ec10b5493a8e2015aa48c1bb0355523e5218d71145d52360828054a6970b7c9a5548b8d6a01b2a1bc6611d0a181455b847328a61a5c93480410e2e0574a24522f95e63bdc14c922f0ab650dca44d48b23a150de3028643291251fc4329436a45f2bcc77b82990c8648bca4594891d0a16e430293a2a9171814742831b0b621f840078699052631eaa44d42327e620eca108a3f14164ecc5108a43229a184c19994879626311a917c5531dee19dc23d82990a0e507c03b8159245d2bce2758af2a7af078c18f8327069e4f5aa42c71f03ca1902a3bc7f128f61542579cef727e20a643218af3288e4db4a3e815d08f611cc0209476a907071c182548180da28a2a3fc2d7162d51f6a23936d28be141aa3dc4c31d4d51e6132830aa8ef443ca3b4d438ee6350a579c55b0ade11165798773088951de680945ca8eb0614898547387620e0aa38c60925761a62a37c609046a1a72a34c0fb020a51a4022535b864e0c7c9ad80169def3bdc32c8afa992b296c52793cb192951b602282410126015aa35c55128be155a57dcab70e022beaa34d01b00a93bde2758ef6a8cf1db4193831f068a43eaa32ca7d289e2f7aa31c321063e005c0f480c8a8c34db40fd945f82ba4eeaa2ec76f0c660c9a77bc65928aa3bdc2b7829908e601042d28ea70b52155c8878d01289250f60f783269def5154a1e82990cb22adc239804124d23bdc88780810cb60c9c319886527e64ec2a2dcf0314cd516650e8d331465) (q (ReplayFast.packedGroup 6 0x4302abac4eb167d55ce137826b042d55c604c89d08ef72b743bd5249959e1f2a738c1011ce24922a07c3d5138a503c04b8aceaadf434c947556d847e06aaab5c6bb2ad3159c6d455678c1206aaab2c12d025e0c1aab1c9f313ea225450255619a9e1f0aaafc5251ab555763e387490f95532617094c8aab70b841cf555985161d6a80cc1632031555e14a839a99d315446748554aaab15e461b88e10f862f046a781292aa74db488c4cf999f2251aaa8c6e107c21f225e6cbcd1291553e2758504aa9b03ac9bf554b874a0cbc2195549947a0b44514554780d6019c2eb4d2585ba3492aa2ca211b42288aaa1d2af2a2d5486a9e9520aa83159c35f8da884eb1b3413a553f87a2071c16a8304aa7b1b041d98e46aa77016424b553986c206342345537947222545255455892234e2919c2e328aa48cc002524985aa4924022427587a20b0411b81c704e954d680a87c6aa5b2374a965533820e41e4a6b4ea18c120b84750553185c65152657c0311052237c56184cf195d54be20e841b214554b656184cf02da174a971d28f25c54f7e11a93deaa57019c0348438aa53001c4835527800a42aaa92c4df097130c6a8b8e631861548e80a87caaa43367443d551f91b6133aa8bc39b07320404a8b4faf8f463eba142c2871d5609f41428200aa3b1b041de8e46aa371e5c2cd8ac3105215a41df87b4aa33128c3075517846e011290fc953106e25245c283bf243e1ed2a8ac4910971544e26781430ba94496275851d2249278613189e0aa2320343e4550f82a204940c7550da2321494875550b8ade464aa84c1b31955392e48d8afe86e725ac1b98e4aa45b34b4156922d12dd541e40c834109c21d4c26d92e5264e1182a82d3270641540e19e89feaa030ce419d89eea9ff025488c5261a4c2073457a8fdca4c309bc3678601038a40542489260a9fb2524a7dc91b0cfa298aa7cd4e112d553de48f896ea6370eac98d54f58a4a2ac27bcc1cb0c023de431654f38152005aa78c5111d722ac62758ab0a9df04ac2ac4ae3978a2e140368b350d422b8aa76d4d7251e423aa75c05512ae015c1a094a4a98313ac04e94c0a9d30ec4168837ca9cf0ccc19e89f0a9cb4abc99654e38796099c1cc54e1923619f2996c2db2659537e8838496a9af4a3c58e54d58e1e1d6aa63c3d715e94f1e20e93c6993f0b8c64f4c0d981a1f5aa60d28f0a1551560848d5915dd31ae275928f0a1631ac2825443848e18b2725cb851c950e364cd838d039d4b9e1ab92e6a14700148514e45a79239122a1c5710a8547de8fb81cea85b124c3828696a24b15bc2824e438a0a142c04d85309ab341e494746199a4e0e7c14a8242888b09bc1f9438d84de0e72123c38d096650b41234299a7062a3a123c38d0af20a64892844523a21fc4a3d871d24aa0e3430c82470966190c557856f09d615640838e432039186614c9125088a47443f8871d071a091c32984b3155e13aca639442888b0e342bc8247071a449414c84eb251e11142a5907929ae1daca6a444589d644941c6861927e615bc947855b0ab204246ac84450ed6181430394c0888b190c4be93a708893566275912528aa1866892838d05321864275928f048e35642a594d729ab08dca6a4d59871a091c2758619251e193c892855912fa04246ac9442a9bb295c1dd8a308bdb17b423254db952e28b48a38a52a9b30b8c49f454d8a820b54131854c9c87390c85154d78ab2534483c82e318d15356947869d0a960b6c83c542d8ca250b2a69ca1915362a245218a2f140206cc19881b0a98b4abc1ce5125a24a0e34259942d0ca24492587c3d7161d4fee55f8caaa24b0e3414c8247298a15e42a28643251e15bca68907905c644949fd54d185c208cc1d053fb80ae4fec77454c5871a0a6412382db0a8a0e8411b928ea90b149c6ad53a98eea20ea94cc4c50e41448e162834908bd2c7ea4286768a9b474c1cc4397897a13143ad438d89d6091c1cb9299071a4ea458f8b16871b091c94c84eb072e3bcc2ab838d0a9a2c5c8915299872e15342758247053253149d494d105c24a62a62cef304b6448c1708e35073208e40d494cd000d448e7798ef522450e5e123854d09d65314a6985570c0a1a741cb876ea9a7197455b4e0f85c2383a57dc2e115f508560ef831f042a06aaa25c7111006512aa68c5510aa6129c08080449323005c00c8990a1b7041c1d0454d89d6153412388a38c0a50222a6c4eb048e153432194c521b6196432d8ab71dea4e0445154cf8d562982451c945126e241c47d877303660ccc45154059a82015a86dd4c509d6091c14c936d020e0424a02938121b553362628640a1b74ea42c890daa80b190ca3b85af280a181c003871f08ed50162d38057280a0e2c9fd54b985c2181ca5c50db928a241c005894121b6250aa02c9450032005c483800b12821dcca0254cb87ae1f2aa64c2330355531e170893ea98b091c2758619281135661708d58a983251400c8017120e002ca028940a89b513450e4ffd9ffa2522a5eca9b0dea2a8aa2ec59914bd47f61dd8e4a9c2f2a4452991fd142d2bee11f83a08a9b091c14c82d50a9a12cc281928f23a6385c2a0454d89d6091c16a854d297a2bec23d85010f122adc184876f1dea067c49f4afb848e13ac2a682d50a0e025432e8b17127d153612384eb05aa0a642a6847b0a02) (ReplayFast.packedGroup 6 0x73457c5643a3a601140808618ac833bd44a1563f85aa474c8ea8307039a025c0224daf939a032416d8daeac7b0edc860563ba0f2090ab1cc3bb1f9558de16d831eac6b16c421187ecaaef0ffcabb4d118e6a344421d563382e21742642c2db1909580e1538734a98f1f0ca6387c4a86b50d41718109231119d629786752c0558c63ec87d507ea1bcc7504e198cde3862b17c79d0f462a8ab16c2df015d58ae54786cf152d37263ae8dc90ead40f620b903ca2c70d942979162ac532f244d34e25920a3892ae9c4b109d152b686085d4a8fb14ac2718e7e908b1bec42243738d4a0dcaa12c4eb284946062899180a45b1bd49164035865600d22dfc7730b7d3a4e3518e92a0bf1b3c82f410f8012043a9bcc0c926f1456e8ad81d49a631e846984451901211427accf592ba551862bc9460a6a316f49a852f182c64bc23e0c7c11d5121fe1ee887e9fab194c7ea4b798ee62de299fc2df267d47961e991e49897203461d8dd9243525e6408897918962db286bcf8321ad32be7c18cae86e71e9c1b94f0b8ee63c2a801c06b2005412ea73904aa84b51f42824e719ce20112919c109246532563e78c949e0f3c1ca1240358c9200d289ec06922793a4e3cf8e92a6371e7498d54319e0e52b294dcf072861043e94d810ea6f327349bc515b92d2456a698c7751a6141d63b9907480471f3c01144518a3e1142a86c5792a19518e1a09462a8371dcca0d51fd8f3247f230cc2d50c31085616e8214a7df05649f753d780b64f5aa30d4612a9d4f363b993cc8ecf1dcc3b355d78ee64d1a970c51325c14ed630393b4a58f1dcc96353518ee605da8a5c77322954bc602d93508f831f04978528580864a1243fc03f10fd48363b9920c9e1b1dcc7864e698ee639a2835c2d520d53f562928fd48c1b0b9430655b58b5256d2a1fc601287d50b62d7942c9eb3575c7ac55b7853a56daa75c05929d51536021854ca847140ca114c2782c6309a4a6c769129934de1708d368d231e643484b798f422de2adcc645183d48d640c923480e70b4403951278ee6449a560c7731581464619791909f631dcc7d84d198ee63462ab8c5212ae156362bd958ca86b1c6ca1a54378b5a56e24bdc6e112f54dc6168943697fb1e745fe52bf85ae4afa964c5ad2591337e3038cdea49b17fc926526986924dc25b9c4ed16e548962759268a3cb0b4c8f243ad8ee60eb267bc773244911362268cf6a1171dcc8454f018c123c0255ac773156955464079550ab4b200cad255d98c065762aa7c5792a9d50061a09400a6070b5c9814ce18bfe338279fc8111e7d4f2e3e793caa33705448cd403384e600ca7d1c3611f4546061fc816d2301589e033806908755896367903eac47109c46b56218fe20c84388870f295d498630086cf24c218a2b0fd61d0f9604a41f4561d89561baab0dc75f1d161392b0cc2f1164a22aab0bc1cb28d9470e0e291c2ac2b1ffc3c65613800e0014294893ea42314b4908561184d21d7ab07c89912755836a388ccd0d39582e7dd8bde93430d7c4d05609827205540ca560782b6475ab02c3470f19580e1b38790ac0312dc257875eabff28ac3518a2cabfb28ac5048df3144557ee27795d50ab1578613887c49eb33d64af09014abf33eec7ed4bed97da4422a8ad5152a4557de25b86f0abeb015402c805711ad36661ac8d98abe713ac2b7851f0a09502e003940aabe3129427355efa6f626baaf6c26904d60c2aadbc4271e8a032459e4ce98082010c24885712b6e33a2af5c15f279210a2a94c0052a5157a63ff8c2a99fb14b467e546385a64c9ca3155e797862e1491455e592be391aaf1cad9240537ae27585791bd55786371857d0f8549c62a892710ab1151e57a85470dae51baaefc3f50fe1577656a892eabb7105c20c90a2abb31b940e1862cabaf2bd43dd81cd0c59412e156904aabab130c24b55d3a23253045c88b990f9557465c887cb0c5a09bc1f455cf94fa05d44ff55cd83965102ae5c5792b2157266f787caab8f10943f855c5867627c2825d54b0872412c51455c39fba154c13795c182520112a86d50d2a9d56fe3b988e6ab7b071ca3655bb900a30aaadcc80522b956d67f886850aea56d2adbc54324ae1542adac0fb0aa93de61aa8f78a87f15ec9478ff12016098c34c5355a87e4d54a4755b38926267a97dd2fb0fe1565e3f6829d2b2d56c6572826507dd56bea1987b10f6a453435a83ab14a9444e00280072226241a575c49115d556b620b8419203956ae15f845eab53290cad3d20314a922f63ce88bcab4b1c4420b87eeab4705440929448ab4312a42ac51d78aa6475c2ac525fa0da0ec492f54e98f3a53a24c9c2d31325567e58e911902b64eeaa77c2e31ab150b6249942d29de2b32a16cc432859567629885089ab315146ac559ba23226bc18481c1251d235ea2488d6ab3310943f55597884e4072acaca51240628faac9c18b0bf150d62108ea100ad46a6a1a91a8a83f507cac850ab8ee6001492f906d2156241c1d88fb0ab2313ac2a993bb0a152ede07a8bb7056154de4a48b852a6d530601f94c0ab1f10642d887eeaa6f54dc534558d813255d2ac5d57d128556262bc84eb0f8e1f0c1ea9015096a12acac3d46b223156164c787c6ab0743ac2835581a1d64db2abfca21066a27caabec237193d55ee1118b26aaf31494282557787fa))))) (q (q (q (ReplayFast.packedGroup 6 0x13a4a1185070ab616449f8832925b62fd41a994d3184629645288f2d23cd308ea6993cf27e2308c50e8a95151a291c519968d934e2d8c8844c23a6aa257c4b2890f106e5a341d58c23055a10ecab789fd02ea29ea611ca1313de28240ba851518455a3651f93b30c2d13a629184eb0a0a15dc27492dd0915588e12485230cba1e2c3fe92d309d64e0487496232d1a1c74568568d89d62abcb1ac0152cb5588e87484eb27020924291865d0f1616bc2d887e50fc24a4c02b82e3021235649b68504a4e349c424b91d70082443a874c4eb15fa1c4c30290e905c637eaaf4c5af0b625a2aa98c5ff0ede19449c0968ca9db05cc21a54a585aa15041e88263073d50560d1863ca7ff05d44fe5345ac0e1fc27a0ccf52bba476a735c5b10b5e529a4abc1e50c7d24a63848ad2859b0164949424989d65bdc12486050e2643e46fd424989d65bdc4ab892909d6092455b82cd28a616bc2d88473008215dc91294b728921e1cb7c42cd956e13acb7b847328a615dc2d785b11dea5b3a124c34706a20d4c73582490f0e48bcb7c82cd0b62529a166d6f9245e13aca7687ed008600fcb11424989d65bdc0e9954f0a0a14249a2857721d60b7c03a82490b5e16c40028425287909268ae84eb23ae57ec02f8ad304920b3437394149cd70d1c1a9841f05b639ac3c3922f2c6a5be46d74e6b89d614149a28d592a6124a627596f71252255e2ff865121f259da494c4eb12ae5bb4b7b8929156e508c73584fd26da154412d93ff131a5bf43c6968b0fca3e7a735cf410f2207ecaf4492989d6255cb7680212de224a42d785b12dfa1e343f287e1294a07bc73594b2adfb16c42d78783294e5be6212911e925313acb7b915d259624a43c687f30ff61b9cadb82cd2df20b4cb7dc9b12bed5be61f596f529d9255e29390b312ad5bde16e8b16adeb0924a0656efadde455ab79d109141d56de0f382ca9253457432f86570f0648bc3f68fed0fd24ee421395b72b2e001449456f189d61e4428496f1268a0b4c58b95f6ade30b7c87c80750c660c8ab76c41f28120b6c303832126022ac64c6963a92af457427585271f162ac47a0917b0f221fcc9e786e7048e1414284855b010e5bb45348c411496283c512832b12ad5bbeb4d953aaddb13ac20f940905b6356431887f0add706cc1d282d125bd5ba675a8a0cadcf4b7424356e5931a0c9a4abc0730c9a28fc8128a0a9253002c47d8907125224dc4788957066e3ad2b71c32b13dd53b627594ec861f124c18756e1832604b40988506adbf180492c556f8c8e479a558c52709d6356c04d835f2ade149c1af8ab1048e1e425d9c52317655b7655b869b156e334c34f56db99a6091a000c0012a9d5b669479118adaf13ac2bc95890f8e000485b850aa88f13aca239118a2bb1ffc8ae922f8b5e2f5a8aec7ff22a245740288005245d2d163348b44abd31b9c123522fa2ba1ffcaf48415069a1fac772922eada3195cb68515d8ffe16c48ae51698e2e45a2b6ac8090f155b4e38b869e8033006402b96770c7e181439056d18e124a4ab67c0571b5d3506003871f1a815b361af89a8ad97108492a56c9902a2d4ab63c1ef0c7d5b16a5995f7021258eab61cb211de95b06b51863ead7f016c02a82e32c755af662780069aa31e5c6a887d4ad3f1024b4f56bb898a18e2b5cc7b50d6a4f82b1dd63b07415ade148828d0c755ad614982970c755956b2a8a8cad672a7450f8df3151d5ac65288f2d0c1d0bb6487861705da2152b57c2370d9a1a62b56c60f2d553f067e08a64ad57408c54756a980660042557c109155e2bba74ec0411d395a765af969cad4f1a8c50c56a589261c5459455a184660e7a557d5a1155d3f4652d8fd1143d48ceaab9232ad470a7439054f78dea1e7c351867d29ee35e2b50c7151f495a7e3e08b8f90162e3ab4eca5f14ca07dc531569b8986337ab4cc80b13c95a5e31e863905361c82823d04715095a5637a8a64ad271b5c3e5569186a2381ab47c607127d5a361719676ad1718f47a28638ad13130c31c5677803218f287ad0f5019259da87ac35121e94da69b48c430d355a1e1458398993f327caab568589ae17d2b41d6472c952fce1718bf2ad033924374567f8f2e1f64605cc0b1c8d59f611e8c56993f327c17080568a931e5c2a4567b858e09841358398a9b31dbc3bf94d8acf3180411b8ff10d3959de16d8351190a2764190567580420882b39d4c70c4e12ac0224c0d8f2e3032b38c143086959be019839ea98f18ac13886269c8307341854cd9901215cc66c94c713ca0f6495584b1164217e42f98e410a5a063aa47c40f0fd93aee75d948eacdb010401f86f0acd7276c573566993ae2b9a3e0c80b0f822792b33c4292949599615d81e3043d598e3b583268eff180c3bf5557aaae0e7ab30c75f0eaa0a44163565f8d5628b2874c2e121d1597640391deacb7122424384ad09d1596659e89d9172944461a89110acaf24144595655952a28cc52c8a9b2072287287ac2db083643d2b29c6a31be557feaff8a2eaca309bc0eb564f84e2075ab26c41b083a2734191564b84e60fca722c26f1c8957de00b801906454bbe97787c0aafb124c9fe85569ce346b44ce4e1794a6573c70b4af5883e34924bfc3d515ea55f44bf4af595ea271436a8e7096471bc4afb8b22ac931b6c6ff5647808200fc3765645807e) (ReplayFast.packedGroup 6 0x56ca13419d81021c4c302819d063218c4a1f4319810224dc18c91d10e261814acf8631a36a18e218cc08109d62bf438986050b5e16c44d9962308ee46d403c9118833b0204302893709d606748e89453063250b4007842713b10c668e8959f053f1c4c3f491d10c0a092494785792b663504412841918f5067604087130c0a16bc2d88aaf033a57a43898605001e2764149831b0e921a620cec5af0b6202043028713155e092458f968a810313ac14f8081033a17fc3b783190c6215bc9be87510aa10c6638483190fe118c6318819d0bfe13ac3b78081053e24dc3a885510ab215ec9a58d008ea317fcb448ea70c4e591cb394631833a17fc040829f126e0924275857916fe15443a896891d4d0676040829f126e0924275819d0ade2dc49be8551156e567c3f692550fe2200440286f30e3a4f3ca1295912b4624c44a481050c621444af885f48c6353bc6208f031532286c67a8a56833b0a7c2759453049218c42bc893727e215dc2bd855b277a020414f84eb033a1c7438f870914ce235c9e789931882534a4c9d5d529fa15620cec6310af215dc2ad8249277a020414f893709d61fa43f8819d10064d14a9b959513261094b779292ab2b299c8f88f3b18e154de040893ea68b01749a2493f83ce18fa318c249277a0a7c49b84eb0aa22adc72186312b3e1fc43798709127e310449b829f010213ac2a88ab70aa65644a7ec10529df39ac55d8054a9b32a6c3228a8c9cd7181c02a463189d6154455b85531b1a37ac3fc8e6b2b95020614f8937049213ac31885ff0c9e1dbc040857b0aee15e42b78d41033a1c749a588d6833b092497d40818c6246d427585ff0ede0a7c49b85510aa60204acf95910fe2067402a53e59536287467a8a58833b0674aea84ab0c5946d630f82468ea313ac2a98e432b2203ecae84631853e24dc12484eb0c621c24a0a91b50cb61fa440088030ea21d24123959f0ab615ec947857727ca536446b96ef132600241f596f49327264c04a959ca9b30174b0353e58e121fa4400864327c9516e6598a408c63092431885790ade190c49b93f10ab65362855ca9b152a3bc45464d418e3e49543f48417104918c612486770c860a7c49b84eb0aa2154c55b90ab26fa4fc49e78d410c62201491786f30c6a507ca12894928b62a4c54c8a8b153e291452b95e323b5516e781933b295550969e793f1170a246ca1293eb1b9a2bfcaca542595362a548ed8a8ca6fb1fdc6f550ab89d60a7c2a88ab70492190c49b93bd215624fc379922fab3e1fc249fd3cf27e253f4a2d46318cee48bc3f487ed0c62056c002893ea1570924275829f0aa22adc7218553126e37ac3fc941f1cd7587c02e8043092d350602d941e853f39ac14f864f2c450a7e73587090b4e16c42d790ab252635049478577056e13946e487590fca099c0f7829e9a8339ac2d885af0e1242ac94982490b4e350431f828d2de211cc7f584ad0eb142ae73594150492169c9de85af0b62350449b86432156156c9be93e5a77a4f94a9b945aa7cb200c8a851f1978a2e1494d93e5151942ae735865b282a16bc2d88d410b4e24dc12484eb23e236ec002901d29de390c85551f1ae0616bc2d88d4100ae09242d3893723e25092a77c24726da42bc0855481a35228dc51f8a0b006a2882a0ac7f52aa943a638f89569cd743a4a0a8e6aa76f520451e50e98b5e16c46a093b70492169c32190e90ab615e449b93f129b217fc38f90f0a9b34ef49e78a6729a73c0c4a48b850f6229a2874c5af0b62529c2d785b11a82169c49b824921d217fcb6d942500ae47c68f89118a1d31c7c2d785b109d61dbc87484769e0f3c1c54f54c5970a22eca238ac5117a28daa23ca4726fe2962874c0790102511a49bd0e9126d2abe2d785b118f524dea9994d3155e193c32182490b5e16c42d38d41277a24dc2ad85791b664df66dd80052a5240744a08c63253f2e1c7814db3884253bc02b49378b6216bc6a085a729a62abc32d864f0e12092427592a51b6636ec0028c7b2a52549c80e89412db61aac9cf8e43126d36ce952824909d6370c02b88030e920b8c0848ef5048e555c24b8e431d392abe2758aaf0bfe5362557d4d3049219dca628aaf0ade2dc457781072d1e24fe49f8d4103c24a7a557c249298a13ac9be85791b661c7455791d7020e350449f537d84924ef4a6296cb29a6190c27585510aa62bbc083937d1b661bcc38e8d412e0225029bec9e90ede181c318953b0fe212ac9be54c58b5e16c4a5394c50bfe13ac3b782e30b6216bc6a08056a98b534ca6297039fd6091aa62c5b10b5e529c12485b10b5e35042d384eb0842447ca6280570212511c8f88504a98b4a3c2bb85790a8a08bca628824a9a7534ca9956ff8aa22bbcb7f5533ad962b4420f82db0e3a54cc6d75701aa52428c80e8aff1cae3c0ab7fd6890c0e0162b7ec10723ad5bc627591190a0a14c40478056addb2a4c54586ab153d5b3e3248a0eac6b0eec3b356238bfe57a2a69c5b10b5e36bca0ac71f2d8d308e54c8a89145e4e7c50c44e9a73e284a124c2490cba424c12489ab0cba13a4611871d267a0c4c3f84c2389d2092427585230cba1e2c96987fd23ae308c08280050e3e49548aec9d90c7d308e29184eb0cba58d43039415162d13a612485230cba1e2c3f992d32c461ff48ae85af0a4613ac32e89ab26a6)) (q (ReplayFast.packedGroup 6 0x1544a228956932704143a8807d09d653044c982d30ede350612492fb09d6350438e863723ae49c4193815b2891264e082875100fa13ac2bc94ff2b9639ac65e41058ea201f4040824909d6264c237810515262a645458a311bd64e1c4af890f2212350497d8bd10e3a428c938939d26960c9a6f5c2490ea204145228a930f4e28c45408993284601f404084eb0af2154c6f585512aea03ac52b947b14060e94aef90e4820b39042bd8e130102264c235875100fa09242758d4125f61c7446b91d724e24e740828df12be93906275807d0aa2264c1248e1328f64bea709c99309d601f42bc855128f602043a8942303f611ec288855301d655d46f5846f0ee6092431f947707ea079c79d8b9b282225244a98bc3117620dc70987a71522294c8258a169c27384c35095ff0f960b448024e13ad62308c9bf904b141136ee8168a32932701f42758e130ab209246dd85790aee264c72095fb25f5390603e84eb1c2615646dd85772a75384e1248dbb0af201f46a08e13020a001438e92fa9c2736ec2a5807d0ea213ac8ab8e6b26961dba6ddc07d1b672fcc0404d0186c23a6a635c04100aa042a5f9c4eb2af2514a56cc1c52345264e24b84c327691d4603e953282e31e6433e8ad927d501f6040807d08de05c494785458bfe1512397c6431c25151632994c682e3020403e846f09d644640b8872f0ea21514a35475180fa13ac0b882d51a411cbe04084eb20e2149423794ff1dca4dac7ac87e50ed6180c9a6417180fa0204237911909d641c429290eb0aae05c42a2c6530ea105c6040807d26d61f847d3407d849201f45498dbb15322a2c0b8899302e23bcc040846b0a8a092403e8dbb0b6213ac9b6872f2846255c38f93b51b65255ea918def0dd63404aea41718a8a092403e8dbb04ee2a2c5408a991526164404094f129ea280c4ab855b251e15e41258a9f18c6258c48285cf0ba205c4587c16b2181255e2a2807d049236eca7f871f250e43c22a2c24900fa2a4c5458a991b7615144ab89938ab615e454f86e70f32091cab790e91435255e124807d15261514040846b1de64db43978a4501d628c45458a991b761c7c4ab8a9f270e3c1c4af895907ea243c45c911f22124dc44128a1b044645924abc2491b761c7c04094fd28c11cbe2d885af1dea04044a280451c8209bca5c4545849201f45458a3115262a646dd80810a8a156c2bc8a9f18c6257c487910914361c7c4594545849201f45458a3115262a643518a811b761514397938712be243c8848a1b0e3e09246dd8081116719844ab472f84922a4c52287a705a2164404094612236264c2888525010e295c50183a5065a05d417888b111662f1448f8905119e19f42ea872f08751516124807d152636ec2a2871f04922a2c54c86a31b76108454f8bf3049236ec2d885af161e02025f9c79917e60b8c084822307361a041d1891f12c232ca587c9452b3a3904b2894b88a8b09246dd8421010213acaa7911b2a1a14942ab8b0f2c3a1f2ca7790b680fb16c42d78081049201f437987e10a8a31ac00280072a52002c4a08ebf0c8a5c02635c71f00f915162bc95890f861f1ca6582730dd501f62d885af00fa156c2bc8545000a568a2a2c545049201f42bc8c6b001202546d9c425261e1faca09882498d744ec2a2c07d0af216bc2a2855b0b6209242759405001200146d98c6b1d72023c054943898d74fc49e7842505be07bcb7c831f104a0ca41a48c6aa80b01f42bc855b0b6216bca0295a3800e54a480e800b12823afc3cc8ac098d72e6c4a48b850f620c6203ec5b10b5e01f4635422f8c8a3e0203ec5b10b5e0204124822f2b460b64a7f809508d64db407f807d008a5744aead523202a4a0aae8c42517ca209494055a3845e44ee275915b22761dba694cd290f95567633081e500ae181c31d55958c8a534e56e8ab4a807449c515422f845e0204275940329a6508c28394fd88f65b1aa69c2490b5e13ac88c946b00f201d424b84ab29a653f420b943caa6f28bc3228a2aa9fb2094b7c54d3932637543e5540389d64ed402b4eed803e1212117c5b10b5e08bc635c005000e54a400589411d7e19143518eec845f16c42d7842118d60b54a0191d31c820e641179642a80713ac04082d508d653fc3b7915b8c0e015a635cc6b084216c42d782490fd620948ad8497255e534a8adc8250086456ca5c805705c604245f995570526375a635d403084202044e287cb25560f5c1ec846b18d6446ca77c00905c62fcc9bd8293064d500e21086e729de47745cf8239280553be2d885af0102532c24b92ab29a73bd47208056a99713ac23584ab2a1a155aa3ccccd28f151a62a88553092203ec6219468a017073480554c58ab6390aa29c4eb0aa643ac88c54478af21b5ca654dc1909e37027bdc7f91ef550fe1a283209edf14847b750e5946250648728e9e9b5f107c6d7542d899233caa13ca4b065e28926d7c2db15a241e4388870f020e36baa12c8bb298a2ff43d78433146d40b65418a59288e40b461041c38c06070c31453d1972201143e5826f0c5137ae3fc8dea9e230b0411082710eb13906170800704724f441cc4c19a5ca39025bfc35b24f92c7e6f78c1893271fe47884937a09e1f1a318ca83148e29647cd8a3286332a34519939f1439067608291d6810313ac040819d0ade169c5b88acd23a2) (q (ReplayFast.packedGroup 6 0x149c94580e8a7bb0f7c40587c4a73b20243e287c326fb161c80a537186a245ea9b5c2d5060e475404e827100894d3661b873f0f954d2e3b59170a3170eec156918b08654d161dd842b05ca2d6ca58807d14754d0651d806d144d4c7e57087b902662e42962c501024e43ac5679514a50f20348c94e579cae476a5b5cb6b14c54a0e3cf8d429317262c6754ec18d9a3b043ab527184da09cc232524f839a18a24d9c0c9139a26ca925c71b2b8d31ee8e8842518f5416632a90589c7b04f40898e3c99031dcc640523d883e1fb24a0c005000e2502917ca0d067a27d28d6c2a5109d468e7d38a64a31f400c6d34ca5978632923bdc7730ef545963889598a2af5b3452f4ce78cbe339a635c00523ae455c0028c6b092d44ee0f0918e98f747443898605084e31ea874cfa714d140ce3b99032a1cb1c24825c8030fd140b621380052bed401613182429eb31a8c3d386f7044e33d4aee8b269c270b4c7094f07964a282a772c1e726bd384e055943e9b77079c99d4db383ce4d026d7c5ff000a001cb3b8653294d34763258a0e96e705d44fb4abb8c0e2aea3a8c92115321d4454449219dc2248450d4b7194ca2b365668a66963f17fc9274acd8c8a2982557caf903920112553c3a7105126ce8368b692a4d264e1949126930b273414f94a691af197451c46ef8d9e510cb12462f88c2119c95792e504e604bc1f845af97723c0a2d3c98511a111ee8848a50862b0cbc893424994fa29ec5149109142504162ff864081031f1c58f87c280fb020403e81050b4e2004a85410580fa04144918080833b030c4db4105833a0414040807d0cb209242bd928f0aee11ec281831505a63504af6870900fa020427595c70fe21d649ce84d911ad11ee124928f0af60674040807d0cb216bc374847a8b5f16bc040819d29ea09242bb928f0af6041403e865909d618bc388870f11ae109c3f687470902121427f801f038e5102317c2d30aee15ec03e808109d6571c3f8842711ae18bc04a933d1d360c4cacd462f8af613ac26c94f50aee4a3cafa8aaf0382121427f9441003d16be124928f020a0c566d7807c84930674082808100fa19641248315284613ac2a980812abe1544753898d28f611bc66f9317267a51dc1698313135d0c562758081020a15441248ea700fa1964b7f424980fa1c24082922f020a13ac040807d0cb25bfc2758553020e1fc42109292833b0414040807d0cb25054275819d08de11ac12495a510060c542d785510ab215ec94782c3185a51249ce931e8b5f200ca3d8ea709b230b43aa82c30ddd0c566d9807c849301f4384862f01020674235846f049201f4a0a81050cb213ac2d7855b0af60c54ae387f107ea4e747724315833a16bc27e857b0c5e508c040846b020a01f432c84eb0fe24e740c98425062a235c23c8aa7098e152c99e96ef063a2dca318c4d9091116be0ce862f284601f4a0a93f101020924082865909d615442a98ea701d6264c75c947707ea26cc318846f1d3616bc28346319c262a022d7d3f11e7616bc4a489530c622e1441b94810d421ebc79182a1284a10cc51149b39b762a7a4c9c081033a18bca1195748c5f0674082807d09d618bca3d8acd0aa118be0828ad0833b0414040807d0cb2264c5b8819d0e1201f4401808109d6563cac8857b251e15dc1618c2d11ad06765b88993020a020403e865909d626cc2bd928f0aee347437481c30c5e09a4afa819d0e1e390626c8758833b067446b4d1d820a01f468e8b711366156c72085770af6264c124807d282a0414040865909d60fd42138ee591ae3ae43188ee51d3616ba772ca811462291454f8a57140648f48d68f9a8c6325244a98b85106e558c94d86309d37079c99e4e4180fa1c2404089b30aee15ec5b88993020a01f432c84eb268a0204292807d09d62abc46b4e1394ae53748728a029b67200ca474b71820a01f44d98acd9b5e4a3a557c4d90901264e4c9807c907f149441f49b3820a36ca2d8c01d043516be79d8b9a820b01f42d785b1020a00144c9c08103de0a7a082c5b10b5e01f40408105139a0a7a23dc1cd0c5d0a7e38486590c7d07a621281e905ba0c9a082c07d020a02020f5c34f003a5992082d15b0209042e4df8fcd137504163be81eb00ad01f614f85a701022dc428e807d00ee274203ec07d053e169c5b8808121724df4275856f159a042c08293dd23a1042e02d871b1326042a14fc47b00fa13ac14f91d10c0a1c4c56693dd24951d463248a1888f701f455787510b5e16c4002871b010213ac3028afd136601e423d85069bd72a2453d89fd142a2bcc4ce8a50994328f44f98ca1146d11ee23d8638955f2abc03e84eb053e47443028713159a4f7423b4aaf80fa16c42d786050e2611da3a8c07d0ea20a7c5574d4180664a0a557c75100fa2abc6a0959f23a1350603e84eb05aa2bf2085c05b286a042a557c08117e61d4603e85af0b621d44082807d0e3618144d94993808200fc378949292af19b4962475180fa18143898aaf00fa1c4c30284eb22322bf403c805703461902082c9cd001d01f604084eb00fa15bc2d3851d16e242e49be85510dce0414753824700ba135c2f985f509122014092818f01aa2742082c07d224a020203ec1050ea201f44c9808108de11ac4ab824909d64bec169947b0ede15442bd8d4092af508c27585790aa6) (ReplayFast.packedGroup 6 0x251c5af894f1afe1e5c3b988cb139a17bc4c7800b22262b043998735093e13347e98ad6931f196c2e648fb802a428c0708007000a518c4a38b5f1ac20fd477b4747931e567a00ac0c9002a596483640159f6e4cac3ba8e25192600547c88007000a1d1c00580c9139a3eeca9388fb1306427469688f105b60c9c1fa8d610fae1f7447687970b2233644aa509d86a60cac00582ad12e620dc7ca88f105b60c9c1fa918508a225527ddcfb71c4a0d4447d4fb7802a3e44b0980151f221ff47b694a69c4b03244e68e251f6d261e3ba8d550b3a261a00ac747000e001400a85bd294e1974b2d8523294d3edea538007000a1d1c32e80189d7f13ac2bc94471f6d38961a68bbd882a0c924a2c52317791d1e3a3881516a619bca534747800e001400a87470906529a3a3d6d10e8e43246498f9102ea001400380c9139a2cf4836832d01c24cac47d83511d7e16644a28955071655541938f7107ea10a43d08bdf232e38944b84ebf91f60d447c88c9326561d1c86481750192273459e906d065a001c0028807203a25163cb877502ee23c416d832707ea2f7c7dd9336890714a4241474786a65b4447d40e18192001c4e6800501c21d1ca05894521923e2c1a995f7064a1fec40a82db085130762c188e0928b1d1ca058005000e144407080150a2a529c2418f908e8f1d1ca5348fb800e0014afb82db2ccd1d1e39180e10a22001c00280150e8e23ec3c2965b0ffa006247dc0e10a223db23a3c9ab01c1120e337907e81c323ec3b68007000a251400590a30ee61d1c288801501923afc28b90c909d63dc40708483265616744c187a10faa25b45dc93791d5d038604c818901c1120e28890a3000e00144a288fb1d7e145c8648015294e3b1c275876d0e8e03240868045213a120cb89901d24be3074070525f800e0014043809b20da4de403087672c6a0e8c92f8c93081e0e6ab89cae10b0609cc3dc509d800e001400580150192273423784fb120e039419491271f9f003c4a04ec789ba3b1a47dd0a3000e0014288801501923afc28b90c911f606341a580e69853160c28348fb9926428c28b90c9000e001475f94a718521d1c28888fb069e0d14a93906d156625245e18b852e26001c0028fcf20e242e480e855b213a3dc2b89cd33120d23ee85185172192001c0028ebf294e30a44a2800b0e8e144400a80c9139a039c072832502ce062404d83f520da2acc4a98837086a4cdc21c83a312aa0a841568fcf0b0623ec28287cb042e11ac56782710dd530a62888007000a005406483291852324c197833b20da432404d80e49853001c002971311f614440038005002a032475f851718524322b89c3290a22001c002801501920cf486480e7031a3afa4a2d0a30a225c523a3c6430a22001c0028015139a18fcb8989450f165c5c3a38489294d5c5e3218005000e1e2c00a80190ffa596ca535713800a001c2888643002a529cb8a8487001619142379528a8c72e6c86f97131925437e7818329000e0014064946311f6437c6685463800a2754a31906cae2b001c0028015294e3afc271865909115c4e5cd8339065e26ca7e7c46f002a3f3c28e8653090d3f3e7e785ff2b213f3e7e786e310ed3f3e02c846f002a3f3ab88c51d0b0641c22f7c007000a19142f7940aae1f00fc11b92749d23203c748570d8f1e1e443388820ae17181438096ae9663058405790fb16615c264b4895d042d38462c08e10ae0f0b4c93e56239b92588c990570587ea4b02b81c01f09155c061ef86d92dff203c3e256f18a060c2a0c7c5f30bf604c40c756ef86a23a925c4cb8915655ac63248c7d162632aab47c3552a7d59ce03e8a4d14e629c4b23c7032349590e4e7807d13d558ce8da95f2abcb42c4af249d18a3e2742b11c4e500860b1a6fdcea110ca37ea553c3a9154d587e0f6863aac0f573c5294e6ba52a0322166c6071cd6456c16655fb868e5774afa89b12bf639ac32b94730c793c7678e8aa2abf70d1caee95f5136233bc16980af28e60c8aafac3470cae0b4c98e81e72be33344af4c15f26474c8c31f5417898253c2774c747091131a66348ee9282d510e0ec9442abc7195c4099604a8b728fca2d8a469df33be455155df94de29dc3558a70abbb195caee8347238557762ff865710ca59daaebc05f058d5746055817b012e037a630c1e318c1433e83c90cf0735572e2c1893682a304bc0a88192ab8f157c29b49e9a55627a41cd55a58f3e1e8453855a185c25682ad1d483008934ae35b8d2aab3f1f1c36b8dd8832b054c0ca559d8a3e5b52acdc1cd0089564636c9102ab1f575c55049e985c627a2ac4c46f0a46245c2868769010e18ac0d682f6aaf306cc32386b521612ef640a8bbcaadf1584b195563a32a1f2c1ef8822aa771f143e183d71bb154ce01992d0aa2b42f404d87bf202a5436235850ca9fb1814a7ac65f157153c60b085b4a9df087c10e82bf03a9532e0228b911bfd52e600e82c518a95186a309316a92702346a345b58b6a01f42dc5481830e39e2685cd0b1e0551de0f282b9043d51863308361003a4824a7952cf8cc24b3aa24ca7322da29fa053c0a70191511603e85b50fdd510e379863ea87f0a8c1fb8ff4a8732f0c6558b8519660bae17588e6a86b17fc3298626a84b1f0c25885fca82b12fc26285fa928713b44a1540586b23c7a9f8c09d06be)))) (q (q (ReplayFast.packedGroup 6 0x17be295801d0bdd40a681488f0a0db026c835c521185141164b58d60968735845a18d549f9f1e8c3d48fbb94b601f45264e9b884a109c74d80049f6f342434f4f919182256279fd28f2b0d3bde3ea82890fb12e861b08ba09da7144c2e84ebf800a16ac8224e33aa762e442c483d90f8d369633489a308de2d148d3848b0bd6245c28687691b4936be28b8b9a9b47180436787c30c4e304e2598c129af30d4450b4d478e5210ea682c427000933663e385891fdd324e5268a11134e29ba56bc69d0d32130c24a4aab8d361d6c26d849493ab376c27c92b4939b12d42824995932a0f544e6497f932a0024275857915de3bd4a7f897f1de5273616a809513630d1c1834995932a271456b83d513622e44371809d26d646643c386250a1926c64ea8995138a2b5c40382d507aa324c66c8d471a0a26c402286eb013a08fc4c049b195ae2aac25a84b12a9e273400f89b10f0a122a682cad7138a201c68286eb096a553c28289cd0ed226c43c2863c9a0b2b3c36a809d1a09351e16a83d50526068472f8981013a2b3a66ccad7100e202c4ae8aab05aa0f543c387830a460c149b580210336278436a82430526087a649c2d507aa47741cf815b068e0c1c88584eb1dbe57da635cfeb0a192cae2828507096a3c624eac995138a0f54021834726d5265616a83d50af226546ed823313a92b5e1ea87c7165615e456b4b2b87aa1f143e384b70c320b540048b2b1fde0114835807725092cae01f813513012b5e1ea87c50f8e0b544ca82671bb52aae1ea835f233d275602c805700aa00523eec2d507aa27523edc7dd0ec21f6a4d8c2d507aa0c1418389b113c202744ead2b323b9273616a83d506ba4afca41830726d6025404e86d520d6043402d815b048647724c2cf2f2cb5186616a83d50f8a1f1c5a38b910dca04ac97b81c50c31250635a8e28920f16546d048fb87ca1f12070ca610d46298a002c0051b5e54a2002c007000a273400c932b001e2504064800b11f600548518aab01c244ac63e40c9803226149954019802a428c3b980e1000e001406489cd120e40743cb9463128e2d7c00c8e33165523c6324950891db1acc1e08e4688ef1ac46d44019939a03246498da3002a428c00c95270ee6001c00288f108ee0fd401194eb20d911de0028007002a428c0708907203a518c4a38b5f0f2e1dcc3eb87d90de616442ce88ed08ee001c3b4860518d5241e002800719b2324c6a3906d0032549c4ea890703660054851864901c249ba4eac9d51282001475f80192a4e005485180e1000e33646498d470f9e1dcc79f8f91107623c41e78e911fba002c3258d4b0af223b24eacebf0032549c00a90a301c200140038cd91926351c83689d5128e2d7c3b9879f1af21f5401188f1079e3b4ca94897915ad3b4e00c9527002a428c0708005000e351c83689d512922f0c9cf91090d425bfca054ebf939a38ce379863f1c66250437a8ed29c6727344c44cd99dee27344c48ef7002a428c00c9527067238cc4a38b5f08561dcc0648007139a00145958d2d19b21e8447885911d7e23b277bc005139a001c064801521460064a9383391c66251c5af877312821e7c59586f30dea18fc769d40b0cb2529a719c015214603845cd4b2b9a5a1f5c59588f09b4710246d14e258a3a41fa555c0192a4e005485180c9139a0ce45558c929b931fdc3dc937d0f8932ee367860121f92aae1948bbc936719546f44983838e0f94a3647478f4a40ca01dcb910dca1b3c1ec8e32803307c44d98019265601f47b889cd00761e947e740618e8e54ea01dc0192656001c00280610076324c00a90a3065e1dcc0708f4c803300ec6498007000a03244e68aab00310a7e2ce81168033006480e8007000a0a7c6e489830015006601d8c930192001c4e6800500322aae1fa83fb1b4623c200cc007000a38940058cbb128e2d7c00a90a30ee6273400c917f1d06250200cc007000a389465d894716be2aac7c88015214600ec64987cf03e21dcc06489cd0de61c846968cd90fae47fc47885910f4226cc00c890705b623b41978643064e15cc93987cb0d421dea712caab1f2200ec6498007000a37241fd8f6111e1372665d894716be00548518773139a263c32d89410c7e1bcc6bc4aab997638946e4879f1282001400389cd13062aaa712c94716be005485187730f9e00ec2cc8e249d33098410d4e2581922734a448b2b0fb1372601d859919b225b45dc8cbb80761f3c0648cbb2cce0b6c6684cbb802a428c0708cba99b3005485187cf0ee603244e694890fba2cae1fa8da2853f005485180e11d32518a01dc0152146038414f803b21bd2b5e2cc8f909557263ca05429f802a428c0708b9b0077251c5af803b1f220a7c9958007000a3bdc20483f5155623c24aaced30ba10a7e01d89cd12aa23ec14f940a92ab005485180e11e06273403e8f71002a428c3b98007000a252400789410f4a351c836806111cd0a7e162829f1006196c3848dc88bdf138c3398488807703244e685ef00764caa47dc0152146273432186451bd254a2465c2c50ce638122f7c007000a17bc4aa843d294e1f3c4e688fb0cc218fc4768b2b0e4117bea5387cf0b7a0054851877301c2001c00289cd0f2e518c4a38b5f23fe23ec330863f11da1bcc3ea85910b4617bc39088192a1517be0038005120e005485180e128c6) (ReplayFast.packedGroup 6 0xb221f8c9ef031a28243b983f11ece119c23187731ece09ac164902725f21fac50f52f98ee63d9c1b78a0b05b652ca7b3c4150812287c1b78a0a87e327bc0c6936f07e2148493582c308d2119c0198413000a136c1cb85fa87e306349b78a091ece5d5c00284130156118c233826b25f214ac76d80df02664ba41f852f9831a44c497c4f67831a4dbc3b99759000a136c2fe85f90a2216942d584c51422287c3d08f6708c643241e786df141648d416886431d653d9e2c883f508121f647b38a0aaeb3063420990c90b0e1b7c3e1536f857a4dbababc4db2ea2283aba4cc2b286e5d22baac4151a3e50dc3f585ab05220012ba9c70923495d460c6852b0bf95d3e2ce8da0aa2329945318fb522fd4c562c19510874f0fdc1fc83a726292c3e2e88b0f0b9d03f607e8054ae9b20443e4574b8de62b92b1ac3e72c695d262d58004a73b465466c803327393d2e7a5859900fa28d289bc5ff06ba072c82c822104da44da85ac097216944de0e5913696e72dcc525408d811a0152b44d60d2d124432ba3c1630b695d16ba2859314e55d1603e9398ae8709a41634f339e661e02ba0c097068a0c1ab78d6f10f954e8e16b93a2ae7f1654675409181220152b9ec6e5249d31466289660a64716ac991573b8142261ab6fc4c50b6958663fe878a96fb205c5be543b88c611a414782c8a64716b40024c9f993e555c0d39736a613058400250358cb6079c81a943b064e18f498480ad264550ee0f3865b287618f2af4c2d12b7d50ee1fa90352bd257c41a88aa10ee60d2452d834f140e0ca451a911303ce196c3b4860714d64a54a1d870d000a0aec20d8a490a2e0e949708a8509c630fc3ac880d0d423c34551543b952e50ec20e808714920b441d29618abe3079c32d95f11be957a60f3865b262e57a498e5339869e4ce2b15c6070c792cee28f8b3a97e318742854943928629ac29196de928718044a18bf1037e18ac27996ee97e329242758f5b05a218041728a1f17e22a8c1d8962b0d42362c31581ad2e76257c45782ef06520cc43c88527140d5cee3d98aa2ac57180431386292c1a266c7e8d10d09861a625f8c6010d9e5894313960d133644342618bf09f7319e4547835100c613ac4a19739088e58ac551444780c613ac4a1973914f20ca43cd8fd11f72111ab9cc23f0c02189cb92910d1a713f4652d83bb0d421b1c7f88a9d158a259441b8fd107ea383c0948afaae6f0b8c02a466f8f221e3c33788208e0b1c143838004a4af495c12d5735901233f2b99c8090f855cc60aa8153064d5cbe33083510f1a1e442948820ae5b0b541cf572b96c22acab94c95f2e4f2ee455957258ed25c8e34c84c30d395c8634c869f09561252b8fc1630009343e0ec8d0e888f1e2c3c8844708a6383ab8ec34917395c6e3b491d305fa141c2598508a31b106c8c65719855a191c100571780ba017c2145715a5b629aab7fcac919a159de8c1839aaccf0fd4b4856598c0a38c28a4c7a50a6d2c0e5819148ac6b37bc3e256138cbe424aafbc71d00094bbe957880b25dd568e1cd94e302560112acfc51f261a141c049c09300a937062cd8dc0ab272bbc02a51c18bfe30e431484b52381561eab28190aab708fcaad55558abe357c714553b9032564a4abc4ed00aa1da423789569d3306ec74c9490aa53145c50054a7a956299a840d4a72a5213b402a81c514ce194c8405529a94e14449a98a66a94f529c32994aaa61b49ac986552782a617d2a53c511294e4d4ca55550b8c52189c0e68471008953ae04e85850a0d529e2768055295607148405493940e1bd44ff548984e2074293ec65524f93ede30287131f6e003a9aad35514dd497e302925ea90724d439c54639d8a1ecaa23c715239b1c5c00240c7881a001203ac35500ea47341ef81e7262e5004a3680c70c7a084c2344057811a015a8e6c76b0c0e524c6124075a62e4c74a0080752399502e2778054a7470b6402a536b9e721f529aac64514e549f62ff927c80b30d5402c928b096a12dc9aa936b07be015c182537d8dea2a629bcca6f14e23bc4539536b80b24a2c25a84b726aa35ec1aa805503c206f430381ab26d61b9c3438640a6d7196c1628218a6ab0254276850aa67f4c9c98e52f7860e4afe18292b3812a015e0de805580aa015a945c3551e3e4b94ad140598ed60b5c16c96770caa196c16c82d70eda1dac94586e72746015e02c805700094a2e16c82d7071549cea558f02a4bf1a1431c51a7896a142a8cfc5310a19456e2528696a27f4abc20684649a0306342958d00a227079c4c7470d8e1a1c2c00250dfa79e4d549a0855f276d43264088b6d08c5428e24f8da69e171dcc785934696a71ffc5a940d18c86034431c509994de191c50842cd94e628bc5008a7f153614542c981750abe1e6c84c8c5a81a3428c321876b059a17fc86490df222644fc0f38db306a245ecadb832301a20082889cc41267a444c895c3131355444e32187f121fb148c87bc79125ba3cba86fd0a30c860b342ff90c90ed600149ab933f084e02b40f387eb064231043c392dd2cb543268648acd1242079c6d9933f0009432654c8a890c92432450c800503ce4cfa864c649143236cc53250a38c86017c02d92cb084a07bc8fd85b50ed21dac8ad87eb064e177c2ed80750a0d427640291509937149464d835b251643da83fcd6114b5)) (q (ReplayFast.packedGroup 6 0x2e44a855765859e5d92bbbd24909d61f2c1388b912c3a5d94204946aaeeb29fc54c9757145e0f7c16793a514021464612809d2ee60c140d687cb0d422e446c38a88aee70b3cbab8a2f184a162c04a93bf00155d9654c8a890c9237d450c47dd826a376c2bc809504c61f72babca990ec60b3c3b289df05a2290c1e7840912ea1cc4bb888110ff229fc54e97570ab6376c130845f02ce382c05893990a263b4c48088fd11ca2d7c2878ef72eca1f62babc2cf05a2290c4ba84090e620f3c3e59757159e383c07e575784ce0b3cbab577188120f3c4f2976f0f890a3618f828d2e915dbe25b846308c204c41368044ae8b16f4ba24c838ee619246414fb78c0a267c7db576da1e6427a01cc1e700715dae04b9400aed30a3c98350d3813620bc1ab92d121a6376abb3c5ff2ecd046e08d81231da55d9e02c9058aecb052c43457638bee17f42d584e6aec3162c6ed86d728de08d4b928494a4c72a6c3cd926300fa29cab82c09b0bb95b5e4b587d8ad871f1c2c68feead3b21dc23787bb172202642864cb5996a2562b45c38b14c9572602586fca9472a74977d4532945023e04792ee97d72fac1774e6f84ae0eec73754ff82c65a2aa29c77515390b361668a54a847026c896466f8a4619ba9f4c1730ba94f461839083812a015273fcab71d4e12ec73f42d9800201f4577865f009e4dc4291851f004242dcafa835d24124f3c16c83a314d629a43d9969d12b1365e841861285b3015416c8d9683471dac6cb81a2a48b314c225931ca16f013c5f1d3710a46008432f8be29dbf1c3431f41d58cbe0d440ea4c6994b628d477c8ac4809f149c02741d5972e07546294be386a2079c5cb8c5312ff58ac0eac26903a91dfe2948de08b7311a4230815517c50e2e1a989a88347181c02a40018af213ac00081a3223651ac1c587cb0956553c29385b921d6537a2dcc1a32a9e00047f68579071613ac3c394ff1dbe01521c5c1a32a9e149c2bc84eb0002446c7f6880b071653fc17c8b1700a90e2e2bc84eb28d643ac6ea94de85c704cc137830107d1068e0008fed0af2508c9b681fb0f06068c2bc84eb0002508c0fd8523156e15447f6880904b616d4405807d2e2e4db4293898d0f0e1e0c7cf96ba834715e427584710bfe18f49e8876f034603fc1c5409f811e0152000c001101225fc2bc84eb042201f463485272d86446ca2990eb27d2441c2dc924505c6027c85b95c9007e0e743bf824285c715e400482e2ab93027c85b95c8ad8715e427596c298d315e4275850526da0004404810900fa4e0463456c3a6da0424977d38100a94596529879f14b53aa6516879f14692bbe754807d27f213ac9d39381000220242bc805505c713ac03e810905c62bbc88393e90b724914b1d40018af200043e3852725565b0cb6b4ea98bce5d7c8a282110fe6459491e92ef223e4c8c1c8970514e25a447545705a28a1e94baf87f31f0a298a977c5e7083e5d7a954c42300093aa65088995144e4bbc5379109122a20dc7548a4d0fe64aa44fc90390de65c143f552ef8fe6051a954cf7514b9451677e914515293aa63f989e51d52103c25b92ee828f4aa46ed86e5028d5d7ead28a970f4a29e2719c8091c655b8e11f876d0ed206ac31097249803300456355e183ae5944af054f58ed253d2b2ed56113ea5b8c4f85561aac20cc41968a0caac3288c19b8a08a4373e6c7a489eea2cb29cc3d28a90a28b1e9453b502d8e321c6c0024fdb94f629f43518a7e9b7f1dd452d4d638c0a0c6c3898d9f02c616d466f8d6288a3084428f84510f1d2f269dc902c955709941358aaa8423195c1084b63986e160cab08c28900f269c5e48fda84a3451412891651a0911d652683fb14750846b2e88071b7e1e3423a878b0a460ca4350821114c2283c90d8a25232e28e40d987c7074636c45b19090810b021402a51c989da2aec02a425184a24c8c8e4575d8fd6058c3f44977800a16d43888ad2834f04ac4bb839b034e090ab00ca4905a228d26dfc475015b1b846ed4017815a005a2f3d2d514821ea45384475900e1f0c3e281370f16162c022826b0ebe179c291961a8423201c33186d908ea1e343e187c5026e09ac2278045096612bc6df82112cc1304e60987c288eb1b6433188070ebe1e2c3e187c50bce580409b961b008a11d41378dbeaeb71ffc475543385aa0f548cc839f00ee049c3ee4f418f3e191c3518f40a3b3294451f945728660eac8ec5759831a206423456498cca592259fc2d306422e8c0a9958693234594ba443f184da3762054c3f11e761dcc59f80a914165d4c41d40a99e7610241948a09066a27bc16d80a913220c7a054c0a906415d5ea59831f03da090aad1c75908ae1d527b3ca170d56285271dc4b70066568a59fc3f106523cec504833513de2cfc03e87731ece20ec50582db25d20c7c054899183da264259fc77314123d9c59f82df05ba38ea59fca131422164c289877314123d9cbab89012eb22874bad883b14160f3c59f575b8ff2347c6e7919badbe1faa59fca110b26144c4ba92f902ce466c2e8808300ee156c59f8a0eaeb3257c480855f0f3617443da8d7102ce0e8c97c8a0aaeaf144c3b988e51f1f3e3c8b643f18ee6282479d8329066a0fc440c8805143e0dbc5058f6713de0b6c9749687863e51ce0549472a5f30b6c22f92f904c20e6297cc2db2d0e) (q (ReplayFast.packedGroup 6 0x48461a395749b1f0d1c16981ed1b1d42e6b7b90829b1f0c7c59e88d782be02ba369c6d30a3e363c46b8bf49b1f1b4c28f93711416363c51092110da6378640484509b1f1b4c86e8a4720de147c6f08a21146e290c55589c3180228fc328961914921dd4b8697911bca363c51d90b91471363e2ff855b0aca158c79586f31b1e2b0c0f688290496567ab86c6510da6437451b921113e60cb42ad896d115e562451c52118da6437451b851f1bc2290c555804f24225cd45058651148e300451f55718b6e420a48bc52314711b4eab88a430cae5b2451b970d2bf628f41088a470abe28ec55c84eb0da65e7cab88a430ab628f41088a470abe28ec275891714715e7e5208a4720de28fca2d93b30d563392b86ca3d2ae2290c1088a470abe28ec03e8a492bf628842ff8605147e0b6452086ab276633947565571947a5c34524979f2ae15e863029358af3f15a42b08a47147613acbcec0012f371814b99c0f70edd5c3651e807d1476157c52387f32b873e1451c5571aae228dcabbcbaf147155d64d58a38aae328e41c5887125b6282a438ca3d13e619744d581f1055a007c28a8599068e2884aba8871099255c437986f5181e2902abac2ad02ea24e449d8905106e17544ce92c1076e55daab8c73b0e72191c3508877147d54ce30286d2a9a719a45f454b7ab9a470c84153f9865a3ab499b854f07fa2b9a8efc7fb23bd4f2eb61953323294e561a8970ca58b149c3c8511b8cd618a27f6d025158937760c6834b08cd2aae6748aab0bcf4e542f34ce9948e08ec03e8ec495572aac75f8a4895572aac79c85732e662914674880d000d33a65558f390ae61f0a555cebf14923ce45558a4510123fb2555cebf14921b2400346ef80fa1b2438188e11bb2161c5558cd8800f1e8c52187cf27f23ce49e5876509d615e46ee8a3d087a001c3e587c3223633a430086ef08e2570c17185df185133a62bc87cb07461f0c21e8a3709d628fc3228ce928d652dc248832f258933a62bc84eb24da30a42ef8ce8a96f021ca35876709224b16a918a20a23715e4275911b2a9e4d0c29085f1258a154a003c43d146e1a840038acf147e55c432289f30676534a6eecf39279615e427587a314861f3c9fc87770b7a52dcaba8ddd223651ac248979d2ac715e4bcd4ddd8af2290c9fc87772f3a558c3e587c3048e5e7c510957f0746208c6ee8b6d08ae06b42358471004208849d9579d8d4238b41178a3eaaeb16f479c93cb0af21f3c9fc87772f3a55d451c579f8f961f0c2298822af3b15e4275809928d62b3c248979aa96f15e42de87770a221464a5b81fb13e6124404c8acf2f374ebc41187c2994b32944a4579983ce03dc193579784fe213a989c2c5100610545f297971806054c9895797882a0d2423057958392376278bcf17038a0432bc9c6a3229537961ff8de4af231be41fe87d6af1f0cbcbc6cab5170e2b1abc5c94114855e262cd81430ba136062cd8d80a72b01f49fc4ebf8fee3afc9ca5787a6461fb2bc2c60726f55e0e7f8950aaf03164caaa577fa106142a6c4cd891e55070e614809917224c340e1809eaefb005c02a8084aef707148415779813e141abbbcb4b12b22d7c7754dcb9b9616d2bb0c7f30fd55d0631981ed2d7f04343b750d78f2e435a0b8c67902e14d6e07b935aa58b15e4962564180fa5902ac5c07d2b15567e086959e9e7f13ac79f518b8656462a7acc6471eb157be9d195ee9f6f1c4c7db4c9ba8c2326a775c7751dd5501e08196bea63f0b5ca0344ed89da5d82943c2d32e813dde2c192869e571dd47bb45478b064c7a276c54728150b7e795800081ef0b7416f405581ee0152081c10300a901e603c80548107020c02a407b80f60152086c4ed00a901de03b80548013002408640af801202ba899c33722655d260df8217043219b4010524b80be016c2da924a982b201484a97488b0b02642c28c14957b007455e53fdad160b327dccfb927f95dd6513836f1475049609781252ab5250eb458a00888f1b3c55186691346111c4a1503d8ffe40f43f487ed0e32106400a5773950629640ba8a0485bf0b7c02a4dfd8ffe37f2bb4ccf5149558be334852308de007c24355b5945214544f84ebfa12a109c75f5407838a06aa9cac7ed0fd61c6c991407f80fe0152432c86500a9495e234976908c543e641096049c5b180427586d3a1f243bc02a44ef95461dd4a034095a2d20252187c54324ad0a967f282a51c5903fe07f8054847758bc7738a46800f001c342939509dd001e27786d3061e180411d80070d3e3424082400789de1c54ada8006847708ecb6944ef80aa1b4c2a184ef27b63fc407f85530b5200142ab86850c0243c29fec94314690c3e1878ff102024ff42d485a52ecb00148c6ce1f23195d5e70f9542ae8f2bec9948b28ae6f0fd41d1967ea7fb0c3c7f881010da613ac9478557220e1a3470f974707413bd677a8054861f3fc4080830f15f6556c09b85552467124c9e3430f9fe2040470f9593061e0154019813509de48ca187d3fd061d042608480549c3f0b84b9b4c25831a14ac2fa40959c3e0012005d757145e0f7cbb9916114fe5d5c51782cf07be0c146128a99274a025450085192eca2e6c19e8a19037a002abb2ca7f15325d5c51783df059e5dcc612809d105e2a74182894716be5dd4321977714e62de41fa81a32eca) (ReplayFast.packedGroup 6 0x1ebe6d7854996c23caa242c0d92b863b6432c8de30f560aec72095fb2dda12141a08daf128e2d7c2a4940712922e1409d87ab057639047b38ed925361ebc7ba8ef900fa1c24aef8b5b26ae597a7bac949170a4a6c25187af0bce254c41b94bb0f56516c1fd921f08660a8ca67454987ea107421383130bce3be4907863e890b1eac76c95fb2dda0364ae186591bc603dc18b82bb1c820c841fa8163084e056c77c927b2bbe502c8eb40d99db219646f180f7057603640468345135d036676c83170a9219646f180f70f560aec7208f670d4258642428321064e0d2c1a981ef07d65bb40028f7509c614ac0c18481091203648ae8949075a0434235808502ba01542fd85f5008a20042ad96f51df20a848ec515d8f5647c42ad85f502ba04340424f75a976179c3d5965f0a2631cc2af95df013e0434a468084890b179c15d8ed90cb21eac1fa97a3090a41bcb2f8f0b084e3be43ba8bdf107625ac5c2945a9e171c348ae454981ee1524b2683208a9319646f180f70a920c9c0f78edfa80e00122a4c313083a3b7a27ed4bb07761dcc27e86ab1f62290227ed4bb147e515c1689187230912163d58ed9090a5bb429584e3057619643508549083a13f22a4c70d248e001227ec5e707ea52ecb0c83bb0ee61eac7208f670306058c21385f51df2156ca588b890a92256432488b9150e28fc33d94e8890b204c7ba43179db219646f180171db219646f182bb0d421eac3868f090c7e1dacbc281ef062e0c74a79949f0ef2001400f963b2c3255d426c85e7090a12242888f0b297626ac71284fd2dda597c8838c730abe577a785c8192d92469478596ec85773b64b688709272e1eac77c86f30d420aec09d94d5069252ec1a896ed068658641a795c30652145c6d78c73128e25442518b5f177e2c641fa83fd2f32533c0508ca2ada31eac3508ed9057653541a494bb068658641dd83512dda0d3cae1832901ee079c32c8e030c0e005c6d7832712923a6c20e8b85272e57a4a2d42bba9aa0d241a881e7252a1964002870d05761d643ab84e3103e16d496554d583ce4a5407b8df519a2057c002870d116547be40194d49d633ac417285bd2da13ac63d591ef1d623be28f7d1df1db13ac62de8eb10eea47bc3d5855f05b2577a8f7ced90ce20ec43508d5123de1bcca5d881523c15b46b688ed8adf30d4c96256d18d425b4410893a91df15b4632b87fb2df21c244948b8d0eaa109c25e96d082d72e6c5dc965f12a224144a38b5f02d55a1e2cc8f7300fa3be20b5ca870d621acc3cc89d71db21c8c6f3803118fe237c26789d7150e1eac2e785d50abe05acaef807d1df24bac6d5514390321c348a1870d000a0af43ab565faf4a29eaa67d327150e1b04b3553278d661aacb344eb18b325e9a720c3291daa597ca6782d31c825a1c5bb4e41a79e3b54758965f299e0b4c6e7870d0d424c9c720957520395e9ebd293829c83597c75894cf264e4f3c76a82d31b9e1c34350844b203a196472057a58d5629f2bcfc52b22615e762d19216aaef373c6a254cf9d623b54b2f93cf1ece586419996ed22c64076a678a629d63597c76a93cf143a3ac451983332f3a5bb2758d65f1daa0ca41698eb1203a110c85d501d85a65a1c1904eb1a79e0ca476a965f2f3a5bb48d095771df25e7ca8280a1015640749b7818d1d615e8e2088413000954161699504af3f29a49e7979f00ba1c32758d42927363ac2bcfd3cf0d4255d2abbd5772cbd5e768b18a68acbf4f3cb2f8a1d14b20ce419596ed2bf628cab2fd3cf1ece5e74b2f8a50af3b3d9c9e786ab14a6597e19c832b2dda57ecb0c4ed59daa3d9cae1833729763b54ae18f67067a5bb419493cf1ea320547a85619acbe28aa76aca1d140a0cf4b76833114664f3c19b8a59102a3b54b0255c393fe1aac4fe55ad90324b94231846103160b0c02247efa6461fbaabbd3cf0e12200c3f593cf10061c2435095ad14d255d632c84d90ea923ae401870911d54d164af895917722d7c5cd87d914ea16545404acba3ca0d042048b9d15964846a4f8159001130764068c1ca2f7196c16291e10eb2206486651478b420ffc3ec4ba1831a20645d0505b8a2e39a26a2c70d0c7132864048882934b19746a28f6c8da7151493542edaaea1b4c00f97a305d9245e4ab925890e3147c9b846d3a5b628e2176c2ed06a20bb448b917a85db282c51f82ed147613ac36989652f3a2692369c2ed147613ac9088a0b2aee21c4a99979e85db48449d995751416288451f89f32aee28dc19682ed03b2328444c88712e3233a44d289592b86230452186d310261fec51e905b149132860f6810d2422282c5108a3f122a25944d2821114864424bd08a4085db484451082ed122a25944b989a50422290c8848a410c0a28e432e8f850c761fcc3798f2b14912696abb8a37242228843698a472c32451c9a28a43149228f432b851f1ba10bb69088a212aea27ccabb8a37065a1b4c5b78871148e33a4b0c906f14860bdc4d286570b9a290435587b705da257a438c8372aea27cc9088a212aee28dc196821114860ab451c865d0a463e14b6a87f3194229241dc8870af4728e4b86c6510a463fcab4ec51f170155d61a99574ac33291c6748c00ab3f3e14293969c88b30d1c4d582d3009e149c7c5809b2e0a42f476d80e504de4fc46a980ab008a11640c9880927c5))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1c116425f8c0e420a116c55b210e1bd4ae78a7d0a3e1e44194969d20421f3ca498451152a276c37c905107765a544b288370e5256048a885632d6a1594b3590a710ae48ec44f83fb1af206bc116825ead6b0ffc0b49336ab0357ccac089d08e531ca435d86bd1a8e405c0b4966aad2b1bd42288a9507761bcc5778fa527d558f65ce898d2659573e3e785bd0dea114453195cb8a4626925abc9ab1f81114684386f308a2572c5ab835125b6483c0f38ee500421dac303821d043e0c7c0ea81c723712d5e84386f500021144810959d0f9e411cae594932b9e45442ca89db0df22bbc50b801f055a0cdc7e0852317ea1dd428a90512e1a5aac3238b5711a224044b6899d0baa55bc6f2963c96af06cc44988e504020dc45ab55cba10e5be2228d08716a9035e28f88090f1e160cae58fa901ae1142b43c0a107ea2d0a8a8ca730dea29c2843d695210d16e66ed803304da16e2843d6710cbe454432e9086a2a35a1c379865d0c165d8420f82ed082a337c08693b114c629945078a4b2d1a289259fc2d3167e45442099586ad0f5ad4b439695ada21974b4a56d18cba298ab5ac65d14c6197453496d10ffa194432e864315de299452e8a5f2d6a2982b68c65d2d2a59c2b63c51f178d5b163fe8a6aa84729342af8a58a7e30d7c29393f12845393e20a8e4ead6b157c8f3568780fa59c632e8a6aac6f598c16c8001153613aca049637129a28bc9d8d0b9276158de16d8409069a58dc0d296c4acc713aca99564d901201827d0c6511f41586638086989bd30d44a7a96f7006e079c41092451bd20752ae1c60b22263c6a9e6c42b1e064f3432295aba06a2a72585cb0b2aae154c2ab93f989820012585c1071615077602f81dd1a6d4b663cf86f523b5498e3b68504a4af5e8c00295ab03c655ca8aac66118a545461ef925706093fa640291512f0d2c5e8a3884e935b2c5c4d68a9a962f5a2c6f049ad95222a2428f80d91966257c48786170c1e06cc32192d91431253652a83bb05ca5a2c9fc88af129a147caf9856f13a2570c8758a1926da4b6cb7789ac929b13aca048a7f0f56498c52a89432d161dac58b915512992c5e3b584eb162e04224a6c76b09d63fa458e91070aae142ca7885b5129a3a9a7f4c3bb0ab64a3c62d907912ca0fd47f4515587760b943d590eb219e0fd420e841b1d3e00144679107170a4552ae1c4eb12860cb4172968b2be615bc4e8808721d60bdc9b694090366180454453f980fa2a74a298a5512860cb417289df2d161eac468895f04ae0fd41ff82db27f22744ab0d0eb219d4fe652a83bb0f56498c3da8ac509462a744ef8a7f02ea15a49fc54cfa99e01f4a6787fd05ca1eac9fe54cf85da514c54e835106dd2cb666181cd165a4e8c1834fbb8b2616647dd51cd95f63a84b528107239952ee0848556a96b5ad49158758a963387c69049b185a626c2a46c641064e1c7468253499bb60f949a4545b8c06420a9a4cddb039a20d46ed850326912fc60a382d517e2376c3dd81cd2de20c2c9a4d5d921052fc616a8f17138a2e44371809d0a822fc43b74c5d80861b8c62e5193a646464a977c1c904354aa65518a5b151e2a746008a1ea48f049c9084dad876236b291bc71f264548b62c18080a3e30e8c1d8839905d90e4e14e8392a3df1ad490151a98fd61fa42109322a23f1fa4acc9322a08345acbae95990009035e955850d01ae509203dc76f00f626ba7aec34720751ff67ae87fd084a109c9918bd700093d763fe8381a23e5e1a115d1f105da1f3c2778f5d0d6a487c3ba883b045641048d4422b8b7a0bb48f88f5d243e1dd45048647137e1e8c4ac896516be22e441b8fe5208247bc83783fb055a37942198437109e2b0cab08e3d245a21f444e838102f200ac1155041a08214a4512521f8eea0dba7aec7cf1eba52d2907c65f17c147c63e792eea3df1f3c5118dbf06dd476630282db281200440868d39047e5a6c9e3800526e637c28d2ccf51aae3caa8c9d2a90fd9461e409851f0f2945765308a0f14963fb4512501da1d614227bac35b284539561ff8e549ecf53cc0724ed987fe59c2758c3452175097604f80e4827f164c2af8949128e25445c288c7120a1ed412e88d90ee6144c287811b1da6551c4738539027e31fc1ba9348997320641628cb89cb349ac8c94cb989c648da27ec5651cb113662ad8b888997001426d91ee890b20046e18483a6461fa218bc65b127d0aee0f7966321e1036676c86a10f56407432c82bb1c820c5c06c805d00be1c2caba8f0909b2337c3b4875909065bb42429143100252ec1639397008609a427e896d12d62ee45c28daf2b86027cb82926d0996586227ed3970f563be4a5d877305421dac7208f671bca32e421484fd1eea3e7cb0c8daf068a570a65cc2c704d60984b3d839f07ea04246b095de890b1eacb768e411db2597c2898b9b1292251c5c28b5f090a3be403e88032bbe0b1c2af826104d62b7c94d44858f561f3c3cb8bdf103e0fd422e8f9e89073b6406c901d09b20aec32c838b003e32e20b5c5131d0e36aa06cced9203a196406c870d2d8e001206cc2bb01b2007cae187ab1db21964242961922ba120cb768e250f560aec7208f672cbe422c4a48bc502d61aac4da8a4082d7597c28b87ab2d0e05aa241ced909060bb4758965ea2bb3b6432c8de3083a501a6a8c3bb1aa1) (ReplayFast.packedGroup 6 0x29ac32e8966934b29ac4a28a6b0cba2d54223ca6b0a4629ac22389a480f729acb6695fb01ae181403d4e4fac8225f49474b2d81362cb2223c44714d5392e51a8a8f0ca23ee4859407b868e0b4c6c7807a9bc3061489f4d8182b60022608c2d50c125c6c5e3d08306152e06432823f16a32b94aad4447888e1dfc06b86050a521974b6a8aa316a22e049548ee724ce0b6c6b24b518a5219745a844478a5219742238b5197ea28d2223c77f01ae181422394d29693205c41d46d394ee293450886b5236511a61cc841d08360012226c05f00b616ea06bc44d169211a451a80d712be22bc577851f14d64444551851f16a2296c1dd8a1f25521974195846f0da656225a8c8171ed92d265358b4925b6287a5a4c469146a2a5c54e80d712be243c8848a8f06cb2d141b28d8088d3035c4b0891f152e2a740268aef08d2476c547446994d626842918da5089a360206bcb5108d2147c5e380d7176629aa06bc0d71546296c54e8b49152e2a3c351804d2d66392c4984b5181ae2a8c54b8a9d08d228d48fe90dd14b5035e54b8a9d16922a3c234851f1012304451a80d71bc20bb45a8913514b65a3450f4c1188d2202428f8c111bc211a25a4c4690a3e393c4048b489c9f11a428f8a97153a2a8c7278a3523fa296c40b8b489c9f11a428f8da514d51e561ae8ea488d31134234879514d636065a289a310420d8cb174795952e2a742268aa30d4a2a140268a8f128229e416c8a1f0c8e183c4858ad515fd11a6535844d08d22d141b2c66906ca2082234ca97153a11345518a8515de2a3c4a08c6314f2156c275948520d231a2226d6710f290646405835907be11842348155089a06423caca97009a2d54b8a87949aef2e5c62982912b6d1e5654e8a1f0f2a33763b4896799ba04323caca5b14d6148c9a98bf5151e40e451a404d845a1ff4026908712ce0d3440b8d770f29259e11687fd009a24fc84386f315de259c51a8bf51aef14a453549678ffa1eacb62972f1dae4aa249fc22d0ffa01345518ca114d508b684386f3127e08b2166ce9b06a203dc6fa422d845a1bcc4b38d77059a411c7278a4e9aef1eac3798fa5279d0b36843804d059a35dc11689671b021bcc7ca8a971c9e294a7cac6f30f5626ac2918ed7069a0d1c4d28a51144601f48848f95122225847144f9594f229343ff8f849b032bbc50b8a1f00fa36045084ed79c4e49324c2c05f00b616d4b654967845a10ac3d58d7712ce20847c249679aee421c4b38425084e0014895933c92cf35dc37990870716007c3f587f11c62259c87e94f092cf3e7c3c38984845b35dc16690870de6259c1168a951c9e08b452c89ab0a464b6c194834725ba2874519970d151a44240d9968d122a0bb444c8ad105b6107cb8c90f703b253c41934e3f9d364c724b3c04d154601348438b5514b635dc96d8a1f0716281c19b82cd055a007c8238a9713560d1c828970d2d5644240d9968d122a0bb444c883705b65c644ce92c103b20e8c1fa89669c4f148c9a9846f021a066461c4d818d4a5e026bbcd7700fa2d5c84386f315de5be41168a5f149627dc52e8a690a2a05d42c9855f0e5135e63528e269aef01345354b97972e483c0f3835118a61dac18f826923710d961b292c496af01343798e4f14d526b63b5860721061de24a6c7f30f15235662d91fd1df50b360269087153a2354379822d00fa1ff4b458e4f059923560268a9d00fa29cc3fe8a7f15de1bcc843822d1536157c4a182bb14aa05d45fa85110b261ca62e88d7711fd0aee1ac9614845b1fccbb0878d062618fa026c04d045a2a6c00091510f9e514c4a1908715de2d54810959d208e05d42ca872905760fd43ec8971120a3b5a15dc729009a08b454d89430f9e514c0009151210e2d54810959d208e253482889ad148616540ba86f315de14542e8890111fe239446c82db0f9e514ca2480a10a7237c407582bb2c751ca602689430f9e514c1168a9b000245448438b5520425674823894d20a226b4521859502ea2a4437d89df15de15842ae8729162e1f6446d8c7f07ea0edcb488a190552267446a89050a2a427a394c7cf210e01341168a9b2b3a411c4a18515009a1ca49b88971120a25b4472890f0f9e421c1168a9b2b3a411c00091510aba15844a690510b2a250c5aa902102ea1754264804d2d16007c54886fb1286277c3e790870de638fc4278fa5091231fcb558c41133126b6afc8906929b421c5fa87298a463f02228d083282508b6116902108a20d645ab4451809a250c3e79087045a4084b4e90470a2a514c54889df20a21144480895f12da21146c0916f0abe290c53982db09d63484b1b44518f9e08b48109051069a26ac487804d15221f3c84386f30c7e3e940f396ab1882542450c422d8f9e08b4828908717ea1f3c116905108561eac843851f21f108b621587ab009a5a2c3e7908705ca08b428f82cd10422534a67878c845b10ac02690870f9e1eac3c5882107761bcc7d289ac809b421c116879106a60132116c04d0a5e3f02026c6f52b9e29f4843851f0f2235e437c86f513b6114454a87cf2926421cae78a7d2d3a408428f879106521ca4828822d29b6259441b96b5009a21e44ac88c115de0ab4600918b1f2a405c811944f0fa603cc2ff82db1aca14e48a84729a10e1bd4ae78a7d0a3e2fd2116d0870dea573c53e851f0f22)) (q (ReplayFast.packedGroup 6 0x4243768dd1244a4a3c957958a8ddb1824084876b0d2a1244957839e8903387c2408e4f0922124c95786ed0009393e69c8e4e9ca30afc0224e1d808a49ac5dd4dfd902619c43c54dd19a7259026c8d5fb1042339a6b8c4bb22192ff628e913096770d2484f4ae3821a4c1238dc18d2eb2136c745875d1d1a00cc552407b80f61c6c9f9918a8e371e74af48b850f3a0ec459d807b1ae21ed403684a300fa29d42b280031532418c4148a571fbe2e1459d87ab00f635c403e806d15321ad454582e506d64e1c3008a570d42065445d94e917fa088c07586990d3a1c6438d910d000a2b8c19692c9140535c603d919d032a30264028fe9082e1c74aed49919002264259dc19512ef1c24400911e89072004241489f8a4227f2241c703223d105e7f4841709050e0e2c98536832b01f403d8b850f3a0ec416887b52b7e3cc203dc07b032a2e1403680d9113e1ff445d86a112ee0e0c35a8a7b1c3a29ba4bbc7fd0ff6302438187eb07ea058ca7482230d3613044bb407b913e065417a8b8507621eac547807b00da405c35a8a9d0ce22cea0cac195113f0bd489a4195913e36d40ca4bc9ad7653fa44fc3b105ea065444f87fd1792157c7be4bc9970a35c244fcb850f56147c80b44f389e65cca0cac2f5170a5bbc03d807d0ffa37443318195070729fc70e8a72832b2e143ce83b105ea5bbc03d8dfd0f6a156c3fe87ab00fa03dc03684a30d420dac17283eb000622ec5e282d11c9a418c77d86012e6604349258bc906520d4c1788e5115c6021c4258471113e2b5c1c18223034208d4075837d008a0fd409c8195064d2f26086860101ee01f46c8972515ae2f24238831f033218b26c8c223034236441be4dd185ea5bbc03d8dfd0ffa01f45e28b850f3a0ec41b587911ba20ca4a67806d0f6a2cd472686a1035a40fc77d42c988ca0b24813805f00b651121d7c6052c310bd6168879d0eea239a001cbc5170a1e741d882d100ce01a48ce89e30006271c8c38ead07f60ebc350843713be233456391fd16be275c4ed923b0c02021c17882f5065606b488d89baa30f27acb2187fd1c3a274a1d7c003138e46744f1806900ce2f145c2879d07621eac16887cf1d5a0fec3508437119a2d7c1d789bb0ce248ec04382f106520cb48c389b70a4e4e5291dcbdf1ac2274c4e889ce875f269c19589d7075e2cd2001d19d13c62f1493b881524762cd40d68003137606cc4eb8b451395000e001867106c60b1429385232ce949de8ce89e3170a277c1d8836b21ba274c5ad806d1c9a273c35a89db09d6275c926c6012e6548ee1948f50a41f019c03585990a262f4c6d551d58d6a44428d9c65b23c1458e8b189caa33b1dcc8c5c79d1e7944feb9487b09ddb3bb489ac07d1eff5c5403d4f6d869e2632776c07d0ade3bb42bc807d016e15ec3744f3f8ade02da78ec0110009362e70f839e95db382450f46ed820e2bb2255c2d3275502de54e80b7095625245518a9d1786467455044ab954219147bf40b7951e02dc3508eec8903102ca3884912a8502de5508a850a262a1454e8aa115461bb453c8e2912be2ee45358963120a239454784ab1b162e6c781864b10ee151450f92f5016e01144ab83351e3a3b2a05bca7915421dcc54284b114d63cd49c6916d0ba22e6c78180b70c86120478ec525140d1bb654784ab1b162a8c5508a8509d63bb471686ed274e29ac2bb87b10a0a257c2928bb9140e35a484592f49ddb21dc53546ed9b1638b453585450dd912ae5478d8b0ab63c7427591190a0a29ac32988771c5a12ac65286ed0ed6180c13982671eda01dc1cf44ab80862a3c6c5855b1e3a13ac2828a6b0a4a194c88c8315095612c49128f3f21d63834776512b84b616d42a851119e062d765ae873c994b189ca6386ec862b296c18a8a6b22224e346528a8f08de2a3c5518aa1150a44d44a48b85240638a45248a79227e28d4895855b223213aca2d94c2a27f0cbc1dd864d158a156c3b284eb20c144d65cd832f06724bd2895ce290f6229e47169396994b2a74888938d14b62a8465293cca2230c5454e8a6b15461ad454786a110ed0c5618a8a6aa1fb3c5c9a4809b0a152e6604e8b90862b0c5441190fd151e3c5c23793490a16516c04e8b9117321f2287ec31510462a8454e864527964fd4488894f1eff4e347814315862a292452d8aa1150a28d4b008c211292251c5e28c97035a3dfc87e95331542296c5428c21128e3d6c3b9893ca1fb1dcc2758f5b127943de23985089eff2a5c18a958f1542525c54e8f7f224e2a3a7bfc6551efd427e0f38218862b0c5454b90879046264e83492a72d850c564118aa1062a051c54743158cf2296c54e860b062a28d41ea96350f8a1f1c25b804504e2264c8ea5069ab0a1f0a80bd2671e3a1ed45514fd1a81604cc0424fb9a96652bc1904f9f813e14227cac60915ad3db608684ff28d601dca6f47078e0e1a641188e64888f19a49d18359238207345be8447286a49dcb5095d2888f19a41ac91c308da4b9422380449aa316746a84ee789ba11b42454ea58c025894367899b0c4e31a67e8869c934b4ea403d4967a7520bb2223c0911361035e300866906ca1b3c5f4407b80f629ac4d1846f0a4619a4b73407b80f628d44d280d704222a8c50f8a8f0366111c5778ef919ca31a2223ca6b0cba3ca406bc0d70c0a111c9ac80d70c0a) (ReplayFast.packedGroup 6 0x2b1471489c72d3a274a618c06900ca0ccc3258c33188d303e29784810c0a18a492f869e93831204607852f0902181473a40038a5e000c80389d6800727044df810b13ce12042e681d903fe000c4e383bb1861000e08589e7090217340ec81ff1122000c4e182db1066253c3028409265a31a44f18d65069a20545ce885190a24842618c83311a60cacb1349c1986214bc4df8049008e00a40128027200e59a413283a3090201a403385cd03b234240ff883311a633544f589c1138e0cac21d4cd58902042c4f383a30b9a07640ff8891170a391c35091d898d30ccc1d64c3189021c043028b1b24be1a620ffc1b300d201940ff832b06660cc44e389e322c626da297c9bf090207c4024804700520094013852f2cd2074c0cc8c310b9a277a618c10b13ce1204302806900d61ad4323863b0de61cdc7778932901f1b1c1d7452f83e2266c29784810c0a3d4c31e452f8c4a38b43028c68840f192c5ac8c468217120408589d72c4a368c0d68207138e202c40787f913c6277c4f5864b0a5e26fc1998eaf16b32d64817452f87be4d247ee42078216275c30284810d9e10ac103852f26922712297d6252e7a1b3c313960d094e376ca91420783e2120408589d7040e278c3b98da30c0a1b3c3139625137e3a944cd853300fa1a6434e96430e02129c3068823138615cc70f905f1861081e10386050d9e189cb12899524c25a22103d6251d4a38bc0cc940b2499042e2408d4713c62d544e3810b06520cdc3c889b70a5e272a085c4811a8e278c5aa89c71cca277c323806900ce042c4ca8e4f1386274c02984392c4e0fec1d18cd52c85014e240860500d2019446888d3112635fc103805320193356034806b1d221a8439e8933112640bc0d68cd49d2326544e1806700d61f2c3e2855b0fe63dfc2ca83fb0ba6425ca95410b890239944ef86470c1618140f8810b112624cc718900c9a8f39944ef86470c1607c4034806b1df6271c7488fc31566253c4a98d7f106620dc39e900d02161a846a387c49f870cf419989b7137e5dac1ef8fee9d233bec4e38e91067a0ccc4db89bf1efb026ca004f3f89521a72748cefb138e1fe44f58e6513be191c240806900ca3a447574efb9cca277c323848100d2019419c8ab51d23253c6bf8833201a510c1034e65890207c410889e30c92399440789c706721204034806515663a2e4a78833040e07642e64e658c0a1c0436486990d2e1d5c3aa8ec1051612941638b6d1d212ed64a783ac89033a2c7328bb506520ce419e8333138e26dc4df940105a6373c2408bb09ccb2ed46138e651d16274c19c833d0666271c4db89bf05a6373c28989e713a6190c7818951120a2214aa385910ab6157c4e794bf283d39964f38bb50652009c014804700920094613966903e23a144f18339067a0ccc4e389b7137e399429589ca9ccb0b4c6e7818d0c0a399435a89df0cb22064a83936f1db648e4002899709025332732cc1513d61e5c321806900d63bec4b08d7f0e7a277c32c8e651db612044cb4efb85a61ecc746c3a31d612ed65da8e8b93c63a1632e89ca9c9f20249ce4d73901233625dacd73129e20cc5da4d73804e00a40238049004a309c1d69668976b009c01480470092009461396690c8607c403480650216081c81781d9035a35cc7278e6513be4e8c18583a31769399630287010c812ed6034806b176a271c1ef91d513cd393e9d1830b06120e8c4e5865913be2ed44e383571c77145c4db4bb5956a2ed4b134d73810e190c0328c2703e2042c0338dd118fa25445df80c51ae5374628b8d73813626da6a3c06707460f7c6a389c6984f194c4e54bb18c0a19049928322890307b4046430f9fa60aba07dc60501f60c3c24080f709d646f4bd192069647570c3228a9c8e0f0cd46d743958b5e2402123c1ad2b7103ee7bf8aa1072a292450f80fb153a192c3178a35274608c63028d6482fb46b439a40fb943e0c3c1ca8a491efe2a8430287010d3203ec51a899b0c5e190c3148f1a81f7181418787010d2e124434c8e8509024b9407d82c3203608c4a058005184e51a40ab8d7281f7181418787010d2e124434c84811cca4b949d18f7f09d64e94a60809d25e6091c28380fb13c2450c5d840fb808a4b9407d817d02711a2e300924e8c5f01ec1998949156512061878395090215bc2bd928f0aee18ba344c2d323c518be5248f7f15421dcc88986050e0220ec34c870720364b94666908325e517969d1928a89031eac7bf8f3e861f3dfc3d5830f1e7e15ec621430f9c5a2a3c1ca8a491efe2a841878481146a0ec47d89113143d1206275830f1c5a2a3c7bf8aa12b86310c350809d1f86141a187c4811efe1eac05b839505a60d0427593db0bca0c3c13883db06090c3e1a082d31c5a1bc4187804124324eec002910f1a2e26ba2f2c3411c5a4f6c2ab855316465e8c24883db04da179431744819efe2a847168a8f153a19143d580b7072a292451a83b100f63ec44a48a1f15663c0c19483350a22281c0c68a6b09d6340400e93db01564fbc92b8b22872b387c24083950ed21824344868b021259bc2ab4395872a08f4205871718ad0e562408dd128160e5471d9543092252ea1cacdd12816103499584930e2a267c34f8387072a2c2e9478b0a9ba308fc6e8840d21b52766b5289d89ba35a9499546ed86aa2162240c4810c12))) (q (q (ReplayFast.packedGroup 6 0xa40248025008e59ac034806b205e22444498bc3126632ac4f3821113be0134351873683a73a1419480270052011c0248025012e59a404881ad000659ac3c68791057614444e981d31122225c5e18905110a07cc65589e700021fcc4e7859513d507ce19481f10c8e277c4e595fb102a3864b2e41d3804e00a40238049004a025cb3481d30c8e07cc4ef81ff2bf626fa0e9c329012e02440d681f100d2019410181d90c7a181c0e995ef1679025e04b89ca857714bc40b89c6812f024415d810b13c617fc7848709012e27aa15dc6530bfe06b415d89e31c4e18f215dc9df0ca617fc325806900ca18f431c81d90de6080cb07900c840f01a4032902f04060ca419c81d9138e5e8c18f410b8ca63e1476b873f10ed025e04b85110a3a14944e989b70b323e0c19e8bcf1b5d025e43b86e90bfe56444f3935309d604344e781c5033226fc58f83330de61ebc90789b70b0a274a048c027005201240128047000659ac04889bf012e278c08589e70576081c4eb42bb866606cc32488f117b240ba103c027005201240128047000659ac04b89e3012226fc199810b13ce081c4ef864f0575081e034806b0c961a944e0410b812226fc04b89e30666009c0148049004a011c001966b0216190c2ec89df184e081a085c10b13be1766199802700520124012804721c259a40d98649205e111e486889082170ccc01380290092009402380032cd6192c08582078092011c0148025004e59a47e68bd92211042e2ff8206812f025c4f3810b13a6202444189ca8217025c4f3821113be000c00089cf012226fc013802900920094023966b021624cc4978939121e2d7c482910913ae1944775859313d63e0c288894c812f0244742800315de26fc013802900920094023966b012e02fc4e3806900d60aecb34844713be013439c90372211111e4a289ca857741dc61c40bf87760cac8d79626812f01240238029004a1a8499385ff20a90246001809113c6025c184830b06520d641d189c72c4e234c6bf82ba812f02444f18097136e02fc288844706b23a143c84447800657ec4ef810b127620dc4e3833719ae589a05fc09113c6000c05f82bb821657ec4ef410b804e00a40248025008e59ac391804d021502fe04b89b7010e02444f18027005201240128047000659ac0328067126624c44378b85018a02fc194833701420c144e38b7707460f7c22189e7207632ccb34410b80d201ac39c900d0d421a8c321904d13ad025e04889e306be26a44e54091804e00a40238049004a025cb3486490006111c4f38091021659ac8e382bb12a20e8c5df8305010e01940338329018a0d144db4097888e279c04880870216009c0148049004a011c001966b00ca019c2ff85d923820ca45cd820712a2277c5df8af9018a025c4db45d980d201ac321864f13be1a9488844818c9231f2223c4810122021c085802700520124012804700ca019c2239669238e25444a98bbf106e03144db8c3d07460f7cb1389c689030ca419c830507be271a223c5ff010e01940338b9b12a22efc06289b7012e2e4461386288123042c22389b7067a02444f385d90616271c1d183e507ce589c4688bb9075a1e044eb8643139617fca654091888e26dc19e810b00062e6c4a48b85004e00a40248025008e59ac3cc830b074639a472686a101220362223c10b088e271c19c8b9b12a620dc8549626888f0d5c18442bb9e423c0a085c10b06523744184410b9ba21ddc08586430c92275c84083452381042e001810b13ce0c2c1d183df138e589cb9388d08217009c0148049004a011cb358799156625245c2830b074632cc3d98e4d13ae1a84048cff913bd014e06c860e8007042c4f381f10902000c02980910576278c302844711d23c0c4a78d7f0c0a3ca431c8c0f13bd23a64e5851113c64e8c6e88517136e0d5c85d92e50b025432223c9d30a26274c7818951120a551c2af91f3139d0aee034806b06b20aecafd8b7d0f22277c34589031afe1cf435a89d7088e272a345c51113a627ac2cc88848123014c00184810122278c5be8b5c8123014c24080030c0a192c32489df13ae272c36393a32c923fe434592e5008a071404891e280a7120430289c700a6278c19c88e913ae081c4ef86c72206272a5accb591565081e034806b0c96081c62381ad129e18a46bf8df891d3014c4f189c70216279c034806b19ee19244a78d7f186223a44ef4c3180d2271c02989e30672019432484811d1633da029c9c70216000c4f3860500d201240238029004a01ac013805313a657ec4ef8b5d186259a435a873d12622e148f789411386273c16a8d649863014c0018481139657ec06b4b5d80061204afd89df0c8e275c4e580d79dae1c4c06b40538006271c24095e313be14bc029864713ae272c2948da48a5f0ca419b87910a5a26da029c0032bc6277c4e3810b13ce181402996272a560e8c1d583f51386383c43240038216279c0348049008e00a4012806b004e000c4ef852f2cd21ad4323873d137e000c4ef80270052011c02480250a5e59a40d986470902181403480651266224c73b820293832d74623452f8006277c4df84810c0a270429789e30666192c6238c31129e07646bf863b181f1bcc806452f8006277c297810b13ce26fc240860500d201ac60786290de61c4c3508e2d24ce273c39c8931170a) (ReplayFast.packedGroup 6 0x20a6001882893b7000c63f4845800621124ebc6f30fb5274e7dd8a4e939f13142dd49c7833e066c4e349cbad9e29824e3cf3f1f29235e19188d7063d270e59e8e8119fa235a4e0c15d2dbd26fe9dc831e812b198430280948a5314a4674497fa74625fa4ddcec50f6926e63bb8c7d124228642408a88936f1ddc5cd83ad271d26a606c87b092ab3bdc6f3895492ff0234183494d831a5e7a49cd0190bf501560498055027124be2ff93a32c925914973490395ca08fcad848f18f36571a474d3a30405220e3018f9e8d17196461f828f1719176616981e706864c5c31e9785060d14a676287a914ed0e567a58a2885eb08fc08142cb80ba11a2148ca73042229d2035d6b91b51019e0218d08804b2b9c001c5d90f9e000c4dd802513c6197c44189e70f2e1dd403389bf16ca57d44ef806b13a61a2c1ca88fd16be33ac3ea965913b501ae01289e3000626ec03389bf0cbe2d9429489ca80cf000c4dd802513c6197c1a8937103ce00dc033852d102e14a4409802119da0a441654067804a278c00189bb26e214442ec888313ce1e5c3e789d30d16019c47f83f505ea5a444e1406780ce01ac1ca8bd317bd220e01289e30422220c00189bb0cbe473c00189bb004a278c32f804f135600846bb429185222e5a44cc0a12dfd220e00189bb004a0d444f1471b8cbe0b322ecc02513c6000c4dd865f059a27aa2d7c7730de61d0455285fd0b22144474387d4890b181c7cf44478b022d320e1c52103850aee9a4850b08e2405441a41d38fee304ca1a419d92ae4d4a061c6450d4641d2048c801090a370c387919280d3255c8384065a8b6142a023c1cb198d00a61cd802781fa0112012c1d300d2019c01289bf004e271c0238b9b12a2254c5df88372c4e10e41d283f513860b6c048800313760194033831f064e0d3c01440918006079c4dd4049863e3db41934047804e271c0e980031376145c4db834f008e1da408681df1a4a0fd4a9588d117723af455940478a22011c01389c7004a26fc0e9806900ce01244a988372c4e10e404883a3074a0fd44f389c30b061f2c16d83990736099c5954049800626ec28b89b7139600741a78047004a074c559864303ce4d94629897f0439011e4e98513072a074c86c402981420672013c0f7000626ec1a48df5082a27ac1fa81d30ee6000c4dd81e7004e277c38d8eaf129e251c6bf8b5f201a45fc3798e8313b5009e1a495f0804b000c4dd8025004e111c4e34027804a074c01382d312a620dc7469626804f0aec0e98b9a804b0b4c00189bb068600944eb81cb139619b48e04025939626dc15d800313760d0c02480470052009401381e7263a4c5c330863d02be1814bc29363018659ac0d692951de2277a1cac5930b32590a0f1c3430cda52da061c2bb03a6000c4dd806500ce001498781e307ea5e8c5b489c7014254ac8bc80c2857738ec16980031376144c4e9820380e20aea0e9c20313a6144c0e989c7065e26fc19d89b7000626ec1ca89df03ce4c5c32d962b29e514be3cf87d8872b0e540e989c7065e26fc10189d30652000c4dd806700d616642ea890311fa220c5af864503ee272c4eb89db0c0214ba1cac1d3138e0cbc4df820313a61dcc00189bb00ce01acb2185930baa2404472916d01424c5a0e9c1d3072a279a0e9c5af13be080c4e9871b0a26074c78196431106253a1cac20313a616bc4ef85d90e36144c033806b072a1752441cd7f110640322d7c5af137e0cd44db800313760b1419489cb0fdf00748aa45d98b22347c2cc89ea83a7157c0e98f028b5f000c4dd82c5065216bc0f3933f0cb6314c94a80208b5f000c4dd8447a8c2272a101c20300d201ac22389b7066a0cec4df89c70bb21fbc4ef871b0e7616bc49947ef800626ec3f788978e164cfa442c79710320b144a48947170a2d7c3eb83f5180656b4230818507461c1472380d90cce2f9a3f7c0030fde26ea2ecc00313761bcc2ec89df0fdf232c4e545d9800626ec16986f30bb2220c4f545d9900a105463087ee888f080c19480031376111c4df832f138e06342ec89df0e363c0c4a78d7f201a1bcc44189eb100a105493487ee91071bcc00189bb0dea276c39bc60522e11c6e00189bb0c8a47fc4eb45d98652111c4df832f138e000c4dd82c510322e84bd1865b0e35111e00189bb088e272c330801d24120232297c66d2e0d01c603881bd0219111e00189bb139617740de852b003a3d9a15dc09b00e2071c9824203800626ec10189c706760cbc4db89bf05a6374403881bd038e2b8a101c5110652000c4dd8517136e272c00e818d1a0203a404c937b03be080c103cec70089080e15f949483ff0b6c94e41f385a60f7c9d541d392a22414aa340bf85a626e204bcedb0a4e4fc44058bca81230eecb13400381ee009c01480470092009404b9669017e278c3248091035a000c4df8333088e3f32001c00313ce025c05f89e3012206b40138029008e012401296690c922d6419c833d138e3df44db4003804e00a40238049004a025cb3480bf13c619243b98091035a000cb35806900ca32ac485891516be2264817820306520ce40ec89c7063e081c1fa841513d645fc4ef9295139502fe00180270052011c0248025012e59a404881ad2cd6074c0f9864713be272c10889e7264e3e1410889e700062bbc40a95fb138e02fc4df41f3804e)) (q (ReplayFast.packedGroup 6 0x3f5c508866b14de2cd451381b30f8229dc7bf800d14e6426435a95e4801b2144957809714da268440b844f001a297240bc6cb102e3022428cfa110a21c044d04fa1934241744284de1a78a136c2708de100093cfe02182c3046e3e54a064c098cae1c043ab4851966a289c3e08a77012e29b43378fd7142219ac5378a731802293440b834d173a1024428932c97671ad415691b0966b0d1c3358fd7012e29b44d096c7149a0b5453787c114ee19bc508851f0f1e1e44409864314e61ad415686051ece2cd4183972d0596442a59ac3a307a65d2c70049a1812e29b44d08a27166a5b1c5264b359342289c3358a6f14e2025c5368f7f1fae2844af18f2514e52686538809714da26843bfc77f14e526863358a6f1efe3f5c5088815a212242c56a92d88f83025c5368f7f1fae1ddc148964d166a293420487c08cdf3dfc57792672c9a3ce204bcf7f012e499c79c8aef1fae19ac5a240978b7a3dfc7eb809705da20549d440978cde025c539894514b919be3bb8097052229dc3358a6f1fae28445268815144e06cc1dd866f14e2577c6728cb28cdf29343bb8097052229dc40a8a2707763dfc53985bd05b62974337835313f23ef41fa87010c0a3a84b5f4097812e1c8c2de95cb14b9025e04b880b1f0a297204bcf7f0cd63f5c2de8a4d012e268459a8b4585b6265430291d92d7e1b5c0f6823f21592cd63918fd7142219ac5378a71009a3d0204bcfd714220cdc19589f9144e149c7c58f3f012d26867bf847505da3f5c5088a4d055a19ac53788152dd6289a40ac347135629723f4c77718110d9e1b392c48f2b1bcc3f4466b968a19ac526880b102a1ffc40b836514b919ae3bb8b35144e297433489a10cd6007c6db8ff28cd72cd45138bb314b901be0e587950cd6008406d93a300dd2cd659a8aef168a3f347bf87f30a5219443008063021a5ce411f925f1d161c4cb904b35966a11bc52e4b35968a3f347bf87fb14e61ff453687f314ee19447d08c392df21a840d689f9158a0cb40ba895f12ca22bc41b8b352c724cdc176966714213f367e6851f0ca2337432885ff24b229727e6cfcd0f9e10ac5a2882102162972331c5ff0cc63374b994fdf933647da335c66b226d3f5e96d8a5c9f9b47fc7e64fd18bfe2ae27e6ca5d2e1a567c00f4d9f94da1dfe3bf8a5c97af1fb45eb8d0489e713cc7eb4d239b3e2f2418d4b45968a2972604d69f14e927b652683a5142227b464946e580be016c2da42c98ff21f143e38c091a462e443728131082a5dbc1a482c89a471fe47e88fcd0f8e1f1425b86eb04da40643fc8c091fa25b7c6914fd197ae576c3f64fcd8ff2367c18d840f2bb63ede2608fb69f872db47ee4fbb8e3e04127bccf7908e24a2a7cfcd67200255ba59fcb6d2e99084e4fc859313f50646108834703e6202c0c88213167d3e0e0cc88d69edb202c7ab48d785ba235a569c7fb15a6588c25e93209ecf0b5411f96be9ea7149c1af8b2c9e9729742c98a5e9e7f4e8ca8a4bef90163d5c5f74f33821a142a4eac9d502193c86300978297df06445f7826d1bb53bee0de94409daf0b4c758430d86b60c32766c41f2dca2c1a75ed0830a0d3a463028e8a965b026c7488b2c9d4b026c67f83451d234c0c0864e8da762363c0864e8b8e2a1a7a742ccdd26b139de1ef916099db17fc67696b72b6d39d6a4185d49cdf14342848ddb2bb20432732c09b06b6149400e955f251a0392727c58b0dbe11aca924e4b8eda01c2664ca810b2216546648a7497d3026c1ad81cb19851396b30961b2bae139242fc26d25dd035e9a984eb14ee3b5c379876d0bfe2fa454d8a330c163fc43898e4b01ae04cc0938f2b2d3a0e7c4b98a5928a2217c5234e3d8cce38ee1a194b69c5f566c9d64e278e122132682c4251a0938660ef95729bf317fc3164af18ed22bc40864ded85c618b26e8c66521192d3e5a787c50b162db26e1d545146937061d3843a9b4b05b45ac4da38a4a14326bbc777142a24847994d598eda0cec19c89fd00e228526a3c6090d3934ae285945b2ef618b2597d3a3165d33f625a8625275933a651391dd1475335e512806d1471309e0268c2699ab180c04649bd92ae26f2619c2db18660012376c1bd0dd9331e28b89fc98ff474caab4c3f824615aa619c41d2c7530c6083907907363f441f9425b9c3e08c42758e1f00ba5bf40b18d5904b6125c02081070742501c0d08e6709d6041c9b6850b02c2058c61882fd064930c6275810726da1414285816102c602cc06e8324984f4df45494c13953e32cc54546b3847e559a358c6b30d62276a607ca812722164c03e8a7498074dd44984955920225525f3c3b929d905f62c58ddb16da1b943e24003800605f2361c0030d852f4e0019376962f000c58b4bcf80065e5a202c00308092e5e0018e6e954f000c5534b7d800634aa5b4c0031b811bfe00186fe853f000c14f4b5d800638f20dbc003036d21a600188688d8b000c3624b598006429a595c0032a410f1600183c495f3000ca964ae78006546a12bc00304ad2b8e00192ea8ee3000c3b84ac380064a5a462c0031189045e0018116954b000c76649eb8006404a43dc00310f515ae001856a93cf000c6f649e3800641924efc0031585214e0018852909f000c427482d800620b242bc00310ad212600188489097000c4254031800600c2423c003108d) (q (ReplayFast.packedGroup 6 0x53cc19142e78eee3ae40fd8aa908d6011404c85130a22284c09881e10583043428341fb8a26284c0fd94291f9214445548777026201a453d8eb90b4e3adc3b9848714fa036424482c114fe19147ec912705d20b9c6cb42c1803a0b048f544898cc2284a243caa90cc2121c3bb8eb915520074288864d107e35c4244464d8a222aa43bb8eb9003a1b4c086864d0fd11b4e2888aa90eee3ae400e81310da61fa404f87c08fd300fca378c432cb51f0628881310a0d1ede9c68f350c8a350a369d7790c9b182411a8e8a890f144455487771d7204c402186612cc613ac0348487092e44aa243c01d090e3cbc73f855083f714445548777026201a475c801d0c9a13ac330954f03f6027c3698e7f22563cbc2a846d380fa00fc0218acf20361f0c77495628c9b1ddc289864d149e1444554813100d229ec75c87b70da629f23dbc03f0086492456782651f2a1dfe08697788da71ddc2d38eb7065e144c5368fe10da625b43bf87ada24e29fa3bfc7770086144c3b986e119521f2c9c68f352556368451e46d380861dcc5dc8855156a552453f92ab0dc21f2a326c77702623ae455482bf07c21f2c13886611f4504c63bb8eb9069e1ddc75c8aa9003a1444098864d008a11ac2578661091519363268aa90eee3ae415f87ee8cdf19cca5c464d8eee3ae4554801d0a2204c489685030cc2121a098c099026239e22d3c5130eee3ae455485110b4e284c00e835b28c2193473245a78eee3ae404d851115524e8c28981f11fc63ac42ee85a7165a26bc1d181ad09d629ec53686491fc219bc286855b006627544e394292cbe29f49fd87b68cdf144c3bb8aa91d7207c42d384eb14da3f842888fe3165a29ec3248769013617744f081ad27463ac41d1846b202a50a46cb86a115ae597a335c01d06b6193685a8f748b97388455945a78a22356c7f18b2d2746026c85d85dd135e142409b81c108d60112227c0ab1579097600e834f089e011410e81df29e6097210ec21d04d2087a227c46b09a2122a1f5c34f1cf10d7e1de854f1cd10b8e32c87090d164c82148d1a924cd025e1488a7706be29c404b8a730cd629bc7eb8a1105c62934006893f2072289c3f98f8b1d190d7e04b8a731fae0b8c00687fd14da0a4453b87f30cd64f2c4c98a2705da27b486242e3801a0b8c1488f7b14ed0b8e7eb8a110cd629bc0068097052229dc1718a2703661ff43f482ed0fe629cc5389109122a2dbc7b689f9066236c41d187c50f8e0d342dc42e38ffa2fbc9ee429185c6003414887ff012e29cc7eb8a110cd629bc7ab89f906be289c1988eb505da1c4cbad435fa07a1ffc1ac83eb063610647db8dca8523003417180970ffa1eac5398a6d1fae28443358a4d055a113c294835f13f20a44b1c899d1fea289c1d183f505aa0e6470789e1178d0a4604b8a73052219ac53786b50b4d0d7e1af88d105223f5c5088a4d012e29cc3358a6f0d6a00343fe835f1266369c53682ad14ba19342e5844f0f5a10ec19489aa86bf1eac2278529012e29cc3358a6f0d6a0a447eb8a11121e3bbc3088a27035a0b541af8aac8c9b293404b8a730cd629bc35a895f0c9a5b34513452d8c12240a227cfd7142219ac5378a4d012e29cc6008a27001a0b8c3d587fd089e4fc404d835f0a4e3b6c96293a308fe42f418489af0a1a27840cf8b32889f3f5c508866b14de025c5398c01144e0ab400682e30d6a1ff41488a6d0eee27e422786f31b6e19bc1d582ed0a5a2454488883712c23fd43d883f50ab61fc45988b948cdf39c43d9452d85aa0e8c30881ad060a0c2c608809d21062e046c08e0e889f0ab498d8cf51c020bb449d83a305aa20dc7fa83f507360e647078077046e2602171c09714e619ac53786b505223f5c5088a71009a0b8c513844f149a4c6c67a82ed12620b541a395e6889f00341718a271b6a36621f5c7ff0ffa2deca4789c12eb50b8e04b804d14e22bbc539866b14de00343fe87ab05223f5c50882e522121b4c48589110ffe297456a89611bee437c72689a90446103c1d191f10a463d5c2ad839d0eda560a148c66b1fae42645398097801a4b4c52e400d801a29cc04b8d9e801b00343ba8f7e801b1c8c04b8a6d001a5b1c148400d801a3dfc7eb977485230fac4fc8291001a0bb404b8a6d0cde3dfc7eb8a110cd629bc5268475066e3a4c5388d7305c50fae391800d1efe3f5c22c977485c729dc1d58bb28523025c53682e32d8e0a42152c6f905490a461488a77012e29b41718a2707d629cc8f48a5c87d700341768fd7142219ac53790990d6a4094a45429185c60e8c00682ed012e29b47eb8a110cd629bc3bb829107be10f45138a710366442448a8b6f1b620ca41988b670a5a27e2171c3a3001a3f5c335877f07d60b8c2278e8104de322a3bfc00d1efe11d452682ed012e29b47eb8a110cd629bc3bb87ab052208444049735055a27e419b843311a2234c4578d7f134e289c9ce8a71127e594a171c00d2e2e29341d182ed012e29b47eb866b07d64f8c1698347089e2784171826f135e322c59e849507261dfc40989c28eff19ac5378a771fae284453986f121321ad434d804d2635113e1a38a4d1efe29dc0068475012e29b43378fd7142219ac5378cc32bc629cc5d98337013627e2006c7c114ee00345268fd7142219ac537809714da19bc59a8a2718021dfa006c8510746) (ReplayFast.packedGroup 6 0x1eac03793cf0f6e0bb40b882d5195901be32f8b65226e30e423e806e89ff18ac0bb8f352c261df43fd804d012e1e6c4e987ab27fa0e543528ae911a90d9e5ac843a82ef13fc03e8f7f06ce0bb431587ab104257ec1ca877502ed13fe03e862b0f562084338911303ce18f42ff82d886cf18ac3d5807d10420d9c12d870c86cf18ac3d5807d1042195c31587ab00fa2084418836709d61644b7c801f09fe1e1c41f93810c6204248eb483f80fa51747bf44ffadf213aca04879109fe069446b44ff85b613ac2c88109163a535c27f9079010a0c7431f436789d6502412d85910ce20d441b392db21ea008441f898d190a21060d28108907f13ac2ac94d709763c42418c5912e164b8a315c62b0da63eca40bc9671efd1fbe379884c8fd31b4c50947c18abe297a3dbc3ab02e11df653e86d38b32164c7bf807d012d18ae582862b0b323dfa315cb0500fa164c04b45a7aed2283a2a3c33513ed12264fc8a3b066a220222bcf5b1e722922092c09902490a669c893990c8a0a62179cf7b087a4b0c30086cf2c4a189c2388b6d2ac62b5c7ee82631bb503563de8583026609cc0229425096217cc0ab84b50a0a043406a9319105e02ca06ac133008a035476341c3823e02b42c1877705e6070ca53809924922f045318a61224e2992179c0ad0b061f2a173c3fb05a234c2103ca8f152e449c54e41c3823e02b457085830a221dcc35081c310222034173912524c614143b4810d05e637bcbaf84570136081c5478a9d146a2ad49cf8949143e239c00e96011a06077c1a79708840f115cbaf80ad0a221ddc1038a891062408c6a186431242078400e8e9909161374022420788ae026cbaf80ad0a221ddc2448c23003a077c1a797092922081a244c773156a25244a3891b16be12242ce915123b629c2244c7d903da0fd40654457aebe145c663952913f2281ca4986450b3a350a179c517015a2b843b98acf0132049c663952913ea27e4503955b156a167490089f285cf02b40e1880d0d42047c1738acf0132331caca952885cf13ec05681c3101a047c098809f0c0e4d620e1cfa9015904c66639529224e145c4ff411f815a151c2c185110ee61ddc08f813302625c44282930d294e0f841eb81c30c8646d4559894716be29745258a6b2e9e28e2098cb910a221da40868f1709f602cc313864304f63f54512411f815a160c288811f0f96145c5c88099295601a44f7411f815a160c2888777023e04c4b888505294e070c30f87ca826302b42c18fdd0a8e1da427584fb0c5a18ac4bc872b0a2e1a845c88643013227e44fa8a0713fe54a437a91a4823f02b42a385830ee61ddc08f876d021a3c5c3e5872b0a2e066c5c88099024e27c4503839f0c1a27ca08fc5830a225c4428294a70c46070a056c5110eee2aa475c8513023e29ec23780ad026239ba13dce6f010e1da427c862d0f9606b41d18205979a2aca098c099172221da056c7771552144c08f8a7b08de02b453f80e503e24d3c2d38eb706663ae428894290c5e2acc51e8949170a2f14098820509f24d4a102c099010e11bc838809f0ed213ac10286a10c5a06b44cd82f70746340a102cfc9158a1ecc52783a30696102471a81fe82632acc4a48b851f921434284855b0ed213ac086913f16961a8453e89c70c59047e28980ad01ca07c42d387771d6e0ccc08f81b3269e185208fd48714fd02b607287770b4e3adc2898eb91552144409882e7015a50a413d8fc9023e1ba46218a7b040a29f208fcfc900661a842ad8773013204ac08f8dad1479047e0f88e1f05e6047c53d42f388de199428487690c56266c1cf427b82620b9c056855b155214443b2827b08de1ba4765810d03da2d02173c7770b4e3adc07283330a263ae45548511046a29ec32481b31c4226da13dc0e50eee169c75b851314f606cc324872306663ae40589429171244fc4db83c307820eec35f894f109620a441988a9107a09ea087c58b1bb615e4955810f2b4108d623791030ed2220a102c7732051047e39180b10c9206cc87f81b30c920ccc17982ef023e0f041dd808b10c2229c420884900361afc1028bd90c2105ee2c58ddb0af208d47ca41318eee3ae4098817b013d07ee0d985ca82f71ddc2d380e503e2144c75c8aa90ee603dc30381ed01964a543be93c7293904c607287770b4e3adc2898aa90a2214342378a7b03661924199861512222ed2072c5130a222aa43bb8eb9142604c4072817b08d607ec022806914f629f404c81250b4e3adc527832f04361eb210fcfe111cd086e1a7818781ee57c20bdc51315521ddc5098eb9091220fa092c361290103963bb80e5285207ec28985111552284c098806914f6169c75c86610c0a04942358045013256342838a6d021a3f8404a81e102f6173431d8e7914fe1bcc38983290f6d04963028661003a1434282848b013204340229249159e07842528d390f8658341f48457043503960fd85130a222aa43bb8a13026201a453d8eb9003a169c75b80e50a1a0264022812503c2198424584c909be12c42528a7f1a721ad43228a3d069e01ec10f89312021049604f850c81cb07ec289851115521ddc509813100d229ec2d38eb71d7211ac022809905ce1b4c00e8125069e0392092cfc907d6059c0c380cd024a293c837832f2f1a29fc51e8f5500f60a845ed46d381320b02326c34f090f))))) (q (q (q (ReplayFast.packedGroup 6 0x271c61b4b058c0a348a574c7a92212242c56a91da95871e8429b49018f2e24044af896d1bce173c3d887b521ae12845614ad385a62bf211ac52504692ac623890fc955b466c615497f838a25fa4f6c3971629271e95392a48843108c21080050e1e1b2458a84c10d360e1c3e249c38e120c5a4e0d501245d26de508807d143d268e8ff8a10934310cc0a0843a85231eac9338efd10021c0c1484981931a0e7208ec3bf023925ee35d90a292cf252403d8771144d222e66a9362908f42c446841db83b6222c42349458b263b4a49dc857115124ce271851d101a160c2fe8f77183a55440c580451dfe393a265c4e30a3a512c9918e590bf60b0c0c284ca925308dc56b41c98cca11bc28e84e31212122c0e4801e92272e4404c8e6e92131994237851d09c649ac034970283d709740f5800492074aac7ee97952c4923564a88905128e2d7cbc448b58682138426d97a32b59229e4bd8dd8913b0b14a9c488389c6203429585fd02ce06245e0875b0f920a84852458f9032199c162968123c104aeab085070a1212cc2c7812b161911de2b38476818b031434d4877847e383c74e8f948ef3181c046877890e3480c525486b8d3248ac3ad40e7830602ac073486184563dfa428c94313de55e44fe48439c1e08fc41fcd81073d1fee3fd8b8c90133d8c4ac4807809a35344d447e981ea21d44ef477d8c3a174a023c0471af611b497246b39b42293a1dad75b0ffe0d3491e81ff173a131484d4363876a21ea0cbcd63010104b60968196801b02241b186b3001a1fa45128809273a1ff45318f7f19ce283c7928f5d14c10036359877d01120bb440387fd000200341738f7e900f1ff47bf82ed042253f490f47e981120d8c1088a648fbf16743ef477d8ffa02244048e332c9a1acc1b18f7f042201345328a6314c23d045078351006d1ace1b190dd14950d8e6508088859b040c1cd4231a28e3bdc4ef40d783be1aca062c493000902261b187e9140a035c54682cd1546195c7298a8310a2287400f883f14d2148c4a2863113562964bb98329068e28cca26939b100e145452382db04620314043877d0a0e02242ad8fe712251df63b484eb021a00340f693c70c7637c4379973a81131fa4428801f01ae2a3450e883f14d20d8c32b8523128a0b345518a051ca62a0c3188a592ee626ac1948347146651349cd8807148e0b6c11880c5010e022428a87750a0e156c30b85d10d4223f448491d916be20dc54a8de50faa153c35681fd95c6276a062c7230a2a1df44038a4705b6031406081fd0142210c87988fd16be2f7c1fa8df1064e07bc7948ede908714543be80c1014621844b6897112e622bc482883705ee210c7fa83b907fa32ba430c7751dee18742ea8901115e0bdc42183b900491df63ba886b10de2d7c480877c90a30d8c3f480d72bea2f8a41fc2cd15460d8cafd8a3301ae2a343f48a051ca62a0c32b96c914b2201c52382db04625dcc391939b0eea145441f890b12262d7c482877d9dee39543be423195de08c4932483f81ae2a341b181f12bf651623bec5d521e61876427951e86c71df487180d706c61fa4746861c86c721c43be41d586c6197c92281d48efb0b347ce88210ef920c6266803111bd187606b82cd154608ac30e82db23b21814b36964b2d7e359411f8d028fd3410cb7c47958de619a65af8f2a81af035c53443658de65cec192410b9bd258ccb4e40d78bfe19a416689ab06a24b741a38a1d0a46042c23783650a8a30e4773926b1336329406b850c859b410c53482cd0a462fd2166c2cd0c0a1c4c80f42cd94d226ac3be87ff0ff6410c16692dd2e1a18723becf8514d1191e20f8ea08c3b0134b2a451b8ffa1c2449486e515a511f628d846286b30d64504931b14450d6603d89310b4d0c2637287f085af0b5c902421380de084c1ac8f51042601bc3be8f351efe11f49d1861d06b219448e194052a16420c1ac8bf7061200cc31291188c3b0d643b5945b17ee4d8c1ed861d2db111f623e86468efb084c037807d1b32148c7a542138b22084c79a892900de084c79a87ff072a1644a4782ed076211f43be8aef0ce21e543528ae91c99084e23e806f00fa3dfc109836305b2268ca2e421380fa3dfc275847d00de269417695312706084c4a2945c8c8f084c9c1462ba9e62ac223ec06f0b2240f479a8f7f09d649343e78f3509d618143b793a308fa22d43d590b7045511f63e78f3509d6228a109c6710f9e3cd4037877d05b21fa410982ed09d611f440a839488fb0d644d694c284271dd433887cf1e6a0b643be804d00de20ec1b9835922fe0fd47408b9502ef07b4af7406f82ee3cd423e806f0e263e920b8c89d13bd01be03787e902ee025c3cd862b1e6a1fec33889d31ee630041ca85910c8e1bcc3f883f502e22ecc19b821315a211623dbc47f0a1905c60bb8f3502e2274a323c177012e01bc3f4879b0c563cd43fd867113a630041ca8647055a05c4789447d8c5605dc79a87fb0ce201bc3f480970f36274c026877d0d4a11f47b984ff89fe37ca338d74514fd13fea70893088fb1b4c52f838b00de58ba1aec129242105c61d183ab13620bb420f8b07248e2e52037c4ff0c5605dc79a96130efa1fec02689d30f5601bc0de81c703964f3c3db82ed02e20b541d1898100ee59da037c4ff06ba18ac0bb8f352c261df43fd804d13a6) (ReplayFast.packedGroup 6 0x1fa41068247012e29d4508833d067224be508809714ea29bc32482d3149a27e453687ab0ee652fc04d93a52e0a504c51d852925ca066424e80bf14f23cd40568f031292251c5dc8b8516be379ca9e916f1dee00923f4c09714ea091c508833d13f2083419487e89137284404b889b14e9245e9aa94d514b9091e52e8329048e53545394247812e29d4106873713f2078c5378a6d0a32091c39193551e061ad44a48bc3170a1ecc1d18859970651b239bd4610cd714943358e64848f08343d5809714ea3b143cc92670e6e02b4123473794e659cc16a8329012e29d419d89f9083e326cb1042478f56499c762820d012e29d43918247149a209419d89f9193648f2123cec5041a0ca404b8a751c1a21641238a6e841b025c53a8a27065e0ccc19a8a1113f208345268a5d089f19840f5c525024a113c0f5801d04ba596a0f5c5250ce607aa227c181089d083604b8a75066a27e41998a11065e2934194820d17b606344b589170e6e11344029268922f079c52e8521031a007433081251c2208740224737812e29d43b98591264629e43ea87d90de60fd45d0873722a1083603d820d1475226e321864b14e624bc52e47e9965a149452e47a78cca297238bc09714ea19144a789611e0633dc8f78a1114762f6409e466da6462092244c09714ea146465f89f888eb19b4300891687d70d3c703429b85b60a5c14d918d07320d74193437b8de60b6c2c88e9504f25d7a153c35d073109e626281e70e2e4c2419341438fee46a491b87ec823318a43298a5c81eb03d404b8a7505a232045db40f586d610ac07a847514f22edc4a4807b14ee0fdc1fc83f5012e29d45e28c97065e0b441d282f112a620dc4a889050286179c75f8a6d023232748e88591027a093e84294ac827b025c0568a748233025c53a8bb712922f1403d8a7706d610ac2f38c97035a297408c8c930ca6589208ccbb7129201ec53b836b085603d423a8a790bce3afc536817513f2059c04b8a75065e0b441d28bc505e2021c4a388c70ee60d3c1f58e390a220284244850e81eb025c53a8bb712922f1464b81ad00f629dc19782d1074a0bc44a9883711762f0c0a1836b086a10cc7a48a1104f20a9c3d385e701ea29bc32a962481eb04641d282d1012e29d4322889b049e0dec09e80f510e61fa244dc09714ea191444d87e996fa183a13cc3a5012e29d41978bb712a620dc21a82d112922f141788119086622ec1be937f027a09e43f44bb78286025c53a832f0b8f2ad42e2414386d629cc377809714ea1dcc2e38a7906d6115c215847513c634b41d2832f1b42052421a8b9b02863ec42e2ca6f0507151452e4149874a0b4446888cf115e22ec178837d26fe0a0c0a481150fd1050e04b8a750ee6171c53c836b085611d422b89e31a5a29cc1d2832f028617145db88cf08662f3c13f887d114a0ac428b802b02f12ede1d282d1178a22ec178837d26fe02ec1418b5c93c70e94168832f12da25ac4b988af177222ec41b8c9705e22acc1be937f086a094c21981f9023209e409e8bb68b8f29cc1b585c70b22302453689bd90024c8c52e84e30d15171e539836b0b8e1bbc0b3809714ea0cbc5cd85110b8a29b440085fb10b7138c52e45c58b8a30222e3c3a506d6025c53a832f10b62acc3218d8d14ee01ec467843b0542171a42dc94900f6363453b45c7812e29d419786ef18422e6c53685110a2e200452e89f909c630b43ae8711264648c400244898b2228ec1d2809714ea0cbc53680ad1e6a30848c08949129e254c3778bc51afe20dc539885b07ea0fdc4f187f10de6122421d85c30b8e459c82989a393464d52244ca3b07ee025c53a832f05a20e945368c2112922f1417880870dde29cc4a88905230202b421582ad055610b450889bd022212241a78a5d003a149489649bd94e6025c53a90c11052175c251855b20ea29744de935490b7025c53a832f05a20e941788be708663e6c153884f10b6022a377ca3b129201ec53b86ef0b2236346084c2b914a0ac2608c09714ea0cbc51d82d1074a25245e282f112a620dc4a38b5f117610ac3b98a7908ae11d42d18433086a4dfc08c904922791bbe51d894900f629dc04b8a7505a2251c5af8773181236845368a79101a1bbc2f388e6981328ec04b8a750ee630844a4894700f62d7c53b8da114f22fde3fa8b8d17ee46dc5134bf79b1a341425e87e707ea025c53a87f504a229b451d832f074a30844a48953178620dc21982a113da1d7435086d90c862fce3078a6e97df025c53a8cb32b7229c45398615012e29d4324911314210a461488ec497b71eac77e8c1524cd2f6604b8a7515660cbc19d8a2713f20b6c1014bcd80fa025c53a84fb12922acc197833b144e1e7647489f889f70eac03e87cf170a01ec726920323de289c53886a1179a072c300862d2b9a13ec65e411d87561e7404b8a750c960ab419c8b89156625244a78953170a35fc41b8d9b12f604742b54bcd94de01f45474bc785c255b25dac70d1f4d2ece2c88f35251e2fca2a2c6530bfe18f423785450ca630e40f381ed1f8e2dee0868cfe96eb0c7431e4b678c0a2074410851f021a141c03c96be96cb1c043ac4b3d82c2549a59ac10d0a0a141c235809300892cce0868ebc963b23542024955977223544aa4155858a11845ba91e102aa1c32203c857080d2c5637b89de961b)) (q (ReplayFast.packedGroup 6 0xae42208a79033a09842f885eb01f229c48a886a501864b1c5378449942201a452e40f981f2181425d84b122b503e604b8a75072e0fc453b844114f206744b38a3b094a499c4a48b850f660e8c224860501f2001411e972081f303e4996419d85721c8c0ce426187e211049338a79012e29d453b82b909921c8c1cb8a2708561dcc4a4894f128e2e146bf8b5f20c6098453891510d4a45fc6758739258e134e0a6827d12760c3a130c44114f2025c53a83f114ee0e5c4b38a3b0c0a1294130818b030a12ec26984b11e3912ee022899f09761252130c3f114ee11049338949170a1ecc1d18a7905721324391820d08ca0a0c13044a58c0a1c8c35086b50d2e29bc25d84a5221a50d42734441841a103640287ea8817025c53a82b90e46103462381e514210fc640884c90e46083404b8a75072e289c3b983f113f20cd42208a110c96410453c8eaf2eea25241e782db178625e42058a6f04c244242328a710316398c0224441841a0d244e6881116da4324230818b1ca10fc6106834b031a2734864420d812e29d41cb8a2707e2083419a8a7713f22044bd1858308921066ba88a5c87e30fc444b83f1012e29d420b8a79083229dc1cb8723033a259c51d8449018d0fc62208417083229e41f88a73116a0672220c09714ea105c53c841914ee0e5c40c8a73088206765398097033a29d245ac09714ea29dc1cb844192ce102451d43f1812e29d420b8a79083229dc1f88397278a1d743508643174a3aba20cc41714f20fc41fa88110832110453993c50eba229c36c86df178229bc5b6818b2a76164445a865b1421110620c841714f20fd404b8a750882025c53a8723166e251c0ceceaf188e2e6c9aa8a110a22067452e4b37812e29d440887731705110640883f50ee60f3c5b6844108ae161c2fe85f90a2216445d34419882e29e420c8b6d139b137452e44198832225e42d8a728817161c25887c8818f102c0634419812e29d426484190dea030c4bc8a6e8833204459b440d812e29d45398c47156628449af935487e30a3c1f8840d08320014224c4d714b9103653c840d12f229e41f8885b081a0a3c1fa89cd14ed10361f884c9087e0a3c225809714ea0e5c5138261058a136c27187530e9e284400289cb246a103453b862f1475098653782a1012e29d453993551d5e253c6bf873d0e761a8435a915114ee1f24302869904c237621f8c43f0896025c53a8397112e29cc2248a6f07e229dc35a8ab5174b25245c2840926810fc63e383f10f892e0e5af917f166f33645384449889225e453b444988920a3c2258397144e025c53a8b37081e4c8c51d85fb00f614446384b37912e0a3c1fa8a79139b17fc772809714ea29cc5088c47128e2d7c7558ec322a1225e224843f051e112c1fa8397144e025c53a8773058a284444b8591264629e42048a3b08ae22d453789cd14ee01ecb6b49cd914e1b643e448b5812e29d41cb8a270366192445a8a77114e1f242fe86a10a22338c24048b58ee60a445d28c68912f0b0c224844b24d617e21cbc3970fd3105c53c4397966e29cc40c89cd0572025c53a8773116a225c7578397058a1fa432d875c912f2cdc5398341012e29d444b8a110c92297453785ff2c922ed420995ac912f2cdc53982c5112e2e0a5edc09714ea2f6632485c48fd30d543f44bb78d7e20a25c1c643166e29cc7028a5c966f2cdc5658a3a966f1c8c59b8a79139a025c53a8b4d0572011c757894716be3aac8a886f306d60b4c1cb931d267e016498b928b0406104c24780af0086496c34d40478e46025c53a804726a92d361fa931d08bd105e4028417213a50dcafb4b37900a0b4c1a08415017e0a3423381851cb9011e04b8a750c96284452e8355008d273653b81f314ee25e4408843d166e39dc1388c34925f06f4508489b87462e2222fc34105a610ac15c87ab012e29d478f839708be27e449794bf2e0a4e9459681c5113638bc29483a30a4a043423894c51711117e52e834108be330c8418341016226ee0f688d688bf025c53a82b9072e29b428c8b9b12922e14058834108be1a241d192e5079226ec235855b0a163e0c086445f812e29d415c839714da14645cd894716be0d0416987ab2106066405f8a7924ce3a3c18f415386820b4cbd1845f2b0e054ca82439786820b4c1cb90bb0d120c144e693bf210527364e6858106823e0c599439786820e5c00f92e5139a3b1c52e439787b649ac972818d013614846a9850d08d63b6a15cc09714ea0ca410682470f3a293415c8a11067a27e40c6809b0a422cb4b8282d31aa61a241378c8b1db64b949358dd709ba5d42186c09b04061db498283db06190ae65c1820d048e1e74526832905a6080c945858116661bb477d81bd03be0c141cb8f7928b65d2498f82b925990e5e10682d3169a025c53a82470f3a29349458b830b022ccc3768329037a0c141d1946312be2ee410189f9072e4d548974b83939a091a5a6c39714e60834123879d149a1ad43528a6f1ef229c21cbc20d048e1e745268329012e29d45be89f9067a28441cb89cd8a3a29721cbc2d32516160445a8b7d10322d342f98185072e110459981df015e0c92160c1bd06020b021cbc2d325160b1423083052f4606f41cb810d13992df60c68521088e4b9465f479d812e29d419c833b0f3a2842442c8cb14b91fa63798884848f) (q (ReplayFast.packedGroup 6 0xe3419383a30f7a289c31a82ef0c5206cc537407994e6025c53a8ab3188e190c9aa8a111206297436786011bfd01a63f08a790de6164404b8a750ee61f544b5891b00d2203453b828314de1c0457f8a7080d329cc379809714ea1dcc3f08a790b221f544b68bb90bb6177c0148a4d139e297403c8d43188e4d540348a1080f3025c53a8339067602f2014c09714ea030c37980c914e600a42c8841714f2129403c88110bbe176c53b92650572350c325844926a903e614e971e80f30324539809714ea105c53c80c3005213142c886f3072e289c3b9844d139e1c8403c87d512da2ee407c8ab5188e2e6c5378a110a2211d452e40f9812e29d41998335017b284420689f880f3115c030926680531fa41f8841914ee499407c846300520e5c06180c914e61a9453886b514de180425d80790e2a0d2c16d8fb88053025c53a8397144e030c0648a7305721a9453886b514de180425d80790d761af42de89f9099600a41d192af09a611c42b5862d0c4e06b432180bd16222aca269ca6f0572025c53a8b8908e220e2265ca6f0c02030c1cb85e90996383c935810d046e25f41ce84c3221a4072231c397019229cc20c8a7701f21a9453886b514de180425d83f108c649ac2c08928899716049574463872e030c0648a73083229dc07c86a514e21ad45378601097601e41f884cb005206342fb85f908ca118c29584bf06c2139c021902680530e5c06180c914e61a9453886b514de180425d8079072e00a203cc715018d00a63008e0f00f22b5c70f8237005101e608684710a1643ac03c839a89970e5c064841914ee29cc07c86b514de1a94538860109764abc52e84dd22e512ee15c8a73012e29d43b98a3b2eea259c9058eae88330fc440885830f8510360f3933887e3025c53a8397144e1a8407c8a7710220fc4206833513f206342c185f70a5629721f8c6a101f229dc0648a73012e29d406186f3072e289c21587731292253c4a383f1178635fc5af818b159e2e4453895a514de4d548848ceb22fe26642698734881b1a8407c8a770192025c53a8eaf17364d542888c4917210fc635080f914ee20440648a73012e29d406186f3129e251c6bf8b5f07e217e4264840d0e650fc640880c914e6025c53a87730b123764567927114e20fd48bf40f9819229cc04b8a7501861bcc1cb8a270b7a03e432589a281f31e5c15c809714ea44fc5598949129e251c5c28d7f16be418c3d983c307e10326061881901f21d0425d8a770192156c20c820d0bf11066061841914f21c449914419818603e425d8a770192156c14882b91032025c53a84190b5d12ee3a0874310321b7c5e08b6d0b12062c23285f9094b0a7422ac163098a0012064c2910572030c07c87410e861a8440c809714ea1ec44af8bb91736144420c85fd282a17ec019901908ca0a740644419818608360c2870c81f3297465c8a1117b608342ad80f914ee297465c84e310320e5c513841912922e1403d8a3b099649ac53c82c3079636a43af86651e7e036220cc09714ea0e5c5138a5d1972284419988191d5e132c53c420d841a03e453b8291012e29d41cb8a2714ba32e4508833309c6206406186f30e121c3453c81850bf216446a1420d94ba32e45ed8a1081f324cc52e40c3818629cc22a80f914e21b1c10640f981f208360618a7308aa2064327885b0ea903e610680c314e6106422a858f14222f6c04b8a7501f229dc10680c314e6206420c84550dd2062c232874b057a19e42c78a11072e289c3178a3b05b60e6472f8e350c7d11565378a5d08aa030c5398819072e289c27188cb142206cc25289491ed61a8463644a5872e289c04b8c6914e911560618a73012e29d432484a48833030c539885b01f229dc15c80c314e6206404b8a75072e289c20c86a10066115453786e903160f342fe8a3b0a223c3222ac0c314e61154252c885142111560618a7301f229dc15c8819012e29d41cb8a270c9206cc636894918fa144428b85fd031a27e220cc3a3018629cc07c8a7705220ae440c809714ea0e5c51387550eb6190c162845514222e242ad85fd0a221e9c0cece2314dd03e60618a7301f229bc36c87a7246903e610680c314e603e440c8419094a06742f1874f08c9129620c80c314e62064106809714ea0e5c51388a70f921a845e0818b08c611942fe8329058a144450884810c923ff220cc0c314e6206404b8a75072e289c1d183cf16da28ec2c384e10dbe568c3ad8643058a115450885fd066606cc28889c918f903e640c80f916da161c27086df0bf211543ad40f9903203e40ce8bc10e9e39220cec4e1103248d459f87530bd903e640c88a70f9254ec5e040c3812e29d40618a77033a29c44bc8a6f224e030c53b881101f20e5c513809714ea0cd44fc8583083110364bc9354833b030c21e8a768187030c0ce8a7881873054061419d8186025c53a820d072e06744b38a3b05eb3a842064027847a08dc17a8005091e009a220c23d046e04ec002848f004e5392206c605021a50221f8c7ab24ca025c53a87731d2a3aac1f88829154a23747e98ff687e3025c53a8723093e1ccc130c28326a9030e3d58397144e29c48a28261033a25245c290631c9a0f0c0614261841a103453c40c394e2025c53a82b90e4616f40ce915112922e145a58bd30186171207cc723012e29d426483f114ee) (ReplayFast.packedGroup 6 0x1c246c6904b163e29dc5268a6f05720eac1ae8949170a32cc0078a7086bb006404b8a75027a2e6a148c11d1476025c53a8291149a347c05f8a77144e0ae403d89490b8d0a4604b8a75023a28ec07a8a2705a60a4419c833b142227e432681bd2e090a4617a800f05210bd604b85c714e90a4608e8a3b01ea289c1698953106e047c3f883f5042a27e41a2832319be53ca10ac01914da025c53a80f5144e1c8c28c8175258210d450883a31dca51b40d69378823f254c41b894f1afe0064536809714ea03d451386f30e3a1c7c6828005263a384c50889f920a647b41d38fca823b0064536809714ea5b2c16d841f247a2b4438e8709000a29cc09d80ad023a13d41938329014205640558b0713f20e8c2298a4d104a05d41ea92ab144e12745cd895112a62efc41b8ca306cd047656896cb0e3a001420f91d103da501a082d373264903e606c92028033006452e4079a3a611c431681c506023cca034c5ff2812195466e40558a420d14596402985b61b543028afd021a337469c823f0cee5a6c9e38214803300640148a4d012e29d42a28a6f00aa3ddc32c8a7701ee0ae41488069222629c4aef807912be2ee46d789f9069e57c203cccb3158a0e8c2ec8a2680d3015400c8f7714ee0ae432c80970a8a29bc53a8a1117b60eb44a48bc31e52014e0298a6e80ab1514537851d0052293404b8a750ee629cc9aa806900f2160c07b805514220ce41d682ad1292253c4a38bc31afe2d7c07c81051666181c08e8a3b22b234b208ecb330c0e025c53a854526aa29cc4e286a122b21cd2082ca1114e6025c53a8a6f0ee6289cbba910914e2181457e810d178e08fcb2881d7007e340a07cc09714ea0ce42a28a6f075a253c41981d903da5c6459981b3144d015628e85830052293433081e700aa28ec07a8a272c562cca02ac1e70cc2147407b8019005201549558e1108d61374b988e1b2631015633080f9005200642c1810500aa1f2a082c1e70cc2147407b805d09ae2aec31e85f50c9a494c683405583ce198428e80f70a8a0064014846912ba099c4b485b1020a38443758045012a08fc02a4105ae62543caab8f7081f30f542ec40798f9e025c53a8029149a29cc2a2935514de006428e85bd14ee207493282b90d6a1c5c757978d019e35fc4a48a270ab62e141698b330bee17cc8f7860703da135c51d918f2e6224bc69b4069812e29d40148a4d00321dcc53c806914ee0ae408f86b50e2e2ad451d8d7f12922b4420f86f30e2633d45389145142250e403c40698fee2f5a030c9370a1900660148a4d012e29d400c80f900c20ae452e8659109a29bc0348daf19ee27e4a3e8a1080d3006407c806114ba21344a48a6f0cb201a479480d915b501860148a4d00c209e417a8a77023a251c5af80f9012e29d43b98029149a041453c85911b423d8451d42f594ee00a4526809714ea041453c80f9003216443b9851714ba27e47b085351476368407a8973144e20dc3ce8882823b025c5cd8a74820b26f407cc061012e29d407c8a7926460414288851713f2047451393a305e9047608e8a7101f229e49918029149a29cc030801901ea28ec0a18a7723fa2e1c20542f5a61e026c2ee83451d6209bc18f8b2d1915047604b8a75020a145c4fc851101f229e49918a73003200a452685bd212a3afc2ed8a770816252417a8a3b023a13ec50842f58c8e1dfa14dc23d0c02315a08fc029149a16f45e6811d1421041607c8a79264600640f7810500522934030827901f229e499181ef012e29d453985910ee629bc55a8949128e2e14463811f0fee29dc8f78a3b05b63314193411f81f229e499180192b3103e6539801901f2047c3b493890219047e0148a4d00c209e404b8a75003216443b98a11188e251c5af8da119d628ec5388ea1021903e60148a4d00c209e407c8a77023e29ca13cc09714ea0ce419780791421047e04b8a75005229342c88773023e251c5af8da119d628ec4518a70823f025c53a8ab5173629bc288811f185103e604b8a7514e60ae407c8eaf188e29749aa8a1112ae4d9207cc09714ea00a45268a7300c200642c88773128e2d7c6d08ceb14760bd453840c98c0a5afa061c2db08d202f61ae83a080c3058c030805f0b761094030c16307ea16440148a4d012e29d43b993231ee2374c53c84c100c229cc1418a6f0186284419c83ad128e2d7c05e40c380320c5a05ec7d91ec2499a034c09714ea192418b8a1080c3025c53a80190b221c8c03480610c964d547728a1080d300a4526809714ea0cbc3ce8a2680c3025c53a8a790ee63abc4a4894717862d7c67587d914e2499c30286970d421b3c5f94019898a03e400c923714f1006600c86f30b2201a450880bd018629cc04b8a750c9600a452683390f9e350c22b80612b49030e50880bd0052293404b8a7506721bcc2c880c31a861c04ad240c3942200a404b8a750c86192452e8a6f09c61b6487096112cc102f60148a4d012e29d419c86f30b2249945ec8d4280d300a45268069147603d403cd31d144d01a63e782db04f201a40f38c5f0e1901a62269298803300a4526809714ea1f842ed8a7900d2115c93395a500320ce4197833b1422289c4fc82db281d00663f0806924ce203453c95a508ae1d94262809714ea01e44a48947178a2d7c16d829b06f60064508860502ba05847338b9f15f6)))) (q (q (ReplayFast.packedGroup 6 0x29e40238a271736251c2248e0914222d7c3b98ceb14e21a84367939f14dd11265af809714ea1dcc5398ceb14e2011cbba936b03ce262220cc0190b22347c79a440d879e1fe4207948f0fd62c0cb6f417d8ff205f41c643f18c521d6416281ce87c7149459a429187920b54185830706aa0742023c04714ee00ec53c926708be4c741fa8290808f011c1a083f114f2006453683df0912025c53a87731e6a0f8c4a38b5f118e143c0508b9d16ee115c74743f187e23dec53843f187e21034023c04714e60f7c321809714ea176450886492e0229ba206c09714ea0064056867914da29dc8a282b91736251c5af803b14f22d345ef43f1812e29d400c80ad07e229bc781894917862e142068a77196632ac1d181ad0955103604b8a7507e20064056867903e606b45c5937887e30fc4205c03b14f10fc604b8a75003219e453683f114ee0ae40b591511c7a117a1f8c79f003229b42cc809714ea1dcc1ef83e3128e2d7c0fb87d50fde29ca1f1c2d307c64e944fc43e3803229b404b8a750a323c0a1b3c34105a60c7a188ca71012e29d43b995a515c61f52038c03b012e29d400c80ad00e229dc15c8b9b128e04145388a7917260f8a038c09714ea0064056810514e229b41888a7917260d9c5c58a4d07c6251c03843e3812e29d43b98b5f118e14bc287839787ea0dee0508df086cf025c53a8019015a29b4539939304c10c4604b8a75003202b40828a710ee60c444a38367149a2e2c3fc837b14760e5c9bc81ad164a07cc5134397871a13e427884f71cdd0e363fc83e286f71db408789e486cf0c441b38283012e29d45398949178604145388ca714dd043e2c6810e86cf0c448db87f5144e30dc4e386ee8623025c53a8019015a29b413091b71716289c17acc211499098604b8a7504c23c0a038cb9b1842289c3b6809714ea0ce419d8a1100e227e216ecacf0f7a4ac2148c2b9003229b404b8a75015a3a2213cc1290011041601d8104823f1c4c9da41058032025c53a877314f204141fa811f14ee499c15c811d173642fc4a3411f812e29d400c80ad012e29d400c860914f204141fa811f1736251c5af935917261f6c10ac6f319bd047e04b8a7500321dcc19482dd03da4d64191863d17260284397410594f2047430482dd1be207b4050831f0652085453b811f14763a8411f8104842b025c53a80190ee64d645c988ac823f0ca404b8a75003229b45cd894912a601ec41b8a27263a0d041a28a11149a42844fc411d803204f208cc1b32b7100ee04b8a75023e28ec16d841f023a481c50888eb14e6192c08c8a27003202b401d8a7714ba151453781b3183d047608e8591012e29d400c80ad007629dc15c8b9b128e231c3b98cc5012e29d400c80ad0076293410a8a2714ee0eec08f8a3b083e0b6c15c8b9b12922e145e18df1064e04340f38a111a4229bc0d98bee842b047c51d841f042a29c430287131bf5085608f8a3b083e4c745088bdb149a0b6c04b8a7500320474056803b14ee0ae45cd8949170a0854412827914de32ccb5883a3035a399c9518b0684f317fca61864f19b9085608f8a3b083e025c53a8019015a00ec53b82b91736253c6bf87eb171a1bcc53986a519e9047e04b8a7500320474056803b14ee0ae45cd8953106e25245c28a6d06d606545138119149a480c08f83f50fca432c6b189f91d4a577a08fc019007629dc04b8a75023a02b415c8b9b12920654513811905a62e141b386071be207b408dd4cd29e10466169803b14ee1054903845e8077047408f803b149a10543fc831b14e2025c53a8019015a1fe420a8aad02ae2e8c5138b9b02ba25d451d82d125aa320201dc11d00321b9410a803b023228ec16d832702c24bf40078cdf0c55046601d8215012e29d400c811f023a02b42c8877306d603d45fb8a2714e60b4c17a8cf9064d00ee04b8a75003229b408f811d015a16440f38a1104f200ec1a289f902ea04641b58bf714e60bd415691ed12a2254c48288371b82175208cc01914da09e401d834513f205d417281e71422076410a809714ea047c3d5811d015a16446678a7305ea192c156894f12a2254c4198905106e44cc879843b193a046c462403b84f20c440f38a1103da076410a809714ea0064536811f023a1b945138c2101ea253c51d88331fbe333c539864b055a08040d98a6f0bfe00ec08c4279842a025c53a801914da047405685910ee609e45138c2101ea251c51d88c705b633c213cc1ed03ce0b4c086876f19fe26b210ac09714ea006408f811d07ea107c3f387e514762fdc6b180f514e6337c88e8a2705ea253c4a98833106e08544fc8345090e07640f38a1126ba192c15683a3244e080208fc11d0032025c53a8329023e28440f384f51476091c52680f5067609e451389f90fce0b4c66f864c848f10543fc8bbd02c22ab208fc019012e29d419c8333067a293451389f9082a1fe455682d31b9d047600c809714ea0a440f38a11023a091c19c8a771a3e293208ec29103ce28440ec811d1476025c53a837b1a3e36345268a7301ea192c1568a2705a60bd44a78953023e20cc41b87f104020fd418981ad195a4d721bdc29103ce284404b8a7506f625245ed8ab286f7006453b829103da079c08e8a3b170a065451382d308be0d9e53b8a4d2406043457e8a712bbe1a947138a728523047451d829114e6) (ReplayFast.packedGroup 6 0x5d7a1aec76507722f9c17887d121090aee37b960284c30e8c955843b093a05cc4ed425587aa405436a85e680e300ec12a80b514ee01c46ed805308ae5d7c3ee82372865095605a8a7700e2376c2c5858d00a6095422b975f046e2b3c3028ad684ab006404b8a75015a02d453b91b700e2162c80a809714ea4d249aa8a6f24de06b441a407180e202d453b805304aa027413083d5249200ecbaf4261aae2179a12ac01914da025c53a851300e202d453b850b027a0954a91846b14b90956537809714ea1a8412a826126aa2b7212ac0b514ee014c8db86c92ebd04f628582bb08e21894a91411d9052357205ac0530f5600ec9334053812e29d40238a4d016a289c12a8a7700a604746394053812e29d40238a4d016a289c197825514ee014c538813d14de102c00c8a6d0ee615a42b3835d1292251c5dc8b8516be095ca8e842e89770ff40124053816a289c12a805314ed10be4148e5508430ff44ef413d8c0204f42658a3a862318244ee4255827a28ec12a8a6f0bfe132a12ac40b012e29d43b9801914da011c52680b5144e04144a38b5f0f9e3cd43ea813d1476095416d83f5023a39544a8890512922f0c3d5807128122bf43038a71062233ac46d88f506be00bc24e802d13ce27a450883c7a93e5e621afc4cf0b9e4fa42b64255803229b420580b5144e3e6408240b5812e29d400c8a6d008e293421789f90a320cec6328047149a0064536842f13f205d404b8a7506761464205877316be395412a83fd078e29dc5cd894912a2254c5dc8b85120a20dc1af884f016a379c87989da878f102c5af825507ea10bc09e8a3b012e29d43b98b9f08421f54379898d07ea04f451d8b9f05ca33a41ea804708160b543e78019012e0f1c19383431c6a0a4c25d825f099701c4a0444bb973e46642a689e1048618642ff80272252208a210c42108150f1e183832102b2442a12ac09714ea00645368047149a1dcc2058e55085e27e409e87d916320f1c12a8a76878f011c526801914da05d404b8a75067614642058773173616fc9a2895112a60ef44828837087209fc05acae7016a55a212ac047149a00645368175012e29d419d851905ca1eac5cd895112a6241441b8439086a2f3c12a88c311b60f1c01681231e9e175a217c13d14760b5404b8a75008e29341a284cb14220ce4217963f097629dc0388eb101362f6c23883a309b2142a217c13d14760b5421784cb1422011c526809714ea00645368a6f19ee251c5af8949170a2f0c3248345027a28ec16a840b0ee629dc04d8599245226bcb188a708997006439b8a5c897704f451d848985aa10be1ea8eb0827b102c3e7809714ea00640238a4d0ee603d4513848906520ce419d8a1113f212ec21782d3003204f404b8a751e06190c265888b16fd132e04b891714e912ee0238a4d012e29d400c80f5144e04f40e584bb122e3c0a25dc047149a025c53a80190f9e1dcc217c94716be3cd46d0424d87f644f421788751052093486a4489808e293404b8a750032102c1fd877308421f644b684779772117e0568b9a8843006479b40658ed24d24238806487e3181c89d407180e2043217ac2ad0a3205d48f68fcb07460e9c39e85d70d4238da15cc0431bb6043423882838f960e8c830419d8fea2c3208cc7030fea10843f54105812e29d400c8a6d008e0bd2029c679008e29341dd87ab012e29d419780190506577c0568e68808f025c53a819d14ee0ae422f811d173625245e18105008e29e48728a5d0a8a4d540294047833a29dc0828efd012e006453a82b9023a2e6c4a38b5f0ee61f3c25d801914da025c0ce8a7714ea0ae408e8b9b12922e140238a27020a3bf472d8a7108ee23b401888df023220a44a88905128e2d7c3b989df0b36544a082c09714ea1dcc00c8a6d033a29dc15c845f023a2e6c4a38b5f0cf2011c513894900f628ec23a8a7924ce04642448b851cb6041472383c1109624ac22084bb07e111062cd95c90fa90fc622f8047144e067453b8097003229d415c811d1736252403d8a3b08ea12245368b8524ce396c53c81051c8e0f040124105803206740828047144e29dc04b8a750572117c08e8b9b129201ec51d8475023229cc38086052d5e499c5c286a10d2e11047938a6f0c9e151486683f08883011c513819d14ee025c00c8a750572117c08e8b9b129201ec51d847524ce181408c8a730e021a8434b81050d3211045368489170a396c41489df008e289c0ce8a77012e006453a82b908be04745cd894900f628ec23a926714f2251c5af877309773cd477b448988be011c513819d14ee025c00c8a75057204745cd894900f628ec23a926712a224145c28a6d0ace1ec42508f350b9d04660ce8a77008e289c04b8a75057204745cd894900f628ec7048a5d1422151408c8a6e88eb103c8e844639292251c5c28b5f108a1f520cec19d08bf006401d85b2833b025c53a8047144e047468f8a79033a0ccc50881e708be25b45dc8f030c86118c8ff97a326aa4a5452e44639592481a22fce091e720064536844d97be11261fa841981ee481a0e7cef72f3a10120cec09714ea011c513811d1736251c5af8d1f14f210643b98b8b14e633ac538860508920f3c20482db1c1225d41cc8e0f1cc628440e780270c96113434b8d0d01420c9c31a96250339113604b8a75171629cc20c811d1a3e)) (q (ReplayFast.packedGroup 6 0xb6c064806f8572107c3fe82db00de04aca4f83a120f258ec6ef830882570ae416d810d06da107c1da87fd172a0c841a9812b0f0e48f43f594072dbd01be15c836d00dd08b60d080bd1c6901be15c84e70ffa08b400c80890f360ed420f82db1be2181c0f6938109ea3a04950806f27fa53c41948353018648f4766822303361e141d196830c52132c9f5844512c2233c48f8e17164e37aa1b6c41f0ffa1fccbb084d913261c74b6f94f11be24bc215cc01905b63dfc3d082b9011208444ca83750a6a102c49f90b70a9a163c2c4898701420e24875836d0f960e7c1cd826723050db629a82b90112265485b854d06ea0db400c8211081624fc7bf87a12d3e163c2c4898701420e24043965d1e5625cc41b896d115e00341d183d71c2e37ac0238a25075e344cb53436d857202241ba8535132a42dc2a680190422102c49f8f7f0f425a7c2c78589130e02841c480870b0e3cac4b9883712da22bc00684cb0a46310451285970f0e1f0c350836d14c9165e4ca90b704225a7cb2e840b1efe1e8416d832107ea0ebc35087cb074637ac7de8d1314190e2616d96bf021a341c28580850a4624dc66987870f960e24190458f821a149cbbc454d8572022410889952d3e14d4205893f001a132c2ad8f7f0a9a00622c4cf7f0572022410889952d3e14d4205893f17c6161c00685150995161e4fa89ef128627fc7a089fc8a9b16543d08d888a7b21cc4ed453585b60dd427dc5ff2d7d0dd615c808906ea180c3288e8486eb07b415c80892d3e2654108800d00323dfc3d0840b0c0e4e0449f8b9329ea132c29a8e8509f62954a29968b12861f5446b81750a2a25c43c2890506ea174227dc211188213ea29ac65d1bc513ee10880e106d9075e27c96512d26075a27cc609178d13c6075853e888b2364ae3439d898e001215cc39d00320b6c15c85450ca2337460284f10cc61eac7bf8019104258149fe87c1088913c616d85450ca233746028f7f0f420d347a88b9d16ae42cc05084f885730e7400c8f7f0a6a13c415c8e09069a07fc7a889ab03da04344518b5709f629fc1248669121513ee7bf87a10abe1654714880712be514c4878a6314c25bcc51244f98a22261a15cc0191efe1e841ce853509e20ea44ac895f121e0ae432b96f917c601bc27b8a2914f6424450944f78f42157c66543a99c521ecc51483bb149d0ae63d5839d1efe13c429a80190f4220847c58f8505722f8c8ae436d845a0db41d444f1873a1eacafd8acb10423e2c6738e8c88731e844c3439d8f563dfc00c82db0eee147c86e84f126e2394c1ce8a510a6a285454484f7068e26b42e491a50de6309c8ec8f672d7e59b4572843889ef2a249b88a510a6a13da1ced0dd0f56394c28f93711efe151432885ff21665be45fa8cdd00c6013431e81ef03da0c4c1ce85070ab6111452a94531aa228ba222d77714c50e76875839d01261114314439d9cbe5a0c1ce4445933611141ce44f18c1643743d580191efe1e843bb84f109f213ec729968b28a62864746859d145e0eec29a8fed158a59fc15c895907ea2d7c4608f2b15861bcc613855b1d422d9a29ac6a123b2036227dc51f25b637f453244f98a3e4dc47bf84f10d6a182c86e851f00321e8416d84f717ea3a343218eb12e0a0e8c0d68d9689ef1c8c3d5801905b61ddc27b8c2723b22bf4b36810d2c96210a27bcf2b12d625bc5c28d7f1d5a57f2278d0dd0a3e006427c881314aa4dc4796851f26e21ad430590dd1efe0b6c6df859d09e21da408681ed09ee288c7468e812e6e3ac227bc1ed141a182c17284f714a64764b278bc689f3182c86e851f0f5600647bf878f17961e2c1a88a230c8628340d98e5314aa1ad46df859d2bca0e8c278810d09ee294c8ec8e0f2ab659b46c044f7a18e5422278c6b505b62bf44c58a5289cf107c3fd44e180ba016c61944d98fe648f2269c07f0645132e53f8a4f14f628a453e90391425115e0b683ff086910e641f8398881753f45a243af8eee02d43d082110752084402694fb12d50ea602687771e5602d21bac777016a08442ad9699132a41a43e1804d0d423e2c15c8f8514ca2f8c795836d92de35fc2d342b98c861e343c583510a463102082c2ed148903d6a2d813c816b3dfc5504071929e08944a98837129223643d483a906da0dd405a8439054601c205ac53f0b8614f2038c94911b22f0c0384097929e08944a98837129223645e189470ee605d4a1f8435075224f41ba80718a7e14f42cb95190049014e6408b9a808f376c59a4019812e29d400c80ad00a600ecbaf8047149a025c53a8071144e03d451d83af14de041411f80b514ee1b3c197876508160ae4955440b80a600ecbaf8047149a01c451380f514760ebc5378105046e02d453b8ddb1fb9041605a8a7700a600ecbaf86cf0c0201c4513810512922f1404b8a75008e2934197876500321a7434c84c3221a326431381ad05de0e8c5a3874510450ebe00c8047149a025c0298071144e02d453b803b2ebe03d451d9087012e29d40238a4d00a61d940388a27016a29dc0828949178a10bc01d975f01ea28ec364840b093a4aac3e58ddb046e014c05a8a7700765d7c36483ae885f0cbc8af440b8e4600645368047149a025c53a805300e2289c19780b5020a25245e28951120a254c41b803b14f20d743cf86c5273e2844029803b2226) (q (ReplayFast.packedGroup 6 0x124c2ac85910b4a2a0c68c8a05013e53cc042411f80fa08ec00296a9193d01be03e823b00de502cabe8557018e1244bab406f9c3e4a3c037907882170004933940b04760b6c32d971d010a207c09a8c430ea902263d0853e80a32a0cbb9976c809f2e6c02795c51445013e1978c7713e9013622f80b4806f4d243e3401588fa119a000c001002a00dc86e8a5e806f2ebc000401580020d344d58001069a1b4c2de803710163db47d68b5513ee064400a82ed144a000416f8019042229944058b8f2076283c5308331221206cc48589151ec62dbc2ad902b1b6100de044811f1efe00dc3ba8050806f3dfc000834d1ea201349b8804f0cbe00dc0f38abb0a22008462a81d50216112c77283650031047e000834d1ea22994369801505da01f401d8b530ffe10542af8651063629845318809128101460288001069a3d4400a82ed06de0d1c51240518002005417680511eae11645a4404d802a0bb43bb87a90f46006403e80b4801b1e8c1fd8fbc8003003496d804f00420d441da80010cbe33b485b400d809a00541768f7f001a00049d4404d876a0004115800d002a0bb403e803b0f5201341c58f850a8a59743f9808927fa41bc109855f1d7625644b288c1106e359c6f5811f2dd2288a08fc01505da0ed40008ebb12ca20dc837822b023e28247e589f0823f0034000801520de0ed41768ebb12ca20dc6f58963120a257cb2e822b05a22fac428921b036a14541fb8b0e809b0054176807d00761ea41da8001057219440268f8b2d161fcc0448a61149628946008a0e809b0ae43288643076a00040068015023e1da43b6810d2e82235c3c28d63009a065caf08ddb0356099495b411f8572194403e800d002a0c24302924b0e262bf408f8d6308021fcc3c18ab702550c2611583af0c8601f401d83b50002003400a82ed009a1fcc0cb855b0da60d4c5118a5514a63d94184404d876a013400a82ed00fa0004006808927fa4f3c1ac42b984565be41b687f3075e0ae21b6c0012df2337403e803b076a08ac00a82ed160a1e2c026851105725bdc2c9836d0102156c1a98a23141a29545288ae914a50d4e1da804d000208ac00a82ed144a0d4c2058a192c522a22205c01505da0e941da804d045600346f58353128628640ba89a72cae17421b6c5ff09e50ae603e803b0456003404482130abe0ae41b688fe876b102c96991df0769102e00a82ed0002003420589a488371514512440b8cae00047e890b681c3038453243f380fa00ea1d7c51513ed0e269ff8a5086eb05cc6d2435386a624d415c4353988203842d342d98ed61de2000d5fb06ea0d4c03e8f7f0eea13ac569800d00fa3dfc00a82ed05b200049e7804d0112208464a8f8512d625bc6208b851afe169cad3437586a601f400695dd1c5a194400090f886a70d4c302801508b2363c4324353802a11643bb83530eea02d46c7810d19fe005422c8d8f021a1c6c9d84353803208ac1a985110a2a46ec4fa89ff13de27dcafd854512860dd44fe435386a602846c79317021a33fc7464375802a0bb43d487230d46013427f4353803208ac3bb916d11ca25b41a395f5009a3cac38d80b4868f0b4c7468d8f09f508ae1ba8347001a0d4c00a82ed134a00345278353045602c41c48a7f14260cdc00f83af2e1a297a1d7c07d0076005417687a914520e94aa482ad14f606ccb468c0125be29f404483f50fe60c6a1c4c00d04220224109838912da0ebc9698353076b195c28d43af801a00541768f7f0eea1aca1c4c00d002a0bb4527837506a6284c45783471452269c3318a7a86eb003469f43538e36003400a82ed1efe1dd41a9808904261acc4b5807b1b2228a21a9c00d1efe00541768a4f07f6197ca7e800100320d449b8851111322d0a115c00d13f608ac33a8a5e84570d4c11587f3001a430a1a9c00d06a6005440b4353801a455c4fd422b801a27ec527801505da02242938375142608ac514832b06a633bc85989431d6a29ea1bac00d009e27ea115d6f90a4e003400a93f101365c1476d89b124f21eda006ce530a3e00348dd800d216e003428f96ee801b1ff47bf801505da0dd43ba836f144a0e241158375141e29947a987fd1efe0054176800d07560fec28f82ad17ea58cc00c8d6112e620dc219833713ed0e261ba8a4a8457005400687ab0ffa3dfc115834705a611646c796fa86eb26ac1a38545001a1eac3fe801510c10db600a82ed0f521112114c19b200905c60b882288613283423d8a5285732dcc2e8425b898a12fc2fa412b8a0a3b3c25b84a90d2d01be27580c72afa124c2bb928f0ab24abc11b84a5073e1dacad9401580de13aca99806f05b6000400a8347069a0d4c095956104b641e4947955284b701bc16d84eb0ede00541a9812b131a2104193412b802a0d1c0378001011204ac1a98aef09d601f47bf825b07ea106c00282b921d6274410983090a0e1e246f18108857300040448aef00fa3dfc883855b0ade084c15c412b80de0b6c2758d20802b26ac03782db09d61dbc09585ff002904ae28f95f32db61e4200ac06f000202241098aef05b613ac3b7807d1efe096c303810902560fd420d8015220e0c262ad82b997ba26a2095c2db296658ea037c2b9083e5a4403740c9826e0fca037c2b9083e0ed416d836d00de03243238e0f15f608fc816812926e62e54b2588768193) (ReplayFast.packedGroup 6 0x141a062c001017a01f402f841f01860a5c56886e522422014149823926b501fe03e805f083e030c11c807e817b02f40628d6b247a058499196de818b0b6c20f815907360e8c05e807d019a03140d48223045a01e408181350de62b44991811a82070b6c03e841f017a033411684f502b20e6c22983a3065203140d4876f0206088c0508079007601bc3b981a7068a43ec56886f3034a2a3450e8a59140a468467b8517128e04ac46393cf22da024454141a780020b6c03e841f017a033411684f502b20e6c22980c503521dbc081819b06d202ac0d3415985b601f420f80bd019a08b406281a90ede066c0ac81a7a54234da081c1a702062c1a0d3c41f1a4a0d3c87d8ad10de60ca416d807d018a088c03c806f074604d40d289c3140a4f3ca6c85170255069606c8e69198e145c34889fe826b000454f8a930d222a2a095c06f156639a44a493751529040e20f82db00fa08b402440cdac76033415340bd883e0b6c19381e705b6107c193807900fa040c37380bd0342069c1d0815d15a21cfc91e40bd80f2040c37390af05b6107c1908e5f017a23ac1cc876f2c960bf493f91d28207000416d841f06420ca4193807900fa00ec03780bd0ede0694b1d86330c6e501c03b8ad12526164499184bd02064f3c3a8812b28264ba46118eb9026a26e418c8949178611141244135800201bc54f8a931516286c5408a311af22afca84410391d659ec3ac40bd85b6107c6f880832c7501e620f82db00f20c9c05e8e35160e17fc041876e817b0b6c20f8079064e02f40d08293071e58ea05ece2700f202f416d841f06420c9c31a81ef1ad6114c09540bd85b6107c03c8327017a0e846f881ef0206001205ec71d0bfe5aec5684079883e0b6c03e8079017a0e6203cc2db00fa107c03c80cd05263eea069c0011cfa2a4a066d63b048600fc9084079883e0b6c03e80c5047201e2062d373034d01e600082db00fa107c11684f50652180c062806f044608cc0ea809126462b44add86f3019a0d141a180d302b20e6c84083a324d601e4b1586a10c8639a45498a991436295c6018cf481a70b6c03e841f045a13d40668345015d03360ea93232b762b4411982db00fa107c11684f5042202ac06680d3026a0012108c1d5264656ec00082db00fa107c11684f513660da20eac2db083e01f411684f503aa2b4491e80010e124bf44128159175107560b08197adbe337a062d0e9018a107c16d819703aa08448bb963a842301f4908803f0252377c56f41d5883e0b6c193871d1e89065e062841f05b601f40d381a1032e0c9a0d3c39904f20e820cbc0c525f904d612d80c9034e002458340c58002107c16d807d00ba016c062816102b2030c0558ad12b2e30cca68839b045206a4379822d09ea375c09a88252666000454d8329153e281428b8a1d06d2192c3c0926b129e01e46bf86a127c904d639f87450c51031620f8df1280d01be037914500fa4e9a037c06f24ce1c4c06240e59c3e0b32062c06f01ca499c57b806f24ce14a40728135018a387c0cb918926461a54260910d092a16d4a7884a90846399c0ea80011c3e18e45d58321104a3a741a2865905fa467a0eac7eb24cd065e8c483a10d36108c9fc40c580de039406285290c0a009e34c80270d2d04d6037852915a2499a072c0c500de14a40728ff10da204d407e94e4826b01bc933852901ca1b1c085c2db083e0a6c09540e580021a8403780190f362a7c29492670216536416d841f01ca04ac11e860518ad0396000806f24ce14a400c879b151a2a7c3b08c1515960e445198319273e5c7405080ad1a160392095c0010fd619b43f8411f80020c6c33691d082171b34365806f00321e6c0858a1d22723ca2085c00100de00643cd852924ce23ac52c8a8d0d422a7c3248add19ed03ee416892c81cb000454f80e522d9031603785290c8e499a037c07d047601bc70f8109047e1824062869f2466315a062c06f025601f411d81070212387c08084eb018a1a142a89329239903163049455237a01140028e451e2901be03e823b1c3e01bc1cf955b046e502c585406f826a01f411d806f0f2e03ec06291d307a612442968ef50c0a2baa062c07d047604d40ea807d047601bc3cb80fb1c3e0314ac9957d231a00140b1816118610316a05807d00de1e5c11d813501f603141d18e1f0eca03240198197046e021c34d808509264dccbb240fb80fa03ea062c07d00de1e5c05a80c501f6525a062c00100fa01bc3cb80b5026a08ec29983c907a2474c1e98a5b092214b419c833b1dea26dc5038543095e53cc08580b680df01f4037823b018a474c248922480df04d403e823b255e1244594806e818b04d403e823b1c3e46340ea940b023e021409990cf2c960e1c20e80c4823f01f411d813503aa463400b8005023e55f20eacb2924662bea09ac07d0476387c09a84930d1e1a4c34283a127921074002419780fa02d47768a35151e2c8c3b3413580fa08ec09a85590aaa502c11f8d470066556a09ac07d0476387c09a9747251e3bd20c8c33b140d04d611b9079073e0a74139869d0ed211542ac412b80fa08ec084854b00fa08ec083810105c208fc3048d47096e00cc022951704e22764a64411f80fa08ec08f81090a962ca208fc57b00fa08ec08f823f0c122d4208fc00100fa08ec70f855b153e502c0378a59023e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b144a4840d11b201bc09b85368d8b075439186b39e06190c32585231fa22822001c371162a000a206c17d0d8e1b1451083f3082e1acc3d2840d14591b1e3fc84150d8e0c6c51646c78ff210543f586f30eca395c51546c587e61ea4359cc8103a91a5622289488a370b9419a851b00f6281216cc5ff05b11a4e32c82d31bc60c8c18f8b750bfe5354af744a18e6a128439d469186865352347c25b015a145c2f789f48d0b1dcc60d45f18a4213ac2f8430f92b201b215ac30f05690a361a0828c8cfb13fc70b412b8ad204aa0aac65b02a9035606a92b88c6f102431b46778a3e4fb233ac5e728c916e62c185b88cdb010caea40278622009a09ecf17027919a61a295d08b771fe45a74143883e050a2d9c03f2cf114ce29985ba801314cc00444998a66126224ac5330929126e299849a8aaf14cc2d940198aae00622a8c5510031154e2a980188213042400c40ff81fe00622bbc577003115ee2bd80188aff15fc00c410182020062083c107003115e62bc80188afb15f400c45a98b5200622d2c5a5003115d62ba80188ae715cc00c45718ae200622b7c56f0031124e2498018891b123400c449189220062333d40b003113ae27580188ccb1eac0378ac68cc71eac0378e5a819f1eac03780ce8cbf1eac0378c5a88a72e749968453081e25d418d807e853f1e8414f413f8f3604fa32ec7992871195e3d2867c851b0b4c14642318f4208c20aac35502a9035606a8ae08ca31e7c58b464d8eea5e7231bc34b25f118d63cd8d948c67550459546318fea27b21b1c3b306c518ae20a8aac8b731eec2dc425d8a4a097230cc2db1d9917ee1b58eba8bef1964abb45f1901a2d8a2f6d0ab04550c6618c822a8bd7341494045e98a3a38722f1c667155d11163cd8444827b4d2409e45dd81ee19322edc0f72ef912163b484848baf1e848a345c987aa2fc22e3c7751bc917164c893128823010ca5242e18822488206bc2e101ad049629281248b87196431845bf8cc238fa2d8c661157111a616d846883bb016c0ee45af868254122d3c70b2ae9166e2ff89ac8b0b14942c245978ff2434a2c7c7f72ea916263858f088b0f198474d45598a3a38422aac51d1d8d153630291688a971814b694543998e069a087c2e1021d14f63fb90408a6b2c8c05a44ed89da0432298c603263d09463fa82508a5317fc82c4527a85208aa291d53703a9147ea6c822a8a3755fc0824515a92e02d2284d34f04e113fe96b823a89e7468411544e79e3602d226cced1034d095612a806e815302a413c44bf8e1a0c5a197cf3b0652132c197833513ea12fc525821d803a198410e44bf9e76132c18b84bf0e19132e79d832914460cec4f884d90996289400e80f70cc2334410e96651cd513660f38f3a89970cbc19d89f101563cec19480f719a112fe79d8329065e0cd44fa80ab0cb65bfa10ec1e701ee455410e91b91be912de519822b065e2962257c7a30fb112960ba833b0baa472c21d4029863e0d041a4883a80030004014429980020a62241c0010ea111f60008c0e88f7000466442c980020b2222fc00118251166000919e862b000418a40b7800202da005c001001511560008b7088970004a53440b80024202200c0012b1d0f860008acc87a3000449043b580025bb21d7c0012a5d0ea600092fa87430004a6e43998002390a1c8c00127e50e2e000941886db00049fb4369800250421b2c00127a50d66000942086a700049c6435180024d821a6c00127790d1e0009384861300045e8420f8002083a176c00121cd008e000802285bf000477042cd80023ada15cc0011dc50a9e0008eb8853b00047cb429b80020da214bc001103909e60008a1a84e30004540425b8002295a121c001104508ee0008a928473000454c42378002206a116c001103d08ae0008a9e842700044124211800214c20eac001146106a60008a02834f000454541a1800219da0cace551dee213a09bca330abe28a2095c3bf02e6352208cc6bf2aa901f60869083166650ac284403b800204dc381812b062218140138119090601bc03e8b07074600ec54f8f31019a3e443da403b9246046401d8a68826b14f4079403b890602b409b870302560c443028027023201bc03e803b0c72190c58383a30f823a5a095c001026e1c0c30286990232120c09a812b001e06847948f090c86196c9de81a71e0625244328bc5085606545238a8d143a269c5194195970a01f401d906f16b628f40ca8a28834f000403e8a9f148a3cc40668f91112904de24186cd026e358c3a4925f0b9a342458d41a5867614645cd4159a40638a451e41378c0a1c0c31c87030e9235aa09ac001023204d4b238a5682331c0c08c87f50d922384415813707c205645b641378fea23840d286c902321c0c03e813707d209ac13289ed188a4a420d2c6c90fea04643818c3b0f8a465480a81598fd612a492e4135ac8e04d43028703160104d609a8483015a3c0a09ac07d0906293ca11806f1292236403e803b13a614da095c7031099040e0008a66819b000403e803b181e01bc54f8f310a6d031699195ba8187000454f87730b2202b428740bd81b20ea203fc41f05b602f4a1e80bd00fa017c20f80c3052e2b4437291210bbe176c14984f500fe0d14598407f817a01fc03e805f083e030c14b8ad10dca448440285df0bb60b6c06293d7219e) (ReplayFast.packedGroup 6 0x96c2ad85610f96271441483a313be04ec1ff816d0e1a1f6c151886c822b09c404b80b50b2a08ec35786ad0d460454113808911b24112113c0b50df609c42ca825b0f3e0ffc57189db0ac205cc29d88d911fe1df208ac23b012e02d437d86f30c160ed4085810504e2165412d879f0a9a1abc35686a301d6089c1fa83ff173e2b8c0ea82a3114a276c2b081730772045429b88ef11e622bc41b8d1317fd089e13880b50b2a1a841c887d912d625cc46c8837044e3e4c4e2422784b6075411382a383aa0bb418b8278844f16545f3882913be115c48c8536821709c404b80b50b2a096c11d879f0d5e1ab41fd822712d6241c3ed87630df619ec17a837d070a2a9c0854227812e02d4138859504761ab435782e7123623643cf86830a6e089c2b082a30a7d0b9e46c85950df60e042b082e687031e7c37d853b01e203bc01242f5917e22846b382e781120a8e414810b81e2277a070c2e70209025e30583b50a9a1a843fa8d8d199e1b940b180050b4e040a038ca0102ea29fa018cd1d14c9006e08586a100c20fcc01882f507ea10546828425083e1c748b585e70c620e04056801b152229fc52a8a4323462a245328587090628647818eb30672251c4a98071118e20dc04b91810b0a0a8c219401b85ea018408580311a0a1c74070801b1f4e298a00dc41f1482341438e916b14fa10545298381015a0fd416983f3150e191435c86b71e06164c4a4894f128e236441988c71ace161441480a1107a4c5c66f8a17067247b44ff801b068a343c24340e180c2042c01882f5082a341438e86a1084a18c426985bf1dca0382269c6a300c2042c01882f507021054682871d22d60fd42698a51142a29ec19c91ed13fa02b46bb83a31dad0e0635084151a0a1094318823b070208e2318c9c30fea18c447d82c68703341438e86a3034e3e9c08142f58062042c2698ccf07020bd42a6c23b04721a8c0d343818fee0e0217ac06105a600c408586a105ea181c0f6947f063e519c4ea92550f96271417d8531a59a06aa17ac0310d42018408584d30b760b4c056931d199e120c1f9810d0ede030c2cd825f06521e044a889050a9a14c4241878112a2254c41b8905128e231c4a78d7f1292236408687730f56164c8b680a1010a03ac34a9607142e294c4ff867d21e6153c17a956f11891a5624187ab0f4a1a8c35486a70a7229444fe8a151bd6158417a88c48a9b02b45488a7f151229543388a010d5e1ab40ba956f023b04742ea4531961229f2269c06100620b6678b8cfe8063042c030803105b22e341c087ed0fd64f3c38e8cff29e237c408642d99a0a1c7466f8b7b0d424f3c06c85a714d100c6085806100621f8c16c83028627235c269430385a61b1a16cc41507ea17fc9e780d910022a0c06180d9140a296403f8a47152a4f3c1da8a8d00de0fcc4e18ed509e6287404b92888187181c169834529e6334416c4031821601fc03082d307e64c7418185ff076a4f3c06c84f31c822a34559872310061c244008a95148e149c54186af0d5a25244a389510fe2164c46c88c7120a359c06180310142237c190834500a10c0e030810b06061c2431c864f0cb203645344303860607b45bd93ce860701fc35082d30ede519c08687f124aa1c249e78531038a37e496692bc846b08ec352823882170184302871321e21a8457b87130c0a00ec08580671ad6107c0138b9f0469019e30287130d322bdc16983f30ede0c0c6828c7b092a019ca3343038c0a2bdcb4d8864846b084c1d4941717c9042e35086050e261a6457b803b05a6105c75f93572646047c0028ad12d36496c666864104ca0c4c182406184c228a40308977145d01860308a2b23fe042a117c54d023d074e32985ff03a5042e11786a104c228a495c81d5081a288c5048f3b188e254c41b822f0d42018451585ff0e46098451483f3146649443898af70d32266c0858495094e37e2085c7130e4616ac98883f526ba042c837422f80c228ac0ea8a090c96103479d85ff144628943298c47129e35fc7188cf480c307542068a2304c228a43058645060608d455a8949129e2e146bf8061141257f46d386f30a7a01bc8018a3280c308bc11a81f10a220c0c305872304c228a42068a2303aa0fcc512869514661fdc75f858301aa01849164695956a25245c28bc30c8a1e6c06787b30ac615941de884b110e3a8a117c22f0607182c3918261145257fc35a8302845f08bc0ea43039d7e28ca130c40d144607543b983f30b7a0cbc34a8a25083628ac36686430cb219845598a2f141225244a7894712a60ab45e18b851066231c41b8941146602b48b68747145a1814389800f03b20c0c473860f0f521a84510802701ee107c1cd83a304c226844ce88268d9b10340ea85bd065e1b344a482cc8d9b1a540ea877307e6424c8a08a2c8d8b157436246958d2a1c4c30282cf0d8f1dbc66f810c8d2b1a5420681d5065e106c5168a2f2806075234ac40d03aa16f419786c707e61a542068a2303aa16f419786c712a620dc4a388c70ee60fcc3fa819d171a30dc51089c307ea0e8c0568a0908664b848c0916d05470a8c43446c783aa16f416645858ee631d211ac40d099607520e4c1c90b0a1ba411a41c98392242436e8dd08d8b15845ac42cd859a2e6a34aca3314520e5434a440d882e1034ba98a2e881b07541f980ad072a)) (q (ReplayFast.packedGroup 6 0x33ea06bc2e5016a1d9c17b8d132c0206b406b8a1e84f70b9454b843d0a2a02d43678a6b0a3a11bc13d414d829a48523a8c069021a0a6c4dd474f87464aac2198435093a1d260b78b58894f13ac39390eb0032154c25393428e4f13ac283850b0bbe129c2a846cd8f4216546a1462d8d9a133c2388ddb275d050653e800d15220b943e787730d424d44a508a17068e192c623855b0af2251c4a887a10b2a2d7c4828d4304aa3bdc39385d302821012102c6270c5a190c0d682048e871f0c95387c48e8329f43d68a7a89831bac0228ddb0a0e04cc3e5437f86f214e20f5c3cf0746010c2608271147a28a4aa481d3008613040f58a850ff236ec31541eb808613042c5834b04e202b43b98faf03d625244a388bb16be0dfc1fa87411a4a04323a0c11514bd0dfe3e7837f0fb2358407585911726154a0f5c2711e06190c0f58a5e8a9b47fc22a44c18b161484408818d0a9a12c43e1425596f2095426083cf000e2f7a260cb7904aa15e43e787730f961a842cc87d90fb614bc3a480070e82130454885450e865aaa260c5790f9613ac92486d5020211b426080c713d11d063b985990fb2001c3a48b790af21f2c3a0874f24921b5408089e88e9f3f043ed41278af213ac9248fdd024e1d2e55b850a8e932de42bc84eb0f961a842a987cf0ee61f643ed852f000e04045c892492d562a443a1c645015a3e022b6c56d109223da3a0c3f516f209542bc84eb0ee616443ec87db000e0f3c06384c108da49247e042558af213ac3e7877304861f1c3e183a30e8216443ec876504aa001c197893720d2418475447418f861f1c13985510aa62c84ae0473f8422141a39cc4930aa11cbe70f840903da0c7c193834b015d1c7e25484988e3b027429486551af611c4022908303c2217a38dd3a3257d1c5e3b5860927a11c469d2876d29511c0e248869c8def040478081088ddf45ec34b46dd8c0e364a369c493018d1b362ff8d1a81cb004430283110d2e124c24880c7000a4abc07246c78df2277a2bec6050e2a15f235cc6972d5e124402245cf8faa50b42e7454b800a4aec2a542af8df20aba15fc18d0dce204415f86eb0962153235bc47d2cfd0afe15f82732a711ab635d88288d53124c2d2855087970f2c1e6930c8ca7251c5af85950abe25522bec4930d2d15364088dd90bf911b608080188453251c5af894917861dcc6758c892705074e17283330151072603f8a4681075c44081400d8d4200340e4854d046a08ac04181030bfe074c3299696810707242a6823504560034350805f020615f42ff8b410ca650d48ff81ed0c5211b411480f70d520414a0492ab01060e7a354c39106d61a841ac973d202a37643e5457d820607242a682350456003435081d28ae715cc2be46a78a225de422546738212154a135c4e30eb61d541358673058d0ed63868e0323f6001426d97430eb107260e483b50d2b193c30141c98d420724660800c8d070d14b1f41c9801a160c1da81c9020515d616d91150a7115c62b88575008919f62d285f48cf70fd45d046318b22154a301c0f70bfe33743b7457f8f3e24f22bec6670aa1134e386884c8503180c6e24171850205c2267c5ff0caa39b2243c1170fb1003600681a708f71514081445787460eec3e5822a884b13aca0440ed8afe03b21ffc199037e0a6c18943b98bfe051c121864f19ba50221c2cb5f03290e061a583df12fe07ca17cc59512010b9e6708e2e82c713ac875850b0a0e11bc108416184660422076c57d0089025e3e287c30afa2db2025c33103510036305854d076a2e2c30583b5012e1534350804b01da02d412d810507f615e43e583a309d608ec3cf860b04e20b9c099837d05ea14140b0855301d64eec887815b17be25ac4b988bb106e0e2c04d800c82c313042da8133016a096c08283fb04e205840b1839117be25cc41b800d0136036c06e8dbd1076196c629400d8746096c0d4800d180e075419482f906410df62a8945f00310bd67798ea727b2154a173c0b504b615e43e583a309d608ec285850704ee0064094910f072215e4275801901d611ec08283fb0f3e09c4297896b12e64d6445d883707164c5c061859b03520ca460342779de6129c55b947b0aa6548c79181291b7903b62bc87cb074613ac4e292ab01da06a408a8102844f181c04f41158a4a2eea076c25b01da0fd408a417385b6042a08ac2db0af213ac085d4090c0e0424079d63b0dca154a076c1d504e208ec05a879f1f79012e12d860b076a08ec04b80b50a9a1abc35682710b2a042c08a80ed07fa1f6c4b8890501e6089c0b980b50b2a096c1fe87db12d623640798973106e08ec3cf81a904ee0014082825b075e122405581d500960ca4176832504f2077c69e8c32844f09c405a859504b60ff43ed896b11b225cc41b8971120a04143cf805d044e06a424481d500960bb425f827880972f9c42488790095089e12d827102e702c40b6c175054e1742079c0b50b2a0ff43ed896b11b208ec3cf8561109221e42b0804b809603cc29f40ed822a182c1da810b020a09c404b80b50b2a096c11d879f0a9a1abc35686a30d4205b4113817301da0ffc41688df04e202d41c884cf17a903b612d827102e602d42ca87db12d625c446c89050ba6187413880b50b2a03b429c42278d4205b42ca825b1052277c1ff87db12e2241457c416d8b2a) (q (ReplayFast.packedGroup 6 0x11667da8d6087db0c0453543a78c86115471d803086030c041d3414f8f9601043e38ed7029e11642ac8242874f294c7758a54829f1f2c0208c4b01e2053c0d08cdc860316746b08da1289e3bac521414f8f9601047f5813da172142a060c09b0a4231aa020cb99027900de01b80410485020e13d825b01064f2c06083d50f7a040c033814e85fb55c4285414fa02a4f2c3df811d035211ac1ea810507ce0f941d182d3016a053c13882258a3a17a4599850d05fa07b4189414f87f61e8c24c411d81361c82060c0832796096c08180c10b06307475f851d0f9649247ee8239016a2ccca7586a10daa02743048efb09d60b7413c848313c2469437980d58d3e5a6c24a40c181060b4c12d827b018203d406a84ed15f903560d382d3236e08e476b81a904e205d43e592490d421b5c04e830b060e06b41a18fe308fa09e42418c8b03a20ab430c85b7020a1d7c42392c08183020c9e582430d921f2c051c4ed15a5020e12d823b0106156c2c185791bb609c43d283e51dae06a40ba847d054e1ca2041c0a3001a096c0608239010640541f283e700ca040c28e846b0bd2143427582fd01aa0ba405a82790906309c8d24065a02a0f5478b86e308e201946f6850a810708e411d8ae1016a020c0d3814f0a3a2ccc1c8811d020a0fec749827903b706f4a36414f834e2b8405a8c270472003411d84550722047408283fb1a5a3a4c3a6411d834e2b8405a8c2704761e7c11c80f104f2594c749893107ea246cabd91dc81e30b4c1a192f681073c5c04140c19896028e051809b06023b5a051c271001a08ec12d827b035205d408e823901820e8c1ea810507da02d423e82a707e603d40d38f9f03b609e42418f591f961d8446988cd074e089486080f10146053a0edc27b04b609c40d4811d01820f541f680b50b7e040a060c103023a08e4138825b035205d4006823b04f61d4c1f980f50f96069c23e82a7052604147cf875b04f2120c7ac81db010e1d841d392c111a2234c43782250182028c86043a787f20e9c8608fcb044a234a3b0c5d5126a369a0edcf59055a120c3e5817505a619b418586eb035a322c24e846b0a161d7c96088d111a6224c11281db22651d7e1fa94670fe21bcc68883a71ce91d6e08e81030b7e1d4a149c61915be107c71a82931cbd1d4e12187c68e9b25b413c890f10b10fb608283a3184e301c4668b5f0b320fb208ec1a904e208ec12d827b236e02d43cf811d07460f5408283fb0933582c603411d8082069c8db80b50e4609c412d81a902ea08ec16987cb17821b7c088809d06160c1c1a1827913c20e4423e82a7023a04148cb934d0e9a126208ecda112de25c4112890521e6047224cc4692e5a040424c8557098d11667f584588c2712441be4301860240522e4d571061510a62488018870f392c83643018e42040a07ad3491e2e04f407a85c9013a2e44a9187cb08e237b2020c6d926923c5ca91813d01ea1f2c020804306023c3a160c9f70676292a13dc329085209ec4e082d30582184c2c582e9070e1224343c2d31bea334412f866116e912262c58211051e2cca1c3c3870e7d09ee16082d306525c1404d8ed704f60ba40de94f3010a054406f820b0bb909ee309858b01361c8421482c1156212244e58687236e1d4c52580ad0672284c505859907f609ea3a9ca5b0672287a3a3c4eb06460c7c05083f5168629aa390c46b1b451a1e3098ab105a6026c19489af09ff06846f142c18c26010c21482d30652160c62582c12e0a026c02a8521040641b40d68c8b09061434275831f096a11ac1fa8dc909fe356452844ff8c2a29ac920890a858313fc62585830c26010c02084290652270417485e90e4206b40e582c10d0e1154288833b24de2942390c6130082010c194842913820ba42f4802118960b4c8e246878852184c02080430652270417485e913ed13fe62585830c26010421482d306523b5c1829249035a13fc4e081cb037a2ccc28886870676280477889fc8d0f29547788a508c2710a41698329202a3b5c1838305013a01140e389c08ab302745e0444785a60ba43b7442984b6040c2148279066e06a4b82809b1dae149413790151bb65432214c3290206260c6ed8e6505a60ba41c3828f21050e1e183850b08d64052174c10d1c960a3e0ef88d6842f077c6928323042e057c147842884f71e8c342420f89d615e4836955f04860e6496884b52a6907ae0c68521088d0776204818d1bba14844cb844705863c64a72405d85ca077452d851500b9077654784eb0f4a19e405a810d0ee6077477c8aa3273e287c0f5895f00da1974524894915660ca40ef81fe83d71dcc4878bb910aa18441748ab283bb2a3c05a82e509d61dcc5c58a9d03ba2924b008b250e8e251c1a985130a2e2acc2c19161140e07ac5b641dd951e02d45c58a9d0d464e7c576405d951e02d427587a50ee62acc4a488e71786251c4638b850cf2184c02e8d33143d01761729601151e50bc08681df151e13ac33c80b50eda1da40ee81ab04f64aac1c38d25064e0d3c05090fb015e161402e9731150a3d842ac8721041d184e77c8ac5154509ee086810f1a51035e28e8583021a1db43b480b5152e09ec5478ab512922f0c06b87cb0d42184c7fd81ad143e078433081ab0d0e18ea06bcbc5016a0b9408684eb0ee60e8c06b80870a1a11ac9558a492c02) (ReplayFast.packedGroup 6 0x1c627585530cfa4d0a033c4eb0b064aac2538b21209e423c00c4065a1d6154a01bc27b010600dc80a83e507ce162c03280670136047403891b701120b4cb828345015e028422a834d0f02251c46383f30b0a297a057c3210646109c64581930416037a044c0c11b9101c601b90150b16019c08e8a4b006e40542c5808300ce04741f283d504f601c41a682d3068a2e6c4a38b5f118e02bc9e5824301121a7c1fa80d502fe0c82057c27b010600dc80a858b00ce0474038834d1736251c463834505a60f543b980af0dc60fd47c780d5950a0fec51e40af80ce0d14b828071006e40542c5811d013601941f383d509d6083c0cf850b0dbe09dc33e855102a2443c3728dd301be0c941058eda81131b542c584eb0922154400c86e502ba1c149764071806e40542c5808300ce047404d806507aa0e8c3b9827b0a4241b41c380d501822ccc2868d070eda330476d8ab72e0a0d140cc960d01d20c7c103816707ea21b41804067806e022405791b7202a162c03283d5010609ec153807100ce2e6c4a48bc314a229546538a5280e300dc044901507aa01c4033c6d500cd01c6041827b006e022405782a7202a162c03291b7027a05ec3c089491786056c1ea82e50036089412280710712329cb03424584f6020c01b83d5202a162c032808907e646dc057813d02f60a9c3c0815b05ca006c112895112a620dc4828947118e12741d1843b04fa1dcc0a68593128a1754362861c844b179c1538781128e252448d8773147a29f449e83770d0105ee2df848282b7020c01b83a3202a162c0328089236e02bc0bd813d08d6127413d82e512a620dc9ae815b05fa1da40b78a1325c227ba0b7c343088d056e4a9883708660aac9ae8435054e056cb0389fb14f63bc40b781b6827b00dc04480af054e46dc80a858b00ca0e8c041827b08aa1e044a98837027a37ac172801b0b6d05fe0508584827b0d0c24440af85a640542c583e70fee372429e84b509623ffc2f085f90b5616b468285eb1e8a519c057937b0a15022601b83d501061dcc13d817f054e04f41128a5b13ea28dc7e789d3173649ec4a4894711b224f41bc8088844b04f40bf8037202a0a4c153849d07aa0e8c041877304f62e6c4a4894712a2254c11288d916be241441b82cb05ea4f2c122824314922a1439183f72302164c0ba861d0ba90bd65af87730bce0bd45248a850b263e3449e42f58ee63cac1fd83010de61f4c32c8a3d0dbe129209ec037202a0a4c235858b09d604f2149c17f057200dc80a83d50746020c13d8211033e2e6c525894911b20a4c11242dd83da190cb1542258ee6251c4a98b5f106e0b2c6b093350869067e2c584eb029e184c283417f85a600dc80a858b07ce0f940bf846b044905fe6258037202a162c032808304f6067c0bf8a4b089611543c0894911b20a4a165c9f32e9e281a149ca6b048b0ff41fd829e84672a741fd8a4282ff05fc01b419f806e40542c5806508aa12741d1808304f6112c3c0894712a62d7c41b817f02d3066c0cf907f086605a421a419f9ac2281a0b4c1690e91066e6b08a9c82ff405427590b901a905ee53f92e11401056e4a9883708660dd421a414f89d605ec28340d589d6162c2858727096a4b42051c44b08aa1e044a38b5f0ee60fb201bced7006e028c01b87cb24923f7436a809d029e0b4c185830706862784a44860907e61c4c06a414f806e492404e87cb0d921b549e5814f048614746148b3309d60b740cd80f5808212542a5817f027226340ad8df080835a6c7484037829e020c13d803707e646dc07a8ae100824e8c39b8c3d035a067c2ad8741090602b43c0926f12922a1c46c87a50705067e9d1809b023a1f2c33686ea808300dc57080f5236e0fcc04182e500820b4c00d830b060e06b41a18483033e156c1538d8713fa29446b68a7a833f00dc07a91b700820b4c183834306162b84041827b0f8e1f2c3369489054e322c0cf84830f02251c46383f30c821f8c6f880a10b0a1d02020c555006e1f2c570829305a6097c65e810d03da0c4c17f81ab04ce091437292ca806f3b5c36b8ddb0af2156c0a78041046600dc041827b054e0b4cade8d412bda0bd45cd928504860b2c32c87a1054e1dcc4a4894712a223645af89051ac23cac3e985cf0a7224f41bc8a3c8e533a1c79546d7829e010411986d7006e1f2c9a6955d0dc20b4c185830706865224645819f0c751b5e11987528cfb006477985528467160c28e82331666141c28692b508d6312c6474041808215564ea90b8859725244a388d916be0b2a17aca8514b62a3c5038a1f0b263c12165c7a11ac216741fa853901d6349a020c09d0082076e3a98bc10f95070e12a83148083053c041827b0b061474599804102f608cc0e18c4b03b61dcc24187811292251c5e18b5f06020db2119cf172e2105ee27580f186fa0bd42824041829e160c28e8b33274602744e28f61008203c400f817b0aaa1baa0bdc2332b420b2c234950f0012135c33e414f9dae1ca40a78ddb0dae05ec9a485830e9b084403e47299dae053c2c193491bb656f42bc855b04f60ae404189cb0f022544482894911b2297c2c98ed32292581a371c94716be1a7e6b08a6a829f053c57087cb1dae46dc07a869f021a1da41698e8503da06841a183128d3f0b4c3b78cd3073116de22a834d22f9156622584999d0e)))) (q (q (ReplayFast.packedGroup 6 0xcbc5cd894716be04f46b08f2b07ea1bcc7508e1f025a141c2858211156e12b4b6e823d071e021426380a6825b3a8404f8211025a43ac3e6850502ca2adc25696dd047a0e7209ec491003204ce37b81070e090206040810280ef502430382db04761e7c0479785012601dc0d48bc108ae3ef41fa832703de58ea040c08114d503d616d94090c0e501ca79832703de0e72040c001006e0d341978b9b128e2d7c0a880010102142c55b867d0aa2041c0cb8108815f196c36e4081800200dc047821121d6019e33e850480bb040433e850b0a0a0264108404780020d341c88037062a090c02380670af2376c2c6805d2d860994081832f1d0e3cac379860524e901761a6805d0205019e0238001048600dc03396c30f86375456781331e8d019e01b808080bb0cbc5cd8b610601011e0008243062a0d3401b874302060cbc5cd8047128e15e46ed803316be358413382db18cd011e0008243126e142c0478001062a00dc02e857900ce011c081406780ba162c6ed80010422090c01b92ab0e86099c87b90eb1b1501760008211048614147f587c2800300dc2c1800104a22b840a197130f7214f43fb8ebf1baa01143758133025e017460b810d0eda1da46ea97630a420ffc78a81ed0a610176285861b2e6500060008067015e03d402e40af8be2148440685831eee138c2fe818903062f04299931500be1314135405d8002019c2908583198201746354067800202bc03380f58db23da2057c80d0b0614740cf4067806e00047b0806709d602bc070c25b016a03840ea40af80ce13ac2258037065e04f2033c037072200047b08c1d0bce160c033825b016a075408282d1074a0fec0578d310a162adc07a4067889600dc000832f00ce2adc07a813d94d62e6c4a38b5f072200047b08c1d0bce16747da87d8824f0e442ce8dc281eb3d842c1803700321cac7b481290dc20fa2033c0010b06142c02ec5830e56353c7b44047865e1562000c0010a8a019c0868001072200dc02e80b5008e03d406b835881eb00dc0ea8583024e032e0d3823904b608ec6139039009f035c13c404780ba019c27580b5006e075412d80e100ba00dc033810d09d6160c000851d009e011c11f850d08d64aac07a9248809f0e4405a804f12d6246c0d3823925b208ea060c391059627d202ec067000200dc06080cb146a145402e40cb806e043406584ea824f00dc0f681d701af0d3c10e40cb80ca25b45dc82dd1566506c194821c8183019c086800101ee00dc034405d953a2a3c322805d01ad028e0518ab50a862e6a034c76903da0c4c2d8829a80cf160c000851d01ee0e4401b8c2900ce01a4082835904b602d40ea82d10f460e941fd80af0132027c00e834f0bd206ec10b40af83aa021c0d490eb065a0bc44558b5f1ac218c43ec406981ee2bf4000851d18520e4407b9711006e019c04380af00d2027c0f680cb2e2e5a8c66f40af946a296c28a8a8f2c02292409e820680d300dc0348afd060225b45dc832f02622e6a051ca2f140254a463b4069806e2bf40bf40678b0614746149711011e1414235804721d6064a027c59d0f423cacb188c268003040c01b800100ce1da43b684eb021a013c0348a6b00ca25b45dc8071069e077c0df8323063e06ac0559717052a0012034c04f0a42019c0008037014601c44a38b5f00d229aa051c10d0eda1da41a781df037e0c7c95694c92372244c30f821880e300c4a0d406989d61db4795806919ba5d043798350809f019c2758001009e00dc3a8404f94d600dc225804f128e2d7c00083910b060c0479586cf1fba1804379869904ca34247414067800217fc9ac4001806e115400084eb021a028c4a38b5f00cd000600085210b0600dc835850501322adc038837d015e49246ea8472815f0e44057896d0602145410340af88aa2ee4051d427156501c6000808f20d5000622a9273128e2d7c00084eb021a019e5358065842a3caa000c0370002019c6ea847300c9019e2c187cb1fd601960008583006e019451a8a5b0a2a58040338a4880cb0004038806508aa49cc4a38b5f08b1019e1d2906080cb160c01b80670112375456787c308e6142c9a18064811304cc094850b156e0062033c5832d86019c55b81270111019e1be85510bbe141a000c07108aa00dc939894716be019c057810d0146000495540a38146383a057c8a300e1028e1fa869e80cf264c2c18067015e4922038c455006e49cc4a38b5f129201c4122817e80e300dc0b480a309d601c2051c45524e6251c5af839101460c0428a40718b0600dc04085df018201c20b4c455006e49cc4a98837128e231c5af89490896160c11281690f96019c122cbc306da3f04795422589d6043410782251ac20e5c6aa422580ba2a5a107ca35145a3bac51741699bde0b6c2c18037041e0e8c03387bd255624dc24e84b10a1643ac05984e124a617e4299805f2c760fd41978168841f0b6c1078043096a142c87580b32ced083e16d804504ce0e7c875926c84172174045419f89c63ffc2fe812f0e5504f629a813c83274aac70f84c120fa1f2a023d0eb032604cc1eb80b3008d064e924955b007e011a0bfc58309d6141461490eb0cf9056e4a38b5f02a3252446c8d6106d63cac144829e827b0e943b340c18aa243ac3a540af89d611b40808ab701134d0c2a9408389d604cc094867d0a15) (ReplayFast.packedGroup 6 0x1bcc330903904f101a60298001006e011c0ce810d00d21db43b480ad065e2e6c4a388c707e61dcc8b680a1130a02060f6948c80d302b41978b9b12a620dc4a388c7129e35fc4a48bc30ee60dac1f987cf149e29ec53f8a7d1fb609240348645057627ec1b8840703be1d3c30c406580a604340328047033a1da4007871303c2068431c406582060194530406984920d3c57a4065806e0cbc023819d14ca449c5314053806e011c029825b00d200040298047033a08e40d3825b006e01844c288a305b6502420f86072c76527c193979903b20c2424181b3121a2244b8c4053808e0fcc02987a500ca00040568037065e2e6c4a388c700c202242c280a11292228c5438645083e5e6483d8a1680a700040568037065e2e6c4a388c7008e0fcc04080890b0a02844a488d9130a228c1f982db083e37c40294065800202b401b832f1736251c463804707e602040448949033a01943d288a3152101961f9858501421dcc0ce88d9015a261445180650906239c167841f190d01961f98eb3059e0192044c19d11461d02040c001006e0cbc023819d07e619c42c980ad173625245e1898501020b3c3b78afd0c0e092420f83c72c7502061f980778ee6087a034c06106520cac18484f480cb502420f860700a713c4b1d404d8002297a023c0370002011c0328069016a1454b008a49151e013427587a906a6014a026c0372c02145451a8a4914b60e94000804d12922f141788087016a10bc4a98837062a1c8c20081f1150a0d4c06a8bfb074a15e42838525140e05d47cd8bff07ee24ea034c065006e000403484eb01c20e4427587a1172604343b6832f015a01dc5cd883b128e2d7c46387d90a1e0fd40ef859e80d300dc03481d504b6019408283a507f61e8c0008271008e0e4423e883b1b423ef44b581a911760e2c07580e10a4a15e40a780190aa6124c2da94f102ae2af2034c03700020cbc3b98065015a2e6c4a4894716be01a43d081271ac23cac0408f3d146d020614487d30f4223643b98da1022d01a601b8001065e02b45cd894900ca1dcc4a38b5f1176011c4a889052f4215e400080370f56179c0a786750a4a01a43ec87d519d602243798081146e408418b883a810336840ca89f311b623d40ba90f306bd01a62c8839513a652642a983fb2a99019601b800106d60194275810d172601a451a80b514b60c545428353184225244a388c701022a5c3648701062101a6032839100022e4c08684eb0ed21e8403489932c6208fc121896b0d922364b9193c70a7e03ac57d4069806e0004023836b00ca2e4c1c8807709d60434087876903da01a42c48659093618ec72792ab269901a60ea876d019601a203bc4eb0f420cbc0568b9b1292251c46c8b5f1dee121a032c037000201dc28a804d12a620dc4a88905128e231c4a48315150a02d451a836b008e02b403285930102228c54b4081816a1dcc28788d917861e94547903509ce14dc29f89990aba15840a2813480cb02d400080ad150a296c01b8a350f5615e403280f3140e05d416d80b307ea46440408e9e80ef228c06d800108fa069c12d836b008e08ec052896b11b2037403b83fd011f1e7c08b4077814a25b411d879f072221541678391014a25b401b81d504761e7c06e896b11b22394000847d04e2096ca04860700ee0a9c079808f29e6156c69e808480ef5024303823b0f3e355405085370a7e53dc2ad80eb047201dc04240dd92e620dc4b88905000211f4138803703aa096c3d5857901e606a4153832d02ea0b6c05983f51d3e2f9c04040a584761e7c000847d072209c401b825b06d63bdc3ec87d51caa0fd43798c2710a60b6ca04860710ce02cca0385570216238c0528511054e5b84079808f29e6121438f8e2b08f203d2052cd550142029418b832101620a6a06dc0dd01b5042e46c811681bb000401b832f015a056c5cd40db8002011c2bc80f301ba00dc19787730f5602b40328b9b1292251c4a88953178a2d7c482883701b6042c16d80b307ea1f6429793a122ca0d74b038081876e0202079c525022a141c955809903b502ce06e8579006e04b495583d908d6045428590eb016603ca096c57903b604041cd40db8002019408580dd006e3aa406d40dd8af2264c12186c901ba1f2a06dc57901b62f7a085c57900023ebc3ec80db87ea036a06ec13d2555036e16d88a3021501962bc80370b22154c08081db07ae4aac2358bb2808f29ac0818001008e0434275834d006e0cbc5cd894716be0192053cbb9156902062e890f30ad9011e01b8001069a020402380a7016a1454b008a4901ab1ea402940a7808e0204000834d006e03841978498811303545274047808e029c53540478af202040238001069a0e4401b88e10d921f2c1d18dd501120fa46de826504de11cc2858505010e084406d80dd013e18245728745044220ec9d9810514420cbc65840a7820600040408579029e08442f38047069a0e4401b832f173625244a38bc316be029c2858ab70cfa15440ae85912dbe1f6418b945710764ecc4e58614814f00dc000832f0af2053c1c8850101322f040538dc3044e371c14140a78af20e54a4c82d1050502065358103010215e43d08ddb07ae156c000834d006e0cbc5cd8e8712923cac6b088d90fa60fd42ba4081808e000401b80810d921f2c95583d9020604f42ab8a6b069a)) (q (ReplayFast.packedGroup 6 0x25c3b9807709b227f45158c77128e2d7c0dd8077012e1dcc053883b01fa28fa053c0010692050a03bc0970ee6029c03b81db0372528441d93b32f25076e000809700ee076c32280ad1e06251c5af844904a9076e4fd8a29066a1d0203bc077065206e40a1c1e70c0a235c086935880ef01dc05380970ee62ad44a38b5f118e050c41d89f30a32001c04b82550ee6000421594991dee10141b8816989d65e820a1c077012e2ad44a38b5f04aa0fd40a0c419000101de05380970ee628f45149549107627ec085821102d20cd403b8ab4814f029c0eb81b8814f025c000840905b61cc411180fd014e2ad44a48bc303ae06fc0a095b50a3244244ff4141956a251c4638b5f0c8a089404b81bf156a251c5af800112ea1dcc21594090c0e04240a18fab02824e7a0ebce090001029e53e8faf13f6411c5148b27066a029c48e40fd85b600044ba8409079e383c7318ddb01fa49220e1c14b0b0906ae3c0894716be06aa0dfcab51292246c96c8a1683772a1c0d5d38319d502ce2bc80b2832f1ce42a98107000902ce00083cf032e49240598666832f00041e787cb249211b4249868d1c3e031c39841839402146453f41698af213ac2828507156e0df204bc169032e060c28880011022160c04b81ab037606341a58f6f0bfa12f4bd1853300b600520ddc165026206e6a7380a88357060c28881ab0b061444000819d089506ae2c1800110220afc3e140758002204403a41a58f4210ac2ce864d1ac23bdc1fa8405240e0dba0cfc10b14c9065e21e8000830700044bc818283271524781418382ca025c000843d1022160c4f285e70ee610ac0c181970a3a06740c98a1f1f1258045478d751469064e24181931e062d84107419d81ee16c499797851a0d065e22a8f03012e000421e894716be09144a441938ee60dbca508a3f22ea3bc20c1c165012e000421e88110b0627942f38773153a290c51782d10b3a40c449e80a1128e03dc99781d3137105fe2418a891432183c589848082d325e400041658002160c73b4097800220442c189e5087a13ac04b89791f5209ccb0e8b6d06fa469a0adc2d3068649f207dc70101ee03ea0a8c6af1cf5051e527833b067227ec50980c31c05013e0278102828b190c5f08482828728b4b9f8a28826b09fcaa5412d8cb621aa093d50f0aa5045608385a90aa5043e6f18666821718142d840fb95fa337c333404f84b60cb4176804f0351036e25080da81eb193420240f3a8ae45fa075cf2504f103862d4800481b720c439d40d58f462aaa065c67921da3a0c0f381a081670404aad408981f61bf2040c94716be5442029c6670ce5011e37983168003011c2a28000809b0fec1d282d105de4b7c45582a116be275c3ac40018206011c2a28a4b008e1514023800100a600de3009089001e03dcba04001809a014c01b806100020204023803700a6000419785ff0ede0b3c05683f30112298a043c6010d9e0c44b87810d1bb6021a040c10d015a30844a388c70101021e30086cf0f960e8c95584710a16021c1024053808e014c052c545149501a6056872880a700dc000832f0ee6011c2a285ff00d21b6467090e10c9e06b402980a51472325c41d8bc5099e0a042f191c91292376c0498fbf1735029602380010771014e023854500a5022e684863e80d300dc000832f0ee6011c30583150486051c51c83fb00a60b441d2860d14be070c4b68973115e2ee441b8c9705e2094c0d28be70372221c431808a80a700dc5124047806e011c030806904b6014c195832d04f206a44e180d480a7011c034800100a61fd46c687092eba16d44e184bd05c6040a029c00100d200dc023806104b6014c08280cb119e24c447f8891034e08e406d88b1014a0384059827919225c62070c1b30612003a052c91f1222069c12d823904765a34052827881b7096c08283a5047203740d383f3134e0c2400780da81bb0fdc80740db834e0b4412d83a505de06d44d3827905e211f411c827117f6038406d83e101ae06a41538175049d036e006847d047209c412d80dd01b5038611c90c10206220406b81a881bb1cf421686c50ba5036e138825b1d3e06a406ac0d70205032e01b804700c201a412d8053020a069c0008bc3178a246c4d382790612270c00780a587e608e40d3800d047602941f085871b665e64a788e150cad0296006860e80d300dc000832f0ee6014c023806107e601a451f87a905a202b47a64069808e01a401b8001065e1dcc0298061015a2e6c4a480a5146e3f3c79e40a5814a1dcc03083f3015a2e6c4a4894f128e2f1441988c7019603543d48f3c81ab1c4c040810d15fa003c9a581d927665c6450540cb8076290c4d38a190167079c00740a580761dcc1f995491fc234d453f407780ee2522044c773173645044a4406980a600dc000832f008e01840348088810303dc303877307e645b405081e9010102260568b9b128e1dcc51f8b25150d01a601b8001015a014c023806100d21fd46c689c3171a341425e82e3065e2e6c4a485e70ee6239c1688a3880d300dc000832f015a2e6c4a3877300a6011c03080690c8a0192034c03700020cbc0568053008e01845cd89470ee601942f3912714820b44759406594862c94548405380ca014c08680470e26191a032c053008e01a411d819d0472069c12d8065021a00dc0308cdf1bc6) (q (ReplayFast.packedGroup 6 0x1743b981d5034e002c13c83310722002c02e877304f206cc05982390ec600043fc82c9053a0e8c6dc910880bb0174000897900ba059404381d5034e000402e88110b062794082800b04f206cc21e800d00ee0a72043c0011716021a062c83b1441017602e80b39716000203bcb250861017602e82d900ed017603b805d000f00041c6800705922db42598d1f0ff210543f584c5001653c42ff8df118b9017600380b500ba08ec3cf800d184e09c411c94f903ed01de003800b04f2000424181a700ee1fe468f805703aa06cc059800d0476184448584150fd6131431594f1164a0574229810481673dec0004077800e069c1388239016a0234059800b000207cc1ef80768167001c0ea80b5034e09c40058279047201745f6823a80bb001c00580fd06b1002e000800b00ba0e42005c00b000201d61a48186801747fc0054057800e00041ef82c88017001c0d3823900ea09c400580b500ae0236046823a80af01d40058007016a0004085834d00ae05043b684eb07ea4cbc0508b42811b07dc4b5891b25b101d60038001102201d420b81d5016a0d24bb881e7020a0354168808d0cc216c408580f70c0e309c62683f52f4618fc26184c50fbe15ca053c1850826119a04bc0c708c902360818007800e021c000834100022ce441785970b71021e003800102fa001c0008d1f0ff210543f584c522a6001420b8087063601840e9877329e205742298df102ae16ec08692711bb61bac3e384b5074641841688368810f0004003805d8ff2105400580c50b1e50dc6308d171bba58b2005c0010692347c0f38246800f001c16c800a800f002c04b8007153a0174547407786820b4c0eb81da80bb00040f981ad068250041ef8a851dae027450385191de22a5c38b8acf2492376c13182692e46054a005c007012e002c02e840100ee0174003809708022a7451a81d3143e311c4a388c7000210240058a850bfe5024086837b0b0901768ff800a80531514535400b8052001c54e8a8f146a025c000800b152e1a8c9cf8a1f089e29aa005c007012e002c27580b30802015e000814115fa104ca23934a8017001c54e8a8f0c8a025c0008029015a3c0c4a388c7150a1614050800b25d21002005c00b000100a60038a35140e0cd41038007012e2a1407e840102d228d4503908b128e231c00085850142002e997934b0072104ca2340078002001c014838100ae00a400384eb0af243445328029000e015c275857921a2025c005805d010e00c43b9883b2942282c51094990dea0ccc941405d8af213ac1a3805d1721002e2bc800100163f745b68471092232ea02bc08d012e021c02b80ed014e074c0548a2d015a3eaa076d0471452142479581d32e55015e0038001010e17fc04b86cf05e6015c056864313361a643798192814f001c2a280311f821b32014c029011b001c2a28a6480ef00044ba82db014e04045c8834702c203b2014c007000200a4a00977b03e500a604b800700ee00a42bc800102c625d2014c077012e00a400385450af208440a74077800e151404381b900ee165401480970ee60ae45b54087a3fe001a03bc029012e27ec8238a29066a01a2014c00700021b3c300800b05b2015c4cd80290e0615e47e14029800e1b3c300800b05b2015c4cd86990de60004179864303721b3401440578002326423880f716da2bf42768fdc8053001c16c800b0372025c3b98a2906de01a451e86f3010d002e367862d0001001e000800b1efa001c5448097145e00a42418a19036602b493740298002001c0058097089e2992005c0071512025c0008a01030600a416981f30682002c02b8a1913c20cf40538a430f46320a02bc00100ee00a604b800703062a2451780290906388c50c4029812e001c53f8a01145e422c4a3877300020d2400580290afe2a42014c19f000f000400383df1dae015c04b87730376120c01484d913fa2a1c50a833d035500a604b8001000e07cc0d6805705a606ec4f080a7011a179c24183410ee602b47788a7d0b321a141fa802902ee0c82046ca4113e628f428c8ef080af000400381f307be025c0ef800103e6500416983df250e2b3c924805713c202340e08d4709524b9a0ebc1d703c35e8c7dc4057800207cc02b940083bf06ec0edc34105a6075cbd1815329664c1a0ebc60513c25c8c02094888377000403b8006814f0004204873080ef07cc9599400800f025c3b9800100ee001c05381bb150e076c51f883b0696079c0eb864308aa007416e94ee83b71dcc056938319d625b45dc8e0909063c0a0ddc0a7012e1dcc0008645037620ec0ebc7a3015a3c0c4a38b5f089906ee00380770376075c3b994a114424ecc35181d32295075e00081cf8696070e974947303fd06ee32280070002025c3b98e09148202b4a4c8e72814f001c04b8a7b1fb628a49cf8a1303ae55247d780ad2065001e04b8773000e029c51f883b02162982053c097000e29ec00081bb1c12120a003c0970c8a029c3b980ad1e06251c5af825507ea001c0a0883a800f025c0538645000202b4781894716be09540dd8007118e1dcc2159499039d06ee000842b06d602cc05687a11a96165478186f90d0a251c20288c70385029e32280970ee628a40dd8a3d014e20ea0ddc0970ee6000416d80b3015a3c0c4a38b5f118e06920a1ce0f0211029e0858a5e80ef) (ReplayFast.packedGroup 6 0x158c31a41af805606bc15482f70876082c0bc41df80022944546859d03be159456141df800e1dcc2ce8ef70bae59a20ddc00115122a340dd86431396077c0f98a7a83bf00040f48a8c837700040038a89151a44fc2ad855f14f602e60be8a60809b00040038a89151a1a8406c86790172190c4e5859d030e06dc2718a51009a06ec2518d5f0cbd01365b28a51142a092c0d782c7009a004451f41bb800e167436184fd0aca32d20c3c0010b3a2a3453d80ad0abe360c5cd40b9800e00045448a8d01b21c0430286790d4228543b98ab30c5e25244a78953177228fc5c28bc5106620dc01384fd0d321a5c0dd8a5127c2197c12b855b0abe158c1fa8a7b0d860b6c2a781af0552061c867820905ee2adc28680b9113d06ee0008a8d1566252446c81bb14f6165447841bb8d422a240db8a60832b04dc0ca84e703f6287a0cac1370ee606540dd81df0c86120c32489cb040a16f40f48a0d07763ab44af895912ca243c5dc8b5f118220dc2eb820f10fa22941088bff022600b43838178842306d430b420f800e28343b98925040e1674795820d9dee1bf2089c007114a276c5ff85650226167429c42078ee6175c3288ae307fa3aaa102ca1303e738a40f7c47712bd07a60be855b24d636a416189590f2a38120efc007156644fc4a4855b0abe2e14562939f1426283450c817d141d06ee0008319032b04dc0ca81d701b206ec3218f29090506ee00386bf0d821dcc5598949128e2ee45c28b5f09fa20a40dd82570bae10820ddc0070d821afc5598949170a13f442588a9111a251c5af894f106606ec50641d7800213cc0ed419583ae06520edd44d0b95075e00086a109e6120c32489cb0d7e06dc056813f14250656003842b0d4204dc3b98ab31292253c4a38b8510662d7c0ca84fd0d561b0435f807b1096223445488c9125606ec0eb8a130b2a2de42208bac83af28640db8a0e837706cc14282b320cd065600380011566251c5af842b0ee606540dd883b150616545bc8ef70a4e2c720ddc00115361a8453481b7903219640be84e320e649aa0cac00700022a6c5598949128e2d7c46c8773032a20ec541859516f23bdc00381ab8b2a045a0cac0010ab605760be8a688243048409182f682872ff410688ca80df136c0c5806e827f04fc5cd41378002001c51a8a2b146604dc35a80cf156a25244a38bc3170a246c5af87b30746048c0a18195035641bc96c815d145906ae000800714661ad43d986450ee638245108fe503562da431984ae83570004519819f8d6a06020cac001000e251c5af8949170a28cc3b987710ac628847048a232a3a067a0a1c001000e28cc5158137019e1ad455a8949170a1ecc091894716be253c6bf8645146a1dcc50481830286288ca8e8da712f6276c5e985c10329050e0038001146628ac51a813703061ad455a8949170a1ecc1d1891b0ee606ac0628409265a4b640a18a2c8357001c0008a331456060c06786b5156a25245c287b3178619142de81808307001c06786b5156a25245c287b30246251c5af87730ee2158c0c183c5033f276cbc885d7109d060e55a89491786191490e41378002001c51a8a2b14661dcc51781371446060c3248a09144a444c0f39295145a03640cf8a29059a25245c2951d01f226a465995411442048c1d189db0356088c23441ab800e25244a3891b16be19fc72a8ae2833f00040038a332226036451681e7252a17bc4f885171b5e39a44a483a320de246c63c8468830700040038137144628bc51a8a2b14662acc4a48bc3170a54740c181f1222628b44d48cab1966546409181b6830704dc5118a3514561dcc0c180c5033e1dec00084eb1466228c06c419f8002001c559894716be1dcc5148e5512922e1451985950d9a488c0c9cef70111060e0008007156625245c28bc3128e04dc51a8a2b146616f40c1913f0f66060400081231466288ca8e856310522d7c3b9859d0461060e0008a33026e1a840c180d8830f138c32c94b4830728bc51281778e0218142718659296a1a6209bca2f145601d450486490002001c5598949170a2f0c2158a2f146a28ac5198773141205dc41d8a29018a550416d8409026e44fc3d98e290ad20e8c1e2839b02a204cc51641378002001c51986a101b2181438080e5004e04dc44d932c82ef00040038a2f146605dc89f855b02fa28920c0c1230c22546412c856a82fb196428e894d28ea007c38685c31c0a0af40024177800228bc40c8a330d4203643808a2509c63daa0b4ce090209059665b866482c7001c76c4161800208ac704957904f1057645186671c1e08fc02093c681b7001c7e980da82af00040e983351c1216c407b81e70216181c90385dd07ea2814503851b1402524c4b58eaa829f382452141418812228c7078666820301d413c40fd8e020392076c3c1036a579206ac00707862e2409087668167000403082d100fe28fa053c0870205025e8488278810f2004384803b0cb214ac271868b0eba1d54991826d186a17ca01ec4f3289a00f203bc01504f101be1e6809680bb000453440578002001c5288a8d01b22b1200ac819058a0d2405384be80170b1432d8c54800f01bc000c05d0166000402b8390800301741c8800b016600044bc8006801701743b98077035202cc0058001010e1fe420b91530696105431581810029021e1c8805c80ef))))) (q (q (q (ReplayFast.packedGroup 6 0x453f8a9b0cc202e4302816b0de62f8205cc00101722a6a033c001000e2a6c09b804d14aa0eec01684eb0ade019c22a8ab312922e1403d87b327d6290c3508107822a02ee2be8f1c80cf00b42b7804d14aa014c275813700ce19e405d80f1822a025205dc001000e2a6c3b98a43046601ec4f18d2d119e171c09a808880cf00040038a9b026e013452a83bb00a64f3c0898e688057014c026802d026e00ac03391130171024e3aa90cd0d2d0216380860509d6169c35c8027062215ec2a9809329e2021205cc007015a2e6c4a48bc30ee603640908e6880cf019c039c4eb0ade045425f405189d615bc08a870d0bde147427180510b4a22cc00240678b7a04dc837802f2226001c3b980d90f6639a44ac896516be20dc51c8a4b1f6a298c03988bd1a5a4cdc37d80bb16b901462b784eb024e17d2017c51d09c615bc27581e7222603dc017870d1c0603c4683402f8b525cc42fa402b80a607c4026802d026e00ac017800700022a0c52c87732736149c610894712a2444c16d8b5f120a2a5472a8bdf0faa0fd45718df511b60d3c028402f800204dc016804d00a607c40158a692226196c28e84eb0ade045438686dd0212019a015c001000e29643b98a4728a20b441d289e31a5a36840a4954b02c610d413f8bcf114a0ac4015802f04a6402412640538002001c026802d026e053c5468a89142a29449f08053158a39a44af8965115e2ee441b8ab30c86272c0cb80ad09d6228c2b784eb020e02e20cbca51147e515caa581f9192d014e0008a8d00a605c6116819480a7000454680d90d4228542b7817700a6272c3178a3e829f04dc0a7848303f628620a7c001009a00b409b814f045a05c40a681958d42036430287010d321a5c0c38659219a556443541878d323b043ab828b058d05c60008773009a00b40a7822d1076291c2798ab3128e254448280ad27360b6c5348001000e2d7c3ea86f315062f7c1fa817102f31a8418c41718002196454187550eae1324b3d82b711121754627855b07c65dca0a7c5bd026e075c070815d029e272a0aec007156644fc4a48bc3170a3ab479387b3141a453c61f414f8ade13ac32c80b91246053c083c67d020e042438686072c3d053e003877320de1ecc4af8959177231a4783836481c313acbcd80d880a71c042be80110622038402940b98cb21474009850d003e378c04f404d809a00b409b80b902ba01d4056814f17350576000804d00ea2a6a05cc075017203f40a7c94900f6053a07ecab30146190c00e845481eb25245e18b8503021eca05cc0010ade0652026c001005a04dc3b9804d151a2a2405c883b147e0394000800714f62a343b99383015a2e6c7348949128e0f041e18b8516be36a477b8567000e231c5af864d2cd1039635080fd01b102e62b780b8809b000400381370ee6013407284831536286453f8ab3036625244a7894717862e144198b5f2a123c9c0ae8663050a276c4928441109d03963b9804d107600b409b80f501ca05320aed541229e284a0a6c007015a2e6c4a48b850f662f0c3b981218c2e03ee00382ea81cb001c0568b9b12922e14793894716be2ee43b986a101b21aac35f870101ca28f4a4c8de702d63bdc425892b0df903d60008007009a02b45cd8947118e2d7c3b9883b27363bdc3ec8007085603d201ec001007901360168137009a0004003802d0ade16f427581370ee6120c54d94a314322acc0d9894917862e145e2865d1e4e453c54880ab0d4236a4090856a8157039400894470b52065a026c0070ade16f40be89cb156625245e18b85009a3c9c0558da90f6630fc8a78a0e815703ec06c404d800215bc0ae402d826e01340168a8f0156061c54481251736150c53085ef151104964a48b852226015a055c04d005a2a24547818714c219bc46589fd0de61eba016c04d2b5605345cd80ad015605345cd8ab3009a00b422a811381ae54a2016c0ab029a2e6c0d7804d026e1dcc0168a4b089616741dd812523ea59fc51c83f507d500b600385bd015605345cd81af009a07c409b868f03d22b144af890f042200b488985170bde27fa016c0070ee62b144ac8b5f0bae0eec4b288371182258448f820710fa22940898bff005a05e457f868101761bec03982b102e246120f4c1af009a049688980d8815705345cd81af009a02b45cd8ab30c8607a422a80a3003b0d840928d01003a51dc055825d000907a60dd81e912b22d7c0fe844b0cf635820fec819058a232c65c81430de61c340198eab030a35f20f4c00710321ec43d9855b0746050c44e844a829b06bc02681371292251c5dc8b8516be07a40a680071e4e13f43b98a551d5a095c2eb86bf097505360008b85029a292c1dd9113261505360038f2709fa231c5af877304122b143d8868f0ac608147958d61029a07f2104c6ab040b001c79384fd16be1dcc1028ac50d1e064a102c7730d7e212c495859d000e08343ea41e9835e04dc4a4807b009a01d40a741df8896064e00388c716be1674795864d032506ee32d86a101b21c0491f41af8002013454d81af173629a429380010a2e17bc50241af80022a6c4a38b5f008e3caa0d5c1ab16f1065654d814314d101360008007026e06545468a8f142a01340dd93e11cd202b40008a8d14a23ab44af8bb90ee625645af85d712ca20dc46088af0b7a16746b481af03be) (ReplayFast.packedGroup 6 0x32a01ac0070002294401d8a89151a0f4450a8ab30c5e25244a98a3f170a20dc3d9935d0d420fd4008811e805f0004003802d151a00ac0308773016603640178a8900a200d44a480fd20ae015a028c3d11566252401acb85082e015a017c001151a024451f8f0d14c2021c2a1402d800e00ac03083f30ee600b43228ab512922e14017978f0d6a01ec4a087b30cba0e8c01a8a4f276e38242744035806a305451b939f141a079c27a834f0c3101360008661012a108c1174035882e294a017c02d0056075c01780010e2601aa017c001156a25245e18050805b00ac1f9802d005e00d453f81f314fe0fcc35f80ad027d00d601a802a805f00b401580610ee600bc321804d0146424c000807f1486019418740a3a1260362026c977005500f64af800710a900be00380610ee62acc4a48b8500f619740178a91148630543898a55158a1a84008932315a100d60f7800707e600ec06c80bd1c5223ac9db402f80760244520402d800200ac0308773153600ec54a802d0a4e2e6c4a38b25039100b6000803b152a1dcc0488a47164a251c5cd851714d2021c502402b826e00ac0168a8f000e00045518ab5129201ec5248bc30c8a5e3c52d86b51ff62bb2016c02b0e4604dc016802f007a013401a8605014629ec055816b0de60512055c00714f62acc4a48b8500f6418c05c40a3826e00ac016802f007a01340678ab51292253c4a38bc3170a35fc5af88c7000e1ad43d983c320c61914bc781f10ee602b40cf9541109620a445482b50e7a1cd42e092170d8d00d6391803514f65aac0b54035800e5e3c55a894900f6445c01a8a52809b00f4017802d005604dc02680a301560f840708a3f00f6036c4b580ba81c315bc27580f081b700ac39180ab07c2028c01e802f026e01ec786894901b6150a05dc00707c214742b784eb0d421c9458c8107033a515a055c00701460134016856f007a00bc2758137156625245c2807b147e045405d86a1158a382452840a3800e00b42de802f0056191435a80cf01ea2ad2026c001000e04dc015802d005e00f42de804d0e465aac05583e1150e4f3c617802b0e46028c06dc0fd01ad02ae00080070e464f3c559913f20ea252424f8b8520c630fc9f5404d8002001c39193cf0c8a033c55a894917862e140c093ea807b001c017802d00561c8c09b877307a20dbc5598949170a418c01e804d015629ec05cca3f0cc6001c53d8ab3128e2d7c4a48b850ee6387c9c18ef70fb258c41fa810907360e8c5c487b30ace1a84b34813b017502ae01e8137005600bc35a814c809b000401e813700560f445598723279e01341148a86809b2acc4a48bc31ff606fa01ec02f005a13ac01581370b7a15bc01e8007000218142de83d1156625245c290630e461dcc1b780ab147e045470f944701761a84562913f0f66294461f849d009902ae00380010c0a16f41e88ab312922e148318bc30e461dcc1b786b5019e05743d98c3f093a127c8a7907514161bcc0558e1f009b35bc3788493018e538a01ec001000e0f445598949170a418c5e18723279e4fac4d483c317a65ab483a402f800200ac3918a8d0a3e2ad44a48bc300ce00bc01e8a690002001c302939b009a350a01ec001151a00bc5418513007901a6bd18418805f0004017802b151a2ad44a48bc314d2042c033c00100a31c8c33b402f800200b42b7802b151a2ad44a48bc30e4613ac09b8773143a4f048848115152a05e405d402d805604dc0168067005e02e453d8069015a1be45cd8e8712921dc446c80508173001cbc786b5019e2ad42af8949149e2e1470493b6805f0f445598949170a00bc559894914f61654222402f928200ba033c001005a00ac3918a8d0a3e2a0c55a86cd1292251c37994bd0df22d7c54a806700d729a43028c8c80cf23643b9883b00022a0c028c007035500d67048a40805b00d4015813700a200b45304053800e1aec2b1913e80a316f40174035800229a4016c5bd005604dc0168035005e01449f08a5100561c8c09b877300a6035c0514053800e16744a48947170a2d7c27e90630f661ab41184051826e00ac2de8035005e00b4330801d13fa042c39196ab0f5d00be322802e809b1bcc6464035800200ac5468ab5128e2d7c7758a950c0a16c4016c0070b7a00ac39181370ee60f441b78ab31292251c4a98b8516be20dc01684fd20c600bc50a803515e601ac52893e11342158cbc89668806b001c51f8ab312922e1483184fd128e231c5af894f1afe16f43b9842b006a013489f87b30ac60e8c41488dd099a41d439e86c7054216843ec84092356052c2a18d54809b181439186a10d7600444ed882911ba13347c3884f0276511c0028fc5004e123ca724035928e2d7c4a78d7f0e461dcc54396ab19d645fc06d85a1080900be0038ab312922e1483184fd129e35fc5e1978f0d6a033c2b1884b105222a446e84cd0c2223e439e81b3055d00b60008a8d00560f440ed402b80562a7481a8001005600bc5478a9d154600b409b8773143e139c9a381b3075a25245e1861101ca05c2017c02b14d60004003802d0ade00ac54e8aa3005e444c2f7814300a20364503906f20b500be000802d0ade00ac5478a9d154604dc50f817d14b6038401a402b805a04dc026805300562a240178a7b14a20494610402f94c20144017402b80a604dc015806714ca)) (q (ReplayFast.packedGroup 6 0x1dc12d804704f206cc794800d19ca0532023c02701ea069c0ea807704b61c8c1d08065020a025c8898073001a05342ce895916be011c09f4077812e009c03a881900ed008e01381d5034e03d4011825b011e033611c86b502c9023e01380f5034e0754011825b012e023c13c82150d4200340bb8102811f009c04b802301ea069c0ea80b504b60e843918065020a444c006823b029a19744ac896b118201cc2ce8d61041e023a032c2d100f60fec467896b230a04f45cb8163179e09fc0d981b51855008e2158027016a07540d380f50046003411d80ed0cba24c44b580650472309c67587350b4605c442788a5102a08ba032c02703aa069c07a823b001a0194082807504f206cca8495e512160e8c56a8135044601b62048d3a80cb075407a82d1007a01b2011c027016a0754011806500d203d40d382391c1209e40d9836b0b3a1ad4308890b16be23046b0806f841e045a034c6050849019601380f5034e075405a802304720414168803d2915015e275856f0d5201a2011c027012e075440c80570b3a0194011810500de01de015810280df1c0440c82c50cb646cc3ae806f1885008e0ea80f5076259fc011807680cb1c0440c81a701ea1a840dd81b704f23b6c0d98065020a00446f082a10e02206439186791d0607740ec844b0402064c4474057812e009c0ea81a701ea015c08283b1019a57940d98100819b1c0430281a701ea1a840dd869904f2088c4da8023115622e4a7440578ade015a032c1b300f606c4011889112d61594257813d00ca168414389de812f009c13880f500a20fcc2af8097019a048601d86050e26051204bc02704e203d402883f30abe069c04b80cd810a08ca04bc0f507e6157c01d817d0471024e1f9808d928202164ac88c1019901461c88027034e0144042825b016a03d40ea82390cca25645af821708fa04fc3798c2706123a0a042c39100a203f401380f50742096c13881d5010a009c0d380b500a203f407a825b03aa11f46d0813f020a1bcc049814d12be243c18b8096810b25ac5c2807b047a021c32f810504761a842af808d1c3e0212049c6a1001a023430291130cb2061a046c7010c0a004434b8093219a04b2028c027016a07540d380f508fa0e4404680510472120c35a80fb82d203d4072c3b1089259fa028c027072211f405a827103aa069c07a8265020a0394028823b01f625b44b5890f170a048411e40fb804e09c405a847d07220754132810501ca03ec4af890f03aa069c03a809681f70e4405a847d01ea09c4132810503aa0394028823b0a5e0fd40d38c631c52156c2758172811b009c05a827103aa069c07d8239024e0234138813b12be058411c413b81ea08e435a80871c520e8c0a0412784720e4423e80b503aa03d4082835900f625ac675813f03ce262411d40fb804e0e4423e80b504e207540d380f504ca04140728051047603ec4af890f2a12040207dc1a703aa03d40728051047608f4093896d12d6243c07d8caa824f03d40ea80e500a208ec714823d074604fc422813b265a1cbc084405184c625645af811303f60fd408684f700a1039639181a701ea1aac072855f024e2364450896b12c6083c09f866300ca249a132c0751075098e6d48e290ab6015a003c00706fd0976003838484b3001c3294255800e2fe2129c00709f9000600084b684a3001c342412b800e04aa08cc0070231033600080cc80ff000403f4079800201e2069c00701a5047e000811e81930004064424f800e118a126c00711a909260038b1c848f0004ab04245800259b2121c0010a5908f6000845e846f001c6a44233800e26a2118c007227d02de00080b6845f001c15a422d80023292115c007231d08a60008e40844f000493c4225800e3952110c0012979087e0038e96843b001c6cb4219800e5e4210bc007180108560038fec84270004bb94211800e2e22107c0071ded083600085268417000474e4209800217b2102c00127c907f6000851e83f7001cb1841f9800e56ba0f9c001075107a6000939a83b7000433b41d780024f3a0e4c001293506fe00393ea835f0004a2841ab80024f8a0cfc00109dd065e00084f2830b001c8df4117800e045a0c0c007241905f600391e682f3001c5604171800e3f4a0aec00720c5053e0038e68829b001c562414b800e27aa0a4c0071631050e0038bde827f001c3ea413d800e1f5a09bc001052d04d60038680824f001c29b412580022a52089c0070fb1041e000823681fb000411640f5800208aa078c00114b103860008a3281b7000410940cf80022812065c001153502f60008a828177000455140b9800e14ea059c00107dd02ae0008a8c814700043734095800e1ec2043c0070f6501ae0008a1c80cb1b045db406180022a347148a7a80af13ac09980510da60062028c04d02664abc697404d8aee04f201ac00708562c742ad842929c900be003895a805b001c360921d0f6500ae28e865909c605f40db926b04e609b43ae870d030a24e2013c02b006a18143898b010002001c016802b006a1c4c30283f3151a00bc53d855f00c22e2489f83a307624f843508a3f081e009c69740358002001c01583f3005a2a340178a7b0abe07bc4d4402f800200b4546802b00c200bc60a86050e264f8401a804d16022aca026c001151a3054389803b00c2252403d8a3f009a) (q (ReplayFast.packedGroup 6 0x7412d81d5034e1ad43328961123e00a4090823b0cae1bcc0684029804e03d400e81d5034e096c00080cc8047008c01486430c0500a601187cf0722000401391ff00560d6416d85ff003a0404301876f2e82043427c823f2dc6188423480350d39008e01387cf0722000411c80970046115416f8643090600a4082801d004e096c000823903aa03d40d3866512b22d7c28e87cf026e035c184802f07ea0ebc20e8d610b4a135c0c7402f81ee000400e80d7048e01241cd90790192341c31e4029803a009c12d80010472075407a81a70cca259441b86b50f9e0e4401183fb0052484a015c02701ea00740008c2701a5009e00e8027099603b4013c027003a0cbc01c40298e5a4612013c01d065e009c2a2802f005600a4535403584161252015c035005e007419780270a8a0004015894923fe01c2015c01d065e009c0158b8500f647f45248037148100d600e832f004e151409a402f803a0cbc0138545005e000409a803500560eec00e832f0ee62acc1088949128e254c2b28b8516be20dc0ae816304320092017c01d065e009c000854509d600bc01ad1ff006100be00e832f004e04041f9802b07761dcc0008ab3042225244a3895317722e1403d802f16be20dc5218a490d761af435282570432058ca27811515fa15ac16780d48057007419780a5004d00a600e807f083e0fcc031810d0c8e383c57d8719041604a424a802a803b014420b801d016a014401481d5006a012c02b8278806b0e4400080290652007401a801d016a01440ea805780ca040a028c01d0206151400e8271000208e407a81a70126007407a80010472069c35a802903aa02d41c8847d00a2012c07d827880a30074081801d072200a40008329089e00d60e18358805300a420b8034807b10549034035803a11ec04b40298722007423d801d000208e401183d1005202d40ea806508a900a6028847b003b007420b8034803b000400e80e10052055c02e4039811e009a014c001003a00e40cf82db019602ec0358c47128e009c07080350a8a044c080844b027900760008029003a28d40ab8a6a803b00a401e801d0836289451581b9015200045178329025a00d419480570b3a1ad43258773054a01cc4b580991ac2277c062895f12b2243c4608e7b01ca159407780b881cb20a42b18007800e0612062c0010bf6021c2b1836280e700d419480570d6a192c2de800117862e14a9e85fb0aca158c41488dd099a184443d81f51ac2355c39e40578ade03dc0f085a509ae309200eca25006a198407b851d003a481c997819d13e20fd4050856f0a2e2d0a01ec029000200d43b9815703a638248ff8a65007a015c2ce8e0914c228e435a80e4807b00040eb87731472335c168803c805300a4013841b004e151408d8039018a01cc2258b9b128e0b6c09e4047918e2d7c3b98a0103361674023411b8072009c2a2810100021dcc1b78a38805300a401341138a4206341a5863703fe0f2c0f6810c80e700043b9836f00e5031606280ed82762892062c0390002031454e8a1f0c9618bc0e78a48818b1dcc000803906de073c039c13b1471011e1b8820f080900e68ff8026806b00d402e803501c2000409d8157259e074a01ac039006a10340398547015a009c5cd894900f604d40238a3d00f301e416d87130c8e13ea01cc035081a000420a80c503a6079c903803926761dac97e811b03e5031601a80ad00e610340008773004e2e6c4a4894700f6231c5328047147a01e4974894b08e9011e1f98b9b12922e144a88905128e231c03d88d9008d01ce01a840d259e074c09d404784a6157c0234035800202dc056807301da0e5401a81b9000247fc07b8523240e0fd4128403581da289400080ed145e02b435980b101da0e5451480ad000202dc3b9842b128e2ee412c8b5f120236ac089820f0ab6149427586f320a20fd40ce80f70c0a20ec0628c57006a0e3c0a040ed80e6074c0008157015a03b42a68f0281db01cc0e98e090002055c0764073804e106c039813b14bd04f64638b5f0ee600040d2413b8a8a009a039c001016e009c0568b9b129201ec3b9842b00e615140808a38826b0004532411582ba198c4ef956b10510096029802481d3145c06740e7822a1aa400240998b46100c257406380c601fa023c15d1c521aec4ed88730ee609548b68f5f128900ae2d98044802b28fcbc58a3c8003011c00a80010056075412d82a305da0cb437987010e121c3413c83090352003405a93390722107490981048057011c1978015826a011c00a80a90056012ea73804b03a900ae0238135002a2064194818d26de00ac29081eb1db603a407380990e1a001402284db05861e4c2fe80332eb104d60238135065e000412d83a105460754195832d0e021c243868279061206a400680b526720fd41c886b6826b5d4c09a804700ea02a40ea833103520ca41c882650386041209ac04700ea074c5148261008e01d40e981b90ee60ca441d812d83862882093c7ef1e55045e0d78d60808f1a54023410189d652c2076c94900f628e204ac6b113b6158c04a408f8a8a017203bc55f128e2d7c5dc8595027e083c1268089049e2402039c94716be16542af8b79041e0922023c09712ee0e4404b8977008d019628e8e09069203dc0ce81051bea15bc16883f51a61011e0118643004e02d40ea81a701ea) (ReplayFast.packedGroup 6 0x252409080010856000c0778455009e03645598949178608c42ad8073074600b408987110682014c14790830d1100b6077804f000611540398ab312922f0c5c2842b005a0ecc06c83a3046204e42de8c3f093a014c2f2800082730004077800308aa2acc4a38b5f12922f0c0278073074602dc3a0814307ea0b4c9038052824303645c280b881df0004005804f01b2000c07789cb015e053c28880ad0896026c1ad8029198503be077800b009e03640018ab3046225244a38565170a2d7c0438dcd10e2292451b8207077a0252077c00b009e036400180ef015e053a077c00109d602b4225856f295102261d180cc8017000c044800b0006272c02780d918fa25245e1814f0746014a005c003011231bc0054089800202b45be844a8017000402780d9010e0e8c65f800a80a700044e584ab035a298c6558a60805b03641198087024628fca8c802c8017000c010800a809f013c0298605000601dc0d0908880ef18140b78000809f014c0018455156625245c2804f00ee048452440778006014c04b8455156629943b880ee80a700ec0018a6b009e000c04b911313962acc4a387230cf21dcc02980771b0a2aca03bc55b014a077a029c94716be1dcc0568d611e56297c1448077044a0222027c04f000604d40d086052112014a077c01d030628fa029c001003a013c0018135034211545598949170a251c21580970cf21dcc16983411bc6504c04d844b0252014c0778231010e15941d1830503a2092c1e281378ee229aa089c0ad022504d6000805905a64cfc170928b0e2a010c247869b199a0904b82809282631dcc0c9404f8006013c09680ad0006013c4e596470e4610ac04b87731566297c03b8a6a825b00041a08b7d01f5048652d8a9d23de2a3a076c473073103060018a388173021c057d38b1471025e275979a810700042758083188602742bd8f428107000438086050d324e8c057898f21060794a3c8d08809f0004380860500b21bba001c5450002030404180b902f601cc1d18ed7000202e407680c101b2020c0bd8ab312922e14ad48947118e253c6bf83f30462158c03981231b9a16fc3b9804f24060ecc04b8a0d012a20a428b8002809f000405c80ed01820364041817b156625245c295a9129e35fc1f9804f0b7a16fc51b822b1415030604180010e2618141814083817203b43b9808301e6120c5598949128e2e145af80c102370c040e440c1800202e407680f309062acc4a48b8503f2156c0418015005607b428e894716be253c6bf81370ee619e408d808707463b5c060851702523a0c00082d30de6511c39997312209046e0418679017203b40798483156625245c281f90ab6005401581ed0c0e251c3b986a102360484077812983262a72090d5290d6a150a08dc00105a60d1418f95eb064503ce00082d3068619846fa81e702165c5cb604083800202e4076877309d6020c2418ab31292251c5c28b5f03f2156caaf979b01b201cc0e48dcd026205fc89380f28107000416983430d0e51040858307038e089c04180b2821f00040878cfe81ff198406640ed81fe03b42a280d900020b4c1a08f1f137604343b7859b03461794903932f07460f6c221807b015a053a08ac00105a64cfc945848d08d613442bb84b882272ee43b980b7004e28f43b88a7e81ff03b400086050b620d042a280fb93761142011c4eb004503b605c80ec81df453435a8771151d03b6000835705a6373ca308545197e5c1424183a307b6322c5d8807281cb42a40a7405f800217fcb22405b80be016c29940e181fe19f206bc00124d6047402240b98172032606986590192007c71240d58002147416984e30cb200ac30381ed2d7a5cc459e85f5179237c2069c6910001034600084e30cb20b4c30285cd1a8a07b4015810d2106176c9358c432bda2d92064c0010a8a0b4c32c85ef01a102e600e80b907e6006cba981ef018b05647148a4e8173031432c87230ee615140568b9b1292251c4a88b8516be241406980b912464a6c06c80870246035490183b314b6293c4e980c881ab292451b8a3d293228fca8e80c98ace0322069c0010a8a0b4c39b80d181360d146f189ae819b17640004017802e16ba064c20f195d031600085450cb202b406283a325ca053c26f86a101b21c04ad140c5800202a432c83411bc615142ec81a3095616240e8826902a502e60568b9b128e2d7c4a48b850a8a1dcc50389f313fa27ec04c953d2a823674491816b13b62b8c4ff40a980020b4c06185f6814b0004290809b1dae14340d58472812f27d48f789fc812700041a1828e80f7160426e851d0bd243ec2f9407395662e1c0df40718b0a0fca019c00108de026c2928ec90a1a0434578803305ad0196a798be480c702fc5f280578002026c62c9412802b07e400a855f14fe293c8f78a7a80a34d9c000404f81b22acc11889490abe2e1452780f9147900b600e8a3f005a0f12025c3f91a290126935977e807f000416983411e3e1ba471784710b022bc46954039800211c4311802e806f00042b7818b07ba027409c82d701fd00d6000834105a600fc1ee95652c2e50ea013c01d004d00be9d19083283900ae000851d166500a600081c7037a49ac59940278abe0be2011c00121de114200ec2e50003009c00e81d5004600040274023804e11ec0138023016a0fcc000823901ea)))) (q (q (ReplayFast.packedGroup 6 0x57c22a828f089649cc8418251128e51041838bb10b222d7c0d58227092e0c042a840438002009c06181e7263a4c5cb8b83930c8100b6500833d1431009e00080030652022c1698f1f015238bc0138581000226ec1698f1f1c5e11c4086977e804f000405480030652010c04582d31e3e38bc2388067005a10ac00b800b015a02c40189273004e13ac2bb839881631514054c0010086000c045832901f5022e00080030652026c045930316f5022e00080170086000c194808b0342026c0008de32825022e000809b006632fc9d1970510fe4b941ed8c8b0e42035c191831f0aee02dc056968680870004169932f02b6022c00b800306520ba40548f1f251604d414780430b02075c9bd85e90d4e0c1ca208455074606b404c820881530c3400040999e062e1c043408b8002005c05b80030652056c045809913761d3204cc001003a005c0ad80b70116115498e83f503e210ac001877301620cfc05688b71e0609444a394990ce22d7c7f2809910ad022e000931d07ea056c0f3810b01fe198405681d7074610fc31f8b3b0de606b40a48c0b041102064748000807f1c2c26a8758802f000c00b8329004600fc02d89c0807f00040018017004627047528001015a000c00b832900462704169809b1dae5c144d781ab044e07b4349874701d9008e000865b263a4c5cb8b815f1e15005e00b8075007e04b200bc00300ea005c01680a914d5005e00082d300060ca478f82e700ea000c00b80670152017200bc075015a02040058023002e272a040c00100ea0b4c1948f1f015207846e7809b1dae5c144e594130746278478181ed2d3625241918b8526d208a4723406780d60cf4067402380023c0c4a4803708560b4c19480272bce008ca818a1680b70004169809b1dae5c142908055135e06ac137822703324c1402280a509d60624271831f0bea016c6e940578322296a029c0f1067201aa024c03326063b6ca7980de806f285419e89fc805700042b784eb0a3a00ac282850708d64efa017c7732cfd00b650f833d140d009e3b98bb9004d002e509833d13f5000e001805d0a8a000c005805d000202ac2df806b075a252400e8001178616fc0cb801b0c1e02aa005c00300ba1514000802d0006002c06580ab156a251c4638b5f01763bac092810b022e35841fa8b7706ce028402b80e91aa900b6001800b019602ac55a89491786025c033400b800601742a2800300ba000c05d800b035e032405d80d3032e08340f482508017000c005805c802f000432c83410152166c4dd8d450b12005a005c001068202a4a6a859b137600e2001c001006e002c0018049005a00ba027c371162900b600e801b005900be001802f017100d607e8c5109c900b6017800b00061dcc0168037006a47fc0188ab31292251c5c28b5f023500d6001802f0cf2013c01b800b006a00c45598949170a56a401680c10ee24f0a01ac0010caa2fa40e58f210816027401a40258bae0092027c001000600dc00586a10a5200c4559804f128e00b43b98129026e0302027c00100a6002a01bc0010016193c02f8ce1008a027401b804f12be2ee45cd80539d4a102a027c001010e0e8c16b8b7a806f000400586a11ff207145bd402d8002002c001802d006e01264af8bb915662e6c0188be9081500de04b802d09d600bc00580030ee650c40e4855b006e02045cd4037800214446ad840a806b4e8c072402d800213ac005864f00be00b46708045013a15ec28585070a222e6c4a48b8501c2071416b8ff907461a84043402f800200d4350800b005e00dc2058003009e5d9c0188c7d12922e1404383a3000217fc25581c500730434b9940358002000c027800b2ece00c40178037081631f44a48b85006a021c1d1868900a6000201ac01d00360004005802f006e102c001804f2ece00c463e803500724f549f3877114c900e6000803908e24e8c024926b0a063062024c00108e24b94344800108e24b949d1809d0a02420c02281c527be0c1422e845b220100e60008ad915e2402c024403780020d5c2908b2c806b0004005808b19fa0004027800300165d9c018808b0d4208c45598949170a021c1d1802f006e3fc42de80390bfe08b424e8035187d022e00084eb005e15bc00580370bfe542c02980010a16141c3118b2e80a702bc56c8471277d00be000802f0006013c005976700622acc4a48b8500a6007400d808a815f420c000408b800200bc001804f00165d9c0188ab30856044a01cc621095500d61d98a38805f000401c804f0006002cbb38031156600d41188949170a021c1d1855b015e000404584b50c4a00ba045c00109d60e6201cc001009e000c005976700622acc01a823112922e1404383a30ab6022c01c80af838a12aa01cc00109d600e41cc403580021a840458035038a2b649d18471277e507201ac03900020fcc08384eb006a38bc2bb977e8117000427585ff0c52189ca8581cd038a11c49d190830af64b9c39f407d8de61522027c04f0015014e7148a5e809f000467092e50c9e017c022809d0d1100b6327805f0e02022c407400b8016000c22a807c801700b400189cb0016013c029407d8016013c0018053956604844a4402d800200b41f8800b009e036400180af029e144403e400b8006002c01683f3009e105c22a80d90462157c3a0402d809e000c07784551566) (ReplayFast.packedGroup 6 0xf406c80110e460014001836b009a270455982311292251c5e18b85010e048c02c85630032112c00e83bd13b6014c535401d941a294400e8a528033006401e80d90022001402689c10462156c00f851d0b86035200cc03d01b20044002804d138208c402c855f156625245c2808702462f0c4a38b5f00c2284c53e8a4f150a054400c4059807a03640088005009a2704118855b0006005e27597332dee058400b404d807a0364002865b01a6112c026405396be1dcc1038192809b022404c40438aca0efc108403d8e02181466f80388017000c005803c8023004401fc035000500760a8801c8023000c05280051c3e196c09a82c500b200fc0aa80c7103200441cd403d9c3e13ac026813301d2362c4f08178806b029403689e1029d009e2ad8230802b000c052806502c605dc09781688023382c891400b89d6000c0028e1f002a0434026813301d204d4022839b013a15ecb0440058006387c013803d019600140fe864b006a01aa002c03d0016009c0018043002205bc2ff806300a62acc4a78d7f040a0474110812501b61b440024063a3fe00460058027007a02ac02180cb028200440d680532295010e031803d0085018e013806303ad01f61fa80ec80c7000c01b803d0016387c04d81470152025c08e80bb0022014c0708ab300fa090a008c0c30005001600894471cc2001202ac6050e260c4401c403d807a000c70f815300aa018a08ece1f006e01fc20f8321025a40b432394f280c700f4001805700c50096559894716be1dcc0124035806a059206dc41d025900f60ab80030186002c01380db028e05ec05680e90746120c01e821f0ab60472061c0c3029a50220bdc41f247a35ac09696de800305ec000411d823a00020bcc5c9000105de38d800082e70ba400041718e3a00020b7c6830001030e061800082d72ccc0004169852200020aac1550001059693e800080ab015400041638dda00020b0c25f0001057e344800082bb0b5c000415b8b7e00020acc66b0001055e7528000817f02fc0004153840600020a7c4ab0001053672580008293516c00041479dae00020a2cb8100010506b828000827f068c000413d8b8a000209dd50b0001016602c8000827314a400041378816000209ad28b000104beb478000825b384c0004129abda0002090cd410001046e2088000803b00741e24117abce0002089d5ef0001043613a8000820f54fc00040ffa826000207dd441000103ce2a0800081df4c5c00040eda63a0002074d1d30001039e8f2800081cb3c7c00040e1935e000206fcd7b000103065f2800081730d04000409d813a000204dc09b000102ce185800081630c1c00040a987a60002052c3c90001022e1ed800080f70bec0004071838a0002033c1cb000101961aa800080930d0c0004037868a000201ac35b0001009e0018027005b00ec03f40278006009c00580350002193c2ff82d5068a1a0c8e086db005a0ed201ac001004e17fc3279645006e000c16a8049001600d436d868280a30ef4043404980020d6c0e5888b00a100de0138003000217fcb248682804f009c01b805c804f00dc024802700c700041a289cb00060b5404d85212e0a3b5c4d781ad13c209bc1d191d324d6143455b84b51a8e036410e8a6080af0004b828ed704de0f4c06b403380660002024c027006e2aa401ec0010136272c00182d5068a5c1476b89af13c20e8c0cc821f01321d1c2ad86a101b2142c55b8d46806f000400180338cb2030c6a2802d883a384a00cc2070129005600082d504ea04cc00a85710cce0064073849118fd009e001800106b6196c703931701862dd200dcb9b170e08ca00ac0010266005200bc50b021219f200ac23f2ab618248e986cb0e05002e00094bf0007000c00580150582000400180150016005c2df89c0802b007400080030016009c0298015002e0ca40198b2d2e0a3b5c00d8edb0a2207341d180b3013219a426983a6804f00045f480158002009c01684830006002c1698053002e0ca404d97051dae26bc0e08c8b044e02cc97f89bf2aca005429080a526465a1200ac00b002e0fcc00a80ad253d00b60008003004e005c01d822900160b4c02983f306521dcc04d970512ee26bc0e08c8b018a0c8c4df895f015a028438788e522da051a013c00105a6080c00080270016392cb828ed70356089c0764027800216fc00b400b802e105c00b8027007a5d4c01682b900623c0c4a388c7001500b62a2802c801700040018027007a002c00b8be5014201c2016c001002e009c001803d082a019c1948037139600b44028c15051a08a423083a30896026201bc001002e000c01e841517ca0ca40168805051a119c230812f25ca0f6c03d402d8006009c01e8037002e019c1f9800b0abe012401680ad02f1012600083f30abe2f94050803b0466257c4728584808700cc02e403d800200f400b80030652026c9818065000100f6013801700c60002013c00105a600f400bc0010006009c02189c10652026cb828ed704de02cc09780490002000c01380431382026c1698017065226bc27f80010006009c02189c11dae5c1413780b3025e089c04d83290a4a354c286847f1bc5010e0008003004e010c19480572b9a078cb0b809d0042420c70c80b280af0004001802700860ca417482d300ae005c3b981e7263a4c5c07983f52e2e)) (q (ReplayFast.packedGroup 6 0x73c0064011800204140088005000e0004001800f001202d4613839106e63baa008c011000211ea008c00b000600040028007020a02d4613801104b60e4490940118002040c0038001000a002400780030172028c0d380f7016a00ac08a8271090601340fb400f800e000411d400b800e000c00280010469001e00081030a8a001c005841f001d002e0028007001630540078e1f0e261814008400f801e0004081400f800a000c0008009020a001c3e781a70d6a01dc24182790cf2002c60a825b23de0eac98d8965106e003c0d483370096037437f400f80120004002871301ee01dc13c8c1504b60ab429580372602047c1fa8437001e337c0b3831d013e038a005c0030012000400383f3034e023413840078012000c000800b002e001c05a81a700ee09e430283910b3a006412d814b0025006600380770069005e0008003000e02d42ca844512d6000405a85950c0a0e44009c1fb0071002e03480078002040c00480030002041405a81a7012e001c12d83fb248647ba003c001012e041400080b500ee03dc05c839101ca001c138800b137602bc070400b8282051c13780d6800f000400480030b3a069c35a89410abe11144ac896b1182001c6b04009800a000411c4005800211ec000800300160fcc004801304b600ec03f810501f2258c48289770002000c138855f0009004e09e80c1017e02e40f681128017000408180010006005c009800b1c3e02d400481a70cb2034c271851d01a2007c1c885c3091608ec2ce80d50ab649ac28191f9025204846794017802a002a009c001000609c400580b5001206a40d3801304b605d423e8391054e04ac00a855f000a08dc08c88fd077a09744ed401589d6025c21296f7002e05842bb857b0212046c0224013801201d402c400d80a6053a005c00100160324081400b8002000c08280b5001206a4138800b04f2003412d80fd066e065476e400d8016002405c89bb015e03fa005c07500450026000800300160fcc01d800d0012024413880851c510026000800b014e000c000800b0076003411d83f3001203144af890f04360004001809b034e03dc0a0803701c206b46f186431955002e009800b0002015c081400b8026002c004803700b5004e00080130066040a009c0010006041400480fd04e2002c05a825b0b320e440ca91f4801702040618001000600240ac827104b604141d5800b12d62e1407c8b5b0105002e00080b504b604141fd814304e1002604d80f7028e050403a80ff1b9e022c6459330800b000423e827102da06a2001c0f5000300240008003019607f4325802100d5000e001802d000a0004067801d01e20cec00581371736251c5af801880170004004819701a60172000c0031c3e002c00480010a8a00c467080e90c8600540ae84fa8017000400480050006120c00583f311d6024401d89c1004d002e00080050016270401e80d90012139c4e58483003e000c70f80250a3a004c2e1846b01aa03a42ad85031b52006c059895f0a8606b466d4025804a0004002800b138200f4013c009015a006c2af8a7b0c92284a012c03d0006005c01e8001000a002c4e0855b0ade02b400d400b807e0006010800b0012115400080250043000c033813901be12d407980050a8a00840b84025804a0364005800908aa190c001804901da05cc066810707ea0e8c05485e9053200bc05b4025801600240858454801747fc001802d0016034c002844b206a03bcb4380ec8017000c0058040802b02740a486e90275002600a800900f2000a00cc0bb024e009200ac015011e002200ac0150652002400280031c3e059401489c0802b009c00c803d000a2acc004813712922e144a38545009e292c53580431566251c5af8949170a00540238a90809f1514535864f00be338402281110a8a1c8c002813716be292c0988047840e02543588050804f00242a28a6b00121514001842b003200f40028ab3026e251c5af836b004e011c7758a628053029405c815f029e2e74038937a804f000c3278ce100be039c022401980320022012c64f021d00660808002802b2acc4a38b5f008606040124011acfa047a004c0190156001406780030022032c00a80f106762ad44a48bc3004e00240ed40278032004406580ab000a033c00a80f106762ad44a38b5f129e35fc3b980bb007a04940eb822122fe01f41024015802a00fa008c003007a01fc0028019019e0044078833b004e000c1b5877301762acc4a4894711b22d7c2ce806f24f5009e00c803d000a033c0018517003a3c0c4a88905004e15bc00b402787e6001400180bd042607a4769855b002d00660018019004e01fc004c3f30c0a01543898039048a3a840a284230011009e00c802d0005007600180a5000a02e4b1e4019805200fc0148027007a036400c800500060dac3b989c1156608c40398949129e251c2b28563178635fc463801d077a20a44ed8061143e281c54b8a9d19ea145c027406196be00143b98025040e54a40c94059814a02e40a78409173a014e4f08980805300f406c80050006387c0248093015e03ec05883a30132144401480ac809b045c4b54027807a013400180d9000a00d400b89c1004d013601e8003008313ac0248017281204fc2bb80e8807b000c3028005007208fc0f689bb008213e403d8468804b1dcc10c80248033) (q (ReplayFast.packedGroup 2 0x183c002800d0023120c0ad8454801f00040048003001e00340d38941082e09c2007c3f3001b000423d8005000e00040058003001a096c009800f01da0fd407780a10092004405a8c27018626ec1c88439181a14442ad816a801f00040078009034e03ac05a4013802a0042006c01101722e7420480a51c12) (ReplayFast.packedGroup 1 0x40818545000a003400880010016069c65b80090002001c001800d001e096c0d391ef00fe0412007c0010016069c007895f121e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477944 : (runProg 6 (evenMask 217) (s2477944,get4 s2477944 0) p2477944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h64 h91 h106 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477944 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3298,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z4028,Z973,Z973⟩,Z1549,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z411 65),Z3472,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1124 7),Z4144,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1846 u99 99),(R (R Z2725 u37 37) u49 49)⟩,⟨⟨Z616,Z3760,Z616,Z616⟩,Z1312,(R u106 Z2158 106),(R u115 Z2833 115)⟩,⟨⟨Z771,Z3912,Z771,Z771⟩,Z1452,(R u106 Z2366 106),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨Z189,Z3314,Z189,Z189⟩,⟨Z1003,Z4049,Z1003,Z1003⟩,Z1575,Z2580⟩,⟨⟨Z474,Z3531,Z474,Z474⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,(R u6 Z1921 6),Z2753⟩,⟨⟨(R u6 Z651 6),Z3816,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1371 91) u123 123),(R u106 Z2262 106),Z2856⟩,⟨⟨(R u65 Z830 65),Z3952,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1480 u125 125),Z2398,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3355,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1616,(R (R u115 (R Z2646 u99 99) 115) u123 123)⟩,⟨⟨Z550,Z3596,Z550,Z550⟩,Z1202,(R u71 Z1999 71),Z2771⟩,⟨⟨(R u7 Z694 7),Z3837,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1402 91),Z2303,Z2888⟩,⟨⟨Z876,Z3984,Z876,Z876⟩,Z1499,Z2437,Z3204⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3417,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),(R Z4106 u36 36),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1635,(R u115 Z2683 115)⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,(R u121 Z1260 121),Z2051,Z2794⟩,⟨⟨(R u71 Z730 71),Z3877,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,Z2333,(R u57 Z2919 57)⟩,⟨⟨(R u115 Z928 115),Z4008,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1522,Z2468,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3302,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z4032,Z977,Z977⟩,(R u91 Z1561 91),(R u121 Z2532 121)⟩,⟨⟨Z433,Z3500,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4149,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1850 u99 99),Z2732⟩,⟨⟨Z625,Z3764,Z625,Z625⟩,(R Z1319 u122 122),(R (R u106 Z2167 106) u122 122),(R u115 Z2837 115)⟩,⟨⟨Z778,Z3924,Z778,Z778⟩,Z1457,Z2371,Z3098⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1025 u5 5) u17 17),Z4055,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1584,(R Z2589 u122 122)⟩,⟨⟨(R u91 Z503 91),Z3550,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1174,(R u70 Z1940 70),Z2757⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,Z2266,Z2863⟩,⟨⟨(R u65 Z837 65),Z3964,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1484,Z2412,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3376,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1056 u69 69),Z4089,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1621,Z2662⟩,⟨⟨Z555,Z3611,Z555,Z555⟩,Z1212,Z2011,Z2781⟩,⟨⟨(R u7 Z701 7),Z3859,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1406 91),Z2309,Z2896⟩,⟨⟨Z884,Z3990,Z884,Z884⟩,Z1508,Z2446,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3427,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),(R Z4111 u36 36),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1639,Z2687⟩,⟨⟨Z579,Z3727,Z579,Z579⟩,Z1271,Z2061,Z2801⟩,⟨⟨Z745,Z3881,Z745,Z745⟩,Z1427,Z2345,(R u121 Z2942 121)⟩,⟨⟨(R u91 Z935 91),Z4012,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1528,Z2473,(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3306,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z988,Z4039,Z988,Z988⟩,(R u91 Z1565 91),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z453,Z3509,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4158,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2739⟩,⟨⟨Z633,Z3780,Z633,Z633⟩,(R u91 Z1350 91),Z2223,Z2841⟩,⟨⟨Z787,Z3934,Z787,Z787⟩,Z1465,Z2382,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3333,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨Z1034,Z4060,Z1034,Z1034⟩,Z1608,(R u115 Z2621 115)⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,Z1186,(R u70 Z1947 70),Z2761⟩,⟨⟨(R u70 Z674 70),Z3827,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,(R Z2274 u107 107),Z2875⟩,⟨⟨Z858,Z3974,Z858,Z858⟩,Z1488,Z2424,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4095,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1625,(R u115 Z2675 115)⟩,⟨⟨Z562,Z3616,Z562,Z562⟩,(R u57 Z1223 57),Z2038,Z2785⟩,⟨⟨(R u71 Z714 71),Z3863,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1410 91),(R Z2323 u125 125),Z2903⟩,⟨⟨Z894,Z3998,Z894,Z894⟩,Z1512,(R Z2458 u64 64),Z3227⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3437,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4135,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 Z1736 106),Z2691⟩,⟨⟨Z596,Z3739,Z596,Z596⟩,(R Z1292 u58 58),(R u106 Z2144 106),Z2805⟩,⟨⟨Z752,Z3885,Z752,Z752⟩,Z1431,Z2357,(R u57 Z3000 57)⟩,⟨⟨Z951,Z4016,Z951,Z951⟩,Z1532,Z2478,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3310,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z999,Z4044,Z999,Z999⟩,Z1570,Z2570⟩,⟨⟨(R u106 Z460 106),Z3515,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1903 u69 69) u97 97),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3801,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1359 91),Z2242,Z2846⟩,⟨⟨(R u65 Z821 65),Z3942,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1476 u125 125),(R u43 Z2388 43),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3341,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,(R Z4078 u36 36),Z1041,Z1041⟩,(R Z1612 u64 64),(R (R u115 (R Z2641 u99 99) 115) u123 123)⟩,⟨⟨Z538,Z3589,Z538,Z538⟩,Z1194,Z1952,Z2766⟩,⟨⟨Z682,Z3831,Z682,Z682⟩,Z1393,(R Z2299 u41 41),(R Z2883 u64 64)⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z3980,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1493,(R Z2433 u107 107),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4100,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1629,(R u115 Z2679 115)⟩,⟨⟨Z567,Z3620,Z567,Z567⟩,(R u121 Z1252 121),Z2043,Z2790⟩,⟨⟨(R u71 Z723 71),Z3873,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,(R Z2328 u125 125),Z2908⟩,⟨⟨Z898,Z4002,Z898,Z898⟩,Z1517,Z2462,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3446,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1113 7),Z4139,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1838,Z2700⟩,⟨⟨Z609,Z3749,Z609,Z609⟩,Z1301,(R u106 Z2150 106),Z2815⟩,⟨⟨Z761,Z3902,Z761,Z761⟩,Z1440,(R u106 Z2361 106),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z964,Z4023,Z964,Z964⟩,Z1537,Z2485,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3299,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z4029,Z974,Z974⟩,Z1550,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z412 65),Z3473,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1126 7),Z4145,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1847 u99 99),(R (R Z2726 u37 37) u49 49)⟩,⟨⟨Z618,Z3761,Z618,Z618⟩,Z1316,(R u106 Z2161 106),Z2834⟩,⟨⟨Z772,Z3914,Z772,Z772⟩,Z1453,(R u106 Z2367 106),Z3095⟩⟩,⟨⟨⟨Z190,Z3315,Z190,Z190⟩,⟨Z1004,Z4050,Z1004,Z1004⟩,Z1576,Z2583⟩,⟨⟨(R u43 Z481 43),Z3534,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1168,Z4167,Z1168,Z1168⟩,(R u6 Z1925 6),Z2754⟩,⟨⟨(R u6 Z653 6),Z3817,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1372 91) u123 123),(R u106 Z2263 106),Z2859⟩,⟨⟨(R u65 Z832 65),Z3954,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1481,(R u43 Z2401 43),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3372,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4086,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1617,Z2647⟩,⟨⟨Z552,Z3598,Z552,Z552⟩,Z1204,(R u71 Z2000 71),Z2776⟩,⟨⟨(R u7 Z695 7),Z3840,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1403 91),Z2304,Z2889⟩,⟨⟨Z878,Z3987,Z878,Z878⟩,Z1500,Z2439,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z315,Z3418,Z315,Z315⟩,⟨(R u70 Z1089 70),(R Z4108 u36 36),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1636,Z2684⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,(R u121 Z1261 121),Z2054,Z2796⟩,⟨⟨(R u71 Z732 71),Z3878,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1419,Z2337,(R u57 Z2922 57)⟩,⟨⟨(R u91 Z929 91),Z4009,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1523,Z2470,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3303,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z980,Z4034,Z980,Z980⟩,Z1562,Z2541⟩,⟨⟨(R (R (R Z443 u2 2) u9 9) u42 42),Z3501,(R (R (R Z443 u2 2) u9 9) u42 42),(R (R (R Z443 u2 2) u9 9) u42 42)⟩,⟨(R u71 Z1139 71),Z4150,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1851,Z2733⟩,⟨⟨(R Z627 u69 69),Z3775,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1320 u122 122),(R (R u106 Z2168 106) u122 122),(R u115 Z2838 115)⟩,⟨⟨Z781,Z3926,Z781,Z781⟩,Z1459,(R u106 Z2372 106),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3324,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1027 u5 5) u17 17),Z4056,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1587,(R Z2591 u122 122)⟩,⟨⟨(R u91 Z506 91),Z3563,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1178,(R u70 Z1941 70),Z2758⟩,⟨⟨(R u70 Z668 70),Z3824,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1386,Z2267,Z2865⟩,⟨⟨Z840,Z3966,Z840,Z840⟩,Z1485,Z2416,Z3158⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3378,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,(R Z4090 u36 36),Z1057,Z1057⟩,Z1622,Z2665⟩,⟨⟨Z556,Z3613,Z556,Z556⟩,Z1213,Z2025,Z2782⟩,⟨⟨(R u7 Z703 7),Z3860,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1407 91),Z2311,Z2898⟩,⟨⟨Z886,(R Z3991 u36 36),Z886,Z886⟩,Z1509,Z2450,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3432,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),(R Z4112 u36 36),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1730 106),Z2688⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,Z1274,(R u121 (R u106 Z2096 106) 121),Z2802⟩,⟨⟨Z746,Z3882,Z746,Z746⟩,Z1428,(R Z2351 u42 42),(R u121 Z2943 121)⟩,⟨⟨(R u115 Z937 115),Z4013,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1529,Z2475,(R (R Z3259 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3307,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z990,Z4040,Z990,Z990⟩,(R u91 Z1566 91),(R (R Z2564 u34 34) u49 49)⟩,⟨⟨(R u106 Z454 106),Z3510,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1148 71),Z4159,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1892,Z2742⟩,⟨⟨(R u6 Z635 6),Z3782,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1353 91),(R u43 Z2229 43),(R u115 Z2843 115)⟩,⟨⟨Z789,Z3936,Z789,Z789⟩,Z1466,(R u43 Z2383 43),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3335,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z4061,Z1035,Z1035⟩,(R Z1609 u64 64),(R u115 Z2624 115)⟩,⟨⟨Z528,Z3569,Z528,Z528⟩,Z1187,(R u70 Z1949 70),Z2762⟩,⟨⟨(R u70 Z676 70),Z3828,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,Z2276,(R Z2880 u64 64)⟩,⟨⟨Z860,Z3976,Z860,Z860⟩,Z1490,(R Z2429 u107 107),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4097,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1626,(R u115 Z2676 115)⟩,⟨⟨Z563,Z3617,Z563,Z563⟩,(R u121 (R u91 Z1246 91) 121),Z2039,Z2786⟩,⟨⟨(R u71 Z717 71),Z3864,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1411 91),(R Z2325 u125 125),Z2904⟩,⟨⟨Z895,Z3999,Z895,Z895⟩,Z1513,(R Z2459 u64 64),Z3231⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3441,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4136,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1742 u97 97),Z2692⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z3741,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,(R Z1293 u58 58),(R u106 Z2145 106),Z2806⟩,⟨⟨Z755,Z3886,Z755,Z755⟩,Z1433,Z2358,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z960,Z4018,Z960,Z960⟩,Z1533,Z2482,Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3311,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,⟨Z1000,Z4045,Z1000,Z1000⟩,(R u91 Z1571 91),Z2573⟩,⟨⟨(R u106 Z463 106),Z3517,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1904 u69 69) u97 97),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z647 6),Z3803,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1360 91),(R (R Z2249 u36 36) u42 42),Z2847⟩,⟨⟨(R u65 Z824 65),Z3944,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1477 u125 125),Z2392,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3351,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,(R Z1613 u64 64),(R (R u115 Z2642 115) u123 123)⟩,⟨⟨Z540,Z3591,Z540,Z540⟩,Z1196,(R u71 Z1988 71),Z2767⟩,⟨⟨Z686,Z3832,Z686,Z686⟩,Z1394,(R Z2300 u37 37),(R Z2884 u64 64)⟩,⟨⟨Z872,Z3981,Z872,Z872⟩,Z1494,(R Z2434 u107 107),Z3198⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4101,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1630,(R u115 Z2680 115)⟩,⟨⟨Z568,Z3689,Z568,Z568⟩,(R u121 (R u91 Z1255 91) 121),Z2045,Z2791⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,Z2329,Z2909⟩,⟨⟨(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),Z4005,(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51),(R (R (R (R Z924 u3 3) u17 17) u27 27) u51 51)⟩,Z1518,Z2464,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3460,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1116 7),Z4140,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1839,Z2704⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,Z1306,(R u106 Z2152 106),Z2821⟩,⟨⟨Z766,Z3904,Z766,Z766⟩,Z1449,(R u106 Z2362 106),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z966,Z4024,Z966,Z966⟩,Z1538,Z2486,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z975,Z4030,Z975,Z975⟩,(R Z1555 u27 27),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z417,Z3491,Z417,Z417⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1848 u99 99),Z2729⟩,⟨⟨Z619,Z3762,Z619,Z619⟩,(R Z1317 u122 122),(R (R u106 Z2164 106) u122 122),Z2835⟩,⟨⟨Z775,(R Z3916 u36 36),Z775,Z775⟩,Z1454,(R u106 Z2368 106),Z3096⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3316,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,(R Z4051 u36 36),Z1013,Z1013⟩,(R u91 Z1578 91),Z2586⟩,⟨⟨(R (R (R Z495 u3 3) u9 9) u27 27),Z3545,(R (R (R Z495 u3 3) u9 9) u27 27),(R (R (R Z495 u3 3) u9 9) u27 27)⟩,Z1170,(R u70 Z1935 70),Z2755⟩,⟨⟨(R u70 Z661 70),Z3818,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1373 91) u123 123),(R u106 Z2264 106),Z2860⟩,⟨⟨(R u65 Z834 65),(R Z3956 u36 36),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1482,Z2410,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3373,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z4087,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1619,Z2658⟩,⟨⟨Z553,Z3602,Z553,Z553⟩,Z1207,(R u71 Z2004 71),Z2777⟩,⟨⟨(R u7 Z697 7),Z3854,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1404 91),Z2306,Z2890⟩,⟨⟨Z880,Z3988,Z880,Z880⟩,Z1502,Z2442,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3422,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),(R Z4109 u36 36),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1637,Z2685⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,Z1269,Z2059,Z2797⟩,⟨⟨Z735,Z3879,Z735,Z735⟩,Z1420,Z2339,(R u57 Z2925 57)⟩,⟨⟨(R u115 Z931 115),Z4010,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1525,Z2471,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3304,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,Z4035,Z984,Z984⟩,Z1563,Z2554⟩,⟨⟨Z450,Z3505,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2736⟩,⟨⟨(R Z628 u69 69),Z3776,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),(R (R u106 Z2169 106) u122 122),(R u115 Z2839 115)⟩,⟨⟨Z784,Z3930,Z784,Z784⟩,Z1460,(R u106 Z2374 106),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1030 u5 5) u17 17),Z4058,(R (R Z1030 u5 5) u17 17),(R (R Z1030 u5 5) u17 17)⟩,Z1595,(R Z2592 u122 122)⟩,⟨⟨(R u91 Z512 91),Z3564,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1181,(R u70 Z1944 70),Z2759⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1387,Z2268,Z2866⟩,⟨⟨Z845,Z3970,Z845,Z845⟩,Z1486,Z2418,Z3168⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3380,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,⟨(R u6 Z1060 6),Z4093,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1623,(R (R Z2668 u36 36) u51 51)⟩,⟨⟨Z559,Z3614,Z559,Z559⟩,Z1214,(R (R Z2033 u36 36) u39 39),Z2783⟩,⟨⟨(R u7 Z706 7),Z3861,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1408 91),Z2315,Z2899⟩,⟨⟨Z889,(R Z3992 u36 36),Z889,Z889⟩,Z1510,Z2453,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3433,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4132,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,Z2689⟩,⟨⟨Z584,Z3735,Z584,Z584⟩,Z1277,(R u121 (R u106 Z2100 106) 121),Z2803⟩,⟨⟨Z749,Z3883,Z749,Z749⟩,Z1429,(R Z2354 u42 42),(R u121 Z2944 121)⟩,⟨⟨(R u115 (R u91 Z939 91) 115),Z4014,(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,Z1530,Z2476,(R (R Z3260 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3308,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z992,Z4041,Z992,Z992⟩,(R u91 Z1567 91),(R (R (R Z2565 u34 34) u49 49) u58 58)⟩,⟨⟨(R u106 Z457 106),Z3512,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨(R u71 Z1150 71),Z4160,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1900 u69 69) u97 97),Z2745⟩,⟨⟨(R u6 Z638 6),Z3783,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1354 91),(R u43 Z2230 43),(R u115 Z2844 115)⟩,⟨⟨Z790,Z3938,Z790,Z790⟩,Z1468,Z2385,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3337,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1037,Z4062,Z1037,Z1037⟩,(R Z1610 u64 64),(R u115 Z2627 115)⟩,⟨⟨Z532,Z3570,Z532,Z532⟩,Z1189,(R u70 Z1950 70),Z2764⟩,⟨⟨(R u70 Z677 70),Z3829,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,Z2280,(R Z2881 u64 64)⟩,⟨⟨Z863,Z3978,Z863,Z863⟩,Z1491,(R Z2430 u107 107),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4098,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1627,(R u115 Z2677 115)⟩,⟨⟨Z564,Z3618,Z564,Z564⟩,(R u121 Z1249 121),Z2040,Z2787⟩,⟨⟨(R u71 Z720 71),Z3866,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R Z2326 u125 125),Z2906⟩,⟨⟨Z896,Z4000,Z896,Z896⟩,Z1514,(R Z2460 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3443,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4137,Z1105,Z1105⟩,Z1836,Z2693⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z3742,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,(R Z1294 u58 58),(R u106 Z2147 106),Z2808⟩,⟨⟨Z758,Z3898,Z758,Z758⟩,Z1434,Z2359,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z962,Z4019,Z962,Z962⟩,Z1534,Z2483,Z3292⟩⟩⟩,⟨⟨⟨⟨Z187,Z3312,Z187,Z187⟩,⟨Z1001,Z4046,Z1001,Z1001⟩,(R u91 Z1572 91),Z2577⟩,⟨⟨(R u106 Z466 106),Z3519,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3805,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1365 91),(R u106 Z2260 106),(R u115 Z2849 115)⟩,⟨⟨(R u65 Z826 65),Z3946,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1478 u125 125),(R u43 Z2394 43),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3352,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z4082,Z1045,Z1045⟩,Z1614,(R (R u115 (R Z2644 u99 99) 115) u123 123)⟩,⟨⟨Z542,Z3593,Z542,Z542⟩,Z1198,(R u71 Z1993 71),Z2768⟩,⟨⟨(R u7 Z688 7),Z3833,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,(R (R Z2301 u37 37) u41 41),(R Z2885 u64 64)⟩,⟨⟨Z873,Z3982,Z873,Z873⟩,Z1496,Z2435,Z3199⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3413,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),(R Z4104 u36 36),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1631,(R u115 Z2681 115)⟩,⟨⟨Z569,Z3690,Z569,Z569⟩,(R u121 (R u91 Z1257 91) 121),Z2048,Z2792⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,Z2331,Z2910⟩,⟨⟨Z925,Z4006,Z925,Z925⟩,Z1519,Z2466,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3469,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1118 7),Z4142,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1840,(R (R Z2721 u37 37) u49 49)⟩,⟨⟨Z612,Z3758,Z612,Z612⟩,Z1307,(R u106 Z2154 106),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨Z768,Z3906,Z768,Z768⟩,Z1450,Z2363,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z970,Z4025,Z970,Z970⟩,Z1543,Z2487,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3301,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z4031,Z976,Z976⟩,(R Z1560 u27 27),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z421,Z3495,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1849 u99 99),Z2730⟩,⟨⟨Z622,Z3763,Z622,Z622⟩,(R Z1318 u122 122),(R (R u106 Z2166 106) u122 122),Z2836⟩,⟨⟨Z777,Z3922,Z777,Z777⟩,Z1456,Z2369,Z3097⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3318,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z4054,Z1019,Z1019⟩,(R u91 Z1579 91),(R Z2588 u122 122)⟩,⟨⟨Z501,Z3548,Z501,Z501⟩,Z1172,(R u70 Z1938 70),Z2756⟩,⟨⟨(R u70 Z664 70),Z3820,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u91 Z1374 91) u123 123),(R u106 Z2265 106),Z2862⟩,⟨⟨(R u65 Z835 65),Z3962,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1483,Z2411,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3375,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1055 u69 69),Z4088,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1620,Z2660⟩,⟨⟨Z554,Z3610,Z554,Z554⟩,Z1210,(R Z2005 u99 99),Z2780⟩,⟨⟨(R u7 Z700 7),Z3858,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1405 91),Z2307,Z2893⟩,⟨⟨Z882,Z3989,Z882,Z882⟩,Z1506,Z2444,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3425,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),(R Z4110 u36 36),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1638,Z2686⟩,⟨⟨Z578,Z3722,Z578,Z578⟩,Z1270,Z2060,Z2800⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,Z1421,Z2343,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨⟨(R u115 (R u91 Z933 91) 115),Z4011,(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,Z1526,Z2472,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3305,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z986,(R Z4036 u36 36),Z986,Z986⟩,Z1564,(R (R (R Z2562 u34 34) u49 49) u58 58)⟩,⟨⟨(R u106 Z451 106),Z3508,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1144 71),Z4152,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2738⟩,⟨⟨(R Z631 u69 69),Z3778,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1349 91),(R u43 (R Z2193 u41 41) 43),Z2840⟩,⟨⟨Z786,Z3932,Z786,Z786⟩,Z1462,Z2379,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3331,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1032,Z4059,Z1032,Z1032⟩,Z1601,(R Z2593 u122 122)⟩,⟨⟨(R Z522 u107 107),Z3566,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1184,(R u70 Z1946 70),Z2760⟩,⟨⟨(R u70 Z673 70),Z3826,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1388,Z2269,Z2869⟩,⟨⟨Z856,Z3972,Z856,Z856⟩,Z1487,Z2422,Z3178⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z4094,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1624,(R u115 Z2674 115)⟩,⟨⟨Z560,Z3615,Z560,Z560⟩,Z1216,(R (R Z2034 u36 36) u39 39),Z2784⟩,⟨⟨Z709,Z3862,Z709,Z709⟩,(R u91 Z1409 91),Z2317,Z2901⟩,⟨⟨Z892,Z3997,Z892,Z892⟩,Z1511,(R Z2456 u64 64),Z3211⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3434,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4133,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u106 Z1733 106),Z2690⟩,⟨⟨Z590,Z3737,Z590,Z590⟩,(R Z1291 u58 58),(R u121 Z2109 121),Z2804⟩,⟨⟨Z751,Z3884,Z751,Z751⟩,Z1430,(R u106 Z2356 106),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u115 (R u91 Z942 91) 115),Z4015,(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,Z1531,Z2477,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3309,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,Z4043,Z998,Z998⟩,Z1569,(R (R (R Z2566 u34 34) u49 49) u58 58)⟩,⟨⟨Z459,Z3514,Z459,Z459⟩,⟨(R u71 Z1152 71),Z4161,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1901 u69 69) u97 97),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3799,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1356 91),(R u43 Z2233 43),(R u115 Z2845 115)⟩,⟨⟨Z791,Z3941,Z791,Z791⟩,Z1471,Z2386,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3339,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1039,Z4077,Z1039,Z1039⟩,(R Z1611 u64 64),(R u115 Z2633 115)⟩,⟨⟨Z533,Z3586,Z533,Z533⟩,Z1193,(R u70 Z1951 70),Z2765⟩,⟨⟨(R u70 Z679 70),Z3830,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1392,(R (R Z2297 u37 37) u41 41),Z2882⟩,⟨⟨(R (R Z866 u2 2) u17 17),Z3979,(R (R Z866 u2 2) u17 17),(R (R Z866 u2 2) u17 17)⟩,Z1492,(R Z2431 u107 107),(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4099,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1628,(R u115 Z2678 115)⟩,⟨⟨Z565,Z3619,Z565,Z565⟩,(R u121 Z1251 121),Z2042,Z2788⟩,⟨⟨(R u71 Z721 71),Z3868,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,(R Z2327 u125 125),Z2907⟩,⟨⟨Z897,Z4001,Z897,Z897⟩,Z1516,(R Z2461 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3445,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4138,Z1110,Z1110⟩,Z1837,Z2699⟩,⟨⟨Z607,Z3746,Z607,Z607⟩,(R Z1295 u58 58),(R u106 Z2148 106),Z2810⟩,⟨⟨Z760,Z3901,Z760,Z760⟩,Z1439,(R u106 Z2360 106),Z3052⟩,⟨⟨Z963,(R Z4020 u36 36),Z963,Z963⟩,Z1536,Z2484,Z3293⟩⟩⟩,⟨⟨⟨⟨Z188,Z3313,Z188,Z188⟩,⟨Z1002,Z4047,Z1002,Z1002⟩,(R u91 Z1573 91),Z2579⟩,⟨⟨Z468,Z3524,Z468,Z468⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,(R u6 Z1920 6),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3806,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1370 91) u123 123),(R u106 Z2261 106),(R u115 Z2850 115)⟩,⟨⟨(R u65 Z828 65),Z3948,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1479 u125 125),(R u43 Z2395 43),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3353,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,Z4083,Z1048,Z1048⟩,Z1615,(R (R u115 (R Z2645 u99 99) 115) u123 123)⟩,⟨⟨Z549,Z3595,Z549,Z549⟩,Z1200,(R u71 Z1994 71),Z2770⟩,⟨⟨(R u7 Z691 7),Z3835,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1396 u27 27),(R (R Z2302 u37 37) u41 41),Z2887⟩,⟨⟨Z875,Z3983,Z875,Z875⟩,Z1497,Z2436,Z3200⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,(R Z4105 u36 36),Z1079,Z1079⟩,Z1634,(R u115 Z2682 115)⟩,⟨⟨Z574,Z3696,Z574,Z574⟩,(R u121 (R u91 Z1258 91) 121),Z2049,Z2793⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,Z2332,Z2911⟩,⟨⟨(R u91 Z926 91),Z4007,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1520,Z2467,Z3237⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3470,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4143,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1841,(R Z2722 u49 49)⟩,⟨⟨Z613,Z3759,Z613,Z613⟩,Z1309,(R u106 Z2156 106),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨Z769,Z3908,Z769,Z769⟩,Z1451,Z2365,(R Z3076 u58 58)⟩,⟨⟨Z972,Z4027,Z972,Z972⟩,Z1544,(R u121 (R u115 Z2516 115) 121),Z3297⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477944 ok2477944)
