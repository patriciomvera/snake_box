import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 14630469718) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 53332690051105)) (node (node (lf 9961593105864873607174) (lf 442373) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58826892337187) (lf 125908377247941) (lf 131957033566376)) (node (node (lf 84022336846697872777953286) (lf 12080783412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446953) (lf 7315529805) (lf 61030076833839)) (node (node (lf 10805813397) (lf 12080300084) (lf 10805813397) (lf 10805813397)) (lf 101716906541208) (lf 118761551593620) (lf 1958079))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 15033221216) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421873) (lf 59930162274341)) (node (node (lf 1187977) (lf 15301910628) (lf 1187977) (lf 1187977)) (lf 1053944578930204834) (lf 98531217785703672605851654) (lf 130857655943338)) (node (node (lf 119307817394327) (lf 15033573472) (lf 119307817394327) (lf 119307817394327)) (lf 8855301943827497287824) (lf 6375989323) (lf 508967238281003088)) (node (node (lf 14966595743) (lf 15301640246) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 123159866572952) (lf 3195139))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 138554169589866) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933327044768) (lf 61029808136231)) (node (node (lf 29139004465171) (lf 12080021511) (lf 29139004465171) (lf 29139004465171)) (lf 15906250925) (lf 119311039013061) (lf 110016382146554406048989228)) (node (node (lf 1269787) (lf 102264782405656) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 53331750412361) (lf 9445818464107210014928)) (node (node (lf 87045020344130017658339344) (lf 12483231802) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187765) (lf 68725718605909) (lf 3260685))) (node (node (node (lf 1286289) (lf 3195259) (lf 1286289) (lf 1286289)) (lf 101716705222823) (lf 55531042021443) (lf 57731273269289)) (node (node (lf 117108525703317) (lf 15033491552) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 12175328519692063703115) (lf 139104396091565)) (node (node (lf 837756402579759250) (lf 109962437656616) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279136281) (lf 132505178579145) (lf 8389369917)) (node (node (lf 1335331) (lf 123158724870216) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 53332690001999) (lf 3277079)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 15704342614) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325103) (lf 53332622934048)) (node (node (lf 1302663) (lf 12885426181) (lf 1302663) (lf 1302663)) (lf 102816082665643) (lf 8412670172896167501956) (lf 7449976939)) (node (node (lf 83573018345606) (lf 12483436602) (lf 83573018345606) (lf 83573018345606)) (lf 106114751783085) (lf 14027432139) (lf 132507192090831)) (node (node (lf 1302559) (lf 12080431156) (lf 1302559) (lf 1302559)) (lf 4228341803) (lf 52232641372183) (lf 17249050849))) (node (node (node (lf 1122437) (lf 3342661) (lf 1122437) (lf 1122437)) (node (lf 8412526040113757855876) (lf 138553498501216) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691323553) (lf 59380406452260)) (node (node (lf 1204243) (lf 15704563818) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 113263053914246) (lf 62129722712141)) (node (node (lf 88520954912905) (lf 1187942) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 14027448523) (lf 508966138500743216)) (node (node (lf 12819095703) (lf 983094) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 122610245001371) (lf 3318163))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 95668720124038) (lf 5033730115) (lf 57181517430822)) (node (node (lf 46731190542357) (lf 12482723847) (lf 46731190542357) (lf 46731190542357)) (lf 8707709976289488486564) (lf 119310502109321) (lf 139104396091627)) (node (node (lf 10404224882845128286226) (lf 119856968712216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34088619008022) (lf 62127843418185) (lf 9445818464106941382832)) (node (node (lf 106113677910169) (lf 12885606464) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 68725987057749) (lf 3211535))) (node (node (node (lf 1417349) (lf 3342715) (lf 1417349) (lf 1417349)) (lf 97318121808009) (lf 55531042086981) (lf 66527500738633)) (node (node (lf 7822122132367603810436) (lf 1106022) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 129206375243971) (lf 9298240007368016167084)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 8855378520966094717072) (lf 17181941996)) (node (node (lf 23092294615075) (lf 131954818023496) (lf 23092294615075) (lf 23092294615075)) (lf 9298010295745849426076) (lf 12913153249393756454942) (lf 3277083)))) (node (node (node (node (lf 1204359) (lf 3260721) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 123159932829786) (lf 125905424130211) (lf 125905424130211)) (lf 35738356260913) (lf 123710025113761)) (node (node (lf 1695903) (lf 14228168788) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 47834058006599) (lf 131407546245323)) (node (node (lf 18143619768341) (lf 13422960712) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607919) (lf 15906513101) (lf 16040943823)) (node (node (lf 6375612447) (lf 138550545711156) (lf 6375612447) (lf 6375612447)) (lf 103916399583387) (lf 51682885550102) (lf 17248821441))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 15301804132) (lf 30239724216359) (lf 30239724216359)) (lf 106115557105825) (lf 128108474179749)) (node (node (lf 14295127719955) (lf 1089656) (lf 14295127719955) (lf 14295127719955)) (lf 7315234853) (lf 44535120437257) (lf 59930565189677)) (node (node (lf 119309428007061) (lf 16107315312) (lf 119309428007061) (lf 119309428007061)) (lf 32988905898004) (lf 14966972619) (lf 132507192074417)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 122060489179290) (lf 3211529))) (node (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663433) (lf 13624713411) (lf 66527500755045)) (node (node (lf 83418980732527781374738436) (lf 13422362631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228259887) (lf 7969930299079227113608) (lf 130307900350669)) (node (node (lf 120407194837147) (lf 128653061865496) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558581) (lf 101553901283135817486237712) (lf 1024059)) (node (node (lf 123705863938201) (lf 12885737536) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 68725718556749) (lf 3326223))) (node (node (node (lf 1679533) (lf 1187845) (lf 1679533) (lf 1679533)) (lf 128105521160329) (lf 117111478853827) (lf 66528037642281)) (node (node (lf 47830433718291) (lf 16107233392) (lf 47830433718291) (lf 47830433718291)) (lf 8781505959783715651750) (lf 129207314800843) (lf 9298240007367613317292)) (node (node (lf 4093911069) (lf 131952670539816) (lf 4093911069) (lf 4093911069)) (lf 66524816023577) (lf 1744981) (lf 16980476092)) (node (node (lf 93469629776035) (lf 119860995244116) (lf 93469629776035) (lf 93469629776035)) (lf 35738356244527) (lf 123710025195679) (lf 3277089)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 131956025983066) (lf 99517413531813) (lf 99517413531813)) (lf 292768064666533936) (lf 1153045214564909216)) (node (node (lf 139273) (lf 14630821978) (lf 139273) (lf 139273)) (lf 129205167022243) (lf 56630151012419) (lf 130857723322570)) (node (node (lf 252219172996694024) (lf 1187926) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607913) (lf 5436465223) (lf 62129856946257)) (node (node (lf 6375858207) (lf 14227767350) (lf 6375858207) (lf 6375858207)) (lf 103366643761306) (lf 123709622395033) (lf 141303419248833))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 983142) (lf 56628003266595) (lf 56628003266595)) (lf 7121298999747529801888) (lf 1062977070777794724)) (node (node (lf 84672462880915) (lf 1105937) (lf 84672462880915) (lf 84672462880915)) (lf 12684992683) (lf 468418346611146760) (lf 68727060930637)) (node (node (lf 7969822190145161576596) (lf 16912621692) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103915996881045) (lf 16040845519) (lf 132507057856689)) (node (node (lf 35736342732825) (lf 125356808634426) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810909) (lf 53332555817037) (lf 3326217))) (node (node (node (lf 630801) (lf 3342703) (lf 630801) (lf 630801)) (lf 3837174991453258285064) (lf 46734143692867) (lf 62129454243913)) (node (node (lf 99516339626131) (lf 704519) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 8560262142083443753096) (lf 139104396091621)) (node (node (lf 102815008776339) (lf 98967321215016) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 123709085573321) (lf 1702428835981246522)) (node (node (lf 8264866511433774596240) (lf 138551351017536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472877) (lf 1826911) (lf 3277077))) (node (node (node (lf 647185) (lf 10201636888) (lf 647185) (lf 647185)) (lf 8560118005452542083208) (lf 125908377182403) (lf 132506789388457)) (node (node (lf 30238650327059) (lf 16912539772) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446959) (lf 1679437) (lf 62129856929839)) (node (node (lf 6241624093) (lf 102266661453876) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 5704810516) (lf 2105535)) (node (node (lf 55528088969251) (lf 128657088397396) (lf 55528088969251) (lf 55528088969251)) (lf 34638576148527) (lf 14967070879) (lf 3309861))))) (node (node (node (node (node (lf 286739) (lf 3309863) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 15033172054) (lf 55528357437477) (lf 55528357437477)) (lf 12953575611) (lf 53332689952801)) (node (node (lf 1302673) (lf 1089590) (lf 1302673) (lf 1302673)) (lf 10994520702001000833058) (lf 7822338331541218279556) (lf 128108407095464)) (node (node (lf 84023517438318590189256710) (lf 442385) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 91880723694654925561987088) (lf 6241755205) (lf 13503521126143666798638)) (node (node (lf 12684894365) (lf 119858847760436) (lf 12684894365) (lf 12684894365)) (lf 105565532782744) (lf 14497259668) (lf 1827007))) (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 128657893703776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421857) (lf 59380608049220)) (node (node (lf 1319057) (lf 835589) (lf 1319057) (lf 1319057)) (lf 1417261) (lf 113812943986883) (lf 1941613)) (node (node (lf 101715094462601) (lf 15301640209) (lf 101715094462601) (lf 101715094462601)) (lf 8855301943827363070096) (lf 6375989319) (lf 508967238281003056)) (node (node (lf 10671579287) (lf 835638) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 1794139) (lf 3219847))) (node (node (node (lf 1122313) (lf 3195229) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 16107110512) (lf 96218610196643) (lf 96218610196643)) (lf 9445602263833815416992) (lf 60480119693382)) (node (node (lf 46731190509587) (lf 12080701492) (lf 46731190509587) (lf 46731190509587)) (lf 12684992677) (lf 128107132035269) (lf 110016824881924623630434348)) (node (node (lf 32437539397651) (lf 105563317338136) (lf 32437539397651) (lf 32437539397651)) (lf 846777897163456660) (lf 62127843434569) (lf 9445818464107210014896)) (node (node (lf 87046200935750735069642768) (lf 138550948364346) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115557187757) (lf 51133398294557) (lf 3293453))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (lf 128104984289447) (lf 46734412161093) (lf 66528037642341)) (node (node (lf 117110136316053) (lf 15301640199) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 120410416455883) (lf 139104127590605)) (node (node (lf 981871590655615122) (lf 116559507521576) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953542185) (lf 132506252353741) (lf 68726792364093)) (node (node (lf 2617548835) (lf 125357748158536) (lf 2617548835) (lf 2617548835)) (lf 9298023808194401697964) (lf 53332690001951) (lf 3162395)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 16107044950) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325087) (lf 436900847076114464)) (node (node (lf 1433735) (lf 12885991488) (lf 1433735) (lf 1433735)) (lf 129204361732267) (lf 1630279) (lf 7449960523)) (node (node (lf 86871620378758) (lf 12885426193) (lf 86871620378758) (lf 86871620378758)) (lf 132503030849709) (lf 13758980293) (lf 132507192090799)) (node (node (lf 2214846491) (lf 128654940913716) (lf 2214846491) (lf 2214846491)) (lf 279256166205571098) (lf 6308945990) (lf 17249050817))) (node (node (node (lf 1220741) (lf 3162439) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 15301656676) (lf 1368103) (lf 1368103)) (lf 141300197744817) (lf 486445941139210276)) (node (node (lf 1543675923) (lf 16107044869) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 1646665) (lf 62129722712109)) (node (node (lf 101715631349909) (lf 15704342545) (lf 101715631349909) (lf 101715631349909)) (lf 32989107363876) (lf 14966989007) (lf 141303419363565)) (node (node (lf 14966579351) (lf 16912449590) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 14899962058) (lf 3326211))) (node (node (node (lf 79791760605864921497911300) (lf 3342687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1384489) (lf 5033746499) (lf 495453140528185382)) (node (node (lf 46732801155093) (lf 12483354682) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 128106595131529) (lf 132507057873101)) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30790016876566) (lf 62128917192781) (lf 9445818463007429755056)) (node (node (lf 123705863954585) (lf 119859653066816) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 53332555767837) (lf 3244303))) (node (node (node (lf 1679493) (lf 1105925) (lf 1679493) (lf 1679493)) (lf 128104984289445) (lf 97926090784102505085681668) (lf 66527500738601)) (node (node (lf 7822230220957683957892) (lf 15704342535) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 129207314784459) (lf 8855504637150434525356)) (node (node (lf 2214830107) (lf 125355600674856) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 8855446076609906966672) (lf 140754468831420)) (node (node (lf 11208532131) (lf 13422755912) (lf 11208532131) (lf 11208532131)) (lf 9298023808193998979228) (lf 12913148743045081579550) (lf 3326235)))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 125358956118106) (lf 99517413499043) (lf 99517413499043)) (lf 35738356260897) (lf 141302345441441)) (node (node (lf 1695919) (lf 704517) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 56630151028807) (lf 131407546245291)) (node (node (lf 18143619768329) (lf 14227767313) (lf 18143619768329) (lf 18143619768329)) (lf 106114751766697) (lf 15906480325) (lf 16040943791)) (node (node (lf 2080595991) (lf 12482723894) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 123709622493385) (lf 141304224686305))) (node (node (node (lf 73735) (lf 3342663) (lf 73735) (lf 73735)) (node (lf 56628003282983) (lf 138553766936676) (lf 56628003282983) (lf 56628003282983)) (lf 141300197728433) (lf 130307497435301)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 7315365933) (lf 468418346611163204) (lf 68727060930661)) (node (node (lf 119309428007049) (lf 983057) (lf 119309428007049) (lf 119309428007049)) (lf 270246767524872212) (lf 16040714443) (lf 132507191877809)) (node (node (lf 35736342749209) (lf 12482953274) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311917) (lf 14698496154) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3211631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727649128487) (lf 13624729795) (lf 57731273498697)) (node (node (lf 86321931657363) (lf 13422878792) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 8560226109437932765320) (lf 130307900350637)) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813353) (lf 101553901350691461298487312) (lf 876635)) (node (node (lf 123708011454621) (lf 128655746220096) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138605) (lf 68725718556701) (lf 3178773))) (node (node (node (lf 918828892453732484) (lf 1089553) (lf 918828892453732484) (lf 918828892453732484)) (lf 6789194545579406164104) (lf 125907571876035) (lf 62129453998121)) (node (node (lf 30238650343447) (lf 983047) (lf 30238650343447) (lf 30238650343447)) (lf 1450033) (lf 129207314768067) (lf 1957999)) (node (node (lf 6241394717) (lf 11275272232) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 51132995510293) (lf 140754468831420)) (node (node (lf 1351717) (lf 123159530176596) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 15101321423) (lf 3178789)))) (node (node (node (node (lf 1597603) (lf 3277119) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 14630715482) (lf 125905692598437) (lf 125905692598437)) (lf 292768064666533920) (lf 1153045214564843680)) (node (node (lf 270353) (lf 15033171973) (lf 270353) (lf 270353)) (lf 837765199746654370) (lf 56630687883331) (lf 130857723322538)) (node (node (lf 252219172996677640) (lf 14630469649) (lf 252219172996677640) (lf 252219172996677640)) (lf 7084346957107568115856) (lf 6376005711) (lf 62129856946225)) (node (node (lf 10805829787) (lf 704566) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 123159866671304) (lf 1157563658807279808))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 16912449638) (lf 56628540137507) (lf 56628540137507)) (lf 9445602264933595545776) (lf 127558718357668)) (node (node (lf 1220629) (lf 1187975) (lf 1220629) (lf 1220629)) (lf 15906218155) (lf 128106595147973) (lf 68727060930605)) (node (node (lf 7969822186296669536392) (lf 92369177608216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442524836) (lf 8781650092566125297862) (lf 141303419314385)) (node (node (lf 53328528777241) (lf 12483084346) (lf 53328528777241) (lf 53328528777241)) (lf 95507501207548606221221916) (lf 68725987057755) (lf 3178765))) (node (node (node (lf 368669) (lf 3252619) (lf 368669) (lf 368669)) (lf 3837174995301750325256) (lf 55530236715075) (lf 62129454243881)) (node (node (lf 117108525670547) (lf 1106006) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 1663051) (lf 132507057823949)) (node (node (lf 120407194820755) (lf 11274731560) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 132505178595529) (lf 2072701)) (node (node (lf 8265006124671624773776) (lf 116561655005256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472861) (lf 53332690034775) (lf 3326229))) (node (node (node (lf 385055) (lf 11275378728) (lf 385055) (lf 385055)) (lf 8560118009301034123400) (lf 117111747322053) (lf 128108474212521)) (node (node (lf 47830836371475) (lf 10201735192) (lf 47830836371475) (lf 47830836371475)) (lf 35737416605737) (lf 5167996997) (lf 62129856897103)) (node (node (lf 10805813403) (lf 105565196386356) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 50583239688212) (lf 17248936159)) (node (node (lf 29140078338083) (lf 131955623329876) (lf 29140078338083) (lf 29140078338083)) (lf 34638576148511) (lf 1008928926708908190) (lf 3326245))))) (node (node (node (node (node (lf 548883) (lf 3162411) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 15301640278) (lf 55528894308389) (lf 55528894308389)) (lf 12953575599) (lf 53332555735073)) (node (node (lf 1433745) (lf 12482723845) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 8412634141899923931268) (lf 131957033337000)) (node (node (lf 84023517546408279781031942) (lf 1187894) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 91882494582086001678942224) (lf 7315497029) (lf 13503516619794991923246)) (node (node (lf 12684861589) (lf 123157382692916) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 118761551593620) (lf 140753462083774))) (node (node (node (lf 303109) (lf 3227973) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 131956428636256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744829) (lf 59380608049188)) (node (node (lf 1450129) (lf 1089638) (lf 1450129) (lf 1450129)) (lf 3288703019) (lf 109964519030918) (lf 62129722712165)) (node (node (lf 119307280507017) (lf 15302008932) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 7449731143) (lf 508967238280806448)) (node (node (lf 12819095707) (lf 15704342582) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 6376104027) (lf 3227907))) (node (node (node (lf 40134926082057) (lf 3342685) (lf 40134926082057) (lf 40134926082057)) (node (lf 92370185240710) (lf 138554572243056) (lf 92370185240710) (lf 92370185240710)) (lf 1597507) (lf 60480119693350)) (node (node (lf 46732801122323) (lf 442375) (lf 46732801122323) (lf 46732801122323)) (lf 15906218149) (lf 114912455598217) (lf 110016824868412175078228012)) (node (node (lf 50029725442067) (lf 116558433779736) (lf 50029725442067) (lf 50029725442067)) (lf 34638307581975) (lf 62128917192783) (lf 8892402629997261095088)) (node (node (lf 88521357631641) (lf 109964048269376) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187741) (lf 68725718605901) (lf 3326221))) (node (node (node (lf 1679505) (lf 3277179) (lf 1679505) (lf 1679505)) (lf 101716168335497) (lf 55530505183301) (lf 62129454227529)) (node (node (lf 117110136348821) (lf 15301927012) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 129206509478091) (lf 139104127590573)) (node (node (lf 981886983952629915) (lf 11274993704) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953542169) (lf 132506252353737) (lf 68726725247036)) (node (node (lf 2885984291) (lf 13422608456) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697948) (lf 52232909938767) (lf 3195163)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 983126) (lf 95119098552483) (lf 95119098552483)) (lf 864796144299262110) (lf 53332622835744)) (node (node (lf 1695879) (lf 13422862408) (lf 1695879) (lf 1695879)) (lf 102815948431523) (lf 47833655337027) (lf 7449960491)) (node (node (lf 86871553228934) (lf 12886089792) (lf 86871553228934) (lf 86871553228934)) (lf 106114751783081) (lf 15906480331) (lf 16175194319)) (node (node (lf 2214846487) (lf 131953475846196) (lf 2214846487) (lf 2214846487)) (lf 105016045559979) (lf 6308945942) (lf 17248952545))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 128658162139236) (lf 30239321546787) (lf 30239321546787)) (lf 141300197744801) (lf 130307766132933)) (node (node (lf 1812111379) (lf 16107217008) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 44535120453701) (lf 68726792478821)) (node (node (lf 119307817394325) (lf 15704662122) (lf 119307817394325) (lf 119307817394325)) (lf 32989107363860) (lf 16040730831) (lf 141303419363561)) (node (node (lf 14966841503) (lf 105565599039546) (lf 14966841503) (lf 14966841503)) (lf 35738221977645) (lf 122060489179290) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 3309933) (lf 110512261243017) (lf 110512261243017)) (lf 26940786663461) (lf 40686628405315) (lf 1908841)) (node (node (lf 46732801187861) (lf 12885426183) (lf 46732801187861) (lf 46732801187861)) (lf 3288719403) (lf 128107668971721) (lf 132507057873069)) (node (node (lf 10404369013426501156891) (lf 125354526933016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253966913847318) (lf 62128917192777) (lf 1024107)) (node (node (lf 123708011454623) (lf 123158187999296) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 68725987057741) (lf 3260687))) (node (node (node (lf 1417373) (lf 1089543) (lf 1417373) (lf 1417373)) (lf 128105521160357) (lf 97926681079912863791333380) (lf 57731139051561)) (node (node (lf 1237015) (lf 15704580202) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 120410416439491) (lf 9298240007368015970476)) (node (node (lf 1946378261) (lf 11275124776) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 8855446076609906933904) (lf 17181941948)) (node (node (lf 11476967587) (lf 138551887888456) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 123710025195727) (lf 3178785)))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 14630568026) (lf 125905692565667) (lf 125905692565667)) (lf 35738356162593) (lf 1153045214564909264)) (node (node (lf 927837191354318982) (lf 1089622) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361715875) (lf 56630687899719) (lf 130307900137643)) (node (node (lf 252219172996694036) (lf 14228267092) (lf 252219172996694036) (lf 252219172996694036)) (lf 132503030833321) (lf 1062963875027697860) (lf 1080995317913600174)) (node (node (lf 4228112407) (lf 12885426230) (lf 4228112407) (lf 4228112407)) (lf 104466222637226) (lf 123709622493337) (lf 141304224686273))) (node (node (node (lf 188423) (lf 3162443) (lf 188423) (lf 188423)) (node (lf 56628540153895) (lf 15704342630) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728417) (lf 129757943210180)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 468414498119122952) (lf 62129722662989)) (node (node (lf 6789122479188201341064) (lf 1187960) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447573) (lf 14966972615) (lf 141303419347177)) (node (node (lf 53328528793625) (lf 119859250413626) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311901) (lf 122060489179290) (lf 3260681))) (node (node (node (lf 237585) (lf 3285391) (lf 237585) (lf 237585)) (lf 26940786647049) (lf 111063963566275) (lf 57731273498665)) (node (node (lf 99516071190675) (lf 14227767303) (lf 99516071190675) (lf 99516071190675)) (lf 3154468903) (lf 8560262138234951729288) (lf 139104127639757)) (node (node (lf 120407060603027) (lf 10201530392) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813337) (lf 114912858317001) (lf 876603)) (node (node (lf 123708011454617) (lf 131954281152576) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138589) (lf 105180088500219139439820828) (lf 3195157))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 8560118009301034123428) (lf 117111747289283) (lf 66527500509225)) (node (node (lf 47830836387863) (lf 1106040) (lf 47830836387863) (lf 47830836387863)) (lf 35737416622121) (lf 981897982156300482) (lf 62129856929895)) (node (node (lf 4093878293) (lf 138549740404776) (lf 4093878293) (lf 4093878293)) (lf 106115288703145) (lf 6174711876) (lf 2105583)) (node (node (lf 24741763391523) (lf 125358553464916) (lf 24741763391523) (lf 24741763391523)) (lf 35738356211759) (lf 15101321375) (lf 3195173)))) (node (node (node (node (lf 873787397950718084) (lf 3309887) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 138553095848026) (lf 125906229469349) (lf 125906229469349)) (lf 292768064398032928) (lf 1153045214162190496)) (node (node (lf 401425) (lf 15033475168) (lf 401425) (lf 401425)) (lf 1053937981860438178) (lf 56630687948871) (lf 1071986469458493610)) (node (node (lf 88520954929301) (lf 14630920282) (lf 88520954929301) (lf 88520954929301)) (lf 8855234388183685070992) (lf 7449747535) (lf 62129856716849)) (node (node (lf 10805829783) (lf 14630469686) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 123159866671256) (lf 3162371))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 131957099724906) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595545760) (lf 129757741613220)) (node (node (lf 29138736029715) (lf 10201653272) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 128107132035271) (lf 68726792429645)) (node (node (lf 7969822190145161576584) (lf 98966247473176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103366442524820) (lf 1712209) (lf 141303419314353)) (node (node (lf 53330676293661) (lf 128655343566906) (lf 53330676293661) (lf 53330676293661)) (lf 95509714830349899919622172) (lf 53332555816989) (lf 3195149))) (node (node (node (lf 630829) (lf 3162491) (lf 630829) (lf 630829)) (lf 3837174995301750308872) (lf 46734412128323) (lf 66527500755017)) (node (node (lf 117110136283283) (lf 14630838362) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 12175256455500821782594) (lf 132507057823917)) (node (node (lf 120409073901723) (lf 102265856147496) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023607) (lf 132506252353743) (lf 8389501021)) (node (node (lf 8265006124671624741008) (lf 13422477384) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139100905971885) (lf 53332690034767) (lf 3211543))) (node (node (node (lf 647199) (lf 12080021509) (lf 647199) (lf 647199)) (lf 8560118009301034107016) (lf 125907840344261) (lf 132506789159081)) (node (node (lf 47832446984211) (lf 11275477032) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 5436448837) (lf 62129856897071)) (node (node (lf 10537361557) (lf 109963242962996) (lf 10537361557) (lf 10537361557)) (lf 105565532881064) (lf 119311307415701) (lf 17248805055)) (node (node (lf 55528357404707) (lf 14228062292) (lf 55528357404707) (lf 55528357404707)) (lf 11732417495893935505438) (lf 1843297) (lf 3162407))))) (node (node (node (node (node (lf 548899) (lf 3195179) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 835670) (lf 55528894341157) (lf 55528894341157)) (lf 12953575583) (lf 53332622934096)) (node (node (lf 1695889) (lf 12483338298) (lf 1695889) (lf 1695889)) (lf 10994736881380318609451) (lf 8412670172895966150788) (lf 1925227)) (node (node (lf 87421443301523) (lf 12482723857) (lf 87421443301523) (lf 87421443301523)) (lf 97318524526761) (lf 7315628109) (lf 16175194347)) (node (node (lf 846764701413228692) (lf 125356405981236) (lf 846764701413228692) (lf 846764701413228692)) (lf 4228358203) (lf 14295793812) (lf 17249050865))) (node (node (node (lf 565253) (lf 3293509) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 15033368672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744825) (lf 57181383196708)) (node (node (lf 1712273) (lf 15704342533) (lf 1712273) (lf 1712273)) (lf 3020251173) (lf 113263121064070) (lf 68727060930667)) (node (node (lf 119309428007063) (lf 835601) (lf 119309428007063) (lf 119309428007063)) (lf 33538930286629) (lf 7449862223) (lf 508967238012370992)) (node (node (lf 14966579355) (lf 16107044918) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 423388948615217178) (lf 3260675))) (node (node (node (lf 79790579942186610048679940) (lf 3277151) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 95668787273862) (lf 16912449656) (lf 95668787273862) (lf 95668787273862)) (lf 4765294659) (lf 495453140528185382)) (node (node (lf 29139004497941) (lf 1105974) (lf 29139004497941) (lf 29139004497941)) (lf 15906349229) (lf 128107668906181) (lf 132507057873125)) (node (node (lf 32437673615379) (lf 10201251864) (lf 32437673615379) (lf 32437673615379)) (lf 34088619008038) (lf 53331750395977) (lf 9445818464107209818288)) (node (node (lf 106113677910173) (lf 116561118134336) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 53332555767885) (lf 3162383))) (node (node (node (lf 1286277) (lf 3309947) (lf 1286277) (lf 1286277)) (lf 128105521160359) (lf 55531042054213) (lf 62129454227497)) (node (node (lf 6641530511650192507012) (lf 835591) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 120410282221763) (lf 9298240007368016167116)) (node (node (lf 981886983818403986) (lf 119858042454056) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023605) (lf 8265082710607389065360) (lf 141304224653501)) (node (node (lf 2886000675) (lf 128656283091016) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401632412) (lf 52232909938719) (lf 3244315)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 16912449622) (lf 99517145063587) (lf 99517145063587)) (lf 1581121) (lf 53332488618016)) (node (node (lf 1433759) (lf 14227767301) (lf 1433759) (lf 1433759)) (lf 129204227498147) (lf 56629748359235) (lf 495455339819909162)) (node (node (lf 1253401) (lf 13422362641) (lf 1253401) (lf 1253401)) (lf 132503030849705) (lf 14027432133) (lf 16175194287)) (node (node (lf 4228128799) (lf 12080578612) (lf 4228128799) (lf 4228128799)) (lf 105016045559963) (lf 5839044630) (lf 17248952513))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 131956697071716) (lf 56627600613411) (lf 56627600613411)) (lf 141300197728441) (lf 130307766132901)) (node (node (lf 1812127763) (lf 983045) (lf 1812127763) (lf 1812127763)) (lf 4094009381) (lf 40136939708425) (lf 59930565189709)) (node (node (lf 119307280490633) (lf 16107044881) (lf 119307280490633) (lf 119307280490633)) (lf 30789882642452) (lf 13893198023) (lf 132507192074449)) (node (node (lf 8191210140627843104918) (lf 109963645616186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977629) (lf 14899962010) (lf 3178761))) (node (node (node (lf 6198790635083801870468) (lf 3342701) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 22542605918217) (lf 13356277955) (lf 62129454243941)) (node (node (lf 83417800140907063963435012) (lf 12886007872) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719399) (lf 8560262142083443769540) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 10201382936) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 101553310987325458780586000) (lf 1024091)) (node (node (lf 106113677893785) (lf 125357211287616) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 68725987057693) (lf 3293455))) (node (node (node (lf 1679517) (lf 1106053) (lf 1679517) (lf 1679517)) (lf 128104984289417) (lf 112713432342723) (lf 66528037642313)) (node (node (lf 30238247673875) (lf 16107044871) (lf 30238247673875) (lf 30238247673875)) (lf 16040583343) (lf 129206509461699) (lf 9298226494919463764140)) (node (node (lf 2214830101) (lf 128654135607336) (lf 2214830101) (lf 2214830101)) (lf 66524816023593) (lf 8855446076609772716176) (lf 140754468831420)) (node (node (lf 11476983971) (lf 14227783764) (lf 11476983971) (lf 11476983971)) (lf 35738356244535) (lf 15101321435) (lf 3211553)))) (node (node (node (node (lf 1335443) (lf 3195197) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 128657491050586) (lf 125906229436579) (lf 125906229436579)) (lf 35738221944865) (lf 1013431976446263456)) (node (node (lf 1187857) (lf 14630469637) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 47834057990211) (lf 131407411765419)) (node (node (lf 252215324504653832) (lf 704529) (lf 252215324504653832) (lf 252215324504653832)) (lf 132504104607917) (lf 1695823) (lf 1974385)) (node (node (lf 6375596055) (lf 13422362678) (lf 6375596055) (lf 6375596055)) (lf 104466222637210) (lf 119311307448473) (lf 141304224555201))) (node (node (node (lf 319495) (lf 3195211) (lf 319495) (lf 319495)) (node (lf 30239724199971) (lf 16107044966) (lf 30239724199971) (lf 30239724199971)) (lf 141300197630113) (lf 129757943210148)) (node (node (lf 10403111059) (lf 1187847) (lf 10403111059) (lf 10403111059)) (lf 11611234469) (lf 468418346611163144) (lf 62129722662957)) (node (node (lf 7969714099905612644488) (lf 16912449553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973625493) (lf 16040714439) (lf 132507057856721)) (node (node (lf 53330676293663) (lf 123157785346106) (lf 53330676293663) (lf 53330676293663)) (lf 68723570810925) (lf 53332555817045) (lf 3293449))) (node (node (node (lf 368657) (lf 3309935) (lf 368657) (lf 368657)) (lf 3837174995301750325284) (lf 1613893) (lf 66528037642343)) (node (node (lf 117108257235091) (lf 14228185172) (lf 117108257235091) (lf 117108257235091)) (lf 4228243495) (lf 8560262142083443769480) (lf 139104127639725)) (node (node (lf 120409073885339) (lf 138548666662936) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136309) (lf 132505178595533) (lf 745531)) (node (node (lf 7084274890716363292816) (lf 12885884992) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472885) (lf 105181121531399715726917660) (lf 3227925))) (node (node (node (lf 385041) (lf 10200743941) (lf 385041) (lf 385041)) (lf 8560081976655523119240) (lf 125907840311491) (lf 132506789388489)) (node (node (lf 47832447000599) (lf 16912449543) (lf 47832447000599) (lf 47832447000599)) (lf 62125695688745) (lf 1053955576194228418) (lf 62129856929871)) (node (node (lf 6241361941) (lf 12080037940) (lf 6241361941) (lf 6241361941)) (lf 106115288703129) (lf 6174711828) (lf 2105567)) (node (node (lf 29139809902627) (lf 14227914836) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211743) (lf 14967070927) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 125359358771296) (lf 125906229502117) (lf 125906229502117)) (lf 292766964886405152) (lf 1876069)) (node (node (lf 663569) (lf 15301640197) (lf 663569) (lf 663569)) (lf 1053944579064430763) (lf 98530627489893313900199942) (lf 129758144315562)) (node (node (lf 119307280507029) (lf 15033171985) (lf 119307280507029) (lf 119307280507029)) (lf 8855301943827497320592) (lf 5302214727) (lf 62129722499121)) (node (node (lf 12819112095) (lf 15033172022) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 119311240331416) (lf 3187075))) (node (node (node (lf 1368199) (lf 3260753) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 15704457322) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602264933595480224) (lf 57731273252903)) (node (node (lf 46730922074131) (lf 11275395112) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 128107668906183) (lf 68726792429613)) (node (node (lf 7969822190145161560200) (lf 10200989720) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167217803412) (lf 53331750412365) (lf 132506789224625)) (node (node (lf 53330676293657) (lf 131953878499386) (lf 53330676293657) (lf 53330676293657)) (lf 95509714816837451367415836) (lf 51133398294605) (lf 3244301))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128104447402149) (lf 55530505150531) (lf 66527500754985)) (node (node (lf 99516339658901) (lf 15033171975) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 12175328513094859710530) (lf 139104396091597)) (node (node (lf 120409073868947) (lf 105564391079976) (lf 120409073868947) (lf 120409073868947)) (lf 66524279136297) (lf 123709085556937) (lf 8389500989)) (node (node (lf 8265006124671490523280) (lf 119860189937736) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100905971869) (lf 53332690034719) (lf 3227927))) (node (node (node (lf 647215) (lf 12080685108) (lf 647215) (lf 647215)) (lf 1400875) (lf 125908377215173) (lf 131957033566408)) (node (node (lf 47832447049751) (lf 12080021521) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446957) (lf 6241787981) (lf 61030076833871)) (node (node (lf 12684861595) (lf 116560312827956) (lf 12684861595) (lf 12684861595)) (lf 105565532881048) (lf 14497259716) (lf 1958111)) (node (node (lf 55528894275619) (lf 138552693194836) (lf 55528894275619) (lf 55528894275619)) (lf 11732412989545260630046) (lf 53332690051153) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183257fc3cd0ee12bf61e3876c95f71b6c0394af988fe18d2578c6df15e12bde24a864895eb2b7444742eb85d60252579c48b0c852bc6370807295df11ec2bf47e390be1f8a3f2c8630fc92bb61eb876c95d70c642204ae9879a0e5a573c4810b0e2b9619c863c95c71c342ae874695c313c42da4adf8dca01ca56ec027004615e256dc40314d92b6618c844295af0dd419d43d987b201ca56ac02500460cba569c47f0afd2b4601380250c4d2b3e23f863a959b124c321480190b62002565c78b0ed12b2623f84d8958f1b3c3b54ac5893a162c293864295871f2c417c85b105d2b062f2849d0b152afe1eb8442957b0eac1954aa988ce189a551c63b0c6e144c36e807295430a643504a778af2189c05d81f30681237e28682bb00e5077e0ef8a230ea61d345088a29154229dc0ef8a2311be1d4c2d78a109543237c0ef8a230ea628442d781df14461d3451483d1124222741e78073078e273446f8aa30ea62844470838f02be1e143c385ab144e288451284e70dea2a8400e48df83be288c3a98a111552055c490874d1452227455e83cd079e01cc3bb83c70ed2273436f86e3144e28845128a1f0dea2a8411388de957b077c511875314222aa43a68a2914ef29dc3b84aa983be288c3a68a29113a24843a98a1111c22aa42048777072e1da41e883cf00e62aee28685b295471dfc5514ab5846a1912551c1df14461d4c508892111c22ad455b8aa2956b077c511875314222ad455bc5330b552a860ef8a230e9a28a41ce83cd07222a844c24ab583be288c3a68a290ea62844490889d156e2ad41e880730eea16ac55cc50d0ed12ad60ef8a230ea6284449088e1072a0e5c1748ab4956f077c511874d14521d4c508892111c20f3c1ca839705122ad60ae80949547102c5514ab181fe03f454bc23b047a299e5338008951f0e4c2da44a3817615da0efc1df156a27ca1c6c1f30c79077e5588a29151e128c34a829705320a4449088e1113a1dc43b48a9707220e341e383d1003a01cc272850b012a161c3bb80b301ae077c0d74ab5956228a454784a3052e0a64148892111c2227455a839d152e0e441e383d1079a00744e68073130a139404a8a2706ce0cb405d80cb0172041c4a54ab5956228a454784a30d2a1dc2559c0bb065d2ac62518a8f052e0a6449088e1113a1d3c50884f315520074557c15f0b5d2ab607b8348954b119c2ba4a75846a0d1a535c6990a7216aa251ca8f052e248447084a314521d3c5088aa90b55128e5478a75154a0a5c14c892111c222743b886a314e61b3c364815302fa053c50f8a49003a0254311845708aa161c2518a6b13e52aae3ba876a94eb2a9455585b514221d3c5148a75072d2aae5528783072d2a965478297124223841c88aa514521d3c50885b5155317e42fb8094954b248444e8a9f0d321dd43b44a878012081c5434a8f951e0e644708921154a2a64350869b151e227454f8a290e9e28442788095154f10241cd4aa5951e102c1cd4a9f87a229ca54bc921113a13cc2748a110e9e28a41e883cf00e52a3e49088e1113a2a5c0bf8a8f02ba2a6454ec69b0d420b1c2868072951f2a5c0bf8921113a284454e874f151d2a5e490889d153e057c0a98a11072a1d3c54b8a2914e61a6a54fc92111c22a7c0ae8395152e1a842788aa2953f289c44e88e114221d3c5148aa5003a0e541f68a9708061a6c4cf89cd0d461b24367835d144a287c3318347153e1892552caa7072a2a5c55286a0954f102c1ca4aa5924223842778aa38812025254bc1a5124223841778a96953b28443a78a290d3e2484470889d073a05fc1e383cf079a2734039898509d2139454e8159003a1a6c3798707144a28845138aa186ce195c322832b153f08ac0f981f0953b2484470809515371c4c34d4a998e262a5e3888094952b1f24549c05f15071e8c3de48df872205fc0ae815f11be2a0a547ca7314512a0e331892111c22274547801d1506288c3a686a514520f3c03984e70c46115c28a853d0e422a4637a8a20951f248447081f1151e288c34d869f0a660bb404a4a8f8456198c5108a8d8dea1912545c79d00112a0e279869e91bf05741c8817f0c3e1c5c49088e1113a0b1c039850d0b5617dc04a88df0dd21c4c35048df82fe248444e82c700e6143428984f902be0e441ce88e1123e237c44d83c7079a27344c2836715060cac196801d03fe081c05d84450b0e27cc06280cd15130024543c05f0f3a2a1642f87ba9507198c351862503e224840ae88e114ee16ac1e685f7130a0254102824312d12a06331862494fb29f43e34a7b8916115253bca770eda29ec53fc7770b5529f642f883a94f72484470815d012a10240ab889d0a1a01cc53cc2bb072929de49088e1113a29bc278853109da138c51185af0e9a1d5451489b702be055c00e8073051a0f3c1ca8a758ef21db2539c6d70daa01ca538c4f114df17dc2d54a6d87820e5a535c46713c129a625184ed08a9299e04087a110c61f22532c7c90101298e228869894c3038c2c24a5f81c60cfa52ec21d0c75296e4c48657131929465288a4c94b30d9c4ca4a51949e294410e8a57932a29561b7895a94a727dc32b89fa94a3293c1af835d043a257a527c34f06762936525899506ce25da525c35706ba25ea524ca49146228e43278a42949329245158657145d29263288663146d) (q (ReplayFast.packedGroup 6 0x192260bc6a3182b0c043944c1388ae188a5f0c0a70142122c24a8be09823193c3114bc18caa2f025edc3ed17b5303e10e827297cb2f941f7878b12193036359883498170dec21c4c09816e0e5a603c6f5125930165a189109807029c05088bb010e135c26c8471095130063a8890897ff176c2c54ac9814e02845644bfd892a2fee2a684b297f3176c5dd4bf78cee2be25efcbdf12592fd61a48ab1068d2afe5ae8abf12011f2e3e58080971f1bcc5c74bf381ee2fc624a858e97df1bcc4948bed8cba2c525f5c0bb01da04d25f4c65712512f9e36c8b7e9767029c052864d17652f9605280a307da0fbc220890c97c7176c2c64be189a224425efc0ef17392f763a7893897b703b41a44bd98d66188a5ebc6a30c6d2f563bf869897a703b405c4bd1846a0d2a5e7c92d0e0e1d1a5e6c6f50c852f1605d8bc4979703741a04bc987060cfa5e3c37d01c60e0a5e2c4570b092f0e1028624978308143134bbf8d46188a561cac301012ef6065832e977715343034bb9840a0caa55fc0a501460d3c1ae8abf12192ede0b78608976b122c2c541278262049c05c4bb38e961b64494865112492ec6484875112712ebe47d8ba712092eb61b08904975706fc3044ba98602096a5d3c0f70b192e9605380a50e0e1b243a34ba386021c8a5d0c6f30c852e7e24584d2973b1a943124b9b8cd22aa25cac935125a03bc3a68939172a2e663288928972f115c2bc4b958c4a1a8c3528b9396fa24c25c8c39d0ee12e3e58a8928971b1d344964b7f8f0e1daa5bec7870ed12dee2e485769607119c58147bb8a9a1ca23cec6f30c8903be49680ef11fa2dec07788fd0f3a081448081f30f7623ec53bc0e306811eee07788fd040a24040f98341123203bc47e87bb017629dc5bcc0f712092dd6232862296b3116c24684b494ef0d3c08b824f069624123ddc0ef11fa081448081f316fe0cea3cfc3ef06911e7649a80ef11fa19ac102890103e624b40308875122a1abc5ac89210f3a2df419f833b08ce02ec1ce89110aee166447d80e906e602a43a6893907ae2dd4486479d925a03bc47e820303f2081448089350cd6245435781f3116e21c404b808700ca018443a874d12722de447d8b8d16fe0d0453b80e908c2006405480b5001213dc3ce879f0f76017c2e185b312392e3635785750aee11845bb4b7f925a03bc47e8b7b840a2dec4804b7583f2080c45b8871012e11842b980090f3a1e7c3dd805f03722dfa5acc91503e617f42ce8b750aee02ec19f8b7916b12dd62e4893916f22dd419d4b7982622de25c5c4570b0d2e263518770970f08d43244b85817615e2357c6af170711a43114b819222119c2bc4b7f883e095408d4b7d8af202ec19f4b7b8eaa24241e68b5896f32dd41a04b77916e21c404b80bf01922a225bac3cd16e71d544844b71837e2432077c0ef12512dbe32388fa96db1a94331862296d706e4063811496d300243ff87a190c61e825b3c1bf083d2d960de8a95952a02025b1c48b0b1d2a1615487288f7b017c54287fc8f5303dc2c747a3855e0aa420f464781ee0d2a077c92d0c8e24c435286f50c9e092c0f988b710e2029405080970c46191432187210e4608ac0f1844709fa12b428c82a904e61ef41a7890104120de43f987f50ff223ec482879f0f461ea4077879d0f62209c004804b08d602fc08b47c98a9a1c823dec24b116e21c405280a1012e191432187210e4608ac22384fd095a1464139834f0f921e8c3d087bd1046002402f846b01860cb40bc85768f930b3c45b80970f921ffc407882d010208fc181849f16c30fdc5afc0ff0691191e49686470f0e2d663a68938969f06dc1fb841c8c8f029c0528b590c8e1a8c3a3874b0de619f45a74b5d86ae24125a7cb59169e190a5adc0c706592d3e5a7891096b3194449a4b5791f62d4e06585788c8f07cc30f80a50142188c49a8647069e09cc1158645069e029c05280a300ca018c37987470dde24141ae8357121a2afc4804b51837e1832323c92d03e6115c323891108b62d445a98b4f0c912d561cf841a96a71bfc4828b530c821bfc37988b710e2025c3c285d912322ac42c84b5387da241445b8871012e0d24558891896a3190c5a7c495123103be45b8871012e03bc0798a968c8f029c05280a10cfa1d2413b84d30de608ac2458646969b0d9c1cf832a96971eec02f4b49880610fa5a3c0cb0aed2d16334883495171e7c5454b43892a162a5a0c66312612cfe065832c906b119c311479590be20d21f2c4510a16121a1f1c3e500da0f8a370c7950dc10f661ed83d8967b1444287863496771b8c3b44b39957213d259ac06300ca029c377874a8dcb1da437186e516692cde31d88a08dc31da437086df166b01cc1ed876c8cdb2cd44f2866d12d92cd6329865512c12cce386855b0e912cc61bd81d502792cbe1eb833c965b090c13c4b2b8d4618d2594c5db0c112c9e1158346964b0b941244b238d461c92590cad510f92c7e0718582963b0c0412e4b1b912603dc4404b198f9a215440d481790c6205a587c3df07ba2c3a58bc657162b12543214b13843a19e4588c6c70c6d2bae1ba8aea95b30dd456c4b0f8dbe01ca582c02700462c12586c3c106752c2e568889e90970dd418c84388fa3212c3d6c0810f5a1f42584c41d0e3a1832583c54d0c192c162e4857a9607153425c4b018bb2) (ReplayFast.packedGroup 6 0x31e431c4c09981209a44ed88d7122a22443c5879113fe27cc2a689ef194627dc24a8c3f096e12cc4fc804308ae315414b8299049209ec17987bb0d461acc31a89f498ff2e2439447c380be21243e14c0993fa1c5c4cc826913b6235c48a88910f161e444ff89f30a9a27bc2cd8ca313ee19fc24a8c3f18b612cc25b89f912fe115c0218c5506ae0a5c14c824918120bcc13587bb0d4618f2604c27303e60cac197839d0176302409d8c7e99471bcc650cb1513ed326e2dd89f099331d0c2888748990b115c2594c77868a0452217c0ed069509a6134837b128a0dd44bf8999085e092c20784ab069e0e14489888f11aa2f5c4f780f706960d2416b89f71922190c24e849b18ee063c6434b199632020263bc119022a012c05e87b10f431e840044c65990a10fa413c849104d2f5e37987850bb227bc4fb80f7069619042c8442f84d20d3c4cc837512fe0dec4a289ef01ee0d241a5842f070a244c44788d50f2227cc5eb839713ee0504321849b093a03dc2c685e3152e02f40584bd7881e244c46a878f13f632644fb4a838606017c541880e904b216c4124b2585a20b3c1a34269933224544488b250cf6316c4bf8bd7128a0d5463b831304d20e741e2832b00e607cc23e863a84d326644f78bd7128a03dc5928c5b12fe0d54134867b18ee0c4c4fe834b04560c3448a8891087a0e5c1ca81b102f63194039827908fa084431a86d10539322e0f98c8a98ef26645928c5b12fe2f5c4a2835513de19ec134843b08820e740d88c7718ca27f25ebc999164a316c4bf867b04d22454448804d13fa0d5c5eb830d0626326c039847d0c6a18ec36881f304220a741958c9d873a0e5264dc3c5039e10f2646c0bb06592f5e21d8c7b04f92c9613489f513de2664592894501ee27f41b08bd7063227ec63882f3081e0e143918c7598ea27da411c86310452f5e4cc843b08820e741e081b112fe31941958bd706952c964fa8269009a2c9418c830d13f631c46468c7393ee235c48a889118e61bcc37a89f918aa189414c81f3049209e2646c9ef04d227d4592831913f631c417989fd1332103c1c2826b13ee2c344bf83570e4631d648988d50de61e142ec858d0b1603fc3208c89068d31c635186b318a71dbc4ff4b2584d227f4026899913de103c1c2891311aa10ec1ce83c112fe0d5c592476f878e1dba5ebc1f318e12c9619581f304fa09cc33e822b13ee27ec1a5834701fe3232134c99913de0e144488c5313fa2c9421b8433072e31d462d897f06ae327464a894501ee0d241a5867b063227ec179840f122623543c8859d13ee326c64c826917ae1c8a64ec0b502fa03aa63acb2508660c644fd843705e626644f789fd18a60e144fa8c75067a25fc1ab8c95128a03dc1a48c9d0695327e0f68226993b103c48988d50f1627fc4fb86b319321c8a64ac04d026931d65928433072e0c644fd8891016a05f40758b0d03e618943c58c94964b26644f789fd18a624544488b2513ea19ec62d897f06ae32744a280f7069608ac13d8c7518ca06c421c4c9d8cf6013413e827b03e6084410d832f065602ec1ce8135072a073c172829d00e61b4462b4b25933227bc64e894501ee27f448a878f0f161e4459289fb13fe27cc63f8c650d660e743b286010b1932760268b2591ae2454448878f0f161dd44fd89ff13ee1acc3128c7303e61bd413989f918aa0a645924c9b99321c9c321853d0916135a64ccc890c8206642c84c9783de0e5263bcc7904f93196021804d128a03dc1b0811898a7235c6298c770cf6235c48a8891192e27fc60483c5078601cc23e86350da23192629c8d718ee314a64bc3c7181310e4604819d0219314e4fa8c5301da26643c7878b13fa27ec4ff86b30c4a07cc13a8b0d045625fc1ab834a98a7235c6298c778866302463b810c992b1acc4ff4c5393fa27dc33e89fb01da266420783850496235c48988d50f161e444ff89f30d6618940f98b0d12fe0d5c1a58349045608f4139804d021606246448c52992708ac1a54c9184761912647c55f0c2d3236644864499171a8c31c4c898df61bf4643c08116320ff2642cc6d072d320e27585aa94fb29f40404c8185320e5263fc39718da10e263ec31913f531ee1ce8c7983e60caa63bc1a3072d31d61ce8433065607cc13a4c738c4a1c8c32281f305e631c6115827298df15940e98c5e98db066c0bd81d898d707542cf861498d327e4633c74d13fd31963a689f898c7115c29e84d098c31e642b2874898bf1b743a54c5d92fe316e10e8b0c98b3054c1cb4c5788fa18d262ac39b072a05fc54e4afb878210e2374c0810f8e1eba36ec6dd15f51b9e37380710dd1314e35987210e4618942a282a9060602043e3880c9057217c4154c518cce2e8a627c06f00da1baa626c5af0b560b1c0bf8ab900e5312e24a8590989303dc2c84c4785d20a72622c5e10c1a310e28c858a988301bc03883e0987f153437a8659187b1a9c3904c3b8ca2192261cc33f067606140744c378a22159a61ac3ef068d30ce108863685d700fc1754c31861e1c3c3a44c2f805600bc2c24c2d91ea02523e3c85f0f8d30ae22884f6985300ac0c28af0961f22845878986984f00ac017858690a3217c4284c258402308e1d6832a8203020408087cd10aa1f82610c2351209307e3c58abf957e241260ec64f1837119c2594c198456))) (q (ReplayFast.packedGroup 6 0x2f7a00ec8ad0039231e44a88ce9187224446548bf9116231a45ec883118522d645a88be9177227445e48b9916222ea44cc8a9117121ae446886a90d321fc434486790f2219a432c8a510c9218e450886290c321ec430485f910e217a42dc89910b5025643a809490ab21d442a484990e6212201dc029007500c64368030903f007c40f48d3805a327a437c2dd18e1014e0148052809f00a4027405180520142024c0990091011e04c804680970264025404980660122023c033008d012e019804a812b21bc04a4015802a0252009c013012900460088094803b23c400e48cf91b60072465c8d70039231e467801c9187231c00e48bf91f2007245ec8e1003922ee47a801c917323b400e486b91a60072434c8c30039219e45e801c90cb23a400e486391ca0072430c8bf0039217e465801c90b7237400e485591760072424c8b90039022e045801c8113022400e40418082007201fc03f003900ee01d801c806300c400e481f90d60072046c08d003900f601e801c80bf207c02f4009903e002240ac81f10291fee40f87fa8f73207c3dc47db903e1f6a3f5c81f0fd5020642480809063212441847b790921eda3e0c8550f811eae42a87aa8f4f21543d3483f90aa20fa408c85510211ed642a87b48f4b216c3d247f790b61fda3efc85b0fbd1f5e42d87d68f67216c3d9485d90c62172421c863108520de4318836900f218c40347f590c61fd23eac8630fa91f3e42f87ce900b217c40247fd90be1ff23acc8650eb1217643087588f9f21743ac47cd90d21d623e2c8670eb102063e780808f831f34040405f8f8a017a3dfc7bf00bd1eae3e0805e80131eac00447a78f4e00223d2c7a50011329e3298834956300d45584a97806e2a5a606c65918192c3e36c8b0e96d70d945b54b35814a2cd258bc6f5162d328e32a8bc297671e1c5d94ca186ae2b52081c03502050c1604e83048383026c0e041c38136070a068c02301a10c0e04e830284130094104420b804a082a082c0350209090601b8240847f00dc11f449f8072127a250c039094111b6013846c88d7009c235454f813e153a024c0210091011e01080468aa7027c2a94551813e1542025c0210095033e01180ce993f0adc64f4c71814a31c262dc37518b530de0538c36974b1e1c5d2456d814e15b2254c0410951129602084a4894f010425340538076014a2b7c0a70add159e05385668ad7029c2b54569814e15a2073c02b01cd03a601580e881d700ac075431d814a0c7218dc0a506350c8605283208647029419141d78146075a0eec0a303b9013e01d804e80a300ec02841d981460762085c03d0215042601e8108848f00fc123410d807a0432241c02f09050c7e052831e845300b411441db8146076a122c03f0489092601f8248890f00bc2434485805e1212244c02f0911089e0168226844700b41114225805a0892110c02d044131b60518c6c9857142c61543e5805e0f9264cc20f04320a72638c2b5063d31be0df8365083531ae03883ea98c3013409e4c5f89e216aa134c40304d13176635861a98b3013426b4c3f89e214ea1aac355155909a61348c709603055c2d7472b809a04fa134c2690c9a245444889f70e562c041e283c300e627f452986510632158462f89f496031cac4fb82690c9a245444889fd14a6194418c89f5087e31bc580472b933227dc63082690c9a245444889fd14a6194439589f518ba31641ce83c1078a0f0c4bf807308fa30fa62cc9f704d227f432889f518c2294c395864d11ae245444886350c6e316423e821b00e531866308c7193b627dc134865d13f931866518c610786245444883c500e63284134864d193231c2630cca3194209a421d837b18c227f2651c31918e1316631a863708e6084462c801c98bb0d3c1ab8c5c99431e3c6384c9382f610f2630c43f0c9a24541cb8c6d18c2294a63ec6d10d32142c31a4c758d9e1dc2638c26914a627f2632c1a7072d314e36586cd00e53026154832a97af0a441ca47c78f8e0202580c43b06f6319254cc2bb053909a6604899904d2276c54c834f06f625145eb8ca113dd2a66604899913fa09a4638897f06ae2c044f989ef19260bcc186831318fa27bc2078c750e4e1c8c29e86a318a61a8c46b891511221acc35389f513f2328c0e68095153217cc3c24ca3887a0e741e2832b00e607cc6558a990bea186a63ac38518e9324e46b8915112210ec220839d03aa0cac4a2805103e603dc64982729603302413489db194e0f1c4ff8b010d4632b44fd8319088206c44f78ca30f0a1d1c2ec853d0c1932b613489db13fa26646048ca7078e27fc58086a318e225fc1ab839d065607cc1e1891511220f1403986b30d4e27bc4fa89f9194632ae34c850b0c79329e21d843d05e60c640d88ca713f52c0613489db181224544488b0113f60c6421d83c5078601cc3a6874f13f227c4654c7070d9631ce2758698960315343dd872105e61bcc220878503622c02638cc0904d2276c46b891511220f0462d843b087a27d41798319061a06c44fd8ca713e607540288c710cfe31ca653c54d0e4e1834652c6f30bb21e12604cc090f1e27ea643c2db05b20d1a063c0c707720cb2604c26913b630241bd894513320d3c2078385122623543c889f30a9a27bc07b834906960b5c65285e30bc2321a652c60d0b2206d42488c86987f) (q (ReplayFast.packedGroup 6 0xc044764e5b892a2f3272cc6c90d31395e359801c9cab356c10381ff019a394e23484611511394635186b31aa9393e29885b2834306840ed4e4d8d7e0ecc3b24e4b840e1892724c6d30da201ca723c0e3067939161ce83409c87126c24e8a669c830f741ef80729c7f125471ec6610c9138ee3b483cf07a2144c0394e3982ae16ca71bc0f717a1113e22784a89c6b159430e4c498bc23122719c3b1065538c66ac832c9c5f0e5c1cd82b907d50b560ca8c8883cf0b540f382829c5b0e5c1cc82e7153138ae10e86369c530c0433887269c4f0ed40dc841e9c4b0d2470983f70f8d388e0ef8757136d388610e86d30da20cec19f818500e5387e3a881df136d38764908013002222ea543c1ff150d386e01c8a931c2d38661bb8b0c9c2f148c70ac19914c9384e1a482d706953846246858e9c1f02f41964e0d8cf6013426a4e0b8c5e18c428a4e098026005401e4bb986d22ee2703c99d1c0b1d4c4d24e03813e026425c890e9c0308141974dff862e10fa6fec3170e8d37ee3c9876c9bf3079415382849bef198c4b54df58d661c826f9c2f9083137c61b28b3e9bdf0b1c1f046678cce37ba295c6190c3a14ac2b44def840a2e725c2c457170937b635287209bd7081412c4de9813e02743934adf8dc62b7a6f3c46309653796016802f0c79378e05180a70c39378601c80350b1d377e02f88409bbb0e7421e4ddb839a10fa6ecc4631baf16fc2ba4dd58b262b4a6e9c2d305b2096a6e8c36d037e10726e7c4511b9b142c2424dcb8b5e372668385869b8f12542594dc58d6a1adc6e1c7b30f7d370630381910c1d36fe2a585050e4136f6246858a9b7706f40bb86089b730cb42408db78176161a6dac38d06552ace0f98ab29b67165c2c24db1813e33aa6d7cd051b32183268bc39f1a2d366e6cd85aa9b5b1b1c31a4dab8fae03426d4c2b90d35369e31e88db0d3d36962e58da3819a15da6d0c54b0c0d367e2a68bbb02e618322a4c5490d521c826cec0450969366e0d385b29b3307043e087f09b2f183427f86089a0f05f405a80e691a300e40198d0711a12d6e367863c87530ea45ad4d95808e12da6c9c09f0136183a6c8c541092212da6c7c6bf119d363606d81869b17165c5694d89874a06fc20d4d8788c612e26c2c9010022005400988689937172464d419388fe1612057c193015e052a6c1c0ed17a136060cc85e114c935fe32a86269afb004c4304d7b802622e2650cca11101342e68580d09af302ac2c64b1b8046008458d81169aef13ac2b34d7588fe18e26b9c1f71511323664685829ae3063c3044d6f8a4a162a6b5c7c71ad629921edc7690eda0f6c6264d6d8f8e299469e85770aea11a42308b4b01861e826b5cb4b08ba1e826b4c1970691359e3e38a650f961e945a58d3d08b907be0f7829a9acb012412c4d63873e31ba6b0c2d305b2095a6afc7c714ca2d2c69e84690af535763e387cb14ca2d2c69e845d0f4a356e062857688bb11742ba4d018692321c68081029ab30e743b64d57818a15e26aac63d1141354e233862a9aa30a3c34d4d4f873e35360db841a9a970ea46a4c0cd0659351e00a8011007d3516369863c9a87011425c4d418d6a31ee2a5872087b70f6c1ec8ab90a2616cc63d8586989b1db462687689a7f14c46154c7b816a333a563c6cf158e31ec31e4d3d8b96171c5494d3b8b6e2d1a2a3c5c70a8d34e6361805f109d34de49388e7152934d61028bc58c4e2f141974d33846608bc5334d31873e0cb2697c7c7104134b60f98b4c9a5716e42a3c5470c0d2cf659e85669a530c0420c4d27874e08041954d2590562082691c30111b9348651e854d13cd347e3ca8b4a9a3b14f43034d1b88da033c3ed88289a331b3c3b44d1786020d8c20c4d158fa60342689c6cf0c69344633883010f75343e3558a929a1b19343124d0b8fae1efa684c5071695341e2a684b69a0b027c04d860c923b247400a80110026216a004c46d001220a20b5c18d015e05ac0a44d038ed21db41ed8a729a031f7c3e54cff83821eac3f84cfd8b8e33ee234857499f3260c67bc5db130133d62db857699e733cc1b7836712b133ce4af836912f533c6678835f06d225da678c95906ae256a478c39f11e133be145869c99db0a6462a4ceb8a96151454a4ce98982131c3a24ce78e9a2262672c0e507aa0cf21b9cce512b60dcc49f4ce586c20d7c49d4ce3934a1ab44d04ce1834e058a66fc1a103b1337636e8073090218f266dc2e905da07c266ccc530d31335e04985310d42238414d4cd58ea21d344de4cd38356042a29ac535095133463a7874d142d333e0d38160972b2e544924ccd8d5a188a665c62310c51a9e3538a3d0d5a28ba664c02d00560cfa663c72d0e6a1a62662c47b09a1330e23884d0998306ac0864a919522288a65fc6670ce228c2029c0a100a532f665e895b06b624ea65ec36d06b224fa353c6a70d6628b265dc0e10b0532e600b82e50536018c0084cb7929203dc4ce4cb58e9e32ce3a889b499630ad434d4caf88a211d46554bdf802e2f7a656c06f02c132ae34c88e10de1327e31e88db83da236a638c20515792f7e06e88f9867e0cf4161822291eb13cc27584850afd23c61b18bb891db0fbc1ac841891d311e4472c4f308a9238634c82bb0d4123760df836d083d236e15b822091af0fbc1ac8a74919f080c31248cb8cc6) (ReplayFast.packedGroup 6 0x1236084888b11060d447538891001e003400588b91cd221e4296859909fe3524446887310da007c24687af0f661f1c248858b0b1e146c07e84b308c611643df87a1075a07ec1954d49875e3522246c00f001a002c246839d07623a9445a44ff911a1974452448d865a0cac062887310da007c24687a103ee07ec0238d86891b21cc00f8459091a15d425984b509fe3a240234e9d90da007c1a281e31d45094e179822b005200b4326825304ee21ea6c3ca931cf6361a74bc1b1026d14b619281091cd221e474e837d001e003400588b904963a9c44888831cd221e4084888b06a221cc436802b0052007c0058ead0a5a04dc076810d1d56384c1a5858d0b1e06241ce8523065a0cac3e580c503c6200472182408a5b04244458883001e003400581b116aa14b442f4b5586a20fbc5aa452d9cd221e40e581b111060424445835100d2019c006800b1d4a0e7420d83ed0f1214b40b1839b1d2e1e1417480950e220a7274bc02f0052003c006800b0bb218442c5848b09a2223424a88648a5b1e242f787690b5618543c2852d1d2d3ab6084888b11060d4475388911cd221e4192887310da01a4033802b0052003c006801f001622d41f583b1065a0cac0668eab026e06c420d841f0f460fd41fb8e8110ca2b1453287c7152620342e883050d721d92755c8830212222c1a8800f001a002c076810d03460d240d483ef1d530e5c42f4ea79cd221e42ca8c2e9d3b00ac014800b027604fc0ce810c9cd3220c005800f001a042444583511d3a22d47508e689d4738443d04e9d8212222c44183511d3a2274751839d1d4b1e243b64ea3801e00340058b3f1cd13a76005800d001e309c4488e9d118d3a861d88b3e9d3f176c5d34e9d910603dc084888b037e0d4406581149d330eb470d4e958d661d92745c0cb1c013a261008a929cd739ac44e4e7f8cf618ea71bc02f005a19e431c43bd877a22c63d5881891532ac42c64887968621923b7c44909b90426005800d001e221c44181091172330445485f90bee0254165800d0016003c44a88651d023a2471b88690a6a17645d388791cfe1dba454c00b001a003c45488b4910f220c4438e891161379641784a0910f002c007800d11720034005800f021222542ec8883110e2e9c4334887801a002c0078e8b10d2220c08485d90ede3a044328535112a33046f28887012a0b2c73fc40f10e621b40178029001e003400f806b001616342c58b4301fe03f41a2849d10d6390c3e080811cfe324440d885707fa1d541c4870303d21c5c0fb81ff0ad621ec450867b09a5221e006800b001e3a2c434878b0bb221cc436802b0052007c0c481c9026a16342c5837b01fa21843b6839d078e0cac44381f71d3137963c5800f001a002c2fb885b0eda0f1c3ab88868edf1764439886d001e003400f800b10ca22541a38349047a08ec07f80fd1c86162a084c109110600ac014800f001a002c016876f0f0a0fb42028407117222540868e8910ca09241a38349046a03dc43d887906f609cc21481348edf0034005800f0f221e2c44e88b50ede1d4442f8e6b0e9a226474382971bc935c62f18d709bcb002c006800f116a3a5404a8a711bc93a6e07f858c9d0f0e5434d839d0d461d923b7c00f001a002c3c588b508061d444434109910600ac007800d001600b445c810910fe1dbc44a4e378056003c006800b005a1dbe744833f10ca0dd41bb88611c6e219a0b3c7ab10320eea084c00f001a002c463800f001a002c441876f1172023c014802d0212059c3268b37115a2194124865f10f60c6413b4b378c9a00bc0168663166d3a06007800d00163a1c4324167801a003c00588b906ae3a04448877502cd3a661fc8e4282cf0034007800b113a101c04880671d2a22d43b4876d073a0f1c19680cb10f2072474b8d9b10b6059c2ed858d01da1dfc0d74e97801e01ac34884f69d2b003c006800b0ea2217c6f28e938bf23a460ae85ae9d1f05742d8869707353a060c486f3185e22946488e8110f2165c58a888c9d030034007800b117222741ab887310da007c08780f7174e1684709834b0b1e178425582351c861f1c05e87af0096045a084c8830ede003c006800b1172101c37987910bea21947438109118630bc2ca859310ce2fcc446410991060d5c64881cd031221cc436800f001a007c00586191d02219c08480f7019606bc709858f028202c47214e81805600a42cc888d092a163c32580ed046a3a0409a4e87805e00b43268651166d3796005800f001a22a63a7885a8edf3a1c38782e90e263794743871311521c3c3b74e8780d2003404a870d0e220a747438de5915201a40358de50dda3a343aa88869d1b100c1e383949d1700ac01683d706813a261a78357199221fa743c0950e2222a4386876f80d601a43758e87001e0034005874d0eaa22d43b7885e9d0f003c006800b0f163a163a688b49d070f041ca4d4f87e6353a740c37b10f539fe015802903aa166409b4171883a05c420c4e7d85f2321c3934e7b89fa13fc2ba4e799cee106c0b9816f0aed39de0bc81750aed39d639384150c1d39ce17c8c870e4539c63cb876c9cdf03141964e51805e00b47284c23840e308a736c2970d3539ae007800d00161724734cc271185399e3358bc29ccb17d404a4e6381da06c409a4e618d8e18f272fc30104ad397611a825691db)))) (q (q (ReplayFast.packedGroup 6 0x6e4461459f910622940178346837321cc00f81b91526203c015802d033e21fc19f80670c26042444582cf060a092c1c185950b3e06dc44e41b98c26042444581bd037222742ca88788b3f00ac016819f10fe0cfc033810910e621b400f8b4b15261f1c3f7880f060a092c1288383021e070c6c888948a5b067c43f802b005a391204ac1bf175601a6307851b0aa1019e007800d00160424445802f110622940cf887f005600b419f8341073a0d2420c830110f60de4296402f833e21fc015802d1c8a002c006800f033e21fc441810911160fbc42f8d55116a0fb40338069115a01ac383802f0f1a02543c28b61154d00be007800b001a0424445888310ca01a4456819f10fe0fbc42f8d55116a01ac01788a10d0e225445c8e8107ee0fd4439886d003e227473587651c9a1af456287c7010220ec5a58857037a1c0c3078643092a154204ac78d185e1e12017c02f005a3982035c00f001a002c67340698e2e003c006800b1172042444588830c26067c43f83ef10be355445a802f005600b419f8e691ca201a473588790b3216541bc888d11222d1445086850c7501a6005800f001a067c43f88830212222c1f7885f1aaa22d43a7885b0e9a2264015802d06821c5c1f6806900d6043c7328ce10b3e1bc404a8cc90d35025638887131d1e02522cfc02b005a067c43f833f02120e0c017863b0cf6184c613859e9cd339443b24e658212222c452889d1cd606fc3b2860f1cc71c7c20f4d55805600b459bc3cd06811a7643380f70699184e0cf887f0212222c441802f0056003c006800b005a184c1f683ef10be2cdc1a0839d079a22d473587650d3a1a8c6aa469d873a003c006800b0eca3a543a6874f0d4622b444c885b0e0e398c2fc85f7012a2a9c14b85a90d39398e7438cc9872216ba59bc6130016003c0068cc90f121e3445a801d0bfa003c006800b1172067c43f802b005a0d041ce8b370212222c44183f707ea2294439886d005e003c006801f001639442c2889510ca1d94448874f0ba617445628a650f8e1f0454987ed108e0bfc2f4841f174e070a664c00f001a002c30988b91106042444583ef10be0fb40cf887f005600b47408341079a22d467087850de61d3444c8707003a3944390853d0c29184e4528612985f17cc73248a5833e21fc1a78cc88f6b141c2ba461391060d24076819f10fe0424445802b0052003c006800b005a0d041ce841b036204dc296c86701ee231a246c5c10aed118e2a68726833f14b4005800f001a30bc3da81091116123444e8883112a0d44296819f0c2621cc436801f1a9222941a5858d0b1e3abc6c08ea31d5a03142ba8e9d08c63a6419548a5912a002c007800d0f6a217c084888b091a227445c888306a214b40cf83ed0c2613fc734887910e621b4033802b0052007c0768345026e3ac40d881db03363114304839714ca0e747558d3c833f220c2468e6910f20424445835100ce00ac014834901da067c09b4613910639a443c810911160d44015802907ea2c94709841d01da3a5a296c883112a123444e800f001a002c45c810911160d447348879064a309c448852d04960df445286130212222c4418351112a123444e8c251a9213fc439886d003e29946ae8d3d152608b473d834b1d62181a452c02b005217846228e630b1914b6441810911160d44296887b0212222c4418351112a123444e8c271122352427f8e7f06920d1c07e8eb71d7208ec4524ebb88120e5275cc87310da007c6ae85e10b16390c5b4c49716d2090275bc3ad06563ace15484189cff1234613859b09560424445888306a22254007800d001622e444884ff0f6a21cc436802f003e00b475780fd068a3ac42c588651c8612745328081100e215c74086451d66007437a8eb503fe39fc4504eb5865607a41d682869d6700bc01687170cfa1c0c31d868d114207fc0f44eb18b12229474086489d5f0424445888306a22254246889d1a9213fc439886d003e0d2c2c6858f0bb636042f087e50f9605344178ea71d5a15d42238a9709413ab6439801f0c0234f41d68eab8f460caa751c873003e0cb475185769d4f0314058419f8362076c0cf819b1d4d3aa61d781bd08351ed64418895091a227473488790212222c1a8887310da003c006800b07de0e7c75488c31d56165c446841b037a06dc195832d068e0d2420c80ab049a094c59280d10fa61f643e387b5008e3642755c109064a01a4033838507c2222c1cf888307de39a443c8351005600a420d81b11d5604da754c1091116220c1a8839f065622541f7834703c613fc6a4848d113a21cc436800f001a007c005841905522c946ae85e10b1612744324ea78212222c4418351001e0034005841b16aa0e747544ea3875a34f2744cdc3008d361e2918642985f30bc461448d801e0034005848d118d35ce0d8841a9ab3356420d4ce180ce003c006800b0be617d42f78ce1012a216c3a987571132217c553c297154d2d862f78ce08c270fd41188346891b220c084888b06a213fc246852d87ea0d1c11e88a489ff0d445b0448d8212222c44183511d4e2244007800d001622e473488790a5a166427f8d49111a0c94439886d005600a424687b114ca12442c5858f0a3603b407e84b3096e118c22c804704960df409a86131ae60cac1ce83b10eda22d26b9c87310da007c100c2011ae5) (q (ReplayFast.packedGroup 6 0x3ac618c87429d5f0f341ca4d65869603f407b8347032a191424a8c871c861f1c0fc87af1ac937365318dcc8d831d342e485751ab6033436087649d5b0a6434f4e99867e0cec0c28e989d570cec751c3c9079601ca74ec33f067618dc31d81850a263a6616380729d2f1eb442c4a9b852e2a6a41ac6a510693a3e3b6876907a22bc2743ca7307be1db2740c5870c660d0273fc5650b261852735c6bd16e939a648280130022005445e4e6593b2270c61a89aa9cc315943cc861c9cab009c012862a9ca30d9c1d8887b1ab61d3419580671a921b0615888790a0a017c42786c09c9f393c2d74e4991f6004c00a801110cd39161a883469c8306f42e586089c7706140734e378dea262a710ce09068e0d2411a80f7129d38564ac898912ee25ec46b89789c1329d45034bb386e206fc5c8841a96832ecc5a04d9185fe2a5229bc2070a6d1ee622b81bf0f712de6223858a8f73161c05d8b79022912be22b85711b6e111c0df88b710e2045408d858901e212bc5d5850308d620844148a8b0f7207e40254d618d461c6c3b8839d083d33261a78919199224125b3c61f064a029c05280a116ce24a43288c3b045609dc32181f311a61bcc31286a30d361d14465893096cf24a405080a70916134c22b861f069e029403286510c46189c35181f301de09dc5d2822b12621914379871b14c6121c3b88597073a2d9c47d400b801638ea6aac00b1c81354e0058e0895bf002c56f4d4780163922684c00b1c4131360058c4c9a07002c6a343db80160f6a66ec00b19b933b60058d0299c3002c676408b8016022a66cc00b19b102260058088807b002c01e408d8016023201fc00b007d010600580408dbb002c36e4c5580163152629c00b18a530e60058c3895e3002c57846e580161b921ecc00b07b11b8600586e091bf002c46f4aa380162a8a039c00b00e52a760058a9c94e7002c5394a9f80162a7a664c4ff116e025c438864d0cfa24a44988ac511961a1c664849b17ea0fd41f78a65100e21742db8be30aea356c1a28c271d6a390a664cac509fe22dc04b88710c86163c61d86fd068a08ec75b8d6c985f07ec5494c279caa15da607c35701ee031c5d383491c26163c1a58e1b0c8236fa5e4c51309092d862cb80e69633165c09b4b0f8a1613d2544c2bf063d2a1e0bf8160915b1acc31248a5856e0a6a450c78b15d922760c0843e912b0d5c195489186ea303a446c51b1c29222e00588b910aa29cc1ef876d0f1622fc448800b0d9e218c364801d1172198c42a8a7307be05a435180311092207c3b6878b0f1222fc45d88bd111a1c843918d410a8a0be417f8b4b11163892448c34f06e20cf406f8866911b002c45c86c9003a1b3c431885514e61a8c1ae83df0eda198c0b480311092207c3c488bb10ca189437d81f3068202ec06f80e510ce230c0df87a30dfa04540798d5e9117198c0b48031103e1c8439182ff1b6203fc463488383e6189242dc00b10b521fe3c4876890f70ec43b2487988d211845434873958a126c270844c8d3b1ef434e886d10e521d62c785230b191a7631288cf0d3921ce6998a6504ae0ab4549486d84663584322485b8f2e340a12ac255022d1ef6101869d83f22a22309c1ff065d167e07b81148a6f0edc195452d875a081c1994253892a2ffa128c2051c6508b658c83fe837303d42f3858c833f0bec1018256821314f4269406b837e0452033c75d0ae900be17c8db0805b14dc3c2402b8b9215d2014c7ff047d003616b800c803f078c195400f8f7a08fa006c2cf0831002e43a802b001e0034005802d033e21fc03388ad003e22841a0802910f638dc58786c700d622d2014c00f00160034432802f1106229453a401f801e00340058067115a00bc44188a5033e21fc084888b005200b4296841905e606e44358895003e19f4128827d04560de434e401f8212222c452802f001e003400586130a5a106c0dc886b112a223420c8253055a21cc436801f10c2216c17a88910b3e2d8443c8599113a06dc11687cb0f7e178428085070c0d08b6007800d001622e444188a50212222c017852d0836094c20c82ad037221ac446889510c20bd442d88910b3e2d84335819f10da007c3d987d70092033c2bc862108c2096411687a496c300bc44188a50212222c439886d003e03dc0d98ba7069a163c291822d0f8e34246b5488d805e220c007800d001622941a480fd118d167e452802f021239e44454253801e002c00681b910d62294084888b005e14b420c82f300ce22b42cf822b04a60944430824d0c49216e309819f10fe0424015802d0b2e2f22128c029005a19f413b41b9801e003400588b90cd2094442d8b750371216e007800d001622e429682510cd22294084888b005e1064154862483732294084888b005e003c006800b117214b420c82510b3e0b3c334841b00ce21cc00f885b02e62a4c40781b9060a22441268d5284a322940178883068e21cc4468507003e2294084888b005e003c006800b117214b420c82ad083605cc549883d101e19a403382cf03720c14448825108ce12e425a86050aa714642a9488d914a0424445802f1106003c006800b117214b420c82ad0cd2106c0cf887f005600b42cf885b08ca140425c825110f60cfc1bc886702260d2242dc00f001a002c45c852d0b3e19a4084888b114a00bc20d8419154a) (ReplayFast.packedGroup 6 0x188c3b28469055e1d442bb8b4701922a4c3d5883d103202541dd4105820a1f4438b88350f3624a408289390d66193c31188ad16d61d943a8839d055e242405180a5080610e449489350c9e115c38b861f014e028448c8eb917021a042698911092a1ea44824b818fa2248404b8085010621c404383751b0a303c4824b6b926a24a408289390d66193c31184570fa224842e489150b0e02ec5d68b80906b24a408289390d66193c31184570fa2248449a8b6b121a2eb441a85c9122a161c05d8b818fa2248448c890501ee04543008ba6906b1acc3b2875110692dae49489350fa2248408289390c9e1acc31188ad116e025c43881bf06e21e8c5b58bab1d2a183c77783b5120a39cc6d8854b1696065c7124b6b86e21f4449085c90fbe245241ac909073a2d22257c23f0c91041649a810506e2307c48641058fa22484494864f106a0414450890d037e2dac32184af0d461dc41ce83cd0836350c48444af8c4a12bc3114b6b906a1f4449089290c9e06fc6b086230fbf1ee448c44af8fa212bc49041058fa224840428083010e361408287df0d461da43c5890d037e35823efc8351252193c3ef8622895f12bc48c47df88ae021c04280831b0a1f444908587017624643dc890d0f1638c2082c8350ae21f4449089290c9e22dc04b88710c8a190c6a081051946189431187210e463c1410384470a9a1514167846b104220a43fe8a8b0f8e205402f823f01f22dac18141058fa22484494864f1a82190c32288b7012e21c435186b70ee21da41ce878b1c1e007c48681bf1dc2003463785230332386c3e58e4316d61f7c1a28104906b1f4449089290c9e20d43798d410c86191448a809710e22e0435186b70ed21dc43c5839d121a06fc770800d1766107c70d871f0b96183a5c0c9290c9e1f44321848b122a043c05380a1168a188c7848910906b24543e889290c9e043c05380a11d722e0448088351e1a1f4449086a30ed21dc43c583cd121a24245d98d4387de241241ac7d1124224a430f864f0e2e0294050808500c6244433f8835168a2aa42a68467125a1a8c0f98d430d361dc447e83cd03de09da5c0c91501962e043e889291d72193c08780a701423c2c786c6231e13115c7844f0b8fa2187c08780a701421a8c352892d0d320f94784c59d09a13ae624587d1124202140418087123212a42c584531d713c1e2388b95972a15fa782c1e30c493c0e45b80971e033a5c3824eff8d4a1c8a5cec66317393bf660985869df714141de4bdb814a028c0508895065e0e7405d843917b604d277cc1610b5d3bde1eb877097132e243124ef586ee391a413c82710253bce28385010c1d3bb654987b100913a861b28ea09d9b07ac1114caf8d6e2d2a602c08300c2301400b829902c13016042806310aa057c14d4bb58d921da23e8c9350146029c3e88915195e24442c986170bb224645da8c0499871a8c1c64c05980a1e3449880a3014e1f4448a8caf1222164c30b85ef0ef63bb4050808700ca1344661845708fe13d44928cab16da24b26f1c173083536de05d832d01c624026cac3b10659364637a89289adf21445a54caf923230143e88915014e028c3bb8929120a185c24a85950f5223ea5f7cdb706592f8623c8cae827b028c0508061027e04f405980ea8fa31f444944bdd916e025c4388ba185f236425c6c6bb05fe1c8a3e8cb8d1dda24e43e88919126a1e3449880a31742029c76686170b32244433785c10bfa12545a1858f032e190c45b8097163a1bf42f44ba18aea24a43e88457174224645d7c0a301422f842bb858f017603b409b4ba1971a24d43c689310cae1f4404b88710b322464488849508b2162c2c78577032e02ac5628649152e24125c6c7d1021e22dc05180a1012e21c46f189190b3224d44888baf171a24c4337857508ae119c22c89250aee02ec49484951686163c0768197015604d44828ba10de6192c6488235152e2a2c2a187af1b292e861a78935126217644828929122219bc45b809710e21e141f68ba10d463bbc5fa4ba18c6a18f41368684971b24a43e88de30b322444776893917422e325d7ceed1272029c0518ecd0c352e3605280a70e8e1a8c65389250d8e2e325d0c7d11bc616644888919092a2ebc3268ba0975f24643e88de3126a166448880a7014a2fbc3a447d18fa22eba58ec5271add1f4648c88fb0bfa22dc04b8bdd0f22243449a8371120a03dc5d38e13155a21d40cc85e98fa217a2339c673008a0db458e4bdd9dda2f72595c45716553bc607483409ddf146c29387209ddb1e246024eeb8d462d12774c4f30b553b9e180841e980b24a448c80a70146186c2ec8de3175e16646024baf9232029c051861b0bb22eba772c0cb11f53b8e1e68b889dc3398c3064b3f86d62cfa76fc0a910a93b7615684189db71a8c38d8771073a106276cc15f0731224605280a1010a2414124835f06ba0d5c47e890d1122240276bc3b906553b5614381e89da7035c2d04ed182de377e6ef85509d9f20f42a84ecd810a020c04385c90b8224842f7891c9d7317642ed8eb886670e741994ecb8cca20d2764c15f0b653b1e1248276979f029c05286a30d5a2f3a762c70712592d2605280a316913b0e220840307d13b0605180a101063af275fc4570c693af609f813d0166043275cc5ab12393ad626b844f09b12bee05280a315f5))) (q (ReplayFast.packedGroup 6 0x93c3c5832506fa092c1a78935020a24343c38931012a23ec3e88921116e025c3ef839d112a36dc2c185971232244427f854d1cfa20d431084b30972124437480468fbf093c3b886a30fbe20d6082809511f604c477e47df849e1dc43518105182615fa127c0ef012a23ec3e880850106021c49c824f0e2e1acc3cd87df1b0a20d41bd88fd194624a241ac087010a020c3ef8d8501de1f4412787170f3624e43598105126a025449080a50146028404b88711762100c21c839d0eca18942e485cd0b9e07cc10282070f5623f43ec8273045624141ab834b065a02ac06847df81de1f4412787170f3624e404a88fb06ee30043d4c40315f5093e077893512621e3c48687a9020a093c47e8929120a2afc5c3424f927224c4127867d127224c43ef86ad125a187c077824f0e5a331c39a8dcd122220d404a88fb0eba2a9448a80e30b0d20d607789311272093c39687df0d5a24b439a869b198e1e3c4868935010a020c0318061010e36141f5836707621d3c3a8832d123a24242798299180a2154482839707da0d2405d8bd28fbf03bc3c7890d126a1d44484824f0e5a1cd404a87d11242025c042808310e2021c3ef8d8506ce0ec429b887b0e9a1d3c2e485cd0b9e24b4196891d0f56331c34d87d909e60a6476f80d08fbf03bc3c7890d126a04143a88909049e1cb439a809511f602940508085120a0d744948625166a07cc47e837904e61d34124892d07770a6434d424f849e029c05286a30d5a3b143a2424f920a24d408280ef0f1e243404a88fb0fa224841ae824f0eca172431187df1229093e077878f121a24d41ae8105076224041278b7b11f9093e082809511f602940508379110609f2082cb99126903be49a80ef0c9a198c5a0824e81df24d40778939077620d4082890c96f724a459ac23518762afe11a86450a4a22dc04b8871157d041608288fd06de22dc04b8871120a24a411a86451876149455fcd651231041608287a986ba2412082c09511f60de43e88921020a029405180a10c4a07cc139822b120a0d2c07681350176038c5bd891487771f444908939020a025445b8097010a020c43880871b0a2d741dd890d0762189443d82070b9217342e78b4b0f560cb43ec80d10156246443a8e2512090eee04380850106361449c809511f61ea41bd83bb11f91ea605280a300c601847618442877704145e140ef926a0eec4888087010a020c3d48d8501de23f43b486a3178503be3d4809511f62afc1bd8905166a03bc48a8b818b2e160a077c087010a020c6c28b5d0fa224840778931121a1d6c45b809700c601844388d4917021dcc1ce83e1112a0cb41c28207018a2ddc43c86a50d6a2d2c2ba85b70f9d2e066a4861f00c6019435186eb0d0e2ddc196839f16e12dde45b809710e203145bb857510f218925bbc5730c452dc66a487d11242025c438852d0aee171c2db8b6b8f861f1259ac087010a020c6c28b5d017638c255fc087010a020c3d48d8516ba2afc05d8087010a020c7188d84957f021c04280830fa2248404a88fb0146325407689190b1a2f8c2ec891d021a02dc2d747a981de24c4450876d121a0e741e689090f5223f455f809511f60de448480a501422cd419c8273045630d44824b358146025447d8379192a03b43cf890494bf0de42cb80e30e551ea6476890487771f44490893501de24c42a687690d460eec47e8bc31202228460a890c877724d43b6839d0ed21a8c04a88fb010a020c04383bb122a1ea46c28b5d0c461f7e22b8db70b0d1ea61dd89150ed21a8c04a88fb06f2220c52f43bb9dd61da2077cba5014e02841dd89110ed21a8c311862508ae03bc75c84d087772e9430f87690d46188c5a28457172a2452127c3bb126104163598bcf1261025604a824f0f5224a40828931166a1e3c49a86510fa22484486862706e21f7a59ac939179e34341dd47a9849e24e40828931116e025c042808310e2021c3d4890d0f1e2f3c1dd864d0c462cd46c28205040e07fc47e867d126a24441b58e6b08b6031c3a88b4b12122a2c5a4839d1c1d2cd612789390f52243408289310f1e20d6600881987822d223d4c1f3020a24a408787d1124222dc04b840f037e2464482835b01ee04543d180bb0f52240419f834107060e74125841b083e206416883f7101a1ee63e3849d18911ea63e88921125224d4328890506b6246404a87a90f72188a3d4c105049e24e449a87d112420dc435e86bf037e025c43882050762031c3d448198836107c16883048f53106c20f8a9305a2203c18244d98ea2242404380850106361405d8d07065a0e741d8839708062432127c095020a24c4494861f174a1e1c3b486a3049e2444329862308ae2e52127c7870ed21a8c5d28929049e03bc49a86510c49093e601861f174a3c1c3c387690d46029c05080870c9a189431180ef08ae12a426840958fa2248448a8105126202544948935175a19445d2892d0d5e029c050881912221ea4312862301de115c23084d909a219f424588fd0c92328c46781f9049e24045bb811b11422dc240cc915020a24c404a8935168a1ea63518b7c812b025449c43bb8c3e029c05287490e0e2cd204ac9150fa224842e481051262025c438893507761afc35e8bcf0f1e24340648a93107a2a9404a40c9819215da1ddc7d1124224a432885c9020a025c4388ca70c4a) (q (ReplayFast.packedGroup 6 0x7cc4828087010a020c6c280a5014622541ce8a7f12722af41d88909121a100c21c4a7f812a31d44924901923224a424a864d012a249433c88fd170e2412448cab30b0d215604a89250d461b643efc0ef127113660778939010e02140418d85168e23ec42a89310aea115c26c890d0fbe03bc49c8095124a23f433883010e4622443678d91125922463798095124a18f446d89290d36301a42ac7d10aea115c2b88095124a1b6431a86771252166c5d748198fa2248404b88710ce20c0460a87bb04ba39ec77647df8aea115c0438085010636145a388fb0ae2025449288190d9e1b6449687df1261206604a89250fa218d431e867b04da166c09e47df8fbe24a43e8857508ae15c405380a10cae2ebc5e68b9f0b351f7e04a89250cf6244458b892889b315d422b878b05aa242404a89250eaa2b1c49642d58f160f1c5a440ef81de24543e889210b920214041808709b21f7c3a787650e9a1d4448e839d125a242440c8403072a0b5453647df8fbe1f44490890d09b203bc48a85c90eca24d41ce87d11242172404a89250aee02ec1a081f3043a23f44948905046a197c12b8411068d1f7e3e88921121a136407789150b920254492834f0eca0e7419d821d11fa0dbc49a44d99802021c04280831b0a1f4449080ef122a17240428083010e1d343a7892d123a21ec3b2890d073a100c5a48397072a0b5660284f314fd03be49a80850106021c3ef8d8501de23ec1b584d90fa203bc04a89250b0e11fc0cfc5a10b0503be0cf80ef012a249416a821110aa035c5798095124a067c07782d50422215406b889103e6021c04280830fbe36144828abf17b6243216ac087010a020c3ef8d8512521f4449080ef012a249445b80a50142025c48080bb160609f4139864d0cf219ec1158931122224142a683570e420cb41a5834707560ec416a4b03869e0dec48683b11b6d2406077890115e70dec4868abf810e021404187df1b0a1f444908929012a249443d858708ae11fc48889190cba125425985ff1685240649487d1124203bc04a8925014a028c050813f04fa165c32686791232244449884950a9a2e2c25947df81de0254492821d0fbe232e07188b186f20cfa3efc095124a03bc10e892911f622c431d867b0fbd22c604a8925125223ec23f87df922224145f989188a5b0e743b2419f812a249423c80ef0fa215fc2c3819f043a038c31d867b0b41067e04a892508f2161c2bf8919003224a407780850106018404380e70b2e04c448884a70cba12540cf86791262396c49688e9049f1d3c48e419f925203bc05280a1183209ea077c8fd01de24a432f893481df23f449a8929120a2e1c482835f046a03bc48c4105855e0aac12b40ef8916025449280a701421254488847f09a2165c5b74095920a067c077824f0f16243430f80630a5a02541f683ef1212041448083cd1d5e0cec374c1ed04450416077824f0f1624343c389310a5a23f4180893506ba04141028257046a24a204ac52d11fa03bc127878b121a24d41ae819f012a23ec05180a1010a020c04386e91b0a08141a48beb065d1ba6077824f0f16243449a835d020a1e1c498852d11fa0c0420c839d083a1f44490819f012a23ec19e87710176038c3518915182a18142bb452d81de093c3c5890d126a0d74458822b068e1ba4484819f049e14b448083cd0fbe0cea296c0ef049e1e2c48683f707ea22c4115893506ba067c08287871262025447d87d1124222dc05180a1012e21c41a580ed026a02ec296832d073a0ebc2088ceb18fd22c63748909033e24d430f80a501420214041808704e607cc45883ed0fbe36144698c9d11291f7e0f981050fbe093a458c0a1014a067c13981f30dd22424077824f0f16243449a835d020a025447d80a3069203b409a80bb065e24043efc3cd17111ba6077824f0f16243449a835d033e041404a88fb014a028c0508be5068e0d2411580ed04e604d40f98b4d12020ce45c4419f926a0414077824f0f1624343c38931012a23ec3e88921014a028c05080850106021c1a7819f121224141f78347069208ac07686e911fa0de46c28b4d073e2d540f9832d037a09dc05d813711621f7c4658910916303bc1278787012a23ec30f89150b2e19fa374c905069e24343e88921116e025c43888ed060208c41ce83a107462d3c3b88ceb182d067e4828385069e0414077824f0f1624343c389310c3e025447d87d1124222dc04b806300ca1ba44808379079a23f43b883010d461bac39487230f761a1c28e854b169e067c78187c7046a1ebc024825a833f03bc127878b121a1e1c49883010eb6041404b887107ea08c420c8171033e20d645883be8dd30e141a7810501de093c3c5890d0f0e24c43ad80a701420c941be824b0dd224546a48835119624444948abf16ee188c5b884570dea2bcc2684abf81de093c3c5890d020a35243c389310eb6025447d88b70146028404b88710d4a1ad435b8b710f7e2d2c05d80c5026e03b41a58e2504761bec3d284998932190a465c9350fa22484077824f0f0e24c40828095012e21c4233854d09722d146e28046906b03bc127878b121a24d4082834f1a921f44490832506fa092c3c389310eb6025404b887111961a1c5b88b770d6a1adc54987b1008e1f7c58189108fbf03bc127878b121a1d6c49a87d1124233245b346e981de) (ReplayFast.packedGroup 6 0x26e44ae86c1137524164dc820512b924064df86b3137123f61ad83ef1b1123ee332846717f5233e03080111aa522de4fb898913a23a844a748a5931a38dc4c44891993627cc2e08a10911b16ac43cc5290a1215aa438c3e50b5521561a88aac903301840098015002222d23efc4a909aa135c28784868fa307cc2bd47c9809a09f23dec04d04f51ea6176806380c2018a217c329085d1b063598ca28af7193c45645398d62392a26cc06102fa01ca217c0230d810d8e33287c8804b00943de4337804a21e2199c65f15690bae01c8e4285ab00dc69941ef8136366209ec8a31a6d03be1b18c24814f195446740a58a72335a051c6551b1d028604f888c812f00e470b409585ca07ba043c1ed11490216030801300220054432408380c2004c0088015117d019603082ea80c7004c681406180c2103c19b89011222025449280650c9a19ec33b893511fa33cc498892906022e24482823504ae07cc31e845708fe131c031406596f624e4030840f010e021404183371b0a025449287d11242029405180a1120a0d4449a80ef122a3524032810f123213fc05384570af215d405d85c7027a18dc35188551262025c19482d50c0218142c680ed026a0df413b822b1c8a10545f4872885ab01843e88921188a2f7420f4097810e021404183371b0a01841a887d1124213fc6a488b7014a028404b887106560eb440c8d3d11fa09dc1158e4507ea104c6228a64827b021c0428083066e361404a892503e618cc5ae40a7810e021404183371b0a24140308351126a1f444908901122203bc48a891909fe352404a8925116e029c050809710e218ec31a84d303e61a8c42a848b06561364498858b075a171c69e85e10c022f7453283f5083903be0308087010a020c19b8d85120a0d444808911012a249423f88910c750196030833711f6021c04280831b0a24141a88095124a032c5de81f3172e18ea031c061010e021404183371b0a2454207837d0af204f47724061926a2434043808501060cdc6c2890112220254492806300ca018447e867b01de245423f8ac90b2e1ea431d88fb10aa1f7c0f9836b0dda161c3c580bb06661db2077c06111fa24340778939183e243404a89251202244403088fd0cf603bc49c8087010a020c19b8d85014a028416a81f304fa18ec1bd845716ad0b56043808501060cdc6c2832b073a1e2c3b640ef8fa2248404a89251202244433d8087010a020c19b8d85014a028c05080ef0b921a8c16a89050af623ec1bd827d04f607cc115832f017610bc64a457b810e021404183371b0a025449280cb177a15ec0f984570c710b56043808501060cdc559406180c20b545c747a99202244404a8af912490b5648682d512122b2c3ef875512590b5616a890c80c301844808911010e021404183371b0a0da449487d11242092c48688b7014a028c050809710e224141c0823506960d1c07683ed032a1ea449c878b05aa10fc484839d1a4e0fe444a832d03ee02ec0558b19122a24640668d5d1c862cd62f0858a8f5302544928901122219dc4988087010a020c19b8d8506d224a4482823506960d1c0ca864d116e025c3a887a895f711fc2c34061920a243404a89251202244433b8931010e021404183371b0a0da4494864d116e0294051809700c6018411a834b068e0fb40ca843908821e2c1f483850f53322455a4337926a0cdc3d488fd06be24123d4c337069e24044888095124a0294050821d0cf609f219bcb35121a2e4c04a89251202244433b8931125202140318b950de61bd449687df0d361ea423f863d042e0a6c2018afb066e161a3d4c919172a1bcc59a890d172602544928901122219dc49889290dea24b43ef869b0cf623f448282350f520ddc5b747a9812a24944808911010a018c3d4829b042e2dc431e84c71d812e565c9864d012a24944808911125219ec47e8ab512092e4e59a890d11422e3e5bd893896e702ec19e4b35923224143e88921012a2494480891116e624e407786a312522dec326867b0cee23f44988301046a095c0f9863d08ae11fc59a4b73920a24d404a8925171e2e5448a8b9908ae15e405d8b930c6e0d043ef83cd16e624b25c9c095124a087431988fd0ee20e741e6890911da2e4a5ccc095124a18d431d8855043a24c447e83010ce22e244944b95971e1f444908905012a2494480891108fe2b242c38597017623ec5c8c1bf0b3d2e3e4828095124a2404488864d0cf619dc47e893112520c045c48771073a0f34476890896f703bc351890112220254492863516f611fc48a4b898d461f7c603872296f7025449287d1124203bc2e486a316ef3afc2ba4b71802e085c61c4b6787622d961a8832a920324d448c8b65125212543248b65012a249448080a510aa029c5c787450cf223f4610892896cb19744944b5d97220caa480c90112692d262498a64920324a4498866f0fa224842a6890108ae371c48c4b41836e2d9259ac02b12292c0e61585aa95e70d9c719490192022462563c6f50e4124064808928957f236c1ca490192020254492863510aa1f7c498892d14ff196472d4901926a24643268095124a24a4480893114fe396c496863d0fbf025449286a30d9e1f7a53fc90109561a1404a8925043a29fc043808501062ace5ae8d8494ff246449489011262025449284ab0d0a087458b892d04da))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6e14981f09eb3102420580129eab10240094f4f94821a945224f17848e3d3c3188f1718563d4400981ad1ea22dec0094ec19d8227f45a989549d8333cc1968ec11eaa032c7abc99914ea258a7aac93b14ea24fa7a9c9c113622cfc4a04f5185de0b9c34d4f179e2e3d4c0d68f509ea716b40a88f518026019417381f09e9f006c24383e51e9b01bc78bcf171e3306b40d285ac9e2f005c78c4ef982fa0582727cef91319098e10781f0848f091c78b80930122005c2fb8a710b56393c271816100da05f40bf817b053e098c79fc4c70b053cf631189b884c7006c24286311e7a098c3424ef9931226044c58a7f12f9098e0f8877904ce098c221840c848f3c5c049809100363cfc3188a6f09c613c429884830cf6091a760ca21137627447608988848f091c00b81f1053e01b477c4f4b948e29145208975135628ec7a4c6f506653d1e4fd898d16a6254a7a2c9af13662d0c4dd4f4387b21dc27a0cb4314113c9e79389f49e7f3c5c04883e5002e006c243806f1e3305842d945b18bee16c278bc0931e2e393c1c98f190c623cf633c8f2c9e6f189c666898b040a25ba78ccf171e6e3c6279dc62714653cde72781570122006c2fb8a6f09c614a424284c7099619f479b8f398f1a185279bc0730806076c2c18bc71d7a341c1098d029e333c5c79b86770bee1c3478c4f3787ca29ba798c9ed1e62291279aca33147625d45e089909e6712545044f31941e290453f8a3a9e5f28dc24a89e89e5b091c0f84f2b8e9a28fa794ca41173a28ca793c5c9143d3c9619d834106f203a2791c9f513f227ec5b689fc9e4328345028a0b16da282278fcd7d0ee13c5e78b86311e3e393c23f848107260e3c0ab868503e201cc13182c89e3f3c5c31885f701263c7c33d824703e20e4c2d74f1f8036120c28585aa9e3b264478dc74d13153c6600d84830a16143c252853a9e2f3c5c1c78e4e9e2f17dc340867f10e2393c23d839302ae01cc10682c904c607c278ac74d0c4628b2788cf11131d3c4e5228a4116da28ca788c98d13162db44c34f0f80221d4442f4f0d952e0d1a63fc07309d631fa785c69b0d96314c5b8cc1916e13c260d180b702193c1e51d85c114293c0e3288644836b0fe41fd8a64823306d430481970231359611987010c892b0e11a86450a4a35941a58347190e127c0ca8ac29dfb393c61585b29ddb1db43b486cf15be05fc0c28eeb9c9e16cc61585869dcb1d1c3a082dd056a19e418d4edf88de134c28484549c8701cc71b8e4296571c8459584b29d1306f40df8e889dbb20741ff4ec582de07ba48cc919083934a61b78d289d870f942694db78f0e36da760cd63129d3afe27986989d730ec420d4eb3905e1efa6fdc7690dbe37ea17dcd3705f60972755c7f70f7d3a8e2798be89d4300540088013118d154e1d18db0896b12d42a984b8857b09ec13c82bd063d3a764f68e998e9a279a5e4cbc90b0d3a3e15e831c9d0f16542c14e7d80a6166c09d4ba58be22e926f3ce7b1bcd390e06f833c9c7b1cf439a82c89c6f0f541e980729c6716bc2d581571c6313ac0394bd7879e2f5a70bcde312860d7449f4de386e20d844ca4ddf92a20dc44e94dd18eaa1d4c4da49118b6e24426e6c2110c7537161808dd09b6f1db43b486df8dbe33726ccc04f09a1364614a80129b1f0e541cc840b02c536261e283c300e535f61e883cf00e535ee3b6876907a22b7a567c67b159d35863c38cea9aab0cec5e383409aa71e4c6754d47931227dc4b6894f14be27926a1c2b31db934de1578eb29a670a341ca4d27869e0cfc6784d0d81ae2e02684cd0912d6197c5154d098ca219ac4b6406180c23a62681c0611d5533b60308e8699d701847474ce180c23a7242dc06110b5002e030800a99bb01846aa4adf80c22b7a66cc0611a8d335e0308d08989b018462643db80c20f6a664c06119b9331e0308cec994f01846704c7f80c23362009c061002500460308010802b018400a46dd80c21b7262ac06118a9314e0308c52985301846144af180c22bc2372c0610dc90f6603083d88dc3018437048df80c2237a551c0611545013e030804e80a30184028407380c201ca54ec061153929ce0308a72953f018454f4c658ca2081c31282b306553126328862298730b0c1134c2d86ca383a612c2c50681308603080151af5307e03085f70bf230b260dc061043a38ac31d85131d3130660308ea2982f037c1bb833c982715dc3048d7902de04440e080cf0faa1fba607c6071b76377a603c06114e61a6a602c06100e6139c2d54c0380c200546be4c01835a31925fdc4930a8212da5f5c061002200544454be98d3e1a64174829a97cb128c19f4bdd80c2004c008801510bd2f6e3c0869897a72b145e7c3ef177b0d745fa4bb385ce0a6a5d8c0611d0e1da25d7c2351c792eb600d84ef05392e9603084eb00e62e7e0a885ae97332a4c3d080c3028602c25cac21119b52e4e0c081d6971f06b45bd4b898cd2306a5bdc1a50b5d2dc60ab839896df0a4434d47bd8cfa1ef25abc36112ed2b2e0268272959315143904ab3841208fc3fe87f2927308d411d8208926b0ecc17f841892630ed46f18764925b2d2c73987c69253133c2698925809a1672490c2b506351846030861103a6314c3a34919836e36c248ac2c30729194e24a86530c8524462ed8606921b0d443cf4909937e) (q (ReplayFast.packedGroup 6 0x408e2ec80ed204627dc4cc8bd112c540be06c8b1a9f1b29c47b2847d0b5e3e343ba8fe90d3640ac039902d9fea3f12815c06d02aa022c14d50299a0a247a813cf97204240942e48f9aa04b1d444db50238b1a00ac50150218ea226c280fca030b9227ba7c6ca71014a1e14389801100263e3440c4bd597aa16aa7b2cf811eca3cf40094f198bee3c6445a501d887610fc1bd8c6ca03730ac7f685f70f0940664e0901792e628e44eb901591ae26a2809c6270c461adc755ceab041140464ea83ef134d3f8680989989f9315e40bb8574884b10947e48d9b07ca373c26385830ed2024461584eb0bf21dd47f0500f941a403c4d44f7f9efe264a7e4d011084a3f243b48777195902ce059803ca0270fbc4e34ee1837e3b8247cc38311f14046212900b1f85403e5d389549f6f3edc4fa500b8eee1da2803c5c914413ef679e84eb1fd21a6c1458fe29e7b1a64174869e92430d5c1b5893e89770a2c806808a884b248422b864d084a24847af867f098e12ec2618c3f1e7a17e47de847b08ae160c803900b00e5403612181f0a017115c7fa9000a01326844c38357065940060089000a00f036c80090058e26400e7f4808aa0032064042801310c63ffe00e8ffd8d6631227dec48707ca01bc0388fbc9ff708340f84ff9963204ec1bd81da9fe73fcc3b24ff78ea226fa7fac71305161a6a7f8cfc51fcf056c0444f3d9ebe16bc2d58ff1124219fc263887108f6115c3268583195a3f8426c80b50de61a5c044820d03e208ac7f38f3d14663c0c51d4f3d9e7a3fce3a889009e7b1d4479e4ff192421a02793cd5100e53c4e353845707ca16ac2f78f551e463c4c3118f269fdf086419d426d867a09b41a04fed8a6630aa7f5c3ef07153fa66c8869a9fbf05440ad8fdf00e53f9e3228a389fcb3e6440c4fe380e60a6c06d808a834f16ac0d385b29f93121c1f2806f00e216ac7dec5b3199e005c5f44f998022300c5ee8c211b0a218c7cc8bb892433f2438380a514e23ef426189210f1e1e146fe87470bf20c4434d8013053524867de867d0986131c7e487070d321a6c27583e50b063f843bb874705ba24827f0c5af195a136405a8fdf9aa202227edc35d1fb53f767b083409fb70fbc53a4fd9941e28ec5a189ec834f069c7b04fd78936162a7eacb15141d3f4e26384c30c29338e4d08ce30c453f0e2d58fc307c93f4612282a105e13f3e4dc89050c4d3f366e785aa9f9708144c84fc996fa3d7a7e3c3110e8d2e3e2fb85f9171d3f1600881609f2f270c5238975135627641af83ef1f2d3f0e2d58cad012230aa7e0c9f51e4e15d27dfc9f90056288a7decdcf090a1a0c037850f0b6629bc6cd85ab02c20044387830f1f771ddc3a34fb987de273a7dbcb6d13f13c8e2ba8f229f6b10242fb80149f6726841ab89869f630a4434f4faf8cf219f42424fad8c4e218a61fc5f70e2230fa78acf151ea93eae3a68a469e2b1a9c78a8f129f530a44383869a9f4f15d44614fa59ed226a27d1c74d13a53e8637a8ba29f371d447cd4f9f86be29d278cc08b1e313e762ba89fe9f3715d44d846e58f161b927ccc3ab074a25ea7cbc9ab147629d44ba4f958ea227027c9c75113713e3e7a188189ed738dc19e4b8f903210b600a801300223daa212ca31148e2f6452140a5884a0294123c783048d0bbe60c8340848f38cc14887810d350296212824705de10b423c8b8f1f1e3e4c177842d08f2091c5c784251ea23e3c05280111f222f727c7cf510b5e3e3c0b0885f02fe1dc47c8c751116910b62128f51048e10b40d680a51f2220647c9c77d0ed13e460d68f438ea22f7278cc011002a230c2f78f18885b10941778f51048e0fb422b8ee91eca131c261867b08fa19dc5bd8f8f10c222e400e842d18ea3d0c1ce8d29117d3e3e62f8010885b0fb446188b5011a217c43088b90aea172470e86170c2a06c421688bf074a0dbc20d4f659f023d942414f8d9dd2230c04684570b5616bc7c08161098e130c0bd86171e3300ac70e42ef848e10941778b8f0f0632b62d585af1b9e3d8479f42ef87ca3c641778cad014a16aa656c3e519593d960388be885df0bbc34c44259eca10927c5cce711693e2600885311d91221e463888710d53e1e40c8e1d0056230a7bdcaaf1ef216aa212cf7b1ebe10943b44f8593823e0e3a88a46824b04941394f818a1611442414e09933638244b24b1b9c6e0d0243bcb1b10ed3dee3c18f7a9eff26cc5d389409efb27244e289d114fe27527bdc5af0b560694615809308193d961238efd02be3de47b24e3f846a38fa7bccc2b08a20232482c90512f13dde4d58991141e0d544ab4f75936626ec53f89ae9ee70de419e4f718986143c2b34f4193ce3d0451a4f6f802200727b6c86316da00727b5c89910c61ab46654f69846a2a3252cca5913520d444eb4a59949629627b3c9bd137227045b689be995b16cc00a8011195a121a212c4250ee13d963c185aa9ec707cc1394f61816a3be27afccd513861d545204f559e56291a244c4c30a1e12221f3c06f00e20f9a78bc9cf0762261a123cf17048e2e3c7aa4f17848e2e3c00982e700ca3c5c31881f09ebb290c51c89eb147e29fc5064f4f99aa3cc27a6c9ed148228ec5078b1714893c5e7a8808f1e2e005c7a684c70b063be477e4f4d848e30ac00d8f4d09091a9e3538f4f14653c5e1238f591e2d) (ReplayFast.packedGroup 6 0x19342858c2b00e6024c28b82a3051a3eb479683950456092c33d839d079e0f0c65c8f55149a393c1a58895006a0d1c10581950fe6380c3e383f505b619144e84e85824a3dec69f8ec9113241f46b08e84a0fb04947bd84571dfa17e40af8157118e22e400e886511322c5c435847f08fa3c6483dcfcb00e541e60928fcb1c6541c631386230d5a3b9a834ca3f145a262c4b789a5040a22527b6c4571ed93f2e1e787709f5b0a340f8425f84be0bc2773cfcb12e934ce3cc8c5c99933e344cd4c3d80e60f0c6994867947a274c773896e89070a641cd4051824a120c22b8051098e15f44338dcf1d9230f46644f8b87823bd2664c64d0d0633240f9820f1f59332634188b10b4130f6241812500a2131c2be88671b9e41a2433c63109020bba028c8670906160c06e80e5024a2bfc05284570c9a30f46648f8b00e2014443188b5199a41b444c4051824a120c3268457014a2bfc58f858301ca03744338cc91f16142c23d80510d06366c61e8a6f20fd3e2e60c8073072a0a34148907110c5332661e86310902332460c8f8a987b115c61e867f08f641cc60c8d3300e530f6326847f09023064039839505220a3443588b51176219400e88990a9a1bd461e48678906049457f80a510cd3db644c8f6d1171219e2c1907901ba2c7c83d907d1b9e1a0c0288fcd1b3617642f6907f10d6219c43288c7189603dc45e507f841e004c1498243061e0e5419a8272a0fb160c83d84c31e7141ee83c80e50cfe11ec60c8073072a0a4414685ef1ef541e606e80e5090230640398f8b872a0a441468f8aa0ef0d04098833aa0eb22e44358865003a231c58b8898a0d717244fc506394663e1e3a68a2c8913004c7ad8cdb05be1d1a241c483014a0494831864d08ae2bfc764906b20ea3e1c2448a6f1eca16ac83c81f320ed41e63138fc0a0ef004c3878f5b05be3eea7e0cfc114653e1e045808d1f0d41d6241812515fe02948318ec908ae19348398ead1e2541ce45c808b011a022480050719132333445a506ba0d60492833c74d14693d6e7ad8012890718c409280a520c63b2457f90670cee120c03790711de30f0470c8ef0a0e33d9433b84830a1e18c40928ec908ae16ac3bf85f70eee3c643a38ee500260b7c0f84f398bde3ce2836c70718fd419e09280a520c63b2457f90670906143c22b864d094a41ac836906f9f7e1d34816506d987e3cf47568f8781123e1a835c0a520c641a62f785aa997332e44d450678c6219ec23e8c1905de0e541cb84d905220a3445c88611132219400e90659e9222f2831c50b07ca30643188395072e0bbc0af84d905220a347bc5061937225745e089baa0bf069c2c1505d934e256c68b8994a0b703dc08b5059834e3bf461580911ec1415e4e989a5146a235c4b74909921225e282aca2b12da27444788988a0a727441f789a2a03f407c5075007a00e28ea828c575138d413e4f08a03162a2882826ca0f162a27b2825cb1513653e6e7cd8f9ca09302247c750478ea225744dd8333132541163ba869aa087165458f417382e6107a7dfcfbf148141060088886a07f1d444dd4ad79c6e2b5a05bc0b70079405e4e189b70b9226c2802c1ab034616b27c8c1550b5d3b06772869a9d0f3e4442f4d2181c23a1a535c4f114d50fa615f83e8884b13c42f685aa824b109409286e50ed21dc45be887f202e401477e87770b56142c66e84570c9a3b046908f75937e3cce3aa8a3c9a4340ec69087551ee9348651a89e71a423ccc2594ec188ae131c265847f0cf60e7470a817f1ec23c240ed8ec0a02f04943b48777024a1dc43b485af0b5605fc285807305721dd4603448f8156124c2478a969ea701441bf82729d8304dc7a98ec11fc2404480b8b3f127e24ec4768942a07b281c5d3894ea07726dc81cc75514453fae4db89cd1fd6267a156c727055a1c8281bc9d11dce25b281ac15100e5192e3a889b2824b04942fc84251eca401404780910c62115c3268d9b0b5e142c0cd815b1fbe022437986970eea07c4796822b0cf615a430d864b205b29145148a3b141e2ff44f6464b8ea226bc4dd89b3092a192a802c5f901222c0a7b2c5f90122366c2d7850b18561c1c7ef4125884a3d9424081250bde16bc7af8a71200a3ef600881551fea01ca65cc997134e268c4d28b17133509be2f7878d2036049e3838784824b10947b2847f090218c40528f5f14e240b45ea8685024e09bc00887131fea3ef4186869b00e6160c65c8155024909be32680a5084a18c47b2847f1ebe40b45ea8685024e29c422b810d04de16bc3bf8fe92067007445d88c710d62ff4432426f9ec205842c1817f02f609bc2d0412794e21e6c80280110e263fd47de869b0f0a02542c1886f0b5204962d08127024a02e2802d0051f1d371e4cb899f133615346e3502d9eca3d7c5388f71084a18c43838fe90d3640b42d787770e8e3b9418b8311053540b6383869b1fd240ac8168cc89fb7217c45c886110ca22fc7ed88bc992705fc649426f86f604d41378438a04f0df409a50239366266c4e483ef1c113e364cb8b431345371e4cb8dc713453d967b285ef084a3e347af4f8780263e1a7b2c425014a115c7af8a711eca131c265867b08fa2f547c685d90eee1dfc2d48fe90d363c640088ff505ba01cc813889d017203b466981cf1d7a0d3c81190318b1a283a44ec1851139))) (q (ReplayFast.packedGroup 6 0x18f45498211043605a47188be899af0dd466b4a618b2e298266bc21d19ae18f27c8cf9100e5424e1818726a12313642c3508f81ca161a843c95d06be264a316c62d00a13e261e18a789c1714342d54c21887610fc0e783808b6316c44f64a6f881610240088a6e975f055c1f548b79e8222dc5d7874d211916c64ed85c913c1155e33b867900a218f42ab82170b6210242058c21188f3e245574c2189da30822d8c0510c7a155c10b821f0cee16c460c83c1188e1cec28a8e0b0eee16ba705cc1909c6085c0af815d0722382a623d0870736311c28485b2a10f057c0ae839109da382e33b8679048a3084387808b05e2139c39f8e0a984300547348085180621ac71f88c68b633f741ca815f02ae0a7427680730116139c25384548aaf014431e867911b6308411085570b621e3c7e081570ef20e6a2d8c221002e236c843840908060e3c537831b0b621c342948746a10f07ac1cd815702ba3f0484580130bee421a845c70f06220bc22abd08b0aad308633c88db0586085476c84ed072a29be1f6840908163082276c4ed14dd3086734808518423e7c601508d93da12545074baf8e9a28ec4ba89ed175e26aa845c779072942263868746a10f1c343c2455787320e540ab840908063d64039831b0e1a155c3a350858cf21cb446d869aa1072c54506508187360bc40ae8012957f08841618abea0ff30641cb507b8b5e16ac0ab84e700e52d862c38b610afd29a6534808ca0f3014431e4c978786325c7d644358c2a10d430b50778c36133430c48b7916e28ea721c3771c8541be748906b80223082819c70b1cd91c2627887090d31409e2bf858701c616820fbc1f7045e07a2276c4ed0119403e2768014988f311c7724fdd872e0e64173829c9f8f37f40394fc185860faa7ddc01502ba16d27dcc70f0f093ede21e82bf088121561f788549f5f014c8134fa799ba41da6ffcdff00e53df64b28a07156a266a7b8c0131f4d3db64b1823513313d1e2ba89f89e330afc1784a638e0e298a78acea1162a21aa789c2431ff53b067be89d29d1741ac51140a592de262c4fc8e8b12a101460288451014a16aa746ca871fb92f061648e3d0e7e186a052c05108a200640528bc10b66366c54387709c073ee44dc4bc180a2029422880eb1ebd2456186843904ce0bc2052c05108a216cc0ab89151c06366c05285f7002a358433f868108de01cc1e783070ee61dec5e04e0388ee41ea48ac05108a203ac2d981571b3619342fb85ef002a3dc470189151e2611c433f491580a211442d9815701d617bc6cd85f7002a3dc470185d908ae1934746891508de3f647e08ccd1e812456387891500e53a36701870f08e211d43418073060e3eea701c45708e611e423b80731c0619348374e038e1e245266dcba7128531fe51589e3168628125e0c28904be0b2252bca570c630d741af895e824b0a241ca40eb9b3629ac79e801480a303ac09280a51c0618c40288bc108ae3b042858d7d19b63a148394bc18c620144052812501d6380c66d845717823b2434c877b0ee641ca5e0c0a5024a3a347014051824a03ac63f80511f5e142c7604051814a04940758e0319b618c40288bc099b73ab42d484829783115c7428bc098ff380c0758125014a1c1c74686988c63380c0758125014a115c326863118fe19e433d8f151d8216a42418cda9e2b3c5466dc5ef1d0a40ca63fce0301d6049463f867719b53c5614c8c9703e1336e53587070bf23a147f488c710ca21844358495175e22f263fc0eb18fe31d453586311c06049405284570d0a11fc66d4e8d8b520e5a63fce0301d631fc7464ec18b660e4434f4c7f94d6049438385ef0d363dc41488c7f0eee0f147604e8d8c62380c0758125014a115c342847f08fa35f45358cdb8bf23a1466d8f189d0b17e40af8aa71f11380e075812508ae16ac2d790790a1613c47018e851f5e2abc0ae8a9b20023082742ce0300a203ac0928e33052216bc0ae85ab09e2029422b8395155e0b0c5e08cdb994e336c0094bc190d2218c4328bc110c1380e07581250c9a18c4701867b0b5613c42d7815d1c660a4434d87a90de62abc25d8ffb010a21ac58a88c69c0703ac09285ab09e216bc0ae8e3305221a6c3d4863120f22abc22b8fad116a380c23f88c300561dd47e988ba9c071a6c38386848913090c17840eb9d0a380c09280a51dfa057407584890cfa373c53780130e1e0a4c121830f05e1122607581251d0a380c02880a50c9a1a0c261848916fa3bf40ab8457171e1c3c149839509960fac48ac30b1f75132e387878f1f8d122609280a520fa0a3448a848881d7049477e815702ba3a1400b8e0300a2029422b864d0d0219fc26384cb1e2a17642fb85ef00260a4c1ca839d1eda0f3c746807303b611ec0758f091e2204dc8078f471f6e2cfc4a88b6d12993db677e815d1e2a17dc009824302ae3c4c23d8073041a3eb278ac45720fa0a341ca83cf1e293a160928e031ef634fc7648e850116115c3268b7d171d3a167bd8d3f1d923db2701c6311d0a380c33c84889ecb262c4fc8b3f12a112260928f6520fe17dc2f787771ee2122283fc5ab20fa30ac14680931e5941f62d585af0a16055c0394e03824a3a143188051014a115c77e815d1c0616ac2fb85ef0eee3d6c009876904861a1423f8f4b0e9a3efa701cefd02ae0784318861f08ae) (q (ReplayFast.packedGroup 6 0x1cdc39c86a3090e19f47b890eb22960e74862801b094a30fc107834100c2069c0be82670d2a42c2862c26d01b2069c2798e86a05f037c7b94f71a18618463c18e32890f19348a482710e0e03a436586cd18a61cdc39c86a30d0612ac3088f710036121c7cb914b073a40bc027859d218940be06f902f0681452e3b290ed8ea2405a817cecd0dd21a84278902f02fe42c62d785f90f060bc40094f7184463dc4027859d21da13cc0d385b302fe42c2876c487218b134453884a89ee3037c7b884f30b6605fc1a0502f867a0d3c5b84f7181be3a1c0aa914e96e33e5c81f8f9315a231243a890af120e26c44ae8993118f118486246118d961b3462983cb16e21ba4030834101be0e0a074c2710e0e231c3c78fc70e1603a433e83190e8e18440378a710acd18463088f709f8f101c785c5f90f0903a646380510d0642fc074861100da3a8c38382230d360a6c817808a81d3231c0288683217e38dc3c7827122921c1c7e380730a7a1cfc2ad8d5121da01cc71b87070d363fd415b8f0b01d22c6a876c377088610ec0d881c9080a206400a80111176183c70e4611880618442758bd4918f452438388c721da01bc0368ea30d36452c74380d920563a1c8a7c5af01721764076858d229b192c507514b8e1617e47ef85aea1db231c8768f71a0da45243838d5104321c2434d86991fea0ae47b850ed8e0e014434190bf00e6354446391490e121a6c34c8ff505720adc7b8c4f31d0e3c2e87680110bf216ba257c783095d231e13891490e0e1934785806f00da055c8618b71154e0fb420586990532311c27884f3116a230c4328031103e212445f8863117a22ec1ae88c71ee211845628bf49e171c1c83682911e1545263c38bb0a1e3102c7ac80150022230a85bd0ef13d942c61c1834284e31c1c2f7878d21621e1487f87091ea21a6c8a484031c6e42dc0438683067609c487851498f1a1c1c2f7878517b63d4434d84f3095f12bc2d747cda04227fa257cfdf072610320a3c0e1170103e631281ff040e312489d846908c22a4c02f87ff101e20b43e6914706061c8c39486fb1b62051c75380fb01f2127c25751478dfa1914167872287530ea45a5487390e62a2a11cc2390c89370637e87191b8229928a2c7fd0f8e13fc11f5143818a0cda8a0c18d038544fe3b68769079a3374289850d034e161a89eca9f0ed944ee31283370c45175e5408623040e11a419b805f0bae356a89cc97906d6250276cc2911db144de2cb857ea26b29cc3b8513389c6139c25451318ee23dcc06f8a72a25f15ac268512d8b1e126c895ca97069544a64708e32a24f1acc2e488ad0aee0ca43b2512580960462064c5d30191448e59f8761168d424e0408db11026424a7f7cfef00e5130e30b84c32151211602f85d7908a175a890c3570691447e14c81f0a23b3e4c519511b82ae3c9280ed01d072d446637f8ab0a22f0ec45f75115975606fc2e685cf0c1a2a4c41e85510a3a432a58fc597163d43665a58a930f8e20f40db90b899d71db439a87708d3b2bfc39a8cea845f2d2c549869d10562a2c41e90d90bc608ba889c46109361132884cc530e1543a639b90e915e1440e1738396a1e70ae454e4dc98b5e3f346e450f1863242c488190f321e201940e9910900e544463b68bb50ed22bc4614817f1dd5443e2b290770c2a066c2cc81d6a21b05fc2d7510b802a3872884c375043209ca883c36717dd1dce6be8772a20b0e7c1b384189c73329c75f88b918a613cc71c4099813e026448b8495096d440e8589102a2030c54880510386320dd43cc8e37087542c62b190b0a2030dd41e98799087543fe39b90f918a5438636690e08d5b41ec44c44b58d5a1af43b1892b114e279c4fc84670ba62cfc54987b1107a011c25a50fd811a13da87dcdcf0b0d43e630d817b0b5d42462d785ab09d64242385c7090e16004a751c01b1d4543de1078f24a1eb22fc041870b8e163fa2879c79915b112e602384b8a1e31e640e68ad8a1df1d444d750ed816a0d02875ca33147627b44ff8467189143a60c1861a9177230c2e488baa1cf13cc38490331f752dc65b88072a1cb40cc00950e393da2a944ff50e187920c5414882190591437e66e876ca1bb181c5498519107a436275fcca71d7e22e286dcb7908d543665328551036e182a86bc9791cce257279fd08f01ca3cfa86ac1810b05434e6c490c0a1a31b2c275856108f61452867c09b013a107277cc5af1dd2426c2c38fdf1df143360088c029aff399c1b7832b01de35fc1d785051a71432e28c8642a1931b2485f50c799ba1dc2862cac3170d42fe27585610a293f1e6298fc68c2338dc85f8a6c88031c2c18884010c2210fa861cc1921830e5c85fc39502ae42ca85ec1bf1de6183c85dc4fd189142c63658051216142e62a8860e9f3b27fc2348f9d0a0f141c31150b78aca1e6485a86cd1bf942d603981d320ed42ce1488072a1631b2c85650af807200dc32450ad89d61452855c14d1d4d42a62c9857e977f193422b8bbf00a1429e54988351a9a2992852c2b70dd108be003822f093e1922851c4690d7a188a6fdc1bd0c1d14863c98dfa89bb14843b7444b88961372850c19b02f6075a84fc57f0b0e165c683509d89ce022a84dc0dd0b0d425684a8c74a1332ad44ae509785d6190a84ac2c30d9e085c66e84eb17d138c635186bb0d72) (ReplayFast.packedGroup 6 0x14dc6d44f3f945a27e44f384671f7d3c5678a8f0b1482262c49588eb114e274c72889f89e2b227c49188e3146627d44e78e51130d3c2e3a690e29d9b02ec743c31b0e9a38f2735c9cf143e28144d08b91129938f64ec8a291356283c5c8895686370c6c5044da98f1a1e1c3268a4d1b5238866fe874d116624dc51d89ed1356283c70ec4950c922c5437f868917e2188c22d8ab09b5328d450489e7134a36a424a8649068a2fc26fec74d146536a651a8a09158a2dc65168a351482262c49588eb114e274c51189e7134a3ae47358e45047a2d0236fcb7117b61b7c610c5ef18991b7e5b88bdb222203a438b864d1b5212ac33e8c210bb21b7c6758dfd073a1d548344dfd99e640a44dc8885119226ec4de89ad136e26cc4d8873d12ba25e47e78e410d5e2b143588d651c0215cc86c4da981d230842ec8d779aee3d0236fcb7d0dbe33aa6bbc7551e8932b6379870f010a32a60098011002a3c52610cb71189a2f6a601d00f09ed2f6e0748f5e97ab17bc83b85af02f6443a5e1ca35114e274c511896f12a2028c88a4b7181d21e1c7af46cb947627fc5628a330d5e24dc47b88b313da43ac7ec8495162a119c35885e30c920b647e48a948637274c511895117222692128c9d913862644112c39f220d03a638380e9044a1cd439c87370d92314c365825115c60c6c58dc40321a52b8e2f781d30c350c6e7e381690d46193418d85d90bee3e3c2028ad920522b8c1ce914b11ee28cc4ff8991141e26ac2c680fd22752b8e21d843f184205ec13385b30d2a0bc256cc89d0b0e160c26385a10d06073c443c37b08810c6e7e38785080a29c47c74251844a314c12881570e0e1b3435180e90c9a38cc53885b30bb217e474284f30e8e3614009831b10c619f45e18c028e8f1024653808a863702147508013168621aa128c2250e6a09442f790fe84a30c6c11286c90d4603a412890170ea23e5c33e90ea8637089462986c90d4603a418d85d90c4219f439e87511f2d1cf686b89b88c433f64257c7511e890c6e2d7815104e332b412f42518c9a0944255867d0c41094687590b717aa3e4c3b28dfd154a0ca44bf422584a20c6c38382510f1e3f1c38582250dc201440748ca901d629c412f85ef04e219f439d84af10311cee26584cd0afd12be0088bdd1b0a300c43183ab177109c63c787070d062dc418c874684bf2c6c2d74251844a1c1c12f911104e2094433e80eb0c2217642fc8e850e16221a138c0e9044a097c25780eb0bf21c2c2f785f719521c1c028873b0cfa3f9438583e301d6022c1388da920d91cee34185670e8e0c3c7c744af895e097e112805101d21c1c3c3873b15c60f8c56c868317b617dc2fc877d0e1603ac8568f8f0116097c03980db0b0d097e39e8d770516097a5edcae30e76089402887071dd216bc8568bda9bfb3e4c31287510ebe25e444a89929b53055406d8581030e165c0ee4d77851638f25edcfdf16373d842c34ad981d219f4571878715b23e5a571c78704a219f457185d90bf21c2c74280eb110d2b8e383861196de38ca128c0e919e63ea47198e8501d629c42fc90f50e1621a4431886104a222d2112c707044a19f43088b1b0f1e0c643a38ca916e22ed45714b7196e217dc2b34b718e0e1e145ed87091aed2b8e383878f1f8e17bc5718785080a3e3a58dcb7d16361844112867d229a42dc25785d916e22eca257c7070f0a2f6c34d8f5109d613cc2574bd58aee408258dc6110f0e1ddc58d4bb3968628ea5b8cb43207d03ae27980ea96371c1c384869909d613cc2d78fdf1f7a1c2c743477397e240fa308c2250cfa1c1c308878f0632100c3a387850bee17bc6bb86988c232df407487070e2e2c6c3088ca70f0a17dc2fc85ef2066005440c80110ee518467d4861096371c1c38b878d1f521de4653869b052e38cc2fb85f91d0a005440c87739176212443488c3117e00c440f8e50844b1a0c112831b0dc21dcc3c7906d1d461c1c7e3870b0d362ecc14d902b0f0a132c188808b0bb217bc29e889d017203b48188b1b0b1a407a58dc60720491dce383878f1f8e37f42ad8ff51f1d0c6e38384031f521a6483684eb078a4302112cb7d01d21934112831b0d06014485f877300e52b663a8890512f22bcc4d64773895618842f7878d0aca43e2310cf9721da33cc7cb8b711f363e4c310875f0ea20cac4bc431b8d06014418d878721921dca18dc0e9044a41b40ab870717aa1c2434d90330b5e13cc14c831b0bb217e42f78e850eee1d1c40c8e1d11763472112c22500da1c1c60382b916fd08967d4822504e31c1c6a8807117aa1c2434d8ff51f2e13cc2578f0b1f3108967d483e30e0e354411280711c7a0a2c38387770e123e5c77485af1fbe3e62074c0e904e2314c072908f1e7e160c6e786830b6616ac0bf85ef205e1682138c0e900a209c48478ad900e241b256cc07321c21c1c8a490f30432354434c834109e60374743427180a203a4383868321a242a453086e900da09c43c78fc71c6e0c5c6fe81d90ab61334221843f0b0a0d3c1f684051cd203747108c028dd33cfc039427181d21c1c6d4869b056e3552074c0e90e6a1ce462986cd0d9609c41ea86e906ea2b640c0833c8dd31c1c7e38b1b1d9a088c37486a109e2004c202908a96372c6c0be889d0f0616ba243ca75132509c68a482710e0e03a436586cd18a6)))) (q (q (ReplayFast.packedGroup 6 0xeac5ee46e98e0e1b1c09546df8b5e161c0d28f6082573d44074c69b010e18f2051c12b1ac2028c09580e9183e3d5434ed03318a6055c5534683983e1c3c2048e851c7103a6051812b148e28e43418a0d155e03a439a872d1d7e3caa341c0a30256291c204840b20d629c479545b189e244a2095c0a3025608bc17ac9c105b31d5451f422f8d922df2095c0a31f0903a632687850de62c5432289a913d608d433e8972814703a411780a3145a1b846fe40a3825608bc07480a30bde1b845ed840305ea0b6433e869c85eb1e3c3c286f30c9a28d450482f5162a25bc33e89e685b317bc3c78d330e5e158c2ae8fc70f0a16ac2028c02814708bc370822f05b2100c095864d01d2028c46385b10d0612ac34e85d920521d3445988f7147625d42c5849b13560d7c561469d8f1e19343a68a3b0e6225d22d8c8c708061e3c326867d04d23c2c80385b11686329458a40a38c9a1e3c38b8a351256229c4fc8a091482288c7458fbf16e2428c2bb84670cfa2b144b780a305ea17643048ed10c0d0bd63c286e913490b6611786e117b504ae117878f22220b646fe82d9045e1e3c326812b0bde16bc73f85ab1b9e0bd4201815d0f0a1c3465642f58f1e4444326874d147627b4507869d162904ae11782f508061b7c34182d90f1e44443268bbf0e9a28ec4ba87310bee17e440c873b02561a8c1e08e6713211cc63c289ab0dd31bcc55a412b8f1e10141888ad9087610fc66f812b0b0d1b7e16c822f0f1e4444326867d01320bd4201874d116628ec4f68a0f162a125437986ff0c921e142ec89ab189636f455846cb93da2bdc50742f581d20bd4117469d8de63f1c12f42d9845e1e3c074864d146a282416c85ef1cfe16ac4f38dcf162a1bcc7e387850806097a16cc0e9045e1e3c8888a41141228b42b887170c9a2efc16c868309560bd4201869d07823e2c5368c6d087e1ce4398873f062e1e1437485a90a291a7651a896f0146229c495898b1e6e0da41028e671dae21b435e8a9300be214c414846b088e2b14381864285eb1e3c8888f5e85b308bc3c7911101d219345048a350cfa279c58a86f31ebe100c3c285d91e8108be36f822f0d3a0b646fe86cb1b520bd45ea868285eb0b6436585fd0dbe08bc34e82f50c9a168c33e8f148133249c04c890e85b31b7c3658da9045e1a7417a80e90e2e19345168a351256229c4fc8a091482428c56282d917aa279a16cc495162a119c5a2864905b21c0c7e486bf1add1b2e36f822f0d3a0bd432686cb0cfa1cdc5e08dfd0bb21d3481488c7116623dc51d89d913fe28a44ba8f9d135616347208d651f9e2b145e1c0ff15292f0639b86cb0cfa0bd46d4822f064a1b7c6b08dfd0c9a0e143a688c7116623dc49b8a3b13b227fc51489751f3a26ac1b78d651f9e2ad456286f30f0a0fb473c90a6918f1d3450747378d9619f425582f50c9a1b7c0748d61118d1b2e17a86df01d22dc43658d611bf91b2e32680e905ea2dc436f8d611ee10bd61178da90dbe0bd42f785af1cfe410c2d5815d02ae1a0c0eb861b0e6e1cbc2848785183201cc1c98219178112d655889a085eb0bd46d49111045e1b2c33e8dfd177e29841b985870e9a12d2365cdfd177e409a25ac0bb1c790bd66d49111045e03a438b864d145a28d449588eb114e274c5118a0914822efc81384ab0cfa29844b78bc31bbe254405185e30bc206fc17a85cd0b9e161c54980bb14ca045411985890c910bd60df80a3217a183c2a8883b107a1f1c54982f51c4d08be36f80e90e2e193471084b50bb217bc36584ab0cfa08ba679c013002a218a117ccf31ac208ba679d029145a28d44c588a713a625bc7d482050eb635fa365ce21096a17bc2ec86df01d21c5c6b08f9a896b36a425a8bd50dbe12d433e8d610956388407487170c9a1b2c117c74d146633cc3a69071116623dc49b8a3b13b227fc5148991141e25d47ce84610a7235947008ac5018a15cc066822e8d971c5c4958d611f5112d671086df01d21c5c32685a30d06092c36585fd096a35846fe8f159e2a1d344f64f159e161d34459893713fe43ac7ce84670d623f2442244b5945a28d44c5892b114e27e44f38a091736119c24a82071e8e3f245a28de7096a2112365c6df1ac21b2a5b8ca2d146a288c4fc89e714123d0424a8467171217fc7a346cb8c9a38846d480e90e2e2dc43658f149c431934710867d1b5244440748f989c4336a488880e90c9a3f942f785ab1b9e3884520898b13a60ec48834fe59b5244440748fe5203f17647a0874d1fb13f963268da9222203a47108b71945a28d4520898b13a6288c4f38a09162a0d9c37985370f0a0fb47a085e116e13f3e35880a69f5329044c588eb114e274c4fc8e8b1ca13e6e7a08f150b62407c3a68bb29d9b006427b4da98f0e1e34074864d1b5212ac33e8f9b1d9a231c6fe867d09561e1c326874d116623dc49b8a3b13b2283c4d5897506ba08d4324849b1585231e5168a35125623ac45389d313f225bc4d28e8b1e8e0d744634ecd8cfa1cd4028878d0f0e29841b98ecd0b0d3e6e6d4867d0f0e03a43268f999f3237f43a68a3b132226ac4ba8ab50d12399a7ccca4113163cfe4e983b120d136a63c3873500a21e34074864d1b52409c79f8dfd1ee33c2c365d01f0e9a1b2c5144e8b9d1629026d4c7870c9a03a47108787145a29044c589d306ce) (q (ReplayFast.packedGroup 6 0x7d4133867b1e95099e051829b148a27b40fa8a4114762c5c50741f5828618b405182670d0a121c14d89ab04ce25d41af8a3b046a270c514893711ee22cc32689ff1f2e29d4507840f07f60fe41a580fd158a19240da82eb071212fc0f481f51a7912fe11a835f069603f41fc83fb170e0e24175858903ee304a243c4bf04bd099e14d80a31356050c316864d0cf6099c2b684a7090e12964f68a3b141e12545148937116627fc2c780ff01fa40b45d984590bc22a5c32444878b5e1a7412f429b8286028c2c0829b0cf61294876840f208e1d4470f8487119226ec4df8907136635c464444a581460a6c0a1867b0f361e141f684878ea226ec4ae9087090d0a6e7af81430c5a028c13384a711ca19342c0829b11c2101c20284a491c3050c31680a30c9a160414d88e1011e03a45cf8cd891c318b4051868504ce129c47284a50b5616bc275856f19b21a540bd817f122915be7f48fbd011512960098f0e853702643cd90b7229a1e141f6812b0d46452c1ce8a512042409457a85c90aea40fc5a18de108b21d442f08bf51325099e04984f104ce1a8434c829b0da2006c2b784a5187d16060a1862d0b02097c31684bf1ebd13364838166897f2b4c2d784cd097e1a722c0c5810286028c316856d094e16bc12f8cd50d3b054466c88e9215a3f7a2c0c1430c5a024412f426789e223820a1c0a30c9a168c33f8267028617f42c0869d116623dc49b8a3b12021bcc5078ac50c8a190c5e0849b135608f45588f5f0b1a1c4c40c81890bd124064878a328d3b028c33f826702861a745e08581095619344808f5f0e263d0c0e69076920317f4480903e8d3b028c33f8267028616042fe84ab0c9a1e1434e903f12023f1c2028f428d3b29c47af45818b5e3f4c83b819b0b01050e13380a30c9a1a7452288b311ee24dc51d8a33138628a40a189ff17321bcc6a086450c8626ac648823d141e127424d8ab10b1a178c5b8cb7114c92f063888f5e97331934487c9ff138624dc47b88b30f0a283c4d58ac51ebe29c42d5885309b627648898bce82871a744e180a3148a1a04125867f121e1bcc4d58571147628cc514893711ee22cc255864d177e35043228643141e127424d8bcf156208f40a183fb17ea44841b0899114c2255a0a1ca33126e23dc0a187c70d6e20842358c48921f1a7451982670f0a2efc36f469d814619345cc869d0de6243c8768bda8d3b028c5cc864d04ce40fc7af86810f0a0fb47748a710b5e16ac0d28f6109d63d0c4878f510de20b1416384bb068242bc0548a4d0d392e667af8b9917821c4c7a187130de6028c340864d1dd216bc2d5815b02a213ac34b904900e63fec1158645207d2f6e7c98ff3207e1d443af90af15a2312432189bf120e26b44d98993093a111c391841117792f061338bc10f092f562038f4297832dec1384b99812209c2213c49b1561099e5cc8a3b1466099c3c889d9084e27fc4e1893711ee22cc0518a450bfa1a04125864d0b46283c7ce8ac513560d741f78bcf1cf2001c2308575202631944224b99a07e099c3c885fd084e028c33f84ab0c9a24063a890af137222144df8907136226b448089b31326451c8518c49158a0d742308bbd07ee1eb4420854f0e520bfc208892d0ba63fca133cf5f0eea099a5b8cb990d6e1894154872295b300440098e5710c51cee157816684cf028c3cd84270e761a043268ad9147628cc4ff8853141e3e7456289ab1dd216bc2d584eb16e23f7c0a8819b02b61a543788089153a0c4c1338ffa96e3270c49b88f7116620647b082cb160226441ab8c651a962d2c54987c7036a03fc8904b0186ea3daa57bc461184e0d5c195838717e92b66051879b084e1934487c40f0ea226e444289bf120e26dc4d89017115a449c85185771fe6130e157817502cd109e7af80a30cfe109c2c985af04e2066c2614427814619fc340879b084e28cc5df87750b5613ac2d78ee904e2161c2bf8fdf09b2165c1628ad71a0d050e5078a291466190c24d849d1a82191449b88f71166324411e8ab1152e424c3e381430fe62084058846b0182082479d4853880a101c40c442781461a0439d879b0c9a109c42948b7862610e2429c77504e23ba42d78d9b0336056c0a884eb011201cc7ef828f1ff60c4c163826784ce10e2213c79b080a101c2158427002a0044031801310c600ec00e8f6311591cee62f8f5e8b0316bc2c98f610b011a763a889011f26241c4bc89b1135a24c489d4557a02a28e209fc7872221036638784050f09028e05186790cee014c06c86e910a617642fb85f90bde1cec2cd869d0aae1b6c36e815710c210241cb8c191b12060c0c288b706fa04fa430c01310c11a7633b86c70d3a4394430c01520811cee2f786e90cee19e4316873b0aae1b742bf858701c21682429c0a30cf219dc06c88530e7e155a429c7070d8e2a6c873869b0e120a643b98ea100220214734886b1c7e21823b9caaf01111cfe58086dc81b3028c37480d9014619dc2ec86208e7717bc38386c70d36409c64f40d981460364374c6d916f9036637480d90f0a1c1c7af47398586376a396c5af0c360ade0cd817b1f8903667af80a30c5a1cd431e872d0f1e19dc33c869b0d32421404382b703da13cc836808b2056036405c8f9701da42dc3b9914c8dd3028c31686e91ebd1cde0cb85e88e63138c039472f9b0a) (ReplayFast.packedGroup 6 0x2f6e4f6846720592f0e0088cf297830cec0f98aa88ff707ac01f469d837e046a138c6df0f0903e60fa8fc681d3193405180e904e203e45218a3f0d3a19ec10d89ea8d3b03a44b980a301f2193451f8a391f4a290a10dca390dea420a07cc2710c5a03a44e08a3901f21b944eb821b202a25ca138c0e905ea09c42c080f884e303a417a80f904e21a743fd4b499dd23f9c2d747fb81d209c451c80a3148628344e089d7131e0e7c389871120d606243798933115e193477485af02b622e40f089a914b20fbc1508df3212d09c607489c104e20b623acc0cd22850a9e3fd820884e303e42c08270854303f41a442718b5613ac07c85af14e23ba4051868101d231341538a730ece055445c827102fa083c1a0427181d203e435189d7138209c44fe8a31126623cc326898f14b20e7c1508b490c450a862bb80c505410a9e7ef856f20d50a862bb80cd227503e67c280e981d21d6407c424593162d344e941e58eaa25ba07cc0e9014603e446282a70dca18b462685af0b5607945e1877917821d9c0bf83dd19ba18f41918c0509c6085c12282a105e23fc25e0c77115be18bc5e04ae58b0e423c56f8ae50ee12f4e51b89d5134e235c4b84bc38b5616bc62686e50c5a1de45e1806f00da05fc0a8815506461dc43178bd309ee024c276829f1e592f4e00d8fd1201d2f0e56f87710c7a0b0c1f041e581d216bc0a080a301f223141538c4d0dca18b430f824b0cf6079410e863d15be1d9c5e0c17d06810b365048aad12a10a164dd89bf135e26f472d89b283cb3b040a18cb907de050c7278ec106ce0e7c5a691051a6e0e2c3aa81e5059a082c14288050fe524063c58c4c8e7326e45ce89be854f028c340824b01f219fc074864d0e720c9445085ab09b62f0415389010eaa243e4e9835d134924061538755145a28f451a892b114e288c4fc89d3134a243c1f78fc919fa0d1c11d9012854f26e44dd89bf137a1a945b68b9d0dea2404153868e97833f0c2c38b1f176702ec70b831b0eaa2e7a5d2ca070dea282a5cfc9b7135a264c4d98b9112812e662bb89b0921f009c5168a35125623ac4fc89d3141226942308bd29203009c4dc88c9137626fc48389b7136226f44c989b30d4a118437a8c91228e2a345628d6d1562178c2c6473981461a0412580f90cfe03a43268fc3189a16bc3c58141213e2934487839d0ee21a8c39c89b9137e25e44c989b312022a0419480fd0161243e5268739136225e47b3890f169315cc19647398eaa24544e989a507de1ce2480c9b9119226fc48389b1137a25e44d686a512012bde4fb88d5122627bc5fa8998922b1d544c5490f937223244df8907136226f44bc89ad0d4a356c480cd49227523a64c388a51dfe263207cc0e9014603e434086cf0c5a18f484a88db0d3e13ac470cc750b5e0b0c0bf8072890f26ec4df895d135a0c0424340f981d203e4316821b8d9e086c372863d043a31d488683e081f303a407c88c58f12313207cc0f901d21d663ba8c4c8d3b1dd45d845ad8a8a148c30340f981d203e42c0c78b198d141e63990c6884b140c283426381060fbc73440f981d2092c07c85af1dd229c42d584eb218e29cc34a815102aa222c009824304c503e60748271014619fc25586870eb619342d18581149a16ac27884eb09e616bc07c8151084903e60a0868701f225ec6c2897705960fbc2d640f982822c8434385a30d3a3f8480883870712352c1968feb018a23141f78e0313a2233448580830eb203e2462c9a1118a240c734913b0eb31a8c2b7469d96421ce44e789d1119a242c4ca89c7139a2724041869d18ca0d2456282cb1a7a1d6239cc39f220a16b4166838a8d3b273c4e888cd1216265434e89c68b5b2c8486785ad1a6e1ce44c38989118226144bf898112ee33f45628e7917860d223acc0ff14c91ce669b90cf220a0e7c20d832d071605bc0f282851016202440287c30fee203410583050d6a188c234845f13ee23544f78bd313311a764e49051158a2bda2d6d0cf169a261c4c488c112fe26044bb8627158a11845de4581937222144dd8907136e26c44bc89ad0eb20d9c67e8c651a921eaa138c5af04e23ba42d5815109d610965398fde83eb0244047871481d303a47af4143937626fc4d789b3162e26f2074c1f50286028c2128c5f0c5a03a438985811032129431e8e8f0eea1e0425f87391f2d160607486f3084a411a252ccd90d221292074c1f50286028c212868518be18b407485ad0b023e5c36886d30f2242d2074c62d011e03a436984be8b5b07d40a180a3084a1a1462f862d0c9a16043178cd90da63ba42d585af0d2a3d840bd817f02aa349c83b83410f221de41918f8f1fb6192c16582f103c21d44590822b1376241c4ae8979135a264c1a584ff01fa0bac5c345818d3203a427584f30adb15bc2d744bf974a16aa252c1510b5910960fa81430c5a086c77484250b5616bc2758ba500e605547c7808b0422364480641f583ea3d7a133c59d1b3107d60a182670cf607d4379864d094a28ec4ba8ab5135512960a181f504ce19ec3799046890f257472e899284cf050c31680a30d0a0a6c32681f504ce12944d542678c5a1c4438980a30d0a1934379875104ce06245ee429ba122086e10d8d4484cf1d4470f8885119226ec4df8907135e153439387210c8619141678e31169107d60a180a30536))) (q (ReplayFast.packedGroup 6 0x18f4028863688c719642314b23883210741ce860516461dc2682cd050c0e147474bce970e05425e1d886fd18f221ec38d87190d761ae420c8607152637846c05095875a36c223ec63508fa3c7a849c3f505f21072848c54d212105363f4814ca1232e84393508b8936190a842ca8b104235b263dc6b918f506ee0dd8608a107193c5615079836e18326fdcdfb152541c617c8722a0d32064828c40b208d30fe61f904717861d1e3a3815f154d411e0ae8483208130fe2048f590816005461f5041811e17e47dd8772a07b102420580829f7713cc7dd47478e260a5c3a384f30d4140e632786430c8a40c424e9145104140ce20490f0a063193c58a86431a82126c235502f9d6e2d2a72bc759065503ae72b80ea9ed319ec60d4e579ed22702670cce105b1155e367909520f238e216cc27d04f20b7c12440eb85b2263c4e08f95148e28343aa8a3f01d617644eb89c11cae155c4b94e5793ae27044d48e5706f240ae6b789549caf26a44eb89c1205635bc72b895481d7283416c898f13823e545238a39168627ac3aa8a3f1762275c4d48ba712aa155c4b9902f0bee17e43bd903101aa037c5398fe901d622e2818c37922620f7c66e81a109d6325478485b2a05f2e9c4aa8379174e25548158e5781be29cc72b8770a057395c19e501592be2cec4ca4e6f95622a3216cc2d90bde27047b489c105b21d445238e6f0eaa28fc806c6cf2015401e27f8e450b1608ec1754e6f93fa289c4e089d705b2168c3a88a47200e1764720875514b239ba803c755045e28fa7fcc155030d3fc636789151fd7021c34d4c378e9230dc3a14fd3802200547e943638dea0d8a435c011002a004c4354fd38026230a7e2cd5b22753e067ef815119b10b6616c84fb1f0931662cc856518b104ae363878d0e0e1e143a08699025615947c041c195161fb441081c109fa153423642d993820b647b4c7511f8a291a725ccfd1586303e5498d3d1b452b0e35b8e4a85b3270419282d88cab195456140238046303a744c04d1fa529ae0ad8a6a8e6b1cd48744e7181363a2260bc3d5182d2cee32d8f6887b31e5c7388b3b07b13c361a480ff01fa3c32496ce5512593f9e86790a6981f34146074fe58cca2c52613c027184d2bde4478af69fb700548004fd38b2e3fe27dec75b2295304e01d8c1294d729ac7de4fd18c9e451a266c88509993a260108e8895b319bc3dd45f1802a2b62252c5f1094922b633188ac97d7004c5f54fb586ce3aa2571c79115c51d1e38987469d0b3a1455741ad835a3ed206cc78f01b113ee2f788c489bb13ec26e4a59864a29625d6c09317591dbe27d876e961f11445874fc58eaa160451f4fc395262d2c532823915153ea61bd87c883832d1c303860f0bc607027d2cb4b1aba2a2c2f18fd69adb36fc23645738d6e000c6bc85730bc637046b683f105f21c9c301841c9f3b0aa415887a30c061ca278acd5f0f9607f43d24d4d87e63532645cb4d03e60d9c6a78657073e0cb406680c511b2245c4498f990932281448a8f148933195c632913b03fe1ad46ae8b4b0df612645454c798136027420f49158d9e18da16cc915191603a44fe8a27131e275c16c8f9d1b4a31e27ceca59131d3e6e2f18f71836e182211cc6fd047131e6343839f0b4639bc3678c790c6d39be521839f13fa283451c893311e622bc5248a311cde3dc27ccc6fd001a19127b8c39f065a0cac10381ff22863dbc35a913a9edf2d2c3ca8a8b09363d8a7b5c6fb14c93d8e226858b0bc213827a3ca43126623cc5248a310d4a44ea645c0e91e8e27044d889c3202e26b44bc83b10aea115c7f9914b19162bca7a3cf831dae39747af87cd1da21a1c07485a3073e0d9c3a88a3b116623dc49b8a0f148a195c5a6832d1a96353c0f98ac510e628cc31b86a3135639941f78e7304762c4675b8d5c90e7031467e8c6503fe450c02f8b4b107221ca48acb11045e245275fcebf18ca000c07d8d5c922b2c4448a8885120e26ec4e089b1119226dc4d989ad137a25e41b387871326352427f8f3d1be626e279ec65119fa31945628b4b0f8e1c063808f3b847a191248acb111e1640e448a8f0f8eaa274a48ac91505b20e7c1b3832d1a9203147878f158eaa2822787cad50eb61c5c6f08755146a24ac75f86e914593c2e3aa89f896231c5c7858b111ebd3c2e48389c11362270c46489b7202e26b44bc85771dff10bc5794b119aca2c4476bce1f14512c465888e5c8e131b1c3844b1196223b463a8899096231a1c38b80e9073e3e0c1b38751147622cc47b8937169a0cb46a481f3018a3afc5888a329d7f194467e8d3998ca34e489d4e5d8ea2276272bcc8319b936a636786351b5218da71ec39f16c938e636790950c6d38c623e88e08213122c0844e27a07a268a710cdfd0ee205fc1f04dfd8a1a1baa1b1c6a506c537ce36c87689be3338410e827d04f20c341244deb8f5209ea670c21719c1377e1cf8df09bb708744584da99f02366e79e80870d3d36664a183ef127d35fe245853d099d35be1f78d6e9ae3271c4a28fe1133227bc6b7c35b155935963a889fe9a6712a426946618cc225aa60ec4950a9a3072693c9cf132a257c11a8dea97a72f4c4df4cf3930e1a944c54cc78eda2cec66e4ca5a15a431a64fc751147531c681f8a3a987f0044431435386a631c2609c041011a44ba5fac0131edd) (q (ReplayFast.packedGroup 6 0x3de47608143042e3e9a0a1ca4d1f5e08440f8822b197230d40a148df95be01cc3b882c30c6d0cc66e78ddc861306b4626812d0b5e16ac557815702ba0c243bc900f072a35f427180851d4221ac009916286130e4446f8770825b06b42d580931856023c12f81ad0b56024c6159027192e101406c85af155e055c88883310b0e15fc8838d070d0a04c4096830d061241ec83a8b9509110cc60d68c9701b216ac0498c2b204e24045248e4f1e62026435385af02ae2abc202840f0596023c2c3857f0176341c098812d061241ec039907509f21bfc1ce876503be1d345f783310b9e229c4f38a3d145a0da41038a830f75325e64b80a3027e06b42d580931856023c2d7902704be1c3c049840902ae44441ca90c507d631ac1859008992f325c0d685ab012630ac64ed027222d325e04981ad0b5630ac047858704be02ec20491111d5e102464e916891cf026445188e713ca28d45108a37145615343528bbb1b3e37b4394860d084a1bdc1a1c1b71741089e0718342835b06b409f82271ebd2e3e2c3857f034e16840709106844f06b409f82271ea929e6387878f062230da113c1ad014604fc2f785f90bee1ddc3bf8c3714f2089c188915900222cf60098ce694f31dfc3bb81ad0bde17dc59e87410db61b740ab84e79bd63baa113c1ad0bee17bc05187770efe30dc09f85f90bb2089c22b8a79061e0214435865d171d089e0d680a3027e17bc2fc85f70bb2409c2c3857f0b4204c4070812f044e139a53cc6610132325c3a68a7919c532b63878cad22c32f0c88cc651010937ae2fb8157030a16cc879915909ed325e51d88b3141e27b452089ab092a19746258b151b7a44643244227844e159e3a689a4844f089c2b38073192e342418a8deb1e9d325e1138567195a325c7a7c31504fa0b143a2422780e231ac37f8227192f1d3453cca351412279c71f896e8dff004c1498f590729139e51d88b3126e283c4f68a411466194424a8c4b0c8630ec37f8dbd156226aa0d6c1ad1e9e3d7a1f4c37918350b7e21e83e9088106b60d685f90bee3d3c7ae82df0c5a34fc23c84811dfa3b240ab807320ea085400982931eb2325c31b839514f2431216fcf4f0bde409c3c187770b0e15fc2d080d7026204b42fb84a70bf2445c21e8441073a0b7c009916085bf32e481384e705ba0b7c0f881f3112a393a88bca4d1e62393c88b8ec0a2c317e42fb9159010a459475044e78b0e15fc2d080d709ce022a7a7c1ad1bdf1ddc77641ad835a3d3c22b916107b61ddc3b4876d227e313c6f75161949245827a7c1ad22d63d3a8b6c1430ea23cc28b5c1ad0bde0f6c6eed0271eba050c72782251d810f6e3c583da835b06b452485ef0eee377422b916722c31a9c8b04ddda04e161c2bf80bb0b4204b4098916b1eba32e47988e4f06ae36545f78ddd1d8145ae57e876d073a45a67ae8a4d065a393a8b3c00b0ed906b62fc85f7035a10247ac8c1f010a3a84008916590d6458e44c8b17003945867908623145628bc4f18a7f1459457e3118a2b145e2a3451644e788aa16a42738d89072d457651989911cce25d28adc66f13c519963328a309e7f29143318a329e5316ac049808f1856097a39ecf29148911963a8873c86a728c45238973138226a41a9898e846308c479f8f1a846322cc49b88f7145226ac50789ed146627644c889751c8a3b9c3138fb509fe08c42328a9486130f0c18484389da73b4c2bf4f3f8e9a3cfa804c5670e893c5e5198f172011339e67388189b3336644a05155a2aa2762875ce691d42020c7248d6f17b923f652288fd13a9113e22790eaa2b317dc2fc8014a1ab17dc38885b095c3004400a803a90d343540ed47738e8e1dcc4348d8502be2b828abc011002a0072873c26317b943268668e6911ae2f723d4d0e70f524322183c28b060e0bc28aac9c313560fbc8aa48fd92a6269c51288fd137d45564e189d91452255c6b18990a2a71d4443d8978a2a325344d089b91ade28128a7c94f140e26ec6b789a2a29722740734ae18bee2b828a4c347134d451e2c5899aa28b162c5055143930e44f650289a106aa253265ec2910d9a1a6a635c06f18d502964e98cbd014944c655785ab1ef6010401d887909a511f62d7815715be11f2897c0711c652ebe840839507360afc5d74a79983229e43765129802a004c0088ce6a22b196c5d14cdb9392336c4ca4c33986629a4239808c8bdb15742f687490cdb10a430d46618cda19844f140a5814a28b2330c6611455444e14b8c54a2232abc149828920f6022a887cbf31c9144361e0833ca20f440c31a850d00e5440e31d82c50c693eee7dd815d155e120c0444fbb811e02447dd50b58d4e42d451750ff80de01b437850f9914e23ac4958a94a1eb227c4718923152943ce8818398844f089c16c50f190821542876c22b03e609da875c4d709aa143c2b54ca58c4a189c3518457194943a650f8a2513c23b2c51150e780c60af2871d0e3134943963b885151af9438e4d089a3133e269c1b18996a1c30d441a450d79342269435289a684530b0c11450c985c609ea862c2c707d542fe89e8768a14b32648525041a08e410475050b59456273c4b58a2d1f43196c7d046ad955e1ab2823c74700263d648234abb95761bc23b9c5f90ee542c636d8c56954701b410f8aa29fbb306403981571fb942b63678afea14f) (ReplayFast.packedGroup 6 0x2d2c24987c682630f0c25781ad01d204c437984a7071e158c877838f0ea21bcc8254563945227b45078a45092a194c2a68b2b1465129e1e184af18e104c61e185b10ac612bc0d6826f025a31c47c784070bda43bc3a8838f094e26dc4d989bf12f2264c24a854d06ae12cc22b81308bdb31c41c78f8f094e264481689ab08ae0d5c098c8e5026109c63248ab117e104c62d585af17de161c2bf827109d60adc0a8839d09b2039c0988fdf058210e22d8ca710259158e1e184af216e0f0c257856318e20e3c37985b10ea2412a2d8c3c3095e158c638838f0de63f522b1c3c3095e1e6c13781ad0f0a2dec20644af835a03a40968c4d0b5e3ba42d5830909d60f9e0a88a730eea3f7a1e1c1ad025a38cc03883e708060f0c86043e7825a06b4719829b04de1e6c14f838f07ce1bcc38890511951123e58a8ea087cf04b40d68e3305361e6c03686110f0a431466c82c1058a102c2d886ff0cfe2b84031827714dd0a7e096829f0e224144042429f825a06b43c2840b0b62021214dc6d71f9509be09681ad011e1d1c074826f061231c485b82df025a023c0d6874701d20c24638838f053509be0968747035a09bc48090b7035a04b41378901053e0e3c3a383e71fee04b43a3808f035a097c22b90250a9a12cc24a864a87cf023c14dc3e7205909be14f838f013206b4096874701d21c4c04783090f3642dc3c28a4d07da3d4459086a304de0a6c3a89025119226cc4df89ad12f23ed42f185e1092a15343dd91531742140c259429b871e02644ec88f71452283c8168f971356178422b829b177a116c519426f825a06b4047874701d20c2485b829f04de0f9e22b825e8613097c7e6848111c2245214fc1ad025a1d1c4dd829f1202327a14fc12d0e8e26ec4c481ad01d2023c4e88b4d03e61d4451d825f122a3f320d6c29f025a307c3a389c1035a16047c1429f835a17bc2fc85f70bb20a7c0518a7910c10b7e3a8838f136e26cc18489be853f0a7c1c781ad0bf217dc09683e707b63e3c09682cb035a17bc14f83e707b6103c2ec848521de17642f7829f025a06b41f3840f07b60b2c16f848591ee28a44f68a0f148a2c5424a8c4b1b3e153437d84b70c1a063408981ee87cf103c2f785f90bee17643a391592216004443580131d4239a4018865d003a125462580f70a9a03fc32186fb0dfa367c6d7429f835a17e42fb812d010a1d1c1ed8c70835b04b40d6813f0bb20a7c31042df9686192a138ced30b0d06b62f785f7094e04b40d689eb183e289c51c8a0d14861d1c38984950cb215344e084b308ae3e0c2c3857f11ca069c2d084eb01ae03840458a731e4d06b62f782df204e115c0968271091e31c485b865d0bb21dfc0d68be1095e0f9c2d0905f0b0623d4072862d19b238aa1f3c0e31ee622c41f3821d090912be3188b432045123e2f785f90bee04b43a3904722b2442c008886b010a3a8400e865d061312542a682e3990a409a16fc2df04e217bc096829f18e242dc2ec845704dd0b7e0968271053e17642578250853f17e42fb85d90e8e2182138c12d0eee3bb43b4876d14e605fc0c290fb0b6509be32e8099149a2c840d68b431406272450589b3130224342a68d4f07de0e7c2598e45091e0cb20d6cdc7134d04b60d6812d0b5616bc14f879104de27ac51f8a39141a26a453f8a430146036433082710e1a3fb43c08e3f0e5a161c16f89730ac6440426c426f825a0a7c3c881ad0b5616bc17180a301b209bc138870d1fda0adc396825f0ac61ccc0a8840700e610fc1e982de84e31e442d582710f0a17b4615426f8f22100c0ae815704de0c22171c12d035a0a7c46282e322d90e3e32b865d13d10b8e3c885ab0b5e100c0af8785203614cc38a857f0b0e44441718595072a0f048a5429f835a04b44628f55035a04b44628f5f035a04b4462838f1e623a640d6812d071e0a7c82186dd146a28244a88bf319711b760d6812d118a0e3c3a68f30871f16bc0ae85ab0f1a0e3c2b1855d09ee403c2048fb8871f1e342d78f390c361654850429f825a293414f8cb9071e28d4453892b1412279c51e898b13a60ec419680bb09fe160c2ca895117da03dc61686fb1c2244aa1c7c74d053f06b409688c50b5e055c2d58f4d01460a7c883838e8cc31e3c06c84030f0a1c34837412d825a3d5409681ad189a1e1c7ae439390b21c0a1c7ca3b116624dc50789ed148226ac51983311c390b7e3c7813f0b5e1e1438682b704be161c2bf81511a0e04c416f4143827e3d7a096c143027e3d7c0a180a3035a16bc2d5815702ba0a7c096878f08060c263c2910706110a7e6e78f7b20fa1b74118c2150c6d04b60d685ab0b5e055c0a180a3220e050c09f9027035a16ac09685af02ba403c0ab8aaf01460c2414f83ed167a145c271852900e60a8c11883150ef21d22198c6510cba278a118c66104610c263868cac853f04fc0d685ab0b5e05748078157155e028c2c3857f1a0e04c40978b3d09c614a42768073051a3d3c1ca82291e59050e0d685ab0b5e04b40a189011ebe100c557815702ba403c83a801309c630f20a1c29f028645b214fc1430f3604b40d685ab0b5e2abc0ab815d201e41d4009853309c61e1403983ed071e0e4c64e8dcf042a29440f8822b068e32e20a1c12d035a16bc2d5830901d20cc45c790590b0616842858f0911be01b40aa817b053e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16bc0ab85ab155e021c5b084571ef641f4615828d0126292412a86a704523fec115915e84531a9c79681f3045218a41ca8403216909562d58087155e16bc0ab8b611ef630ac524851720fa0a3422b8255120235f41ca877107da1a8c3118f21145a28bc44f892311c6268451589cf0b3f2ef437a908a8ad306fc1ad859e825b15a451f812d1bde3eaa2b4c12d0ad218b47af812d0ad217e40438ad30b2e11fc84781d9213617dc36e84030782316c37f83950e1245647348085219a00747a488988e130b743bb843e8dbb04b42b4862d010e2b4c2cb847f0b0e02ec2b746c1a2163a8472480831cd20d845c8462d810e11fc57245698c5a15a47af469d86d62fba2b4c12d010e11fc2c38ad30b2e341c2d9869d0c5a02ec2b490f28d3b17e42fb808722b2004412a84f68c5b37bc0964621a18e147e16f86ea82b71c7420f412d825a28fc7d580870eee056a096c77f0259140e60c86fe84fb147c3b7415ba27e1da43b6815b058e1baa096c5f90bee04b413e91590022004c5ee875511310b7e8638cdd184909f60968f5f05be09f21edc4530a690ae628184fd0c0d09f609680870c423434316845708f6416477e858302aa131c26480731ebe0f6c70b837f1e223c8432586610d46435c3b88769073a0afc16182b90efa2ee4178827d0456191c49d46619492188a325c9a11c0644f2316c0190bee161c0d384f70a1a3d7c1ed8c410ee1188609685f90c5a3bf46678a870c4118b6043812d0b0e2d840c28621989e18463b88f5e8a2b1a0402784d284ab01bc23d8b60825b17e42fb85d9010e04b48ac801100263a845e18e69003a226433186a519960954273cb1f091f2e9c724425588ae17e42fb8011010e161c5b0806f1bd504b62fc85f70812139c0968c190dfe0e541448fdc825b021c58f848f0d4e04b420485f900de11ec0ec8587017629242b78a6d078216a41ca851505ba14f421c834f06ea184451e8a09145a25444d28a4112de22b439480f704a918463a685ed948a28ec51986f51bd915be70b8e8689cf123c20484e70bda36242b7815f072d17b6043806f08f62d842c3815f1a1a02ec1cb8569873a15a478e456f810e17dc2fc8d890dfe022c23885871bd62d822b4c9210659139e24786a70812021c2b4856f09ce38ba2b7ca4902be055c0398289072a0afc178822b16c2115c8af456980de11ec717815f16c1123e805812d8dce313c09682df8eee44fa15bc99f127e1a744ca426f8dea2a3439182a9127108c65108d47140e268c5c889d0825b17e42fb8087025a056c27b8d7d1d921bfc045415b88f6143484f85b2825b00642388b60810f021c096815b045e08c20d6c4050e261e120adc08702b606b44628231948e09bc7ca415b810e09bc0d680e9025a0b7c15b8ee90b5616bc275815102b601cc66c823111710ade0438a3914620b7c4f581ad1f9a283415b86f30ca50ade0968087035a3ba42d7815b117216ac275815100e60a3c0489027011e09bc15b81a51fbe1e1454e8c0705820b143cd84391b960dec796430999b23fd216fc08704de27040d680e9025a0c247c1426f810e04b43a38247a1aa04c6828906a810f06b409685af14e23ba42d584eb010e1c1c051863105be1884363856f0c21021e09681ad010e3ba42d7813104de091c0748569048e04b40d685ab09d63ba453885af04be17b4389848e8bdb04b453881ad1dd2231400880132091123e2b78cd90c6605547464247825a06b42d584eb1c66430c369824684df04c409681ad010e3ba42d7826f01d2123c2b4c4bf02b61b4c1188088891f06b413780e9025a04c404385ab14e223142d78f610b06165424787130d2220645ee8d851c9218dc1b581f31579123e04381ad0b5609bc2d78f610b06165409888c5025a29c427585691dd2123c6388751135e26cc4a08bf31325123e4e18a0f12ae20642b78cd915c627646b789aa84df06b4096813114e216bc719874702ba0a44369808510d61a6c1c786f3091d04c6096808714e206b42d584eb0ad23ba446285af149204c4047818920a212fc0ad819b0e5a0a8c04486170f2207841478595013209bc19282130eea07c47968c711c2e1a6c115824b0d461b2c7c986250c8a192485782090a4a1fcc3e386fd05b64522137c1ad010e04b453885ab09d615a42d781310336185c2ca8dc8826306b4096808714e204c482186210e8e39a4042886b221e3a82098c1ad0c4219fc043812d035a3ba453888c51c661d1c1378e85208e1dcc61f8e690522018c042886b15c23a842f88849103e00741ab86c1150243340f982771fb6194c15f845b0df60e541f68f0c810f06b409681310e0e028c2f686310c5a1b1c3848dad18fa18dc34d8a630b5e15bc04346319dd216ac2d784eb02a2314c7ef462d826217b40d686219f9a097a308cfeb0c6d17b609681ad05c71c1c16fccbd1c650a7e10f8d4484df06b40968e330e8e435414d9068826304c4137829f05c60b7c87745b181ee0d8470987b88ac7056c2da44af8fee24e2171c26f207e0a7e09681ad026209bc074829f14760e3c253902c853f38e47e6902684df04c413781ad025a38cc03883c90536430476c840308161e6c14f838f21aa411c00a801d025a06b471983c900e2430420590d510d6442c2a68ea1092a0b8a253c457204d0f0e2a682ad08c63c0c6a08643059e) (q (ReplayFast.packedGroup 6 0x16ba1a9c0e908fe292422b8597089e013488e8627120a1d4477342959aa21a8c16f412d86a6085404381a708fe11ec2388457025204b483980131b221c4c184869b153a01cc0ec86a305820b140f88295098e12ec032838108710d4e04381a708f6051c039859708fe085401f847108ae04a409680e906a504b63a39047187e0214096906a842b021c0d3803f08f611c40948c4d0b5e0f9c10a451586560a6c811820512b624ec6b7895e842b00fc48085af034e021c23d847f08ae04a410a8157028e05fc3b886a3052a131e14d8c49140e253c4c489a313a221544dd429b8c96261a10ac0730536058201fc129034e115c043847f08e200fc10a85f90bee0894389808b1fd21a8c263829486a7113c01d804d00260d4c7fa86a3098f31c416fcc4922390a565218a31182228e210ac5f90bee1d1c8238c3f183e0214096cfff103100fe0438129034e11fc2fc85f708ae16040968515098e0dfc10a8583099200fc38987a9010a4324041403f88ae11fc10a858309920dfc23d8471052a01cc53987711fd20afc1618865007e022c45f82732191085671d82df0b621dc43518214852b11c423f84570afa1324524837f052a290c5188a3911723fa43518c10852b293414a8ea11c92439c5568e68852b29340ee808b052a3fa435086a30b52061c1ce864703e62cb470a90610c96312482a46478c560cac4c344c7834e145404384c70b0638ec310c7770ed9085662482148b63453c4e84515810e04a423885f90bee165c0a38a730ed201443bd844f1fd200ea271c64314750ea686a905100210dae52288b3126e28a451989c3141e255c4c889ab0b6235041b583a8891f1d4451943c987921d444d98941132644e432343c9941e255c4c889ab06d6191a14fc37f04e9069e0d38129010e29c477485ab0b5e13ac43c829f163e423c84d858700e602ec17a83c904be0224109828f01d212a46a28f2d03e22b5c269822b04ca01848638ef90de60b7c10a83db9e0631c21e4c12902ba430c83584030d810bd6047874702c10a7e0d3822884a32964526898e844b17e42fb8f8e834f0bd41128129010e094458f908f2136161c0d384f309d621e41ed8073053e17e42fb8129010e14547c7828b81160a2c789431b9da225e2184c06f00da32ac37884f32005094617a82250bf217dc043857f0b2e094460f88191b0a3924397869c84a30bd42c381a7025213ac2798225010e1ddc3c1831b04a2036c184807284a3161c05d857f0b2e2d8471d808b03020f241c0843d203233c41288e150ea236544d643c98cf6373218dc7830eee04a438982f50b0e069c1ed887909d613cc05d80870afe165c11285f90bee176428a831b03ae036c1868cdf00e610fc1638ff4864324845ab893c863715fc2cb85871a0e2d84045806d15763fa217ac5f90bee176409487471d4204a43a38e690577021c2bf8597091d089609480870afe161c2cb812d034e13ac112908f14e6431a112c0bb0b0217640ebc1d7042b27044eb89a9205628320ebca4d173e075c1128cda83af261449e8977130215a44bd412d8eee42fa094c087025a17bc2c985af1baa23142d586e7042a30ac02880910ab214bc30a861709ae1e440bd81d70252160a10ac12d2152021a096c087042a0aec17a8a43025a115c23f847b1462292418d8bd9148d04b617a8a3f042a04b415d89c113523eac0438a6112aa24044eb8d6f14190bd604382f508fe085415d847b1ebe0c6e82c862085eb08547af80870576298410a812d12022ecc2c342dfa2a2273a15dc21505ea08547af8087057611fc10a905908ae04b42d789010b0616ac7948b810992131c6158e21012201b40b0801706fe3c441248f670c960af45e98b6d20ad0aee09682298452021a118c37b18c108a689b8dca842b021c114823108fe423c1308f55025a08c4114808708fe2abc2d585af0b0e057415d80710792049410a8c028577057426c84e30a1a0aec10b863c857741ec35688bd0116219400e91310dea19ec19990cc84c32b7c57f4231845204b41188a4314620aec22b82610593291c5248bd884c3021c23d8a2712022c7c83e89d712aa098416f42bb846228fc114812d1f56021c5308955144e24042c389d704c3283405d8569135108c6114812d057608c4373808708f630647bd907d0dba0a3410983950592340c2018261064108c61148087057611ec60c8457064a04b425585710b5e240457f8b1f20fa31b435182c505be355452780bb049608c46248e6a824b102409242bb85761b9c0968229010e29842d585af213621e40ae831b00e20f2436e900f21fa13dc14682130a5e340c164851504c309847fd46dda2223aea18dc5af02ba16ac43c8587010e426c53084d909c644cc28a831b0026090c107911103e10c6e83d88b50e9a1ab215dc12d045229240438a61064a0e1425585710b5e24041e68aff0b0e16ac0ae8c6d1c2e1a8c6fe82bb058a02ec26d82a3072a3554204824b201e08c4735831b0dba18940f082090fe61fe440287b700960adc3848a0b20b6254a384c6f51fa20a0c34746dd95fe16ac84d850d21f908a60968087045211fc36e42158126021c23f8a6922060854146867b1e5918b633d9102845304b4114862c8dbb16bc557815716c118b65188a3f14861a9404385af213e115c3304255932222544d54229825a) (ReplayFast.packedGroup 6 0x21c028847108fe115c2fc85f70bb200dc0278687027e168c3418747208e0ea461f87731cd2442c40c8ea1010a020c40f80311092292c1d88c49065a225435e86bf1b7635e40ff8f6e80a301442ec81430b0e02ec0eb415d82aa36320a1d137010d01462fc85f70bb2021c01b80a3009e1d1c82383a922b2442c0418ae10082134c26a853d0b2e2d44724404f806e04fc04380a300a20584027847f08f608a42d5404f80a200dc0b0878f010e050c530908f014616ac2d78c6d02ba1b7c0278e371bfd013e2b0850d22661d2c2698319009d05760438a61006e1e3c06c8403078205744258785087e403c027870d0e6634ca0b0c14300a2021c01b80a30b5616bc58f821504ca41642c184c920b230ac048808708f611fc01b816107060cf45ef8a8682c330ac049809102c205547bc820f1d190586039816104320c5400b8ec684cb050c04380510b560854615852f006e156c23d80a31ef641f460c821306820cec6aa857d09ae09947d64215851e050a0ecd1110dba0c3c244909d1831050e0288037027e07640a182151ebd08a63c78fed1856156c5998741062e1bba10ac0370f1e100c80d85aa8343013458c41438286021c0ec847100a200dc09f81a11fda1c3c38685b5155e057459e41a7955e04320d0c051010e076423f8457006e04fc05185ab0b5e30ac297815d02ae156c78481a71a0e06841f68215131e28344aa89a914b22ab210aca4d22863ddc833865119c6333416641a1a0fa3dec1468037010e0e5416382bf0341069e2cb81a709ae02ec0268f351eaa342479b8f16834f076c2cb81a683b308a4028c087006e01442fb85f9002209e43878d3f03b211ec77e8ec920be0554039830b042a33a2149c04d04ed0836106846522b909e6028909b03b317dc02885f9002207640a1c143006d076600c8037027e021c0af8ec908120e5c27b85610a1a132c63540518bf217dc01b813f010e076422b847f04f2021c0ec847b08e201442fc85f7006e04fc04585031ebd07662fc85f703b2456400988990bee17e401b813f0e9a20620ecc051211e17e40438a6103b200dc2c382930f1e0c442028441066a10fa149c051051f161c0438a61006e04fc05d856f144e28344eb89a9025315a44aa40518bf217dc01b813f010e04a422b847f00a209e660f881922c210b2106c98f146225cc6518a3880a300dc38781291a7e021c23d847f027e01443c78311080a028c3a4874309821bbc7c4905e80a304a40438471011600dc09f80511ebe3bf468380370e1e021c2fc85f7027e1bfc0ab90c507d60c2c0d0cce90b0501460948efd010e11c40458d3f0b2e417c0438597006e1c3c2fc85f7027e102437f8157052643141f581a1175e014418582430e8a0df42628ebc825317e42fb8037027e04a48ac8b3c834f3a241be8138833728d4096c74d147504a601b85d9010e15fc5b085870b2e02ec71d817d21e6075c3c78311080a227201bc0370bde021c2d78593025202d42c14129825200dc2f785ab09d6021c6ea88c50b5e3ba453885932152115c0969051033618643ba8fdf0d4631c416f8f84825b0d4c047871306120bd201bc087034e11fc23d8037051e04a4096820d04f20854378420d802e2d24106428f810e069c23f812d006e11ec238812918be0b241b586f3063641440448381051e084c0f8822b1f0a0f6c88e431b834e00dc096831b010e11fc094847108f60b2462f845706a50dae0d38037025a0c6c094808708e211ec1648c5f08fe115c1a9905101120e04074806d051e084c54e833b068207c4796857d04ca113a1a9cfdb20d50c6e094808708e211ec1648c5f08fe023c3a3871301163fa437882c51d1a16ba164c0871202431c66e8b1f14e6222c14ac0e505170d0419e820f070504b601b8087034e11ec09485f70bf204b406e80110e26343466980b90b5205540398cef042b0b1c1628bca841b03740438581218e337468681dd1ff229ca096c5f90bee00dc04381a708e211fc22b8129007e04b48008c1e825b04a404381a708e211ec01b803f0bf217dc23f871301163fa437882c1058e0b1418487770f06018458f828b0682076421f8bc6807f1ddc5d84037834e115c043847f025a00fc09480371d0a083423d8c71042a09e43518c49091d09e653585ae825b00fc01b8087034e11ec09485af02aa29cc53540e78cd625c201fc1a708ae021c23f81290bee00dc2fc80110e8e00fc0738a49041a31c410a8713002e04b4202848f08ae11fc0968c71177e115c624862703e60c6c1028279061a0a5411583c8852b11ec238830705e209dc7f183e684f325d43598970842b26fc4e18ffd137104b647e84c705361acc8aa40e7810e343401b403f825217dc01b85f900221d1c2ec8017034e021c2c08d0d01ce11fc22b8a4d098e1a8c3b88051073a00fc09684c9191904b64c68985127a3b844bd403f86fe00fc073ca27131e27044aa89a913ae0fbc6b1403f949a131c3518771073a30e416c8e150a2a418201bc129007e317c04381a708fe00fc23d847108ae04a410a812d20a202241c0806d041a09e4073803684f304a404381a7025a0854828803f06a5083652182c9146100de23d8381054603a40c4847f1492115c63882950de61914115803706d609e410683e78992160a13cc75112110836106827704f20c4c1bf4381a06a))) (q (ReplayFast.packedGroup 6 0x16347608061197203fc1a98363958a109c54643539c8227942a3849105be1aac09e4351806e17644fb86f50c8608a624e849b04510d0e3bb8cc68453244c44782291519075e01b85d9149240a40eb8a07112627bc5018a0914162e944e48a051e420d8c7208bcd1bda350435284610a8a1c8c24f82ff1d65075e01b85d9149240a404c83250596013c56e858b0b1a37840eb8a3d1446274c51a8a2d1c822b1467e89a50637126c07f80fd1f860bac35b831783fa18920ebc09903ae1d34522830b06131d544df41d7949200dc2ec8099064a013c2c6858b15ba40a418481d714550c2652480370bb20264192804f0b1a2b748148b6d08c20c2418ac755054f26ec15389928613292404c874d06120c2e1e68620861328ec4d582a7958a39ba027c9f313f2271c4fd89f713ea1a945ce8b6d0dea2a348188ba30e463c1441482ff054d003e814804f1d8231fc4738f4115a2021c2c5858d1c821abc5628f2f09361a9437a8a8d17461c8c7828ab105fe003a16fc54d09221eec12fc3430c19026601b8099147e289c4c789d701d60b7c3a68a49006e097c07542df870a00dc4fe85d9141a390416585a30b16050c3a6825f84be291a121c49b093a0d44712823b09fe20841758d6d1aad050e5218a310d4a28e437a8933115e3d1c29c86af0006017c3e1883910160a0c0a14099813212ac01b85d90b46051c1218a3d0eaa0c244df428185ea0bac532828105bd0c263a6825f14890bd624e8e4109fe03f41758a6503d207ec16fcd3d15260a2e73d86068487090c14582cd94120b263aa89b28517090c1458657057f0a3451a428b848600dc132903b0bb22b742c5858d1bc240a415f88a51312422c322849d05150afe2ec858d05960afc4e98a35137a0d9c1cf849d0936377c6a6832d179e031408042bf8bb20aee2c6828f851a2a3424e849b0eaa2ac44c9428d8eaa26ea132cf0b1361090e2d180370bb2026425581470486195c833826484871764814824310fa22944c489812116190c322849d0b1a0a2e5588976848700dc2ec85a3013212ac0a382cb048627e45118a0913a628d46d2836704be288c47588a71d1629043038f9b212e2e346d8427d8f9e1f140408f9b032a171c8174243806e17642d180990956051c121874d04be283a121c0370b46176404c84ab0486051a13cc9d1151a127424d8ab11329090e12185d90b1a162c56e90290e9a09e4546849d09362ac412f89aa84f31d34132ca3b04bf1ddc6bd4243806e1764814888f13de27dc37a8a8d179a127484582298b1a2ac44cc4225875e36ec19641478596292410a8f75028e262c3aa8978828f40a40a389f9114e23ac5118a0913a628b451a89bd048a36941b3839f10e60cb20a3d029028e08943aa89b8844b1a945ce8b6d0cce14e472a822511b226cc4e4875906ce34c2112c1ff1bc21634613903b1b4a1d5469e833713761ffc07e823f1519085681482cb041a27ec47788ab144a282c51e89d5131a28bc51b8da519fa2b1429c8b4b0f8e13fc4d3420da05208344bf898b118221f44c288a519e625ec4c48987130223a43228d412116190c720849d0b1a0bfc5d08f05169603ec545420d870a40a410689f9114e288c51691271b4a2b0c67e8b6a841b40a40a38161113e2814515858b0b1a075e546849d093612d20b0c6a516da14e43578e5508c205745038a03174a27245e68ded1c8215145a5882b093d05765ce81ff0d4a3954357853916da0e146f0858b0b1a1d640ef8da5066e2d2c07d88050f2a357c14186f70285051e46a89f313de271c4fa89f70d4a328c5ce8b6d0dea07fc81c40998bb202646bb41438d1e09f431140998bb200dc3bb80991eba3d343a68f4081331db43b4839d07a21a8c56f91691eba3b0452490e311ce026472790af1e8231fc44a80870eb2198209fc9e50cde28da043c9ef13f6276c72d89f680c328844f08b431405013e87489f2806f021c01b804f0bde1e3473f405188063d0a027c04f14e2018402880370e0e18c409f88191e86013c02882e3006d01860288037009e1c1c06c8747011e021c8688ee90b5e3d840308b1f04be160c0a1815502fe0a2c045406180c2013c01b8747027e3e12030c08700c200dc09f80510b5e013c774870701b21d1c23f8457011e3d8486881610b06050c0aa808b05361c2c3518c4918e101860278747011e097c028c0370146013c2ec85f70bf201440308c1f1d4200dc04380a300c21c1c734814709ce36120a3c0371cd2021c05180850f1e0aec22b847f1786194462486270d46081475890cc80c300dc3c7808721a21c1c188840503ae1d2444e85870982160a028c5f90bee176404380370146013c383813f00a2018460f9159119e442c40c801301062b8429a81471c92038c2cb8869026d051e0098ae1010a0dc45d581bf0c1a14f42698eb508ae11fc5e18c490d461d8c67482f3083d0186027874700a2021c01b80a321a21c1c09f8b1f0eee075c072908f0b06115c23f84c10e8230c435183831f2e01840f987510c5226e20a1cc5300e60c2c674405180a2050c01b813f0449014601b80870146013c86887070eee075c0a38037009e1c1c04390d101461ddc0eb813f02860f8c028847108fe17e40ee837f02ba022c38586a3041a30c41878243098a09ea0ebcc5300e60c2c3a141619a1a051c884808a8287) (q (ReplayFast.packedGroup 6 0x26ac459893713220d5c6d2834716960e1c0fd8254891f014c01f85811dad122601b80530e8e26c401f85811ac900fe01b803f0bb2014c3a380eb061600dc2ec80530e8e03ac1f5c7cd229a109c38b82cb091231c40528039093a126c56e902907d512264db88c9120e26ec4e19017014a127424a802b1f36181c3d682b921e10c2e1658c710752029401c914d093a126c18584279cba26b2185cadd20520c2c1f5cbcf07931d444d5430b95ba26dc4df89c3202e39040158f9b0c0e0ae46d8830b0d763ef21d4c3a913dd00fe029822f007d0e2624e849b179e122201fc053007e4034524403f879200dc2ec80530e8e03ac814875b0e261a1c16585a307c6109c01c803f139a272444489d5132a27442c68ba701fa03fc24e849b05d62ac41c48557139e141c67e8a7302d20c6a1c4ca65132a2224526897b1e1a36941c481ef03d2365c617403f884e168c01b85d90596014c343874701d61d6c81483e3007e22ac5058a37134e404424e849b06ba3c3201fc0390b4600dc2ec82cb00a61a1c3a380eb0eb640a41f18713007e281c4498a03133639041ae83ef11ae0d1c1a490230476190412f83531302155c50285070d460faa1a9c9dd06ba224c1cf8b65065a353c64580ab093219ec502403f8072168c01b85d90596014c343874701d61d6c81483e315ba10b41a9849d09362f3c01f84898b1a29344bb839f167e0cb46a78d7902010d4e2ec8e410b1a2b7401c87130e8e0b2c4d1835d07de0d1c07e80ff089e26242ab8a2b0a0e33f435182df06a61514232c5250e41113e01c839f1d6e345c00f8b691ab910b601c8a21133e127424d8bce884f168c01b85d90596014c343874701d61d6c81483e3228a162c8a38a071126236450189c906ba0fbc46b83471c8208ec1f389810aae28143218edb07d718946088d3705723aaa1f3c3ef06ba353c75b8d5d0df6190a1f1c8c9137626cc4c9858b0b1a127407f83db90ba29921e4c0530e8e00dc07582cb0bb227bc4fb83a9936204b64e38913111e26647f0835d068e0d2411d80fd01fe0bac2c5405380a600dc09680eb04ca3d52096c12d1412014c4638265059104b601b80530596176409686e10e1e1e3c18880a30e9214f463483a914463a2c30343a9881e16346f0858b0e9a0a0651d8a2913561274303860d174e03fc2e581ee825b00dc02982cb0bb20794140812d070328f41bec74d148904b6207812d11d6288c51a8e8b0aee16342c58609022212740c68ec4825b0df432b812c86fb16342c5902906c72b743a6830f94760d8c4d5428180a609947ba80530bb20b2c0f286e514921634814858b1bc22b741408a23146a28b44d28ac519fa0c6c147c5cb176e15da140c05304ca1b94524828e84cb1e2c57e41e5881e00dc4f989f913f627dc52980610dca319a030c6f513ea1a945ce8b6d0e462a3481882a9049a209c181405380c200dc0518053050203ac132914d006e27bc4d989c9140e36dc4c0899b073e0fbc59f8f9f128e07940268b4d1c8a0c3c8764265850209947af430b8b9239047cd87c707662d2a132c28100c20b2c2ec8db704ca229c49589d3146a26f44c589a50b1a0fbc07e900684cb00dc2ec8061050203ac3c38db704ca014c255871720520a3418b83431be60c2a1a1c75513590c2e2c5849b093a378456e82cb061625e45e78976861739043aa830b13710c5e3aa89b6850301846b08f5500c235840c0803700c2358402984ab01461c5c2ec8281068631a41658add0b1616346f09029062e419c3a68a2313a628b47458e410ca2428c72690dc862f0b2c52089d9147628a45198e410ca21abc4d58651093a03f407f8a6505d62a4c3588316868717e42fb90b11546140c7ee4281806e176403087171ac231a402984ab0596162c2c68de12052077c14085c90056181c30482b90a3215440c68a7c850301846b080370bb231a456e858b1bc240a40ef858d059629044c889d91476390424e849b135603f407f8ab105010c2e32886af0a72017c549884114ca154483c41db944219744f04181918e2822029c05300c236dc80f405383023d7c0c0806101461c3c2fb8787186e0c3c6f9805283af1d544d8418180c2358480f40a58b164532029c03703ae0c2c1be80530eaa0292029c053006e166c2fc85f71d7a076c0bd818100de39f42d98ecd19810c2e4e089b9135e24145cd41d7938e26c44fa897f11e2258a04ccdb1182901860308099006e28fc075874d0616291a030c09903ae01845048343118d097e720854d0a8e118c249825e80c3075c04c82cb0bb201843268381146e0e3c32f8971043a28dc455892f134e16342c58ba701fe03f44a982eb06f201340f082d88703193432b866f0ce227944b6821d1c4e0de40268ce080c302640eb861f064a00dc16585d900c227e4475892b1446274c51a858d0b162d0c720849d09360d444d2406183ae187c04c8325006e0b2c2ec806113f624bc4778a2513aa28dc562858d0b162d0c720849b134e0d465d380ff01fa29943ea8823019e15e415c846c80c30d442ec902915ba075c04c82cb00c20dac3aa89930eee35ec1bfc74d13550dae2c5858d15ba0d8c2558325144227447138e4106a6151437b8e290e4e25b4179821d0cf60de43e443538b1a03f407f8ba71bc2162c53287cb0faa20bc06784a116f215e2030cde10b16) (ReplayFast.packedGroup 6 0x29c394845712b614f449443d1836e03d407d860d127e14f465281f3004a256c1bc804d165a0b621c4cde1124e26ec51589a319fa0d741f78d6f186a0d244a7822b01fe03f413e858b0542151424885251c521c9c4f2896d05e601341bc827a85432b742428a64842b378456e8a21123e26dc216858b0b1e2b1439b409b95ba051c10a82a10712026c47f890316aa241a1c4c5e10bc6103c5268de115ba020453287c50712261c18a8976871329946a58b4d1c963e744d08d5d047630d2150cde1081e40a42c5838907c508562078a4d1bc22b7448f89b7143e26144cf842d1a960fbc32185d70e3644120a3c40f149a249c51089bb134626241f78c3509fe352c150827d089e162a0a1c00f1eea00dc030800f01d629246f0840f0596168c15f8ac5028624ac51189bd145a33f460e8147042a178c5328add081e243c4d2831587de123a10ac3251256378456e82cb1c8212d44d2414794922b146f08add0596135c0a3414380c200dc00780eb1492168c20782bf158a378456e82cb179a1bd45468de90286085419283150bc602043fc88030eaa26e439c86a51e0a3144137823e862b1bd46f48bcd09362b7418a858c842b292437a8de914fe2b146f08add0596051c2f18a650eaa26e47258978828700dc075842d136d003e2078061059600fc2d18747001e289c51f84c5131e0854521893311e622bc5248a310286178c2f084ca82870e142c58a491b4a050a1c7c3d1071e195c32f847d12e10f4651b866f0ce2279423e896c801f003c01f840f042b08543ba8d7a879f178c3d68a65105235b42ba85ff055a34f2191c549212108566bd840901262abc36e83d10ece0f3c888907d180a18f404581eb21020844191400f80c210243a3840f006e0b2c2d18a4915ba378410a86f305d23abc00781e5158a0bc426bc92b144628f4516898b0bc6132e7258a6485e3103c5268add1bc207943228b150c862b140ef85e3099624bc17844cb8bc6103c5268de115ba37a40408a650ff2132c4d08e4b12ed132e6f485891bc22b7459d8c91098e090c4c344c7973a392c7ce820883cb249c51a8a2b0d5e079210acde115ba1d1c2048385081e1d6c165803f006e168c55786dd073a35f41e683d1079e16bc88884f9149a30140a08c790116078400781e5158a077c2f18a6510ba0854178c9a7145e26346d28f3c842b0b2c5e68a8d0b120bac1158ea705e20bcc47441e5946a288451589890bc6178429c8da51529003e165800f09560852030c037059627f44f989f703ca271c2c086e10dca27e4529806113f5079601f81e509331e1c62641e5806e126401f80e913e607942f089fd098e132c01b89b11c7224544bf81f313320e7c44a44cb806e27ec4fe8a53136227dc46a8913111e27e437a89990993422c5e744c7806e27f45298499136200fc074840f13e607942f08913059623542f187cb0f6627dc447809313ea26646b88fe106ba235c6b78bcf1eae011c2228b590952276c02685ab098321e47614499859600dc4fb89fd007e1d1c204849914a6130411444c5879a1b72260c0370e8e27e4204849913f61bd458b89db0c8a00dc7b6847d8cf611f2114c9f713f227ec37a89fd14a6103c4f988d5122627d40278b9d0d4a199c0ff90391891079601b89fd059608a44e385810dc20792114c229006e27dc4fe82cb081e0ea2114c03713ee27f401f84090932294c4fd874713f21bd43218409093208a44fd44bb8936127445444998e1e1e1c3c2448f99fa121673c848484fb17842f1835d15ba378473c90cf0f8229943e387e9029609f41a382a51ade12245a542a587421064152838a89131f043ec805d0b8e15dc6b580cf03c62d32242d0cf17422a4c1d0841884fb26fc4dc866319fa2a4c7ce86b70c4900fe2fc85f7007e004c8ac801122163a8401b85d9183e09f440c88bb1cd20a0604280371fa6004c00880411092207c018803b05020c4400e80a3168615d443584571a3a134a188c657177615d45bc82b90aee16342c58ba71af2182407f849d02de07bc080823900110a06042801300220104424881f006200ec2bb802b0b1a2d0c2c58d791c82181c7cd845716f20ae4435849d0a7a134c32680a3003a0404004846d047234ba13ec03f0bee17e40428c1f22161d6c01b85f70bf23f4c750801322b20044424881f006217647348281003a36dc6c283571b4a16342c580fd01fe127424d827d01061b945e1865119fa3cf469c427d806e3f4c7348db71b0a0d5c78680ff1b4a1d6c2d18bcf07ea1ba413e8f3d17850a0601b85f70bf23f4c750801322b20044424881f006217642c6858b0502020c37288a1178636146d28100850345642fc85f70022004c32b80371fa6212440f8ea10bb2163407e858b093a126c07f8a97151a22640188e41179e2f740808bc30d9e35ec3b88d7d0ef631ca080c0fd093a126c07f8a970cae33f418d86fd0c89014e01a8100807f014c3a3803f0b02453424480530e8e00dc075803f0b02103c38982cb0bb2123c242878f0622028c3a4853d0b1616346f086070b920a02242c40f05960a3c2e48751119226ec4c985770b1616345d38609093a03fc762428f948a24dc51d88b311ee270c4d58657090a12ac2c5858d158a126c55880fd01fe0a0417587c70a961264192828f096b162c24d8657158a163418d83508933)))) (q (q (ReplayFast.packedGroup 6 0x1f0424487e9169602be05782a484ab00dc01f800f03b21f3414280e918e20c543898c7d04aa3fdc16586571bc2387c2e4802b0aee1d4422b80bb158a241c4c9863b220618d40da80730d4602043b2881d073a0e9c1a78357067a25e21d3c765073a264c165830b135a0ff42028aad1f3e25044ae81cf061a302a185c1f3081e454c10e848684ab1c4c30f82cb148a24dc45988f71452270c4d58657036a0c2c4ec828f080a178453283a7070e09548458b15079d0e1e1af835706c225d44c883e912ad09562f089ab11ee22cc49b82cb07ce162407b8649170e255c1158975060e0fa4039899104aa05a41c343e78b1e19041a543a783e618ec31b84570d4615d42ff8a851a790e1e1c383a7068e08ec6ae430b948a270c4d58657145223dc45989370596103c6b7835d07de0c2c7cb8e6512ae0d2473c823b07d216241f38990862b003c0ec8f5e850b00fc0ec8037001e0b2c2d18285062a1c5c06c8f5f0d0e0fac6388485096b12d43288f92896b387c7c984b509971d444d644b5805611a423385c90aee37842f185e115ba1d447268907132643643d6835d018620e4153c2a72259121649b88b311ee28a44e18a33135627642f085e30ca23a5c2644315850a00fc0ec80e9006e003c16585a314922b746388f5f0d0e223443882bb1c3e17247f98e771f2617246f090a3158a0c547fb844fa14615ec89382af0ea2133218ac3a51c9a3e6c4838a94857729246f08c7115ba291449b8a29138628cc5ed89ab183a33f40da8ac50f5a299441c82bb051e0a9c2c7848b0936134c267859d009a25d41af865485772b741ae8314850b076401b800f0f990766007803f0e8e0a1415d80a303b210b604985af0b56055c615910683b31d1c0ec819b0ca2418a0ecc747007e036438b82cb006e066c8578ac503b224ac5118fbf1d16290451689d308ce11a47cd8e4d0f5a43e442081bd2171076601f80d903b21d344ec41d98e8e066c3a68ac5215e2b74204803f0e1e023c0d38717155e1d1c1658937145226ac51981b50f5a29943e3884107c626441fd8d3d0b563f3c0ec897487f728cc357893715ba15d42bb846701763a742a8860f036206f40df8b4b12ae3f3c4ba837919290f8e3578539181d0dfe56e8e7716960acc157862486fb1d3451e42bb801e1d1c15d819b0cae0e021b1ca210cae289215dc037007e003c3a382850576187c165819b06fe077c1b18a3d13a61d1c52080371d1600fc5628747059626940da86dd073a36241e0876509f2262c35d8da521f10d8e0cd837d158a1bd458b8bcd21160d8a1bfc00f006e1d1c142819b1bc22b7401f84090576187c165840f0f361e14379908b03be0dfc4958a3d134a2b1458a864507a3190c1e3c3cf09750dfe0cd908b162a2b14321837d06c7378456e8de9079e0d8c2c642bb870a0b2c3538a4915ba066c0ef82bb081e0dfc4958fbf1d16290451e8a2d08d21d9431291271cee1cea1bfc37d15ba1bd4546874d03ca28ca15dc4090f361e1437982e9072a0e7415d82bf9f46276215dc2cb05760dfc3218645158a378456e835d036a324455a8c790102299425d87f90e9a29142638a3285773a2c5208a3d1d2a28b2142c00f0e8e09e601b8c68836b178c74d406186ba2952007c03f0932003c13c80e900c21b940a18f0f1359018613c803f0932003c03089d5137e16047994061806e018413c80eb007e12645248de101d2003c1658093050a16044e889ad139a273c60e8ac5138a04bc0da42a78bc6162407e864907a22a5a0dac99512162b744bd8a4d1c9629940da8b5e850b0a1415388a113a50a9e01b80eb1bc22b741658317051a2b1437a8b17179a2a346f4908b03ca0f3c15d4285806e03ac6f08add059600fc81d8285125626f45168a351316392c5628a65134a03fc1fd9120850b24041a14279807e126400780610596168c3a384c5048a27444e6890b119a22244eb89d513a60a1432b86f5162e187c5628bcd211609e41e7858c850b29240804245878e1b72080cadd1bc2029c56281df048a24ac516898b09ae36942c6858b02022692122cde115ba1bd458b8a8d211637a40f283cf0b1a3ecc4d083451e1907966f48b9d0d4a1abc0f18723049a0aa41818a83101e3694099c7f50411029e6f08add124e28d4515898903ca0572007c03f001e03a4053814302663dd20a1c08f01261c4c3678c7d1fea3a8c2b64133806e003c07580a7026600fc074840f057e050c3aa828503e6091410e9056850b024c01f8b030c75050e01b806101d6378456e86570c3e0b2c4838285137a12ac37a8ac521160f3c153858c826700dc075803f01d226dc0998e39122a34b44c24133944200dc0758a250cae26dc48f889b144610b45e640a780c200dc00780eb0596168c5248add1bc20854053892f146e26fc4d3835d186a09f425d858a814f00dc00780eb1492029c04f809d1bd2240c483872906ba0fbc76d40a78b460b2c01b8061001e00fc07480eb1492050c10a875b0d0e026c1c48de115ba024c05385e30bc202043e2827d134230744cb812f806e16ac43c83e509e613ac2548cdd0982133c2ce812f02660cf213ec5e107de2f3c002827c87a311847b140a78b460b2c01b806101d600fc10a86871bc22b74074875b0b1a162c72083e30916126c24e8bcf13423e3467e83d114ca2e8454986b70c46) (q (ReplayFast.packedGroup 6 0x1bd46f48ac521162a3458b8add036a08f45588a650b1a1fd41e786a5173a392c137404f8e2e223c48988d513e627dc4d889c71332294c37a84c900fe1784096402f8e2e00dc007803f005e224c48b88d913de280c4cd89c9174a281c1ae8657066625945e68a8d045608f401c807b0a2e013c4c083cd010e087459b833b01760de44a381bf022a03cc5328d3d0aed021e32b8bcd0e2e281479086a5173a3b2c230826f093e20c43fc404f93921c5c5d28a070cae280c01b89ef00723244199896506ba236448b8893001e00fc2d18d4902c235740278a0480f73a44750404f806e27bc1ae88d9122e224c0c483f7169e3a8489082f301e6065c4a3825f13ba19ec1498aaf042213b201cc2ff0d561c8a017c717005e0f3401c8a490cae19c41b189d1134625b410e8b37067602ec1bc8569129d00e60178717006e00e430f8af5009e00d40ef807b13a2242c76089950dea2c548458a8d158a08f41e7836a80f70f34528803715ea013c0ef861f064a0e143ad80a70dea2c548458ac51bd2021c1148e79028601ec7cc82550149050e73c8de9079e050c0db815c8287365c20e82ff1fcd029e1e68a51006e2bd402781df064a0e143ad800f007e249c4d180a7036a145c0a1815f1cf2029435486ab106a2e8420c415f879a0fb41068ae902d206f473b815f206e08747924143836a249c1e68325070a1d6c37c8a650f96205c3d9809907da39e40a18d291b8a0efc15982fb1a2201220a1c96d043a0cec5568379129d0266574815704c1013e1e689f313ee271c4cc8a8d1eda08740a14039805e0c9438b8037009e077c01a8add007227444ca89cf0dea2a3411e81e4807300dc1928717009e0f3404c851700720d7452790d71106268201ccadd0e2e077c1928039162e1bd4546808721ae26845408fd1222a1c8c78282ff1565021e37a8de9151a422c5e681b51676324411e84bb14ca021c1e7403995ba168c0ef83cd0eb6249c4d18a2b036a2e7401c81f307da0fd459b8ae914ca02ec0be815f0aee3c9469e820312d9026656e85a303be1d6c007803f014e3a4437a8bcd151a2b147348bc31bd212ec1ae8ab5192208f401c8d81010f1fd4263402f807e00bc30f808715ba00d40ef809913a2242c4ca8657162e1bd48458a8d158a08f41e84099807e00bc00780990cae19bc33889e512da0404053ce9101090266526803f005e021c0ef803515ba187c1c2800f014e145c04c8de9045a090c4c48977162e2f348458a8d047a0f1a121ce791bd2145c56e82431346422c17880a50d521aac5d08fc31646356a178ce790a2e2b7403d85e3036e16346cb841d01f60bfc5578fa503c213b2121ce791bd22b740da8323014a3adc3548ba100be1c9c20e8b231052180c2ba8b791ad908b66f48add045206d410685cb1b4a15dc4c480c321162a5c54642299bd2268c58b908b151a0b5c1e7858d032a08b2106cde915ba06d41fa815d94ca02943548d0e814b37a456e87230e4239ec5d04099807e003c017861f010e00d40ef80a70a2e2b7438b86f50df2229449389a309fe36945328689013225b4052810113c902966d284ff15ba2b640528ba12242151c2c48de6813303bc04c41018cf62abc2d78c3302ae2b7a052c4ab15b20bfc20a8d3d0149029e56e8e911cd2004c0088015010a36144248b170dea2f348458a8d158a08f412140878e2e00dc4fb899914a62cec043847d12c500be01b87170b462924114802f13a204041a98994805f00dc52680350b46077c57a875b001e00fc017851702ba029c6f4820d145626844c38b17179a422c54683f504872ac4121420d8e2e1a94765872305f20bc410640a785b61bd4053415da19e00e4515859f134100e68678e79070a2e7435780391a6e01ec2f1815d1fcd00be7488e69178602146c281b50a721bd46d2802e84531c5c52489f7138e266411483538dea3cea183c7c7151603f443a42a187de321c58e82a080732e7469b86630d4a395435790cf1cf200bc54986f9163a2992017c6a51bda00bc3914035807200d42c788d8859b380c4d042558d521aac41a41d988163d648ab4143966e0cec05d83790ad22512073c1431486039c5174143997e37dc4b940d981b2290c517866913d103660ec866513d5029652588d10c1e424c2a68db11b4a25f2007c00f141a0364052800f2299036601f80a5093203640078713006e03a40a18a4913de280c50589b30b0227244cd8a05140e0d741f78349068e0954142822b1f3e259418382cc862b0f9443c84c1124a133a183c77918990b3638985ab060e13ac7c842859dd2022a12ac3ef1f3e25941ae88d9122e224c165808f012636447f48c070d4605a46088625168a11a469b8353095e1efa122c9b7133e0fbc4e641d98cc6456a06cc0a5001e0b32052c0a50e8e003c0c040a5807e13141228a4d014a003c24c80d914061d1c16585a31126245c46c8a0913022724505899b174a195c3218f7d1a920584502847d13ba153412f854909260ab470d8d690645058632b86a51d9637b489d81610bfe356a06cc00f140d029601b89ef001f00dc00780a501d61d1c7aa40a5806e003c01f85a303b203a414287cd04aa036463880a5204a1d4401584570e9a36b44de40a5859624dc45988f71452270c4d589d906ba0fbc6b78c35069206d473c823b01fa0bac05285e10f8e) (ReplayFast.packedGroup 6 0x4102017c023007e055c3c0802f09e22a3c350402f82ae102c20183ed006e00bc0078023206620647348011002a004c8858085207a22ec140881f006221240a185e103b215dc32b814d0dfa08320a1c40b103200dc8198403207a00ac22b835d07da39e42bb8011002600544248031103e1c5c0518eff028636b461f4157804629c4017803f155e008c7dd8037001e3f4c40c8e69002a004c88580850952207c01888bb10920a042f185e102ba1bcc383888d003a195c2ba84570aee422c64880bb02ae187c0af808302c2434c6c286d119ae0f0419e86350d0a0ddc133415f8cae324484585770aea057c0618bed2109057e32b908b1b7e17842f19091029a0fd41e74157806e3f4c32b85751b7e15dc40c8c3f0be2055c74a83b50149057662a82911c65055e01b8fd30cae20641c28c3f0be222b489384c30ec900be01f8023217e38cc3bc8bd680470574011802f1ebd01ee7d481eb0491008e0178181006e00fc017802318d2100c557800f00f6057c0cd837d01461e3c3c2870d1606055c39f863482af100c3c787850de600dc0e083c114da0e540ab90a51de107062e48b050056419c0968d930e9a2694516898b036a194432284611ab62a5a0cdc403001e00fc512878f0f0a1c34748910a82bf00dc0178023007e31a403d8403155e103c00781df02be066c1e08a6d072a055c7788217043e0a720cdc5c90e9a2c142bb819b1e3600d40968d93134a0334062865706220d5c0da912d0b12190c32486fd0476359c35d83b70ec9057e2e487170d4e3c8c2bb874d20ce1d9409689a5145a05d40da8fd10af611a415790f880f7100c007803f11ee28a45208a3b00f629143c787850e1a057a03dc65700f5069e3df8b4b0f4a0c1c07e8e1282c336946ad81c10ae9008e011815d805e3d52011c02f00463d7a094c7511325008e0178181005e069c01781290702028c13c82bf00460e0401a815d03be172401581b50aee115c05d8d930e9a28d409681610cbe25bc77f898b043a18e436d82ee82c30d742bb80bb15ba39444c580a706ba187c53287cb0f5a208c42c8703211632443d280fd17da0d2c236823509f225bc10e82ee82bb00fc5208a3b02c2075c32f865d12ea05744f64211847a0d1a106c35d1cf206d40968add14ca1f545de8aad000a001c0678eb71acd075e51481b5025a24dc01a8add007e1c04532873f0c6a115c2ba8d3d054641f2011c2bf0046069e2b389aa8047066c2d18035034e008c3288f8680470d7456e8ac503be172401585770e9a24ac5168e5119fa3934233802303ae079673c814283af0d742e48e4d19fa24ac2bb81b507ea360487c883701860a9a0d3c03515ba066c01f893714522904519812d036a19443808a650f8e0f8c4c88161012220ec5198651148224dc0d383fb1a7a16bc2d582a302e3055c3984161801e00fc0afce9110310576557873f1865050e67e8e4d0f561f641a48aad01fa033a094c02f028604a47af41438cae066a094c02f030200dc01787170f3631a40cd803515ba04a44958a231d1629044e989a5121e04b47cd814307da39e449a814d0dfa43e422e8bbc829b422c5de4143801e00fc3c28ab70e2904a60ef807b8e9a01ec4d5402f807e24040174101956e1e12043c1711231013e02682bc805f00dc01780eb009e3584521404f806e00bc07589a913ae003c01f906f009e0d3c52c835b06b2263c4aa8973079a3dcc06a833b041e13b2027c03f001e00bc01b80eb20de26a451f8517006e03ac506804f131e0f3438b8a3913ae289c0da80870cb629244b9821d166e0cec05d83790251026610e83790675021e4c789d7006e27f45138933115e021c518809907da1bd48458f0c810f1bd447986a50c4a07cc59b80bb0aee172c052404f8e2e00dc0758a39007e013c32d86591492021c4b9404f941a00dc4fe8a271b4a28e40758385007e168c0da804f167625cc10d8087820227aa027c717126622bc5188f4715861abc07e80c50f560534058402f8eb600dc017804f13f2229c475892b144628244e989a5147a243c51a8db7131636940968d61137a1ba461a890d145a08f475f404f805e013c5058d610591013e0178143010e013c18b828d02ba2b7401a81b5061236dc3aa890712f21ba41a18d491e7a26e20a1c02f028635844d34143805e050c0aeca4d06ba36dc4ea4143801e00bc0a1804f03be00d40ae8d61007e0e3c524415d825a06d456e870102ba27544858db70dd229944bd83e3139d057609681b515ba00dc0ae864521162ad46b083850b4624bc4b88a6515622a5c3f2834901520fb40af898d079a3abc5748c992235057e6d290aa82bb3584497815d131a0f34497815d131a04b40da8add07ce1a3434580f712a6057c11a8641156225c4226837908c20cec10e8a2e82bf03f407b87c70fa62b74324849b092a16241758e4103d2033c78a835082bb04b40da8add1b4a0f9c346815d04760d14588415d95ba19242c482f48287358451b404f806e27ec6b081d6805f00dc01789f9114e23ac4958a231412274c4d2890f146a195c0da812d009e26f41f784c91ade0d1c5e78c871cf20a840028488825b127459a404f870a28d44e98a230eb6168c02780a7847a0fd41a3404f836a24ac47583da805f00dc01782c9009e029c32b828c814f00d418b828d00f6021e3aa899280f7))) (q (ReplayFast.packedGroup 6 0x3c51d89ab141e1c3c52288f7006e27fc37982cb0bfa3d3432b8b170c86127405786a7009e28cc39e85ed0e46103c35782a90a9e0c0c40a8840815f003c2f78aaf172a022c83d84730c59026e610800e80ff01fc51f800f0f123eaa03fc00f0f123d7c3ba807e809f2b7449b8a41147627645228a330bda138c7658ac506ba1abc187804e80ff003c3c48181013601fc05785668137102400785ef0f122abc3c6809b05ca0e5409290a7058e382c3764125801e17bc3fd80eb20f5026e204800f0bde1e2455787910126026c075907b0116444410b8bae81d70b0c09240af80fe00dc007878d0f221e2463485ef155e1a9c524803515ba3e1c20482cb0c4a428c0f9809b04560b941ca839d0eca1d342e9892b147a243c51a8c3b06962b1418d409b8812003c2f7808f01263d6c045907b024a0a2478c407f806e003c2fe878d0f221e2463485ef126e22cc52089ab147627645228f4b1e9a195c58b86f50c861274187807f0cf610b203fca3b148229141ae865711ee24dc51985ed0d5e013e2a78e25107500fe1ab8c651b4a33f409681b5152900be0e48886801f00dc017800f01d5008e72b8574801f008c01f8c5f009e00bc8a6800f004600bc027809b00fe02bc5ea8037004600bc027807f013602bc01f800f0f9a31c470f87510b92049c074840f006e2324483899317ba26fc0c4857508ae2e6405d812f0de6322431a8c7d19b23e7c0a881c712ba06bc58080ed224225e2097c5c90cae15d422b88c9110a187c648908b02c225e431d821d213102be01f800f01d200dc3e68c71081e187c4d5881910a6049c1c380af0de631f409740af945229140968657135622cc49b908b015e3c32097cc71145229140968657135622cc49b840f0dfa0f9c14780ed01ee16244ab864903922ac40d784451f0102be5228657211628a409689ab138623dc459893707f22fb41e7828e8137008c03f804f005e453401b8c71007e03a42d187cd01361d4463889b7202e26b44c9835d0056115c31a8dad0c761a8c4df86570615026e51489d9138626ac1c380ae80ff00dc027802f00461a1c00785a300fe026c2038f4310a5026e017804f229a00dc027803f0046168c0078687005e01fc0938c710136103c76b812f0ea200dc017804f149231c401f80e900461a1c2d18a451356050c438888d0575050e37e8f3a825f270c80b812f0aed049e3c78126825f26e43288ff3137e05d4227409b806e1f3203fd14d18e21f3404d84270f9a01fc057835d079102be56e83c9006a04b40da83ef186a433c73c8349047a08ec53280fd0fca02bc6b3409b933e287c328812e80ff26dc44288c9120e270c80b899317ba26e40c486510aee15d42348e4d025a026c03f83f514ca1f1c549837f1c823a5425a409ba24e3bfa03fc9b7110a241c4e19017132626e41ae81e50aed013e01f802318be013c01789b3004600fc4cd807f0dca27240748557122a26040f98e3c80ff013c502803f004600bc501800f1d42266c01b822f1416281c07489b3031227bc46c8917112616044e4835d07de30d47048ee9095201fc4ee83150b5501fe33188fb08ce19047e483c2809f008c01f802f006e03a402786cf122a36a47188634809f008c2c08023007e08bc04d8a49001e00bc0a1803501d21bcc34385a300fe26544cf89031346269c4c98e69134204b432986450312265c11586430916051c1f88fd104720b3c119895b029a0d3c0278e16829b441435b8cfd211604b456e848f1cf22c8c7e190130ae615da0a3c03f00463ba44cf89a119fa06244d3890315ba00d453287cb0f8e20041bf814d06de051a0a6c03712b608fc18a81e10ac602220a3c30118a2107c35b81bd152501fe56e875b025e06d40a6807f121627544e889cf025a32448458645047a2ac467e8b7080ff1d6c56e812f029a06d41ae83ef186a433c73c81d9146e28ac67e814700fe08dc0cd815e828f28dc1c4814683372b7405284e10d6e347a0a6c1b5120e26ec4d6812d211607045de4143806e1bcc447891311aa26c44cc89f70c8612742648581138d04be0cd8a208137008c01f8581045e1d6c0178687006e003c2d185ab01d2136c27984a9028606245a481e1029a3fc4524803502be075c4ca899f134e264c4d08c1d132e04bc18a809b12ee0fc482e41d78b4600dc0178023007e08bc2c085ab09b6003c279814303122d240f080e9095205347f88a49006a057c1f288790336075c4ea89cf183a2714269812f062a010c5268d2712f5075e2d18037005e008c01f8581045e16ac07484f30952003c0a18189169207840a68ff11492136c01a815f03361d6c343835d03ae07641f790ce83b30d740968add03820d1c264823d0c8209f42c541d7845e29242d584f3095203a42c08037137e26e460e89af025e0c54482848683830fbc1fa83da83372734122821506ba08420afcadd124e28844e889bb146e268c8298a2b06ba39e467e82a102ae11842ba844d1646125c5d04157869203f43d381a70fd2052c152414d89b6223c48989f3138e27dc4d8899906ba0fbc1a38f57069208f407e83a905d6178457b844d08ae344c4fa831508b6276a0a1d0e71cd22f747e980110026442c0428083003a207c018884906ba195c73c8d6f186a0d2409681b5047a03f42648489054100be011800f048e008c007802f14e2) (q (ReplayFast.packedGroup 6 0x37c02680911d6a068c0d480b3007a0b6426a82190672114c0398511072e366c308402d805a0354086403d816611bc71b8073062600f2057ce37116e01ca032c11f06f6019419e40958b6e176c0574065801e01341bd80950242165c2cc80ed073a0f5c1e080eb01d20c643c78b330f7a2bac203806481d7003c33e80e981d2283c5148be3143903a64488ff2812b19ec6f8408f912216dc50e403d807a092413d403d8126023c186827b00ca10e2016c04d06f60cf404a827b086204d41868c1b165e2c041e0833f041e0c642108433007a233c086801901d214d4016403d9492041c0d5803d001e1e1476f86f3091632d4271409586f60cfc107837b067a0f4c1e0809507aa2cbc12482ed153a3d7a074c37b01d20cf41e983c1165e306c0268319061a10c40088a5f0e5615542cc84d3062a144c5f48f5e81d3041c0e48c94815f15d45ff860708ae0422051c33d1a0603941628072813709043ff88030f4202042f084970b1501fe3c98e7e80a3063c0c68348809f081c540403786f23da2007c00f0bde013c62f803700fe026c028407f806e003c3c48051948e01447ca406786b62552028c037009e1d1c0984037809e003c2f78c5f009e028c033800f0bde02bc01b81ad00fe03a438381271f8e0142074c00f0bde02bc03f81ad020241447fb407f948a214c0934037809e028c03380eb001e17bc03f80e9015e00dc7fb87070f0a04ac09284bf20da019420685af05ce0b847a881550e921a8c142856518e207c419881f30c4a3e4a092c6cd19621d0a075c00f0bde013c01b80af00fe03a403385fd0b46291449b88f71476270c50789d913563e5c1ae8ee9025612a45198d6f0f3e3994328895701fe08f45628c590bd23f6203fc0af001e17bc171807e80cf013c05181290ea2003c2f785a3006e1c5c09280e9015e019c0d68129136222144648907136626ec4c9865717ba062420381cd1f8e12fc37982a32116324409680eb069e421c189844081d703ac0d3412d8ba639dc7e48ff308ae129431a4129801e17bc0948125015e00dc4ff8a3b1386283c4ec89ab10a61e143798713190620640c481cd097e04b41a78fb6825b0a8c32b8c91211623dc459893701d6069c6a589911c6e10fc1898ab512e904a60578125081e003c2f780e9006e168c03341258e2e02bc00785ef00fe44bc58d40a3809e003c2f78c5f0145040600a8bf481d739ec07587208147003c3c487910f1a013c03f80a3137e1d4452240a3806e003c3c687910f1201fc2d185ef01d2019e2fe81010252132c3a8835d0bfa22144648907136626ec32b8ac500ce0d1c1a48f0d047a03fc24d85e90b15019e4dd902106ba195c4d98907110a232456285fd07ee0fd453287c70bd21ebc2c68b430b163d147bf8ba7009203f41a2848b0b320bac0928f931752257470683e908ae25e403383b10656352443d81fb0145049632b857b21460dfc74a81fd0ba62d2a080c9ab1476283c4ec89ff126e22cc47b89c30cae0fbc1ae8e791cca0d2411e823b01fe03f4175858b0bd22c74777908b02ae03ae28287b480ff00dc3a3904720a220647e98015002202140418e691092207c018801d0cae0d747508ac501d61acc35c80670ebe3e6407c83ed07ee01fc53286f310462c540a640f99e1a106438d908a81d7195c562835d001e17f473980eb07da0fdc03f87c70de620ec3908b151cf6153a075c931068e24d41a4823b01fe03f45328d6b01471744549407f801e17bc0ae404f809e28fc0578faa809f01fc3ad8f5f01d63a4c027800f0bde03e40af80a313a6100c08040a381f203ac0278e9302be28d450489a500fe0d740518a3d025a1aec092412d946a28f432b803713f228241ae840f0a2e058409786b90eba1d7c09685771f320fdc0a390f8825b39e41a3823d0259058651a8a3d06ba1d6c35381248147003c2f780a30aba1c343a087490582186c2d585af02f61cc20afc0150022004c44c40eb80fe03ac66a41519dde310c39040eb801e1e4403f804f01d603e451a890f006e27e4504800f0f1a28f432b879113a6145c3ad812f0d4e1aec35c875d0ebe15dc7cc8147025a26920a6d08b08d9051e05d89d3019235240b789511316376c433412f94122694092c03713f2195c49588eb114e145c0488e73025e174c2e88761188e13b4096812503c224d41f383f701fa0d141758648825f39cc49588a70eca0ed41d9812d1cf6117439484111e1904b649588eb114e2d2c87c80ff1c4903e63a6807e81d7003c03f804f0bde3a44894407f815e3d7c02780eb015e003c2f7807f01463a4c40c855d0e1a1d243a082c10b5605c42d7407f801e17bc03f840301f21e1455b881881d7003c3c687910f1201fe5228a4114761bd432b89d9141e190c47b88b3126e003c2fe85a31356191424d849d0e0212ec5de83f70bd1013e0278cd5009e3cac03f800f0bde10243c282e9072a0e74027803701d636241e085ab0a1210d462e85990e9a3d92075c07f001e17bc20487850e1e013c1be800f0bde10243c282e907360e540bf839d0e1e1bcc3ad803720ce1d344fc88a711d624ac4d289d31412243c09286a30d4e429c0758fc1042e1ab2092c657211632445c687210eca39ec2e98ac5177a0fdc0d3404f809e3d7c057c4fb001d013e03f800f0bde10243c2870f01363d2c523824b1482) (ReplayFast.packedGroup 6 0x3f478284bb0135018e160831e807700540098011035a01ec041906b06ce0c940d1801d0c3e055c424803b103e018c1ce8c3915120cb420c841b065609dc05d82f903fe06ec7248e0f022206cc750858f05d602120ddc1b1002a004c00880cb1186233c0d0867e835b004c0088015001e24746c281ad079a06a20d6c1a300f636140d6831f20d6020c0098011002a00740c080cb1186187c0ab800f0496212401d881f00c61dc475286a317d6442c0af8a99189e1bac5ce8d8f09f207cc42f88cb04e639241a78e69037e34dc1a3841b1e0a0e8c75541ad80f6004c00880150196230c007807100da08641ee90c702c6232c5f58e2d21d5068e00a80130022003c48e8d610351032e00980150022003c48e81a30b8222d42db910b0f12032c6c28bb10ea6057a065d06b00f6020c734835d001e24740d185c30b7e055c125801500260044424881f006239148908eb70f7e1fdc065832f0af2078c105833701fa3a82065c00f123a068c2e180150026004440f88490b7e055c03d808320d639a41ae8eb715261fbc89085c1116a16dc8858789019645046ac41a3802a004c00888bd002a004400981a310be003c3ab891c834700540d68d850346003c48e8013002215dc05d874f116a0f347b98e49174e3a820d6c07b0106068c0ab8013002a0044424881f010a356c722823d200e3a820d1c015002600440d188bc83531d5c42f41a3834641ac03d808306ba055c20c82f3083606442bb816f036202ec00980150022212401d881f0062233c031834706922c9405581111c92021409a823b06f2361475b832b1ad607cc291852704ee193432141a3a0d601ec041835d001e24742bb80bb002600540088171116a055c424881f006205d40d183470692065c0558085047a08ec6b585e51d41068e1ce815700f6020c1d682ab1b0a10747b98e49037e3a9488541579d42004c00a801102e222d4007891d07da01ec041906b1092207c01881a310be39a41fa83f70ea6057c0428ac1035200740c090bf0f12442c5ff8be304a6176c25d849b10d619140ae85b702ae230c01e8bc283531e1c38387851aa601920d1c07b04c505c6007824e80f705c48858013002a004401d8063001e2474734807b0c9a0604080831904f60dec0d6407b810a01ec0d1886b1cd2003c48e8171221606b4467800f123a05c488580150026004401d823106f604d42cb80bb19ea230a03dc1a310d6018c734800f123a05c4885906b002a004c00888490076207c0d48e49005a0dec6c2835700f602ec19781f31d4201941398bff17c62b04214843709362ac43ce878480f700540098011034621ac0168d85039e233c7348171221641ac424881f006206ec4318e8900f6230c33e8ea1007e050c00e41a99cd2003c48e81a9221506ee734800f123a05c4885867b00f606b672481a99d3e3a8203dc8cf1cd2003c48e81712216103c835801500260044424881f006201ec0e78e890632230c750801d0b6e176c18841a3801e24740b8819ba216094c7504181a0d6195c0424171801e247400a801300221d3c3a988b510b6057a0b5cac10cae125413841659d4a0b1c43f411d8abe3312020cb3b02bd00f66ea811d011a0224045847f008201bc03886e3007a18f433d8085219a088407ac8a115fe020c42f88d7117901060468089011611fc750801d22160104424803b103e15ac60984d30b2e193433d8e49010a003c866891d09ea2ffc5f18ac1093603c407a82d5151a057c367863d21ca366a0abd10b001e24740ab81618e9e20620abd119010a3a84007891d17c639a456080110026005440f884917fe126c55886450de606d42ed83850d0e00c40ab815d0dfa0404364878716721a620aec6070c123414532854b0fca20dc0b584df0b4d055e40f884909362ac432280310b7a16e46b0801d0dfa0c6a0aac06d0522301a0a6c6d316dd051e5a79093212a107a09dcab10c9104c6287861a825f0394740412d801e246a095c5db0253003c4ce4125939a267c4a58d6f136d048665b8a00823f1ad4657411d8db22fda086c5bd03750426223849e820f18943918f050552093475540eb9c462842074c891143a28a42db89fe816706ac032403d80e62b7c62b402d914200f405985970b3200b41bd80e9017632540d881c9001e3b5c08380eb221a0592083c9ff141e28742db8b2881d71d3c56d8cb281d300f42cb8599001e3b5c074808f13fd03a676b808f04d24082059c02d06f6037c0e78c9480f70dec026807b04f500f600788a1005a08c40d8804d06f604ec07180bb166200f476b80b3011e27bc4f8858917fd02ce0478609112227fa032c00f0bf500b658f800f00ca03b41bd804d005a3af40d881d5023a2cbc01eced701d63b5c01e8a0f015f1d3c500403d8b1e2f8c2458a1d112200ac631860e805b00b4032837b009a024408381c90e5602ec06f803d097a12a422981a903563c2430b9005015e3b5c536808f0f9902be1eb843904d63c9201ec1a9015e02ec076803d016611bc268855f0a2214248028ef7021100f60d480af035619ec33e80ed01d2323c01e84d110f24014084ced7011e03ae4f78be313e1023e0478576807b03a407683e5200a00f487b40e9841e0f5c792403d873a0f04074402d80ca0dec026802d012207246f88a5f007a006c3ef403d80ca0dec01681c90e56))))) (q (q (q (ReplayFast.packedGroup 6 0x75e13f81d6858311b469284a0857b356c15e8574857f15142ee8606857b369472942bb8772173c3b242b58b6e15d209cc5df0271050e2a286f702850ace66c863683af075c34f41a5834a005a155c69b0d3e14cc27a426787ae099c19d42a98e421ca415482d31505020e2ed8082825f2bfc0978ade854f1adc54042a58bba16e429f860685471bf47b542a18aba1e3c844422983b21e120e6c1cd04510a7e30386090a022d0214ec6fb0e3237ec6e0428f935e094c4d9428d8cfa30c2142c289050a088600782208513270c0078cb4850b216c3c4800f196a270c3b6839d176a2ec443f86a30d9e29cc0c289b9137e25e448388c9138229345248a81065a188c22b87590b0e26c2027c6b7009d0a06312862303fe071a13ccb7908d903e663c80f884d742bc7e1410780ba041a047c571011d0836331912683a7195c13541638b921d920a1c6631bd90376327814281130374044415382a602220acc1590111034e069808881af035c04440d581aa022205ac0b5011102a60548088803300640b14017802e058a0e8c36d1cbd064e3a98a3c827316dc7b841378b7e13f42ba403d826e1b3c5078a47007a255c0078a1d0d8e291451d865719b21a8c56089ab06c22e9c07b8bf10bb2179c2c789ed027227643c881930de61e141f68aac8327074c32b86a30e4214f430d413992ae03dc47b81691baa0d2c4ff8641014904de367800f04f6283c01e8957174e26aa01ec6cf141e1b1c5228a471476003c66c813704f604e401e840f03a2064c7ec41d1945224dc47b88b313fe03a4188419381c205ae2cb8192807b04e43678a47026e003c13d8a290d8e28745078a451476195c49b88f7116633640b486a30d0e27645ff8ac117c63f640da849b179e362c5148a1d17fe126c560893711ee27fc074803d014904e636789aa826f1b3c507800f143a28ec52386c719b21b443518137050204e42ca8599135627fc5228a0f147627b449b88b302d63f6422c85a50ae904e6076840f03a2291449b88f704f2057c4ba820d02720d3c4d580ff046a0ccc1a387571911083652286570f22083429e85590e5206a4179889c84f31e4413c42818d9e283c142859905010a1666c81d10d9e283c2c685d90f221862140cbf113d904de0e881690d4634844ec8a451356283c51d8657158227fc2fe810f126e23dc459835d04fa029437e87cb0f8e1ecc3f681c3026e0f9c56080fd0b1204ec0038649068a169420d841d055635aa09bc35d1476195c4ff810f141e24dc459858d16863f642c580ed0092166424584bb175225d40268e0d170a04da13ec5e71d3509ee50e8a290bb6283a0bdc18302f606ca13cc1d30a5509c678389f684cf110c133843c84df17245a3426b8cb619644b98f6913d509862ed826084d320ac250426785c23a3a131ca450e9e09860078a1884bf100c21e4255837a1832095c99f0256266a127c18505860ce41f0424799a229043a98a1c84871c44389801c846325844b28b4312d908b64788992817302e40444229880e10fa110cdd1137a1d5c50b421b8cee42c210ac75112b908463a78966841b07542cc861c83e30fc41f983a10aa507ae3bc8ae883cb003c67c41e19d4a0f7c56f887e83b317cc2fa801c83af2c3c299869a839f193c37d90cb0e41071e3d0845f1525070633e810083771a6c350850d09e9041e3278ac30d6e041a06dc0db011106ce14c8398835b3bd40718e3708f616120d4c407080a00420b0c1611425068e72a889e833727c43a789fe83031d5c4d841718b8228020b0c6631431022e5098a17173a2862044c089011502361ba8ce51c6e3fba045c08d011600720afc1d50b3208c20aec757001e28020abc9f50cc627ea080c293053d03d615a831c819707fc0018613065605d468540858eae020e00789ca80f719ec57c407188e215fa01dc5130afd00c62bf85830a26136200ec01101090056197832b02ea0acc1de401386561894313832f02ea0acc77d4011801e24740b080150026004400e886320d600c4866865f007636141b4820519460cac351839d0ed61e2c7348083046a39142088256807700c486688a1010600ec3518beb02be3e846db8100807700c48668011002a004c07a401d801e247401890cd20d6197c00a8013002200ec4618171116a01ec734835f046a007488585b70aee02ec03888a1079a2cdc04181f304ae0c045f3810080e3004c00a80110076230c007891d0062007488585b70aea115c0b888b50ea6057c36780410c7a13d4038822080831b3c6d3401d80f639a40098015002205c445a8031219a1e246a990bf0082007203dc00f123a00540088013035100f637e815c807700ec01890cd002a004c008807b010639a446b885f007a34640af8b3b1ac2040201ec0150022004c01e886b001e24743c4819a80f7005400880130062433483586e10b020074832815e806302147508e69019641ac0ab807b0106391411d823d22420054009801100622f0c007891d1092207c27f80fd05d62ffc3a78753221622d40af87891a31032e00980150022032c46180311786361410e8e69119602147508e4901ee2fc4567886a806300c401dc171103100c68358013002a00440ab800f123a01ec041824b1092207c01881a3003a06040d6836700761dc475286a322163a842ed8be317fe39a47228e7309fe) (q (ReplayFast.packedGroup 6 0x9c650d88970de61c4c3888271003a195c32181890e421c8c28c8342887f1d6c668878d0e0e0fc221eca1b224627c20b8c17113dd05ce1da817288730dbc1808761083110de0e1841e85a70d741968eb7224231bc10880ab1b5505e6079830a828f181420f8179028d0a9602e82a51a821ad42a585b90e52181c30782d30bbe06fc18184358102204a218c6511a8634dc312442f81560d220b6c0ad02da0522216c159072d10a62348dd6884f153c02f884084c30984512440d8c8a2e3449c43fb8686107a1c7c0c5019a0e3a017c407005d0fe65c48719168903ee6248fd1057211ac07d8820844f0ddc11343f383aa0cc201dc185058e00ea1b4c3691c010fc612383d507d7444c11443e996ce260a1eac75b048e32d42058409003a1c4428b874f133a100c4e583ed112e1d343bc8a1b142a28041ae8f9f12ce0fa450983eb04c60f540cd8349068e0c5c49a8e7901fa03fc11d823d09360dac1b1858a87d71b1c33c86990a521d021eac74f0e9a225c1f68cb50806272c4ce840b0812007428b8a1b142a28041f48a131f3e259c1ae8349068e24d409080ff047608f41ea82e513061fd41d8820b06550fa61ae865106920d1c18b80fd01fe08f484582e5058a1fd442c87030d662a0449a8931050224e21f3c52d072e32d21f2c78b1761023666b848101190f8e6a1808687c3097c42686c4864706f40db832287bf02242c143dd997629ca130c26114150f6e0718f7287ab038c6ed43d38102204c18243d18fae08421e7cd9b0c790f26127863c878f19dc6ba404188fe01ec02043c3836e0d0a1dfc79715d903ee16a80fb05d10ef64c18eaf13690ea651f898b06ae26921d3c6fd20e102be11580af223e02a21d1ca27141a176c0078a1a874332441758642873728541cccb4313bd04960928a02871f0ba40e44387870e277a1c4c4671552188c1588374870f3f9450942c385aa072215ec63f1272189a01dc03b00e5015602a82c2806b00d402a82bc8703015467f42a980aa0aa214ec055006a0a7214fc03500aa0a7a151c03500aa0a8a140c055006a0a02083c055020d07c601a81f0823f015408f437f806a01547e241c780aa00d40e340cb80aa032a100c055006a0802009c05500250df602a80351e01051e01a81468277015409d437b806a0154729409b806a015404d401580aa00521bac0551d550db602a84ba834f00d402a81a686d700d402a8d6686c700d402a85e88047015401a8022810f00d404342df80aa00d416f403f806a015401f40a5806a0292191c03500aa0c8a1adc0551e19014e02a805286a700d402a909084d701541354009806a00221a8c05515050d0e01a805517410cde02a80350eb10cc601a80551b810c7e02a8844863b015401a913a82cf01540b3431b80aa00d45e74317806a01545de4315806a015432a431380aa00d4496431180aa20d2187c03500aa10ba012c03500aa0092186c03500aa0cda050c03501410c2e02a80351c49025e02a809685d701541754309806a01546ae41ef806a07ba183c03500aa35aa17dc0351b610bd601a80551a010bc601a87a085db00d43d242e9806a2a2a172c03500aa299216ec03500aa1f2a16ac055006a1f1a162c03500aa1eb2144c03500aa1f02040c03500aa0202133c0550f55097e02a87c280bf015402f421180aa1efa0eac0551525072602a8b4a835b015416a40eb806a015464440d580aa2ac2057c055152d020e4e68083139100b635085310375006645081ad001e00b41bb81d5015e087c00bc78f001e0ddc1e08adb0806084464981c90032005c06a833c815f003c074825f015e0ba41e08403072a03d421c81b10c1203aa07ac2dd01e902be007827b015e003c07482670aee02ec886828884cf27c42ed89f284bf0e1410fc2e505d10756007837703aa1e4417382118782097a0e9c1d306be087c09481d306be08444cf8ef513320ddc2db857704ce26ac05d8b2e84cf2dcc246421f83a60d7c1eb89ab005a0f043a890868423074c1af85990422086e4d58215801e1d3c4ce421183aa00b41bb87971cc2099a0e9c02d06ee08540e9896b042225d419d8c1703e61b8489a8971173a25ba108c02d001e08420e9c02d042a06b44b1837706760cf410b821f0176037c06a8e43043625c4162908712da074c176800f0c5e259c2468aff12e90bb62398635220e33644b78a7b17990b161c2800f12ce0b143a9896e858b1b442748d9a842b00b41eb8975078208520d6c5970359002e2ca878902ca3a94821857f1976002c1f040e18b260b142c1861d00e603845c942e993861d3c4da42e7850a0b9665a875714390b8e3a7864314290b862058395072e053c04e8a7315561a620f2c1e5130904b632686351491027614c829102b2053c274807280f3174467d402180aa00846e1804a8067015401080331529015602a893280ef195c56340758b0e120466e834080b335f4752405782a601ca02ac07900ee01d402c805500ae04b40078917027a0274170887f0e9e24da170c91f0bb640a204fcab91af90276351809d013e0b8449182e3125e195c39442e38db21b1c12342e18d46027404f86510e521d4c497874f12561b2449b42d98f2e2bf2165c9150d9e18d46cd850b218d01a6034860885930dd458642c58b262bba161c8f3115e299a0d4c78d0f0a06a4150855d0cd9) (ReplayFast.packedGroup 6 0x52e4c18a1b02670d5c4ce40b781fa0baa03cca1b06ba225c33186b3142a01e4003823b18921894648864903fa0d1c1fb82a31046045474a8171084a02dc2b884ad08d504561da841103aa13f439440b78d66286c3318c1512ce1ca43128f05016e260c0f9899d06ba0d2c1a3841102e2232c09040f3a086252205bc6b303fe2a0205ac9491196259a03cca1b0cc61acc50a8625039e31247e8835d112e02dc60a872905fe02d42128e9510f600942088983041201e41a487f3129203cc16a40b58cc61acc3128fd106ba04543b08441088602d409941158d663a5443d83b506e902de50d86630d66285431281cf18923f441ae889709fa02dc74a8e4d10f60ed41ba81d514ea0fdc17240b78d66286c3318a15189213f43128fd106ba1d8422084430fea210c05a840d02e21c742b8841f02e618142ea40b58cc61acc0e7835d009e36540bb831280f301e482189f0804b286c32b862503e602d41d8898307660ed45088a1b0eb60e7432b88971fa2073c05b89f101d23034234807908c215dc0ea8949017e1ec41728371004a449205bc89706760d041a780bb01c625240df811b022a02dc079899c816f0bec01984250c1d02d650d89cb016a260c45681f3016e32cc08bc9491436272c4ce83610592259c05ec12117a102de0f9839d00f2089c4f840b59436195c31289cb075626d42018a1b142208344f88e6712ce0edc1dc839d0cae225c19381ff06523f440e780bd0dea285c640814b0e521eec27e82fb13be00840e4821103121d843fe882507ce11ac2228447016e054c05a86491d1208fc4a480f3022d052e733830306a21c74406880f084a0b5414083e7028202c40c681970c1502f63918dbf06a102b618287270c861464172402986020be450d865703e6225c01480ab018202f45f88949015a277a088cad3142502b6180896705e6286c32b88970c8a190c115849d052619ec509899d08820c2c1a1811f21761c82014d08b0c8a190c0f182eb05e213fc014409b81360fbc4ce409b94362d340f98751143a0d9c1cf832d01360e1475b841b0832345c4b382f90eaa08840888a13122a1b3c5ad864d0cf628544ef80ad03ae0e2a056c16f031602b40a587e90fca0a241518acc822305bc1cf8a1b112e07fc33181111bf20e2c0c580ad02961f9c3f487e305da099c08f845f0c45044650d866306ce225c4058809100a097c08f862308be0bb4055879f1339026e50c839f070a286c1b3833f133a0fbc04d8441169a0cb461a879f1d6e1064006824d015604440e0433f96aa2672182c7270e460ac428081d48007000c060820b05f6198c08f8720813726d41cf8a1b06ce1c5c04d8305133a285450883ef0882029c7cf85e11d6e0f4c20c4305936a1d4450e8793176a1d5450b409b936a1d4450e809b14221e4c5da82208137026c4da41c182060c1440887e08137286c1cf8325133a0fbc1ae840f112e28046a68b4d065a30d420c81f31af208ac0f1824d001a0bcc4b3809b03820e62157c43f1969059e2e885750a0a21ea03cc10f064a0abc50d88970d66198c19f89df00f2267400c82fd13960ed40e481d510a21ec4024816718a230545d4874d0a3a374c11a870482cf01e415782670fb20dd400180cf02cd032606489830652059e3b085768193272c157833f13be225c19280191292032403c875102cd0cfe3598b4514350bf650d835706c20d744c18949139600645a289de82a32c740a841cd94360d742b8821d067e0cec05d839d0aee05c450a40f588061e4462d83c11d060a5c07a8229039a1c4400e42f78332163212cc3fd0512206a06dc57f0b0611ec06d8072845b003c703421581023b72022c00f133a011470241138df20b92022c0450b2a165c22940458226168408989a3008a256c095800f1336267c49f899d135222045f18bff03722b0408680f1093608b42c089951bc606fc6cb8215134209643b88b7d073a0fec4d342599352194444086a30d9218944d387a304d5085622c807a83531e246764113801e267410a89ab0f1242fc037c757132501164d4806f1342044c38386c70d362fdc4cb86751346266c24a8259127e1684022878d096e332429e85d903523b9212cc99b00de268408986c713462fdc4cb800f133a1654129899e822701bc4d0800f133a1164007899d00de26844d38113132e26a4338824b04b2165449f899b13461a1424a863508ae367212cc00f133a01bc4d089a708a6044e4d48671049622042cb847f0b2624fc1b9899f133604ac0dc8be317fe043407884590c7a268c0f98ac1093606b412b825905ee0bf408982fb0c191166367822d8e9e26aa037c24b001e26744d488810cd608b44d3821b0b02265422c85970b2624fc1c1899f133604ac69181bf1b8a06e4086839d0c1a07c489a89930ee201bc35180a3174625dc16d804f05f5116611689a70436003c4ce899713461164351887f133e094c4cd4459935216044ca83010cd61eec651899f12ee1e245d8422d84361b846db8787217e2654116897688a704ac664409f96fe027c72c444f83aa1d3c44b43a7874e17142e0888f03a90e9e44b89f10ba207520b8c75d1436195c1d389f10ba6174444b8c9b0882110c0ea8b8d05fe1bec20f82d506c61fb40e18ba702e1110e15182e50e421464171444187ee014420d418f8e360a8c20c818f083d))) (q (ReplayFast.packedGroup 6 0x5c408e86a31436004401789cb00b21c5c08a8161142602740638983005217f444b8e790266259c050862503e634dc18f8be48267286c0088a01005e272c02c8717022a058408e86a302a200a473c8a130bfa225c60a8625168a34dc21340a1940200a4063898306f202844ce411d813a21fc50e4115818e260c04e81e1143903ce1ce8c74818f26740088a1b005e272c02c8a0106ce03cc01490e101fa39e404e8a1d0e2e1e240638a1302c21ad418e40f38022286c01789cb00b228041b380291d6e438407e835509fe39e404e8a1d0e2e17f444b81d50fde070c20e909306862c743c480c702c20e8450a409d8052004401789cb00b215c42fe8897029639e449a899d013a260c8708167087a3ae40e09140813b027450d801100b2052c01789cb133a00a40798967060210e46948577073a02ec1a080f583e6095c11a8a1481e7004402c814b005e272c500899d01ea284c01481cd06f202865568948813b286c04e80588053016401789cb0142287401480f5142500a602c8a1b0052027632b8a148053280401789cb013a00a41fa899c813b065417b402981e6028450e8059005200bc3a880111396280404e85710bfa225c3ae85d102a20b9416a8363042a1fb45d385d306860e9c1d9843681e7016401780a1143a00444e588970aea285407986a30eca110c1d9811481e7028450e8059005200bc50d89cb002202742ba845701e6260c50a863d03e608744b3830104ae08d44ce40f390f6330c57940a18f1200a204ec14b0f122872014ca1b005e272c0b88029143a286c01789cb00b228041f68717026617f444b8785018e21fc37981610d461c8c0a88a15133a0be4322864307ee0272011c0230aed00a6008802f139628041f68571026600a41ce83b507660e941d88411136a260c050875d0ba20e9c41e80f30de61e12079ca1b1402016409985fd0e4a1c8c29e866f0c2a277c2a78599196e21d2050c75b002201641f687170aea1d342bb8457142e02ec6408397072a015c05083f10de61a4c09687228143115c02c88970d461acc35c8a1303aa084441286350c7a1a64326826d03e61bcc4b382570e4e097416b80a1096209e2014c75b002200bc4e5805914021c5c2fe88970e9a285c0148575196a1d9422b83f10d461bcc121812d133a2854321818907ea1914562809d86c60db2014c05900221d3450b875b005e272c2b8875d0ba6174465a827107e1004608e8a1d04b2280450a8a1b0022277c01789cb01e6260c08e8a1d076227c404e866f133a11046ca88950bfa225c09d80a706c6150c37d80290e4d0476079898313e2027401789cb1d4a1e241ce809b136a459c5f7411189023062079c0f31426045c50e811104b1045e43f8ea503520f341104111805e272c50e80f580f22672079c9f103c228741738247055e286407a8cd907960394079834081eb27c407080f30c7a0d04240847901ca0a4a079c01113be27c401789cb03e608744b3867301e503865738c18813b00bc4e58a1b06ce03d203fc6cf18ea0e746be832b09020e3202cc02f1396286412c809d143900464f88a1500222864099807e802300bc4e5899d00b2280400889b5013635bc079898280231bcc37a8a1701b6102c20480110ab2036c205802f13961de401d80e1143a053403c8a1281b7164c6538c55052201c202cca1b0cae190c55a86450916259c11e8a012116127444b8a1b005e272c1ae859314020c6c4da85fd06b60fdc1b18ba71292013408e8059143a01e4088407180e2036a03fc07f022d09661578a18831701c41ef4133940204cc2ec839a8267267450d802f13960d74099878d03b21dfc2b2828d12ce285411a8c35136a354c1f88a1c827736f424a86430b221bec09d4133933a04cc50e877f0ea226d43bb83f08267286c01789cb143228042ec88970f12031c0b08a150b162b1424d836d06362a344da90bf142d00ee752887f0b2600ec2c140f58316260a063c02f139607846bd8983013626d204ecd53136a026c2908982805f03d44c18a1b0266027412c8a13143603d44c18267143228543c886f3133a0374199802f143a031c12181f584ca0882063c85b03e900be4b38a1b2106195c379840f112e1acc6fa8cd10e46304427e87110e260bcc1a8801d005e031c4a442599436099c50c8a150cae0274379840f112e0f6450e87511402267484582a10e221c4c00e818905c6191424e823d04b20d6a150c3d9048d0a4e85982aa84cf1b8408b424d80ae1a6211fc7990f0a1004114409d813a287416c8221013a216c50e409d99a208fc3c88229222632ca02bc2970522027400e84e5175a015a11fc23f0806101c20281d9136a00740eb83d910b6285c5008a15049a286437a82670ab20e1a133c40503b21e4430d84230ed909363c8855d05421d2439a8cea847f1084215876d143a0fc465941d78ea2287208bc2af143903d607a8a19055e075a07ac71703ae045c5098cb501ea334208bc1d7081e28542bd81f3196a386408b41d7877e28720e0c2670fe1062e50d837101e505ce5cb863c82e30d744ce414b9436052c4b3835f1339052e0a58a1b02e2284c4ce835d1396316c65a4171943605c41ae812882e305c44f889cb02e60bf4094417382960d3c3598a19063232d41e084030f1e10ea0b8c14b14361d6c4ce835d06c2272c4a48f8b043d) (q (ReplayFast.packedGroup 6 0x1c4e583b102960cb405d8a15001a286c32e865113be2bec509400d942a00345628a00815b195c37d8ac8801b052c00389cb076202b405e800d083e3ae416882d508822672006c8970022284400f85cd0b9e02b406482110fae02f42e4800713960ec40a5832d036e06fc16a80d1001a02ac1a5899c819300443ad801f01d2001c4e583b102960cb405d853714262bec1cd8a00817b0044508801f0b9a173c2e4800713960ec40a5832d0656225c3e981c90f4606fc0688d79140102b60088a11003e17342e7814b000e272c1d8832b112e180420f8eb90f46267459283f70585007e50d814b0022284400389cb07620cac3a6889710f60ac400f80ad13be02f4064899d0882285432e80a70512020442388570bd62c5438186b90539032600f800713960044508814b10f602b44ef80bd07620cac1588897053e2854053899c817b004450885410c0e1784500401f800e272c1d8814b14360044508832b10f60ac46688751112e1bcc3838243142a28640c486b30cae1ae47cc82e30c8a007c2d682d505121fcc0e4881b04163aa411a83fe815b001c4e583b102960044508832b10f60ac4351832d196a225c05680bd07da102c75c8ea9083231bc4ce891d036e2c94722842f0a2e007c18380c785aa345205eca0119a232d400389cb002228440a5887b0d460eec192869b0d32015c1d8832b056207cc3ad88971f3638bc50a899d02d2029c05a85d90bc21e1416a879b0392059c35e89f1078e284a05ac6070b16146414f40ad99a239b465a40a1933a001c19e8341043a259c1c18e3f02d6277a04fc8d714290236338825c80d71a8c27c86bd0d6a287450c8cdd16fd016600389cb0022284405d80e300d62522023c2b908d500ae38387870d92027a003c0071429005e1a880ac800f001c50e82651ba2285c00385811439001e659800714322804201801713e21d3450b8059024e1c1c2ec839b0b1a32f409080258b2e01c200bc007143200440a5875b002e260c2078a11112e17246d28025048e09bc2bb81290806049c1878a010bb20cac0da8609076e0e02012c011142217240038a190eb6091c2ba8403024e176415c400780221d6c50d80171306103c5088657004a27c40748da5000e152c63d86070c1e1bec37e819104de07ba003ca1b0022284400b89830cae00944f8804702961d6c074874d1b4a0e1444b800704be259c405802b0aee15d4194886d050e07dc1c78447170e2672015c897143600445088657008e052c6d281d51ab600ac0b1832b0096080422382e2808f0edc35d8162800f286c00b898302960044508802513e21d3450b820d14261d6c20180e90aea15dc137824b1b4a195c207889704221ecc3fb8047000e0e3c1058445088e0cac171839d072e0e543798c8100ae054c66c8698800f084441281d5000e08e4236835117f6118c19887ba80971bec1984025802e260c50d86570022023412580a1016a1bf437d840f142202f41db875f0ec20094509804b0a961ca430786070606064421a404b8496286c32b80110296284444b821103aa0d443d984430f76012c4ef811915a6165c4a440258022009205ec0171306286c32b814b0022023412580a1016a15c42078a11112e0cb419580bb017a1d942e682a90a9a17fc4ef8afb1426420c6088211104a436c50040bd8df6004450888970d721aec3ae83f2816b00440a58a110576173c1dc8719018d0286046824b1436005c4c1814b0022195c2078a11014231ec05e80b50576173c1dc871f018f0cb40b7860e817b0edc60440b59436195c44b8351059e1912050ca1b0cae0044508872308c61a8c35989df00f6284a046c38512ce267450d814b081e08d41a3834b032a03ac1994017818e28740a58a15022a02847c5801712ce02f44ce40178142005c50c8115142a031c50e80b5142e023407082c88143005c50c8115070a28540638a1d1436052c4ce840f002228444f880c91426316c4b38235140202841998cb7036a03ac1a64017822a267405a8a170806280409380170bb22e9c4a44115818e087a012c025182103260088a110d6615ec064816281c307cc2bd8a12818f02d41f28a16816b02d44508a1c816b1a1c66840a187821d6c00883771f160cf44f880e90945027605d80e30ad2252202cc09d0b02272c02c80a1136a026c4c18779176102863bc90be813b016450a8a1d0296286c1f6821f080626744e58f9f068e259c115911f03e6083c1f44059943602745098a150ca2016450e801b112e28044ce80a1194e1bcc12187070c8a190c8458189143212743e880ae8143087c02cca150b02272c0638983140203844da8059014207b44ce88d71ade02d202cc05913390286063898301c226d404e8a13142a280405085811396286c3288ac50f0e28640088a11112e1dd434d8c07133a1a8c0b483ef036a0c6c624843108be0c4a070c2991d5d031e05085811396026c4da8775194d028685f8bb1136a031c4c1409d814226d40638983043e1b3c04e40c78136272c2c081d68143006c50d8c8109060e740bf8cd905261204070863d130607cc44a899c813b085c863848116b5016650d835d06c20d7c1ab89cb1292259c4c183d7041e089a017c1f3011500a60f98ee3150100460638983013a287400881e1142500460148a1b0022016433186b5170500a650d802f1396) (ReplayFast.packedGroup 6 0xa640dd802d077600f4294800f043e100c0d2817b000e1d3c4ec83ed0d4628cc87f80970a2e003c003874f148e22cc13d8a0f147631245bc8316812f1e3430d408b879a04ba03cc00f000d01de0de83c280eb272474f894280d7071c172404b938e16dc4e6402f940a2fe44f1402b9832028a008c1f316b500361b38c22800f001c4e5802f1306026c4da8011143200346b08a1c802300ac509802f1306286c00389cb0022284404d8897009e198c0358b6d0d4a2a040ff80750096022c04b81c9028601dc03c40979436004450882b916d9022e01789831436001c4e58367002208945084079900a1e54141876f0d1d012e025802b1426286c3318007139600bc4c1806b0d4a3bbc03a8a8103fe2db4027809b05ca201c41b828309ba1a3c03bc6f5142901d637c907080d700ac5098a1b0cc600340178983000e272c1b380111422026c44b87cf10ba2854035811f075e3aa40de832d1f32107c0c781770e3e190c04b860a80d7285444b8a1b0022284400389cb005e260c1b3800d0056284c04d87cf10ba013c7e880ad05ca06dc02580599b2e18240e48177075e0cb2025c02f1306001c4e58197033243844ce4039840a399c1b4832b02ea047a01bc60704aa10940e4402b800e272c0178983013626d40068a1d006e1a1c01587cf10ba286450a800d143a1b3c0088a110072259c02c804b0a9a277c03d867b16ee27c202cc00d143a1b3c0178983000e272c50d80111422026c4da8367112e1dc41ce8d7d06560cb427c81f302ee24540e4867b05620bfc56c89de8097286c32b80111422001c4e5804b0c0e183c17c81b705ca0a8c6c3404b9436195c0088a110e52012c3934039801a28740178983000e272c50d80111422026c4da8367112e03bc1808771073a35f420f84f9037a072201bc00d143a285c50a803712ce00e43748a1880732cec4ce4037942a003450e802f1306001c4e58a1b013626d46b08a190cae092c50b8a15006e003450e802f1306286c00389cb0022284444b86f5151a00e402c89f100d601d4354854b00ed01d66d2861f06ce08443fb820b16b901ae11d899c80b300dc0068a1d000e272c50d802f1306026c4da836700931dc41ce8db91af900de0068a1d005e260c50d800713960044508809b112e1a8c56f86d902d2286432b8bcd0dea02b403b8a8d0072152c0e488050f2a079c225868e805f003450e80071396286c017804912ce0dbc01b8a19060219c44ce805901ea2cda02cc04912ce267400389cb013e26d2024ca1b0022284402489f1001a287419280071396225c4ce835d00ea01ac2ba85790b8e172c2178059073a01e420d841916fa06fc50c80cf05fe0f4202cca1b133a016403ac02f1436003450e8325000e272c1f683ef07ea0fdc1de89b5079a2cdc0f9821d00ea35840454075936a003450e868705c20a5c42e891d0a2e0b92035ca1b009227c400389cb002228444ce835d005e003450e8897069203b4035839d079a3374220841b083208846e884f9036206fc0de8bb112921e1c1bc8c95026a28644ef804305fe0d0c233854d0cde12dc1f0846480d7267450d8059800e272c1ae8349005e3dcc090402f8176286c0088a11009227c40068a1d000e272c02c85c70b9626741ae857908ae01ac509846700ea1a8c03c876d0f0e286454081f3005e0cec1258379129206fc08d87a3004101e61e68cdd0daa088203ac04913e202ec50d80111422001c4e5899d0af2003450e845700d6284c23389df06ba2bfc3b889b5073a0cd41278c3507de00bc115841b083206fc1798acb129101ae0358aff0ee208841278b5a80d72b7c36786e302fa08840f590de80d3153403b402f9436001c4e58011142226741ae80bb001a28744b3806900d61db419d802f0f0e07cc06f8a191292371433881d1037e31da035c0071396003450e839d079a26d411088ed17621e1c50c402f9436003450e8771067644d456f8af1005d01a64b38a1b009227c400389cb002228444ce835d017601642e5800d143a225c19a83830ee21db406f86a30f0e44d456f8a1902c2022c5098301182a39cc1018b4f05f50166024857713e101265008a1b000e272c02480e312920dc465b8058809300445088a1b001a28742c38457003e0124863847b1b6e277c50c816117fa2852024ca1314361a8c01b81610c4500de0068db71439007e2c38075090218cc863400d943600443ad8cb5001a260c50a8a01003e03a43ae80370b0e115c6248a130222028201bc0110eb6007c0748a11000e272c500899d001a02744c1401f942a00344c18cd1143600dc00f865f0ca201a44b3401f806e1c5c4ce8a010022284450d814b000e272c0da8a15014e00344c1874d19a22b1416a80810fe6208442b870306663244321864521162c544b38b131426393400f8209057a1894035846a806f03243ad899d140200445088a1b0296001c4e581b5142a029c1ea800d1306225c50c879b0cae01e43c28ac51426176416a8bab17760e6c2c5836d0f5e252402480371752259a064c99d140200445088a1b0296001c4e581b5142a00344c18cd1112e1bcc38383331432259c32b8079171a31ec648908b162a284c0d389df043a19ec0b482b2817b075476740699626284a00fc2d510760b9400389cb002228445528e4d19fa01a40de844e801b00443ad801f01d2)))) (q (q (ReplayFast.packedGroup 6 0x6ac0ce80651476291c3798f0304760ccc635832508aa13e400780070e9e006451d8a470e0e098c32b88b308ae11d4237819b13da3f241c440659b121e44098845480b71114007821f0032090c2058065035e060c02d4065801e001c3a78a0f003228ec52386f3116617642c58f03093a03542c64063801e006410f824308160e5c0a7805b80e6015e00780070e9e28ec016908d08de1152016c00f000e1d3c00c8a3b148e1c1c13186570de6138a012c00f0032087c121840b0d2e0e5427480190036187c00780070e9e28ec523870704c6195c38986f3043e0e746c48c1913b22a244c88c3906ce3c0c115832b09c63b9c080908c8033003c10f8057003200b434d829703b21a64298806508160624003874f141e291c0ef829109d201cc02d85d9004a28cc4598bff0b1a41fc60089ab147626441ce83c514960cac4ec81ff014e02da016c0190d32003c10f805700b62a9c0ec85d9005a14c458780b3000e1d3c4d580b90176001c3a78a0f043e077c0478fd9174e27fc89b895680b7003c00c802d043e093434d4057801e001c3a7821f135600640168a470d361a6402b805b06ba0d5c4ec8adb1321016e007821f00321a6c016869900ae016c1cb839d000e1d3c5238025146628ec3288a0f052e09243c289ab00c601ac4ec8adb024e1e44219899104c609ec44a80dd015a1632035c00f000e1d3c0128a3300b61e1410f80190d3600b434c8057072e0e745238a3b0ca2283c4d588b30d0e103c22080a700d6077c13d879b17fe2b1438b836d058a0e4c781406b801e001c3a7805b147600945198785043e26ac05380190d3600b434c8057072e0e74220840f141e018c14b824904fe22cc3c6826310de01ac5f8834b13da08ec06d819b085216342c785a505d6126c32085770186041c0d3406b948e28cc3288a0f116603f40568345187607a41754063800e1d3c523865111660d1c1a4823b047a03fc07e80b707422ffc711878d0f22098c4ec86fb01f2027a02dc0190d36003c10f802d0d32015c14b80070e9e26ac52383ed0816100c00e89d909de13941ae8293141e0d2455680ed00d6255a012c00f000e1d3c10f80190d3600b434c80570522283c0318457161e114428580910526016c1cb8a3b030a02e4076810b17e227b4012819b0aea16942c6405b801e006434c80630a16087c2288293161e145c22b80070e9e283c02d89d9148e26ac34d802d00ae136c45983ed010228ec31b8f9f12ea19ec18b908d0899018e00780190d32087c34d829700c6102c00e84e509de0a4c02d802d00ae18f4040c3ed000e1d3c4ec8a4713560d7451d8f9f12ea08741a48f7701da01ae06980b880c7003c003874f00b62764523821f13560d7400c869b005a1a6402b8a3b0c7a0e5c0f9839d112a264460c821d067213a44ba8d830171016e00780070e9e087c00c86990d3600b402b89ab15b626442018a47072e0e746c488950a160e3200cc00f000e1d3c01e800f000e1d3c523806b1e7e098c51986a3043e26ac00c8093003a016c031834f06ae0d844c889571f16074c1e0819b178227b2031c623001e001c3a781891476103c003874f141e291c45987571fa2073c144881b07fa0d1c1a48aad1f3e026c076809d12ae25d40af89ec80b70064049801d0312003c003874f0d4601ac4d58a0f0102291c79f90ff04c628cc01688b3043e2764031835d147609245408fd118aa0a4431181cf00e6115c16282d5013e13e442087f3015a0d2c5f8805b12720c4c6a483af17de27fa02dc05b05fe041c394864117fe153a049c00f000e1d3c351806b13560204889821e80331a8c035800f000e1d3c523826314662a0404986a300d6003c003874f1356020406480190f2208a200cc00f000e1d3c50789ab04c628cc10f81df1d3e2ffc0da8be312ae28ec50789ab1166037484680b7003207fc4c840c9801e001c3a78a0f0a2e024c351806b135602045238f3f21fe098c519802d043e2764031835d1ce628ec124809f015a3154148869500e6144406480a18142077a064c09303b22d8c29d40ad83e6283c5198a47116603fc07b8957068a30ec365849b092a02dc18a81ff12ea2644026837904e5020600780070e9e291c79f8263146600b410f868707da10242058403003a276428b835d1502025c0f18e730692283c07f809f01020df44018c510481027e5238f9f12ea0d741a480ed150234dc7398623012e22cc556831701fe026c4ab844508c2117c16a89ed13fe0c4c3f980d7127206841d78d728137312422d835a80d7003c003874f13561c5c5198a470d0e28ec035809b06be08d461d8f030a4a0b6c381885706960654040409b801e001c3a78a4718a61c5c10f868712ea026c4ec83f507ee027c61d8f030a4a028e38182c510b1027e007821f07da027c0ef80070e9e0d14050cbe3141d01ae00780070e9e291c51d86511356314c0b486a31166087c7cf8975013627641ae8097047a08ec3128623069234dc05084090816007428b8a0f01fe03f403540a1801e087c04f809d800e1d3c507827b16f2027204fc78d07d502764598a0f158a035204dc78f08060f1418c823f2039025e1ae8346805b003c003874f148e087c55083bb194e26ac28683ed080627641ae802d03660e7460c8991112a07cc593911e805b003c003874f043e26ac6538aa10036) (q (ReplayFast.packedGroup 6 0x26042ed836d12ed011e03c8087130a33dc03c8087130a020400b898d0032261c4c7809112f601dc4c4887d13022ffc24d809b006e06340ca8b08806f1bf437d865105460b54411804718921adc38c803681372ffc24d86fd19ea244409c8e411af21c6417d82a305e207f4540409580f2021c4c28be31301024e3288cf50b6e15d42308139093e0234419882b01860b1408f8fd0811b127c416883305e208e4162408780f2026c0018789217e02060408078803301e404980030032261403c87891af6026a03bc09104a1010e31a863d0cf6236a019c54d1c521c8439382f90066124c02185df05ba1ecc0438077037e36fc25c40878c1e3bcc026c5bd068500ce2a6872705f20ab471484b7096636fc7388b070c1e177c2ee85bd0065010e2a6860d1a5601da00cc079003225f44c4802d84a6260200cc091131e17f4128897b131a00b44c4887d00f200640218095009a2564180898103ca096c0468bff17c608cc3208e2917460ac405a80870b7a065417d404d80f20274048897b009a19ec49e81bf0bfa26040f28bff1afe183204ac019008602444bd85fd04a2027c026893d037e046c05d8afb0b39006603c809112f6027400c809f0cf617f44c081e517fe0254245897f09a6165c29e8b511279027e016809112f626342fe82510956187c4c4887d00f22564180898103ca2ffc5f18ac10936027c2cb893d037e371446e81b917560434078860d1b2e07c40d685bb020a0c4204fc9810bfa07944bf859d0b6e33d448885751c8204dc08780419af2346a00cc079005a263c048897b131a027404f89590bfa26040f28bff0916134429e8879182a38a430389110d46229400c804112fd027e03c867b15a625fc04a8980813b115c23f82b512fd026e3ab8978812302440014093802e0202048c08904ca25e2047c75300f102263ab807881031d4c4c5406180c226a41ac897280e7003c73540018002032a01ec03d209d01ae72a828080cf003c15b406581fe02da013c02706f50026013800880c73284457405782ae27f201ec1db144d00b652d898e803326442dd8984802f08bc001400f9c2e26a403389d6800f27ac50683a3168628e2001c003001e091a001c017001e001c3a78019043e090c2058003146600f451d86f3148e26ac0168057072e0e540a7829100e611dc31e821d066625d202bc02d001e001c3a780170032087c1218003146600f4388899100ae115c587847908ee3ec40cd807316a6053c4ab81c50af202ec0c34057801e001c3a789ab000628cc01e863d001e001c3a78991002e006c00c821f0486102c55f81f3001e001c3a78a0f148e0d5c00c8243000628cc01e8a3b0e0e098c32b81890de622cc1978643004a4234062807b13fd00b6007821f000e1d3c4d5806b005a0e7400b800f000e1d3c00c8003146628ec523870704c6195c379805708e6413202bc00f000e1d3c4c88003146600f46da402d802e003c003874f043e00640018a331476291c38382630cae1bcc60c847709d229ec32140258c8a190c648823d05d5005e007821f0032090c2058017090602a41cb80070e9e28ec523870704c6195c0c486f31166283c4d5806b004a03b43218c911c260baa012c00f043e001c3a780190486102c00b8397135601ac1ce8483000628cc01e80b901760cb44c88089067205cc0cd4017801e087c003874f0032090c2058003146600f4388815919023ab41ce8b0f0c7a26ac0f9821700d60cac4c84003801e001c3a780191476291c38382630cae087c12181890de622cc00186a31356005c5078065005a001424e86250c8a07cc0574017801e087c00c82430816000c34983950e0e187c87f82c700e61a4404080568007003c10f80190486102c0018c81085a000c00780190102087c121840b072a0a4434b806280070204012800300321c1c121819d035603b430f867f0032003c003874f043e1dd483b80a080070204012821b001e0064383861f0cfe12ac003874f1476291c13186570486062437988b3043e283c00b89d91e06190c11d823d016e12741d082d50006264460c84f917c6024a001c7f3011e003c00c870704c6001c3a78a47043628ec3798f03047a0e7430f8681049619fc12181891166087c5b2800d065a024400181de802f003c003874f0032023c10d839d0e0e187c340824b04c628ec12181890de6291c459821f081e36241e084f91322019432b8f03065a225411e80c1040e005a049c23d0476016c05b849d09360b1416a882910821fcc2a78721055a047c15e814508d6030c05840918176383c062895713fe072c0d0408f801e087c003874f135601ae0358a468103003c00c80070e9e28ec523870704c6195c379848b09c501ae1ae835713b20f044c84025804a003c10f80070e9e006451d871104861bcc523821b00d605040ac814f1d5a0a4c5878509141e019401680fd211a133c269833312ea013405889571af202fc13d859313fd01ae007821f0032090c20584830152019600780070e9e006451d8a470e0e098c32b824303121bcc4598a0f00b703741d04025801e001c3a7821f004a1a7c7d880630722086c02d80ed0142003c003874f148e006451d86f30e0e087c12180250356067419989750e26006c124861f00ca2a240358c1911a6040413a827702463d4a035c00f000e1d3c10f80190486) (ReplayFast.packedGroup 6 0x14010803d80fe0062010c00b1ac22894548803c800b008400280888043001403c802100731d5c4dc403380661bf401c4021800a008405f40398a9a024405a801280430014007800b04a2006403c806300721a1c00b8a491c4600ec3ab80790ae226cc4c9804d1376176c5ff8be30956008201dc757137d00e60028220806f0374032858c8043126c01b4013810e183c30685bd03aa02ca002c00b00da00145068081074626a45d3803b12a900160368d61001e006403c800b04a20014045801313922814505804f0cc60084503899b1126029c015803b128d00ae01881bf00561834321871d028d00c63048607057e152c043402b837e0434306805905f614640bc40218ea62822009c00b00da022c03c8753002628b44d08e9f00762532009c0391ac22924007800b04a22c840188079000a162c00c806d01162f8c1c2875b00e20084009899503fe03740324021801e002c12880790b16126c5608b2117c612ac00c857100ee013c01b80451a6a2f140ff80fb0d6a047c01082e91af200ac03340718076389a01ccd611492003c0058251164201e43a98031003201b4002808b17c6162c255857113a628d424d80371c0900c6005800f00f2001400c806d011612ac6b088ab145e27543a9800d147a28dc56080310076254a002c00b001e09440368d61003201e404182610116176c2ef85dd140a1d4c2d28a09140e001406e899a800b198c027889309560b5417282dd104200e441780950c4a31240f981090c8630ec379822b223e01c4002845f00d6021c1d7815b0c1d01c633184ab0ae211ac15289470b2e05540384095823e1ad414e8ea9037a0ebc7318e748117388c03c406d80f2002c04589eb144e01b4506408b812a022c4e489c516862742045c095001e002c1288d61164201e471187530116278c50280b9145d022e04a800f001609446b080d9164201e47118019001a022c4ee8a0b1a562eec58385bd036e075450382a30065022e6b080790ae22ffc5f18f2f0116279424d8997006f13fc07e803700b50256007800b04a2358406c8b2100f2388c00c808304c216942ed85df005e2774006854d0c1e06f4503803305460754048c6b516e9022e03c807717c62ffc5a1804680ef06f42de8b28808f01e46958b07008e124416f818d00ed00c60df8031021a02f4306403b8b2e00aa018c5b92179002e752887f0f1200c457881830016164c71a400b801600ec04589a8807700c46a9800f0dd221fc7528c2905361a8c2c38457189216c2018c03b006226a4005808b941a27ac4aa80f717e228e2018c87f0d461e2400780191d4a00c453986cf153e1b540c281830a5616542d8864b17163122039c757050900c63c480311af60882018cea5073a003c00c887f02ca023c375851317dd00ae04883dd1e3d007e6a98220801f007c03c83cd001e006e3ab89ac801f006c007801f19ba022c01580951b6e036482183cd04421a1c03982450062030c4cd83ef1365030e03c85db009a0fbc44089970173094c0234073803e0f3403c80730eae26ca039c01f073a006c66e808b005602546db9043079a088436a80791c462ffc7978d2900f2176c07190271b9e366c4588230809b01e42ed8885137e264c4d7813b008d00ae00f83cd073a003c03c8db7022e01d403982451b3200c40df8877083e00ac095899b175606e4622804c80eb265403a89cc80e7049420d81bf017100ae1f7802a806340444df401f80e62c7c00f402b92823a7c4d9401f9d4a007c89a80e50ee21b243518c7500e6003c01580310316161c0228457068207cc524862b129a28141668aac803f01cc58f801e816f1d4c516401f8186007c6db80730ee2161c23d80b70dd5030e752822d017601e4711807501831d4c4a88569141102de1a082130682086447c40739d4a409c0398c750ee21a8c36480d90036003c75281a300f21a1c22b80b7018231244f289d1146e281c2ed80468183278c5028253145501ce3b88db7003e3a9403980e3204e144c28f40738d46067c05d8073094e036431140b7943e3124510409581c602da045ccdd079a1b8c24083c90b0d00c614a9134803702045d887890102007c01880e3144e283400d8cdd016e27ac03c806d84a628e200dcb1f0ee244d403680e307b629dc111801b179100c64d4809512a900ae1e68aff05c244d436b86d5005607740728383030e0bbc10781530062161c23885a0803f007c04580e515be431c3b88481079102e63ab8940816f11ec6d9400f8172003c1a780b7011302244e040b9801e0d3c05b80b9017f02144d640b9801e410c05c8b1f06ba332205cc3a301060d7409540b7879a391a030c06114ae275a05ac6fb159902ce2ef82e481630d9c75482d2815f176c1b640ad8c4a27d202ac0ff01fa0152054c7571381023e00182510b02023c1d440a181422bec23f867b0c7607cc52e80bb065e0062050cd8b0cf611fc52e83211b16000c33d847f14ba263c4aa83650dca275a04fc39d07621dc4523409d967628e204aca0d07462e9a048c59715dd021e0de81b7058502060478a3e809b16e402640778d561aa40de832303aa044a023c66f160e06dc2a6825500f234ac5ff849105be0d4c1be82db1db500b625080cf0fb620ca00cc087130a262403c802d012a011c03c8087130a00644c3898f1312194443e8f030c86))) (q (ReplayFast.packedGroup 6 0xf432b8753134a029c3ab82e505aa1f940b68013008a0bec87c85db0c1e36fc28282f5082a1ca200ac00513ee00a400c8251001e01e44cc80a7002a0cb422089ef00ee176c5608e9f1af2031a00ac001000a01e43a980f313f1003e03c8e2300021e2403c8d7b00e500362ef80510c11001e3ee82e50206384a000c001000e005c0404007800a01e401480190002275c5188007144e290c5248a3913fa16dc4d4808f13fa352406e88af0ea6008c1bf90831ab615d41cf811f004e0c34402823b1da900262db82bf0aea176c5f18b4316f2013c0298239001100060148007000a1d6c00780170d0e094400c8079008e29240008043001a273c50f89a1145e28ac2db8cf502720afc0538d5b0aea0a2417287e90eae05b400990f5061200c422e8dd90476176c046864880270eb419581fb1f3a0bc422485a6801b00040218a49085200344e6804b19ea15d41bf8337010a0052006c42900862924711800d0b6e33d409c805f1ab615d401a8337109e118431286c3057e09ac09e89a307ea08dc04b4001949227cc4e3899913ea27dc4fd801f0066000405381bd0b7a01dc75483af0c1e107c15f83f70e3a1c7c16e8643189220bc0844001814e007c00082bf0062177c01782d505f60254307872900d6105420b842f0659000600f8033014e10942d281c9005620ac000802d006e01f45a780130e3a1c7c0248642806f075417d82a30e4e183420a8417016100b601b8bfe804316dc15f85750bb62ffc5fc8b79009e0b02007c079000a00a400c800704a200b456e8e230ea6003c4e989a5145a2824053803e801f388c3a985b7114e274c5168a09154a15dc2ba8d5b0bb603342348461061a162c19583ad122208440108de4800f01e400780070101007e10383ad16c9001e03c8007001f01cc3c490be800f00a400c85fd00f2001400f8a49161600b40218753147a26945168a09146a003c13e80dd1582001c4e9401188ae0042017c5dd016500a603c8029022e00bc05483cd18ea00a44d48a0d07462e9c4aa83cd013225cc6db8a43013a28fa017c029022e289c03c800513fa26a44eb83a3146200bc4b98039002e290c0738a390b6e22bc06e803b0d6e00c201dca3901ba28347eb8c510df6163402a81f90c4900e60148080805f00a4506811700f226a41d18ba712aa02a40148079000a27f451385b7079a128c7b9402980f200e4014802f0d9e078400b861f00760b2c71185b719ea15d422b83cf16b6136c10e80610d0a408c2558bff17c624442ed8b29088e063405581370b4e05bc236875702921fac414403b805242b40174039800a00a401789f703c2271c4cc89f3111e01e44f78bff1582126c18d90ad136100be1108039005e00a403c83cd17ce294467a80bb166e07cc10e803d0ea628f44d2896f0cae08d412b830113a500e603c802903c2388a017c079000a00b63a989f8805301e40178039005e045c014832500f200140268041003601e40378079002e388c09c8add005a194401d87571366176c5f180fd0136016a016c57508c215dc552803b057e00b40ae89b2805b3a7c5ff8be300ee03f4016404d805e045c03c8005008216dc7114041830201e2017c1170052005c1928079000a013450f8a2f13ea26842db8575139e33d40178a050956176c74f807716f2013c020404d80ae045c02689cd0052005c03c89d519ea017415f899500ea020c4e4810f0c1206d44e8816f01ba07ba026c057022e00a400b807900ba0c94031842915ba15d42bb813908c202ec59b81f3149201344d3812b1336268c15f8e411af20a9c135404d949215d4230857715ba10a4552806500ce013450582bf0d6e024c14e8642809b176c74f8bff122201dc5628d79015e033c78187d90e320132033caa5146e281c15f86b70bb62ffc134804480cb29243124063822e022a02ec0570052045c00b868700f200142db804b0b862bfc44d8a25133e1a8c501866304fa0544052805d06fa003c003405d86ba321a02bc0051332001408b802913e62bfc35183cd226a001400b805700f227bc2ed8ba7128a037c59b81f3015900a66db8079016e045c03c80050326388c110875313f233d405d8029166d016629380a2809f171c145404d907e1542024c1091891011e031887c808b39040e485c71b41010e2e18da28043146428d858a800f0b54010805d000d008617282d503aa047c2348c10800f20ec003400f8ca612541fc400b990e0df2003c11f0a9e0d0c3944005801e0014010800708fe010c04040078042002c0034021800a003c022847f0042010e3678d1900864112010c021000a011437489d513a2274c0509014808b002c01089cd00f227144e88253139100860078019001609440028021008e11fc37480450d9e2d6c03d8043025a07cc34d86f30486062456a8b4d137626dc4df895d0602445471482570a8a08cc11a821507c5011e010804700f21d5c14789ba808f002c045404584420086007801904a2001403f8020807b1d4c51a4021807a0014010847f00f22b4c2c3859701760304116403d800a358401080a1001628945108a9112d20ccc4cf4021800a003c128803d000a003c12880190042012403c80450ea6279a022cadf02d21a8c6b0804700f2094c09f8044808f281c50580691411011603c85db04a62f8c5ff88a3008e28da010c00f04a2) (q (ReplayFast.packedGroup 3 0xafc6ad89d1001a006c03c83851112272432b8bff09360d6c0758024800f00a400c8251001e01e400a85b70aea115c67a80c5027234ec6d28b210002187c00986870d9e2d6c09681f306560eb400b8007001600244cd400b8b6e0afc1d68cf5018a04e405382fb061224443078c9108260bd2003c5b7057e15d467a80c51a76268c010800b000e36fc0ea401780520064128800f000201e400a85b70aea115c590801316b607cc19583ad073a2d34367812d0d0e33d406281391b4a269c51b89bf014e2a6c00b8c9106d6145c170801c802f016402786090c0e147404340138b6e15d467a80c5027234ec6d28193057e) (ReplayFast.packedGroup 2 0x600042c081f48003002403c8005000e27f44d4800f0b6e002c002800713fa275c0008029003215d40088b64801700040148019000e275c00486cf013d00260408007800e1ba40004007800e265400280290032094400785fd00f2001c4e3804b13aa)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h44 h58 h61 h64 h110 h123 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,(R Z4123 u107 107),Z856,Z856⟩,Z1562,Z2439⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3909 u91 91),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1011,Z1736,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨Z495,Z3984,Z495,Z495⟩,Z1181,(R u6 Z1921 6),Z2819⟩,⟨⟨(R u70 Z670 70),(R Z4053 u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1425 u91 91) u124 124),(R (R Z2165 u105 105) u110 110),(R u127 (R u123 Z3255 123) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,(R Z4141 u115 115),Z892,Z892⟩,Z1615,Z2560⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3926,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1055 u69 69),Z1769,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z560,Z4000,Z560,Z560⟩,Z1214,(R u7 Z1973 7),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z721 71),(R Z4070 u91 91),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,(R (R Z2274 u107 107) u124 124),Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3696,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z4160,Z921,Z921⟩,Z1638,Z2613⟩,⟨⟨Z427,Z3947,Z427,Z427⟩,(R u70 Z1099 70),Z1836,Z2776⟩,⟨⟨Z580,Z4018,Z580,Z580⟩,(R (R Z1320 u89 89) u122 122),Z2016,Z2906⟩,⟨⟨Z760,(R Z4087 u124 124),Z760,Z760⟩,Z1508,Z2335,Z3376⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3867,(R u70 Z271 70),(R u70 Z271 70)⟩,Z982,Z1701,Z2657⟩,⟨⟨Z460,Z3964,Z460,Z460⟩,(R u71 Z1144 71),(R Z1876 u5 5),Z2794⟩,⟨⟨(R Z627 u69 69),Z4036,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1385,Z2049,(R u61 Z3168 61)⟩,⟨⟨Z792,Z4105,Z792,Z792⟩,Z1528,Z2387,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,(R Z4127 u107 107),Z866,Z866⟩,(R u127 Z1575 127),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z308 71),Z3913,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1032,Z1745,(R u61 Z2702 61)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3988,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1191,(R u70 Z1935 70),Z2835⟩,⟨⟨Z686,(R Z4057 u115 115),Z686,Z686⟩,(R u61 Z1443 61),Z2188,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3641,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z897,Z4145,Z897,Z897⟩,Z1621,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z368,Z3930,Z368,Z368⟩,(R u6 Z1069 6),(R (R Z1798 u107 107) u115 115),Z2756⟩,⟨⟨Z564,(R Z4004 u115 115),Z564,Z564⟩,Z1286,(R u71 Z1988 71),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z729 71),(R (R Z4074 u91 91) u124 124),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,Z2317,Z3326⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,(R (R Z950 u91 91) u115 115),(R u1 Z1647 1),(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z434,Z3951,Z434,Z434⟩,Z1105,Z1840,Z2781⟩,⟨⟨(R Z601 u5 5),Z4023,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2023,Z2910⟩,⟨⟨Z771,(R Z4092 u107 107),Z771,Z771⟩,Z1512,Z2341,Z3384⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3872,(R u70 Z275 70),(R u70 Z275 70)⟩,Z989,Z1710,Z2661⟩,⟨⟨Z469,(R Z3968 u115 115),Z469,Z469⟩,(R u71 Z1152 71),Z1884,Z2801⟩,⟨⟨Z633,Z4040,Z633,Z633⟩,Z1390,Z2060,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4109,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1532,(R Z2406 u63 63),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z875,Z4132,Z875,Z875⟩,Z1589,Z2470⟩,⟨⟨(R u71 Z312 71),Z3918,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1039,Z1751,Z2729⟩,⟨⟨Z528,Z3992,Z528,Z528⟩,Z1198,(R u70 Z1947 70),(R u127 Z2846 127)⟩,⟨⟨(R u7 Z695 7),Z4061,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1462,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u127 Z3300 127)⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨Z903,(R Z4150 u124 124),Z903,Z903⟩,Z1627,Z2583⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R Z3934 u124 124),(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u6 Z1076 6),Z1812,Z2760⟩,⟨⟨Z569,Z4008,Z569,Z569⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u71 Z1999 71),Z2892⟩,⟨⟨Z739,Z4079,Z739,Z739⟩,Z1494,(R (R Z2326 u110 110) u125 125),Z3352⟩⟩,⟨⟨⟨Z189,Z3818,Z189,Z189⟩,Z957,(R u65 Z1673 65),Z2649⟩,⟨⟨Z443,Z3955,Z443,Z443⟩,(R u7 Z1118 7),Z1847,Z2785⟩,⟨⟨Z610,Z4027,Z610,Z610⟩,Z1376,Z2034,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z778,(R Z4096 u115 115),Z778,Z778⟩,Z1517,Z2346,Z3390⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3900,(R u70 Z279 70),(R u70 Z279 70)⟩,Z997,Z1721,Z2665⟩,⟨⟨Z478,Z3972,Z478,Z478⟩,Z1158,Z1892,Z2805⟩,⟨⟨(R u6 Z647 6),Z4044,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1394,Z2117,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4114,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1536,Z2412,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z4136,Z882,Z882⟩,(R (R Z1609 u64 64) u160 160),(R Z2484 u110 110)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3922,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1048,Z1758,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z3996 u107 107),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1207,(R u7 Z1965 7),Z2862⟩,⟨⟨(R u7 Z706 7),(R Z4066 u91 91),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1479 u89 89) u125 125),Z2267,Z3310⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,(R (R Z4155 u115 115) u124 124),Z911,Z911⟩,Z1634,(R Z2590 u113 113)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3941,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1091 70),(R (R Z1825 u44 44) u164 164),Z2767⟩,⟨⟨Z576,Z4012,Z576,Z576⟩,Z1312,(R u71 Z2004 71),Z2898⟩,⟨⟨Z751,Z4083,Z751,Z751⟩,Z1500,Z2331,Z3359⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3825,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z975 u148 148),Z1695,Z2653⟩,⟨⟨Z453,(R Z3959 u107 107),Z453,Z453⟩,(R u7 Z1129 7),Z1851,Z2790⟩,⟨⟨Z618,Z4032,Z618,Z618⟩,Z1380,Z2042,(R (R u61 Z3129 61) u63 63)⟩,⟨⟨Z787,Z4100,Z787,Z787⟩,Z1522,Z2382,Z3417⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3904,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1001,Z1727,Z2686⟩,⟨⟨Z486,Z3976,Z486,Z486⟩,Z1172,Z1905,Z2810⟩,⟨⟨(R u6 Z653 6),Z4049,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u127 (R u123 Z3244 123) 127)⟩,⟨⟨Z849,Z4118,Z849,Z849⟩,Z1545,(R u127 Z2424 127),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3505,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,(R Z4124 u107 107),Z858,Z858⟩,(R u127 Z1564 127),Z2444⟩,⟨⟨(R u71 Z301 71),(R Z3910 u91 91),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1025 u5 5),Z1741,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z496,(R Z3985 u91 91),Z496,Z496⟩,Z1184,(R u6 Z1923 6),(R Z2830 u63 63)⟩,⟨⟨(R u70 Z673 70),Z4054,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1426 u91 91) u124 124),(R (R (R Z2166 u105 105) u110 110) u122 122),(R u127 (R u123 Z3256 123) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3633,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z4142,Z894,Z894⟩,Z1616,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3927 u115 115),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1057,Z1773,Z2753⟩,⟨⟨Z561,Z4001,Z561,Z561⟩,Z1215,(R u7 Z1976 7),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z723 71),(R (R Z4071 u91 91) u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,Z2276,Z3320⟩⟩,⟨⟨⟨Z141,Z3743,Z141,Z141⟩,⟨Z925,(R Z4162 u124 124),Z925,Z925⟩,Z1639,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z428,Z3948,Z428,Z428⟩,(R u70 Z1100 70),Z1837,Z2777⟩,⟨⟨Z586,Z4019,Z586,Z586⟩,(R Z1321 u122 122),Z2017,Z2907⟩,⟨⟨Z761,Z4088,Z761,Z761⟩,Z1509,Z2336,Z3378⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3868,(R u70 Z272 70),(R u70 Z272 70)⟩,Z984,Z1704,Z2658⟩,⟨⟨Z463,Z3965,Z463,Z463⟩,(R u71 Z1146 71),Z1880,Z2796⟩,⟨⟨(R Z628 u69 69),Z4037,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1386,Z2051,Z3178⟩,⟨⟨(R u1 Z795 1),Z4106,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1529,Z2389,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,(R Z4128 u107 107),Z868,Z868⟩,(R u127 Z1576 127),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z309 71),Z3914,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1034,Z1746,(R u61 Z2714 61)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3989,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1193,(R u70 Z1938 70),Z2836⟩,⟨⟨(R u7 Z688 7),Z4058,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1449 u25 25) u157 157),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3642,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,(R Z4147 u115 115),Z898,Z898⟩,Z1622,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z370 1),Z3931,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1071 6),Z1799,Z2757⟩,⟨⟨Z565,Z4005,Z565,Z565⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u71 Z1993 71),Z2887⟩,⟨⟨(R u71 Z730 71),(R Z4075 u91 91),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3327⟩⟩,⟨⟨⟨Z164,Z3757,Z164,Z164⟩,Z951,(R u1 Z1653 1),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z437,Z3952,Z437,Z437⟩,Z1110,Z1841,Z2782⟩,⟨⟨(R Z602 u5 5),Z4024,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2025,Z2911⟩,⟨⟨Z772,Z4093,Z772,Z772⟩,Z1513,Z2342,Z3385⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3896,(R u70 Z276 70),(R u70 Z276 70)⟩,Z990,Z1715,Z2662⟩,⟨⟨Z472,Z3969,Z472,Z472⟩,(R u71 Z1153 71),Z1886,Z2802⟩,⟨⟨(R u6 Z635 6),Z4041,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,Z2061,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),(R Z4110 u124 124),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1533,(R Z2408 u63 63),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z876,Z4133,Z876,Z876⟩,Z1590,Z2480⟩,⟨⟨(R u71 Z313 71),(R Z3919 u107 107),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1041,Z1752,Z2730⟩,⟨⟨Z532,Z3993,Z532,Z532⟩,Z1200,(R u70 Z1950 70),(R u127 Z2847 127)⟩,⟨⟨(R u7 Z697 7),(R Z4063 u91 91),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,Z2260,Z3304⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3651,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z905,Z4151,Z905,Z905⟩,Z1628,Z2586⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1077 6),(R (R Z1820 u44 44) u164 164),Z2764⟩,⟨⟨Z573,(R Z4009 u124 124),Z573,Z573⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2000 71),Z2895⟩,⟨⟨Z745,(R Z4080 u107 107),Z745,Z745⟩,Z1496,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3353⟩⟩,⟨⟨⟨Z190,Z3820,Z190,Z190⟩,Z958,(R u65 Z1679 65),Z2650⟩,⟨⟨Z448,Z3956,Z448,Z448⟩,(R u7 Z1120 7),Z1848,Z2786⟩,⟨⟨Z612,Z4028,Z612,Z612⟩,Z1377,Z2035,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z781,Z4097,Z781,Z781⟩,Z1518,Z2348,Z3412⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3901,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z998,Z1722,Z2666⟩,⟨⟨Z480,(R Z3973 u124 124),Z480,Z480⟩,Z1163,Z1895,Z2806⟩,⟨⟨(R u6 Z648 6),(R Z4045 u124 124),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,Z2135,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z845,Z4115,Z845,Z845⟩,Z1537,(R u127 Z2416 127),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3610,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,(R Z4137 u124 124),Z884,Z884⟩,(R (R Z1610 u64 64) u160 160),(R Z2485 u110 110)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3923,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1051 u69 69),Z1760,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3997,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1210,(R u7 Z1967 7),Z2863⟩,⟨⟨(R u71 Z714 71),(R (R Z4067 u91 91) u107 107),(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2270 u107 107) u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,(R Z4156 u115 115),Z913,Z913⟩,Z1635,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z421,Z3942,Z421,Z421⟩,(R u70 Z1093 70),Z1828,Z2768⟩,⟨⟨Z577,Z4015,Z577,Z577⟩,(R (R Z1317 u89 89) u122 122),Z2005,Z2902⟩,⟨⟨Z752,(R Z4084 u115 115),Z752,Z752⟩,Z1502,Z2332,Z3372⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3854,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z976 u148 148),Z1696,Z2654⟩,⟨⟨Z454,(R Z3960 u107 107),Z454,Z454⟩,(R u7 Z1130 7),Z1852,Z2791⟩,⟨⟨Z619,(R Z4033 u91 91),Z619,Z619⟩,Z1381,Z2043,Z3158⟩,⟨⟨Z789,Z4102,Z789,Z789⟩,Z1523,Z2383,Z3420⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3906,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1002,Z1730,Z2689⟩,⟨⟨Z487,Z3980,Z487,Z487⟩,Z1174,(R u6 Z1912 6),Z2812⟩,⟨⟨(R u70 Z661 70),Z4050,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u127 Z3245 127)⟩,⟨⟨Z850,Z4119,Z850,Z850⟩,Z1546,(R Z2430 u107 107),Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,(R Z4125 u107 107),Z860,Z860⟩,(R u127 Z1569 127),Z2450⟩,⟨⟨(R u71 Z302 71),Z3911,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1027 u5 5),Z1742,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z500,(R Z3986 u91 91),Z500,Z500⟩,Z1186,(R u6 Z1924 6),(R Z2832 u63 63)⟩,⟨⟨(R u70 Z676 70),Z4055,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R (R Z2167 u105 105) u122 122),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3635,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z4143,Z895,Z895⟩,Z1617,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3928 u115 115),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1060 6),(R (R Z1796 u107 107) u115 115),Z2754⟩,⟨⟨Z562,Z4002,Z562,Z562⟩,Z1269,(R u7 Z1977 7),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z726 71),(R Z4072 u91 91),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,(R u61 Z2279 61),Z3321⟩⟩,⟨⟨⟨Z161,Z3749,Z161,Z161⟩,⟨(R (R Z948 u91 91) u115 115),Z4163,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,Z1640,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z431,(R Z3949 u91 91),Z431,Z431⟩,(R u70 Z1102 70),Z1838,Z2778⟩,⟨⟨Z587,Z4021,Z587,Z587⟩,Z1339,Z2019,Z2908⟩,⟨⟨Z766,Z4090,Z766,Z766⟩,Z1510,Z2337,Z3380⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3870,(R u70 Z273 70),(R u70 Z273 70)⟩,Z985,Z1705,Z2659⟩,⟨⟨Z466,Z3966,Z466,Z466⟩,(R u71 Z1148 71),Z1881,Z2797⟩,⟨⟨(R Z630 u69 69),(R Z4038 u107 107),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1387,Z2054,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u1 Z798 1),(R Z4107 u115 115),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1530,Z2393,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z872,(R (R Z4129 u107 107) u124 124),Z872,Z872⟩,(R Z1581 u91 91),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z310 71),Z3916,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1035,Z1748,(R u61 Z2715 61)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3990,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1194,(R u70 Z1941 70),(R u127 Z2840 127)⟩,⟨⟨(R u7 Z691 7),Z4059,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1456,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3644,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z4148,Z900,Z900⟩,Z1623,Z2579⟩,⟨⟨(R u1 Z373 1),Z3932,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1073 6),Z1800,Z2758⟩,⟨⟨Z566,Z4006,Z566,Z566⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u71 Z1994 71),Z2890⟩,⟨⟨(R u71 Z732 71),Z4077,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1492,(R (R Z2324 u105 105) u110 110),Z3328⟩⟩,⟨⟨⟨Z187,Z3816,Z187,Z187⟩,Z952,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2647⟩,⟨⟨Z440,Z3953,Z440,Z440⟩,(R u7 Z1113 7),Z1842,Z2783⟩,⟨⟨(R Z604 u5 5),Z4025,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1347 u59 59) u155 155),Z2028,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z775,Z4094,Z775,Z775⟩,Z1514,Z2343,Z3386⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3897,(R u70 Z277 70),(R u70 Z277 70)⟩,Z992,Z1716,Z2663⟩,⟨⟨Z474,Z3970,Z474,Z474⟩,(R u71 Z1155 71),Z1889,Z2803⟩,⟨⟨(R u6 Z638 6),(R Z4042 u115 115),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,Z2062,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4111,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2410,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z878,(R Z4134 u115 115),Z878,Z878⟩,Z1595,(R Z2482 u110 110)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3920 u107 107),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1043,Z1754,Z2736⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3994,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1202,(R Z1952 u110 110),(R Z2855 u115 115)⟩,⟨⟨(R u7 Z703 7),(R Z4064 u91 91),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1476 u89 89) u125 125),Z2262,Z3305⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3661,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z4153 u115 115),Z907,Z907⟩,Z1629,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1086 70),(R (R Z1823 u44 44) u164 164),Z2765⟩,⟨⟨Z574,(R Z4010 u124 124),Z574,Z574⟩,Z1307,(R u71 Z2002 71),Z2896⟩,⟨⟨Z746,Z4081,Z746,Z746⟩,Z1497,(R (R Z2328 u105 105) u125 125),Z3355⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3823,(R u6 Z255 6),(R u6 Z255 6)⟩,Z963,(R (R Z1687 u105 105) u113 113),Z2651⟩,⟨⟨Z450,Z3957,Z450,Z450⟩,(R u7 Z1122 7),Z1849,Z2787⟩,⟨⟨Z613,(R Z4029 u124 124),Z613,Z613⟩,Z1378,Z2038,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z784,Z4098,Z784,Z784⟩,Z1519,Z2351,Z3413⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,Z999,Z1724,Z2667⟩,⟨⟨Z481,(R Z3974 u124 124),Z481,Z481⟩,Z1168,(R Z1900 u69 69),Z2807⟩,⟨⟨(R u6 Z650 6),Z4046,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1412,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u127 (R u123 Z3242 123) 127)⟩,⟨⟨Z846,Z4116,Z846,Z846⟩,Z1539,(R u127 Z2418 127),Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3611,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z886,Z4138,Z886,Z886⟩,(R (R Z1612 u64 64) u160 160),(R Z2487 u110 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3924,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1053 u69 69),Z1763,(R Z2750 u125 125)⟩,⟨⟨Z554,Z3998,Z554,Z554⟩,Z1212,(R u7 Z1968 7),Z2869⟩,⟨⟨(R u71 Z717 71),(R Z4068 u91 91),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R (R Z2272 u107 107) u124 124),Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z4158,Z916,Z916⟩,Z1636,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z424,Z3944,Z424,Z424⟩,(R u70 Z1095 70),Z1831,Z2770⟩,⟨⟨Z578,Z4016,Z578,Z578⟩,(R (R Z1318 u89 89) u122 122),Z2011,Z2903⟩,⟨⟨Z755,Z4085,Z755,Z755⟩,Z1505,Z2333,Z3373⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3865,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z977 u148 148),Z1698,Z2655⟩,⟨⟨Z457,Z3962,Z457,Z457⟩,(R u71 Z1139 71),(R Z1874 u5 5),Z2792⟩,⟨⟨Z622,Z4034,Z622,Z622⟩,Z1382,Z2045,(R u61 Z3166 61)⟩,⟨⟨Z790,(R Z4103 u107 107),Z790,Z790⟩,Z1525,Z2384,Z3424⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3907,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1003,Z1731,Z2692⟩,⟨⟨Z490,Z3982,Z490,Z490⟩,Z1176,(R u6 Z1918 6),Z2813⟩,⟨⟨(R u70 Z664 70),Z4051,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1423 u91 91) u124 124),Z2158,(R u127 Z3247 127)⟩,⟨⟨Z852,(R Z4120 u124 124),Z852,Z852⟩,(R Z1558 u63 63),Z2435,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,(R (R Z4126 u107 107) u115 115),Z863,Z863⟩,(R u127 Z1570 127),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z303 71),Z3912,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1028 u5 5),Z1744,Z2700⟩,⟨⟨Z501,Z3987,Z501,Z501⟩,Z1190,(R u6 Z1925 6),(R u127 Z2834 127)⟩,⟨⟨(R Z682 u110 110),Z4056,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u61 Z1432 61),(R (R (R Z2168 u105 105) u110 110) u122 122),(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3639,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,(R Z4144 u124 124),Z896,Z896⟩,Z1620,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3929,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1063 6),(R (R Z1797 u107 107) u115 115),Z2755⟩,⟨⟨Z563,(R Z4003 u115 115),Z563,Z563⟩,Z1280,(R u7 Z1978 7),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z727 71),(R Z4073 u91 91),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R (R Z2298 u41 41) u173 173),Z3323⟩⟩,⟨⟨⟨Z162,Z3754,Z162,Z162⟩,⟨(R (R Z949 u91 91) u115 115),(R Z4165 u124 124),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u1 Z1644 1),(R (R Z2617 u49 49) u179 179)⟩,⟨⟨Z433,(R Z3950 u91 91),Z433,Z433⟩,(R u70 Z1103 70),Z1839,Z2780⟩,⟨⟨Z592,(R Z4022 u107 107),Z592,Z592⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2022,Z2909⟩,⟨⟨Z768,Z4091,Z768,Z768⟩,Z1511,Z2340,Z3382⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3871,(R u70 Z274 70),(R u70 Z274 70)⟩,Z986,Z1707,Z2660⟩,⟨⟨Z468,(R Z3967 u115 115),Z468,Z468⟩,(R u71 Z1150 71),Z1883,Z2800⟩,⟨⟨(R Z631 u69 69),Z4039,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1388,Z2059,Z3199⟩,⟨⟨(R u1 Z804 1),Z4108,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1531,Z2395,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R Z4130 u107 107),Z873,Z873⟩,Z1587,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3917,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1037,Z1749,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z527,Z3991,Z527,Z527⟩,Z1196,(R u70 Z1944 70),(R u127 Z2841 127)⟩,⟨⟨(R u7 Z694 7),(R Z4060 u124 124),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1457,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3645,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z4149,Z902,Z902⟩,Z1626,Z2580⟩,⟨⟨(R u1 Z379 1),(R Z3933 u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1074 6),Z1803,Z2759⟩,⟨⟨Z568,Z4007,Z568,Z568⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z1997 71),Z2891⟩,⟨⟨Z735,Z4078,Z735,Z735⟩,Z1493,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3351⟩⟩,⟨⟨⟨Z188,Z3817,Z188,Z188⟩,Z954,(R u65 Z1670 65),Z2648⟩,⟨⟨Z442,Z3954,Z442,Z442⟩,(R u7 Z1116 7),Z1846,Z2784⟩,⟨⟨Z609,(R Z4026 u115 115),Z609,Z609⟩,Z1375,Z2033,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z777,Z4095,Z777,Z777⟩,Z1516,Z2345,Z3388⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3898,(R u70 Z278 70),(R u70 Z278 70)⟩,Z996,Z1720,Z2664⟩,⟨⟨Z477,Z3971,Z477,Z477⟩,(R u71 Z1156 71),Z1890,Z2804⟩,⟨⟨(R u6 Z644 6),Z4043,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1393,Z2063,(R (R Z3208 u110 110) u125 125)⟩,⟨⟨(R u65 Z830 65),(R Z4113 u107 107),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1535,(R u127 Z2411 127),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3599,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z880,Z4135,Z880,Z880⟩,Z1601,(R Z2483 u110 110)⟩,⟨⟨Z315,Z3921,Z315,Z315⟩,Z1045,Z1757,Z2742⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z3995 u107 107),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1204,Z1958,Z2859⟩,⟨⟨(R u7 Z704 7),(R Z4065 u91 91),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1477 u89 89) u125 125),Z2264,Z3306⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,(R Z4154 u115 115),Z909,Z909⟩,Z1633,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z405 65),Z3940,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1089 70),(R (R Z1824 u44 44) u164 164),Z2766⟩,⟨⟨Z575,Z4011,Z575,Z575⟩,Z1309,(R u71 Z2003 71),Z2897⟩,⟨⟨Z749,Z4082,Z749,Z749⟩,Z1499,Z2330,Z3357⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3824,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z973 u148 148),Z1693,Z2652⟩,⟨⟨Z451,Z3958,Z451,Z451⟩,(R u7 Z1127 7),Z1850,Z2788⟩,⟨⟨Z616,Z4030,Z616,Z616⟩,Z1379,Z2040,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z786,(R Z4099 u124 124),Z786,Z786⟩,Z1520,Z2353,Z3415⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3903,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1000,Z1725,Z2685⟩,⟨⟨Z484,Z3975,Z484,Z484⟩,Z1170,(R Z1901 u69 69),Z2809⟩,⟨⟨(R u6 Z651 6),(R Z4048 u91 91),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1413,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u127 (R u123 Z3243 123) 127)⟩,⟨⟨Z847,(R Z4117 u115 115),Z847,Z847⟩,Z1540,(R u127 Z2422 127),Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z889,Z4140,Z889,Z889⟩,(R (R Z1613 u64 64) u160 160),Z2541⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3925,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1054 u69 69),Z1768,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z557,Z3999,Z557,Z557⟩,Z1213,(R u7 Z1971 7),Z2875⟩,⟨⟨(R u71 Z720 71),(R Z4069 u91 91),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R (R Z2273 u107 107) u124 124),Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,(R Z4159 u124 124),Z919,Z919⟩,Z1637,Z2604⟩,⟨⟨Z425,Z3946,Z425,Z425⟩,(R u70 Z1097 70),Z1833,Z2771⟩,⟨⟨Z579,(R Z4017 u91 91),Z579,Z579⟩,(R (R Z1319 u89 89) u122 122),Z2013,Z2904⟩,⟨⟨Z758,Z4086,Z758,Z758⟩,Z1506,Z2334,Z3375⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z981,Z1699,Z2656⟩,⟨⟨Z459,Z3963,Z459,Z459⟩,(R u71 Z1142 71),(R Z1875 u5 5),Z2793⟩,⟨⟨Z625,Z4035,Z625,Z625⟩,Z1384,Z2048,(R u61 Z3167 61)⟩,⟨⟨Z791,Z4104,Z791,Z791⟩,Z1526,Z2386,Z3425⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3908,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1004,Z1733,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨Z493,Z3983,Z493,Z493⟩,Z1178,(R u6 Z1920 6),Z2818⟩,⟨⟨(R u70 Z667 70),Z4052,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1424 u91 91) u124 124),(R (R (R Z2164 u105 105) u110 110) u122 122),(R u127 (R u123 Z3254 123) 127)⟩,⟨⟨Z854,Z4121,Z854,Z854⟩,(R Z1560 u63 63),Z2437,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
