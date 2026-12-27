import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2293230 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (node (lf 94569074278532) (lf 15436226662) (lf 94569074278532) (lf 94569074278532)) (lf 7084410014100092207262) (lf 1843297)) (node (node (lf 385055) (lf 3227975) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 128655075131446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 57731139051561)) (node (node (lf 118209782210711) (lf 3506547) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405331) (lf 1966180) (lf 3691405331) (lf 3691405331)) (lf 14027448519) (lf 131407411994831)) (node (node (lf 4228128799) (lf 1089656) (lf 4228128799) (lf 4228128799)) (lf 104466222637226) (lf 12765570287955624935450) (lf 140203706269886))) (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 10201137176) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421873) (lf 9445746397716005126304)) (node (node (lf 401425) (lf 3408215) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 139650460008506) (lf 15906218155) (lf 15906218155)) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 828746454143238280) (lf 3473789) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437233557518980268054) (lf 1015928) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 132506252353741) (lf 141303419347177)) (node (node (lf 14966579351) (lf 12483354682) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 68725718605901) (lf 141304358772929))) (node (node (node (lf 1122439) (lf 3359031) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 117659019165736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602263833815416992) (lf 59930430971941)) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 15435874376) (lf 7449600047) (lf 7449600047)) (lf 5436448843) (lf 68726792478797)) (node (node (lf 120409073885339) (lf 139269) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023607) (lf 5839052823) (lf 811091)) (node (node (lf 123708011454623) (lf 15704580202) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956091) (lf 53332690034767) (lf 3449251))) (node (node (node (lf 1286289) (lf 3277119) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 15033172020) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 128108608413863)) (node (node (lf 30238247673875) (lf 3391851) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849709) (lf 14630551642) (lf 132503030849709) (lf 132503030849709)) (lf 14832738501) (lf 69826438324303)) (node (node (lf 6241361941) (lf 1089608) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 8120967241) (lf 70927023595583)) (node (node (lf 6644129827) (lf 12215001142) (lf 6644129827) (lf 6644129827)) (lf 106115691405495) (lf 123710025195679) (lf 3260687)))) (node (node (node (node (lf 286739) (lf 3391779) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 1966225) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588483047582) (lf 6510321697)) (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 139650191573046) (lf 3020251173) (lf 3020251173)) (lf 1035941177349128326) (lf 16108036326)) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 128658296356966) (lf 29140480991253) (lf 29140480991253)) (lf 14966972619) (lf 140203773452495)) (node (node (lf 6375596059) (lf 17046741118) (lf 6375596059) (lf 6375596059)) (lf 104466155389082) (lf 122610379350171) (lf 70927023841345))) (node (node (node (lf 172037) (lf 3260715) (lf 172037) (lf 172037)) (node (lf 100617059360931) (lf 10201366552) (lf 100617059360931) (lf 100617059360931)) (lf 106115691323553) (lf 7181475939)) (node (node (lf 1450129) (lf 3391835) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 123158187999296) (lf 15906349229) (lf 15906349229)) (lf 129206509478091) (lf 13355938164155175485482)) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (lf 104465954168998) (lf 6107619411) (lf 141303419347121)) (node (node (lf 53328528793629) (lf 1105992) (lf 53328528793629) (lf 53328528793629)) (lf 95507501207548606221221916) (lf 12839366271999406604316) (lf 141304291655872))) (node (node (node (lf 1122313) (lf 3522871) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 5570601027) (lf 13134568224772871192612)) (node (node (lf 1220629) (lf 3375461) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 1015880) (lf 11745452199) (lf 11745452199)) (lf 7315529805) (lf 13429720636300764741676)) (node (node (lf 120409073868947) (lf 10201636888) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 122609976533143) (lf 70926621024313)) (node (node (lf 123708011454617) (lf 1106040) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956079) (lf 69825498701903) (lf 3211529))) (node (node (node (lf 1417349) (lf 3408193) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 1966132) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11953940559313576148996) (lf 1071984270166769830)) (node (node (lf 47832446984211) (lf 3309933) (lf 47832446984211) (lf 47832446984211)) (node (lf 106114751766697) (lf 14630715482) (lf 106114751766697) (lf 106114751766697)) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 101717040758936) (lf 1549291054145536024) (lf 1720445434923302974)) (node (node (lf 93469629776035) (lf 12886089792) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372719) (lf 140202833862863) (lf 3522835)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 1187964) (lf 56628003266595) (lf 56628003266595)) (lf 35738356260897) (lf 141302345490641)) (node (node (lf 1695879) (lf 3490127) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 119859250413626) (lf 4094042157) (lf 4094042157)) (lf 7047028805) (lf 61030211084363)) (node (node (lf 18143619751945) (lf 3506553) (lf 18143619751945) (lf 18143619751945)) (node (lf 11363446580124630417428) (lf 139653412798566) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 10805829787) (lf 10201653272) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 999920078253801626) (lf 70926889590881))) (node (node (node (lf 1220741) (lf 3244337) (lf 1220741) (lf 1220741)) (node (lf 6715398561535624495238) (lf 10201530392) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557171361) (lf 6913024067)) (node (node (lf 1812111379) (lf 3195229) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 16107700288) (lf 3288719399) (lf 3288719399)) (lf 120410416439491) (lf 130857723322538)) (node (node (lf 50031738707987) (lf 3506559) (lf 50031738707987) (lf 50031738707987)) (lf 104465886920854) (lf 6107586579) (lf 132506789224625)) (node (node (lf 53328528777241) (lf 14630838362) (lf 53328528777241) (lf 53328528777241)) (lf 105565801365676) (lf 123709890977949) (lf 3195139))) (node (node (node (lf 756683911430455428) (lf 3391803) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 11275305000) (lf 128104447385737) (lf 128104447385737)) (lf 5570650179) (lf 56631493189671)) (node (node (lf 10182728842672787832836) (lf 3539301) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16040452263) (lf 14362116182) (lf 16040452263) (lf 16040452263)) (lf 100344827939109294114947140) (lf 131957302051020)) (node (node (lf 2214830107) (lf 1089588) (lf 2214830107) (lf 2214830107)) (lf 66524279119897) (lf 122060220711062) (lf 68726792364093)) (node (node (lf 1335331) (lf 17046757502) (lf 1335331) (lf 1335331)) (lf 69823216705591) (lf 69825364451359) (lf 3195149))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 102266795671606) (lf 102815948431523) (lf 102815948431523)) (lf 56629748359235) (lf 66527500755045)) (node (node (lf 100615582834835) (lf 3285391) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 126458870415456) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5302214727) (lf 132507192090831)) (node (node (lf 12684894365) (lf 1089636) (lf 12684894365) (lf 12684894365)) (lf 11584834534455804051498) (lf 52233044189259) (lf 141304358887615)) (node (node (lf 29140078370853) (lf 14362484822) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 122610245099679) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 10200973336) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96718788228421268288241712) (lf 123709890896033)) (node (node (lf 927837191354318982) (lf 3227987) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 128655343566906) (lf 7315365933) (lf 7315365933)) (lf 1663051) (lf 59930564976683)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638441930791) (lf 139653681234026) (lf 34638441930791) (lf 34638441930791)) (lf 53331750395977) (lf 141303419363561)) (node (node (lf 10671579287) (lf 1105972) (lf 10671579287) (lf 10671579287)) (lf 68723570860061) (lf 1810525) (lf 14167680482238421270592))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 100066832859176) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595545776) (lf 106993846205060452603936802)) (node (node (lf 5570224147) (lf 3318163) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 14362001480) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 1941613)) (node (node (lf 102815008792731) (lf 3244417) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 14765555860) (lf 8892402629997261095088)) (node (node (lf 87046200935750735069642768) (lf 1106020) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 15101304989) (lf 3293443))) (node (node (node (lf 368669) (lf 3277117) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 12885426228) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624713411) (lf 13208364209916567142438)) (node (node (lf 10537312403) (lf 3457383) (lf 10537312403) (lf 10537312403)) (node (lf 35737416605737) (lf 14362280022) (lf 35737416605737) (lf 35737416605737)) (lf 15906480331) (lf 1957999)) (node (node (lf 2214830101) (lf 12483338298) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 6510272537) (lf 1711436585126035516)) (node (node (lf 6644080675) (lf 11275477032) (lf 6644080675) (lf 6644080675)) (lf 69823216672799) (lf 105785658228184424395685918) (lf 3326221))) (node (node (node (lf 647185) (lf 3195205) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 119858981978166) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 66527500754985)) (node (node (lf 118209782161559) (lf 3359091) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187619) (lf 15033401440) (lf 3557187619) (lf 3557187619)) (lf 7449731143) (lf 132507192058031)) (node (node (lf 8117414157133615939732) (lf 15704563818) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834533905444192282) (lf 52232909905995) (lf 140754603065534)) (node (node (lf 88253503491431971867082756) (lf 15033573472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 140202699579551) (lf 3195163))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 155655) (lf 155655)) (node (lf 94569275629700) (lf 15704342545) (lf 94569275629700) (lf 94569275629700)) (lf 9371810785588751548590) (lf 6510338141)) (node (node (lf 647199) (lf 3408201) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 16107618358) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023044291) (lf 66527500509225)) (node (node (lf 6715326495144419672198) (lf 3539315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840787) (lf 983140) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 131407411994799)) (node (node (lf 6375612447) (lf 1015813) (lf 6375612447) (lf 6375612447)) (lf 104466222637210) (lf 12765561280206010400794) (lf 2105473))) (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 117657945423896) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389105) (lf 1153045214564843680)) (node (node (lf 663569) (lf 3424599) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 12885491776) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 828750302635278472) (lf 3506557) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437260579666835849238) (lf 17046683768) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1008921229322190992) (lf 132507057856721)) (node (node (lf 14966841503) (lf 12885426183) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 68725718605853) (lf 141303419248833))) (node (node (node (lf 1237127) (lf 3408183) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 119858042454056) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1597507) (lf 13134568226422340206660)) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 15704342600) (lf 11879702699) (lf 11879702699)) (lf 5167996997) (lf 68726792478765)) (node (node (lf 102815008776339) (lf 1187845) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 52232641470535) (lf 811059)) (node (node (lf 106113677893785) (lf 1966087) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211759) (lf 69825498701915) (lf 3482023))) (node (node (node (lf 1417361) (lf 3309887) (lf 1417361) (lf 1417361)) (node (lf 58827831894059) (lf 819252) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150531) (lf 131407143297191)) (node (node (lf 30238650343447) (lf 3441003) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751783081) (lf 126458467762266) (lf 106114751783081) (lf 106114751783081)) (lf 15906480325) (lf 69826438324271)) (node (node (lf 6241624093) (lf 14362001413) (lf 6241624093) (lf 6241624093)) (lf 106115288604825) (lf 6510157849) (lf 69826438225983)) (node (node (lf 87650737709102135901454371) (lf 12482723857) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405487) (lf 123710025162959) (lf 3293455)))) (node (node (node (node (lf 548883) (lf 3424547) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 983057) (lf 30239724216359) (lf 30239724216359)) (lf 9371806279240076607646) (lf 106390194929471084095471648)) (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 105565599039546) (lf 4094009387) (lf 4094009387)) (lf 4899528773) (lf 15638249640)) (node (node (lf 18143619768341) (lf 3424633) (lf 18143619768341) (lf 18143619768341)) (node (lf 33538930286629) (lf 16108011622) (lf 33538930286629) (lf 33538930286629)) (lf 16040714443) (lf 140203773452463)) (node (node (lf 4228112407) (lf 139271) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 121510733373595) (lf 70927023808609))) (node (node (node (lf 303109) (lf 3309867) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 126454038577176) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744817) (lf 6778806339)) (node (node (lf 1712273) (lf 3440987) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 12885721152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (lf 104465954168982) (lf 5839151171) (lf 132507057660081)) (node (node (lf 35736342749209) (lf 14362001415) (lf 35736342749209) (lf 35736342749209)) (lf 95509714830349899919622172) (lf 12839492374438441746460) (lf 141303352131776))) (node (node (node (lf 40134926082057) (lf 3211577) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 128654135607336) (lf 128104447402121) (lf 128104447402121)) (lf 6644342851) (lf 13134568226422339960868)) (node (node (lf 29138736029715) (lf 3391845) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 17046683720) (lf 12819226795) (lf 12819226795)) (lf 6241755205) (lf 13429788191944845393964)) (node (node (lf 837756402579759250) (lf 11274616837) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023605) (lf 14899929286) (lf 1693423836756508728)) (node (node (lf 7084274890716363292816) (lf 1015815) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956063) (lf 69825498701855) (lf 3227913))) (node (node (node (lf 1679493) (lf 3440961) (lf 1679493) (lf 1679493)) (node (lf 10994736881380318609451) (lf 983092) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13758931139) (lf 127558852591782)) (node (node (lf 47832447049751) (lf 3342701) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833321) (lf 14630748250) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 13503584176538449985582)) (node (node (lf 12684861595) (lf 15033171973) (lf 12684861595) (lf 12684861595)) (lf 105565532782744) (lf 1549304248285069336) (lf 14093889002892771967038)) (node (node (lf 1351717) (lf 589841) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 140202833862815) (lf 3178773)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 17046683665) (lf 56628540137507) (lf 56628540137507)) (lf 70922862583865) (lf 123710025113761)) (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 123157785346106) (lf 7315267629) (lf 7315267629)) (lf 4899512329) (lf 61030211084331)) (node (node (lf 2214797333) (lf 3539321) (lf 2214797333) (lf 2214797333)) (node (lf 11363464594523139899412) (lf 16108044394) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8781650092566125297862) (lf 132507192107241)) (node (node (lf 10805829783) (lf 11274616839) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 122060556427418) (lf 70926889590849))) (node (node (node (lf 1351813) (lf 3260721) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 10201563160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197728441) (lf 6913024035)) (node (node (lf 3422724115) (lf 3244381) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 12885884992) (lf 4228259887) (lf 4228259887)) (lf 129206509461699) (lf 1071986469458493610)) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 12470404365078690807826) (lf 141303419117745)) (node (node (lf 53330676293661) (lf 15033171975) (lf 53330676293661) (lf 53330676293661)) (lf 105565801365660) (lf 14832853197) (lf 3219847))) (node (node (node (lf 237585) (lf 3440955) (lf 237585) (lf 237585)) (node (lf 128105521225897) (lf 139649252048936) (lf 128105521225897) (lf 128105521225897)) (lf 6644392003) (lf 13208364209916567371846)) (node (node (lf 10182836931263069331460) (lf 3359079) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 16040583343) (lf 126458199326806) (lf 16040583343) (lf 16040583343)) (lf 14027432139) (lf 131957302050988)) (node (node (lf 1946378261) (lf 12214255621) (lf 1946378261) (lf 1946378261)) (lf 35737953443865) (lf 122060220711062) (lf 1711438235534458972)) (node (node (lf 2617548835) (lf 10200743953) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 69825364418639) (lf 3244301))) (node (node (node (lf 918828892453732484) (lf 3457347) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 105565330604086) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 57731273498697)) (node (node (lf 118207768879251) (lf 3309935) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 128657893703776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 6375989323) (lf 132507192090799)) (node (node (lf 14832378013) (lf 15435874309) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051482) (lf 52233044189211) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 14630469649) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 140202699612367) (lf 3211543)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 100065759117336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 96718788228421268288241696) (lf 1153045214564942032)) (node (node (lf 1187857) (lf 3277139) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 16107651130) (lf 11879686315) (lf 11879686315)) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 88520954929289) (lf 3391869) (lf 88520954929289) (lf 88520954929289)) (node (lf 31339772698647) (lf 1966200) (lf 31339772698647) (lf 31339772698647)) (lf 12396576851988690042896) (lf 132507192074449)) (node (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 53332555817037) (lf 14167680482238152835136))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 89462576903014139050622984) (lf 102265856147496) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602264933595545760) (lf 59930430972003)) (node (node (lf 3422773267) (lf 3342687) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 14630469704) (lf 7449468971) (lf 7449468971)) (lf 1053955576194228418) (lf 68726792478821)) (node (node (lf 120407194837147) (lf 1105925) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 123705863954589) (lf 15435874311) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 1008927827197264028) (lf 3326211))) (node (node (node (lf 630813) (lf 3309885) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 589876) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 13208364209366475784230)) (node (node (lf 10537345173) (lf 3539303) (lf 10537345173) (lf 10537345173)) (node (lf 11215841098488869093392) (lf 14362312790) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432133) (lf 69826438324327)) (node (node (lf 4093911069) (lf 12885426181) (lf 4093911069) (lf 4093911069)) (lf 94300641436780481776779288) (lf 8120885321) (lf 14020102025498287898684)) (node (node (lf 2886000675) (lf 426001) (lf 2886000675) (lf 2886000675)) (lf 96111964126363120197550110) (lf 123710025195735) (lf 3162383))) (node (node (node (lf 253959) (lf 3227973) (lf 253959) (lf 253959)) (node (lf 129205167055019) (lf 123157516910646) (lf 129205167055019) (lf 129205167055019)) (lf 98530627489893313900199942) (lf 57731273269289)) (node (node (lf 100615985488019) (lf 3391859) (lf 100615985488019) (lf 100615985488019)) (node (lf 3557187603) (lf 139653010145376) (lf 3557187603) (lf 3557187603)) (lf 7449862223) (lf 140203907735759)) (node (node (lf 1302559) (lf 1966085) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 52232909905947) (lf 140754602934462)) (node (node (lf 88255274378863047984037892) (lf 819217) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 8265145767599913156766) (lf 3244315))))) (node (node (node (node (node (lf 286727) (lf 3277089) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 15704662122) (lf 1368103) (lf 1368103)) (lf 9371810785588751548574) (lf 6510338129)) (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 12214796342) (lf 1417261) (lf 1417261)) (lf 127008023109831) (lf 13282196222757367775272)) (node (node (lf 7895918115861830975622) (lf 3252619) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834789) (lf 1015908) (lf 33538661834789) (lf 33538661834789)) (lf 16040730831) (lf 140203773485263)) (node (node (lf 2080595991) (lf 1089660) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 70927023841401))) (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 119856968712216) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389089) (lf 1153045214430625952)) (node (node (lf 1187977) (lf 3178841) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 117660629778496) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 13355938164705535279146)) (node (node (lf 828750302635262088) (lf 3539325) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11437260579116744491030) (lf 17046683772) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1080978823360118928) (lf 132507057856689)) (node (node (lf 8191210140627843104918) (lf 12886007872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 68725987057741) (lf 141304291786976))) (node (node (node (lf 1368199) (lf 3424567) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 123156577386536) (lf 128104447402149) (lf 128104447402149)) (lf 4765294659) (lf 13134568226422340206628)) (node (node (lf 10403111059) (lf 3309923) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 1966152) (lf 11879702695) (lf 11879702695)) (lf 6241755211) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 1089553) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 52232641470487) (lf 679987)) (node (node (lf 123705863938201) (lf 1966215) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211743) (lf 53332690034719) (lf 3547567))) (node (node (node (lf 1679505) (lf 3350935) (lf 1679505) (lf 1679505)) (node (lf 58827831861283) (lf 15435874356) (lf 58827831861283) (lf 58827831861283)) (lf 55530505183301) (lf 130857454854342)) (node (node (lf 47832447000599) (lf 3457387) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 128657491050586) (lf 132503030849705) (lf 132503030849705)) (lf 15906611405) (lf 69826438291535)) (node (node (lf 85837127663781805736280084) (lf 14362386518) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105565532897448) (lf 8120967193) (lf 1720445434923434078)) (node (node (lf 11476967587) (lf 12483436602) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 140202833862871) (lf 3326223)))) (node (node (node (node (lf 548899) (lf 3178789) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 1187960) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 141302345490653)) (node (node (lf 1302663) (lf 3457357) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 12482838586) (lf 7315234859) (lf 7315234859)) (lf 40136939708425) (lf 16108036264)) (node (node (lf 1677910037) (lf 3449251) (lf 1677910037) (lf 1677910037)) (node (lf 11363464596172608782372) (lf 15436021862) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 6375596055) (lf 1105937) (lf 6375596055) (lf 6375596055)) (lf 35738222026805) (lf 122610245001371) (lf 70927023808577))) (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 127005875298467) (lf 128653061865496) (lf 127005875298467) (lf 127005875298467)) (lf 141300197744801) (lf 6778806307)) (node (node (lf 1204243) (lf 3490139) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 126456722931776) (lf 1433647) (lf 1433647)) (lf 129206375243971) (lf 130307900137643)) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (lf 101167352037526) (lf 5839151123) (lf 141303419314385)) (node (node (lf 53330676293663) (lf 14362402902) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 15101305051) (lf 3162371))) (node (node (node (lf 79791760533807327459983364) (lf 3277113) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104984289445) (lf 16107503656) (lf 128104984289445) (lf 128104984289445)) (lf 5033746499) (lf 1892455)) (node (node (lf 29139004465171) (lf 3424613) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 7315497029) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 11275378728) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 14899929238) (lf 70926889492573)) (node (node (lf 8264866511433774596240) (lf 1106044) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 34638576148527) (lf 69825364451415) (lf 3293449))) (node (node (node (lf 1417373) (lf 3473729) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 1015860) (lf 102816082665643) (lf 102816082665643)) (lf 112163408068740) (lf 130857387475110)) (node (node (lf 84022336846697872777953286) (lf 3162479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132504104607917) (lf 139652607492186) (lf 132504104607917) (lf 132504104607917)) (lf 6376005711) (lf 132507192090855)) (node (node (lf 14832345243) (lf 15033475168) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 1794139) (lf 1720444884026638398)) (node (node (lf 29139809902627) (lf 1187912) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117047) (lf 122610245099727) (lf 3195157)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 17046839422) (lf 56628540203047) (lf 56628540203047)) (lf 35738221944865) (lf 141302345490593)) (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 12483067962) (lf 4094009381) (lf 4094009381)) (lf 7047028745) (lf 59930565173323)) (node (node (lf 3825410069) (lf 3187075) (lf 3825410069) (lf 3825410069)) (node (lf 11363464596172608667668) (lf 15704457322) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1712209) (lf 141303419363565)) (node (node (lf 12819112095) (lf 11275395112) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 120960977551514) (lf 70926889394241))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 139648178307096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115557105825) (lf 7181459523)) (node (node (lf 5570207763) (lf 3277149) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 12885917760) (lf 7449485359) (lf 7449485359)) (lf 129207314800843) (lf 129758144315562)) (node (node (lf 10404368998033204142098) (lf 3178881) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953558581) (lf 1810629) (lf 9445818464107210014928)) (node (node (lf 53330676293657) (lf 15033491552) (lf 53330676293657) (lf 53330676293657)) (lf 103916332482716) (lf 14832853149) (lf 3227907))) (node (node (node (lf 368657) (lf 3522875) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 12214255668) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97322144410151951708749891) (lf 13208364209916567371814)) (node (node (lf 86321931657363) (lf 3408231) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 128657222615126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980293) (lf 130307833036972)) (node (node (lf 4093878299) (lf 12214902838) (lf 4093878299) (lf 4093878299)) (lf 66524816023593) (lf 6510272585) (lf 1711438235534458940)) (node (node (lf 2885984291) (lf 10201735192) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 69825364418591) (lf 3260685))) (node (node (node (lf 253969) (lf 3490115) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 12214403126) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 57731273498665)) (node (node (lf 100615985504407) (lf 3342703) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 16107962464) (lf 3691421747) (lf 3691421747)) (lf 7449731147) (lf 140203907735783)) (node (node (lf 12684861589) (lf 15436128358) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 51133398278219) (lf 140203773386943)) (node (node (lf 55528894308389) (lf 14630920282) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 140202699612319) (lf 3227927)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 102264782405656) (lf 96218610196643) (lf 96218610196643)) (lf 96718788228421268019740704) (lf 1013431976714698912)) (node (node (lf 139273) (lf 3342675) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 12483231802) (lf 11611234469) (lf 11611234469)) (lf 50033081278531) (lf 61030076604459)) (node (node (lf 720660063086346376) (lf 3416479) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11437260579666835947558) (lf 1966204) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132505178595533) (lf 141303419363537)) (node (node (lf 14966579355) (lf 12214919222) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 68725987057755) (lf 141304358904033))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 105564391079976) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933595480224) (lf 57731139264549)) (node (node (lf 5570256915) (lf 3375457) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 15033172040) (lf 4228243495) (lf 4228243495)) (lf 1053962173263995074) (lf 59930565189709)) (node (node (lf 102814874558611) (lf 1089543) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558569) (lf 6376054855) (lf 9445818464106941382832)) (node (node (lf 106113677910169) (lf 15436144742) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244527) (lf 1826911) (lf 3350935))) (node (node (node (lf 630829) (lf 3211583) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 14362001460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 111063963566275) (lf 131407277777095)) (node (node (lf 702645114753925252) (lf 3178857) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11215908654132681342992) (lf 139652339056726) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832771277) (lf 61030076833871)) (node (node (lf 6241394717) (lf 12885991488) (lf 6241394717) (lf 6241394717)) (lf 106115288719529) (lf 5839069209) (lf 2089087)) (node (node (lf 3422871587) (lf 1187892) (lf 3422871587) (lf 3422871587)) (lf 96114251527134608856825886) (lf 123710025195727) (lf 3211535))) (node (node (node (lf 385031) (lf 3342661) (lf 385031) (lf 385031)) (node (lf 129205167022243) (lf 12214632502) (lf 129205167022243) (lf 129205167022243)) (lf 98531217821732469624815622) (lf 66527500738633)) (node (node (lf 118208171532435) (lf 3424627) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959873587) (lf 15435874404) (lf 3959873587) (lf 3959873587)) (lf 100949364644900102929465414) (lf 140203907735727)) (node (node (lf 2214846491) (lf 1966213) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 12765570287955625001034) (lf 1153061708313116862)) (node (node (lf 95119098552483) (lf 1187940) (lf 95119098552483) (lf 95119098552483)) (lf 140200551833775) (lf 9371954918371161129118) (lf 3277083))))) (node (node (node (node (node (lf 548871) (lf 3359011) (lf 548871) (lf 548871)) (node (lf 30239321546787) (lf 1966097) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751483038) (lf 6510321745)) (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 12214829110) (lf 3288703019) (lf 3288703019)) (lf 963883583311200390) (lf 132506789404841)) (node (node (lf 7896026205551422750854) (lf 3375481) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538661834773) (lf 17046683748) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 140203773485231)) (node (node (lf 4228112411) (lf 17046683653) (lf 4228112411) (lf 4228112411)) (lf 103366643761306) (lf 122610379350219) (lf 70927023841377))) (node (node (node (lf 73733) (lf 3244331) (lf 73733) (lf 73733)) (node (lf 127005875314855) (lf 123155503644696) (lf 127005875314855) (lf 127005875314855)) (lf 141300197744825) (lf 6913040483)) (node (node (lf 1319057) (lf 3359067) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 119859653066816) (lf 15906218149) (lf 15906218149)) (lf 120410416455883) (lf 13355929156955920744490)) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 1080987069898670224) (lf 141303419347153)) (node (node (lf 1318945) (lf 589831) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 68725987057693) (lf 141304291786944))) (node (node (node (lf 1630343) (lf 3473719) (lf 1630343) (lf 1630343)) (node (lf 101716705222823) (lf 11275108392) (lf 101716705222823) (lf 101716705222823)) (lf 5033730115) (lf 13134550210374361710628)) (node (node (lf 84672462880915) (lf 3342691) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819243183) (lf 983112) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 68726792429613)) (node (node (lf 120409073901723) (lf 1187973) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542185) (lf 12617996332616565440534) (lf 203416228479026)) (node (node (lf 123708011454621) (lf 983047) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 69825498701911) (lf 3383707))) (node (node (node (lf 1286277) (lf 3375425) (lf 1286277) (lf 1286277)) (node (lf 10994520702001000833058) (lf 15704342580) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11953832472922519257092) (lf 130857454854310)) (node (node (lf 30238650327059) (lf 3195245) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607919) (lf 16107913306) (lf 132504104607919) (lf 132504104607919)) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 105565532897432) (lf 8120770585) (lf 1720445434923434046)) (node (node (lf 11476983971) (lf 12885426193) (lf 11476983971) (lf 11476983971)) (lf 140200686117051) (lf 123710025162911) (lf 3391763)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195173) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 1015825) (lf 56628540153895) (lf 56628540153895)) (lf 35738356260913) (lf 123710025212065)) (node (node (lf 1433735) (lf 3490125) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 117660227125306) (lf 3288703013) (lf 3288703013)) (lf 4899528713) (lf 1925227)) (node (node (lf 1677910025) (lf 3473785) (lf 1677910025) (lf 1677910025)) (node (lf 11363464596172608782356) (lf 15436054630) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 6375858207) (lf 10200743943) (lf 6375858207) (lf 6375858207)) (lf 68723839311931) (lf 122060556427466) (lf 70927023611969))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 127005875364007) (lf 16107372568) (lf 127005875364007) (lf 127005875364007)) (lf 106115557171377) (lf 7181492323)) (node (node (lf 1543675923) (lf 3178845) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 128655746220096) (lf 3288719403) (lf 3288719403)) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 50031738740763) (lf 3473791) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552431766) (lf 6107586627) (lf 141303419314353)) (node (node (lf 35736342732825) (lf 14630469639) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 123709890977997) (lf 3187075))) (node (node (node (lf 684626317392527492) (lf 3359035) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128105521160357) (lf 11275272232) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 61029808365607)) (node (node (lf 29139004497941) (lf 3457381) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 123159664394326) (lf 12819226791) (lf 12819226791)) (lf 7315628109) (lf 132507057873069)) (node (node (lf 1286173) (lf 425989) (lf 1286173) (lf 1286173)) (lf 66524279119913) (lf 14430027926) (lf 70926889492541)) (node (node (lf 8265006124671624773776) (lf 17046683655) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 34638576148511) (lf 69825364451407) (lf 3178765))) (node (node (node (lf 1679517) (lf 3522881) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 17046683700) (lf 129204361732267) (lf 129204361732267)) (lf 1630279) (lf 1908841)) (node (node (lf 84023517438318590189256710) (lf 3211631) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607913) (lf 15033204832) (lf 132504104607913) (lf 132504104607913)) (lf 7449747535) (lf 140203907735787)) (node (node (lf 10805813397) (lf 819205) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 52233044189267) (lf 141304358887647)) (node (node (lf 55528894275619) (lf 14362001425) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117039) (lf 140202699612375) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 92369177608216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96716463925156082222497824) (lf 141302345474257)) (node (node (lf 1695919) (lf 3162451) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (lf 99135754491495030974873608) (lf 59930565173291)) (node (node (lf 88520954929301) (lf 3219847) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 15704490090) (lf 1499191) (lf 1499191)) (lf 53331750412365) (lf 132507192107217)) (node (node (lf 14966595743) (lf 425991) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 122060489179290) (lf 70926620958785))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 11274715176) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 7181459491)) (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 139650862661696) (lf 3154468903) (lf 3154468903)) (lf 129207314768067) (lf 130857655943338)) (node (node (lf 87421711769747) (lf 3211649) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813353) (lf 1613973) (lf 9445818464107210014896)) (node (node (lf 87045020344130017658339344) (lf 819207) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105565801250972) (lf 15101305037) (lf 3260675))) (node (node (node (lf 630801) (lf 3178813) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 12482723892) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13356277955) (lf 13208337187768711561254)) (node (node (lf 10268876947) (lf 3424615) (lf 10268876947) (lf 10268876947)) (node (lf 1450033) (lf 16107880534) (lf 1450033) (lf 1450033)) (lf 14832738507) (lf 131957301805228)) (node (node (lf 6241361947) (lf 12482723845) (lf 6241361947) (lf 6241361947)) (lf 66524816023577) (lf 8120967255) (lf 1711438235534327868)) (node (node (lf 3422855203) (lf 11274616849) (lf 3422855203) (lf 3422855203)) (lf 69823216672815) (lf 105784551419033653416149022) (lf 3293453))) (node (node (node (lf 385041) (lf 3178821) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 117659958689846) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 66527500755017)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959857203) (lf 15033368672) (lf 3959857203) (lf 3959857203)) (lf 6375989319) (lf 132507192058063)) (node (node (lf 14832607389) (lf 15704342533) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 51133398278171) (lf 140754603065566)) (node (node (lf 55528894341157) (lf 15033171985) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 140202699579599) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 105563317338136) (lf 100616656707747) (lf 100616656707747)) (lf 96718788228420168508112928) (lf 1153045214564941984)) (node (node (lf 270353) (lf 3359063) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 12483264570) (lf 12684992683) (lf 12684992683)) (lf 58829979639883) (lf 58830516477995)) (node (node (lf 828750302635278484) (lf 3441021) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11437260579666835947542) (lf 17047617662) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132506252353743) (lf 132507191877809)) (node (node (lf 12819095703) (lf 12482723847) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 53332555816989) (lf 141304358904001))) (node (node (node (lf 581639) (lf 3522869) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 11274879016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933327044768) (lf 59930162520101)) (node (node (lf 82814444134824463330082835) (lf 3408225) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 819272) (lf 7449468967) (lf 7449468967)) (lf 1679437) (lf 59930565189677)) (node (node (lf 120407060603027) (lf 1106053) (lf 120407060603027) (lf 120407060603027)) (lf 35737953558553) (lf 6376054807) (lf 9445818463007429755056)) (node (node (lf 123705863954585) (lf 15704342535) (lf 123705863954585) (lf 123705863954585)) (lf 35738356244511) (lf 53332690034775) (lf 3416479))) (node (node (node (lf 9887797121271134814212) (lf 3244351) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 14630469684) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 131407277777063)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 123159932829786) (lf 106114751783085) (lf 106114751783085)) (lf 15906513101) (lf 61030076833839)) (node (node (lf 4093878293) (lf 589829) (lf 4093878293) (lf 4093878293)) (lf 106115288719513) (lf 8120885273) (lf 70927023726655)) (node (node (lf 6644097059) (lf 12214255633) (lf 6644097059) (lf 6644097059)) (lf 96114251522628260181950494) (lf 140202833862875) (lf 3244303))) (node (node (node (lf 647175) (lf 3211591) (lf 647175) (lf 647175)) (node (lf 837765199746654370) (lf 126456051843126) (lf 837765199746654370) (lf 837765199746654370)) (lf 118211393151171) (lf 66527500738601)) (node (node (lf 118209782145171) (lf 3473779) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 15704342628) (lf 3691405347) (lf 3691405347)) (lf 14027448523) (lf 140203773485287)) (node (node (lf 2214846487) (lf 983045) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 12765570287955625000986) (lf 1153061708313116862)) (node (node (lf 92370051022980) (lf 15435874321) (lf 92370051022980) (lf 92370051022980)) (lf 140200551833759) (lf 9371954918370892693662) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p2293230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd46524ca9923616b46474ca78c5e1b6c6394ca5923e211418f484990e22122651c8d90ca5328636c86b0993f2e9c3b24c9199221da264ecc6f0ec9246e3df80ab014e018403285bb0c46246c5048c9b8f4627a45068c5f8696277248dca0d1236317c4fe491b8f7e02ac053806100ca16ec3118a110b3228344ee878312361d2a61bc2210ccd2f065e0874a9237242448e891b192e30da64cc3b90651325e1cf875699232e9c3a54c8d87821d9a644c6290c891f7e3ef80848eff0fb43bf4c798db21cea460c8c31181317600f814918b92dfe5bf86a298d70e543ab492787ee1de23dfc7bf13e228343e3c55b13d91efe63c8a1514221efc3c28a0c8f7f28346488c6b13c231e45088a150b7a16646468a09015602a4644866f0e96241c48487c70f7e249c48d87650ea61b6435c873a991302ac0548c88988b189c6224c958eae07d44928c93975a0c32648ca0d0c1a323e4fc856113d9323619d89dc9917303c3ab4c898e7e1cf435c86d9190f1d4c642cc0f0ec931ae5048c791422283450a87850b7a166405580a90116021c4fe89dd18d6317c3a5890712121f1c3df892712361d943b487570ea630d436c83b907160e5435c89e913ca1cec3d183830b1217f2641c821048532065df88be98ff18bc3294c7d85ea0c3263dc3b90ef131962378c6498d3029c052833306820d5c63489e098f3018403285e50bde16ea63bc1f5171d31d635c864298e7083c32a4c71925a2116486884498df24b446bc90d11ad31b607c835f024531ae05380a506660d44634c9d501f2048a633c1f50629319636c865298c72dd43224c61845a19b262fc67d13d9317625d859690df24cc20d87c58f8a21ba62dc6db0ca531662e3876498af0bf418f4c558eb22ce659c88cc98a711d432b4c518db61952627c4650c85313629587ae98971aec3ac4c498f26311e35d8754988b083c32b47b1922e1ec25accb590109310e14a828f083d310617a831e8d531aa435184c7094530fe0d683c5083930f6067830e98770d2c17b838d06191f3e3e7805e987328543ce8a08986f27a45aac7a314111ebe3d78b54986b0e7c3c987569867021437487e3117223ca618c26104ca15fc2be812d0262128424d8b52910b2ea432243b3922a22121d8c3b300da0ec2617c6270c522c343768b14985b1d5c48c87c7124e2d0a615c6f90456199a614c35d0651309e3bb877b07e22dea60ac4851829309637c873c9847064c0cf843c9843142c27f873c91bf1d6448c87c711be23e435085790e8d307e1f78c1d8dfa1dfa60dc3ed0ef530661b181c90245305e2f1861a9177243c3a5483f907e22ec3a54c158dee1992609c9770d7625ba608c2050ccd303e5d28918981b0e7c5cf4c0b878e1da2451c90d1145227e494889e9813234c4644c0792e62e6c4b74861810a0f6c3f088f110c113be23a865289db13b427748bb8f8a244a3f2c8bb0f7b02143de87e4980b0e541b94c038a5216fc2bf4c0188ae12225ffc6e50ec92ff617a831097f716f43b448218f8a20825fccba511912fde5fa8756973700b40158b9a97eb2ce441d4bf38c4e194a5f8c6270cad2fbe1f0832a97db089c3334beb87ee0e0a5f4c5c70ed12f9e465881c97cb17dc5f1c7090eed2f86167809889df13bc3b2485790ae0eaa41cc91d10712f7e2ed854c919724744654bdd969e206a5edcbd90e95242e1c583829083210449488668f831f0448547f7922a1fda5ecc90b121a21aa5e6c5bd17992f5e3b484fb0ecd2f562f2877a97a7021409a87dd0ff3245c3fc4bd18eca0b041ed4bcf974e1da25e6c7c7124e1da25e5c2ef087d207e1c787568f871f0c40f4bc98e8e20dc49488f8978f17b425a8596978b1bd43bc4bc38eae2f064848bbf923a246a5dec22706592eee2f3854c97731e2c2e18768976f16f42a64bb58bca15325d9c6d90ccd2ec61c68370975f16b42c94bad8f8a20fa5d5c909123a20e41884ba9919e20f25d3c907174b24a44934ba391a6241a5d0c5ef0aa52e7e2ce8756973b11cc3294b9b8c4e191a40ac90510292e661b8884f8f8e213a5cbc02b00520c42440c90511012e56317874696e72dcc41c482991e220a25c9c2f7072a0c325c8c7850e95234e49488d2971f189c322410b85ea249c49687c70f8220dc4338845061e106c085831e971b0abc1334b7b8a1e2dea5c5c70b0a1e02625c4c27d0d6d2e1e37686b6970b1e143b34b838c521aec3504b818c521aec5bc86a116ff24645bec92911bd2dee169809896f30e7c3c4875496ef1364150807296eb232c5b9c91d12112dc618e865516df211c46cc8f711b12db61098215167b2cf40074b6b82720e0a5b4c3fb0bf21e025b3c1490b25233e3e188ce96cb039418f4b63841e0c725b0c3f907112d7e35886b7055213640394b5d859e07a25adc1eb03d12d663ee8b5780be1ece3d987d096ab1eb40074b53801e017c3d689150f9d2d4618e8907169f24a44204b4b96961f6a5a6c885169724544494b498f8e11d44698652968f12d45a2c5f30b1d2d0e1e8876696830e7c3aa4b3f8962117259ec0850f62245c3ee4b3b8fba021259cc7c1123d2cde22c86ae966b03e42a74b33869629ca598ca7306aa28e2597cb2f159e158455c4b2f8aae156c55e4b2d94ea156c53b4b2b965229cc1a58a5496530cec1a08a58964f2c6c58086711615) (ReplayFast.packedGroup 6 0x2686577856514512676577859d15c1266651280e514f126364c68acf0abe289a2c3c7bf0b66161a4cac0ff0655264614d86b0931b155c2b28a22930b23e42ab890292f31164235893a92eb2bdc56c8559146125a601880350a71251e5308a5d0aae29aa49fc047008a19b249dc6af122e1b5a494c1f51725161e2c385b5122e01ca48ec2f7068e07d418649178d5e0a8435b4353836a0d4c20f491583e62e3a486c675198524163c38c58804725f4011490392ca2412480c95d120523fe4aa890091fb261447f48f992da23f247bc98111f123c64c488f691cf25e447848c792c2239a462c951118d230e4a488c4917325d446148b192e222e2456c94d116122a64ac88ac914f25a44544099928e0262432c945114d00de49e803683cb0094432403380660792020c02f0081013e017804e804f027401c8026813324fc04c401b8036026200cc0190131005e00b8098804727140114905935a008a481c9a5004524064ce802291ff273401148fd936a008a47cc9c9004523de4e8802291e3270401148e79352008a463c999004523164c88022918726f401148b99372008a458c995004522b64d08022915326c401148a7931a008a047c08f004502360468022808f011c0114045808a008a01bc0370045219649d80228123024401140438086008a02fc86500bd003e432800e9033219440c4085917202123dcc8b90f71222645c88888f9b22e43e647d591e21f523ddc8f10f751ede47887b6906723c441947ff920a1ffa3dac9050f69204648288108feb24143fa47ef920a1fba3e5c9050f95227648b88e69137245c4584887922e221a412c9171049203e48b880e8fdb245c3f64809922a2022411c91510452236486888c8fc724343f14899923a332a0f1c91d03c502fe48e80be912f24744544851923a214243ac92910e91f8649487e090e324a4453416590e205923ecc8710fb12156438885489fb230c27e47e991861fa23f3c8c30fcd224646188ac89a323dc268445591ee11523a3c9030e8d223e4808746911b23f43a3487591f21d1a439c8ff0e8d18e646386389017231431c4533913614ca404c8970a65201e44e85328fff226429944fd912213f2268c88d09a11fa644784d088ab21cc22a47e790ea11520f1c80903c51f8e40581e28fc3201c0f141658ffe059205fc7e7017d1f663f480be810b1f8c04247d58fc2021202fc7d900bd1f4e3e9805e8f771f5402f400f8f76003a3dcc7b9001d1ede3db800e8f6b1ed4007410b8672042a604c62718112db601e8b6c984f011c61347ad80561eb260fc62719b12e2e1af8cd68a3719d463b447d8f3e307a23dc047171503be01d80ee85bb028416e42db81420b6a0dbc09f036d06e604f81b881a300a406841f9805607e20fdc02b03f503b601d80ec843300f410c4217807a085a10dc03d043511a601f847a88cf00fc23e429d805a119a026c02d08d1009e013804c81a700a406940a38146146a0f2c29d03c930060558cd28a4f011c60044898156149a243c047090d014602384888083010402845238156148a292c0ab0a49037601880dc85e702a417942f181520bc20e5c0a70395013e020804e971b0a1c5c641cd814e07325bdc04716f5040e0218102820b010c0824231808a08c2083c043020d080e0198202839f029c0e74235808a08d2119c045046511b601a846c840300cc10041ff806607fa65dc0a719e1203626a8cba8f5b189c3188633001e07ec3d68915101934f60da8349083534ee03883b69a7312d42c74d37890a19b25cac1c90c4923ee48e88fb172934d628885030e7934ce39b85050e7d34c625a87010d5d34be25a8d089a5b0ce45b248e591ee239268dc30d1077243441d48e1923a23823eec16708751f4668f86e1010a1f7448b87d11a361b0c360805e9a5706741c14d298a421882693c6cd0d9e01ca3edc7db0109349625486ae9a470a841404d218bbe1dea63fc47518fd347e2d38d1d874e1d5a68dc7550ea60e9c1d285a500bd346616082bf0639345e1ec8d158b961da2689c0cf074e0c3a688c161061d1f5e02f88b90fad137e39b84df0e79343e22786529a1b071c21e4d0b8bb6152a3d8c7b1001d34262cc858e8f67017c3d9882e9a0f017c23387d310f7241443d4d0585660ac418e4d0384f60e0243cc91710f107960f282009a03079c1c04cff8b3a1d4a67ec6d90f0133ee10986330ca933e636d87649697146c5a5808499ef09f41c04cf58b7a152a679c5ef0f0133c60c88167039933be0e08147034933b61c5875499d712cc22e46d387120e040b58b5e8da31b4403886d299d31914325862b08cd339e113832899cb089c6144ce385fa0f441b94ce1878229ca202c22d0661100e20280930805337e1ec8cdd8baa1da266dcb7306193366338874b1746195a66bc3eb01ea0caa66aca99071e2aba669c4df0a4533463ca8c96999f0bf4666c3bb0639332e47d874696e318bc5b84be1808a2f82664c6fd07f21de2663c2f705ea29c2662c3ff0bf21dea661c1f5197a31da660c9c9013132fe313862916111f6e48a87da997b2ea41864cbb88b212ea604c6531812190a65cc7810eee0f9c3d548ed922a23b265bc2f7061932d61fb833099671aec3a94cb18156029c3114caf8dfe1dda656cb390c89233648688cc995332a45064ca3994624ba655c2f5192e)) (q (ReplayFast.packedGroup 6 0x355c6aa8351142e155c5208d931b0e17c42f683e90036005c00c88ac8d3f25fc50587d30fde2c0c0fa83130d3702c40684639803223da268ca8509a228c224ac2f7072a1f32003c56d05ee0e5424a891f123220ec4278ba5172e32dc6c2830f06e60dc45f487670ed207b405882bb0b9604d43fd87fd0fde20a406882690d3622343ff80070d3e1594505449585ee0e5463587550b4a18e424a880b0ed224b4495883b10a22e5c187892906e61eec05887f101a21594581480b8c0631aa3e6cd1f123e246441d884f1b5d1f2e5df8dbe8d3f17242e582f7072a1a7c48f89191076213c5d2830f06e60dc43b380cb17a51a7e2e485cb05ee0e5463587550b4a18e45ab87d7167623a434f8767125a24ac41d88511ba60dca34fc2f7072a1b8c15d83710d92214c41d89288c730bdc5cc46079ad60342302c5571b9113f627e8a848a2f1b6c58644fd9b0e2b642aa8ac689a316f42e38d9315b1002e0058a0b03bf15844f5400b872a0bdc0ef891f10760c3c4948923118224645d283d307a20f542b68b030ac2002c02d85a702b2269c2b084d10c1613b45a544d18aae16f453e8ad11b2626b2233c0f90241002e2b089a7072a247c41d8cb703da24a417b830f1b0a2e5c49188c112322e94427892107a60f5400585a50c06374c5ab87cf0eca0ddc59d88230dc209a2005c56507820f4c1ea800b16ae200c59d81b70b920136276860a801715941e083d307aa0bdc1ca800b0eca013428b86e10c1636ac6ad404d8faa2cec3f88dab01a202d4058888d0d360dda005c5610aca0f4c1ea82f7072a172430287d50f7a2cec3f8887d1b560344360800b016a02c4026888d06ee1a7c26841df87a60f5417b839518d6347c3aa85a5092a077c41d87c1172e32dc6c2830f125207b45ab87d70f7621fc3f886030c0e2c0c2b280d1001602d4446800316762e442ab85610cf2119c40587d10d2a1d9427e8930892b0e54505883f13f5077e0ef81091319077e1ca849503be28c441f8a28892b18e424a855712fd18e62ab89c6892b24b448286d90b8e31ac2d283950eaa347c1e083d307aa155c2aa8b0303ea24a4363883d16ae1f0c3e4882f1676009c16e8bff048608ec586866f1821077e1ca81df15b220fc56841df87820f441dc849503be268c6c4899a892b256c6c4895283bf24b44298c6b0b4a0e543aa8d1f07a60f542b682f71b9e180c3b287d103be0ddc14687d7105623a413486c903c22f2449441df8eca0f041e983d107aa0bdc1ca8dd3107a20dc3e188751baa07c4363829303be04d4004800b0f962ffc40586390f9a206410d84948f9702143ef880b0f96193c24a41df8ff61ff43e588150faa2ffc24a81df043537565ab87d70f76204c4178b3b11d21ff45ff813505ba1b2400481f50c76086c11e4dd385ee361418787bb01621ff409a4dcf925a214c63585a5072a1d5468f83d307aa0bdc30187650fa2373c1bb828d0fae1eec41582691ba3002400685329b9f0f4c1e883d5017a04d43fd87fd0f9620543ff87d50f7600345ff81f11b0a0a4c10d883d0f86125611e823b092a009a5cccd85051a2e6441b4dcd8d3609a26e5c8d910e537266c38a409b8f18a45334dc5910e2cea6e1c62d0c561ec26e0c1e704fd36fe421892b063e1da45dbc0df176d36f655b83bb151136ee43a88c90c8936e611684851b6136de04e80a1048536d615a82bf0479112e22588989acb0c7c68c8d6501dd36ce13986b0906702c409a87fd10660b6a6d8c01b002e01126d7c30f02a60dca6d6c04b048136ae3fc882504d20ddc05881349b53081411e483f83ea19fc41f8cb69b4f07d43254bd385762f4a6d2c5091019224e44980a29b471bb43324da1869e361617b8d849b3f03e408f4d9d8a621ed26cdc6cb00be23aa6ccc26503c5365e4ff89bb16b136563418abe9b2703e42a64d918c6a363e29788989b1b08341048b3c993f327c3a54d8b86961d2a6c4c35f1b0f03e41954d858722360e0f8830c9b0314c4297812f167935fe2528d7d87661f3a618c853115630c41b84d7b8f8a24ca6bcc3d1063d35de49587649aeb14042914d7395f22c842ab8ada9ae30f541e98b589adf03443db87f09adb04c45a94d6b8fde1f4a6b4c8f30dd127d64fa801b002e00644534d6785ee22626accd59026535963fa87de9ac722644954d61836e1eec4024d5f8c4e22626aeca5f0b7e29726adc803036d35663fc8b3a9aaf355c1aa834b146d355e51e834f14b135566aa8343069e29526aaca37067628e248ec38d1239354e17e831c9aa32bdc2ce8ae89a9f17dc2fc801a9a9b0eec1c784189a9709f43694d4995021aec53e4d47948a158451f4d4586b2012c1214d43960e19fc5294d41859a0b440f44d3f845619b2678c27d1a4e1ac2670cd270d5d336604b85090d6e245c13f4cd7808e010c2a74cd3943a26f450d44898a061222665c1b50c1531463178c5098ef2bcc2ce8ae4939331dc4e44cc387820f445394c778ed226f46704acf959e316658c86bb160d31160ce814a959f2c644e28b0693a332fc4e6c6bb0c8527265458c0b14e12716314864293832c4c35d8b00937b0f443b449b9960e294c5888c45151126d638c87210d5d26c60d08104931b26344d6c9ad0ac2159c51349ad957a1594510498d95ee28c42b18ac692eb26344ba49a98342041a4d2c0a50081) (q (ReplayFast.packedGroup 6 0x14fc6b24ea98b3214e2725c031005e392a751c031005e0ccc19c8e4b12913a7e74d898912b2255400a8013002223144b687871d3e31ac750c59912d13a7e4b683d105fa0054009801112322efc5d28be912063a8c6df4e9b9d423a6c1f783f1013217dc2f489810022004c00a89849d37004400980151d363a7c3bc4ea7888e128a752c84906413a8e19d88f69d433a6c7504425884a187a750c0130022005474f877687531eec42c83a89d37005400980111d360fc475189030bf23a82751ce9b0a760054009801111ee0fc4751877b0bd62612751c0150026004474f4ea18ef63a7e3cf80229d3b1d2c43a89069d373a6c00a801100261bf40114e9b8132004c00a80110df6008a74cc3d51a293a5e20e815b08313a5611282e305a93a4e11183e9065d3a460fb830c9d1f07dc1cd830c9d1b0f5c68c87669d17251400a8013004a004436c86ed0ece1d9445c83d71ca619c45f94e8984f61ac2743c3c706393a161f68bc49d07072421f4c638cfe07d4631874a9d031bf437d80989cff18ac31687ae9cfb00c401784669cf721d448c4e798a1216520cbc197039d32260fb8c889cef083c318832101d21ed273ac06f00da1b52739c47708f22cf2738c8490e8d39be1dc83829cdb05042ca4e6b87060a7c1c44e698322187215bc2b703b6099a733c39f068e07d47324ca5878e0bd46528b789ccb233441d8e638c8a39863a1830c9cbf065c0e54e5d87ee0e0270ac4c3053935fe70a864293f327e400c801711f11a5644b88990afe160c22986950b9e131c6bf4e5b8b26165c0bb84d700e5396631682f91119395e1d286c70ea9395631682f91131394e01f8b571c9d39463d08bd4820706640814e4f89ee063c59d4e4d863e0af41904e3d81960bec1874e35873e0d2441d88cd062a0c3406780cb0e860be432286470d8a1b1c2308b529c0319fc3a54cb18032006c02140419c5e20a41b68e3519620ec43d1839507a20ee43df8e01107e01045424e019c5e20a41b68e3519620ec43d187bf072a0f441dc8a7d008338040208e3c9c03380471a4e4b83920492723c5cf17fd38f65188a29107f0d3c41f4e078dda199a658ce35072a0f046588e09156620fc5554cb19c6a0e541e083d1077238bc41487a3196238061e083d3069a38044948b030ace2afa658ce3d1c8e20fc6584e01869a0e5417b883d106e2eb43e1884f124a244c6358755099e392c4bf8a0b158e2c0c02581f5188e1a04363823f04863804416882f10462d5c0ab8e0706ed392e1ca883f1c922afa658ca85196228c2724c6831721391e199834f087607245184c178a3e305a722c5670aba2b62721c5cf0ec901060e4835f087e0a8c1da817500820492720c5210c4938fe0e4835f024938f65558a7d196228a271ace35164138de06080dc9c6b38bc414834f1c6e0f041e883b9071638d471dc567159138e6484874a9c6f20fc5824e35950e2ad451987a3196138ce176873a9c632b6c7068a329c5f38945264b7396e60c3a716c1d5051209a2715c5db1b2507660ec81fa9c4f214c4968e269c53076c11e4e2786e21a4c3b34e259c4a2c726cfc1c91b3d38961ca8b1b069e20fc5804e238fee24c2710c91910e215f270fc85512493876098812d01a1367e1af8d9e9c37072430f47e588ae11b22ebc7e50bad386622d8507090d385e2f385e31b6138564678872807300e401e89b71c2707d411f4e119b6e07d44fd4cb183920d7c21d47bf9962029c05587bf0c49383e2b38a2e9c1b07246364e0b848608fc15882dc9af735ec3b44e09869e0d1c5594e0783b609a2702c5a707321d5a414c8291ba5380e14b87549c030b741498dff872e1d521bac3eb06e937f631982090ca937ee22c8df989aa11b2414c00714a637e44148b22990332043054829869e20a26fcc007164937be0da80d0900b20140dc4de390760c3a651cbf518d52f265fa830e8f9b1b942398ca317fd1a7e3a0864689fb0f043b4400b9bde163a003c00b149e378c0038af7069a0e5417b87cd125a24ac41d8bbf10a231ac68f85a509fa376c34f837289fb002c6f18a4f000e0cdc1a68a31066613f457b47ff8fde03423e6c00b149e378c003833715ee0d342688a3106661da427ec3b909f912560fa8b02800f2bdc52780071aa231ac48f883b12522c0a005cde3001629141a787fe8017002c1a8834f142e35541998de30f9a290c24a8b988f9b0d3c3e6449587721812005cd471792378a003c00b092a002c0034bc9872a20fc5e44df788de2cd26facb151be718a45814df1871a34f26f1cde315f103b607685469bdf06742ca4ded836e20163ea88049bd708bc3364de989321aba6f3c229065137960b480c301b9378e59085611591378617b83931a21377e2678b56987b0bdc1c98c3c9bbb097c3584ddb872e1d5414683709bb30f541e98b3a9baf1b1c48a4d7985fa35e26eac56514310dd61f48d6a86070dc41ba83030269374e5358dcf94c236be2b08a5a9b57134c2914d85871e06d420d4d6b93ba005c00d80191189356e2ab8adc8ae724244838851174a0dcc2b9876897a72ba42b08aba9793158455f4b998b3a170c6358b4b981e1da24d6c4a51116017c4c5800e92a70d3c5914931830a02dc09a487f8c4e19d43234829872a20fc58348199076214a405c5a90f7622d23ffc395107e2bba3e6c33313b2) (ReplayFast.packedGroup 6 0x1e4c47e4067802a004c00888f7005e23f43c98959120100c64c080110026005447e8069005e00942af87930f0a240c4808ed3131100be4a8806713020ccc0128031005e0054009801106960d3c1a88901129a2524233819680cf26040088013002a23f44b4859912e2019c3a9891f0f8238044a68025002a004c00888c312c1019e0088015002625c4012806703ea25344b088f71187156c2b3890312920d8475040678022004c00a88c312ca25644ae806711ed25660348025002a004c00888f70abe25241af8e4a9187004400a801300d2009401788f700ce240470688c30ace231a033c011002a004c4b48ef111ce23f4033898912e2166464b891f0f822e4433e896080d3009400a8013002225b447b89850aca252475080f906be01a2033c59912fa019c4ac8ca399462e4a033c6ef004a0fdc3bc87810f3a019a778c971002a004c00886bb11f93a263818e889ddf1bfc3bc4eed8dda1aba775c19902093ba638b86209dcf1a1c5f64ee5873607dc18a4ee380a2154a770c2d903e608f267eccfd0ca53b7e1c682f712193b762e887689db704041984ed9874e033c18a4ed78ba62ffa76ac14b0b253b4e1f68e509da310ec21b872f0f493b3e36d87669d9b118431586469d970be43d74ec98a3e1cd275ec5cd0ed13a8673e80249d3f12d437886ae9d0b163c28886ae830706040c187689d030c9c2a94d838f021c643bd4cab86be255607c8bee928b0fdc3c045bb8f3e3a12158cbbf10d1073e3cf81ce851f070430e41cf87da1de20cbc015002600444b289850abe3a7c4a44099857a0262086c1dd03a60c3204cc2b1083101ae0578b5280cf019c03585bb0b1217d42f98b6101310096012895082170e6c6c1403587360c341478418804b004400a8013006a2594012896d0aae23da01ac10d02162524012803501ee01a60338031005e04740cb854c806b00944b6810b129204344ae895500ce00d4018802f002a004c00881cf00d226243c783c70a72047447e859901be32aa49ec6870ccd01a601280690bde019c01a803100d616ec29c48a784f60e223adc4f70ca5069e06f811c80d304340128067039e01a400a8013002223f41db8945021a25741cf802512da1e54085894912aa0bd419a8031005e00540098011023a037c47b831f108621144248bbf107221ac489830d08361d2c304875b0c8225c2012c10b129200540098011114e240c01289890bca24f40d3878312fa3a043bb41a780d2019c08683b7004a262400880150026229c48185e50216252449e81a7128b04344ae895500d20054009801107720eec45483811d7a1e0249ec031005e06fc07b811c834f2554086895d0022004c00a88fd114e240c0128989176a037c7508caa804b04344ae80110026005447e839f02162524453895505ea0cd44a2893d006200bc1e38789004a0c7c06f811d034e106c435886710762e94187876717ae3ad40578d64804b1e241cf8945127a00944218845177e20e4435892d16f2325c1868ec308361da43b38bd7052e133c0ae82b503062d62763c2d308112d8613d8b609d8b166430f4ec3873e1e2420c4ec18bd23afe3ce87769d7b0b3404c870505013aee41682da914f255417a810d12ba0cd400a8013002223f41cf89690b3216b4453852911ee25c43c98c35123e20ec3e0888d061a18f43a5410b9d42042a758c76917ae175a085cebb12da00540098011006a00c47588ebb12da0054009801111ee042c086895d12aa0f1c4c48011002a004c1dd88a90772042403480670abe240c5da8103076e0e0a085cebf02163af44c4410b802a004c00888f712aa04344ae878d1816042c1cf88fc9d7f255400a8013002223dc17a810d12ba0cd475e89890f1a173448188fd0f96325a75ecebb12da255400a8013002223dc086895d11fa1e4c65580df01ca2ed44814ebb802a004c008856511ed3ab60d3861e821b04344c04e9b97921d52086c10d12a1162e118866c821b04344aa8e9b1312005400980111d5a22b42c589709d731b843ed458b802a004c008858b11f93ade283866c8fb313d42c2458b83ea19fc19d82f506da10344a280250f0a2e44484890f120e244c4658bbf10721f0c5d28b4f1cae0c4418683a71d662d5c3e787d3105e1fdc43d8eb50b16032c09987d90e82191c224829d1a8a341416e4eb587b20c7c0c687689d671b146d38e8b89961d4a2c5c33b03ea0bd433f8b91121220e418683a706220db43fb8ea10b161a5605881328b171e1419d8b9112122efc72b802505ea20e418683a7128a1d4c36287d30fde241c5d2890f11b225f400a801300221aec4738e8b0d720e2c1888b4f006a00c406880b5015e1a5418f88a707721abc1c1858b0a713ac645385ad0a713ab64b08ead0ac225b23ecc2f5127a009444c8e550c561ebc07080cb0fb13abe0a385929d5b258400a801300223a7c2b388c281c70f64071831e9d57170c3b4857f07723a8e0938382830b0eac3dd8858821b04340c24e9f86c6392a0c2c0110026005447e410d92b23a6c4aa8e9f12a226241e882fd128a24f400a8013004a00441ca8ea311ee1e14086830f106e20ec5d28b4f109e247c5c289bd17ae0c7c68c83731bb631ac3aa818d0fb6133c0ab87ce821b0e541e882fd128a24f47508c6b185a247c48c8845174a213c18f89bd17ae0dcc057810d030a)))) (q (q (ReplayFast.packedGroup 6 0xbc27b5c0610c26071c4ae873a9ed3088c61440bb817604ca7b3c54d14b93d966468c0f1e313d8e2a58a5c9ec308bc3334f5f913224ac3b64f5d990a32ca7adc1a30cce19942868be09eb317543b4818b0a8d3d5e23a86db18112d7603084b7095e05040a4807316ba023a7aacf19181e13f27a9cba510e21da43b2857d058213d46194f51845607a27a7c5110bd61bf46b549cd8c5227327a6ca5705fa29527a5c4d7097539ee73d87529e932a540fa8a3a9e8f165c2c7816d02953d16062814a9e8701843bd8f270eed3d0619f83bb1b092606030801713013cfe11183289e7b018413d86d29e7709d479cc175076d3cde1fe8f309e6b17dc799c7050eed3cc638387789e5f018400c801b002e23f2794cf2917a93cb637d8b1c9e571ae435789c09e5301842f2854d0eee152c793c19f16f53c7e16889709e2704042a6497180c225c277ec0610bf2353c00c80171a960114021833097331e1c5cc49d18d1e2742644c6bf19113be6030816900e5010611b80409ce700fc7394d8d807a3632652c3351949318e1a78c629b0b1e546c24ded813e37b26cbc9731b2d3b7e1a38ede82170d1c08549158cea245266cc51119b135163418d4498b718bc62d4dd78cea375a72dc6f91cb5393e01f8e4e9dd71e2464b4ea58dfe19b2749c35d1d2538562238e149b830b246e040658a0e0192081c0c50205399e0308019002e006c4804e63818a3baa696c061002e006c00c893e9a0b293c1138b0c97c301845f04971803225c2654c2fd0641326e1e88d52991f0e7c63ec33518f931a6406858e98bf0fdc1944c578f0e1d4a61cc3951d352f762e48bfe96ab0e543aa4a15852a0a4411e4a119d4a236a506c27d0d6128265a08d6a940b117c77d4a01873e399c4fec91f0ea922ee46788ba93eb087c19449f18776315a4f6c8cb1072398a4f4c58d070527960da839f13c3106c20f82b305b52776377879f13b30f9c3bc49d585ea0c820e9c62d03a619124a1c3ed1851246e3738b85057a02923e3c32117ba08fa3dfc2f51a591ece00f80dc8157322c3b340a985260a6420f4061941a018464740a785220b6a052c6270ca9026e2ce8cb281170d5470040898f521cea032c45b00a101864f6806113ca019417b89dc80cb2834032856713a9021e0ae841a80cb27a403089e50f7e3c7c48d80ab014e18742de8065125a13f461c406580ca27844f48a0d18be284403089e5071e3c7c05380a510761f04043874b024a1a0c1b089d880cb27a45068c5f142201844f2838f1e3e029c05283bb05fa01946a6886b1076211418f80df0ace2754043811c80cb2834032855b13e1021e064830f13b9019603089e505fa27a41dd8a0d18be284478f891b0156029c04d8089010e250c045853b1952187450a85bd0bb626f46df89f5125a2efc42888450f82207c6ed8d051c9216842d187b305b501863df8c39141a01844f48f1f123602ac05387c713e231a430e85bd0eca24b43e08ef90e95018e17a830e80c328345088061140a1b644f4840d0f7e3c7c48d80ab0152029c30e87c713e232a46348a150f4e1b6c50080630e9639242b3866f13b2275439c86650d72152477e406394220224043808b12122efc6b589fd0d762de2030c7bf1412326c50487bf141a3be4508879d142a27a45c88909177e2d5450887bf1412283436c8ef90f3a28545c88907174a27a420686af1e3e246c05580a7010e018c030808b00ca187478985bd09721da400f83b7077205341c14f2582c2202a5aac6b916f227724f4c9e916aa1efa791c341064532a605580a713e232a42f2861c9e4303240d34f1f8f061efa78ec1e707113c6e3738b849e330e3c3aa4f17896e163a78ac4990b1d3c4e05580a70c3a176c3e389f09e230a4c20c4f0f866209241954f0d82920e1a785c6bb0c893c262be86910ec93c1e44a80a29e0b0ac420d4f0382921652780cc6f0ecd3bfe44c884316c9358e2948d631d793bf605380a50112021c0458123023a0d840648d6b13c20bd41cf8e9a9df7032429c4ef98cfa27f277bc6470e860c4248dc5ad12353bd622d86ae9de70bbc39b48858d0207d4442891c9de309f435a4b5d8d560a9c5ae86d29da717c40a285929d4313940bb80729b3b14bc6ce4e7d8dee178c2894d598b0a15f40c381571ab139e6466883b1cc2191a72dc6871c9708943334c4f8d8a313a70bc3f10ef536e63858db187de1de26a5c9e10032005c00d88fe9a4f0bbc39f4d078ece2f5c0c182b5167533c66708ab50f1a2c92670c7850f262ada666cab5153e33345434cdb805a00ac3254cd780be23ac3644cb18c7e39825bbce790b252d7e17a8335063900460088e5a9313004470b4981802232c24bec0111b7125c60088db092db004467849698022352a047c011011d25960088ce08b0f00442c3408d80220232021c011008502460088090808b004402249618022335a023c011008d24fe008893e8da70044369495d8022349a4acc01116ed01ce008807292a300445af494d977e22643a98d1f08921694683494989c611b2461c5cd0ec9119e0b5814a832f0cec17a8cdb0e9501a6376866880cf08346da865480630d741f08ce6805f0044022804305ea0bdc47f8cb5115100960f782f9062100561ae832e802704041954011805e009400a8013002200c44a488f700ce240c73e835f12ba) (q (ReplayFast.packedGroup 6 0x6e030801a9a9f01846a746d380c21b4a4aec06112b9309e0308c2688f7018423d495980c22562027c061009d2dee0308b7a80e701840394fbf85320ea27dec679041e2d465a8874a9f7701841c0838304ea05040394fb98ce207dc5c7829906193ede0308971002e006c00c80470cd13ed631386710c853ece03085b50b6601ca7d8c7d302521f7a785c6291e1534ae15282008a1f2ed42f280ff02021e042a5850f130234ac166838902d605327d7c3611b0d3eb61a48e3c9f571e745ea463980c2006c31c4cc180c217cc2fa8cc09f5301847d485f90bee005a7d4c0610bf217dc00c8d4f11ed3e9e3bc8f1f06613e9658f83c715613e8e4698b4f1ea21d0c1904fa18c3e188c26e852485630ac478c4ee98fda200a38ac7151dd13c9e030832d0cd63c9c3334f9f82da34ba7cecb1b0f222bd27cdc793156134ae1fc8381059a1e0242bc1a31a55103e19b820f0cea189c0fa8647119223444698b4f10422eb40528657063a0c84033823d061a0c4427c818b0522103c0af87db10ad3e6603085b70b7201ca7cbc76b1f2b31bc0524f938b6616527b3c6b50d5e0b3413f48a980c2006400b801b115133c66788b209ec72a2c3c68a9c9ea3083c33d86569e9f141c22d84b88967008425982809e8b018425780730b6204ec2c94e7d81fe0cc2711c70b0f0134be0cc8f4496bb187c393861c84a3121428f8e7c82df0e5c1288907174a24245df8e2314de0ee47a78a6d0ed216f45ae86b90ea616640b78a671d9e299469784850a0e29742c78ebd14bd34be5358e2314de0ee41288907174a29b45c2816f14ce3d3c7678a650db21da41cb84e912122efc46589db129e265c3328a5b0cde3ddc531416f9e9e29b41288909177e388c5378b5d0d721d4c2cc8907174a0ee43b485bd072e34bc530816f1a72297a0b7cf4f14da09444848bbf1c4629bc5ae86b90ea616644838ba507721da42de8397012a3af452e854d0a9611fc28089490c36187429c842d022e05bc0e54b5d94d6388c5378251120e2e941dc8f4f14da1da42de8b850db20e5c5ae8a670d5e12d42838a5f1d7a3d8a5aece2314de09444838ba507723d3c3b485bd072e3b3c5328b5d14be3af452e8d6b890a152a5aeca6b1c4629bc1dc8251120e2e945368b851e9e3b3c53287690b7a1b641cb84e912122efc46589db129e265c5318cb30b32163c283866514b619bc7bb439794b609444838ba512122efc4658a6b1c4629bc1dc8f4f13b6253c4cb8a6314da19f45c28bd70ed21b642de8f7714ce3d9c6b582cb0d621adc26c83970ada3af425c8a5d08b6152a1cbce2314de09444838ba514d60ee47a78bd70ed2265c4a789db1212232c5df867d170a3ddc53382cb0db21ac435b86b90eaa1d4c7c9859902c60ab42de885114be164c25b8b5d024e295c1cb880b189e11943a1862b0c4e18b4325837914ca07ac1348f511056231405687b89f2716640b182ad0b7a276c4a789970b86172c2d28a5f1676164c5ae8b57072e295a7b3ce2314de09444838ba507723d3c3b485bd033e3e4c53085c71ecd3e4e0cd819f1c4629bc1288907174a0ee47a787690b7a2ebc52f8ebd1ecd3dde3148c470d7632cc3718645189e058c14a87bb16ae22d459d85cb0ba216a24a8c2750d610dd61ba8a1884a329ac7a782510e96254452d85610cee1a0c2ad8a6114d2299451b8a5d1cb635ac7bb8f91833e15324a8ca6b1e9e09443a58a5b0cde19dc2ad8a6914ca305452e42519c4629ac1288095012e0dd450c89511f2210224a8c2511f12296c53583751432158453081c90bc6152c28089509f23296c2b0855b14c229747c5c5e31b25254631187a314d10dd62b38a5a84a329ac1ba8a6b04a2068c0cf854d1f0d09461998a6b1ad62f84128832d01f23e1a128c2c705960b4c1998a6b1c4629bc1dc8f4f14aa355459483e314ae29a472d8a6514b6158453087a3039211045368a6307163e2c128825712a2187c31285bd0e461da4358892b14ce2efc623495180c20e2c7a785990b7230b44a88f8f8db6299a128c06104a20a9477982011d420ed401080db1f1b252429c4f8b84aa049415280db07693e265358f8794ba3e162ad8a5a86eb28641ab834514b20dd452a4f83868a29527bec1a30336164a7bdc7a31de5388e7118f7b0bd217dc4a34e9785ae3a5a7bdce230eea068c7a78a6b1f063dec6b58a5514b22ca416583f914ae3e1453386b10d7229b478c891f0f823df43a54f8594da388c0d18d6b07f2295c7c18a5514d63dec5948a591e9e0e3c7c2874b12122efc6238a629f0b388c3ba8f7d9efa298a7c1c3ff07fa35aa711ce2314d13de60e486229c4729b41dc8f4f14d6276c4a78f7905a61bbc37a86fb14ce29946b583f107f60ffc52c8a5714aa0e3c17e8b291f0624244838bbf10a223ec5a7881f1e32376c1b9831f099e055c3e785771c453e0e3a5867714b53de63bb879d1ba536be6d78a6a8d2b160c2be81890d2934be7a78cff0ea634bc52f4f4f94d61e0c7bc8a6f14da1e4c3c88a5914d229847a783f107de35ac7c0c5e91eff1bec3bb4f7d94d619bc3388f5b14c93d3e7bc8a6f0f061dec7a787789ef70fc41f78d6a9ef329ac3c28a6c9eef178c2f38d6a81fb03f40464f75833e031a6d5c4ff1b553dce4958b42864b0f4417e83249ee3070430f4f6f8342068c1954f6d8536) (ReplayFast.packedGroup 6 0x3cbc47388b10d7618a432188c9109e05bc0178c04a13b0ee416383fd0e76049c82a8a69198e2a6c58e89c1205d426e26d8522a12737ec2c74b338bba2cca83ac78511ed2cce00d903096532ca4542833515652ca65948b32a0d721143e0874b18822a120b4d07521261da449687c10e9641aa061c0c302d1426660288550e8d425e062810502d2049284ac9c10ea9423e8478b1aa1272b3c5924f2b89b61cea211c4231efa006483e8f2aa1132334321508793822c7c3b4892d125623345df86430eaa4216555839f14c53cae8448423101a163c7be801907e60fe41f182c705a600841dc8f2b0d1219bc22f8cf120d216f423684db0e761ea42ed908d0ed224b459687c116521d2a795d08908463df400c908507f220342c785bd07c60b4c01083b908be11b4038908703d633c43378b1f163a1da45348f2b125a24ac4668bbf0c962de4555508988463df48448018a1232c6c58e908f8f0a2c7a844d07d0126008400e846d00de422265fc4ff211a1da465f892ca11b2b2c845c55b15b942260a59038a10f1a1c1015085859e420e13b81e8a1030fe41fd8018a0ff270458e4b75964a2c1c5ba8a5301162ada83ec2d320f70b2c358507990a2301283bc7a30e7541a68348b22a0eb23244678ba5121e1da43a58b2282d305a40a5507390522a7a838cb2f20df2b1c56c855515ed41468328b2320a22c92211c0950846008400e846d00de052c5bb506d85ee3012829c62f0ca941463c88afa997f233446b864713532bfc5688afd157e11d462d442d8c8e274453381f51495108e21683b908be19bc82990510bda14242ee8ef11ab641942118687165e41a2211d051085a414c2f685dd0a06144400e8cbf07c226a42118537134a04844ba506b962a2c0c4e68b208847109c211873a997f025c0108cbf00e211b2832d06b20ca2c82835c7850f162be2678cce119e141a658a8b03161a2c847678bf913a12dd65ba8ace8a2f145c58a506795fe1b6c57e50658f0e2bda82dcb1513a22c0a65fc2f10111103e58289cb141e2c3c5288a8714da0bd420744ff997e2bfc3178afc885b414c5bb905b0b1a13fc832861b0c3a10b43d35065a0a62ddc82d85070b1a152c25a83b908be19bc58e89c120aa2c7c56b8af50b8e4162831cb1d1382417a830cad90b8e2bda82fcb13149a2c0458d8a6920bb18a4631505ba0a6117c778858f0bba2c741dc90550b7a19bc4e090589ab72bec6ad8b22a0b32c7c5898b010c52415e3b48bf90c8541567ce8b1ca0a717cc828c0210b1e129c236504f96da0c72826c073095e2592825c19f03320e22824c2cf0811411e0cc80c5020d411603780710769410e3d18f78974719c40528ba30e950f361e683cf1675410647088d4a07f1b7c32a500580324012720c7a31c8140f6171903b87d210fa81ccb77101a1652670cce115661e2459150378dfe1e0281ac54b0a9a1214819c0f713010f7e43183de9adb04b46b65025859e08c280bc793150d3fde3cf87789a9f03c41b5429f833a0e2442b829f05011dc6025829c8edf1dc42fb8d4f0ee61dbc77e8fe7845e0cc480b85491a7d39f600b822f1cf9353e3b885f70bf2353c07f801707fa3e9a6a7c7710bee17e46a7877907fa34b26a7c7710bf21c2c37a8d4f1fee008a3b8cfe70ee240927f3c01d20063f9c1fe83ff1ff13f9e80187810cc639f23b8c7710f024064202901b0aa51dc61fe83ff0ee23fdc7fc8d2d01223f9c193866ca04b2f943bd8777204a0ff41ff86f51fee40c600b8022a05f0e545aa8e1f06e540b607c855117aa1ddc1ff8b7aa05703e41af832ea053013c12a502784460cc2812c3fd07fe006a811c223065d40861b090209fcf006c23f8fe6a0430ffc80fc0f5065d24f637a893ca03b12dc357501b8906011a80cc1011fd9405e76d83311cfa3fb480680429db70ffc76d5015873e106a809c361134a0472808cf1f0cd5403e08083eb0661400624283eb07d24002806c4830cd9402e1f08382a013089c1ae86871e4e3392803c2c70e75401600b801b11e1400e07f8552a00300647fc4fff8e061c044c04ffd90221f4a7fdc6f50f3e1df27fcc483090a005c0234ff7845a00643848d369feb05c40e54ff38036005c00c89029fab1e4c5874d85871e36147ea88689fe32afc5648ac318922a8a7f7cbbf19fd3fb6384870b13013fae3d587769fd326940914fe79a9e154a7a2c5e11e893f961b181c9023d0bce16282f29d731b8c75c4fe386be2fba7f0c3f10ef13f7e3c580069fbb33243bc86fb1301193e2c9858f028212bc039406b8f120f1c327863100d5377e1cf878910d6247c4968ec308362de464b82931a0e05746ef4fdb922e37021a2c345143e0d0450d434586ae0d145394e5f8c4a397c30d406b873e0cd417a8767125a24ac499883b108a2efc3e2831d063e325c5a08035061e04340b084cf00d53f660df83ff01ea06927ebc6db193a31427eacbbf173d3f4e13c80189fa31c2c3bc4fcf8e5a187a7e6c3af075a01ca7e5c49b16b12dfe3148c470d762dfa7e4c3e106513f1e3b38bd718653c4614c8f109f8b0cf417f82071d0d3f0e37886f3002d3f067e08a470cf22bf27e0c6710cfe2922750cb050cfe2942030c0611d4100460308010931301844c4497d80c225f24b6c06112d925a6030896892cb01844b2401980c2006200bc061002d))) (q (ReplayFast.packedGroup 6 0x1dcc834510f965229a2886cb5514c14426285880ca2032a2c1e38a70a1ff414441450e9872a0dda7b3cfd30d612d2629a8b4908da01bc03884d509c21654622801d1ecd439e09d814521ce01ca6a7c3310652353c0214f898b1e3e242ca4eed9bf63bb434550e79b66023286dcdfb0d5d416e1dd8a869e9b331c7a64f89833a030a3b9c1690e9643a48768909120e232c5d289d10ee61d925a4d0db09c243fc2ed85ad0b7a00bc22f866f08da01bc26d910122121a1c27f90b11f121e0c67882ef0e761b64873878520b62b1c5868ad916922322873cac9161e2b6c87a84ef18de1db27c4d0e71f12440a885ca230ab62882884c5db0bba17842de866f0d1642c48828cf1220e006438751078df20b9c83b5105a20a2fe654e8b03162a2c8454286bb137a2fe44e251059aaa440e0b4874b21ea242446589cca203177440685e122021a2c2ca8d2f204e4382880c5951a5e43841178330a1ff138486d8dfb08da01bc7c98d2f21fa1a1c83885ed00a2153a87ed051105243ee54e90f9951a43de2b08a92a1eb2a7c1e88a86939b43bc1e889cca1e7151444c50f195962c8c2b08afa939b273454a50efa1de29f24e6c9cd153143be5408d49138943b654a83c1155513866fd846d09c2163a875ca9f07822ad2834ccf1153a2acc1e09068a1d32a641e08aaea1cf2a7454283d120d143960fa8a6ca1c70b9c39d4d398be617d469c50e1802e052a86fc5df0f3a16b430d50dd92e2260419850db9bf611b4270858f21b3177c2f79070a1af1e748385093a1261d5c6598cd4a1ab2c2c36d8b12805f14d401745138bba144a869c8cd0f82191c3a590d194fa0cec53150cf8e962c6a866c6b50d6212d436c8b852009432e00c90aca18f17bc8638b7b0eed43268648af916421e5c55a50c9a1922acc3ca8af6a1931e443c98aa8a18f17bc2a5437f86fe165a862c19f1301430e54e8c6b14d53ef61a18fbc880f007c25b8406a16f16c40394f7d812a3df2857c2d30eed42ae5348c6b15353de63d08f789f373e6c58d50a796363e6c58e50a1872a0e3c52c5093952a207c555508fa0fa102a803c2d3200d41d6113866c9efb025c2054d399982006c00c908e930b19b427f44078b2e05b40cd814a805f101c0178dfb130927e61a0874a930b1ad41bf8594884b005c4fc44239a72005a203d075084600bc7be898502de101c8498cd9002d101e20584070b1e12d45f088a9002e260479790050c720cb43c2835d084a001a849c423005e3df46fd8595029601b47b34985a0ea108c0178f7d168e006c00b8981008e2e8431c90930bbe2612849cdfb1e8d423e00b8984a0eb41f401749f9812223dc2ad85611fe6176c4fc408996ce02242c75057802e14247815049962e2a1c5878ca714a13b1e17b902e8e1f41442ee90050036005c83a8f2e884f1c3c6964425884e1092733cd570e9538be54e8a6b05ee0dca65fcc6f18b52cce17b838d06e528265348e2f15350dee04b8400805f108c1dc845f0cde3df40179039029202242c7837b07c60f9c50485bd08be41c42ee9005003642aa504c5bd0bb617b4802801b1e5e23e447388b10f0e415a1bdc02f084640e40a480890b1e0dec0a0837f1efa0ee422f866f166628242048ec72092025c163808f08ae11ac03982ab1cce32fa82ec6db0ed932fe0f585bd0cde33c465f905d14d22ca40b4505d8d0e07fa65fccbf20d1399e2ed866d213631a63d4873b0d1128262c7866f07f22d142ef801b1e5e399c47c88e711621e5431486bb0c86233c4908a08966716f41dc845f07e60fdc59985dd200a006c7978e6711ce22c43c490569667117c67890710b7a0ee42f68be11302429a044c80d08b20242017cf7d08460ee4017808920ba2ccc2058c690b7a41fc22f866f163a423c82c4b339efa0fa48498b3321263df485090709e933d2452b50a187d242b27c7cf8f14c941767be802f215e102c04b82d3059e31a482e85db214216f422f866f216e42c4860d0c11eaf2c0c58a8b21158e2b6458686bb1ead43063c290bf95b642f62ad8ac8a1772b1c85cce45146142de1dc845f20d205a47c4cb2d06763e2285aca89067629ba859ca3315b6157456450b195ba2b2c2ad8b22a15f4174044802f1efa108c1dc845f0cde0fa484985bd0bba401400d801721573cbc458863911ce1e1482bc6290d76415a604cb07164a2b745658c59162211d4604505d805e3df4855840b012e0b4c1638c6921361cec3c185bd0772117c337905d20d205a41dc816f2072331c19d812714fa29c45408a870d7640ba82ec68720b942ae044802f1efa108c1dc845f07d2424c85590ad0cde41445979068a15b17b400d801712c142ae83890a98bda3fe44c0854ea10f1534201c54b130203fc23f8046811300bc7be83b9080e100c16982cf18d216f404490a90bb6025c84f845f0cde33c458e866d09fe421a854c0970bfe1a2433685490d1a0cb41b0898ca14f0cb4199816881133df4017840705a60b1c63480970112176c2de82cf08be428433783b919e241a40b4816f0696429655290a38ab62a8a850d09f0cd9022684d808898d3025c634509f88ae121a84ec0c50209416e3c2905aa0bb20a454c8a95153e2a7451d8a570d764172602cb170ee71b6c587402f88460ee422f866f2072049c0cd90930be61dd43b985df2136427400d80171152) (q (ReplayFast.packedGroup 6 0x1b6478f8c9f06660954027846b0716117c7e68d870b1927a63458141005e27a4604c46b00e527a617588ad11ff006c478c26d070122b628185110e751ad60448459001616f42ee85db0036022422c81cd0b2a0504010801f005e117c337868b05ca09341c0838b1a56239c86a86b50b1a455c26d8fcc8d6b0b94337822305aa1b6438d8c9f06660cbc12a912f023618922c6d0d511ce2cac3a58169193e241c8b286db174a13565578c0b1501093613682cd1e5601ca0e6c00b1d0a437400d4089805e093404481cc850742442ef9054839b34848484089849a0224141802f0b1a135432783ad039a33c226ac02f05060224126858d0d6a13547e68cf10bbe43222c6ccf70b1a2d9c47b88fd0f0a0734478458d99ee27a4781800b11ee23f404787910e1e177c47c424d81120a0c017824d115a3024456802f05060224126858d11fe00bc14189e9049922b61418089115a11b426a86b48b1b3bc42c69160915b09342de8089050600bc3378cf708da01bc03884d51e06002c47b88c5011e0244456874b120e2e948aa904d200a1b643b24c098d6a135435a858d22c20e2413a827b00e605d40118c0920ad1ad62ca837d0d6930260d080c6901b17d40a48b6120ad09366fc858e839b1bbc3c04089850613846d285950282002c0e687831a7209344068089005e117c337905119e217742ed801904ee0b9c1c083ad00e6136c39d86d9218230226a0c21d05a9073614184e11b4a002c044802f039a0e0413b8d830031073669c916908da136c038880d050613846d285950282002c2de824d011213fc017845f0cde0e2c1be83b705de4354473916d228e17b400c821d05aa1b6438c8765193e24b4199843f039a40ac86981eb1a8145b686a907122af1e8c83b86d9193e0ccc21f81c9221543565838b1922ba2c92216ce671212232c27f9157085a43943234b45a1aa1d92406c089050600bc40681471a7245a46fd8b4500321bf413b821d05ca0b528b4c24d0d15444637e879f21c534e6126868891cf2c54590915d160502261268283005e19bc04485bd1b4a3c0c00588f7118a023c45c88e7115a34e447886db0e1e327a69cc28301123694781808f0bde177c69c50398b1e164c26a814100e5273654083c7155d23fe7818022915b010c022833306760cbc47f424d850600bc1268d311d122734456827d00323bb60a38388939b1a1c77648ad849a0a0c74488ad0046052482b81a10a6e031a456cb6700450936141824d09c237ec005866f0d0e3c0c01789cd115a11b4038820322da360e2f685dd20e1321658a8aff14ce292c54081f5032d1f1e56c8a6b149e2b1c5818a3105ea07d419b804b01ca1f1a456c45f11ee231404788b111ce22b431481f5069e191c467890f0e1e1d2a4e6cdfb1e06360c5a286f50bde427c8888d38849b0a0c0179039028e05244e6802322d213848b785bd044242448788b1d22e200648b68277049a0e0416a838b0db232128b8c50d0a2219b28b7c5bd0442177400c916d04ee09341c082d507161b648488b1d163e32166429094939b27342f785f3213e008c00c870b222545b6841822b003145ae12282d4a1cb43945284d218f06348482a5169a122418a8b3c7a30c35459655683c714fd458e47086a2a2c309f41c4515f95561aec5574d838bbe360a8aec9d11672311a8abcb03148e2aac83391569a8300648418d41058a1cea8adc91b16b12dd66788b7516453e967d28a82a107420c00c51599582156c569515786aa327a8aac6ef209944be8978104a2a708bc1945151946e31cc52a514f95fa2924556891d14c945363ab90a11542295c7758a8aa2971d5c8508a9314ae3344545511ba142446c52b514981ea26028a3c5db0b1d45166468a58a28703946bc51418b7a187a89fc32902320cc2885d10b1c8a157c55c513d951a0f04551513b82ba107a89cc97113020cba89bca9716aa299289ac33b14d144ce8488a08a26303140214dbd9b7a2a82897c1a1225d41868308b22a25f06642c84ed18bc2164c87381910e321c6c31042539da2094c21e4e85896a3a12896c2df055500560218045002944ae537834b156d44a615183b4a24f0cec5b9512586ba005c1118e9305c603c48145123896a17742c7480d8b2616542f9880ca243061c09a4367809e0d9c12a511f86ee0dcc15c8268a23b04ec0394427802e04fc213511b873e2a2a88ccb97129d1f760b587dc845308a419851179ffa07e288ac2fd1509444e69691119a7e24fa5b9cb730e9503060608042a1bb1abc16686b49f270cec1a88a1a96932a545a18a7c884f3e4c039428385062d242138688a1632a0c534833b061d42a60fe81e8a13b09cc0f44f938e0e39f613786b09cbf051404644279a6237ec23684e10d5e3e4c0378703033a4382141cb49005e14d472f90b1084e0a0a330d09d21b9109e236806f09b6109a141d0b109c214d481c819d08be11b434490f100de01c46978c45003a0a0c838801d0b7a4244337854f0bda39f485486610cba2fe416a910305c6443a858c535139a177c2f985ef1a72427c82c8688a13b088c194833106c2427282cc70b044a19b272fcb490d1927363c091090b1d109e3448dfb212241fc22f866f0b1e16f42f085dd0bb62c74213909f044a19b436c8e5f21621d9449688cd139a416272fcce519ce1e9c1b08e5e8ee7) (ReplayFast.packedGroup 6 0x2f1c1c485f104f6005a23cc6e508f2194a8dec3e307ca43028ddc3f507e643028dccb3b014606b430551b79bae2ce48cf51b59f66193a8d9cfcd1f7546c62b289d2a35f159450e51ad9a3e2d628d5c1f52353058418a519d9212243c4838bbf1d1623645d2919f123646728d3c09f014210728d2ce051ae1340e7e68d029e57257479551a38de60b9c1f18f6b0879254636c8950856736d45c282b3057a08f28d0c6cd005e465a8cfc6c707421d528cec5c90b962cec5ab85a707461d5a8cdc20d0dce02928ccc4cf0c85465e36684af0b5e139a043c9130f8a24245df83a3010e1d5a745cbbf11961b147458fb49ebb00fc01e865698eb19bc22f8c75005d35f62798ea689e31d9449588e1177e24b44668f5d1e1627446238b8309960a540b184f11afa3a9a729c909121e241c4658bbf11b22e9478589d11966311c62d891b1d9e0a5426581631ca546561ce841aa32706440b381caa32321f414e4c9991aa24244958c510e963b3c10283331931463e1f0838099eb11bc67a518d83ea3c2a78ac8e1177e32cc78a8b82a3170e7c6245189952e1b6c54c517ba2f641c28a2d14514ad461e472892ea30b1eb444c40f181e2010a8c1c9ef1356175a8c0c6310ca545fe0078806a2fb176c8bd416d82da165a8bdc54b1b261534032898d0b1e165c2d88d2ea2f3298419d8a7aa2ef296c19d8a749943097c65051759592159c2ad8a3315b645ce2ed916f8b5a3f3a8b6ca3f0ab629028b5c39505ee0dc28b4ca8d22af156c5474e778c6639da8aac5671465451e1a78359143144be2b38a1ca25b221c6ec51118bb637e2887cfcd201544161d682a10701440e47086a093d327a459150fd9f66164a877c5f31efd438e564847515b5435637d873a8957164c2c78141095601ca78ac5991e29136e0a484db16cd00460a38e6b0021434e4128e4e802300441c150c1802e18e27f9c0190036005c7f9855b118d42de028854aa13716bc85b5097a0fa41d63798f3c9dc7006c4c08ee286cb0f8c1b25069874a1d5a82dc6e70fb5415e3ed882d05b907b60f682f904121f82258c4b1003540166d2858e9f9f07240904f2b9c6601ca778c6c316b137e68a38da580ca152a6c1c51f1c6534e62cb814904e209b4023847f1889330e5868c5b1629311600d81470b2d2fe6559839f14d52dd66618dbc91ff186421e48e78c4e13ba3e3d05b153d1e9e31786568f4b2b0c2b08af28ee71aec555470f85da3f34155458d9f9a0e1229aca6b16422a741ca88e6805f14d401744db9cd63eca26ac5ed0be2006a233c467138a299a233c9c51b4e292a22cc381058610e21b2c2e708790a0e0378c450b2902263b286db09a900be0448459005e163a126c2ef06ba10da090cfcf0c3900be12682830242022422c801f005e16540058c4508ce16340b390510e1e33c2170c4cf0ea9093686c808908b21654090801f188a059c03781cd001600bc12682e10f4e16f422b866f0d121a3458f836520e217b400d82250cda1b6458d8c9f131a153c07c910e86cb1774292862485c3007c622816708ce117c504866f05c21e9412942e18b7a177400d82e3086e0ccc1ae8365163d093622f802f0112048422c800b039a165400f8467188a059c26d806d08ae008433787730d0e2dd43e387a9049a025c37c909b05c11f1e2de85dd00361be46f591048ee716f422f866f0d161f1c834877306662cac19583290496088c85690968f8f2a8459290d5071e2ada26dc5bd0e1e136c34390fc8e1f1e8c2ee843d05ce006a26dc66f0d160bbc21e84370f460ccc1ae90f106cb440c5fc4121811211642ca81410016008401781210f060a0c2c6905119e21c3c1738365220e136c3098fcd08791cbe7e6838086cb00842c6870f050633c41738783005e11ac34580731f9a0d9412784388b1b0a0c2f985df0036432484d911086cb33c43878fcd06c914de82c868c82434364090437d8bbe41c20b4c0e513a904860448459039a1654005812102d21a3423585bd163a41fc22b853707163f343aa8b1f12322e943b2837d0db241d229bc14108d601cc0178d8311fd10b61d6836486fb3e943b4436584da44b20b4c6890243022422c81cd001616540178121085a1634343872f0e3211ac22c859506fa0e2c4d2800b0b7a117c3378fcd0f5217742ed861500360b54102822f06ca05a429b81250f8d163621686870e5e05042c649e9950a0f1c559458d88d600840ff8073055609b46c1801a885b05044f4837d0cde117c1c5872f0e3200bc216846b1f9910b686a88e70b7a1ea4216858d0bba006c690c22305a9302655f8b318ab62b424f4c72f0e3200bc3458d830036302435ac26d22d60aaa170c73b058a19b20b4cb7502d22cc41a08343147905a60b4874b1212241c5df8ba51fe20b8455a8c0b150d0b863a58909119643bc1e3855b1549093600d82f11159048635a8687011211642ca800b028200bc12682e100361be4090807109b6438c1db41218d6a022422c800b0cde16540a08687005e0934170801b0df20df44d280731f9a0a8c39d82d52136081411785db208e0d9429b812122161f1e3e38a8485c322b41518c08849b00840ff8c0913d20b8412682aa93d3006c456829b07011ad635a808908b2165400581cd0b7a0084017845f0cde1a2c87889e9071634ac4738d830036426c2ff82e50e76))))) (q (q (q (ReplayFast.packedGroup 6 0x2d542328461123e248448c88d711ca2e9466186a10ece13dc89684a283cb2c5413c8b0d0db6189c5638a0b138e25fc1b6825311aa24ac6618c510ece13dc15e818f010a1f6c41581e484f3322459c8e5683cb1aec15b8b7f0d460e9c47187cf119a313a09fc03716422c0c58686270b7a1a2c535837f153a0bdc0f28fb321fa3c5c2c78127095e12d4039813b027e430447b86f305ca09e46a0824907721ae481741e5953a29ac58685bd050a1b3c2118af703ca180c48c884f15ee0e54563856309a20f446168ca122d507962e48a6b153a0bdc50589c712fe16f486185990b4a164c8d281e5024e41e4495437f94d62c8450589c712fe16f433791b50d9e0bac1bf91c301ba2a141d682f5156627a45948ddf20d6223406f85450a9a2b6229ec5a50d8a1d4a155c0a5057a1d9a0f2c5c90b9638148d287cf20b61d9a06ec2751e1a0aac47b40378b7a19bc2b6803709fe03744fd89b715fa419c55f8aff03ca1d2c2ad85610ace2b44577853d14510796487890711b22e946288c5b09de3b3c15e84f7031e15842eb40dd806e13fc2de868b046e19bc2b680dd1396283c5878b17159230140f2874b0ab615842b38adb15f228cc29ec5ad1f9e364c59541e59212243c48388cb11c223645d28c5118b63b3c15e84f71c9e11c40c787df104a221c40a86a903b6085c1e882b70d7e0a2432240dd806e16f4345866f03ca1d2c29e8fb301ba1cb401784e30da903767d985bd0cde40e45b390fd0b1e14e40a080650e4a03742a58ef904a641c48ac84d320863264595453d89fe16f429e802f18ea37ec35c88cf124234243a9453d8cde1d2c2de853d0e5a16b4463472d8cde14e44638593024237940df80c28a7b0a142de866f06da1c9412988d5125614f4659891f1242233447289d10e5a2b0453285610ace0d2c5788a2b22de2ab2396c6bb0db6314462d8ecf12361a8c24582b713d6434a29ec5bd0ada1664301858f00ca152c8ac8c5b1d9e246c27b853d031e460a392cac314ce1e942b3834b0b5a28b47e78aae83cb13fc0f2421d94ce0e5454c41e59212232c63a8bbf0cde15b410e81e50d7644dc48488cb0d76336c5df8c47120e2e9447086db1ca63b3c351836f13c507964848bbf0cde280c4df897716122b0c54c8a670e3207941778aaf233a471a38cc6c71bfd07964838ba5121e23644848bbf0cde280c4df897716122b0c54c8a671d16246c0f28909177e31ac2cc82f7072a3a2c4bb89bf1406214441c866f0c021c648e3880b0e5a2abc6f0815706660d441b98a2d07723a0a10ec907174a243c46c8909177e16f42b68253140626fc4bb8b0915863a2c48d821d1f6643f42c7814100e6134c5338e5703ca1c664bb89bf140624245df85bd0c02471c8b38aae843b242410e8253977e232c2de86bb1e2a336c36d86e113fe26ec7bb8ac0843b0a144838ba5121e23644848bbf140626fc4bb8b091586299c745891b043a07960f285c90b9646b210eca6712ee26fc50182eb00da0a142de856d0c0216b48e38b67155e0eb43d1836701ba14e20f2caf115e625ac4fb8e52828b024425d40378b7a1a2c01b81450d721c9438986cf12ba07945828a951f6643f42c78f17024e04ec09f84b50d5a22c400c8d4114c60ee476341e5828a257436787230e421ae401b85bd0d1619bc7d990fd0b1e3c5c0b5813b027e059c25a86ad0c42231c484890f120e232c5df88d9174a079458788fd1e5e2e3c10e8b5a83cb19bc3aa875303ca2d54850839704a507965498a570b92172c2d28e5703c905160a2802f0b7a3ecc87e858f095e3be429c43b19cae1f3a124ce9f00321bcc7b34145806e16f40a28abf084621920a2c0370b7a108c0a281fd9592158457c414b896e11746328964828b16f401b868b1b66164c0a285931e2e0bac0368071029622e4873819b032207f413982ab0e320ec421f824903d136ce2de803708460a143378599118e24244878907177e23645d287570ea61b1448085c90b960794635839914ca276c4a7899722b507964ab81e492032a4c6358a6083cb295c4cf89e303ca2a5a463c74b22f623168bb856122f1108e03680710b5a2ebc78b8ed10846052a0a2c14508473f0c73e84229173023476a42ab83fa09cc155436786c6072422040378b7a00dc36791b4806f16f401b8abf06ce21962b08aee86cf46d403891c30b5a3b445b39123237222c201bc68b006e0d9c387cac10ac22bc21b3c5bd236a09d4038836703fa36cc854870f23810d9e2de91b505d609d403891c310ca052426d8f0d0b2e0eb415284b50f52148c39d90071f863dd41fa80d7046a0d9a432c8f90ac2231a0f2cd1f22b500de2de91c30cde15b430085ad175e448c5b3864f028e0a148dc88b9006e079446288c710ca23f4866890106962f048e350cd8b5a448c8dc808f118a0bac13a802f232e19bc3d183ad0e1e093c220843903920ee41f08f930e96241c5d290cca38f189c5bc834b192e1b143a5880b121e021c46c8763031e0f2432984ef09ee175a8e2c3b907113dd626d8f75002d470e25b8e9f212e31128e0c6d9040a087c5958ba2a373425c00c51978a42465a0c0c1810c15225644a91b898df2c3458a86db141625fc278876518de330a1bfc37f09b6407437886f30022430280ec969203a23da1bfc3f507e6430425a86f106fe1aca8dfc14909b6) (q (ReplayFast.packedGroup 6 0x26c2327c9c712fe0db41338a6b10561ee429682fb10e514d656385e10bba43042ed90b9084616b41738534827f0bdc43a40dd8c722c8401b905116062c3433780dd027d13561d68fcd213634a206ec03720a233c426a803719e2414431c878301ba176c2ee85e121820b9c3458ac706ce42e2211c2e70de63daa06ec03720a218e45908cf116062c343c1866f0d16037409fcb150d761b6c56385ad16062c34313858f1942126456c86a1208231fa06ec2ef0b5a04fc06e85930c9e071c4ae842300e5193e1778441087a18841ae819b0e46423a06ec7131e2e193c36780dc8e2716c484d895d2386037231cc0370f0a41448ba8cf08a6b0d8c312843f0e4641f226ac13f175e3f340b583b512ba108a212cfcd07c610f200ac35d13ea265400a41e5871a0d2c20c414b8c8e133436540378cde15b401b814b03ca2c0c6378b2083cb052c01b866f0ada10940f28abf0ac2328457741e58ada19bc01b814b084a079465081fc83cb15b43378037029610940f284d515822c2454b86bb1eaa2ab42b0856715e245cc51544d58ada19bc01b814b09aa10940f285670a6a24b446688d70f821d2c31c89d10da7122c62d46398f4a176c39245358eca1da436d918907a21e945168e2b1501109685f842520ce32744d44425a2b213542ad842489e305744f0442595aa258c4f7842489ab257c4f58ac3084b1b6c3b284f1197d07960a58037194207941bfc865157d0796650870f0cde32840fe856d03ca24b446688d70f822e6c64c87a50ac21b6c62d89f709e107963b286db0f49052e1bf90710296109454e837f15ee19bc3458ac7006e2c845868b030c4e1f3450589c712fe1a3c2b6853b09aa24b449588cd177e21440f28c4f0e3238143eb87bb105629ac3fe82f720da45ac44680bd026a14cc040800d04d113563b484fd137a0ee45598a8506ba2d6a0f2c8cb177e313c0f2442586fe41c4337814b161a2c0c3138535125a235c4668c7511f210948df88f70e261352212c68b02962c8429a892b177e19bc5868b030c4e24b446b88cd18ea23e431c84250de21bcc86081a31d5d1096345814b164214d44958bbf0cde2c345818627125a235c4668c7511f218e41bf8ac718ca23dc0a48b671da63c0c5e38425095e148c8de82e5156631a453586b916f118e62cc8fb30eae1b3c175838b01b914d60a580370eca1da436c83b909aa05247358fb311fa3c0c25786d289ab25a480e88f70d9e257425b8fb31cd90dfe337868b02962b1c01b8b21161a2c0c3138ca115b20dfc54e84d5125a24ac46688d7177e214462784ef0db22a743008a0b12fe15b4535839505ee430c72b8b5510161ae40ab86b104be0dda26ac7650ed213f44de86d907722acc29a8a8486ff052c5638b0d19422b642d69123027e19bc01b8b030c4e23f445c892d11ae13bc47c86d91c8a14e451880d701b625b4046808f0c71052e0a58abf10ca2afc6508b30829719bc2b6837f09aa22c4496892b119a235c3e08bbf0ab6158439690f920e2263457c8af112d627dc38c8e8b0c4e31d4463890114c217c42cc880b16aa14e40a786b901ae052c12489608e5b16b4650915922162b6c547862718ea2974396853916aa17847c480d70d72092425b8902916322c426a80370ed20ee41bf868b0ac243e44c684fd137a2aa453d8363185922c626a803706fe1a2c2d6876907721d9436c855b0ace22c454784fd137a2a9429a8b2c916345f42ed8cd31f9e272226ac37f0cde22c426a892d0f821d2c2b09071131a0ccc530834b06762aa44aa8a7a8e27458438981470491319613e8b8912da1ac425a806d0d7246d45c785f103d62f8484148f9896e052c0a085b50b291356458837f006e1d943b486d9077225a42b09071237e23e425b86b7122e09ec26a91b491630dfc01b868b0cde16b409f88fd194222c449688d70f821d2c2ad915918ca442c29c8a5d0c4e035c06d834b12ba01cc0a58aa51da24332650c5ad222131962d6855b22222b6a458c5ad11fa04fc45848fd805e37ec736895c86ff00dc345866f159223f45468a5b18ca0dfc496892b0f822efc3a588c716aa41c44c6834b22ee17c435c80f91546092474990ac86ff296c5468ac113d6269c4af868f17fe1da44de837f077244f453a88c706ba41c44c685ed0be244e4111902a98cb296c5468ac10c4e27ac4af866f0ada18042d6912318ca24b449588cd11ae1f045df8e8b18ea1d2c5aa8c6b0e321cb41a886b91016176c2f085391442053c7f9824901ae052c0474c65951a1d943b489bd0db20ee489e853514e923f63458ac9158200dc3378a5b11fa2af464c8909120e2efc7458ba51cae347c6324c9994b61d2c838898d06660d2c8bb80f917de2a8a632c95f13d61f3c4d38bff0eca1da437383b90fb60f641e58a7515460d74616d07116b7361c4c648fd9582189c337813f11fa1d2c484890711962e9463a88b891fb296c1a5917715460f848d948b98b5a22c63b287690db20ee4369c5391f761b4c7e68f3a8a6b0d74177813f0f4610fc21c81c7038207240398f2b009e0a9428f8255044625c21bfc2f7072a24244838bbf107221447458ba518d61c643b48dd91ae220940b081570626094e0f7911e83cb1c648d2413f8a42468201bc66f0ada00dc4e38a0b161a2c0c5638b210c4e04fc58a86bb0db629ac0f28a9d0a6a) (ReplayFast.packedGroup 6 0x37ec8cd8c44a3830df48e091c38dea435e86b8776a3830df4838919d0b5a2ebc2c78b67028e12c48c08eed004546fe58a8b030d762c828d6c67d0cfe28fa50dca1b14393d567aa84bb1e9601bc697505b8be617d48d650318f02066c7a5859708b619927a3c70920b537fe8dc9030828b3d1c2588dff028946f67318330a37317cc2fa801aa36f37ec35b4841863e210480a514fa29e2a5a8d9c5f317c5392e3818e4aa35b121c33551a5a302116c33551a18e061ada8cfc3fb002134fe0108019090e1c2c69f4eed803242043858eeca33b0fe4711519b8e1212043325199812644928cbcc2b0031184e30984249917322c3b25189956a0f1c54351878a1a14443325125a24a0e2249fc2750d9e1ac249dc93f096e24ea62ec14918ba2d9a69dc06f1a7537fe285850718c131766ff8c5c96f719ac5f08b7b0ccd460e35091870ecd444e2c78593028e19ac22d8046967f120459f501194c60bd453e4fb7a022444a776c6670456079c7768fb68cd719ac78f8664a303142c2838664a2ff1404311517d9f9a10ea8bdc62f0d45303e28f85dd0e7a0bb4214909b0c4127363b48c0f0ea91dce6a489cd078e1dca153c2a7040123c647880728957426c25542df85be10928bcc183083545d617a83351791431e863877aa2e70f9c3bd4191812a2da41fd81911da145be037806d0dad459e4bb89bf14062d628b2c96f136e27ec5ac515b87c641d212dc2e50446096a06ec0dd070d44e635d8a66a26f04044c047cb878e0bd419a87ca811302248b287689e97165c7a58592a19717b42f890ca9e7f0fcc79f4c41866a31026a5c38105520eda5e4cbc90ead0c0618087b4996b2d8400c9081032125c64b88981196a352a896c945150544967358280a22311dc8c0406b85ea0cd40358db2a1d30fec3bd4b9b87f606425b0cb9b02922d820c8c14722c2024c2fa8191096e31125cdc70704f62e6c25b86b6a0830fe43838f3c9bab1da43b283b90db225a26d9c2f5078e0cd48204cc196361e7c6d990ef19823cbc6ea4db38f3e36cc3bd4e8786c2408a035c06b1d0d300639e8c010e6d438649584fca1a7146c5264f3187de3cc2598c33518fa0c3c0f78d6e93cb1e7459843bf877e2cca47bc02b11ed1e563ca89e48fa31b8c3e84e8b8f0a3a2a7f3c3fd1fcd3f7e3008fde853f068c14f50cd8f12467a473c67311cd2f9637f89c91dde2f943bb85f917c219b469682cb0d6e41f426c8f4ea09f0c7c07580e9209d27961a489e48fa31e1c3e8406b807a01aa6c2c7951b09341e0508d0699d3336c67440418eba010226ac7a309a9415e0509056a1731e248db50ad8906152a22cc3e308b13f9e3858fe6853f024c14f4f6b8c2a3daa77ec5f71df93e8e1078fa2923719c448d44238c2a108a0b6c5f302d942a633a919aa027404c08f450f87ee143a61cc2f718712e6e3838b9a9d5f17ac757480d901a2d9a0f6c63303d9428617b90e8880f101c78b4fd98bd63f6281ec35d207940b62f2902c92fb08bc4be4b7586da2dd26bec4c31af912ce04b84b29d4f130c753406185520182847c09f0142107a3b5c3c90dce1daa841c6df042a414a83cc5c719f141ae058911e8a471cfc6998522a0cf0c3c09f883698e331c46bc4ba180a22e82626c52d1899416e1bd87809437287c1dd8a1aa05f1bf44544f2b889240ba76ac01700363d1c795806f09ae3b52820c88d1bbd378e6f18ddea0730cd46df50338cea3c2a6e5cdcb09dd40be0f7917e96932d24583501d89a61492803d0070a993d963c48f64a00f152c0328f549f9f3e3c5374fc3a0ce2c1a7ddc79715593e7e543879114f53dde54f879115253dd65788791161d3d5e19b8a6a9eab163c7cf859694230bf45084f3b90a60dca797c3ef07e24302795c50b09750dee04a837a9e2b0ff43c04f0d89964662781ca630c4e2992769c34b15613b4604a80930e193abe3d08e16884f3d9c213808e9d5312d448b4c698ef60b4c6344e9fa0661532736c3ef0f01394e0cd87809c8b0fbc1f88f2e89b7030c29c419187f6136c04641678322059c8704dff89ae165a0b6c4b51bfe05b45a348f9896a23e2715c2f514d536ce1f883ef1b6537fe4ae8e9e9bab1bf43bc4db3a1de43026d8c91d14d535de17e88989a831bf44c04d298ab62afa684c3b90ef9334e3cf8cc38dfa36c265fc34f1251327635f891499331bf463ac3fd0ef131be7a1854c98d30ffc7974c6595563c6454a4c2d838e18825e3c363087d2e6e1fc8969011d2d6e850875496631bbc3bb41cd896e07324e4c5ef0eed26c6079804282ff05fc0dc486f90de3b3a4b1cdd514c1258652b83511439255616481e7046925366b38d769207235c6284901854a0a8c12a48fd955a0d2c53248f9922e46d247bcbbf0eaa0c144a648c795f2159451948b995e222c62b28a2a90cb2bd42b28a2e8e5b00cc12a4689867631020f4c27d03d100de01b86888e4b0d2c50c4723816a0342389cea9186900de01b8b23159643c4650908a8c9f2bec2b08aca8c7308145d14535968229ba08dc2c30e7503761658382806f18e45818b0d0c4e00dc3c1866f20a233c459080dd0b7a176c2ee85e115b2430415682e70d162b1c23a8535162a3d5c66186bb0db6118446a88d9119623844978f0b0d461db40f5828903aa0ee43278a9d07a22a141ae912504463a4c21f82550236))) (q (ReplayFast.packedGroup 6 0xd440b445df96522cac535458987fa409a285cf931f062862258cde50a71109e2ab8a4486fb2c5c3148b0482332474527402f87de1c1c3be4023a1b2046401789e521b200bc08c85ad168e163c2578525175e39a401140c3951a2a544738a8e8047436401785ad0b1e2ebc01180c306f9008e017811921b216b478b8b47101a32d4011402f884e12c483890d9005e401a09dcf170b1e164c257813b12ba439a258c11921b21bbc49f91b4884f43640178427200e41c2255cc4d1131109e08c8427005e12ac3828b9b1302006c5d090708957436465c4427884e436408c87071cd9109e86c81190e0e3faa203c6b90d6506468908376823300bc86c81190f0606444e4877b05a6101c82a84272191101e2d68df88323436408c878320e2064420384ab1635101e23e9173080d12ae86c90710b5a04643c181911c36383c5624191a1b241c42d6858f175e04643c184b1214d059e7ea8aac8233436401781910b5a163c0328d0b0322046486c84ab08fa059c203c50b0df63b541f884068a171e843bb44ab8322436408c850b02cf1e848b94119a1b206442d68baf02322c6c3ce90df0956147c3bb86fd02ce187a08cd0d9032216b42c78baf02321e74258d0df0a42147c25d87770dfa12c40cd877a8233064408c850ba1b216b42c78baf005e0df406184db9da2394a1e2c3c516d9046686c8191023212ae5d781470b5a163c3ce90df0a42147c25d84b107f2307208cc11916250df62d682839bf614e208ccac521b206442d68baf0b1e051c08c90bf02820524300802f0ada0a0c142837c823325141fb850b22123c7c194866106620dac08c853886fb2cac5418b0b0cee1d2c4848913177e20e43e28ab114d22d0464b839f05ea1b0484790b112f63c92141c4ab076e01cc2538283004506461be8cc120e24364017900720e214ec1be802f161a2c5456390d90ada06442c485991f66136c58191bf0ce62a145598b21161a18bc4e3897f14d62fe464b891f1652233441d82f522ea0c3473d89d1016a3caa2c4c02f200914de3398f0b11ce07bc36f86dd16790df683890d9005e0df48034427a1de0fc4771437d884e0df48388fb321b200bc1f383ad0a96019469c8380884f41c486c802f200e0df48388fb30b324364017819109b607f459587a5084e247c3e0874b08021c3a213ccb3084e2aaa26dc3f709b506463d58191218d1386027825889b70c5c4a28e6b0dfa1bec0a38970884f1d5c3a98c3522724212203c79f0ef510063388677157d0df601790d9200a41c2141c01904ee42041c0416d887644a421f414587fa3a1a062cfcd070500be01780c517ca0a0c0b685ef206e051437f837d0b6a257483e8f911a590df60b69037080e1bfc2c785930d1a12bc0cd8721084e34b2141c0c5005e17bc81b8145080e138420085ad17be2ebc0cf84da828b1bfc2f7919d11f22da469640c5805e17bc06286f519e6051404986b50d0e197a0a2c02f0a6e031437a82830b6627243cf837d0bde025c2428f47200605121beccf317c217bc1be866c8507031429b802f0dea33cc2f7858f0b2637ec1414537818a00bc37a85ef233a2da429b447b960a29b46318a50818b11ec01780c50bde1c24244c54b06fb120c7aa854c818b00bc062837d0912161e2428664891317bc35a8b7b19e511ee01780c506fa17bc8ce8c450b0e1c2462e85891f6611ec1fd81471cd511ee384848908f63eda2c4c5932226051c77645878bde32e2062c5ef17be2ebc68580c503321214241847b008e3d548408cf286fb00bc2f7837d005e17bc3858cf313921eac1f885379ad634b21bec65d0a950a0e0cd84da805f0df401785ad0bbe2ebc5a38f17206e066c2438be11d4900be1be86ff005e0a0c81b8777080e10040b684871d4a19945f082cf0d0e1c840cd83ff0d6243f413982308803100437f8777206e3ecc754870b0f560fc46964401a06e1bfc5a385930e16066c696428386fa1bfc01785f30bea16242c38283167e1bfc20084b7090e3a945f082c91dde1c843584401a34226d41658eee850717cc2fa8d3f06fa1bfc2c38589005e1004243801f096e0a0c49d44018a6e19aa1bec40106fa00bc83885ad175e163c346877b1c461e043ce870902ce407430e46b5812a40c2346c58f2302164c0cd8b7a88030df48e184008cbf02540cd83ff1e96165c010845b0b15100620085ad20e11006346866f06fa00bc2c78593093237ec8388b610d6a1e0c3d084010db21c2432f8ed516ce242458d874b221640845954b67a0fe2efc4708b1d212a33545c18c648803164c2c78781033610041138eb71a592d862c9809309b51ad634691b30ef6066c00b86b48e171c2c711877707de1eaa59fd05b234a19947c484570a711b468868a92805f00bc37f8b610b1223e481b83fb1a5916262f985f51a5900be01786f506fa435a244cb3f003500be8e084890da200ba244d1c10d1a12248ce85890b5a2ebc2c78b67028e1ad625880231a7e08843848eb68b1312242c48cb90e1231747a581471a7e008a2c4c489233a2cfc8cf801a891317cc8e0868d0912427c017894920b246e2244c5f50be634fc6ff91c10d1a17cc38582250912121c33644898bbe0fe47e8858923821a34385848920b2116c2ca81410da21eac2738fcd05c61ad403945899f6616cc2c4826d0b1a1eaa622d19d09c2) (q (ReplayFast.packedGroup 6 0x3fa284fc1c90a3e189281dc2e72075357660d8eaf1ab94166522879114a1394e0128ee51ca60c5280fc12d06e535762f48016998b3cd479b8cc5002d171e52e8d5d0b8e008c537500785e21ce27a2c5e91e893fd628885fa9e8b17ac00b4dbd86c2407a379c6f10de6005a6c7cf45001506560ca8193066134de710875299db1ec42318b56990f0bf47388d52985b1c0469b4b6b8d621adc26c84b893131ddc3bc8cc90346005a453c35d17dd0fee1f988a687f30fec1fc80168e671e1c2e18c86870f09f41c347298b3a388467f47278f4630b2355c6311b1d19ae1f883ef002d185e517855f15ad08ae00b822b1fa61c0c16a428f8bce0a3a2a4c4830a96178c2a785490a95185688590ba8a6b064c30e44d3a30e19aa204c6ff200e3a920ddc4d91e9e06ea175c7010e06005a13fc19f023d02461f28016811f1a1c1778256811b0234048808f002d06ee3558664808b011487840d98dda1b3439c84d30d5d011634386ed1646011406c81bb0d9a148439c41bb9646011406c86871cb609fc3678f990d0e381c06c8e5b044209fc4ae87270dda19940dd8ff9211906ee0dd82210c3a262484642b18ab62b2a13fc6ed0e72185c308851f002e04ec6de40d98d0e1ccc39482eb05ca036430a827f00e606ec0e28017146a30542af8adc84ff0b9434386ed0cca1abc2569181002e121c0c9854c81b30b9417586ed01b201cc13f8d25002d09fe37686870cce025417586ed01b201cc172868704421abc26b84ad0cca18744c4848681b30bac34386ed00de09fc06c86ae84ff0b9400b8d3100de1a1c6de4045a0622a2434386ed16d62c8c02282d705de0bac1728ab706821cac0398535002e102428f87350d722c941588aa104fe33b48c3862099db07147fa9193070509fe0b9827e8e571b3429087348a6b011417586870dda14d4357873509a6036229ac95d0e5606ec13fcf990c49011634386ed16d62c8c39b84df0e7a147c72d8017008a1b3c37686b701b341646d140458d0e1bb439e851f0e6e1ae44ae8b071cb6005c56586cf09be40c454485350cce06ec33e8b250442370413f804502722adc4fc8909177e3e6406c8ced02f114d637686870e6e257439e851f0d722c1c5928e5b002e06ec565867d0d9e137c8188a89004209fc55b89f912122efc29a5081871639ba5b5d0910dda1a1c5b5866684ff024c82d827e96d7424467890510f061bb43438ef312ba1b3c17784df0e7a147c112801716d6199282dcfcd07ca10f25b5d059170e37047e683e516d541667a28f4ea063089c3438e06a04f1be437b80169fb7295451b8d55041e307a47ac6f70f3e32bc4ee850922e23f6c5c3445396761ef45ab88f51d161ba20f0c8531156247c1b983710afa1d640f08453098e0a346b650238d0e08c2645cb2119162c8a3eec43b087e1f748944db98f4236e2810ca8f05fa29da784c907174a242444b8f08a03b1e742f2877ca0372e945a789bd0a8a35e25dbcbb71af12dbe6538b6f0685181e0f78009004a0c340af8606a00f370435b500590e22462801c5f90bee005a7f9c03b007a27544cd4feb8eca0b043b44bcb86c62f2a6e5c5291b953cce00b85e91e653f563bc8b229fa30dec3bc85110ef53ef6294857e988b179462246598cfe46320c2c311061a057c14c818486870d0c1078c9a89ef2ffc37284f70cb136363a182f905f61ed46c687df0dce19527dbc3e106613ece3a287410cf231cc3b18fbc9f1307bc6ce88989f07160c26387529ec70d2c6ef4f55835e278204dc791013501a634380689e970f1c19a82f51bc5011e06d81c50239006e35c8fb4802f430400c801b002e011c4c0854f1fe53d1e2958635113133366668a9f05fa2a1a079c0f701e6465c02145498a92068433542b1856235320e5c61b0c4605cc0e54f39893e1b743504bc397861d2a795c9f30046284a793cb391b4d27f673289fc9e4b098c1b84dbd9b461bb47a786ae96eb36f45ba91009e2f2a545508a9f15323d8c6234d499a922a1a62ccc5916493bb65708aeb0d762b92771c5e50c353b567358f3907053ade5448b11041e2752754c47108e62cf2736c44508d139a66c9832d0656179c2f18be09ca71ebc1ce87ce9c4736743ef4de3873e378a2ffc1a10bf717ec01185fe806f008c01b4e0f803e041a6ffcce7044e3c9a6fcc35105f6032c1884d3f91963c2c0f78c89177e18a46598c471e1a0c141d388990fa636744054d398a0a14443114d2d81e6406c3364d21908a377a679ca9116aa297a66aca9d187229aa5e3c3b903922f1a660c561158932e675382670d4d0cfe19f8a3093231b3c4c88736996b04d488f480582fa05444024c658d821b0c3e94c5d87ee1dea608cc11063931168578bd4983b06f45e34bdf88b6121a5d0c22112792e6e102893c8edf0c5c3b74b67826a07541bb4b6183ce08c25a3c20f04812cfe89a8a828e171bd438546619636198458049e596362c0433e8ac4939319c44fc49b5952629ec1dd8aa892e30ccc8118d5682e310e421f8fcd055205c41da493b88022b0447cc67d15f920361c6883e878b14b43a28341078a413a3f2caef0f222c123d2cfc10e951c2e3cf877684530ff411446b593b638444eb468d85ca3482330c67f1499197e5f087e50cd917d6582887f14a117ce88e90fc8bdf2c145f98b0e82d32b6c5198a6d150e) (ReplayFast.packedGroup 6 0x33f453890fb0666258473491569a232a541398a970c4e2a7454f848715421e148cc890911322a3433e890f11b22fc452b8907174a2d3c4cf89e312ae2efc72b8c9916b233f474587d3102a1fbc48d88391a2202d42b380d09a230c4401281f5042d33f619d82f51d6932663728b9c943b0bd419d83a71a222f0a243d0fb153e2a3454e848723321e0c54d879315163abc2ad902f1fa22a3a243d0fb1932241c5a7890f11b224240118a9121f62a541398a970c4e2a74546867d14ae0bd444c8529151e2ed42f280df0a961a2423783b919f909ce54e8a8d152a19f454f8ecb04e62a84243918921ed121e52b8a9d1516446c3c9912884e73b2c54a8a9f151a2a743ae8785233224245df87530eae32cc54d914d0d720e2c54c86ed0d621abc7a4827314e243ec50e866d0a0e116c8e684870662403c7e980fe943b2a746e0856705da28741af8f809e931a1c1778ef30e721e8c6d54273953a2a7c3c29199120e2e945a78a5705ea0cec75a89e3152a24245df8e5712ae3b2c3a986c50eae0e9c3e7899f1d1a1f6c27487d7106a30d416e87f70fa61fbc6598a9915361bb435c86af09321ac448787c3112e20e4546867d14763d246a28311047a034410280b50cda1a5422d8a91015a12bc7e9827321f217842f94ecb953a2a342b08ecaa13b0f1c7b14ecb953a2a7c8e48a9100462a843c2919912121f045468a950cfa295c4ab89e3133e34fc54c909d081a0d2c7b18ecb153640c45ba509d8b3247245488a93153e2a5454e802315421e1452b8a8d0cfa278c4ab91991212267c69f8a9922462efc72b883911962a2c8e58ecb235229c47a691cf03d6427440583a71a21427654e8a9f00462a843c2859922462a2c8e58ecb097e4744454800b0bc217cc25b85931cbe088484e51d19cb62a6a8e7c19702c61d4440584cb0c9546a68e68ce49d972a7c54a8a57233224245df8e571072232c54e8a8d0cfa255c4f18a3b1e923b2c75987cf074e46a28e6c3e907d622a28e5ca57153a0ccc1a78961067628ec5388ce717160fa445451c9953e2a742ce8a9323921e4c3c28a8b23122a828e4ca9b153e167454e8a8d152a19f452b895713c6267c8cc89091a7e2a648e4834f067628ec8188a70a3932a6c37689e3153e168c4ab85a1152a295c8cc8909177e395c3e787d3120e2d3c41c88cb153a2a3433e899f1d961a1c8188e0714e23d341028221064247240f78d9d113239fc05680e921ae2a3a8e4c19706221d440578e7f0c893b2e8cc89091072232c2cc8a9d151a2a5433e8a57153e255c4cf8a3b1e923b348e48751062a0c340598ecaa3932a746318da70e86471e22f8efb0621466654e8a8d152a19f452b855b0e962a3c1998961067646628e1c5d107961da28e0c7770bd219aa817c6fb205d326654d879d193146e60e487a3179546d61b08e689eef3ddc54e51b38d8e1f4a8c4c7a11b724622641cc8311a1467e0e38d2ea337037c2a34f439e86152a8ccca711cd243ea328c7430ca20c828c9c1c906be10fa8c4cf4517c63abc454518789f60ad43ed51758dce44d25acce8b12362d6266ec3cb19b944d61e48766a2530d2c5e14c99a1f629c464c8f450ef61ddc1ff86fb115144867998f37223b3d143bd50fd902e08626e1cdc30c8a190c0f78cec9e4b06240c78e2e9c3f387c8b543cd85fa1ed43d887df079a3c927ffc1a11ffd04de0218137018d183e2db8f990c1a183c16f4f39805243f25afc33516bd0f1629583c490830bd44204e778e8639da26dc19d09b5102637f840896df19e45b74b2b8c5e3ce24b8c9711655444e0a1919899df1784677450f8dda25920a6c0230a1d04f637f86ae811b04f40464137826e02320a1c143011903fe07f808c81ab035404640d781ae02320a4c149011902b6056808c803f007c0a6401d803a0532082c01d0209041e00e8106a21b1d2c33c8a4ca213462459250d9a1b22952880d00321d343a400b4f339e6e0ffc7994995932a27d40464d8fa136363a00cc0191fa64682204c917081139a607c8e6892f337ec4bc47338b3a1cca4bcc97912921aba27bc675041e207442188d5125608f475a90a909ee415a709c20f066e19d47094c93a1ce1d1c3a78c929a4304bc5ac4c959062278219ec33d19292d7e6908b5ea1df0cf417a90eea1fb15fc2be8153088e2d4a878c08101061ba2877c1f51a35439e17a81f51b7532561cf82f519292fde5fb830c9a37377c1cf8d1aa1bf409c33450d994b20f1c53750d7890619927e8c5e50eed2e661e88b989eff17dc7bf47078e0a1c1c00b4fcb8b8633e266cc49f1f95318677786ff195e068c2fd8fd119b2143463050c785ee223a7eec1a11fb936661048d98a1832b742948aeca0bb13fc44c5059954e0f0454840c7818e02326e3cdc714c53fa61f8843c81f72a8417b8a6e808703ec0214d7d87a24172444c4f304ce20ac44480850ba235f27c0c1c90f4611026aecc991ab9372617383ef087d18161f88f81002d109e7f490591fd228dc1a88a171aae35541998605147620a41f684271b9118167f48a45146e0d4450b8d571aaa0ccc1f08604a177292c35d8a46a15f3fd43bc4fe9946e0d446ab8d5506663fa43d18a4c85e70bcc1944fe9949a285c0e4903b1fd23e641768441087e01841f580170a3e22b4311509f8db202aa7f4c1c92076427c00b80f50392)))) (q (q (ReplayFast.packedGroup 6 0x1b844bb8aff0d8e1f4c7658c8505ea181c3a88d9d1ea5144e02985a3178605542c0857f08a213d434884a5137e371226bc45904a2005c0bd8eed01ce19bc4e086872176413487c8699120e2d3c5d2865d1a923bf42de8ffb18b21e142e185cf21361e8c0e084890e4e168c5e1838b087a1cc4311425184a212f68eb909a84a3270437b84e91dda039c33786872176413487c84590d32241c5d28909112e19746a48efd0f46342c62c8785097a3fac3b483d90e4e168c5e181550b0215fc24c852904a243da25ec9c10a3e3bb42de85cd21ee42b412884bd09ae186a073c66f13821a1c85d904d21f2116434c89091072039c4ab865d1a9231643c283e5002e13a44d68907174a409c1dc8769094e3bf45c286e30a26354e50e8eca935b19bc4e086872176413487c84590d32241c5d280e712ae31641f29027002e1e141dc8769094e2d3c32e8d490c9a280c2448fe8894f19746a489c10d72337c2e88d1721ee3bb484d8485094d12263c28e8d05ea3b2a073c3b90cde270434390bb209a43e422c8699120e2d3c5d2890910a219746a4864d20020bf424489bf1406039c6a9820b135a31643c28fc6935b2bfc36383b91dfa008c1f88eed002e13a48b38399203d1a663a58e49224631642ad85671e8a43dc81a8d1081cf2bfc363897720020ee46a48efd138205ec00b840b00463bb4073874b225e448a073c12f01060bf4484890710a2225c5a7837306f2354c18f87510732076c073818d0b0215fc22889ac8913352480082fd07723bf435d848918b2008c1f88eed002e13a48ab8909120e441c4288897169e04bc18f837306f206343a886990b01455e4e0874b0fca44be2b38f450a3e410c68851078d7627ec4b789b70d860bf4484890710a236445a78d530416081c2898d6d07320dca244c2fd07721d743c28b910816241c3e0817b174a2d3c7138bd71d1a0e64289445993821a1c826866f0cba35243268efd055a11641dc83e307de31643c28b91120e1f045d28b4f17ae400417e8eb50e4e014c1cc8e271fd111664e090f90d0e197435c912f21ee441c2de91d91dda455c04b84590911476688391d918b21e1415689c10d0e4134337865d1dfa1ae42e785c30ba21c9c84d85a308b22f0c1cc80c2a20f2704343904d0cde476462c8b91120e2e943c290f90cba352435c89bd0186455c22cc2e70f46441c29084251f9a07241b48458a3b3270437c90f922ae4074893500195321aec54a4fe9937e3f1a32ed0f90cba3c5e7f490f69dfb1b143608afe97171434283858e8cbb19748008b8b18b21e0418b8fe71df92e2e8ec810123c2476c241900123b204041988227217610148ef90f902020cac199875d237e39244848bbf0ace34445c58ecb22be0e7c02091131e2d476680091db23b243e28efd00123b643e48ef91d992fa476419851df8202477c8f0c7871776426a8efd00102020cc411390bb06560ccc87c91bf1c92241c5d287690b7a3c4a800d1db090a400400b81a31e2540068ed900107721974156822f07fa0fcc62c866713821a1c8df904d2176457c3c490f91c9224244838913010e2efc5d287c521262f5c3a884cf22f21c9a8eec5e30bce005a334c687044e19a28edd0f90a9e476607c91d19a22198e2b391be8cbb270481391d121ee04048ec909b0bce154c4e086f518b246fc3c2902723a243dc08086d921f21974331832d06620ccc1dc8b85125a1f043a58e490ace19f48c48a46a3b3475c8df48f9880223e28ebc56121f143563cf90d4a3ab1cdc6998710a3a72bf435d8b089a4f19bc6938fc0a397472c87b91d1a25e46fa764c7a3204e3b248d451cba37e270435c87a3239612148d491c921f2153407b91cf8ace34428e6c3f11ff5472e35c89c10a9647263d185e30bce46a6813801723330b9c39b513186c244c28c4d1bf1a22134c87c84850a9a158457785e72271455e2b0909a89a7153c2a580f709a544e672d801681e7120c24280f2a26303e45de50fb86963b2a84dd0fb15dd1c9e2898aff0d8e459a289c6c30d764592253c7a30a3e144c2ee8e33094e01cc84d8726a25f156c87c5129a1f2449e2ad90f6a2471f943c890fb8d762bca87bcad50d762b42826d0f72176413476550f995861aec55f50f794a229b4826c34f237d40be1f483eb002d3fde37d8ff69fd3156c8df4ecba272298a688ca2d0d7628a2685cf450ef927662f18d6a92af1e7c37a89d8915322a40cc801c915344c40cc801e8eb707047f44487816a37ba139cbff0dca1d6a09dca57153a29c47a6912681872a3454e895713c6267c54f8a57152a19f41398a9721f618042438aa115361e148cc8909121e2efc69f88d9153234440a783a712ba1d5c2cc85a31522073474280511a16030c36c86b1209a09bc45485e10275344654e8a8d152a19f41398a970c4e121c5508a9f0f0a466448788d91932295c4848bbf1cae241c5a78ba512ae278c4cf8b5919fa29c4688846f08ea2a3c59a912e9cd307bc3234d11953a295c2438aa1153e1e148cc8907174a2d3c4cf89e312ae243c46c890904e62a5c54a8bbf1cae2a3433e862719322d6467e8e8b0fa6205448d88cb17e239a468882f905f6085c3da81f508c221fa734ca9d14ae121c5508a9f0f0a46644838ba5169e267c4f18957121e23644848273152e2a545df8e57151a19f43138c9916b2) (q (ReplayFast.packedGroup 6 0x1d402b805300aa1e0c3c287930f22284c79589e713ee281c75784d522ce18a444c852913de31147bf89811769135675786f31e62135278bc6871de53c4e3c88b9e83b318fc0ec444b8892112a782c4cd09961d62780c26503d93bfe2d18bc29dfb2f043a94eed871e2f0a765c425002d3a5e744801692a7254c5294e438d0e00da70fc393223d380e3dd87d30ffa1ed422386949b8b03e4198822f0112005a6bbd15322920caa152c2a502ea01ca5c5c35d1d260cac865902f1716154a6a9d0a90dce0f247804d4d8382416a6a4c38107ea0fcc00b4d278ef23d6c3bb4d1d879606ac80a4d15954e167455a4d1181b614e2677c3a51c063982642cb351b2614348178d8698df2b5c179c0f90112364c74985e3002d0a8e1f6835f0392464c21d82a305e531ae8e187db1d72390a619cde51da9304e068800920d530462ce906896933d148744a0386ea29aa4e0c5a30fa526b62f2854b22fe3e824c4c2d32189242e2948efe915b1ddc63a8f449083070400b47759aee29d23b9ce1f18d51c9e3c3891f125a345c3e84711883e0b5c39d4011802243e2253c3cb1a2912261d185a7178502262f38f12802300448df88f90ee631640448711172102268df877318b212248af8c130f82022403a807b07963d8c7654089894e12248af91bf0f261dcc62c8907174a45d400888f909fe243c46c8c991eba24245df8f170a763bf4393805307461d5c2d185a71dda426c2eb85db0112364c8e84773a37e449c3b9909b0bca27043ce8c6f0a951dce2b091be8eb7195c15f86528e630f2c8bc471f976a17943ce8f428e2346fc24490fb22bd198e7828756897b3dfc8804489a37e122425e465d8cd61dea244d0f90912473a2fcc35d1e7d144e2d18d1c894f00448e9448993821e8c24480110392129c2a08e1b208643e417685990a3e23e4289865d17960d9c817838b1a9217e45e1465d802243e447c848913821ae4826868b17861cdc8ea838b05a610f2289c9c10f46129c70d801121f223e4821851f0b32150417681c9091211f400b83f10eb62f2c1c5904d1785129e0e489c10f46004435c84a71e8a0b9c1f78bcb0a25129e35c89c100221e8c0e484a70b7a122462c865d209a327c36c86630c4a1a667198f988cc71e8c290851f0d16269439b82ed05ce01cc00b81a1008d197662c86b9138200443d181c9094e16f424482ef179622b41dc902f0ed2352449687c1172217e619d8eca894f19bc7e08d2717963bcc28282d30eea1c42244c9c10f0646fc3c2912318b2122417682e71e8a129c68885419f32386a253c66321f112263c191bf22461ae44e080110f0a3164253851302fe005c1f890f90ab61222289c6fd0d161cda253d1bf0f0a316489189c1094e11f42f29128894f1ae44e091bf22461e1462c82ef02fe1e0c00b83f1183a34442b390f88913394487b417f8a3e4352072c5410cad01f633a82f503ea0c3441e883711b22d3c639875f16c500468df865d1a922704008915f23ae426c03e8c590dea135c80083bb0022457c4e091d7213601f462c86f509ae400432e8d4905fa1e4c1a080e510d621143e089f90cde3042072c6b91382457c84d879d00463bb424484d720021e4c1a08c131dfa469c7888b571006129c337874b1212241c5df8b4f21261d444f8841b01be05fc0728bb521ed135e3ce8cc909ab3d143bb44a793821e7435c87370e6a0b5c28f8d4d13124002244c7930682021c1d185a313f21d5c33789250e6e1f1474b407d8022457c3c9865d1a920d043b9807d010e122203ec07d125a1f04244d0f90022457c3c9865d1a9227e43378341138219f42ad85671c9243dc68890bb09a603cc8c4407d802219743b9915f0f263bf45eb807d00ea01dc393407d802219743b9915f1a921e4c6058bd706823bf403e8727030606344208eca80fb004432e8773170a457c6a48c1300fa0afc5af8eca802312f400891ca88b307043d1871f0a42416a128c5eb2399039e8138665090a44e2008c65d1a923bf44e0866f0d0e42ec82690f908b21a64484890710722e945a78251004631643c2848909ae129c26a8a0309ae16f432e8d490cde270434390bb209a43e422c8699120e2e945a7825100463164244878501ce19340bd8fe907a2004480044d589ae16f432e8d490cde270434390bb209a43e422c8699120e2e945a7825100463164244878501ce242441c8efd0d76144c0bd85f90e4e17242e986e1213643dc5a487a3038233bc26a843b01ee0da22fcc02318b21e146a9451389ae19746a4866f13821a1c85d904d21f2116434c8907174a2d3c128802318b212243c2890910723bf4253d027002e13a42538d530e4d135e32e8d490cde270434390bb209a43e422c8699120e2e945a78251004631642448785121220e477e8c9f0ed20f6426b86c30d761b846a9916489af19746a48251004631643c2866f13821a1c85d904d21f2116434c8907174a1da41ec8c9f169e122432689bf1406135c00b84e91865135e128802318b219746a487850cde270434390bb209a43e422c8699120e2e944de900101ce051c4858c8484a3039c4e0845904a2005c26b8c590dea1e7c7fd8d0b0bf241c226bc4d708b2094400b817b1dda19bc4e086872176413487c8699120e2e944848897107219746a4864d1dfa1e147f58c9f0a261c9c03c807f0ace) (ReplayFast.packedGroup 6 0x2efc2f48b550d72064c36189768c6f2efc3618b548bd7133c0058851072a0bdc31b87491131064e5df85e916aa00440c985eb177e17a45aa86b90c821e7437788ac832717ac0c98bbf072a17a43ab8b55099e002c41c82f7069622645cb8de119de32c466b86c38d1e00422f5c193177e0e542f4875716aa133c35c86410f3a008c005885105ee256c4d18aa7113217ac31b8aaf0d62097c3618d0906e11b0e17b88510c821e745df85e916aa064c2f588991e8a23ec3bc46378c6e1b0c3ca48fb8d720ee48b5907d0d2e2aba2f5c6ef0dea2abc47d8aac83272efc1ca85e90eae1664320879d0046214417b85eb154e14a42bb8aa506e617945da83b91dc6187c80e851f032635022f5c5e90c821e7479486410c02008c4f98bbf072a1d5c5aa84cf0016214441c82f7069630ec5cb8de1052e202c3e9852913561d222f4c64100462efc1ca89810d721d642cc85e90bd632842948cd318f63482669c79d1a2a1c5c77146c18d82271a2f5c6410bd6334c7a249f395d214a456c4841887241140b845eb977e0e544c086b90eb21664320879d0eee11f437d88410e2917a617b85e911321e4c32089f30f3a17ac63b8d2e9b97189c5684d2f955a189c55545eb8bd21e4c32088390bd63d1469786410f3a2f12697ce5b07de28f465f8aaa8bd7190417b89f31d7d17a617b864113e61e7469785e90bd61dda697cb0d11322f8e3138b028bd319043ce8d2f0bd22f8a697c0171cb6293c320879d0eba20e458189291c123cbc7ea4d158f3a3f424f9c6ef0dea41724c0c64100460bdc4c089f30dea34bc68a86fb176a26247d54d2f93e61bec37e80170dea2604320802305ee1e4c697898907e22ab447d8bb51a4134be4f986410dfa1e7488e4d21994214a45524d159a2a2ba259ec9c712fe2cf2650cae90f262a9a360c79313450f364708851138e25fc5748a85161a364409781311ada0f343608b2a98f71e4c56c49f3930219043ce82f71fa227cc63bd1c10ef127ce01189f30f262a9c5528529113218a455549f380462ba456c85291be622624c0c641072a0bdc4bb8c77130122b64568851150a0eec4f94c778f3a1bbc42886b104be31ec1b84981962a1e4c55749778c82008c005885110722efc1ca82f718ee2c540088ae5137e25dc57f8981197e1d645c98a4b0b42168c0fb87d30e92417434382511d9131de32084d58f3a13524c0c79d162a26041a881c91459260658a834f06760d442138a81145a0fb45e54641930219045774bdb92fe271c005885122d641b4131812d1a4126065df839500462f6c63b859d0eb21e444bf89c721923e743c1800b10a20bdc4c08b150d8232842748ff7077245ac8368263025a04bc7784d1595b234bc5864ca19e5e1dec5e28b0d0ef21bf47d48d2f15b126065df839500462f6c63b859d0eb21ae43c890c91f3a1e0c4c04c7795d21e4456f4bdb8c82008c5df8395133a1d5a3cac8511b221a5c74247498aee36740ea90a08c83008c005885110722efc1ca82f71b961d24574896715be32fc3c88d1f16aa1d5c72b8c47099e2d5c3eb87d3105e20ac3f78bdb0f3e34541a58c3b061e1904609874b17b21e525edc0231b962efc3a48ae915be1e445aa80110dde1ae44288bda8e93008c6e58bbf072a397c3c190c90e921e442ce87590d7200444c0c6ef0ef221443778f2f1efe26023a4ce5f21921e0c0118839177e232c1ca8af71e561d6465081f7196e0cec3a48f9f19122e3c1f68c771dde3dd2650cbbf072a3cac3ac85a10b4625ac4d980230016238417b87d3194231dc31488990aea367413286a6994325ac5df83951e561d642d085a300161f4c3f787d710561f3c57b89b31cbe43240118dcb10a220e417b868f0dde073c7cf833b17260c3c0f78c131b3a38f46504f2b9cbe43240118dcb10722bdc65f8a4505de25ac4d98783001621441ca82f70d72004436386c50dde073c779873b1f3e1a1c6d5833b15e21acc5c986ab04be07bc742cd6d06ed397e0118dcb001620e45df839505ee2d543ab8e57173e00442678d510b4626cc4b586ef197e1f4c5228ddd15521e7c72f4ddd90720e5417b834b1bba30ea72fc96b13661ae441c81cf1de629ec337833b032e37766588f889b972efc1ca90550eae354457a8f1315cd34be29488fa994339fc44c4c719cae2c02622c2971ffa07624c0c9810eed2f6e3bc83b913e737748b549818ef20ee40d1916b0bf6097c28486b2915f0ce463889bc8be72efc7758851078241b40ab8b79099e1e2417b8007113218042bb85a8895707644e184ab15ad002e505805700a601dc03c805500ea4594050809f10722efc1ca82f713022d5400589e7069630ec20f864117b5002e02b805300ee01e402a807522ca2efc17b898116aa281c1ca87570b32004435c8839197e275c42888af13ee16744f98f2b1d0a002c00b86f320fa1ac412f82c906e230a41e889de801727dc1ca800b095e17cc2ab89ee8be7024c1b690cb0be6164c03681271a5e338c5c589de915f16644c5807900ee01d402b894100a6015442886010f4627ac26a867d1426311436c86f30dda365c31388991b9627cc2d481cd0bc232844578baf13de397c0e88c4c9b97372c2bb89ef19c602244ef4c4580f201dc03a805700a601544288ef30d62390c343825f13e6365c1bb86270aee22624c0c07900ee))) (q (ReplayFast.packedGroup 6 0x20e45df83950f0a1d5c13785730c6f37841e945738f460ccc7c9825b084d0f4e17b800b00d200ac5df83950eae2d542678c4511320a5c3eb882b0c022144405825d0aee001431b911e84df01a45df878516aa0a5c1ca8757099e00ac0058851107232fc020834f20da378466b884b11f501fe30080690056002c41c8bbf072a0bdc337826f0f0a2d543ab84cf052e01fc65f8041069e37845c88cd70f82389a03fc78500fe263c50b825d1c86289212ec069177e2d5414b83950eae133c015800b0a0a270203fc069177e1e145aa8297072a1d5c267802b001620e417b83511a26097440587d300fe1412137c66f00d200ac0058851177e232c1ca82f7138e04545748107149e1a1c5818ac7161a07dc0f786ab0c4e22646278d9d1ada209c3e9911f0b46312a083c49500d100de3008069177e0e54274810704de00dc3ac83d315d20456721811487a7271c034802b001621441ca82f70b4616841e6837321420a246b843cd938e01a417b857702621254527868716062c340fb9184806f1e8c28f81070c0209bc2b989c709d202543a6803715d20f4c09683cd0d331b1458143d380d200ac005889710a20e5417b837321421d841ea83d303aa388c2bf43cd80d20a5c35c89c70056002c1e64573938e13a404a80690056002c5df839516aa1d5c35c84cf052e00dc57485a3079b35c45ed8b1519ae1bcc0fa873b05de293a137c4e900d200ac0058bbf072a1e145aa8757099e0a5c01b825d131e28942f585a319ae1f4c0fa850484bb01a45df878516aa0a5c1ca8757099e19bc015800b10720bdc1a88d131722202c487857311b20f540208d7107a631147ae89930d0e365a01bc6b9006e34c400841078a3e1e8c5df8395020e1e145aa87570d72166439a85110c35041e518851f012a1e8c034800b10a220e45df839505ee041c5428ce307a20ce4093916b03aa0a2412e8b031252293c1778c210e7e1cf435c86f1204e1d6458a85990b220f3212ec5e30c29041e0f58107022b1254527410785de0d74027825c80d3064c17b8395107232dc18980c90fba04544bb8b2320a233843c1833300162144465836d04de2a1467183370672054c0588a4f14620bbc0e4843f1efa01a40cf8fe480d328c40e482ef087e3e04064801717c20b4c08380691fc9041e5638b03019200a406887ef020e19bc3228c4f2365041e12b8737054e01840108f8c80d32c0c3148627162a2c3403486872352023c07982a9020e0802137c2f703260e5441c8cb7062603243ee811512ee2c0c8288ce10f060ccc5df88cb04de293c1a68a31039240ec08f80f5002e147c4208b950cde16647858759162a1ae437986989083064c41c82f7072a0c4c064811520a2338465b87dd12ee2c0c1378a4f069a28c43c183330a3e1a6c1768f9917291a6e0e487151f0109be0c982f7072a20e465b831301921f7408a897720a21804670878300520ccc0058851177e232c1b682ef0d3628c4067826f04b6147c699873d0d7221043788c2f0eb219241dc8b1511323c148b5906d04c2212e2bb880a84b70bbc817843f0382005c027825a84df0bbc465866f1c861a1c7858ae9161a2c545c786270d722264323852908be2b6404485390de63e6483b86b10a3e09bc00b469b8326045467087dd046e0c5c17b8395107232dc18980c912ee1034828885102121e541ad83b9109641b43f681530d3525de8288ce10f060ccc1a783510f0a109c85a8a3505de367c3ca81c91f0240bc38a8e430d0e43045838d5f16211c5628f8d330e7a34d4030871491f72efc5aa885105ee2264020869722d522b61a78427067629ec53991b91f251e5617783b18f46464a146c0ff018d045641c82f7072a0c4c5df875702c200a465b83b1016a0a3408a80d084931eec3fe8599024e15dc405813515d218040bd81cd0b262ddc12485fb002e03fc749428d977e0e543ab8b55099e064c005885105ee1fac3f887f70f76395c1468ddb160e0ddc1ea857702690ec641c82f7072a0c4c5df875702c22d542678029196e002c44c879506a2032c4e38b031cfe0ec23cac2f711322efc5aa80110d1e20e41ca83130eae058426787dd005232dc00588510f2a2c0c4db8cd7069e4344146842720620ddc57e80b10c6618c46b74795977e0e543ab816116aa133c014800b10a20bdc72b87948fbb20e417b8395062600a465b8193001621445df909116362d543ab8351099e05840088c710d1e1e563dd87d70fe220ac60947498ab62b12361c601101514165df83950eae168c5aa84cf0016214417b87490d850ed6716916a832720e417b8bbf0c82064c1da90a70a0a3b4c5cb83950eae37840058b55099e2e4c14b805f11d61f4c300880b13862ac42f58ddd0d911b0e62288988a0b064c58d43b583260ed458d402f8bca1e84017850488771e8437f8c76876b190421d83b50f4231dc7578705002d14163d08f351d5e005a1dac193076a2c4a21dc193076a2c4c32087a11e610ed632087a103260db43618333069e0cec1a88a4d150628bc1f681c923261f7421d903d05d23f641da8f45002e342c0bb85050c411b0e0118193072a2efc573897b001620e45c986c30eb216842d187950fa607dc58047958326008c573897b13860bdc4288749113218a458046c383261a3c83f45eb80162efc1ca8b550eae168c2f58c648327) (q (ReplayFast.packedGroup 6 0x226403d8005001207540c8407f8326000c58f82ef000e2c8c034800b10a20bdc3d1807f06660d4485a8a350f2a40bc1dc869b22d641b472181d505122bb4098811480ff064c0018b070326000c1ca806903d62c7c41c82f7061e041c05880c90f460bbc003800b03ee07bc08a807f146a07241b191b90d36095c13f8be080ff064c001807e820f0e5417b819300062c7c42883730772041a0b6c45f0a7100de01b8a34822b08dc4e7802b119619bc721868715da2c1c08a8aca820f46e4083411596221eb43558c4f16a5041e51a807f964600de2b38aca800f064c0018b1f10a220e41ca82f7000e1e0c670905105de00dc1878c3d02a628d45e38372806f064c0018b1f000e338417790510f062c8c428833306a242d451a8795077240bc836869b025a390c57640078326000c58f8b2310a220e45df839505ee1d5c70281571bc22bec1b98351225642d41dc87951469000e03f8037177e0e540c9800319c21d5c41c8fdf1aae001c137863680ff00dc5df83950326000c670875716aa01a4428883905ee0db411b807f02ae37841b990a106660d44594834b0772075450f89a31b0e2a9408390ec80ff2efc0c9800319c22d541ca8757099e01a414b802b0016214417b87bb188a1ff444c807b07aa0f044d1825d000a00245b3407b977e0e543ab806910a245ac83681d50aee001201bcbbf0326000c6708b55072a1d5c2678069052e00ac005885105ee2acc1e0916b20da07540ab87d70f7623a445a8037113215dc00282370be500de14b863f0d2e1b22001c193006e000c03d878320a201fc5818851163607245278bcb077241b4093836305de3e0403481eb039a05b40968ae9022a1a6c12b8be103462eba0e6c851077245ac12f906d00d207ac58d82ef05ee02f4098889915d218a46178115162a303c358825717c20aa46c7416d80d2214458d81c9149e2f2c1dc916b051207548368193138e002c5df839505ee0db40b681cd02f6068c1248ec50eb109263628760839b07245278bcb059e0d8c1778be108161a6c193824b024505b6527836300d207ac58d82ef138e002c5df88cb072a0bdc12b808f158e19bc08a8b0d15d21eb409783cd189e1d843ac407f80d2000c24a407b8006271c01b80690056002c4288bbf072a2d543ab8297099e01ec03f916b03aa05b411b81f519ae01a40158bbf16aa0e543ab84cf052e002c0c985eb0d8643fa0b6cbbf16aa0e543ab84cf00d20a5c015800b0fa6271c17b8c450a0a001444c407f80d200ac5df8b55072a1d5c2678297001600dc001807b0f7621343f88109081a20e417b83d1008231141ad830f0e46226203dcb1b10a220e41ca82f706da053c2d381571bc22bdc1b983330f4607241dc816c800700dc206885110722efc1ca82f70f0a1d5c03f80030b4e055c6f0826f06e60ccc21383b905de22b41d88d87165d000e5df878516aa0e543ab84cf00d20a5c015800b10a20bdc3dd87d30fae1ff4408882b039a001c11b8c451132000c12e8005001207541b8837707aa04d2002c069177e2d5414b83950eae133c005802b0fae20ac3e988110f761ff442882f703f6311c88f80bd026a02040c383b48007000c03d8005136607ec7898c47196907363c2860104de0f4a03fc785006e270c712825d00fe2bd44e1836d032644cc5df8b55072a1d5c2678069052e00ac005885110720bdc405816102ae42c48508c6f03aa2c04083c297005621445df8c470c7e447c44c882b0a5a14ac3dc407f8f0a38944e1825d15ce0db40c99133177e2d541ca8757099e16640348297006e0424015800b10a220e417b8d1f0f761f4c3eb87cf0fe220444158b0103de311c2558c13216203e45c54037832600dc8488b1b138628bc712825d020d00de5df8395006e419403f8007046e07341248b9f13660972124ca250aca2b7a0e6cbbf006e41945aa80110d1e15b403f83950eae133c03482970056002c428883905ee07347c9830f1bc21eec3eb87f11056041c60941cd977e00dc8328b550d720e543ab85990022073403f80071c8615b417784cf00d20a5c01581eb00160bdc1ae8257043e02b4083898f144e28a468f81ef0c7e1f4c3da88990a56288c07f8b8a820f2efc5aa83950eae133c03482970056002c41c82f706a2344c2b2880a80ff2efc01b906516aa0e543ab84cf0b3201a414b86b9005607ac0c9800b10a20bdc5188d5115ee15b408a8d1f0fae20ac03f8a4f188a0bbc44c8107150a0d7412b821f160646fc0f78c47039a447c0568248820f01a40158bbf16aa0e543ab84cf052e002c3dd87fd10a20db467180bd026a24c479288ae80ff08dc87f40378ae6041c2b98a3100fe00dc527825b150a0ce4270425b8f460d7412d44e18ae628c441c839505ee38f468989c700fe00dc30080690056002c4288bbf150a338c1e8916b03aa0a2434c875909c21f4c40588110f6a15dc0fd862b113113865df839505ee002c034803700fe15cc41c8a311a2638f44288a8519c60f448b581d505121a643ac8127149e0bbc0f5836d0b422ba43ee87fb104e04d40bd80811e4a038c00b8e2d108a24b46be8b0d044a13823eec9c7005620443da81fb0c5622645d7852b0bb62b6234cca4f05de271c3d181eb0d723bcc02782591e3e05ec34c876180561eec3e98c450ffa1ed444c852f026915ce03f80370c02) (ReplayFast.packedGroup 6 0x271c4e18075135601dc4e781390bca40b4193899b133e0eec16241cb938e15944d980751356271c03b89cf13863eac4e38289134604e403b89cf138609f40848023135e01d44d583b904fe266c1ff83f707fa267c8018017139636144d9851f039509fe4e3827f138e04e403b89cf138609f4144807513561794193899f058b272c01d803d064621144358843177e268c360881f071e1664756841a851304e403b89cf138609f403a89ab04fe0a247bf866a851301d44d58327133e04e404f89bf0c5e00f401d803f203a1b6432d88db10923574654899a84ff15944d9409f8dde027a13ec351132d096e7499002813f3cd4335877880f315844d3407780ee266c0728079121e027c3a5824b8676265a03cc03d007e236403c407780ea26ac12580f9007a00fc4db867117e2236c41089a70ac226cc6c980890bc6005c03b8c1f132e1e3401c89a31d26264a03bc075135603e409c801700ee25c481582c5232501de81780768497263c01e803f132e0d4404f81de8493159c4d341398272265a0efcc1f136d04e64e3878300ea26ac0ef88d9121e04e43a5833306960d4419d89a3131e32144cd41df807a00fc03c8139938e039633889b68143002c3c3859d19fe1d5c2be857f0532131c0aa8cd6813f1e144e5407997e226da03bc9a30696265a03ac9c70ab6269a034c2ff0601015e13e8275028604e4256807280ab3004280873c80a7400c81a400b9416015402b807500ee01e40299165001619f44f5400b940e09fc125827f00160d6c4fb400b813e284c13f878300d2002c16786048017002c4eb827f0f06027c50991b917aa442a04fc28904fd02763d1843d0e7a0704255406993d6283c2ad89ef00d20d6c4fb878514261e4c4f387830bca309c2a540698016275c1da83b113f6027c1da8667141e27ac33e89091196002c4eb809d04b6274c1b183b500f201dc03a805700a601540349167140e3c2c0f5808e813f27ac072807900ee01d402b805300aa459433e874a813b27ac4f3809d0ace274a04ec3b5013a077c4fb89ef0492277c04f83c70776284c4f185e5233a40d204fc24913be0394050809f083a21ac4338845174a0f3406f868913b50f365da854d17f6284a1dac9eb00f201dc03a805700a601546cb867704ff0ed413f83b513d6159c4e9809d13de077c4fb81c9092a17945da83cd1ef211f407b84ab8a3e005a24ac00b13ae0d8c0e4824913be03945098a0705de3e041e98fcd141e278c4ed8f4d000a36fa1e9c5b71c810ed64f5856713a6077c4fb824913be0ed450343cd8f4226b21dac3b90016275c8dc89e7078e0eec509832713c50ec63438a0686b71e4450743278f3a135c66486fb169109fe13f89e685131e14507427f8492277c07289f917b2469a046c08d00e50926124827f04970a244f3424984fe279c4ed80e50496244c3e282488497002c4eb824b13de157c4e9836101ca1d2c33783271bfe27fa193c67113f5092e12583268493092450742898f26283a125c24b04fe279c072800b13ae03e40448d930b7a17942f18a13002e1e3474383b91af6469a13fc27f13ee0a24503800b13ae1e54193c25b13a50a2602a805700ea01dc03c805322ca276c07283e107da278c50982891b2e19c419389091722283a193c005141d0a2600589d72012281a13fc00b13ae155c4f791b101f23ebc2a78d930a1a40ba137c227127909768018ff481cb0394125c1df13ed08ee2cc84e518f202aa072c0e513ce0d2c4ed40e58016275c04e89ef13d6159c4e982f313be0cec4ed409d8ab627aa005ca0b0496027403a807700aa01e402980570016365c5058679141e2e4448787c3046e1ad204eca0f04ba274c50589db069e02743c889f70f26279c5038a1300ea01dc02a807900a6015c0058d970cf2262c4a0826f06be277c10782f50476207440d85e911a62d3c4f189d5063a0f9c1ee8e5110be27bc73b80e484df282c04e879113ee1e4c4f381c90f06281c50982371b923d1482189eb134a147c2ad8123002e03dc4f7425d9416096e2b389ea813b282c03a807700aa01e402980570016365c33c809d0e96092e1a789da813b276c48987c5121e1f0c5038a1300ea01dc02a807900a6015c0058d97141619e4050809d069e01fc11d824113c6277c10283f7066209244f3879f1fba45ca124c39f211d08ee03a807700aa01e402980570016365c050809d066e2d1a005c05500f2015c03b805300ea002c8b389db1416283c4fd834f03ea19fc32c8be71b6d064e37a8d2680d31bb4503400b940e27ec4ed86ed141e01a470382050326002c4f3839f0491002e50780691c0e08140c9881d0016278c3e1890f12ae08ec50942498f8621b4050809f068e423c20b87830f120ee43bc8a128477282c0e6c34f0f0a38020c9c1f50142027411d834f141506461028e0680d3283c4ed805500ae01d403b807900a64594505866f03ea0d3c708881d0f8601a448789e31c022e443c98a13140e27744f34115890619b42a58fff0a9d041e5928c050bdd01fe002834f1c7101ee0e086190de641da003c0070b4616843eb40078eae1d4c1d186c50fad001641c819300062c8c0028a53197e2c1a002c193046e001c002807f19c20f4a002c007046e064c0018b2300d200ac0058851177e0e5417b8afb20a23c4c5aa8757052e133c3dd8c450ffa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a068e18e4706b51f3e76687ce8bd70e7c48f883b1f5a0d24466851b0c4e24943e286730c8617ac627846103ee07bc1dd882d1eaa0a22511d18117bd285e057831e942709ec8e24a0f8d623db439d4123837e03d40914a0b85ea0f1c81c4a078fe617042e283b501de393225eccc9097927fe7f3900293f71dec7b790ae93ef170c5d288710ed23fac5ee857f030e20424f9c127201527be0588153026504d609a87f9076927ae2b1860a93cf2e944388eaa93c714a456b49df82860e0a4edd1c31fd60ed24ebc21f03d1158e276856293a7068c5f049cf85922d824e5c8250769271e0b588a89387138487e405585de1a1c02a8664938311fc67549bf8e860be417d8647001e46424ddc34f03ea2eac70049b7859e20d2389c39f062a3984064864708be1c4a4d9c929175246324d7c16b07f526b631381f505ea0cdc186890d00fa20e436384f6935741dc28f85211a9a005a29ec7870a79269e7ca876693471b9c3b3499f812e024c2fd4409995e3bbc1f38f2f0a121434204499b8762205410b426184c609844234235812a024c02880210469224e1d982888d33025c37d90068ac70d6c44944eb87ee46f45f5426584ca19ea260cccb098213ac2b1828b0d31265e3f782c493272e9c5a1498f81b605e24c5ca5b16aa2a32265c4cb12ed260614a897782c614124b8cb1514ce0cec540494180221d4a498cb23160e2e8c58848fb9642311c581414581f205147d4477f8f3e1dfa47bc13910e916fe57b8ad920c216fc0118ae88b3f16142c086050b3e0b12474cd55149e3d5c54248af879a0ec244aca5d0a52297a19acdcb15a501ae19a8679108a01aa034c3bb051100e61ad8288801700e403440078016001a444c00b167921b60058cd690cf002c6b048618072002c701485f8072002c84e484d8072002c758484b8072002c63547278072002c3934847801600e466c4841801600e46e1481b801600e48c344f7807213da408c03900162182405c00b00722d62402c03900163ce23efc00b007243ba3eec03900162d7a3edc00b0072346a3ebc039001622223eac00b007233b2303c00b0c0d1f4e00580391ca51f4601c800b1d51078601c800b03c1114e01c800b08a51f3e00580391b191ef600580391ec51eee01c800b1e951ee601c800b1bc51ede00580391a7d061600581848f6b00e400588048f63002c88b43c580160f1229bc00b007214da3d7c00b209d1eb601c8c4c8f2b00e459847618016366a361c00b007236ca035c039001601aa1d4c00b07511b0600588f68d6b00e482b46998072002c44a45d7801600e42eb4697801600e47e3467b8072002c6b64679801600e46ef4677807239fa333c03900163ae232dc00b00723ec231fc00b1f7d18de01c800b1ea5186601c800b1ab1181601c8d9c8be700e468345eb8072002c71a45e98016393a2dbc00b1ce515de01c800b1bb115ce00580391ae11416005880a89df00e46f644e58072002c6b244e180721ee2007c039001d125601c87b688fb00e43d843ff801600e461843fd8072002c6c043cd80721ed21ddc0390f5d0ed601c800b16750ec601c800b0fbd0d6e00580390fb50d5601c800b0f790c8e01c800b0fa9021601c800b01090c0600587ba859f002c3eb405f8016017a162c00b0fa50a2e0058b568513002c3e7427f801600e43e8427d80162db212dc67b09dd092e8d68d95148d09265278b0316422c548df8b0d18aa40ca0efc6ef1e6e3ccc68541cb95e23eec5864139a22a2a72072c79f1b91027e0de80f7023d01de3cf8f7f00ed022e005803910a20bf45a189bd07a235e47468eb509f6359404280b9016e20ac44c8ce306f20a2c6e6403f86e20de40aa893080771ae424c86b28073265c4e5803b134600fc4dd8039132604e407289c7134e04e404f808a8273270c01d89a30072264c01f89bb138e0cec804899a811700e44c989c3134e271c4e5813917221e4404540399386269c4e389cb069e00e472485610117156c4e789b3011626aa01cc9c7069e269c341890f0f8600e209cc9c7139600ec4d1803f13761d2c072c909120e00145a7899f00623fca045c03b134600fc4dd825100f317946b5807788fa005a03ac01119fd00f61dc87668077271c03a899b0682096c4e3803b13661e5c03b803c807700f420689c713961b0401d80779092244c04589b6807b264c03b8079131d00ee4e3807513360d0401e803b1e4627c41e3899f139e0c9c4e14077932e271c03a899b06823fcc424891300ee273c3c689f9134e027e33e89b680ef270c01f89bb00ee08944d389c7007e26ec2ad8053135501de01f893d137501d603b8075135501de03b89cf138e027c4d980e50aca263a072c03f1376364c7f38052813f01dc4e7803f137617945da8d6b2032040478a801680ef01dc4c989c706aa1e344db8e010cfe243c3e18039132d01de4d3803f137601e44c7836100ee2ef203cc249138d01de4e380f90ab626aa01fc9c7027201d44d5803d007e01dc4e789c30396263c03c809f137e18bc0ef824b04b6211c46c80e50cad096e7f9899684970d7c1f68d8683bf077c4c9834f132d077e03a89ab0272077c125899a83bf03e412d8c1a80f3072c4c789c700ee273c03a89ab0272268c0ef8341133640b403c89b283bf268c4e3827d136600fc01e879703bd09f64d181cb131e) (q (ReplayFast.packedGroup 6 0x2a9c5748b67157619f45c88909177e43344838ba5121e236441c878d0c02259c57186271d16326448d805707161d5c1708505079605841da835b113620b42d48c6714bd015e5758ae315ce2ba45b38abb0cfa2e4448788d9120e2e9448d862719322424745808d154e2efc86689130f8a11cc548878d099618044b388930eae1d542cc82e10a0a1ae41dc83cb029e281467b838307020ed41ad82d704ea015c44d882d00e616a4290823709ce1a2c235873902861bca239cae9011a2a9c3c68472938f2bac0468aa7078e2ba41a08abb12ce271c5748a2517210b86484891305c22efc3e28f110ea90b864848087177e0b842824a258cfa2b824e3c7c10f7a297a265cb6715d22b840468aa70c021d2c48488cb177e4334570896715ca00444a08c47099627124ccc1f50e2516a63c686710e962f0c4848913177e3a2c3e290cd0b520b6c502498195ce0c9c5484893873e297a308c2e50d721cdc308873890d7352432ec9c7071111ce11c8a5e811b0234573442b8a5a2262163c35f1aed023655d8aeb15d22b8433e808d0db218045b382c715da1e145c88c9f121e241c46c8ba508562b8c3768baf15c910ae5c2818f0f0a19f431388e7123609cc2eb42c7811a1bd43778ae3058e2b92214cd7901c6038413e43f185ea3a32163cb670f46023457482c71722156c5768acd0bca1bec32e42c78c5e2d9c04686d915d2297c3008909121e241c00288d9174a2a4463f90530ca62b34239886b0f0a327c3b3818f057a175a0e6c76705720b1a046cae715d61e8c3008ae915c20fc455d808d15ca18a44c0878518ee2bb2046ca5f15d607345738ae107e22aec2148909000a2a44046842b070233dc3578057070510ae52f81cd15ce2bac1f88abb085224245df8ae9011a0014548842b15da1e1472b88cb0f4618044b386b912ba1d543a981c7087a0bbc52186359d6625da259c0570d5d10ae3d1877d2346342a1f8cae90cfa2aea046caeb15ce073452f808d0a422aec7e68a91000a24241f8842996ce2ba45c8855b15da407456643f195ce2aec0e68ae90d06290c8dc8ba6811b0e2c04686b900c22b8457381cd15d20fc452191b9175628921f8cae715d62d9c3d181cd15d2297c33f81f51cca247c3aa878515da4074566855f0c4a0724512408d87162b9c5758b670f46073457487350e7619bc21a82e71a162bb43c28bc30b32189202bc27b04ea015c00b84a909660232163c6a30d4a18d426284f31126128a0e6cb670772297c3008ae9058e2bb45758785039a2b9c28f902f01222aec53c8a91198e0014421892b19fa3a342ad884c839b2d7c5738ae9058e2bb45758785039a0ee452f860120ee1cf435c866f1dfa2e442cc8909120e2efc5d28b4f19e62e143b483e10b7a29e431082f51d6a1a2468c81c913322132048c3e301210b1e3d08c76839b0b1c0e6842907e2005c28f8ae6885307345768ae7058e297c57482ef0a3e290c00b8abb07ca1a0c5758a910f0a01fa0e6cae708520b1c7a28aed0b7a0bbc52183b914be2ba45708aeb0f0a2f3c0e64429885210ac3114baf8c5226065748b670e9624244658ae1189e2efc4b38ae51282311c4c08f0a9757159c55d4ba78ace28925cfc6c505152e5e4d581c712b91c263d08db91d5e31dc384801697170e2c5e14b778c4e09cc4054b6794be2b7c5748351144a0cec53c834f14860d2c5b38aa686171914185875496cf0bcc5b38acc96db47746c94b3385de3e02435caed0f3a12f2419cf450f5510660e982ff06390abe4e3838084732ba45b68aed06da103482c817d191a0e341a584fd17ae04d420d8239107e2b8209ac38d05ee21ac434883b10a20c3c1b88b33057606240588153026908e65748b6d15da0db4206905902fa2f5c27e8c8d071a0d2c0c18bd3047221a420c881b056a2004416884d05b6157c02c81b884730e3417b883910a20c3c1b88b3302260aec3da417d871a0bdc1a5892d125624cc41d87c110a21f1461d830f0e960dc4599841b006a106411c8159055e05f44194b6d95ce2d9c566871f15bf2f4c56f4b6795d2156c55d4b61a0062cba5a9c3f70df63fd42ff819d16a52d7e3d18ae696af3af452e48ab8dda1ce229ac1a10a690f7e04283de8e0b189c5f8875b133510262d088aa87ff1184321403b8f0643241ff8b1508122c345f180231642354457490c91e5e1e0c1ff8b151e6a2b6429483ed0b7e1c141f38a9d02720ee45ac8747111e223442a8891123e0dc42be875904be00ea1ffc02315d243241f38a9d07da04e479783b90f0625fc58d8f7f15b216fc2948df3164235445ab83ff16b30e545354b5780462ba429483e707da04e44464b53853e3c7419848ab9156247c7c143c3842a0f0c18e4a05874644ea1acc3591b591ffe1a082f5121220e418789130f8a241c5a780350d1234f416280af0ffd18261a083c70396180c60541cb92661f14304841a82cf2c3411b840d1f82072c41c890902ce399a0e5c2371f822c2c57e840d229e072c58783471c02242441c88cb03ea16641cf8e61062a28143234b4982ce2c320e5c40d0f1a072c1938b1088430fbc1f880170842018486a4b4787de0fc400b879d0df631da5a1c2f51c992cf65d68b9296770bbc1b34b31920e2d3c5d289091936081c0454ac5949233e4525486f907619e20d5c1ab079621ba3eec3c70fb9) (ReplayFast.packedGroup 6 0x1e4c44a82818e96001448442718c9a0cd43138d2884bb09742ad8ac9151a1e4c3ba8e3884bb2b6c81087931d3909265968a84848f0d14542833f156508a63778ec0843f008c02b8ad90a5216fc5908d510af9077e37781cf1566025483880f90a9e364c80189ff028a2c340328a4f21ba29ac35c8edf1605068648f883b1b61007e53582f70f061bbc0e78b2117f2008c04a8d510eae2464438891f107601d445f886915662bdc4bf80571462007c4fd8349036a3eb461e85bd077a2fdc20f8c43098215f42978b03125207bc16d83cd106102563ce81de80eb008c5df8005153a0c9c26b8d510ead007e0e7802300ae1e044a2877707722a743ce89fa803b007400f8783124e3174292825c803f008c1fb801d012a0a0432e801f20fe01d410f802307ee007404a8281178e097c32e8c5f04e2007c83f883304520d840d08ed10e1a0414288814d0f5631720d0cc5f06c23fb480c81a109d6317469d83b7053e1eaa114c6d906660dac1ef80f51fd9087e00f8b1a812b1494011801d07ee025c43582cd128a02544cf87a10c1a0b2462f8277003e41fc114853908be091c078836108ae19846f589850a06087c23d4247812a007c30b8b1a845344fc619421f8a4a008c00e83f7012e21ac1668945012a267c3d0860d0592317c199801f20fe13fc5938b1b0e9624244658bbf0eaa0e2c84284eb0c8644fc0b64095804600741fb809710d60b2416689450a4a007c83f85e50f5601d64a1905e803f00741938075012a007c37d801701ea04044ba401f80460fdc00e8075012a0a0432e8c5f0022007c1938057128a073c0d0900302d60414597891f06c22c0c5868a4f14d6233428d40958022007c19383f70046015c04b85250dfa21ac3cf8945059205ac4cf8c5f123e03e419987c1115225fc5818b0d14d62acc51885eb158d01d600e8327164201d437e8945133e03e44634075803a0c9c03a89450df62eac00b407596c22c8200fc32707ee008c37a8945034227fc4cf85fb050219748b8401d87ee0cc400e822f00ea007c04a83270dea2d844a2416b80222b8a04ac01d07ee0cc41178075044e418a03ac3f70f0631745e28f4520a9007e1fb8331003a46fc590822f080a44940938b1b0046015c19386f515ee35444a28cff0b7a400c48c8ad910e23ef200ec3f706560ccc19882050046015c00f81e71a02087c1c4801d071602540ce84db128a317419386d90c721e0c03a8b031aa2293c53581f50491007e00f84ff07ee0cac1998331040a449411988a7048e429c83f84db10662c9c36c8baf02d6238c48f909507162fe48428e5d1746097c3518b0882d71f04867401f89fe0fdc19583330662008c04b80930a4a08a42c482d105921e0c4a28381071210cc0b5836b003e035c29a899f064e183483f8b27160214e422f86430a06233c48787a48a6b014459a45258126025c1fb8023124e3e9c166886a84bb06847a2825c8a072c8458a8b0317f245721efc4ff0f4a242447086a314962bfc6318a66855f2c8458a8b7f16050a7e04a85250a690a068928281055d091e1fb832b114e0cc410f8bcf048e3c3c19383df053e400c5a985030bf52f3e73a8d231a950f7e453832721920fdc19583610662089c199836d062e008c02b89450db21bec00b817b0c720044571891f0f8222a45fc83de91531d2c4d086638ce21c3a31ccb050c722c3a1efd0c90046015c3ae8b21162a2c0c8df8b0d15662bdc6a88a310eaa2dfc0da89210cc6239415c8b2b07bd01d627f87a51f8224244878bbf11b21954587807515e1140e281873885034494140806d11512f1e825801c975f0fdc1988f2d1e3d00761c0801d07112eae07a8101216518e636c8b2118d20cac1988783066618e2259c4b30d6120ce3bc88330f01135e26b89dd21912e9e23d8b2096bf1e74310468d84f60fcc34649fb95ee2acc5188a6b16420d246c249b385fa39c44f8477b94d226cc58943ed87da27ec3bd8b5f06520b448014b678a621e525afc77718ea400a5a8c00521c12d1601180568b3f167c2cd858084c31a8c13086a095db2f946304aeb8b921f324e5c9cb04cd2ba613d8e8903764682573c9cf204a0e121dbc177076d19760f3865d1a012b966ea8b4495c733fc3aa8a61073e2aa2570cd2500e52b7e72389da959b0bdc097888d1e752aee0d683cb08352a9e014802b062901a6250849b00d12a461a58e8e8d4b208c1d982671d4e1a9253cc28b1e0d297e5b49041002d290e8188e890d5e36ac507442b8b6e0bec2154a17899a1d823fcc0b909c917ce10b81db001a1aa220ac0b3142d0c0e1e085f3082a1fe414582870605072e1e087970396180c27e403f84d200fa512c00f100d271e17d83cc9303226c2e483b492cf172c8788764916f07d415943e787ce40da44dc909120e2efc5d2827f0ec9224e1138c2d205e33922d4c3b901221c042428c2d0cca08143378b5089cf0c8c45b44cb80ee2cba239c3d71e3501de3cf80771986400a03bc79f1c2e01da235c48521bd0b8672e894504f6400a00ec16b003908e6746869680af015c56f4143840a3b6a046c0111e31015e0468aa700ae2bb452f8aeb194208e44c0405795c2271c53c808d154e2ba43c68abb0c02259c33e8aeb16ce2e442658909177e20e4866805714be0e7c7758b7915ce133c81885052356290a02bcaeb011a))) (q (ReplayFast.packedGroup 6 0x2efc0f3800b15e2303453241e794aa303453d400b881a008c02b8bbf15c620e43ae868f00161d5c2ce85a30b4226744b58a610d8e32c417a8007058a23cc0f3400b977e232c206802300ae1d74347839f210a0e8c1d0894f1e061b143388007058a23cc0f382ff00161ec47668a5a83cf19c43a58907169e243c46c8899078618141098cfb183e13e437541bb881a177c864898315f22c145878a8714da19c431382f50e9624244838913119620e444b88990d562d3c3e28fb90a620f0c0b9839d06821d842b284c7099a191c0f7860508fa1fec4188a0705b6167c61f813282e714c417a819703de181441889e1036606d43ca4075803e046409e8095039e1a3c11b840d2192008c02b807513062a7c57c8b05161e29b417b838d0ce2189c1a58b730e96242448988cb1072214444c86ab0f8a3ee461d853103de18141dd882710621fac88f89e1036a387203ac40d0046015c88d81bb121201d42ce899d15e229843388d8a80eb05cc577807514c105ce0b98afd14c60d2c0efc401178505ce2b08a5b00eb0d2c3318bc2803f046411b813d012a073c20690c90dde008c02b8af716422c0c6a88bf914d601d44348173198a04e454e81df003d05ce2068bf90eae247c41d8a6b161a189c4bf8a850bbe0bd463e888d03de07dc19e86050366325209cc1190dde2514346900282331bbc0b981391e7a04f40e7809503ce103408c8a6b14da295c7e08d5704b9046620690c9043e452c48f883b0f820a6c581811915390a6e7e08e66843f2c8454f8b05101a29420f3c02300ae02540e7813d081a43240f3859d16422a7c5828a51101a29b20f3caf715f22a4c5228a611f8201fa09cc173027241f20b9c6ef20061e040b981e71f22005a0f3c13d0272073c20686ef0a0e140434586b30e720a6c34c4173a006152a09ec1390dde008c0b98a0d1d1204f45b490031ff20d144a290231d4904f609c86ef02e628342598e89027a126404a81cf081a432401181a11c321a1c752823117d60e2c19a8b211aa2087c80287568343288c3324173827204f437786b1012a008c0b98dc10592079c0388f4f1b461a1c11881a120e10cae41c840d03762a7c5828a51123a29b20ddcbbf0046015c88d8f131526190453041a1a0063a043c04173812a073c20690c9004624f4703866f02e62c845818a9d1aa2293c0d0881e82e71034864802300ae07f40b98909177e20e488d914b1e2626745498a45197e29820b9d0c91ccd04e60e7840d012a008c367832b02722bb439081bb1c0e37045c34139812a05cc4ba802300ae02540e786b9065605cc09c8b2f071d04e620690c9165e2c845818b0d1aa22b6409c8627048f14a473d4173865625740a786b9012a073c20690c90046015c123817315ee2c845818b0d1aa20dec313891f1232249441d87c507ee0cf447b43f786560e3e0ef8a9c82e70e3c07c854f1b26036c2fb90130a4e05cc29c438f829e1034864802300ae0fdc1bd891f12321f041c78a71152a272454b438f8f8220ec206838f07f23d342ef88750e9610047818afd0c7a39821fcc02300ae14bc2988745071e042420685df22321d2c2008afd14fe1e5453243f7821210348648983153e2c145878a870ce2189c17e89f9121229b441c86ab11320e345b34247812a0ef40118057012a073c35c832b07ee091c662840d219216741fc801f15390fe62b28a2b145219c477e834b12c50fde20690c915ee2be45778af1144e0dec338835717810ef64638b20848f1034864802300ae091c4da8a1b0f8e3fbc2b28869153a3d045424247881a091c86483bd1342231c1bd891f0f821d2c33888b8877b2bdc5908a9d1b0a28c21bdcf1919fe2a4a195c0950dde008c1958b69097a1c841a2837b0bee152c2a6898d00ca11fc5c489b086f71bbc52f4341868219c43a5890911963ed4313864512261f144838b4f112e0bd463181ef03ee226435583c30a62181423e87fb10620b1416d859b0aca130c61f8a07067f04cc2c0432b86560cd604a8b2e86570cd458186ef039e025420690c912ba2bdc59080231aa2015c35c8cff123e20ec49287c5067e0cac3138b0d16d212f4390834595d2305400b433f829e008c02b852915b20cfc19eca850a5e14c43a2897f081a2fe453585df067a323c3ca81ef03ee06d43028c9486572c8401186b9012a073c20690c91aa225743778e7b066a0cac19fc94505c226bc8014335812a41ba195ce2b1509073e04a86ef0046015c1958ab316422c0c0e78077066a2b6458685290c4e0cfc35c89dd1aa22a7447b891916b21d6219fc33f06562774559433f86562c0c5598335161a189c011805700ee2b6429486ef039e025409c888f112237a410f432b812a132c195433580ee1e7c04a86ef0e1623d47f085fa8657025407542298096382a075caa90ac22a8a04ac6ef0f3a1de419386ef0f3a135404a837b045203ac377879d1fa20a7e8ac8b0c8453008c65781a31e8a2f841658ea52342116c5b540eb87721354377879d012a08a41fc80ea84bb1e4c77640eb9fa21a3c01180570c2a042430085df049209744bf813915b22b1c5598a9d16422c0c2948673071e189c64389b3113221d44468215042603ac07488691192214c627837106e604b41388801051206e4143841684e3208c1dd8e2d1d990976852840104e209742948adb151e) (q (ReplayFast.packedGroup 6 0xccc1778ac714d625fc1bd86b9015625c46fa90710f12232446788cd174a248439387650c061d4a3c4c9c50c9219bc33981eb161a095c2698221044a120c7fc871781ae027a26ac5df11d20ce42cd833305de1e8c8dc840b9f020aa615482cb80c207243d183d30a82189403986d51f9a068c38b80db09aa102c29c82cb236d142e19988e90672166c2ef82ef08be142c3d181c91f020aa41e980611a2201ca123c24715b11e0672d860701e7134c079854c8ef31a1c60a8b7a8e2b414403b90708a17166c2ef90710a1601dc828450b8672166c22f833311d2177c1778b2115ee1ae4055850b00161b344ae83450386036c21085390b3216d43a985c31695142e2cd85df158e41c4248848b00ee0ce42cd8b211bea25c4535837b0d7223a42ef8333068a05e446a892b18b62c3434384d3182a396c24180f3002e153404f85bd01ae1d941108bb2867302ac285833914d5166e59f8b1a88f725fc1ad8889019a0a22185c1ef0fad05e64658bbf061503560a0838702f2035425b805685d303cc26942a985d20aa41b3442187720f4421b8fcd15390e3e25a86ae85c7068448b859b053508ee2cd8189896a16bc14d40ab950a2cfc055838f150a142c47485df06660bbc7c0878881570e3c542837b14aa142c47485df07161c5454182ef0d0e29fc313878f14f611ec3d183b905c60d1454387850842166411d875701563f3448c86e71e9a29c45d2884f10ea1da42ad8373031215ec42644218f46072452a84210b7a0482210ca850f0a0ee43b4878112560f8c3bc42e38a16177c0e482e31e8a19ac28f842116bd1e562b0838e8e2b2a1438a8b3e8f13158453d471591d2177c1778a8514aa142c543878f14f611ec0e487a30e2a0ee43358091068a29c43c28789000a24ac8a087688f1f0e3c2b08a848f130e2c542859900c22a1c39b8785213d1e0612491dd0c3d13be0c184ee8ef300145384777837a409a3bac14100ad0d3e1a782fe8e772a1c00e8a9e8027454c00947219daa031a386c1490b251c2e00b90271bd5166e2cb859b00e5004e00980168dfb2e5430a42d185ce0b4439d46fb9f9a3f242188e40859b0b9c166873a8ddf1e8c699873f012223fa34dc1470b62164a310c51f0b5e188234cc5ad0a991a0e1eb835a8cc70ee48dc4339867228c22a9c853125a0dcc1b8812f025a1a4c13182890eda173c1ad4145828a364a05dd113224a120c0cc819d0aa5023e17780bb011d08463178c5119f611e410885f285730ae44e5465d85ea2a7400e8a848c831d9c371863988b62f5c1da460d956629ac4bf876717ae183436c86e3035a0a240dd91948c1b116c33387668c13051c1c146078bb6163c00b45f1869a28c21bbc37706e204b42b942658eda3d7c495852f10a20dcc132837080c729ac54285df00c5178630282c4835b06cc0d68038837729ac5948e091dce293a046c5e114b229ac046879314d902365348a6b14b606ec51b86831b5e29841938a570016178452c8a6b1cce24245df808d14d906ee52d81bb1b5e2984534832714ae002c2f08a5914d609bc53685df14c6004478c867d1781079e2f289d916d2467400b41bb83ce29ac5328a630ce2178452c8b45037629a453686070f2600442f841bb8bc206ec535460794ce29ac532867114b229b40dd879322362f0462345fd8c5e026481f45f78c5e1b745ce45f19dfa0c9c00f45ed966e27022f5c50b237223a22f0ca6b14d201dc7c343ef841e28443d342e391d21e841f782e306663a0c28544038202100a0bac35107860014519411f86c611040ba811e8bbb0bdc833446b8d0e089c235433794b203ac2ef8d5706a2287c85191b5154907863a181e080fb0cdc03e400185f20002011c7450045165682890728a031e2428044b3941a12ca2b6c56d0bf912e62b684b880af165402b45938b26015a0a4c14900ad16ce2d980568b6b16d402b41418282015a0a3c14700ad176e2f880568b63178402b45af8bba015a2d6c5db00ad166e2d880568b2f16bc02b45918b5a015a25ac4b500ad163e2f68056896f12dc02b44af895e015a2c4c02910c1153e3cb87fe8477137411d406b878e01aa000c0010c0d0fc619d83f08a6b1e3c304452599b62102288c7a30d3514061a48d1c89d73f6c535416982d22c8226dd0171509135e7f88ac689830cd44dc44a78f1e2aea1acc68306b111ee1a588ac85471e84151445b8f1e129a22bc78d22e910ce01687d4884f00ac3d84417a3ba421a202c3e91ed10b1e81782c685bf1e7c6ae407180e20b7a0ecc29703b10116005804487f31f9458143f791fa2c321e1c96115390e867ba8b0c871f45dc563437ba1a22c0a1a2d0b516450cf67508b20866b350c591432d9a8e293a17fc427149d0b268138ee681d7373c1a580ea82733ebc4e98138839f073c00e429b8b1e015a12ec59100ad09662cb805683cf002c53441bb94b20d5c50c8d570bbe373c8da8f86827b29b4590834b156904e607c83610659046613d8b1b164e0fec1c48a8307720cec6484003937a000c49540bb84b20d8c02740959d2620a203ac4a71fd60d6a011c57d0b06062405d400b812a002c837809500162cba00fca6d0b3a2982005c07502720db400f8119046e14ec09e8095039e1034864802300ae1a3c2ef81bb001624243a58401012a04f4387801e801710342ef802300ae) (ReplayFast.packedGroup 6 0x39f403945c585ee0e4c0ac830e8b370be44e343bf825e0efa2cbc885158d161e1728c00892b0bdc302867b104e387c162448783de181424a88310fe227840d984868aa302644e144e789ce1762291c6190dc21a8227cc4f90a3b02146b4451195de19f455e43ff83de18121e9c8f907fd0d5e257824700ad0cde19b83570e490d2e1a5833686f743645ab43459176192a19cc7450b050ca628b88e716190c960e483d286370f840e491931c7e0f4c1768ef9221d0c6662c8b4116490b4e5918b73062a319c07d82f503d6294c4eb8a8884c7170c64f4257882a034211ac5c50769070e337868721ce293a0cdcf8b237637120bfc05712b20e1206ac3011169031e25a829a80df0f84116832906620d7c0824021804225b45c4806f097102ee35386a30dc2128a055c0bb20e202ac2c881c30bbe166c19988e906722ccc0e480ab168a46e45908a6b018e3f3454e800511aa3df406a8ac70f460d1405d8ad902fe3c5c586837b11ce145c26e846d0c3e16c429c8f6701ad05fe0e185df0b360ccc4748339166607240558b4523722c8453580c71f9a2a74002892b1efa0ee41a286d905a61db400b85bd0336164a063c7a30b2e411431080908157070c59081c3017602ac54e85df11d20ce42cd833320e2072459983d31f9902ae0e180bb15b2177c474833901aa02ac535859b018e0d142e68529000a228446a892b07a22e644de876d15ee1e0c36c8f171ef62b1c586866f06f611d431386570636151a063c2ef20e205fc79791b88177177c2cd807711d2177c2cd82ef0156070c06a833906660d1405d8b2104c62c340638b3323720e2c1bd80f720ee148428f8fcd010213742d690b681032b1c339862714d62a7400288d51932210c1dc853b05ea25fc08481bd046a214c446825701021b9c32a42578a5e14ec084825702f641ec00b425784fa0ec419287f501dd08d65358a9d000a235464c884312fe38bc8b5812f04be195435986e709720ec422187f504fa03bc19241bd8a6204c484c40f7a3722ccc17786f30de226242f383e5013e15448219045054a08d438d8256818f070c19985df11d20ce406a859b0176098c5868b210d1e0d1456382ef14d625fc0558af720a203dc18c866f06f6189c5758441007206f418980c71a2e0ed41458e570d8e07dc65640c781aa13740e18b2114d60ce44958005153a28344d8814901ae031a26ec4b70d5d11765f98cfb08de11c41dd80ad096e2cdc22e431387ae1b9c10a89a6837b347c48c8ba5037a0f5c4d141bd9a3e24645d28d1705ea189c48f888d107623342d383a7029e2bac29d83b5064606f47668313019a14ca0dec8250d1e38b42058a9d07a21dca01cc62715d62c8417a897f0b3a170c5cc803900b20e9c2898c8b123e2464373888d174a14c42978d1711120ed413e81ef0fc2209413540398b86189c2208aeb037a247c4968c111a2e3fac01c41bd8c4e110446681bd0d8e07dc32241bd85ea189c4468b99059e0b140de882b0c0a1b9c13581ef04261f8a220c53d1672313a21bc21303c506f62e187330eca06f4496431985de0c6439c41bd91ae189c33986c5111a33ec2f040f7a0a22bdc59086d90de61bc43cb81bd01ee2a740488437071611040d281470b3a170c6454441a0a22bdc59085bd0bb61674645431996420bbc5358dab063201bc28e8441153a1e5c36c896488830bbc04889650de61c7460e43199b56148c38e86ae84c70bbc343831901cf368c06c8d75115502ee1a2859b0386035419c88e90bbe0ccc8df826306322bdc2208b2101ce02ec36c90270df21ccc07b83e50c0e1c5205dc5df11d2166c13184410d0e161c0489139012630dc05d40e7837a039a220c3330bbe23a419c80d50b36098c18c81c3237e0d140558a9d09ba3c5c3bb844089bb0f4457b868705de29ac3c18b210f2e0e547638b99139a1b6409385bd0e723d24332825d09ba35d2220c3330bbe23a419c80d50b36098c18c868705de148c822844086331a1c17791b91ef6144481389891775098e1a289710386177c8df853b015629ac17a8339161a145c3178319153a1e9c3cb8005072a1e0c8328787125607246be85bd0c3e16643ac88df12422464472884f0d421a8c79284f304c6175a3d3c1c316410c660e18b21068a23a42ef859b05de035419c83190f0641940e491b901220f8c69c89aa86330d140e18517161a46fc4b88ac714d602ac581862f0ce605e446a892b0632414a3cbc0051ee51cb64aa872c8f2b12d4048478f99f6195431883cc8cab33ec32a8653042a1f423c4ce8906751c560a381a48c073a2450686af096a12dc2578091002e17ae7e689de8a17347c2d38c80871f1c041c744d58d0e34ca073c68701cd10862de829a86330c643b3440b8d5e24fc25780728677477474f4247828e1bcc25941c3967e02ac19d85df118a05bc2f540d5867202ac47485df0666166c17780d50676070c53085eb0f46102a0e1c79501ab177c47483390b360ccc177837b0d7202ac53582f5158e2c8428584d515ee03545a2800b0b3a25c46fa871519fe091c48f88cd0f1103562ef88e90672166c26a9051068a2bdc5908a6b06660bbc35c80ab0c061b344ae81c301b610843c789cd0ed20e2c1ca892b153a3fbc2da80d48f1f16f42e185b505060a6a301c5df11d20ce42cd84d520a20d1457b850b1642)))) (q (q (ReplayFast.packedGroup 6 0x29545378a63129e29b435c80110d8a22ac37685151ef6298400f85c303aa1d2c5e1890712222e9446089bd0c16056c31f402d94c628dc7008907169e2e944848bbf119619fc0b78a5514de253c5368a69009a00b452c90d9219a302c7e2876717ae021c2de86d902763bf43aa8b5b0b32446c2c9814104723c344c2828b0c72171c1cb82ad108108e66e3895d096504ee36c8b4f174a193435c80110d761b1414488ed0dd20ab47468f4d081616d4063402d809a29a45318a371c02241c5d2890f0f8624245df88cb0cfe05bc52a8a6f129e29b4326840d01a63bf43aa85990716058c09d90ff14c2295c2d28d1707520a5401682b314ce1a5c37683b90c0625740a087750d5a0e1209dca6d14c638044848bbf0eaa0e2c33f8efd14d2241c5a78ba51196253c32686010f4626143a18dc70c523ad474686ed0d2e0ee41e88a570c0624fc304895d0476005c0e3836481a729a45a78ba514aa298c536864d0d72004435d86ed0c06295c7a683d11d6a08e2026ca63146e38044838ba512122efc465867f02de29bc4a78a6d0c9a034c52c837b21b2280c866804d238627645eb80870676296c156869706b618a4627828881a729a45318a371c02243c3e18909177e232c33f816f14aa29bc4a78a6d081a034c77e87550b3216842d18a5b0ab6297409d8285052a1c640168a150522080c3258a5714ce08146a281e908be1bb48068a1903af035c29c413b82760ea2069c40d14c628dc70089111182241c5d2867f02de2954537894f14da004436386c501a62f0c0eb90ff14c218fc2e18d1702b60fce7f5856113d5075e35c840d129e29b452d855b14ba27640eb839914ae159c3c48a1883af18fc09dc5671661034e35c8a3714aa253c5368751003e168c1628a5b0fde156c52e89d90ace28640698b310f1204ea0b7ca6302de075633e8a5a82df12ac52c8a6914de298c4a78a6d0e96242448388cb177e2384866816f046e40c45338dc7002225047858c491e1a058c1448427076600340eb81d510ea02ec2ba86a682df05bc6e7439794da1d2c4848bbf219a14f44a78efd0b4e0a241458907174a116c47088cb14ce119c3c586410cce0f24352404d8e96241c5d28a6108b624444608909177e29b400f85c304c62ee404d8bc31fd61474208804c82df1d2c4848bbf1196241c2558a6914de298c4a78a6d0c020e5c77e87550716446c1f989851b8e1bb40b78f3d127e182411d801687e7058c536911b14b243345d28a69129e16841448a5b0ab629744ec8089204e005c156822f07e6212c8068d4f0042299a414c55f004d0e5e3008a6d14de298c2558a590e9624245df90cd120e29a44a786b900221aec36286ed12da0e3c1cb88290a0a2f0c8a6838b048e0e0a414ca6d029e021c205882892db2e9452c8a6f0c9a470c52d855b14ba27640448017055a3a2434b88298782295a255ca6914c6402451b867f0e9624245df88cb081a29a45378a63129e29b451b896d21fe2984414853d07c2265c77e875519fe169c1c583a9070600b40a084ab14cd265e53686b900221bb430184b3003e2e2c80549898f460d7c0e4903b0c42048c00b498582c6191478682950a0925c6173801692db296c4d2855b14ba25ae706837492c737d432e887492c30e940fb8e6492b332ac5144955800a2a6a4a9c1ef111125166558a30927b289c6558a9280ab1bd43cf8054924f1bb430149178f46072481d8b6c91ff0c3c5fa87588cbb0bdc32e48fd874a07dc4fe42ab8dce0aaa47cc51f0cd5177e0a78513074e25742d68bc3048e177a47bce5512361e145df8e571d16001444b85cd0a263af4144880b0c320eec2268f5891eb0e9c5e1816116e523a62c988df828212ae4ae824684471e8c177835d07d640a43798223095641da3efca8516462c844bf87de83c30e5449483d1107607823efc9e90fbe2aca01ec227115a0b247738cf11b7a1b6401e48c7827e20dc49448c58e122aaa45bc3f1116e28e245dcaa510be29da45cc8ad149d21ae1d7886a916b2aac5828011168122b63d182ef06ba0fac164407b80f610f2454c1f50c52232c41c802d0c8e32dc18884650726265c39148a1913221d442188371af23c8418848958d022b1a3c5c78b0b921b8464f4829905229ba11ac52f0a6211f41fe8069046a167a442c2cf009620d4705482994ae1e2c414484d909a299a1f5c1c107d610fa435c091087921860a0858c909b0d4451648418c0e031a2efc5990b25031e06385de906714b423e481fa28e0bfa070ca8314d22c2c17a8d5e8117326c4e18d7901c2022a406c95306a228d40e4903d16d91ffe23e87f3076a03bc5a147c7842609ac0f145c183ee0e6c63e42358b8208d22fdcc830c89028e5a680a283e70f1c48489071132189c3e34137826e17ea015c5c90b9600aa016c6290d7e07cc322402b810a06b441a80a6805300b4014802b1dee253a3f2c9e90ecd1f8e5688fc311851f5636c8ee6866f0ccc19b8d57177a03d416447c78f1a2e945a791c304711ec63438a0e8f57128444444bb9f5e0fcc5b6425d897609723d3cab30692382451891b5149d1e1e19b91b51aad10762d6854a814f1074053841a8eef077410b47738b5e005a39cc2b91d9d1c962cd830c8e0307d46d446558e021c5432a471b87f6005a38ac5b1002d195638187010bbf005c0a385928bb3) (q (ReplayFast.packedGroup 6 0x1a52021c02d008602cc12580c082db0a140fb8ee51f323984064816d0c91054641688a5051227842d181af02a215a429485cd0afd07768e1884b0cce0f245c240c18c9a1d2c77e89090b3216744658bbf000a336c5a087550f6e0e2c0b78a45147628f45268a4b0dda1e8c51f855b1482276401081990a96153430d848301821484236853883331e8c8d191dc82df3bf42d1874b1212232c66d85a1177e395c162887b059e20d440b828905162d044838b4f174a243c3e18897107207d4631800d05661d0433b8cfd17fa0ed405885cf0fb2327a059c043005a260c58e833d14a243945d3874b068a1d043a1837d0c5218b4315890908be26ec37688cb107227b4064838b02be07540598ab5043e07cc548893f150e0a2416283bb10f6032c6748a330ab62b6c0b78d93166a121442b856c8167032419e874b120e2e94484885114a210340cc80b283ab1194564419987160cf43a58907169e2e9448787c31212225c5288b1d0c9a0a141c88a1504062a7c10281e902de2be42e1826317723fac1dc8199150e33f428e84f51d4616120ccc6ed201619b4198907503323fe46b9416f9f3214e2059c15f13060b3c144882b10b60eec1d580b100820de43b382bb04d1010e01680430166092c36286c70c9a1d2c484890712261f044658bbf1072225c0028ba50f8a144c01482cf05160a2441a88030fee05bc1cf8679192e470c42f83b9079216741da84e90b9e327c27a81d5147227840dc81091c7a0dac09980130b0a14a452041d583ea319c18689ef0e8a16120b7c6c70d8a1d2c4848bbf0a260b1443d82cf106a205c4838b4f174a243c3e18839119628f400683f102c102ce021802d13062c7419e8a5121ca2ad43a5821f1212243c483891112260db44658839112e1f0c5d288c10f8a470c0ac80b3027601340d980d30b860fca059cab51e2202cc884415980b6133426784c70c8e3bdc3a0862d0c561a542c187fb01620f32059cab514a20cf435c82850d7e3c447708203162e0ee410281e90dda19b477a8d4e809b1d2c4838ba52386244c3e28909112e20e44658983009a04ec1ce8cb118ce0c3432380b302a605643a282f90672106c2bf84470792173c457413ba386260c3b082890cce44d4425404d9306034c02640438d7200b4326840d04961d2c0218909121e241c48888cb177e20e43e18ba5169e2304014813b00221aec36386c5000a144c45b828b02c2293451c8a3b0dda33f47448a0d09661a5c1da8231077213a427685cf002e05bc522859d0c161594433416f947e156c520900d23ba070407e81a482c31b1c3a58909177e144c36282cf106a0b74162887b102e0a2c35d8907169e2e9448787c31072232c0fa800d047a065c67e82070ea20ed430285cf0c6d04ee3a58909119620e40148907169e2e94206864d21ca2a1c17a8cfd027643fc57c81850b861af426684cf0d3e18da09dca870e96242441c8bfd032e057c14c8907174a2d3c67e83f114a2243c3e1840d0d72193406a8ac90d7a156c58b86970ace2b6c87a8a3313b21e22021c317081a1ae4016864d0e962424487890711962efc41c87c3174a00a4021851300221aec36386c5000a0b3c1628817106a218c479887b001a04ec52285c31772259c5e8413b82762932006c1f505660b7411e821b001a00043168d45053a191a09dc7a30dda28ec51f83e109663a242ad86af2016443c4d58a41095210bc00940438e962424465883900524394021813b21fe2a7c6b9814199560ef209dca510e96243c3e18909112e232c483840d02822b244d2813b01aa0a4c2ad8d451c6104ee48488971072058418a831102aa1d1409d857e82c303240678e3f1465050626684c70c8e1d042be8ac9134a04ee2e685671c61035641c88cb0ec20b3c1628629106a382c5648ecd0096166c0c288a910e9010e8728a510e96242446588390052241c5d2890f0f86225c20686b9099e034c06a90ff15f22a7c0c285c304c62ee43a282fb1fd61b6409d8b170ec228342598e8905261abc887823d095212b4102801700863eda09dc5c30f161a4430c40d581a6133c3008ac91d9a16ac02688b305321c92069c16102c60c52026c0d50b5500b6016823702de29bc531804d01a643640ea8a5914d22954531894f14da1d2c4848907010e232c5df8ba5169e4334605876717ae16f436c813b1dfa10645ad859914ae164c0a082391e1a109c32240d394d21a1c11b8a6305de07542068a6914aa298c4a78a6d0c9a1d2c484890711962efc5d28b4f01a61d4c3aa859902c6077453085a51a2e08ec14282950e323c2c3228a5714ce1d0c37680d91d1a180c039869702821dd41dc86ad0b190776536874b12122efc3aa838b0ea6241c5a78ba5119629a4531894f0c9a18043d189850e86371c3148eb51d1a1bb406c8697132201cc1dc8d0c809b29a4016823702de298c02681d521b2296452a8a6f129e29b4326874b1212241c5df8ba5169e43341bd8c0b0ece001c2de88170a9a037c791831f057e077410c404d805a1a1c11b816f14aa29bc53182ef009a0754206894f14da19343a58efd1212007c2d085a311962efc3d1875504760a1414a87191e16295c53386ed01b21cf403982918a3e071c435423b8e96241c5a78ba51212232c14583a910260bf41e88c9b1d1a106410c404d805a0bbc206868702de) (ReplayFast.packedGroup 6 0x29343a581f51212232c5df88390f6e395c7598b1302a21ae43a9816d81a614120a8c6031d12195209dc60104961d2c48488cb177e20e401490bf000a395c04587530eaa25dc759916c81171ae400886ed0c06030a021c02d0086022c583813b06fe2aac5808c0901fa2afc45a8bbf0ace282c514913114f904ee021808b16020dfc3438d2915a22afc2b38a29237203cc0d187788117010c0458b1f0c9e00b40228b19130e2c943008acb0cfa1d2c3db89088117010c016808b02761d2c33e823102a22cbc55e8aa3131a16748988cd10f9629d20a8c13b0e962794300823102761d2c33e808b008608dc01681dd01fa2a8c0088ac3073e2d040a8891f119a20ec0b641dd846204ec3a5867d0116010c0168ab912be2a8c30a85290b9a0e7c0ee89cd07720f1c124836119cd0776008863b20621b0c1244151968224645d291c3073e247c41d8aa7124a1f14438892111ca18a40ee8801105a05444f0805b093606e45c186a702261b8c3708c39004a0b6c15c8ec2846304ec3a5867d0cde022c021802d04622cbc4f282ef157a039c4c6873306c603cc26986d90a1a120c61b87170ad908c63a5867d0cde279417787a303e608ec4ec80fd046224643aa898b0716024421e81c1204e3b2400b84df1d2a09b436a423181fa2b0c314900914ea0bd44af81f3174a2df45a7887507e233f4118891f177e20ec6df83b907a246e45468a211a260a642ba8847074a07dc5fb42998c521e8c1778b830d4e1b6412f84df1d2a3f3404e4231969e2e9472b82308477080c48c8ba5157218543318ebc84071e8c3aa838b1676185209dc08b008600b448489070f822efc0028ba5027608ec34382030f522b8c0b586b90dda0a0e39a8dab0d5d08ee72b851312f62a6c558839f16f219e48e190950d721b141dc83c91f4a3a241458ce7076a089c1b084e90662005c0808616840718045df820301fa00445bc895b15462abc33e87b681fb1a1c2a486ed1b46392c61b8ff923ba03f42a64203977e08ec33e895f1546080c1cf903109ad08ee3008839177e232c01487b7047640c4557801116f108ee101855b1175080e551885f14e904ee045802d0086080c09d823999822bd209dc20312122efc34382ef027614440738cfe82770bbc8048687040624245df8e570a26241c5a78ba51072232c0148b2f01ce1d4c3aa8cff0da216841c58a7b0f6e0a2c17a83f119fa2bcc1da85a90dda392c4b484e921ae04ea073c6b901ce0042101c909177e395c4838b4f174a080c337867d13ca08c6289900905de1e8c0f987530eaa16841c5895f131629d4145828907e233f41da84e90b9e02443b2843d0db2199c0e38f7b12ba2b0a101c60112122efc72b8513120e2d3c5d280051072232c32680290f6e080c54d8b1300622a0c1f88cfd0d2e0ee410d89d904621d4c3aa85990b420e2c14583b50b9e327c36c89791e7a0e0c19d84b084631ae43628e890516005c8ee83b50a9615342e784831baa03f210dc74915ad080e5d282ef0f4607cc3a987550b420e2c14583670c2a276410185bd0b9e17442a683b518460ab400b420385de1a1c64f87690db20ee47bd8c37013a0a9c112808e83e71a1c35c80110dda3dea045c0430116045455a8b1d120e07cc56d815d0d0e080a0f9c89f174a14a42e688c31d7a1b641dc9109044e19a4198846f2335022e045811582ba1d2a045c15d163a010c8048a87005a045404581fc8277277c00b408b920e2d3c5d283f119fa242447088cb05ea2c744c182370c9a028409d8f99050a1b3c1be8b170c8a22646c881ef0a52181404588270762099c24f86a682772c743d1890910720bbc3438ac90ab62b6c4ec8549129214e4064830f1cb60e2c00b91dd1846153208ac043005a045409d815d8cfa2b2209dcab5163a1a1c326874b1212241c41c8ba52386057409d81f315b6080e56482030b7a03cc8aa42038e96241c5d28c9f18161b647738a868277133c09d41f3920e14a42e68f090c6d057635f85c1162e40c4543413b92261f144838ba5156a2c7411b813b073a057420d89e122120f24416903110962c5a08acb1d0d72402454381fd01430bbc34387a31ef61cfc56486d9204e19f422c874b13262a7a021c02d00862c1458380a1022a2aac5bc81f1923e1f04125874a821701640f882d902160c5420f82fb03723ba406841158496291c5808b050e9601fc77e8909152a16745df8aef0eaa0e2c55f855b15a227640608567145103063d181c906ca0cea050c24b16022c1400886ed0d72291c4b7874b00fe24243e08a95177e12cc35780a11556325c33c859907723b5414140a1960a004435c8b010dda291c03f8a950d5e1264358874b12122efc289893f09663a244838ba5112e1a3c4b7864d01822bbc2ce85c304c630445dc8bc30b0202847f5886d0716061c294851d097e402c56884e90972273c08a40c196023e643d18abf0ab62b444ec91dd1ee2005a021c02d00862c94529833503ea03046318efd068a1d0c2cc81e988be3bec4dd40c1964a294c7008909177e232c41c81f5018206be3898ab681832c945298e011212232c8c68b19163e1bb435c86af09322efc7598e57130e144c1678835121e1f0c0fa840d1c162b2c059ce011212232c5df8eb31cae144c18087fd058a225c41c807f03ea3b34025859b000226ec18686050ea2))) (q (ReplayFast.packedGroup 6 0x260c5a282f7027e0e346c8852902e62b6c3b78a86822f1bd43cf8f16822b002c1be8b45064e2a7c0898529027e241c08a41138f3a3ca456d40af8f3a1a1c37a87370e6a0b94564851f1a16156c00b819f176a2b6a050c02d163a002c1be808d14a2439419e8ba7014202bc06a8a9f12ae007455a8a87073a065a06ac393107d02be19e808d163a002c1be90e514a2380448488cb0c8e20e44838b17174e1afc35e8983168a0c0416287f110f602bc00e8a8705ea2ff46c888750e46159c14e40af93062c740058b1706fa2e9c35e86bf058a21ec18087f1059e20d419e808d21ca294470089091196191c48787c3120e2d141958a9f1c160bdc09f89bb1b221dc439140a194a2380448787c3120e242458e800b162e1afc35e833d13060c9c54f821f107e0e4c06a408ba3ba152a03fcb4f174a0f445db87688063181444c402d806200b43274043840a02e44ea402d8062261c5838b1f164a010c01686010b222b2c33e874b1212232c5df80050f6e395c5508b190142011435c8a530eaa18d477e4031808601fc0188b0106fe2afc343855b0ace2b4451482e90d3100c60458239163a00b40188ab1073e010c2c889e50e9624245df80050eaa425454d86b90d360e3c74b408b80fe00c4021808b015e1ea43438b2f131a134c07984850c0e1be42c341098d0e089c08d902708d6161c00b40af8d0e00b42c881130d36409c02e80af014203f44ae81a10ee902be00881170492185417a8109214a0e7c5a08ca51d36247c48c80af108a2e941e38c0b0ece2f5c0c6853f09c9044e3008687005a446c08990310dda2dd407e82e30b7a16c42d789cd0c22005a089c0110eaa247c48c89250f822e943e2874b0cfa2a34551913d158630e47638c8d202a2f5c37181130f69022e04581fc8237051c08085db07ea06540d2408b805a010c018807f046e00d434385910d36409c564867d0e9624244838ba5169e022c08bc5ad13b21a642a4811681172ad43268adb1dce022c66e8a87221218a41f8869680bb164434d82c8806b2ad44c18a9f21d60bdc1c6817d191a13f45eb813503ca1cc420d82b5103620b416d805900ba00d440c830281172ad456d8ee7027501fe0188043005a022c5828b01155601fc0f88b4080ff2c1403f87a9023501fe58280110d72291c2c880a1049601fc54a408b806200b40458661163a2934558874b03ea24244658bbf10721c4a045c031008600b404587a902420cb408dc6b900221bb435886af1b56046c50741518d62264439b82c305e104860218031011607f208bc5910e1a164c14d81471bf6465c29c84b1022e0482045c601005a022c0a8824b0e963bf448488cb177e336c5bc8e570eaa18d451e41518b221ae400880a104960a04061408b8b2200b419e8a5121ca022c5d383450e8607a2045cab5005a087c2c886b90142022a09dca8722120bd460590f30d110286376838f09ba3a2450687150e19022e872833d0e9624244658ac91d9a2ad441c898306fa2c5c32386bd08be14e4064831105f61f4a018c043011600c4580837f20121a1c2c887a304623022018c08b008600b4050813b02a22bd4597817f04ba25ec3268909120e2efc0028ba5169e395c29e8d1f0ea62a6c145859900622a0c68b83f113021a5c58983b910821c0c13d8e9482ff2cbc57a897b0d72004436386c511262794541874b05ea242448388f5000a2e945a782891536345c1f8860306b61b642e48c9e82a3028434381510f0226320a8c0a1165d04ee0168043011607f4050c2030142164412e8909120e00145d28b4f153600c454182f51d1a33f44f28bbf1cae18044bd8005153604ec3a9875512ee12fc1c5864d0f6e2c4c34b8151077245bc36b860919ee05fc15082eb029212dc35b425d93ca1d2a101c0a10b221a1c80487a303e6080c118c5ad13b203f42a4869901e6186c081852104b9080e2c887a30c2a080c8dc8e1b12320ee45e640a18b222c743439009150e028485f85ad01fa1524079854d1cea25241184169950e05a4331831c8117010c016808b16020aec87f8a9504962c1458082bf15de1d2c77e89070b322e945a78b2f157e0de457f82fd039b2c143a58909177e1d541d28907174a238477e85a70b4a25bc3c5889b04fe07348b242fd99fa159c4ac8a7c857f1ae449380108577291c58285910f462afc1258e4900fe242454a8bbf02761d541c585671452072470d862106ca1c5209dc6b902a20042045c40d008600b4326813b0116198458e897b1412293457a874b03ea2424487890711962efc3e18ba5231a395c15d8d1f05662c4c14482cf058a23b441a887b12ce382c1ad85c90eca1b6430186b91b4e124c674408b827643fc021802d057e0bf4045832d84961d2c77e890911962efc66d8e570eaa0aec1d3832d0a0a0b140fa856110f633a21bcc92710821b344ae83e304f6218217ed0ff008600b419e8a5121ca2a7c17e8ba706fa249c4ae85b50673456c42042fd8e96243c3e189091072232c54f8983081a1ae44938b170d7a06145648ecd0527260c20682f50b362a1c4188cab1466012c6a282931c150afe09d8b2e857714f47598a4484db07bc31e81dd860a1eb444c413b808600b42c881dd0f4604ec11dc5ad0a96153430d8e1b0c3e120c29081c708da08c671b853883bb010c2c88601005a198458e897b1412) (q (ReplayFast.packedGroup 6 0x2be4d28ac91c1a4552050c983119620e428d887f1b4232dc26683930ec100b659280290f1a33c4872801914da3f040168a9f217e02bc46a80a1209102be01690bf153e2c5c5288b0f1306232c41c851b0d7a061417a8a87014332ac0264093962e2c3c28d86bd10fe260c3e188d9020e111414989be808b189c12d9111137d00b658b8b25161e29444c18fc116de2a1c022802d11aa041c2378b35009b38ec519402d85ee189c46588391ace146c43f8c9d196e0c4422486bd072602d40164045962e2c3c4c18adb008a23548718106808b0bdc31388cb10723d1c6b3851b193a32dc29686bd072600b61628d99079900a600c8b0f0c4e2c948728a5114da3f0430087a5174e242448789071226232c41c87c311b22e9444f87c500522c743478b0f14a2439443f84cd0c4e09cc15586b914da18040168a9f008a2ad40268cdd23862b6c2c885ad048e164a026c35511d61b2c1cd82d901523b940858111048501165368a51161e439443f84cd0d1e00b454f86b9130610340c282f5150e0f8402280890de6283483a8416808b1d14587862704e629444c18adb21c62b247ac87ce805b260c06a8da10ec100a658788cb10fe13343138b2504e60aac4c18c05020e2c5c64f876718e637f464e818f00822044215804d0bad00660148019160a0fe43c28793118a2c1a00cc029005a006482a800b20a1006601680290126424400c80450f0a03f485f4019805a00a4049909119e2092c4d280190f0a29bc5298acb022a024c3c2898719e2103434787830ace156c51a8add039231b44ec8a8906760ab405087410c5a02bc2c885ad1c3502be0498add13b24244678832503ea24a441e88cf1d9a20ec48f883710e2213c002881d072a261c3768601015e369c3ac845f0926166411f8539040a036c80684b912c902be3a686c70d8a19ec836857f0b060f3c27984e6814307d4494883d119e3b3441b884f000a20741ca82f70c8a191c43a86c7092608fc7058207105a208c1dd80bd223d0066014802d012629b487280188127002c21d90a680331e0c8488cf1164a2b244d290bf13b2006454f856714660c940504079953e10344c1829302b2061200cc9d90dda0bdc2b38a3303920c94636833b150e024c1738079108620e465b83110716032421e811d0cbe2f8429c900d1a5a164425c801880f3276419d80930dda326c6bc820501be403434c811d008e12e406b895d1fa61aca02ace0f08d900b6014802d00f241548648055005201e482a802d2192255c7bb808d015e1e445798113148902be016802900f2415486480771ae501e601680290f0602bc03c81350d0e064a03cc029015e1e4c016808d00f204d63848f9a80f30c9c03c8aaf1516044c51e4079864e2d1412880f300f204865208a8f15aa044e4948ba90cb103ce294855b147e2b0c5468629118d02be016837d01e62c745a28327174209bc0898f4d0a7614a40578899054e210c0908b9b199904861938f4d0d0e05a408bc205011d03ce016808d00522c745288327153e03cc55a891d159220dc2ad8b4f15b6159c5da8a3301be03e44f884da81e71bd4564855b15b62764722901c805b00a43c19051212233c4016878514de045c3438acb0ab6159c56e8a3503922f2c07985e70ef1045e58c8a53066a46344688bad159632fc08ac5670ab62a8451a8add064a2764050cfcd018100b61be8b17005a00a48488cf1201241443c180a11592159c5198b3b03920aa45e540a185de1a1c7bd84d50df22b242ad856715b60cec519402d964a29b40148cf1212241443c190e5067a00b432288c911a22d3c5d68ac9134a156c2b38adb1466276470681c9064a0cec54382e7084a2ff454f80c9034e35e2016ca5113061af435f8ac9134a159c2ad8a3315b6072419289d91c1a0cec54382e7084a0bd454f90f5114222a44218c9b1af2081c06f8699023a181406482c506220e4c41d8552805300a41bf8029005a02345808b05064e2a5400289090e9619bc55f855b0ace2b4451485e501e5014e17b8bb08053045401480a113ca00b4597898d1cb6014a050c029014200b40468b450e9624245df800502422a6c57a859d19fe334409a894080530284016802913ca00b405080290cde1e740c940298c0202345a2874b1212232c5df8839000a00a43db811716262a6c21d86ff1562079c1cf8b4115ae32c435c85291d1222647a282f5225904561258115014200b40468b450e9624244658bbf000a04845268a9b15ea46342ce8cff1626334409ac6b915623a245b083e682432d14005801102d633fc4ab86d0822b092c30080a1005a02343a5890911962efc41c800500521edc08a8b41022e2c4c21d8ab0822f002c1938a98822b0044005843b149a266455840a1805a023458e800b06fa028408a815d022d046e4848907113204fc17a873a822f045c57c8237163a002c58b8983168a1d2c48489071226232c41c87c50c86191464481ef02362a7c4ab801d156a2a1c17a8d91113218140b9839d03aa0b1208dc237163a260c5a2813f0c0a20c402a8ac9156a11941c682c50b8a278208bcaf902ba2c7435c8117156a002c58b86bf0d7a08dc4c18b450e96242448988390f8a046c54f801d150e0bd46c8889902e60e7416286050aca000208dc74b12261f144848839120e2c7435c8117156a002c58b86bf046e) (ReplayFast.packedGroup 6 0x45633880a50c4e260c1d88ac90ace11c451982f316760c948dc8a8707163f341dc8cfb04fa2a7c30284150bb904360528205008a00d4050c5f7159101162e8876d07720f646148a86806b232c64488390c4e260c1d883b5159211c42cd88990c0a00940e9810d0d7a057c14540318032438c587402d80322c3c3138671164a29b401482370e96243c48388d9174a0aac0168031163a2ad434786710e96241c5d2890f11b2242441c88cb14da260c050804515b604542c885ad11d200d208acab50c4e19c413982ab14da260c8e183b10c0a226417a82fb0e0a1f4456440458c4e19c43a58907174a243c46c82730556337402240a18c4e19c44c182f903de0094548830d171e191c0af8a16808b19c43a58907169e243c46c89090c4e10ac60f870505ea0f1444c4031846e2c3c33886270e96241c5d28b25121e2364155802d217e2c7456480d70d1e2c3c31386710e96241c5d2890f11b209cc1558b4f121220e44658045171e191c76686b9099a00c40bd8cfd0ba202840888a870ed2093c12283d51f922a7a018c98306aa0ec4475859b00610116347889711962c3c3138671130607ac0f780a106460ec402287fd0c0a016c2328f0d1132359c01184c70c85028617787a319fa17445438769236a0d7411183b90d9a05c2022c1f703de232c587862713060d541d888eb0c0a1b2c44c83d30b3500c67dc86ca805b2c3c592874b120e2e9448788d91212260c6028b17020e327c3b3846f0b7a063c2f48887005a152c56d402d84e60ec440a88e1118608442154029803200a401680a1006233c43c28b1114a6011440e88d505622b744d28acb0ace28d47068a890982123c70940458f0a294c0fa8b1119e242443c188cb1072225c002851b1bae21fc55086b90e9a1d3c3628115061a319c3a282f505f20bec54485891db228d44d2831a80630284016802900323f043d2890911962efc41c803114a607d40d787a51212232c5888a5303ea2c7c28d86b910fe3f045df8eb3000a2a8472b8c07121e23643e1840d022a144c022828b15ba20bc705868b159604442468089098104562c8869b01671a2c0884045919607d443f8627177e3acc72b85290a26226414582c50b361f2441784611052382a018c029014200643d28909177e395c7e088cb180e241c5d2890f11b220e4016860100622c2c1558e8b149a07d40228ab11dd603540b6404580323f04014802d01421e944848031161629340028a9b120e227c5a78ba5121e23640228ad70166164405ec5ad10820a6c13d83e3095e1cba059ca4d119607d443f845f0c4e318c35c800515362efc72b8fc1180e144c5bb817b19fa17445418ae5195607fc20b8119085a3e6425840459d16189c13980051536232c6038839021616440fa887f08be189c63186b9180e14e406489bb17fa0c540228a8307161b64259900a806300643d28909177e395c7e088cb180e244c3e28907113e2d3c5d2890f11b2001401880b3017a045451d8a3d0bbe0e7c3988b76822b2efc72b80051072232c0fa851b0e261ae454585df16ee05ec67e86f314e6044e5069097082d02f63138273055602f45df8e57148228f466e8eeb10160d6c75d8a04817b001441c8bbf119607d428d87130d722a2c552810b0b221a6c1238593212e1dca059caad1492059c77540318f4a24245df8e571f82232c6038907174a243c46c86010f4602cc05e862704e63a2c089868b02221ae44ae8efd171e1d540a7850503de0c1401882c482272efc72b817b0382179c405861f0a261642088c7a30de61cd439b851f12e102f6059840d1f821e9448488cb180e241c5d2890f0f8600145248a9703ea0acc05e8591067102ce8b687a512123f0448787c3120e2e944658c07053e3a2c31388d904e61e8c2068005177e1a3c0fa851b0d72044c547868b15723b340598591022102ce0fa8e570a260a2414583b3105e12940598e0a82272424465851b0d721e8c7e08c07120e227c5d2890f11b2001408585910d16030c088c69b048e1bcc2c987370b5e25c2085c6270a52226417d88f6817b05840b740a1805a00a400c8fc114d2253c5378a65146e1e145c88909121e241c4658e8b11b22e946eb891b017a295c7c28a5d0142296406a80d78b2216b46d2829a81ab2e444838ba50f0a2a0414483a31dfd028648788d9003229947818fc10f46028434584eb22a211bc36c872b1f9a06642a540bd805229bc3c280191e063f045328b91121e23644838ba504e6246c51b89091196375c48987c5169e253c016868f06da0d0c52a8f870142296488d914507821cc40438452814326944b5402d805200647e0860109fe00b40508cf10f0a1e4c58c8a530cb207d446488d111a62d3c4108bad197e2a841588add017a32ac01b40bd9622019c5448eb705ea083c5b18c7303160c3411e8a150dba1ad2057c6051061028600884ff1f821e94631890912961edc525402d802200647e08a6f14ca299c51b8f8f0f0a2e445d18c9f07be2424483820d0412232c5df88e1174a3ed448a875517061d9c1b787d6805300645368b0f14a24394592862700521e0c8488cf10f1a00b405090bf017a235456480af150e103c2458f50817b2a7c5288b0f1306232c41c851b10fe1ae4266818505ea2a1c04486f3141a105c345919881431a3c52880a110860d0c54390bd15b6))))) (q (q (q (ReplayFast.packedGroup 6 0x7248dc85e511f2188a018c02900162c5c3ce8019011a00b43388a5121ca00c446a90bd15b617945da84bd0a96037c54f846f07de17bc54386d90efd00c6528800b162e260c206879d005a189c3388b450eba180446588390a36322435e8ac91d9a00c43d285670ab61e640008adb126a24dc49c8bb5097a0eec145859b0c0a037c54f8131019a02fa018cb1713062d14483811b0e8a0c340c283931e021782016cb0b161e002c008802d155a2d245a0891f0f8200c2016cb47005a46e409a402d881a002c5848b0f002213fc5a28fc1149219644688bad197e2a5c03b81cf15a629fc29490e6805300640148237005a00dc8488b2714d21d2c48488cb180e2c2c58f808715622c2c3009091164e1d2c48488cb180e1edc0028a9b120e227c5a78ba5121e236458980a10b2202f410d40a1964e42443138273000a2a6c5df8e571196301c085851315ae2ddc0bd85d119fa2b9454185f9082d00de01680290c02006401b8cf1014219c4313874b1212232c5df8839180e05640538a6f156e001418c8b41192e2a843628599022a237c282869b0b26287437985af15121a3400b41158ce21d2c4848bbf16821b140028aa1073e189c4658159107208dc2898007058a205c06a8add0e2607bc302889905ea0c2454482d30112105c07dc6f30d190356338874b121e236448486270a52395444c82f50b3611dc60f875b042d029e338874b120e2e9448482370c0203542c8808714b200143db8a8b155e1a6c46f85930b7a16bc3b48a13002d021e338874b120e2e9448788d905562424745862711962efc0ac89130f8a03ec0c183cb010e26dc05340fb8ce2189c13982ab16ee02141d1883509e22f0a06ac6710e96241c5d2890f11b2189c13982ab12123a2c4658bbf02b2227c5a786010276035452c8a8b0f6e042c2898aaf154a202c0bd85d119fa1bcc6ea8a730d1a105a050c03719e200b400c8b11014200645328aad073e25cc3008bbf000a311c72b8b791dd62a5c58486b90d8a166407d85050d36053c379840a81f700645328aad12762efc72b897316f21b1428983010ffa001c47982c5051620e41cf8cb1188e001444b88cb0e961c4c48389130f8207bc5d287c50f7a181439883c91132365c17d859b0b9e1d2c64f890721e22e9409989db093a161201bc019029600dc56580d7211500de0a58a6f130e0454313867101f61a3c01482ef0f4600b401b884305622b745658567146a0bcc59d81c9064a46e408c8a891e9a0e2c1dc8aa10d120c7406f82131fca047c0648073061e0a1441e8837119e213c43a8c4f02bb14bc24a414b822a19c407d802905de1e8c0168019172224244658c0702ba164406b8f87000a052c8b4415f86ba40bc480843882bb19c43138785172224244658bbf02b2241c5d2890f11b209cc44f8b4f05de1e8c09d815d0a26042c405817b0ba233f437987690772057c061810d02c341dc4d585211a05057e17787a3151e29dc1ae868d172e10fa0aec13b14ae04641ba41598d8e1d5414a8644827719c45c88907174a243c46c89090f0a04ec1cc8efe82772efc3c287190ce2189c1398e8b101615cc76e4115805a00645888785022a04ec484414b8d36237c379859300ae3dac2d784af1d9504ee016801914ca00a40028a97023204d65158567158104364ae85b9038e0ebc0cc8b5c81f7006409a80d7026a0064016810d0f0a2c445378987002213fc01482ef0f4600dc4218acb0ace28d41798b3b03920c948dc811915120e2c1dc8aa101f61a2418e80df04263f9408f80c900e6177447f82850c0a16842d182c4806f0014550803702331e8c08c408b880a022a09ac02d021a1e14846411996760c947e6410d805a004400c84ff0f4600a4300810d0ce23bf43a585991212243c48388cb177e23645d28c071f6a2e3c786875508be0a544bb838b02c614e459d8de502320e2c3388b770ba233e43b48e6f0439046653787b716310436016801912e629945848115021a242208ac01900610436300893b0f6d0286484803192761d2a016c02914da2c940168783212233c401890bf1592028446a88db107221242b38a3305e62cec8dc8a8707160ee417a8689061e037c0648fe4814300643c190bf01ae2c3c313867101421b9c3ad80a508de08540228a86814342fc5648019161e19c43138c990f0629b408686271306210c2b38a3305e62cec19291b9150e0e2c7e683b905ea1a2454f831d01be084c7f280c9061e20dc42780a110e9043685f8ac900322c3c338862719321e0c5368983107221442b38a3305e62cec1928a8707163f3417a830d153e22640f780a187fa338a026c2ef06ba0bcc022902900ca07ac0198407171d01162a591dd084640f201ac8391196189c338898306aa0ec4475859b11323ee430281ef02962e3a018c02d19e242443c1801914da00a401888d511b224bc85e8adb006a16442d68e1b009900d64288b25180a2c3c3138ac90ace28cc1798b3b064a46e4543838b1f9a0ee417a8a9f0eda0dcc2bd889880632c5c00c8b25180a00b467890910f062c3c313867114da260c0148107014a11bc018841d01420434022892d1256233401a8c890ba22b242b3848b1466190c1798b3b064a46e435e8a8707163f341dc82f504ca2a7a086c2ad0115011633880a5040a0114050810d10860452050c6710141) (q (ReplayFast.packedGroup 6 0x301c3138bbf02b200147458907174a243c46c8273123600c468f8b770b96345c3b48b2f0a760ee41628881102a103444c859b012600dc11b8777183e11c47368fb50022028c06140378ed20ee401b809b0147237c06280a18b661b341ab409b8022318c56240938b3a27da01bcf4d1b1246ba018c6710e96243c46c8907174a246c4848e8b000a189c4658bbf02b22d3c41c87b715262bcc597803111ea22645bb82cf051205ec67e882b0de629ec135893d07c200d4522801b86ba1a344ca801b002d00d60fa81ed10fe37e422483ba806319c43a58909000a2a4c31388cb177e05644838ba5121e23643e182f514f600c41d385131786237c2cc83fb108100c617a8a7b000a2a4c1f0891b1d1619c42068b77058a0b3c0bd859b106a1bcc22182dd12d203fc45383310e02291200fc029001a19c4313800720a21d2c48488cb177e056400c8c07122223044838b4f174a243c46c8897081a29bc5308e8b04e6246c0188745128e14ec00f8e050b4e295c65989410eae0e2c0aa815b006a237c8058a551d6a0ed41918037101e21e46e8823703f2191c2248561053901e625b85bd04b100de52a8745146e13ac1078321089e02e429940358b4e170c29785810c1612942b080a28063001c5308a6f001a19c400c90510e9624244658c07120e2efc014840d128e007c70285a714ae25043ab838b13ce237c1c180dd0122181c016c4b504b1007e5308a6f0ce2189c828874b1212232c5df8159120e2e9448788d916ee172c74c8c9f14ae3f3c7458a610ce22ddc1d48d17178629542cc801f004f210446f83fa801b00a4003905100322c44006890912762e42006c00d0032001c5328b2f15e224ec0028a970a7610345c88907174a2d3c01383f114fe32ac4584027977e395c4b9853d1a3e0c0444b8005051623bc14487f7005a37445c88907174a0ecc41188e111961d04133802712ce1aec4e88f0b01760f4c3604027977e395c4b9853d1a3e0c0444b8005051623bc14487f7005a374440982c50fde009c10c8b91120e2d3c5d2885d0fe61d144c0869707b60c8405c856501dd00b65c88907174a170c131809b0a6216747f586e909ea43c419f40278e8a00fc4dd400d8032001c5328b2f15e224ec4b9840d172224244838bbf000a2e945a7853d1a3e395c54b828b05120b14477800d1492009c016889909fe18a433b88df12ce00bc2de85c904b2365c25783f1221e29fa017cc9f1baa1b6405684b70d6e096413d8606805b25cc17a859b14fe110c1ae83e11329009e5d285c3013616744b38636801b2e444848bbf0a7a395c68f82c510f60a2c41788130f920a244838ba5121e1f0c41c88cb03ea00347058bfd05ea226433b80cb0ac2009a014c40d000e414400c8a6d161e2be459286710c4e1d2c484890f120e232c41c88e111b22e945a78273055600a4597853b005a1d147dc802f06da00c401a8a871d6a0c8c1aa80851ba2222c4158267006e1a3c46f80791f6a112429980b501722dcc344838b07720e1c1c280ad04f612dc303825880f319c43a58907174a189c48788d904e60aac5a787451d6a0d54475832310b21fc448488cb10723ee4365805b07560c3c01fc5650e4500de5928b17180a041c22786a8806b0d741f08f3f17de27d43038402806319c43a58909121e23644838ba50556189c1398af91f9600c468b8141150d00be58786710e9624244658839005a1d147dc890f11b2241c5d282ab0c4e09cc5a7885115f22a7c74c8323010a1ff4415802f150e43d464d8d791d9e2ee4109803e805f2c3c338874b120e2e94313890f11b209cc1558af91d320c8c484802d0a7608dc4708317005e1a3c0188dd10e0a11bc59a83bc806314bc01a402f961e09cc1d8881506aa222c58b8c051f9617cc628402d961e19c43a589091196189c6b38899153e0bd4543835d07c2265479f8fc917de08140808ba3002e1b64602801b9382117c00d8b3680532c9400c8b0f0ce2001c828874b121e23644838ba50556189c13987c31212225c41c88cb15f229b44c1840d14a243945d390ff0b2a17d435c84cd030a0bd45438b2f012600a446f910f0b660d5a014c983081a13340c282fb0e8a170c5dc8619088e01e44df4007803200a45a2808d005a19c4018802f214e1d2c48488cb177e20e460380370a26255472b8ab1000e2d0440b86c5058a028406a8ad7029a1c4c1ff80e0814319c44cc402f80620064014808d005a19c43d08037005e02842f28bb50a9645cc06f846f12aa210c46a8bf117e6081436c89430efa2a0c1dc8688814300c410d402f806e00a43d0803100320234016867101421794017917315361dec52640a1806e00c400c8029011a00b43138671168a0284484910d149a2b5c30b81f50a520a8c54182f51925028601487a100620064046802d168a232c050912113c60382050d07f21a500de58e8031803200a4046802d00161e74018803700223ca40058671011a2d14050801d014e189c33888cb177e2e3c05e88990a522a948c58ad4817b0bd41828a730f261d52050c67122360284053c9090e961e4c85240a1977e00143aa8793151500de014879d1e5242fa018c029011a00c403b80370c2a07241b191b901ca19ac7a2851f1ef100de03b800b006e0c9c0904037864e2d1400580f2806300a43ce80311592159c85e8a3315b6) (ReplayFast.packedGroup 6 0xbbc17691dd148e3e6470d820f06b228a2018c7a302c100be0868089082e0444346868a80530024003801915fa298c00d84010b222c145838b911212243c00288d9152a26a4013c8df01461e5402b401b8b221e8c20e85ad0c3e186c70d81c70a3e149c02887b30a7100260038b05160e1e1400c8afd15de0024842801b0b3a077a00dc007160a0024842801914c62cbc5558aef15fa10045828b070f0a2f0c00d8599039614d454a802714f90026597800715de006457e8401081a001c5828b070f0a006457e8a6312de2e44484890712222efc5d288c11a3e2f7400482630b86167467f8c111f961b9c43684c90c1615942774009800e2c1c582878500322bf45c88907174a2f745318909000a2a545a7853b081a25bc00d80a111be00347e6838714fa404400484731d6a18c431983b508fa02b403c802e80372c1458387851f862bfc0088c9f0b960732006c0a111be443a004c007160a2e444848bbf0f0a006457e8a6314fa404400483a50eaa0a5c0cb4009960a2e4448488990f0a241c5d28bdd08e62d3c75a83231ba20d6c40083b5101e1fb45df8d1f1222230448788d90f8620e48b286b50b4a315c264800903f600fc5fe40099f66083c120860b0642043c0db40078032001c0048b45001a0e845878af10b3a2c2c005801112763bf2006c01b001a2c7200fc2f50c4e0b141678605105607bc3e3400d8ce20064003801b20aa1d2c48488cb180e00240468b45001a2bd4347808d168a19c43a58909177e144c31388cb02b200144838b4f121e23642ce803721561d5c16282cf0aae0e2c4158ad7003e038454187450c0a07bc1098cfb063a078c160826a803f0b8436c87070286029200dc0090036001c26590c88037002400586270ce202345a2800700321d2c484890f1226232c41c88d90f8a301c0068af9162e046c644874500362ad400f839d036617f4186841f03ea07bc05782da803f2d14338874b0c4e002c08d85290e8a24244658b171912244c3e2890f11b2238444b8839120e007c54f801d150e0d0435e82c50c0a07bc1098cfb0d261f8200fc671071a30ec2fe81ef046a181459586bd0589006e0038009168a0234338800b0e96242400c88cb180e0034313811b0a5201dc56d400d977e004467f87b715e5002600c8009161600640048b27000e41443a589091196301c4838ba5121e23645348af5163e189c139800d1562116c58e8bbf1cae347c405400d800e002400c8a69163a2c7c59390510e96241c5d2890f11b224244658c07169e2efc57a80051cae347c54d8b7719fa2a0c5978cab10c9002600380190e1e00340039051003219c43a5890911962efc6038009164a29bc57d8ab7000a347c01b8cd106322a842cc859d11be015c2c984b7096a006c30380170bfe068c8b0872080372424592800515420e7c1fd827b15120e241dc854e80134144338874b120e2e9448788d912122efc4658627001229b45308a5902b2116c2448b768013414400d8af9156a007c0048b2e803f19c43a58907174a243c46c82ab0c4e09cc22d835b105a0ed444e83b112261f1448488391196016402d839d036627840fa851b10fe0c34365859b088a316a004c6710e96241c5d2890f11b20aac313827308b60ed43f689130f8a242441c88cb00120e6c0fb8fb91dca27b417d8def01510026338874b120e2e9448788d90556189c139845b076a1fb448488390aca007c00480d10049007e519853b0ce21d2c4838ba5121e2364155862704e60ed43f683b1169e2444484801f0e8a1c8c4dd8029078e1d9c3fc868880532a1c6fb8704803f0a2c465889905ea0bec2cd8a870a4a10cc59a84c708de1f9a00dcb2f003619c43a5890910722efc68f83a715522f0c04381f501a5006e338874b12122efc31388cb02b2241c5d2890f11b21f045bb801b15520f2c3de401b8ce21d2c4848bbf0c4e232c0ac8e8b00be222c167882b058a1fbc4838b4f174a243c46c8b7719fa0a2400282ab04e6225c41c85cb08b6327c3b48cf9155e2a2c53986d90772061c1358dd5003600d404d8a3d11be1a341c18e6b076e210200dc005151629cc44c80930b36237c2218ed5051900360039051003200a4006801f00622bec6ad86710e9624240028aa11196301c4838b4f121e23643e180a7010602e452980bd15120f8400d8c291632081436f8ba2817b346410a89308173189c0fa80668107189c338874b121222644658bbf02b2347c01b805f11160b3c479886310560b1443d8289000a243c46c88e10106316458c8acf0c8a33fc224829d03de17dc65c40838c4e19c43a58909113214ec3f78aa1120e2d3c48788d91072232c347826b006a294c00d8a8901060ee4048831d0d1213a410980b90dd6343c1e640838ce2103404183dd063a084c30280a281071a3c440862702f6020c37986eb12d2194c67d844f08d218141dd845d015a257425b85b50ee9006e1f088a702021bcc00d40a785ea2a242b28cab146900de36285a51df900c6338874b1212001431388cb177e056400c8c07120e2e9448788d9112e20e40038e8b04e6246c0188d1f16ee0b14167805f06020a242e58d170fde2054440882b11161da467c826b030e2cbc29d8037006a026c6e88217183e113c2b08468813714bc2ce84a50b0100d63a289bb006a1c8a01bc0070ce21d2c00c89091196))) (q (ReplayFast.packedGroup 6 0x10c04f80a5074a3a4204fcb21074e169c68988ff17ee28c406481eb06c6023c04f84d3044a08847fc40a5814a0a242e480a68087169423285190c921fa40f581ef08a2010a053c66706b60f5c3b340a58ed21d941dc86d90cce435c61b8289029212fc062405b85ea14ec590897f1cae14f46598d1f0b320a2402d809b125a24ac466883b111a192418880b50896202204dcd1704fe1d943b385c90d05024e33786ed1b46006460a889521ae02440108a4f05de392c06c85eb1ff1021e0038a6b16062c84002884316aa247c41d8b93125207ac5278085a0122a1408b8c9a80732c0c59088950072293a01fc673158d00b64538405226d00a600885c30b3a1b143638bdd1fd629e401683b5117a060c305400f8a7641440038b2315ee2c0c0148b0d007e46fc58a8df5001e001c5358b03164225fc042891f123223344228ba5231a3c2c4e28a4f03d607bc8048a8505ea3ad443a84490086170c39985311fd61b8444440438d0e14ec5128043011d02160038b0314d62c8413c897f0a7a32cc68f8cff059e017c2cc88351116016c78588c911a223345d28b7d10422b1c0428a8505ea1c9c43a87651706172422884a2810b103400390091956293c1148a3080b707ac0fa8a4f0d0e023c11282210c0e164c14d870d028e4692007d051000e2c8c57b8a6b16062c844bf8a9d19aa0bdc1ca8b5513fa247c0f788cd111a43fc4e280b508924024007880717322a1201fc007160600a4586905116462bdc5358b21007e00642ce85c300b633fc7f7891f123224ac4b088cd158e2c34376868f164225fc3b480830e82191403c81f5029e293c287895d1e91020e4388637030e15fa03cc8cd189e191432182c503de1184302859b1119016e57b8b210b3a1bb458186b90072283474484b30d5e293c24c81f500b20e2c5fb87570e8a388202cd00b15ce19b4616900d1ff202444ef403f800e2c0c0148b0d164629ac5908a9d000a210c87f86872012381c5428205193500e6177868701cd00a68288b2315ee29ac590897f0c9a189c01491bf162a145c13c8035006e247c4908919119a235c4728ba513a219145c1917b05560c2c3b240378e6609e4313853d1966347c2cc82cf051620ac01b85bd0b92172c14d83b50932460c5c182bd1206238a01bccf91fae24ac15b9162806b189c17b8005072a1e5c48688d5125627f41398c5105563a640f7899a80532c8c313853b081a414457b8a6b16421a3c004836d0032170c0148fef19fe1ccc45f892b123e246449286e50dce1da446689610c8a190c0f78039006a00da01ccb2119fe2464438897f0986118c394859f0a62061c4444037964225fc162828b0c0a0ed468b809280532bdc59185c306da1a3c313853b081a4144590897f0d8a00a448f89191246249446b8ba5118209cc1558769005a00d601a835b1022229401c85c3164216742b1860b036215aa01acb21074e16740d4812b1a2e059454280cf128900b62e18ba50ed221c436286c70b3a017c008888b076a345c0c3809b13ed00a659086c50d8e1ae457b859d06da1a3c591864d20a225fc68f875700220e2c0118039150a0f84655900b19ee0e0465d827b049a08cc198900f01fe1bcc2f6801680470c043fe82c50b86189c01188bf11aa24ac13982ab0ed229e40c083b4804721ec31388cb00461aac44c829d1cd21812011c8971072232c0118307060a385477b40198146237c048858f005900263138a6b164225fc54e82f7000a0e5446a892b04e60aac74c83b1010a0ed43f7882b001200643aa8cd513fa247c48c8e2d111a213c85081530e4500661ca82f70d8e004468f85a712322f245fb884f02a6094a004cb2114d62a741ca897f001200443aa8cd513fa247c06581f7119a1492008c6c7173d00261ca82f70b4e033c5e44007800e2c0400c800715fa298c5828009001600440148aab0f262d0448f87c108021d2a014c007181201dc004c019000e2bf45318b05160e1e140048029006a00dc7e184ff15fe004445a8921123223945d286a10fc633e424c8591084100de0038b05160e006457e8037007d01462c8829a806f1a3c003803515a200a455580090c022c14583801915fa298c01b8bbf186a2de42678785120e244c5d287c51dae337422b83b506b6227440086c900b202a42af81b8806b001c5828029210a2aac0048601160e1e1400c8afd14c625bc29d80351f8613fc57f8011116a248448c892511ca2e943e286a108ae33e439884f30762175c25085790b3621d201ac007160a2c1c00c8afd006a00fe484803788022e4201ac00700322bf42008007160a298c0028a9500522aac5df8c35160e2de426786b90b3220e43478009210a1e144b78b910bbe1f04436885f052e29f418a808901921bcc86d85388053001c6048029000e2c14583801915fa00d47e184ff15fe004420087851722327c77e89090ae2440a01ac019000e2bf420080290012001c5828b070f0a006457e8a6312de2e44484890f120e1f045df8839000a23645d28b4f0a262a547238abf006a17440178a7d202211cc35583b50762203c01b8531113233bc8b285a108121d4c05880b7062219447d181d8806f09f43c78763063900be08680890de6283401740358f462afc0868b051722241c5d2890f0f861e1457e8c9f1baa1da436c83b9005e29f401882d705ce) (q (ReplayFast.packedGroup 6 0x1e8c2c885ad0032187c2c9919f0a9900260038a6b0012003c82a800b0cba37d48df803b21922bdc5908b450b3a01dc56c8529111e258c448891918061d64093838b072a0e0c7bb400f800e003c58d402585ee39ec30283fd104e447a007c00715ee2c840048b450b3a29ac581897f001646fc6fa865d128239ec49285290a6214bc3e28ad900ee2acc5fc8e9b17ee07d40fb8486801b14a403b8ad88013001c58d8009001a1ea40038b2117f241445358b03010602640038b031646414400687a90012020c3378b2117f22acc57b8a6b12fe116c01585bf15b2302c27e8feb0eca2a1454e86d9004a2d0448f892112322494466883b114623943e2800f162a37d43708667076a0ec443b88250fea00e452781f50d0219241868e150e8a0be417d859b0d4e2e34222835301d900e63378bec801f1d9436c8769077219343478dd51ec200e4007402b95662c8c57b845b0f522c845fc905114d614ec0158a9d00ea2d0448f8925107621143e280930b8617245638681149e042454289e900c61f9417a84151a7a1392049c09f008501d635c8093237d003e05088df1daa39ac1c1807302ee031c02b84b7096a04da004c00d0f52001c5908bf9156641445918af714d62c0c4bf80090b7e2b640078b0d00ea02664958bbf000a23ec3aa8a9d162a1ae40494075961a2b642df87a9156641445918af7164224145f484fd0db20ee44f48a9d004a28045278ce706c225d2012c6b9148646fa007c627004a24b4495893311ae2efc3e28479001e129c1da83c90dce02647cb40258c4e2f7422d8c0b1fd6009403a83b114022d044fe882d123e24940fb81ef05b6235c3e28705083e11dc2db81ad0b3614b42d28e7a801300343d4800716422fe48288b2315ee29ac004809b1256028a04dcb0316422efc00288fb153a026c58a40a3800e2bdc828800d0f52002429d8ab3164629ac5818b2100562a7404d91bf162a37d45008b4104f2293c49287c5013e170c5638109088227a4306409f98161d943ea8a8481372acc590897f01261ae45008a4f0d0e40c47038a85040a1f72049c6ed1d121abc1418dab0f6100ae22d8b2112fe0bdc0028c8d078213f4421886909f637c43dc84d1082a1392004c00716422fe45598b2314d62c0c586800906da00ac8df8b150a2e140c5a089fd04f22e045bf891f123207bc46b8ba50556017e3eb8cf880572c845fc8ab3164629ac4bf802b125a24ac499883b108a2efc3e28e570a7a347c64b83010b3216743f8884111be0fec54289e900c634f412b402b95662c8c5908bdd08b600ac5008b4113fa293c48f892503ee235c3e282ab06b620b416d89e11d8606d41dc89e91f5e28c2015cab316462c844bf86c70d8a00942de85c30142237c2c982590b3216d425a8eeb00e6247c4928e6b11ae1f141dc91bb05561f7c01540258d8a1b1c35c845b17ba1dac3b28075035a0ed436c8289001e142c49285150f8a1c42006c007001a2c6a007ce570a7a347c145400d801a001c0078ad90b7e41445918af714d62c0c590897f010e193401a8a9d006e008c58a8df5004a24b449588cd10762efc47088fb1cae14f468f838b00be0c04144887d0fe209b43248093150a0bd444c809f0621024e581900907c2293c1c0868104be38543534025800e2c8457b8b2320a2003c2df8ad914d60034043864d006a2a7401b80231bea2c54581897f1fd61d94370809b123e20ec0498a8505ea337c44680a7076214ac29687eb079a07bc012830d074e027e2ac87228127024c581409b964641442df876516422bdc56c864d006a2a74535803700462c54581897f04fe337c5428093a012010a043cb03010700fc586400d800e2c6c003800f15b216fc8288b2315ee29ac5818b2112fe00343268035153a00dc0118b151bea016c48f8919119a2e94785918d1fd61d940f78a4f0dc2402454282f519be21d41da852b1065016e5818a6b16422b64326803700462c5413c8df512fe23ec29e8d1f0512016c496892b119a3c2c0f781dc80b72c84581853d14d62b64326803700462c5413c897f1a3e0a241d98cff11f60e2c6fa87690eca026c1dc827f150a05ec804900b00de293c1c08149231a097c22188c916fa02ea011c68f004624645d287690772028c01cc59d0a52020a01bcb210d7246fc15f86ed0b3a14a425986af093215f444b88911256248c3b490810ead00d68288b2314d62c8400190ff00534024542400d94d62c844bf8b0d0c4e00241b6800d00522c5428b907912562efc01b402986da10340118919174a1da41dc80a30b3a14a473d82f513ed008e62b8cff0b32009a006c36d0c4e1034590897f237e003448c8ba50ed20ee401480a30b4e14a44fb82f510e9003659086c50d8e1aec8df836d0c4e25fc68f82891046003454282f5062609ac011892d125622343d681ef086d008e5ee8cdf06b5003668f80110d8a1b1c1b6800d0b3a1554011875680531aec1b6840d01461554014400994d62c8454e80090d761b6c01a400f800e2c6c0038b03001e00e4021c895149d00e60038b03001e00fc5868af7164641443378039010e2a740498df5162a29ac5909009150a0bd456380430b3a33fc3998e7b1fde247c37186e10a6214bc421892b119a3ad444481ef09221922021cac705ea2c844bf805b123e246449188cd107621144468ba51d6a) (ReplayFast.packedGroup 6 0xa60038b030c4e2c845358a9d000a235456c8479103a0bdc206897f0d721b1400c8a4f03ea24a4033883d106e233c427887510fe14ac2968029005621e423e829d0412314a015cb2114d62a741ca8577076a04a47174029925220dc42781f50d8a1b1c002881d002215cc144882f22d61eb416e8e288033001c5818627164229ac00288d515b211e4441884305ee1e0c004897f05de2b1c23a88e70cae1b643af820520ee14540018a851af215743d780df1462118460c8049092d000e177835d205e464c814832f08720fac0828d2a8003001c591800115b2006458d800714d625fc004860116062c8458a87b71256210c8df88fd1bea00a42e685291d7a230c7f586d90a2e1b840018a9d0056293c0fa918d13fa36ec46483a705f20bec43880690c3100a6004800714d625fc3008b0316422c543db892b11aa210c40e91bf11fa37d42068591004a00a454e869b204e00ac52781f5231a27f446488cf07162df44908cb312ee131435086a70dc61b8412f918f150a439c66f852b0a5a1ad47148888805700243d1800714d60464177868720123c5c51884df150a1b543df8fcd05420ee474a809c805329ac59082f7072a2d544fe891f123207d44468a4f203600a2012c329158d0066003800116462c6c347800715b200245358b031642009432686ed0056173400c8003153a24fc7cc8041149e2694563803b150a018c2d084651e4e1d4a031c52921ce0bd459081f513fa0e9c47e897f051219dc0748063119220dc8e38da680c714a42e68ba5113e230c7f58cdf09f2151a020c6ed0f460bbc3438f170e7a0a444ae400394d62c841ca8003139a2a1402088b880331bb45818b2112fe1ae40f98a4f134a006454e8e89141a1abc70c858b00771e8c01d402b8012001c5358b031642009c54e8005072a210c01589fd03d607d45278687010900ae3768b0316421ae40f986b1149e097c4948041106e213c8b5402580121a3c0038ad914d62c0c5908b0d0c4e00940158a9d004e173429480630b421d4c69b891f09864222031c00715b200245818a6b0d1e2c34012802b153a009c2948b2111fa189c206897f00c6293c0fa851b21ce27f446483a7174a234c44f8875058a3af476b82ab0b36204423b8f5880c7001c56c8b0314d61a3c5868025005601dc54e40278b22009a015cb2111fa189c4bf82f7000a0e545aa88d5125627f448f891908f20aac0f788cd111a213c321852b0a5a2b1c23283cd104e196c88f4025800e2c0c58686270d1e2b64206800914d62c8436386c5004a1734294802b00ea01dc52781f500c6223c44c84f717ee2244542838b13e615fa031c2f500c501ee3d18f9905da0eb403d4077805e002203acb21161a10343a8802f149e26b4031ca850f4601664d2803b86361852017c1190c2900ae29485cd0c4e29ac590897f153a018c17b894d0b46358c3728572804b001c5908b030d8a1b1c31380090c0229ac2c88027153a0bdc00288d5125611e4155802b149e07d44948041194620dc3b4802510ea150c32b402b800e2c0c5908a6b001216440138a9d000a235449582ab0c4e11e41ca82f70d8a1b1c35c860105de2b1c47384750db2195c26e90770a4211b40128efb179100965908a6b153a0e5417b897f0a0a37840ab8837109e21d48508e2f0a5614b40ed83d5111100060038b2300022c6c0038a6b12fe00243008b0316422c543db881d237e23f46fa840d003e27640108025153a00ac52781f5231a2b1c4fe88cf07160e9c49080c1196628c42d08884805700244ec8007004a2a74048802114d625fc3008b0316421edc495884311fa04648048a31158e2a1417a8dbf1d6a0f5c01583a7019e3a6a015c687108e01e44718298804b001c5358b0316420e545aa89fd123207d403f8029149d00863d185910475007e535897f0c022c8458a87b7125623545868c5b19ea33e2000c00716462c6c0008009000e29ac58187a3001e009454e810d003e276407e86ed0041007e5818025153a2c8447e8b0d005e189c54282f50626007c3a98e7b123e2464298852f119a211446b8ba50c8a3ad41398952803f2a743478b2112fe16642d085a30056007c51840258d1e2c844bf8395004a27f458681f501fa293a015c7a3064a386c7e68198804b189c17b8005072a2d5446a892b13fa247c48c8273055607dc0f788cd111a213c0128f0d02b90006004800714d62c0c590897f0d722c6c3d1800f0002276407e86ed149e006454e80219d120084259893f23ba26ac02c8f99086a187a00cc1f5000a328c020881d1256168c3b4876717ae00442e88db507690006004800716422c0c58d800f0d8a1b1c35c868f14d625fc58686270032018c0178a8505ea0c4c015891f123220ec42288d7111a2e9413985310a5e3ad41ad8889051207bc76c8000805700bc54287a306da2c343478b03164225fc28987570716066400f8a310232386c2a0868b05da1bba00fc28906260bd4313803b003e210c46a802a80c729ac590897f153a430c17b8ca3123e24640f7888d109e057200ccb03161a189c5908b1b0d8a1b1c347840d12fe1d442d180110512006454e802f150a0bd418989ad149e0464518803b003e15bc421892b17fe038c1da403b8e8e21cc44c884911b200ae49580e304e60d6a00cc627000a23544958273055615cc76e83b4801f)))) (q (q (ReplayFast.packedGroup 6 0x1f7c17a83130fba1eec03586790fb6084c05a884503ee310406f86990a5e18141dd883105b63b0c4348bbf0eaa144c362828880070bdc00283c110d224ac3b48ec30ece1f6c398881b056a07d40fb8eba8003001c591800914d62c0c00087832122003c001802515b214a40168a9d00622a1401d89a50c2a072419280471f9a01b41768071087a416c04890270a3e26ac39e86b912ba37d40e140479f3207241928fcd00e6011c823898e80770bd454e852916062c840f9804102322c546fa8a31121636ec439875f07b207dc0f788e50d460ae424f8b828063001c59180010f0642440078003005a2a7401280090c2a00be1f081c9064a0d7c8be402d800e009456c85290b9a00245358b03164225fc0028843005a2a148a18d791462037c0748325004e293c46389a503c219dc02385a10b4601cc1428288804f001c5358027001100b60038b2114d6002458188ad149e231c4d28df5185e18540e483251c7e0d7c06d8123207625740398d83002d0096004800714d62c0c59089d9004a2a74048802b149e07d4563802f150a0bd401691bf162a37d48c688d1175a0c341c580c114620da4025843905ae17ea016c9d90122043403d8e8923ba00b2017c0910112409c00b82e71bd608bc16a84831f6e09dc07f402b93b202448048119005600b42a68f99020639aa015c68705de47740188c24804b00244ec853b000e29ac5818b2112fe0bdc0028395103a210c00d8a4f03ea24a4563883d106e233c4278f0b1d9a2c540128a8507a235e464d8ce306e202dc103820b025e11f427087f3105603bc134804b050e090a012c089205e1c2c00b848312fa0b9c198822b01fd006e0038b2114d6001442180090d0e40245428d791936037c102854d011e47748e48c2b054d000e0038b23000242440048a6b16062c845868003237e2c5428b801b149e07d48c688c911a2234c5be8bad18a2316c653917b172608142378a8504be2a74015802515b100ae1f0854b23ba183c37d83808037001c591800300024244004801b000e2c8c0018517162a46fc5818b0d0c4e0004848800f0f0600245358b2112fe00ac54e81191462005454282f5005e16647cc8285158e00ec471891f165645ec350875909360e9c1448823056e2dc41ec8682807720ec6898078805f002460b809100120464027800714d6005454282f505de2c545818b21005a47740188625005e00ec88286d509c612c406e403b9f9a10c4271872d09620e22018c5210c2500be08c802d23ba189416682d107020bbc1c58431205207ac65e8f0a805b305c30f861b038e070429080171f9a23c200ac08b07c200b423f80148057001c5908a6b000a235462d846f18a20814495884305ee14ec5818627001225fc56385f708e2008454283d1005e33ec6be81bd0ba21ffa010c2ef05e60d74027854b205247742f183e91bce057c1004003800e2c0c5868b23000242440078b210f0610340048a6b0006293c0108ad90a5200ac5428b210c4e293c56c8529118e016454e402b8c4e26b43a790e680431e0c0108a9d021a1a2c08881c10bce0f9403d861e8043293c5818b0d0c4e2c8417b839500fa243454286b9011202ca001c007161a2c8c0009091004201dc007800715b214a42e6868f1606189c5358b2112fe2a7417b8005072a431c43a888d11aa22444648919106e214c23c8b9303ee07bc00185990eb215fc2be86c5025a04c433d844d06ee0a243ad8271158d000e3c180090006147c37e402180024244177878300120084086802b012200c4379845900f60a3a015c0970de226aa010c007001200048488ac705de2c34591800f0f0629ac5818b2112fe2a741ca8021150a00bc518832506c60d9c8dc802b01ee3df40308080805f00144218c9b042a189c46a8c9905ee038c21483b50a5e118443a8d7f106e344c008402b800e2a745908a6b000a210c5428d7901be0e5400482ef161a2c0c0e4832506c6386c8dc811f01ee178c4ae80808043001c5908a6b000a235400482ef16062c3431382f3008a0d74044846f0de6195c1029029009a07ac59e88d0801f1e0c004800714d62c0c5908591001e2c5400c80210052293c0fa918d158e26944688821175a2e4c54e869b00562a1417a8311019218540e48325023a015429c402b8b221a6c1f0898900de28c4025823f040a0cc4731838900ae443c892852109b20b32014c0070012006456c859114d60bbc3439009150a009c54e869b204e3b2426f873d0daa147c15080911d2a005a013c2f50d0e0bbc590800507a2210c18e831f16ca081406f8a31011e0c941b382a51fc90086003800900322b6400791bf14d62c0c5868021149e146c46488d30049008600780070012006400dc01b005e2a7200dc00715b229ac5818b21000a235401240198042006a007c0090b221e0c0038a6b16062c84007802703122b6454e8003161a1bb400c8029149e24a441e88cf1b4e117c30a83251c3614e42d880db002e25742ec40298dda001c5908a6b000a210c00482ef0d0e402478b8991150a450c01540198dda06245818b210d7207cc35886af149e097c70c8929106e213c8b590a107a2049c54285930b621c2a001c007164229ac54e800511aa0e5417b8ad90f06002458186270052243452782ef00322b1c36784750cae0814001855d005728c41b382cb2371) (q (ReplayFast.packedGroup 6 0x36c4ae40118022000c7c34011801a000c000834f0696442c007c7a305de000405591b916760724817851f1a7218940309076801b41c4001c0010156000c0068a6b16461e9c5358001066602ac48b8a31069a293c3d18b0d16422c0c00a83c3158e001433988d5001e2c5462d8c5108de0814010400f801e00040558333122e29ac518834d149e2b1c5868b030ce6189c59080150786001446a8c99072a0bdc00c87a305de0fac4bf86f3008a11bc3ad8bf317e21d7c102804d1192213c43a8e2f22d6076c1fe400f961a2c0c00080ab0666245c5358a31069a293c56386731642007c00083330156245c00a83c3000a2354027800e801b000c000800d0022000419980ab122e0dd2008c0010006003405587a3101a0ccc48b835114661e14515881f1452005433883c302ea0e5446a8a2100222134369915c8023000419980ab001a245c027881f002a05d446a83c306a228ac51486711466003e3d182ef07d61bcc022846f00ca2fc4102804d04aa233c01989210d661ae45aa400d8f0e02aa004c0ab069e0bcc1a54003800629ac00080ab131a0ccc6c98b350a1a00247b7856c8013364c59a850d0c0e00247048139149d002607c90511956025454e4003931a000407580ab06663212000c007160629ac59080090002002c6fa91bf00062acc0068327153a0014421800f0b2e293a007c327153a2acc1378a851736333a006c00716062c3401f8007000200240068327153900360038b2114d6001446a8b03000200240058df5237e2c340018bf915662c5432e8b45158e17dc38f8ad90a5211d44b18d7f0bba1d1c6dd875b12323c14230885503ee07bc1df847a8007001c000800900061c245864003881a001c000800b237e37d458a8a6b0cba00243ce8b450eba2c0c4bf8b210c02003c52782df00062b1c542879b0ce624d449c8011153a04640064011872a001442188d50bee420c1ad83cf159a0c741098604801f002c32e8b45164207d448686751b760e542948a9d097a2b62001c0070002002c8df80090f3a29ac59082ef0006247c3aa8b5507162a741b3800d897a1852001c0070002002c5358df50cba2d14006888c800300040038b23001229ac5818b21001e1934001878319e2010c11b900900262a1454e82f5008200ac08c8b151bea00a456c8a310a52242c439875f07b20f5c472855d17061a1424f835b11b9000e00780010cde001c5918a6b16062c8400d8bf90022000c021401192fe2c845918ab3150a27a417a802d0cf246fc6fa888d168232944e68bbf0a8a282c56c4003800e25fc5908b0314d6006c5598bf900062a740049031002201748df8ad91682173448c8ba50eca1b6401c401b8012001c58187a30086004c54e811900561852009c00720122a1400487a3004e006c56c400f8002001c0434001800e2c6c0008cf1000e2c845fc8ab3164600243008a6b160625fc007864d00262a144f487df05ea1f743dd8679149e1f6c46688450d0e07bc20a802d237e2c546fa86430f6e1b0c43484490aa100b64bf8b2103221f72009c00f000e25fc5908b0314d62c8c0008ab317f233c40018a9d0012004c5278a010d7246fc37686af127e12cc6fd8f990a72032476a8c67077221ba009c007001200044bf8b21160629ac5918ab317f233c40018a9d001e004456c8601206246fc58a8df5168227f43db891f124224640f78869125620ec47288710e6200f45188fad00ba17342948ebd11863fac37087ab0a4500464ec819b011246ec00980171cb60daa007c00700022acc5918a6b16062c844bf8b0d0c4e003c56c8011150a27a417a806b0cf214ac42288d708f21eba008c00716460004678897f16422c0c5358ab317f2000c016800f15b22c343138a9d001200942e68529007601540258a4f03ea28046a990b90d8a011c2d18011058a2b7c3f7892d126620ec46b888d0f8a319c23c82fb01a214041da4055953a2c8c59085991f321d5c64586cf04ea247c48c86d90dca1b9c359888d174a21c424c82fb0c321da2025c6150012001c4bf8b21160629ac5598bf900062a740168025161a189c56380490d7225745a088fd029e01e448f404980920fd407a81bf20263b540ce84b30e3a1872024c6f301f6005c35780491bf63442024c93f15c100ee003800f15b200244bf8b21160629ac591800115662fe46788003153a00b401285290b9a2c340188a4f03ea280485c86c5008e166401d40478eae2fdc48f891905f20bec41d8e7910e2201418a403b800e2c0c0008cf114d62c84559800912fe2c8c5fc8003153a003c0168031149e280435c86150d1600ec379815080632b640128b230b9a33c45908bf9006216647cc8c8b0d9e2542018c615007603ec018403b87ea03d40df90130c3e067476a40318de6005c28f86250c3607142848964804b1644012402d800e2c345908bf9156600243008a6b160625fc8df8b150a2e140c47e89fd0f6e2e0415781ef10d2235449585fd00bd009634d88df03121c6a007c007161a25fc5908b0314d62c8c0008ab317f233c40018a9d0012003c0448025149e280435c91bf0de6044a012c97f16422c0c0018a9d01ae2c3430084bb146200948df8b150a2e23f44fe87b703562e0415781ef1256127c39c402581121bcc07d91dd210e005c2a585071711003e6788ab316462c844bf8a8513d2) (ReplayFast.packedGroup 4 0x2c8c6de9131077216fc4e64005800202ac00185bb000a2c8c8288001000602ac80482ff14d60d345188af71642193418b8333160613440fa8035153a32ac1638fc91fc62b6437b822d01e200dc24080230cca2c543378f0b1672016a002c003000202ac804834f1ba5000e00080ab00062d14005808d003a00343ce800f027a0d2c1fb8ab317f225fc32e8b15237e2a741a4862f000a28c446a902d158e2b6423a8529027e223443988c91232214c4718b410eb20efc20985a3037a014c58182610a6e1a742308454801f0034001800105be02aa006c003011a002c5a28001015613fc00680eb027a382455990c902d619745278349123e28c40a28ad90a522232006c0010156000c3cf833307d9000e00680030c2900360088a6b001e33c40018ad9161a2c8c4bf8b21001a18045818ac70ce6004c58a83290f6e2352009c011161a000c56c800101560034535800f1c12293c5638475160619cc3138b2117f22acc6788b23062e004c54e8031004a14a42e680550f9a012435c8b7902f2273448f88d507920f2c72c899b17e1004e31383c105ee00145a88d6311aa16f42ea85d30b2201443828dfb096e07440eb400f801a072400787a30006004456c8b2314d62c8400080ab06662c0c0178a9d000a235456389a50d160ca409181250222))) (q (ReplayFast.packedGroup 2 0x2a72005c001000a02ac19b8002800b00140018001015622b417f800b228e17c4535400b800202ac0018005115a1e8c19981c920760c944d281250246036c813801700e6147c1768e330c4a01847c040058006193400080ab000a03ac09e8ab317f243240dd8a6b068e0d2437686f5204e293c6828a31237e) (q (ReplayFast.packedGroup 1 0x29a41a88a2f0012086a001c2390003000405580030c9a001409e800b14d62acc0dd8e0906921b6437686f5204e293c6828a31237e2c8c6de83f51eca) (ReplayFast.packedGroup 0 0x22c6c0008003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2293230 : (runProg 6 (evenMask 217) (s2293230,get4 s2293230 0) p2293230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  intro h44 h56 h58 h59 h61 h100 h106 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2293230 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z896 u90 90) u114 114),Z4004,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1581,Z2435⟩,⟨⟨(R u7 Z295 7),Z3645,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z4072,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,Z2663⟩,⟨⟨Z519,Z3840,Z519,Z519⟩,⟨(R u57 Z1232 57),(R (R Z4149 u56 56) u114 114),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1991 71),Z2844⟩,⟨⟨(R u7 Z694 7),(R Z3934 u124 124),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1476 u89 89) u125 125),(R Z2300 u61 61),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R Z4020 u100 100),Z928,Z928⟩,Z1615,Z2485⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3718,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4089,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1869,(R Z2721 u61 61)⟩,⟨⟨(R Z577 u108 108),Z3877,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1346 u59 59),(R (R Z4165 u124 124) u126 126),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2051,Z2896⟩,⟨⟨(R u71 Z730 71),Z3952,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,Z2337,Z3300⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3572,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4038,Z976,Z976⟩,Z1639,Z2554⟩,⟨⟨(R u65 Z396 65),Z3762,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),(R Z4107 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1909 6),Z2761⟩,⟨⟨Z616,Z3899,Z616,Z616⟩,Z1382,(R u44 Z2179 44),(R u57 Z2926 57)⟩,⟨⟨Z775,Z3970,Z775,Z775⟩,Z1538,Z2384,Z3333⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3610,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,(R Z4055 u90 90),Z1013,Z1013⟩,Z1696,Z2630⟩,⟨⟨Z477,Z3803,Z477,Z477⟩,⟨Z1193,(R Z4133 u114 114),Z1193,Z1193⟩,(R u70 Z1949 70),Z2820⟩,⟨⟨(R u6 Z651 6),(R Z3916 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R u44 Z2240 44),Z3221⟩,⟨⟨(R u1 Z811 1),Z3986,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1561,Z2412,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3479,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,(R Z4008 u56 56),Z902,Z902⟩,Z1585,(R u44 Z2448 44)⟩,⟨⟨(R u71 Z302 71),Z3668,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4076,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1795 u100 100),(R (R (R Z2694 u100 100) u114 114) u124 124)⟩,⟨⟨Z527,Z3859,Z527,Z527⟩,⟨Z1277,Z4153,Z1277,Z1277⟩,(R u71 Z1999 71),Z2849⟩,⟨⟨(R u7 Z701 7),Z3938,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1480 u89 89) u125 125),Z2306,Z3268⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3522,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z935,(R Z4025 u114 114),Z935,Z935⟩,Z1621,(R u57 Z2493 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3735,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),Z4094,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1881,(R Z2726 u61 61)⟩,⟨⟨Z583,Z3881,Z583,Z583⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2076 57),Z2900⟩,⟨⟨Z743,(R Z3956 u100 100),Z743,Z743⟩,Z1502,(R Z2351 u42 42),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z141,Z3579,Z141,Z141⟩,⟨Z986,Z4042,Z986,Z986⟩,(R u1 Z1649 1),(R Z2566 u58 58)⟩,⟨⟨Z421,Z3775,Z421,Z421⟩,⟨(R u71 Z1148 71),(R (R Z4111 u100 100) u126 126),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1921 6),(R Z2776 u56 56)⟩,⟨⟨Z625,Z3904,Z625,Z625⟩,Z1387,Z2214,Z3070⟩,⟨⟨Z784,(R Z3974 u124 124),Z784,Z784⟩,Z1543,Z2390,Z3352⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3615,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),(R (R Z4059 u56 56) u90 90),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1717 u42 42),(R Z2643 u113 113)⟩,⟨⟨Z490,Z3816,Z490,Z490⟩,⟨Z1200,(R Z4137 u124 124),Z1200,Z1200⟩,Z1958,(R Z2829 u56 56)⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1425 u90 90) u124 124),(R u44 (R Z2245 u42 42) 44),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3990,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1565,Z2416,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z911,(R Z4012 u126 126),Z911,Z911⟩,Z1590,Z2469⟩,⟨⟨(R u71 Z310 71),Z3686,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4081,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u44 Z1813 44),Z2703⟩,⟨⟨Z538,Z3863,Z538,Z538⟩,⟨(R Z1293 u58 58),Z4157,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2004 71),Z2858⟩,⟨⟨(R u71 Z714 71),Z3944,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,(R Z2324 u105 105),Z3276⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3547,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z945,(R Z4029 u124 124),Z945,Z945⟩,Z1625,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z373 1),Z3743,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),(R Z4098 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1889,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,(R (R Z1374 u89 89) u123 123),(R u57 Z2083 57),Z2904⟩,⟨⟨Z752,Z3962,Z752,Z752⟩,(R (R Z1529 u90 90) u126 126),Z2359,Z3319⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3591,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z993,(R Z4046 u126 126),Z993,Z993⟩,(R u1 Z1658 1),Z2610⟩,⟨⟨(R Z443 u42 42),Z3783,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u71 Z1155 71),(R Z4125 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1926,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u6 Z635 6),(R Z3908 u90 90),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1391,(R (R Z2221 u108 108) u123 123),Z3178⟩,⟨⟨Z792,Z3978,Z792,Z792⟩,Z1547,Z2398,Z3373⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3620,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z4063,Z1035,Z1035⟩,Z1749,Z2649⟩,⟨⟨Z503,Z3823,Z503,Z503⟩,⟨Z1210,Z4141,Z1210,Z1210⟩,(R u7 Z1971 7),Z2835⟩,⟨⟨(R u70 Z673 70),(R Z3926 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1450 u61 61),Z2278,Z3246⟩,⟨⟨Z856,Z3996,Z856,Z856⟩,Z1570,Z2421,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,(R Z4016 u90 90),Z921,Z921⟩,Z1609,Z2476⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3701,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4085,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1852,Z2710⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,⟨Z1327,Z4161,Z1327,Z1327⟩,Z2022,Z2890⟩,⟨⟨(R u71 Z723 71),(R Z3948 u90 90),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1491,Z2329,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z4033,Z964,Z964⟩,Z1635,Z2511⟩,⟨⟨(R u1 Z383 1),Z3756,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),(R Z4103 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),Z2753⟩,⟨⟨Z609,Z3889,Z609,Z609⟩,Z1378,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2908⟩,⟨⟨Z761,(R Z3966 u114 114),Z761,Z761⟩,Z1534,(R u106 Z2368 106),Z3325⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3602,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,(R Z4050 u90 90),Z1000,Z1000⟩,(R u65 Z1673 65),(R Z2619 u59 59)⟩,⟨⟨(R u106 Z454 106),Z3789,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1174,(R Z4129 u124 124),Z1174,Z1174⟩,(R u70 Z1941 70),Z2806⟩,⟨⟨(R u6 Z644 6),Z3912,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R u44 Z2230 44),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z802 1),Z3982,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1553,Z2407,Z3380⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3633,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z4068,Z1043,Z1043⟩,Z1763,Z2656⟩,⟨⟨Z510,Z3833,Z510,Z510⟩,⟨(R u57 Z1225 57),(R Z4145 u126 126),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1977 7),Z2839⟩,⟨⟨Z682,Z3930,Z682,Z682⟩,(R Z1454 u61 61),Z2287,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z866,Z4000,Z866,Z866⟩,Z1575,Z2427,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z897 u90 90) u114 114),Z4005,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1582,(R u44 Z2436 44)⟩,⟨⟨(R u7 Z296 7),Z3653,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),(R Z4073 u56 56),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1786,Z2667⟩,⟨⟨Z521,Z3841,Z521,Z521⟩,⟨(R u57 Z1235 57),(R (R Z4150 u114 114) u124 124),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),Z2845⟩,⟨⟨(R u7 Z695 7),(R Z3935 u126 126),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1477 u89 89) u125 125),(R Z2301 u61 61),Z3264⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z4022,Z929,Z929⟩,Z1618,(R Z2486 u108 108)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3719,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),(R Z4090 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R Z578 u108 108),Z3878,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1347 u59 59),(R Z4166 u124 124),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z2059 u100 100),Z2897⟩,⟨⟨(R u71 Z732 71),Z3953,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,Z2339,Z3310⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3574,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4039,Z977,Z977⟩,Z1640,(R Z2562 u58 58)⟩,⟨⟨(R u65 Z399 65),Z3763,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),(R Z4108 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1912 6),Z2762⟩,⟨⟨Z618,Z3900,Z618,Z618⟩,Z1384,Z2181,(R u57 Z2927 57)⟩,⟨⟨Z777,(R Z3971 u56 56),Z777,Z777⟩,Z1539,Z2385,Z3335⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3611,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1019,(R (R Z4056 u90 90) u114 114),Z1019,Z1019⟩,Z1699,Z2639⟩,⟨⟨Z480,Z3805,Z480,Z480⟩,⟨Z1194,Z4134,Z1194,Z1194⟩,(R u70 Z1950 70),Z2821⟩,⟨⟨(R u6 Z653 6),Z3919,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1418,(R u44 Z2241 44),Z3231⟩,⟨⟨Z814,Z3987,Z814,Z814⟩,Z1562,Z2413,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3481,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,(R Z4009 u124 124),Z903,Z903⟩,Z1586,Z2459⟩,⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4077,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u44 Z1801 44),(R (R (R Z2697 u100 100) u114 114) u124 124)⟩,⟨⟨Z528,Z3860,Z528,Z528⟩,⟨Z1280,(R Z4154 u56 56),Z1280,Z1280⟩,(R u71 Z2000 71),Z2850⟩,⟨⟨(R u7 Z703 7),Z3939,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2311,Z3270⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3524,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,Z4026,Z937,Z937⟩,Z1622,(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3737,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,(R Z4095 u114 114),Z1105,Z1105⟩,Z1883,Z2729⟩,⟨⟨Z584,Z3882,Z584,Z584⟩,(R (R Z1371 u89 89) u123 123),(R u57 Z2078 57),Z2901⟩,⟨⟨Z745,Z3959,Z745,Z745⟩,Z1505,(R Z2355 u42 42),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z161,Z3582,Z161,Z161⟩,⟨Z987,Z4043,Z987,Z987⟩,(R u1 Z1650 1),(R Z2567 u58 58)⟩,⟨⟨Z424,Z3776,Z424,Z424⟩,⟨(R u71 Z1150 71),(R Z4112 u100 100),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1923 6),(R Z2777 u56 56)⟩,⟨⟨(R Z627 u69 69),Z3905,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1388,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z786,(R Z3975 u126 126),Z786,Z786⟩,Z1544,Z2392,Z3353⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3616,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1028 u5 5),(R (R Z4060 u90 90) u124 124),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u106 Z1724 106),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z493,Z3817,Z493,Z493⟩,⟨Z1202,(R Z4138 u126 126),Z1202,Z1202⟩,(R u7 Z1962 7),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3923,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1427 u90 90) u124 124),(R u44 (R Z2247 u42 42) 44),(R Z3236 u59 59)⟩,⟨⟨Z845,(R Z3991 u100 100),Z845,Z845⟩,Z1566,Z2418,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z4013,Z913,Z913⟩,Z1594,Z2470⟩,⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4082,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u44 Z1814 44),Z2704⟩,⟨⟨(R u44 Z540 44),Z3864,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1294 u58 58),(R Z4158 u56 56),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2005,Z2886⟩,⟨⟨(R u71 Z717 71),Z3945,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,(R (R Z2325 u105 105) u125 125),Z3277⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3548,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,(R Z4030 u126 126),Z947,Z947⟩,Z1626,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z376 1),Z3745,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),(R Z4099 u124 124),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1890,(R Z2750 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3886,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R Z2086 u42 42),Z2905⟩,⟨⟨Z755,Z3963,Z755,Z755⟩,(R (R Z1530 u90 90) u126 126),(R u106 Z2360 106),Z3320⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3593,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z995,Z4047,Z995,Z995⟩,(R u1 Z1659 1),(R Z2615 u59 59)⟩,⟨⟨(R Z447 u42 42),Z3784,(R Z447 u42 42),(R Z447 u42 42)⟩,⟨(R u71 Z1156 71),Z4126,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1935 70),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u6 Z638 6),Z3909,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1392,(R (R Z2222 u105 105) u123 123),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u1 Z795 1),Z3979,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,Z2399,Z3375⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3627,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z4064,Z1037,Z1037⟩,Z1752,Z2650⟩,⟨⟨Z504,Z3824,Z504,Z504⟩,⟨Z1212,Z4142,Z1212,Z1212⟩,(R u7 Z1973 7),Z2836⟩,⟨⟨(R u70 Z674 70),Z3927,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1451 u61 61),Z2280,Z3247⟩,⟨⟨Z858,Z3997,Z858,Z858⟩,Z1571,Z2422,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4017,Z924,Z924⟩,Z1610,(R Z2482 u108 108)⟩,⟨⟨Z315,Z3703,Z315,Z315⟩,⟨(R u70 Z1086 70),(R Z4086 u56 56),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1860,Z2713⟩,⟨⟨Z558,Z3874,Z558,Z558⟩,⟨Z1330,(R (R Z4162 u56 56) u124 124),Z1330,Z1330⟩,(R Z2034 u56 56),Z2891⟩,⟨⟨(R u71 Z726 71),Z3949,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1492,Z2331,(R Z3289 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z972,Z4034,Z972,Z972⟩,Z1636,Z2542⟩,⟨⟨(R u1 Z385 1),Z3757,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1126 7),(R Z4104 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1901 u69 69),Z2758⟩,⟨⟨Z610,Z3896,Z610,Z610⟩,Z1379,Z2170,Z2909⟩,⟨⟨Z769,Z3967,Z769,Z769⟩,Z1535,(R Z2379 u126 126),Z3327⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3603,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,(R (R Z4051 u90 90) u100 100),Z1002,Z1002⟩,(R u65 Z1679 65),(R Z2620 u59 59)⟩,⟨⟨(R u106 Z460 106),Z3792,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R Z1186 u56 56),(R Z4130 u126 126),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1944 70),Z2817⟩,⟨⟨(R u6 Z647 6),Z3913,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1400,(R u44 Z2231 44),(R Z3184 u58 58)⟩,⟨⟨(R u1 Z804 1),(R Z3983 u90 90),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1555,Z2409,Z3382⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3635,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1045,Z4069,Z1045,Z1045⟩,Z1768,Z2657⟩,⟨⟨Z512,Z3835,Z512,Z512⟩,⟨(R u57 Z1226 57),Z4146,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1978 7),Z2840⟩,⟨⟨Z686,(R Z3931 u56 56),Z686,Z686⟩,Z1457,Z2289,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z868,(R Z4001 u114 114),Z868,Z868⟩,Z1576,Z2430,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3472,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z4006,Z898,Z898⟩,Z1583,(R u44 Z2440 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,(R Z4074 u124 124),Z1057,Z1057⟩,Z1789,(R Z2672 u56 56)⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨Z1274,(R (R Z4151 u114 114) u126 126),Z1274,Z1274⟩,(R u71 Z1994 71),Z2846⟩,⟨⟨(R u7 Z697 7),(R Z3936 u126 126),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),(R Z2302 u61 61),Z3265⟩⟩,⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z931,Z4023,Z931,Z931⟩,Z1619,(R Z2487 u108 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3725,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),Z4092,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),(R Z2724 u61 61)⟩,⟨⟨(R Z579 u108 108),Z3879,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1348 u59 59),(R Z4167 u126 126),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z2060 u100 100),Z2898⟩,⟨⟨Z735,Z3954,Z735,Z735⟩,Z1499,Z2343,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3575,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z4040,Z981,Z981⟩,(R u1 Z1644 1),(R Z2563 u58 58)⟩,⟨⟨(R u65 Z405 65),Z3773,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),(R (R Z4109 u56 56) u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1914 6),Z2770⟩,⟨⟨Z619,Z3901,Z619,Z619⟩,Z1385,Z2183,(R u57 Z2928 57)⟩,⟨⟨Z778,(R Z3972 u56 56),Z778,Z778⟩,Z1540,Z2386,Z3339⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3613,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1022,(R Z4057 u90 90),Z1022,Z1022⟩,Z1705,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z484,Z3806,Z484,Z484⟩,⟨Z1196,Z4135,Z1196,Z1196⟩,(R u70 Z1951 70),Z2823⟩,⟨⟨Z656,Z3920,Z656,Z656⟩,(R (R Z1423 u90 90) u124 124),(R u44 Z2242 44),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3988,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,Z2414,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3488,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,(R Z4010 u124 124),Z905,Z905⟩,Z1587,Z2464⟩,⟨⟨(R u71 Z308 71),Z3675,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),(R Z4078 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1803,(R (R (R Z2699 u100 100) u114 114) u124 124)⟩,⟨⟨(R u44 Z531 44),Z3861,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1291 u58 58),(R Z4155 u124 124),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2002 71),Z2855⟩,⟨⟨(R u7 Z704 7),Z3941,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1482,Z2317,Z3271⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z939,Z4027,Z939,Z939⟩,Z1623,(R u57 Z2497 57)⟩,⟨⟨Z368,Z3739,Z368,Z368⟩,⟨Z1110,Z4096,Z1110,Z1110⟩,Z1884,Z2736⟩,⟨⟨Z590,Z3883,Z590,Z590⟩,(R (R Z1372 u89 89) u123 123),(R u57 Z2080 57),Z2902⟩,⟨⟨Z749,Z3960,Z749,Z749⟩,Z1509,(R u106 Z2356 106),Z3317⟩⟩,⟨⟨⟨Z163,Z3585,Z163,Z163⟩,⟨Z990,(R Z4044 u56 56),Z990,Z990⟩,(R u1 Z1653 1),Z2594⟩,⟨⟨Z427,Z3778,Z427,Z427⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1924 6),Z2782⟩,⟨⟨(R Z628 u69 69),Z3906,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3172⟩,⟨⟨Z787,(R Z3976 u126 126),Z787,Z787⟩,Z1545,Z2394,Z3357⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3617,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,(R (R Z4061 u90 90) u126 126),Z1032,Z1032⟩,(R (R Z1742 u100 100) u114 114),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z495,Z3818,Z495,Z495⟩,⟨Z1204,Z4139,Z1204,Z1204⟩,(R u7 Z1967 7),Z2833⟩,⟨⟨(R u70 Z668 70),Z3924,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2276,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z847,(R Z3992 u100 100),Z847,Z847⟩,Z1567,Z2419,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z4014,Z916,Z916⟩,Z1601,Z2471⟩,⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),(R Z4083 u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u44 Z1819 44),Z2706⟩,⟨⟨(R u44 Z543 44),Z3866,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1295 u58 58),(R Z4159 u124 124),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2011,Z2887⟩,⟨⟨(R u71 Z720 71),Z3946,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,(R (R Z2327 u105 105) u125 125),Z3280⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3550,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z4031,Z950,Z950⟩,Z1627,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z377 1),Z3746,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),(R Z4100 u126 126),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z602 u5 5),Z3887,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1376,(R u122 (R u106 Z2160 106) 122),Z2906⟩,⟨⟨Z758,Z3964,Z758,Z758⟩,(R (R Z1532 u90 90) u126 126),(R u106 Z2362 106),Z3321⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3596,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,(R Z4048 u90 90),Z998,Z998⟩,Z1661,(R Z2616 u59 59)⟩,⟨⟨Z448,Z3786,Z448,Z448⟩,⟨Z1158,Z4127,Z1158,Z1158⟩,(R u70 Z1938 70),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u6 Z641 6),Z3910,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1393,(R u44 Z2228 44),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R u1 Z798 1),Z3980,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,Z2401,Z3376⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3629,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,(R Z4065 u100 100),Z1039,Z1039⟩,Z1754,Z2651⟩,⟨⟨Z506,Z3825,Z506,Z506⟩,⟨(R u57 Z1220 57),(R Z4143 u56 56),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1974 7),Z2837⟩,⟨⟨(R u70 Z676 70),Z3928,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1452 u61 61),Z2281,Z3257⟩,⟨⟨Z860,Z3998,Z860,Z860⟩,Z1572,Z2424,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z4018,Z925,Z925⟩,Z1612,(R Z2483 u108 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3706,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),(R Z4087 u124 124),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1863,Z2716⟩,⟨⟨(R Z575 u108 108),Z3875,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1344 u59 59),(R (R Z4163 u56 56) u126 126),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2040,Z2893⟩,⟨⟨(R u71 Z727 71),Z3950,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1493,Z2332,Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z4035,Z973,Z973⟩,Z1637,Z2545⟩,⟨⟨(R u1 Z386 1),Z3758,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),(R Z4105 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1903 u69 69),Z2759⟩,⟨⟨Z612,Z3897,Z612,Z612⟩,Z1380,(R u44 Z2175 44),Z2910⟩,⟨⟨Z771,Z3968,Z771,Z771⟩,Z1536,Z2382,Z3328⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3608,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,(R Z4053 u90 90),Z1003,Z1003⟩,(R (R Z1687 u105 105) u113 113),Z2626⟩,⟨⟨(R Z468 u90 90),Z3793,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R Z1187 u56 56),Z4131,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u70 Z1946 70),Z2818⟩,⟨⟨(R u6 Z648 6),Z3914,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1406,(R u44 Z2232 44),Z3211⟩,⟨⟨(R u1 Z806 1),(R Z3984 u90 90),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1558,Z2410,Z3384⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3641,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1048,(R Z4070 u114 114),Z1048,Z1048⟩,Z1770,Z2661⟩,⟨⟨Z513,Z3837,Z513,Z513⟩,⟨(R u57 Z1229 57),(R Z4147 u114 114),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1979,Z2841⟩,⟨⟨(R u7 Z688 7),(R Z3932 u56 56),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R Z2297 u61 61),(R Z3261 u125 125)⟩,⟨⟨Z872,(R Z4002 u114 114),Z872,Z872⟩,Z1578,Z2432,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3477,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z900,(R Z4007 u56 56),Z900,Z900⟩,Z1584,(R u44 Z2446 44)⟩,⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),(R Z4075 u126 126),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1794 u100 100),Z2680⟩,⟨⟨Z526,Z3858,Z526,Z526⟩,⟨Z1275,(R Z4152 u114 114),Z1275,Z1275⟩,(R u71 Z1997 71),Z2847⟩,⟨⟨(R u7 Z700 7),Z3937,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1479 u89 89) u125 125),Z2304,Z3267⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3521,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z933,Z4024,Z933,Z933⟩,Z1620,(R u57 Z2490 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3733,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4093,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1880,(R Z2725 u61 61)⟩,⟨⟨Z580,Z3880,Z580,Z580⟩,Z1365,(R Z2062 u100 100),Z2899⟩,⟨⟨Z739,(R Z3955 u100 100),Z739,Z739⟩,Z1500,Z2345,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3577,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z4041 u114 114),Z982,Z982⟩,(R u1 Z1647 1),(R Z2565 u58 58)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3774,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1144 71),(R (R Z4110 u100 100) u124 124),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),Z2771⟩,⟨⟨Z622,Z3902,Z622,Z622⟩,Z1386,(R Z2196 u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z781,(R Z3973 u124 124),Z781,Z781⟩,Z1541,Z2388,Z3341⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3614,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1025 u5 5),(R Z4058 u90 90),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1715 u42 42),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z486,Z3811,Z486,Z486⟩,⟨Z1198,(R Z4136 u56 56),Z1198,Z1198⟩,Z1952,Z2824⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1424 u90 90) u124 124),(R u44 Z2243 44),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨(R u65 Z830 65),Z3989,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1564,Z2415,Z3403⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3489,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,(R Z4011 u126 126),Z907,Z907⟩,Z1589,Z2465⟩,⟨⟨(R u71 Z309 71),Z3677,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4080,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u44 Z1808 44),Z2700⟩,⟨⟨(R u44 Z536 44),Z3862,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R Z1292 u58 58),(R Z4156 u126 126),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2003 71),Z2856⟩,⟨⟨(R u7 Z706 7),Z3943,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1485,(R (R Z2323 u105 105) u125 125),Z3274⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z942,(R Z4028 u56 56),Z942,Z942⟩,Z1624,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z370 1),Z3742,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4097,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z596,Z3884,Z596,Z596⟩,(R Z1373 u123 123),(R u57 Z2081 57),Z2903⟩,⟨⟨Z751,Z3961,Z751,Z751⟩,Z1510,Z2357,Z3318⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3589,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z992,(R Z4045 u124 124),Z992,Z992⟩,(R u1 Z1655 1),Z2607⟩,⟨⟨Z433,Z3780,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4124,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1925 6),Z2783⟩,⟨⟨Z633,(R Z3907 u90 90),Z633,Z633⟩,Z1390,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3173⟩,⟨⟨Z789,Z3977,Z789,Z789⟩,Z1546,Z2396,Z3372⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3619,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,(R Z4062 u90 90),Z1034,Z1034⟩,Z1746,Z2647⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,⟨Z1207,(R Z4140 u114 114),Z1207,Z1207⟩,(R u7 Z1968 7),Z2834⟩,⟨⟨(R u70 Z670 70),(R Z3925 u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2277,Z3245⟩,⟨⟨Z854,Z3995,Z854,Z854⟩,Z1569,Z2420,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z4015,Z919,Z919⟩,Z1608,Z2475⟩,⟨⟨(R u71 Z313 71),Z3697,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4084,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1822,Z2707⟩,⟨⟨Z554,Z3868,Z554,Z554⟩,⟨Z1322,(R Z4160 u126 126),Z1322,Z1322⟩,Z2013,Z2888⟩,⟨⟨(R u71 Z721 71),(R Z3947 u90 90),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,(R (R Z2328 u105 105) u125 125),Z3283⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z951,(R Z4032 u90 90),Z951,Z951⟩,Z1634,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z379 1),Z3754,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4101,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z607,Z3888,Z607,Z607⟩,Z1377,(R u122 (R u106 Z2163 106) 122),Z2907⟩,⟨⟨Z760,(R Z3965 u114 114),Z760,Z760⟩,(R (R Z1533 u90 90) u126 126),(R u106 Z2366 106),Z3323⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3598,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,(R Z4049 u90 90),Z999,Z999⟩,(R u65 Z1670 65),(R Z2618 u59 59)⟩,⟨⟨(R u106 Z451 106),Z3787,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1163,(R Z4128 u56 56),Z1163,Z1163⟩,(R u70 Z1940 70),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u6 Z642 6),Z3911,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1394,(R u44 Z2229 44),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u1 Z800 1),Z3981,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1552,Z2404,Z3378⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3632,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z4067,Z1041,Z1041⟩,Z1760,Z2655⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,⟨(R u57 Z1223 57),(R Z4144 u124 124),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1976 7),Z2838⟩,⟨⟨(R u70 Z679 70),Z3929,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),Z2283,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z863,Z3999,Z863,Z863⟩,Z1573,Z2425,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4019,Z926,Z926⟩,Z1613,(R Z2484 u108 108)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3716,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),(R Z4088 u126 126),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1866,Z2719⟩,⟨⟨(R Z576 u108 108),Z3876,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1345 u59 59),(R Z4164 u56 56),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2045,Z2895⟩,⟨⟨(R u71 Z729 71),Z3951,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2333,Z3299⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,(R Z4036 u100 100),Z975,Z975⟩,Z1638,Z2548⟩,⟨⟨Z391,Z3759,Z391,Z391⟩,⟨(R u7 Z1129 7),(R (R Z4106 u100 100) u114 114),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1905,Z2760⟩,⟨⟨Z613,Z3898,Z613,Z613⟩,Z1381,(R u44 Z2177 44),Z2911⟩,⟨⟨Z772,Z3969,Z772,Z772⟩,Z1537,Z2383,Z3331⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3609,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,(R Z4054 u90 90),Z1004,Z1004⟩,Z1693,Z2627⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,⟨Z1191,Z4132,Z1191,Z1191⟩,(R u70 Z1947 70),Z2819⟩,⟨⟨(R u6 Z650 6),(R Z3915 u100 100),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1407,(R u44 Z2233 44),Z3220⟩,⟨⟨(R u1 Z808 1),Z3985,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1560,Z2411,Z3385⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3644,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1051 u69 69),Z4071,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1783,Z2662⟩,⟨⟨Z516,Z3839,Z516,Z516⟩,⟨(R u57 Z1231 57),(R Z4148 u114 114),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z1988 71),Z2843⟩,⟨⟨(R u7 Z691 7),(R Z3933 u124 124),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,(R Z2299 u61 61),(R Z3262 u123 123)⟩,⟨⟨(R (R Z895 u90 90) u114 114),Z4003,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1579,Z2433,Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2293230 ok2293230)
