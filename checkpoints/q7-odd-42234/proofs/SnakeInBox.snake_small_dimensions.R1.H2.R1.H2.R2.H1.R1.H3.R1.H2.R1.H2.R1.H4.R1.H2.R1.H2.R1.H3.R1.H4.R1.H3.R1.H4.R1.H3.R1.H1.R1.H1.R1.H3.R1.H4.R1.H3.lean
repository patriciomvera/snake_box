import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16980484285) (lf 286725) (lf 286725)) (node (lf 89464347790445215167578120) (lf 1187975) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 4362592313) (lf 68725718556749)) (node (node (lf 1695879) (lf 3162395) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 17046839422) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 7181459491)) (node (node (lf 14564139159) (lf 3375433) (lf 14564139159) (lf 14564139159)) (node (lf 30239992635415) (lf 138551351017536) (lf 30239992635415) (lf 30239992635415)) (lf 14832738501) (lf 1925227)) (node (node (lf 1319069) (lf 3375481) (lf 1319069) (lf 1319069)) (lf 33539064504365) (lf 120960574849172) (lf 110621361578709332567638062))) (node (node (node (lf 172037) (lf 8523817025) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 14362402902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194036617376) (lf 16980353181)) (node (node (lf 5570207763) (lf 3522857) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446953) (lf 100067638165556) (lf 62126769446953) (lf 62126769446953)) (lf 99135754527527676485877828) (lf 129757943210180)) (node (node (lf 50031738740763) (lf 3539285) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813353) (lf 128657088397396) (lf 31339772813353) (lf 31339772813353)) (lf 14966972619) (lf 62129722712141)) (node (node (lf 1351717) (lf 3359103) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 118761685827734) (lf 111225344864161882050265136))) (node (node (node (lf 1122313) (lf 3326211) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 17046757502) (lf 129205167055019) (lf 129205167055019)) (lf 55530236715075) (lf 14967070879)) (node (node (lf 12147925139) (lf 3473717) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 109963377180726) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769480) (lf 57731273498665)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184567) (lf 131956025983066) (lf 136902151184567) (lf 136902151184567)) (lf 16174948557) (lf 139104396091627)) (node (node (lf 125906229436579) (lf 11274616837) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244535) (lf 14564384969) (lf 811091))) (node (node (node (lf 1417373) (lf 3326221) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 14362484822) (lf 12684992683) (lf 12684992683)) (lf 125907840344261) (lf 14832836769)) (node (node (lf 14429642899) (lf 3522875) (lf 14429642899) (lf 14429642899)) (node (lf 11363464596172608782372) (lf 125356808634426) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173398221003) (lf 66527500509225)) (node (node (lf 10805829783) (lf 3457387) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399019) (lf 136355146301546) (lf 34638710399019) (lf 34638710399019)) (lf 51132995624981) (lf 9298240007368015970476)) (node (node (lf 56628540203047) (lf 15301640197) (lf 56628540203047) (lf 56628540203047)) (lf 106115691372719) (lf 52232909905947) (lf 2089213)))) (node (node (node (node (lf 1204357) (lf 2089087) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 12080701492) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 14832853205)) (node (node (lf 927837191354318982) (lf 3359011) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 105564391079976) (lf 12819243183) (lf 12819243183)) (lf 118211393167559) (lf 59930430971941)) (node (node (lf 14564139157) (lf 3539273) (lf 14564139157) (lf 14564139157)) (node (lf 11437233557518980268054) (lf 119860189937736) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1695823) (lf 59930565173291)) (node (node (lf 2617548835) (lf 3473785) (lf 2617548835) (lf 2617548835)) (lf 68723570860061) (lf 48934106488855) (lf 140203907735759))) (node (node (node (lf 1220741) (lf 8389533761) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 15301927012) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 1826911)) (node (node (lf 5570256915) (lf 3309867) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783081) (lf 116560312827956) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485861384) (lf 1062977070777794724)) (node (node (lf 120407060603027) (lf 3473751) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136297) (lf 139652204838996) (lf 66524279136297) (lf 66524279136297)) (lf 16040845519) (lf 59930565189677)) (node (node (lf 29140078370853) (lf 3473791) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 48934106603593) (lf 132507192074449))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 12080783412) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 17114587343)) (node (node (lf 12147990677) (lf 3408183) (lf 12147990677) (lf 12147990677)) (node (lf 3959840803) (lf 125356540198966) (lf 3959840803) (lf 3959840803)) (lf 58829979639883) (lf 66527500755017)) (node (node (lf 14832378013) (lf 3457381) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703145) (lf 15301656676) (lf 106115288703145) (lf 106115288703145)) (lf 6107603027) (lf 130307900350669)) (node (node (lf 125906229502117) (lf 12214902838) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956087) (lf 1777877) (lf 2039929))) (node (node (node (lf 253969) (lf 3260687) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 15302008932) (lf 12684992677) (lf 12684992677)) (lf 8412634141899923931268) (lf 122060556402848)) (node (node (lf 100615985488019) (lf 3277119) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608667668) (lf 136351925076026) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 136904835899593)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (node (lf 11584834534455804051498) (lf 138554572243056) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 51132995510293) (lf 62129856929895)) (node (node (lf 100617059377319) (lf 15704342533) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117023) (lf 12765570287955624935450) (lf 2089195)))) (node (node (node (node (lf 1335431) (lf 1720444884026638398) (lf 1335431) (lf 1335431)) (node (lf 128105521160359) (lf 12483354682) (lf 128105521160359) (lf 128105521160359)) (lf 106115557171377) (lf 121510733455565)) (node (node (lf 663569) (lf 3195173) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 119858042454056) (lf 16040452267) (lf 16040452267)) (lf 963883583311200390) (lf 13134568226422340206628)) (node (node (lf 972878685320429716) (lf 3342667) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015642742935) (lf 131954818023496) (lf 105015642742935) (lf 105015642742935)) (lf 6375989319) (lf 13355938164705535475786)) (node (node (lf 3422871587) (lf 3219847) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 12617996333166656897094) (lf 1144046262788374734))) (node (node (node (lf 73735) (lf 1729450434685173824) (lf 73735) (lf 73735)) (node (lf 58827831894059) (lf 15704580202) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 69825364451407)) (node (node (lf 10403111059) (lf 3178801) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 12080431156) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035269) (lf 108202919607636519910162470)) (node (node (lf 1946378261) (lf 3391835) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023593) (lf 128657222615126) (lf 66524816023593) (lf 66524816023593)) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 88253503491431971867082756) (lf 3309953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 14564384981) (lf 132507057660081))) (node (node (node (lf 368669) (lf 3178761) (lf 368669) (lf 368669)) (node (lf 7315234859) (lf 12483436602) (lf 7315234859) (lf 7315234859)) (lf 97926681079912863791333380) (lf 9371950412022486253726)) (node (node (lf 7822230220957683957892) (lf 3522871) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 33538930286643) (lf 136351656640566) (lf 33538930286643) (lf 33538930286643)) (lf 12175328519692063703115) (lf 62129454227529)) (node (node (lf 8117414157133615939732) (lf 3408231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280873) (lf 138553766936676) (lf 136901614280873) (lf 136901614280873)) (lf 5839151171) (lf 132507057823917)) (node (node (lf 8412526040113757855876) (lf 13422362629) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705583) (lf 16711885001) (lf 1693419987324829752))) (node (node (node (lf 385031) (lf 3490067) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 15704662122) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 6913040483)) (node (node (lf 10805764245) (lf 3457347) (lf 10805764245) (lf 10805764245)) (node (lf 103366442524820) (lf 116561118134336) (lf 103366442524820) (lf 103366442524820)) (lf 7315497029) (lf 136905372803241)) (node (node (lf 14966841503) (lf 3482023) (lf 14966841503) (lf 14966841503)) (node (lf 11584834533905444192282) (lf 139654889193596) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12544200348022960848916) (lf 62129856897071)) (node (node (lf 819750800901554310) (lf 16643981317) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551833759) (lf 14967070875) (lf 1925307)))) (node (node (node (node (lf 1597603) (lf 8523849849) (lf 1597603) (lf 1597603)) (node (lf 128104447385737) (lf 13422878792) (lf 128104447385737) (lf 128104447385737)) (lf 7121298999747529801888) (lf 14832804045)) (node (node (lf 1712273) (lf 3375401) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 131952670539816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 1269787) (lf 3391829) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 117661971955796) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 11208532131) (lf 3441021) (lf 11208532131) (lf 11208532131)) (lf 106115557187741) (lf 12617996332616565440534) (lf 1974385))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (node (lf 96218878664867) (lf 16644104312) (lf 96218878664867) (lf 96218878664867)) (lf 13624729795) (lf 12913148743045081579550)) (node (node (lf 46732801122323) (lf 3309875) (lf 46732801122323) (lf 46732801122323)) (node (lf 8855234388183685070992) (lf 138550545711156) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443769540) (lf 1908841)) (node (node (lf 6241361941) (lf 3277149) (lf 6241361941) (lf 6241361941)) (node (lf 12416639157) (lf 139652339056726) (lf 12416639157) (lf 12416639157)) (lf 132505178595529) (lf 110016382146554406048989228)) (node (node (lf 99517145063587) (lf 1106053) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697948) (lf 14564384969) (lf 8892402629997261095088))) (node (node (node (lf 1679505) (lf 3195149) (lf 1679505) (lf 1679505)) (node (lf 7315234853) (lf 13422960712) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 14967054545)) (node (node (lf 47832447049751) (lf 3391803) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834773) (lf 109963645616186) (lf 33538661834773) (lf 33538661834773)) (lf 129206375243971) (lf 57731139051561)) (node (node (lf 4228112407) (lf 3539303) (lf 4228112407) (lf 4228112407)) (node (lf 16711688377) (lf 16643981414) (lf 16711688377) (lf 16711688377)) (lf 1744981) (lf 139104127590573)) (node (node (lf 30239724216359) (lf 14362001413) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405495) (lf 1794139) (lf 16711876792))) (node (node (node (lf 1433745) (lf 3277077) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 16644186232) (lf 7449485359) (lf 7449485359)) (lf 56630151028807) (lf 7181492323)) (node (node (lf 10805764233) (lf 3162439) (lf 10805764233) (lf 10805764233)) (node (lf 1499191) (lf 12885737536) (lf 1499191) (lf 1499191)) (lf 14832738507) (lf 1117024664621449384)) (node (node (lf 12953329823) (lf 3473779) (lf 12953329823) (lf 12953329823)) (lf 35738222026805) (lf 121510330671253) (lf 69826438324303)) (node (node (lf 31338833174537) (lf 17046683653) (lf 31338833174537) (lf 31338833174537)) (lf 9371810785588751483038) (lf 68725718605909) (lf 8389501021))))) (node (node (node (node (node (lf 286739) (lf 16980353213) (lf 286739) (lf 286739)) (node (lf 89464347826474012186542088) (lf 11274616839) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 96716463925156082222497824) (lf 68725718556701)) (node (node (lf 1433759) (lf 3244315) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 98967321215016) (lf 7449468967) (lf 7449468967)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 10805747849) (lf 3408201) (lf 10805747849) (lf 10805747849)) (node (lf 34638307581975) (lf 139650862661696) (lf 34638307581975) (lf 34638307581975)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 12953329821) (lf 3408249) (lf 12953329821) (lf 12953329821)) (lf 33539064504349) (lf 990910679573102740) (lf 140203907735787))) (node (node (node (lf 303109) (lf 8523751489) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 14630469639) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869298094524989600) (lf 139103053717709)) (node (node (lf 1812127763) (lf 3162411) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 102266661453876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754491495030974873608) (lf 129757943210148)) (node (node (lf 50031738707987) (lf 3359063) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136309) (lf 131955623329876) (lf 66524279136309) (lf 66524279136309)) (lf 16040714443) (lf 62129722712109)) (node (node (lf 29139809902627) (lf 3383707) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 999917878962077846) (lf 132507192107241))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837765199746654370) (lf 11274616849) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734412128323) (lf 14967038159)) (node (node (lf 14295408787) (lf 3506485) (lf 14295408787) (lf 14295408787)) (node (lf 3959873587) (lf 116560447045686) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443753096) (lf 66528037642343)) (node (node (lf 14832345243) (lf 3375461) (lf 14832345243) (lf 14832345243)) (node (lf 12416639145) (lf 136354072559706) (lf 12416639145) (lf 12416639145)) (lf 16174948553) (lf 132507057873101)) (node (node (lf 99517413531813) (lf 11275378728) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244511) (lf 16711885015) (lf 811059))) (node (node (node (lf 1679517) (lf 3162383) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 14630469649) (lf 11879686309) (lf 11879686309)) (lf 125908377215173) (lf 14832771233)) (node (node (lf 12282224791) (lf 3178813) (lf 12282224791) (lf 12282224791)) (node (lf 11363464596172608782356) (lf 12483084346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053962173263995074) (lf 136905372803301)) (node (node (lf 12819112095) (lf 3178861) (lf 12819112095) (lf 12819112095)) (node (lf 33539064487979) (lf 138554169589866) (lf 33539064487979) (lf 33539064487979)) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 88858040197222780681601030) (lf 15301910628) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691372703) (lf 50033349713947) (lf 2072811)))) (node (node (node (node (lf 1335429) (lf 8523735135) (lf 1335429) (lf 1335429)) (node (lf 101716705222823) (lf 12214255623) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 14832853197)) (node (node (lf 139273) (lf 3391779) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 109962437656616) (lf 16040468655) (lf 16040468655)) (lf 118211393151171) (lf 57731139018789)) (node (node (lf 14564139169) (lf 3162443) (lf 14564139169) (lf 14564139169)) (node (lf 11437260579666835849238) (lf 125357748158536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7449747535) (lf 59930564976683)) (node (node (lf 2885984291) (lf 3506553) (lf 2885984291) (lf 2885984291)) (lf 35738221977645) (lf 52232641470535) (lf 140203907735727))) (node (node (node (lf 1351813) (lf 8121098305) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 835591) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 82814444134824463330082835) (lf 3391789) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030849705) (lf 117659824472116) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542185) (lf 119861129461846) (lf 35737953542185) (lf 35737953542185)) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 55528357437477) (lf 3178881) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472885) (lf 66526426882133) (lf 132507192074417))) (node (node (node (lf 237585) (lf 3514795) (lf 237585) (lf 237585)) (node (lf 3288703019) (lf 12214255633) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 17114587295)) (node (node (lf 14295474325) (lf 3424567) (lf 14295474325) (lf 14295474325)) (node (lf 3959840787) (lf 12214648886) (lf 3959840787) (lf 3959840787)) (lf 58829979607107) (lf 66527500754985)) (node (node (lf 12684861589) (lf 3506533) (lf 12684861589) (lf 12684861589)) (node (lf 12953526453) (lf 128658162139236) (lf 12953526453) (lf 12953526453)) (lf 5704933443) (lf 130307900350637)) (node (node (lf 6641602578041397330052) (lf 12483338298) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148527) (lf 136903762026697) (lf 8121032793))) (node (node (node (lf 385041) (lf 3293455) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 835601) (lf 15906218149) (lf 15906218149)) (lf 8412670170696942895236) (lf 122060556337312)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 136904835899561)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (node (lf 11584834534455804051482) (lf 139654083887216) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12544200349672429731908) (lf 69826572574827)) (node (node (lf 100617059360931) (lf 15704563818) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 12765561280206010400794) (lf 2089179)))) (node (node (node (node (lf 1597575) (lf 17114718431) (lf 1597575) (lf 1597575)) (node (lf 128104447402121) (lf 12885426183) (lf 128104447402121) (lf 128104447402121)) (lf 106115557171361) (lf 121510733455517)) (node (node (lf 1187977) (lf 3227941) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 125355600674856) (lf 12819226791) (lf 12819226791)) (lf 1646665) (lf 13134550210374361710628)) (node (node (lf 972878684649324680) (lf 3178833) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104465954168998) (lf 136352864600136) (lf 104465954168998) (lf 104465954168998)) (lf 7449731143) (lf 13355938164705535475754)) (node (node (lf 3422904355) (lf 3375485) (lf 3422904355) (lf 3422904355)) (lf 95509714830349899919622172) (lf 12617996333166656897046) (lf 1144046262788374702))) (node (node (node (lf 188423) (lf 3162371) (lf 188423) (lf 188423)) (node (lf 58827831861283) (lf 16107044871) (lf 58827831861283) (lf 58827831861283)) (lf 97322144410151951708749891) (lf 69825364451359)) (node (node (lf 84672462880915) (lf 3211569) (lf 84672462880915) (lf 84672462880915)) (node (lf 132504104607917) (lf 128654940913716) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 13208337187768711561254)) (node (node (lf 4093878299) (lf 3440987) (lf 4093878299) (lf 4093878299)) (node (lf 11511308769138242404392) (lf 131955757547606) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 14027448525) (lf 62129722662957)) (node (node (lf 88255274378863047984037892) (lf 3342721) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 119311441764553) (lf 132506789224625))) (node (node (node (lf 9887797121271134814212) (lf 3211529) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3288703013) (lf 12885426193) (lf 3288703013) (lf 3288703013)) (lf 112713432342723) (lf 14967087321)) (node (node (lf 1237015) (lf 3178809) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 138550679928886) (lf 31339638579237) (lf 31339638579237)) (lf 113813212455107) (lf 62129454227497)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (node (lf 16711622837) (lf 139653278580836) (lf 16711622837) (lf 16711622837)) (lf 5839151123) (lf 139104396091597)) (node (node (lf 1368103) (lf 13422862408) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 1777865) (lf 136904835801273))) (node (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 16107044881) (lf 3288719403) (lf 3288719403)) (lf 47833655337027) (lf 7181475939)) (node (node (lf 10134659209) (lf 3490115) (lf 10134659209) (lf 10134659209)) (node (lf 101167217803412) (lf 117660629778496) (lf 101167217803412) (lf 101167217803412)) (lf 7315628109) (lf 132506789159081)) (node (node (lf 8191210140627843104918) (lf 3359091) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819341499) (lf 12544200349672429617172) (lf 69826438324327)) (node (node (lf 1384489) (lf 16644087928) (lf 1384489) (lf 1384489)) (lf 7084410014100092207262) (lf 999920078253801626) (lf 1794235)))) (node (node (node (node (lf 873787397950718084) (lf 8523849841) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521225897) (lf 14227767303) (lf 128105521225897) (lf 128105521225897)) (lf 869299194305118384) (lf 16980353237)) (node (node (lf 1543675923) (lf 3408169) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 136350717116456) (lf 1450033) (lf 1450033)) (lf 48933166964745) (lf 130307766132901)) (node (node (lf 32437673631771) (lf 3424597) (lf 32437673631771) (lf 32437673631771)) (node (lf 104465886920854) (lf 119860995244116) (lf 104465886920854) (lf 104465886920854)) (lf 14966989007) (lf 1941613)) (node (node (lf 11476967587) (lf 3473789) (lf 11476967587) (lf 11476967587)) (lf 139101174472891) (lf 122609976533143) (lf 7584211025))) (node (node (node (lf 1237127) (lf 3227907) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 16912449543) (lf 129204361732267) (lf 129204361732267)) (lf 111063963566275) (lf 14967070935)) (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 139650057355316) (lf 3691421747) (lf 3691421747)) (lf 7969930299079227113608) (lf 62129454243941)) (node (node (lf 6241624093) (lf 3342685) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297269) (lf 125358956118106) (lf 136901614297269) (lf 136901614297269)) (lf 16174948559) (lf 110016824881924623630434348)) (node (node (lf 125905424130211) (lf 139269) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401632412) (lf 16711885015) (lf 1085498367919390896))) (node (node (node (lf 1286277) (lf 3244301) (lf 1286277) (lf 1286277)) (node (lf 7315365933) (lf 14227767313) (lf 7315365933) (lf 7315365933)) (lf 125907840311491) (lf 14967054497)) (node (node (lf 10256632915856606773254) (lf 3440955) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 29140480991253) (lf 116560715481146) (lf 29140480991253) (lf 29140480991253)) (lf 129207314784459) (lf 66528037642313)) (node (node (lf 6375596055) (lf 3359083) (lf 6375596055) (lf 6375596055)) (node (lf 16711622825) (lf 16912449638) (lf 16711622825) (lf 16711622825)) (lf 48933972369477) (lf 9298240007368016167116)) (node (node (lf 56628003282983) (lf 14362386518) (lf 56628003282983) (lf 56628003282983)) (lf 106115691405487) (lf 51133398278219) (lf 136904768684216))) (node (node (node (lf 1695889) (lf 3211543) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 16912449553) (lf 3154468903) (lf 3154468903)) (lf 56630687899719) (lf 6913024067)) (node (node (lf 12416458903) (lf 3211591) (lf 12416458903) (lf 12416458903)) (node (lf 31339772796951) (lf 128655746220096) (lf 31339772796951) (lf 31339772796951)) (lf 14027432133) (lf 1080992018976014504)) (node (node (lf 1319071) (lf 3506547) (lf 1319071) (lf 1319071)) (lf 35738222026797) (lf 120960776315076) (lf 69826438324271)) (node (node (lf 31338833158153) (lf 17046741118) (lf 31338833158153) (lf 31338833158153)) (lf 9371806279240076607646) (lf 51133398294557) (lf 8389500989))))) (node (node (node (node (node (lf 548899) (lf 139104127525053) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582280) (lf 11275395112) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421881) (lf 12839352759550854397980)) (node (node (lf 1695903) (lf 3277083) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 100066832859176) (lf 7449600047) (lf 7449600047)) (lf 113812943986883) (lf 59930162520133)) (node (node (lf 12416458901) (lf 3457353) (lf 12416458901) (lf 12416458901)) (node (lf 11437260579666835947558) (lf 116561655005256) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 1581217) (lf 3424633) (lf 1581217) (lf 1581217)) (lf 68723570860085) (lf 1761367) (lf 132507192090831))) (node (node (node (lf 565253) (lf 8389599345) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 14630838362) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 139103053717661)) (node (node (lf 3422740499) (lf 3195179) (lf 3422740499) (lf 3422740499)) (node (lf 106114751783085) (lf 105565196386356) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527523827993837576) (lf 127558718357668)) (node (node (lf 10404224882845128286226) (lf 3408215) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558569) (lf 136353669906516) (lf 35737953558569) (lf 35737953558569)) (lf 14966972615) (lf 68726792478821)) (node (node (lf 55528088969251) (lf 3408255) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 122060220711062) (lf 132507192107217))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944579064430763) (lf 11275477032) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 17114587351)) (node (node (lf 99516339626131) (lf 3522869) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405347) (lf 117659958689846) (lf 3691405347) (lf 3691405347)) (lf 1663051) (lf 62129454243913)) (node (node (lf 10805813397) (lf 3391845) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297257) (lf 138553095848026) (lf 136901614297257) (lf 136901614297257)) (lf 8855378520966094717072) (lf 132507057873069)) (node (node (lf 125905692598437) (lf 12080685108) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956091) (lf 14564368585) (lf 679987))) (node (node (node (lf 1679533) (lf 3211535) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 14630920282) (lf 12685025453) (lf 12685025453)) (lf 125908377247941) (lf 122060556402896)) (node (node (lf 14429708439) (lf 3277117) (lf 14429708439) (lf 14429708439)) (node (lf 11363446580124630417428) (lf 128655343566906) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1679437) (lf 132506789388489)) (node (node (lf 14966595743) (lf 3244397) (lf 14966595743) (lf 14966595743)) (node (lf 33539064487963) (lf 139653681234026) (lf 33539064487963) (lf 33539064487963)) (lf 51133264076821) (lf 9298240007367613317292)) (node (node (lf 96218610196643) (lf 835589) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 12765570287955625001034) (lf 2072795)))) (node (node (node (node (lf 1597573) (lf 8523735103) (lf 1597573) (lf 1597573)) (node (lf 97318121824393) (lf 12214919222) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389089) (lf 16980353243)) (node (node (lf 270353) (lf 3522851) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 116559507521576) (lf 11745452199) (lf 11745452199)) (lf 927851487757353094) (lf 59930162274341)) (node (node (lf 828750302433935496) (lf 3244363) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579116744491030) (lf 13422608456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6375989323) (lf 61030076801067)) (node (node (lf 6644080675) (lf 3539321) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 52232641470487) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 1729451534465237056) (lf 1613957) (lf 1613957)) (node (lf 32438747504683) (lf 1106022) (lf 32438747504683) (lf 32438747504683)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 10134659219) (lf 3457325) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 119858847760436) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 13208364209916567371846)) (node (node (lf 981886983818403986) (lf 3539287) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 66524816023605) (lf 125358687682646) (lf 66524816023605) (lf 66524816023605)) (lf 1712209) (lf 68726792478765)) (node (node (lf 55528894308389) (lf 3211649) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 66526426882121) (lf 132507191877809))) (node (node (node (lf 368657) (lf 3547567) (lf 368657) (lf 368657)) (node (lf 3020251173) (lf 12215001142) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 14295670933) (lf 3473719) (lf 14295670933) (lf 14295670933)) (node (lf 92484965266054652776169490) (lf 128655075131446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 12175256455500821782594) (lf 57731273269289)) (node (node (lf 14832345237) (lf 3539301) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184565) (lf 131956697071716) (lf 136902151184565) (lf 136902151184565)) (lf 5704933395) (lf 139104396091621)) (node (node (lf 8412490009117514285188) (lf 12885426181) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 34638576148511) (lf 14564368585) (lf 8121032761))) (node (node (node (lf 647185) (lf 3326223) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 1187942) (lf 15906349229) (lf 15906349229)) (lf 8412670172895966150788) (lf 122060287901856)) (node (node (lf 118209782210711) (lf 3440961) (lf 118209782210711) (lf 118209782210711)) (node (lf 103915996881045) (lf 139650460008506) (lf 103915996881045) (lf 103915996881045)) (lf 6241787981) (lf 128108474212521)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (node (lf 11584834534455803985946) (lf 138555109113976) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 12544200349672429731860) (lf 69826572574823)) (node (node (lf 783718705347707014) (lf 16107044869) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866551) (lf 12765570287405265141786) (lf 2089147)))) (node (node (node (node (lf 1335443) (lf 17114587327) (lf 1335443) (lf 1335443)) (node (lf 128104984289445) (lf 12886007872) (lf 128104984289445) (lf 128104984289445)) (lf 106115557105825) (lf 139103053766861)) (node (node (lf 1319057) (lf 3309861) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 11275124776) (lf 16040452263) (lf 16040452263)) (lf 44535120453701) (lf 13134568224772871192612)) (node (node (lf 972878685320429704) (lf 3342673) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 104465954168982) (lf 138551887888456) (lf 104465954168982) (lf 104465954168982)) (lf 7449862223) (lf 13355929156955920744490)) (node (node (lf 6644129827) (lf 3391869) (lf 6644129827) (lf 6644129827)) (lf 106115557187765) (lf 12617969311018801217558) (lf 1080995317913600174))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (node (lf 10994520702001000833058) (lf 16107233392) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 1220629) (lf 3244337) (lf 1220629) (lf 1220629)) (node (lf 132504104607913) (lf 131953475846196) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 13208364209916567142438)) (node (node (lf 6241361947) (lf 3490139) (lf 6241361947) (lf 6241361947)) (node (lf 106115288719541) (lf 136353804124246) (lf 106115288719541) (lf 106115288719541)) (lf 132505178595533) (lf 68726792429645)) (node (node (lf 88255274414894044026257412) (lf 1105925) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7084401006900703232156) (lf 136903762043093) (lf 1085498367919587536))) (node (node (node (lf 1286289) (lf 3293449) (lf 1286289) (lf 1286289)) (node (lf 4094042157) (lf 12886089792) (lf 4094042157) (lf 4094042157)) (lf 117111478853827) (lf 14967087313)) (node (node (lf 30238650327059) (lf 3211577) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638579221) (lf 139650191573046) (lf 31339638579221) (lf 31339638579221)) (lf 120410416455883) (lf 66527500738633)) (node (node (lf 2080595991) (lf 3457383) (lf 2080595991) (lf 2080595991)) (node (lf 12953526441) (lf 15704342630) (lf 12953526441) (lf 12953526441)) (lf 6107586627) (lf 139104396091565)) (node (node (lf 30239321546787) (lf 14227767301) (lf 30239321546787) (lf 30239321546787)) (lf 69823216672799) (lf 2040025) (lf 16712007896))) (node (node (node (lf 9961593105864873607174) (lf 3195157) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 16107315312) (lf 3288719399) (lf 3288719399)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 12416376981) (lf 3195205) (lf 12416376981) (lf 12416376981)) (node (lf 103366241058964) (lf 119859653066816) (lf 103366241058964) (lf 103366241058964)) (lf 14027432139) (lf 136904835670185)) (node (node (lf 1297054836638056464) (lf 3391859) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 855787295844155546) (lf 121510599237829) (lf 61030076833871)) (node (node (lf 31338833174565) (lf 16912449541) (lf 31338833174565) (lf 31338833174565)) (lf 9371810785588751548590) (lf 1810525) (lf 1144052859522465978)))) (node (node (node (node (lf 1089541) (lf 8523849793) (lf 1089541) (lf 1089541)) (node (lf 128104984289417) (lf 14228185172) (lf 128104984289417) (lf 128104984289417)) (lf 869299194305118368) (lf 14832803997)) (node (node (lf 1812111379) (lf 3424553) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 138549740404776) (lf 35737416622121) (lf 35737416622121)) (lf 57730333745221) (lf 128108474179749)) (node (node (lf 32437539397651) (lf 3473749) (lf 32437539397651) (lf 32437539397651)) (node (lf 1515577) (lf 125358553464916) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 62129722712165)) (node (node (lf 11476983971) (lf 3506557) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 122060287959238) (lf 7584210993))) (node (node (node (lf 1368199) (lf 3260675) (lf 1368199) (lf 1368199)) (node (lf 129204227498147) (lf 16912539772) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 14967070927)) (node (node (lf 10182836931262867980292) (lf 3391797) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 102266795671606) (lf 3959857203) (lf 3959857203)) (lf 8560226109437932765320) (lf 66527500755045)) (node (node (lf 10805813403) (lf 3318163) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719529) (lf 14630568026) (lf 106115288719529) (lf 106115288719529)) (lf 14027432137) (lf 110016824881924623227781164)) (node (node (lf 99517413499043) (lf 1089553) (lf 99517413499043) (lf 99517413499043)) (lf 9298010295745849426076) (lf 1777879) (lf 1085498367650955440))) (node (node (node (lf 1417349) (lf 3260685) (lf 1417349) (lf 1417349)) (node (lf 90673421238059478307651620) (lf 14228267092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377182403) (lf 14966988961)) (node (node (lf 10256777031044682629126) (lf 3473723) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339638464533) (lf 117660227125306) (lf 31339638464533) (lf 31339638464533)) (lf 981897982156300482) (lf 66528037642281)) (node (node (lf 6375858207) (lf 3391851) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433594024) (lf 17046683750) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 48933972369429) (lf 9298240007368016167084)) (node (node (lf 56628540153895) (lf 14630469637) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 51133398278171) (lf 136904768684216))) (node (node (node (lf 1302663) (lf 3227927) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 16912621692) (lf 4228243499) (lf 4228243499)) (lf 56630151012419) (lf 6913024035)) (node (node (lf 14563942551) (lf 3227975) (lf 14563942551) (lf 14563942551)) (node (lf 34638441930775) (lf 131954281152576) (lf 34638441930775) (lf 34638441930775)) (lf 14832771277) (lf 1117020815994978472)) (node (node (lf 12953329823) (lf 3539315) (lf 12953329823) (lf 12953329823)) (lf 35738222026781) (lf 120960776315028) (lf 69826438291535)) (node (node (lf 89462576903014139050622984) (lf 139271) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 68725718605901) (lf 8389369917))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139104060407996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678565896) (lf 12080021511) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421873) (lf 12839492372788972978204)) (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 102265856147496) (lf 11879702695) (lf 11879702695)) (lf 118210990497987) (lf 59930162520101)) (node (node (lf 14563942549) (lf 3490121) (lf 14563942549) (lf 14563942549)) (node (lf 11437260579666835947542) (lf 117661166649416) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 1335331) (lf 3449251) (lf 1335331) (lf 1335331)) (lf 68723570860077) (lf 52232775721031) (lf 132507192090799))) (node (node (node (lf 1122437) (lf 8389599297) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 15301640199) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 3422773267) (lf 3244331) (lf 3422773267) (lf 3422773267)) (node (lf 132503030849709) (lf 109963242962996) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527527676485877768) (lf 129757741613220)) (node (node (lf 10404368998033204142098) (lf 3424599) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524816023607) (lf 138552693194836) (lf 66524816023607) (lf 66524816023607)) (lf 16040714439) (lf 59930565189709)) (node (node (lf 55528894275619) (lf 3441023) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 1777753) (lf 132507192107185))) (node (node (node (lf 13490266249) (lf 3449251) (lf 13490266249) (lf 13490266249)) (node (lf 1053944579064422562) (lf 12080021521) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412161093) (lf 14967038111)) (node (node (lf 117110136283283) (lf 3359031) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405331) (lf 119858981978166) (lf 3691405331) (lf 3691405331)) (lf 58829979623499) (lf 62129454243881)) (node (node (lf 12684894365) (lf 3424613) (lf 12684894365) (lf 12684894365)) (node (lf 16711622839) (lf 139652607492186) (lf 16711622839) (lf 16711622839)) (lf 5839167571) (lf 139104127639781)) (node (node (lf 125906229469349) (lf 12214255621) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211743) (lf 16711885013) (lf 203416228479026))) (node (node (node (lf 918828892453732484) (lf 3244303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 15301640209) (lf 15906250925) (lf 15906250925)) (lf 7822338331541218279556) (lf 999920078052524192)) (node (node (lf 14429905047) (lf 3162431) (lf 14429905047) (lf 14429905047)) (node (lf 11363464594523139899412) (lf 131953878499386) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 132506789388457)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115755) (lf 136355548954736) (lf 34638576115755) (lf 34638576115755)) (lf 48933972254741) (lf 1957999)) (node (node (lf 100616656707747) (lf 1089638) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 12765570287955625000986) (lf 2072763)))) (node (node (node (node (lf 1204359) (lf 8523604031) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 12482723847) (lf 128104984289447) (lf 128104984289447)) (lf 106115691323553) (lf 14832853149)) (node (node (lf 401425) (lf 3178789) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 117659019165736) (lf 12819226795) (lf 12819226795)) (lf 963880284776317062) (lf 13134568226422340206660)) (node (node (lf 972865490509791368) (lf 3293515) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107859607) (lf 128656283091016) (lf 101717107859607) (lf 101717107859607)) (lf 7449731147) (lf 61030076604459)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 47834326425623) (lf 140203773485231))) (node (node (node (lf 1105927) (lf 1729451534196801600) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 15704342535) (lf 58827831877675) (lf 58827831877675)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 10403094675) (lf 3506477) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766697) (lf 125356405981236) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035271) (lf 13208364209916567371814)) (node (node (lf 1286173) (lf 3359067) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 14362132566) (lf 66524279119913) (lf 66524279119913)) (lf 12396716465226540220432) (lf 68727060930661)) (node (node (lf 55528894341157) (lf 3244417) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 66526426865737) (lf 132507057856721))) (node (node (node (lf 630801) (lf 3383707) (lf 630801) (lf 630801)) (node (lf 4094009387) (lf 12482723857) (lf 4094009387) (lf 4094009387)) (lf 97926090784102505085681668) (lf 140202699579551)) (node (node (lf 117110136348821) (lf 3506487) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 131953610063926) (lf 1482805) (lf 1482805)) (lf 12175328513094859710530) (lf 66528037642341)) (node (node (lf 14832607389) (lf 3359079) (lf 14832607389) (lf 14832607389)) (node (lf 12416622761) (lf 136354743648356) (lf 12416622761) (lf 12416622761)) (lf 6107619411) (lf 132507057823949)) (node (node (lf 8412526040113556504708) (lf 12885991488) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705591) (lf 16711885013) (lf 8120901689))) (node (node (node (lf 253959) (lf 3391763) (lf 253959) (lf 253959)) (node (lf 8707709976289488486564) (lf 15704342545) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172896167501956) (lf 120960776274080)) (node (node (lf 7896026205551422750854) (lf 3547567) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366442524836) (lf 109964048269376) (lf 103366442524836) (lf 103366442524836)) (lf 6241755205) (lf 136905372803273)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (node (lf 11584825526706189451290) (lf 139654620758136) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12544182333624451366932) (lf 62129856897103)) (node (node (lf 819750800968704134) (lf 16107217008) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551833775) (lf 14967087323) (lf 1925339)))) (node (node (node (node (lf 1597587) (lf 140203706269886) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 13422362631) (lf 128105521160357) (lf 128105521160357)) (lf 106115288670369) (lf 139103053766813)) (node (node (lf 1450129) (lf 3227943) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 128654135607336) (lf 16040583343) (lf 16040583343)) (lf 48933166964805) (lf 13134568226422339960868)) (node (node (lf 972878685320413320) (lf 3375445) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 101167352037526) (lf 139651399532616) (lf 101167352037526) (lf 101167352037526)) (lf 14027448523) (lf 13355938164155175485482)) (node (node (lf 87650737709102135901454371) (lf 3416479) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557187757) (lf 12617996333166656798742) (lf 1144045712696787118))) (node (node (node (lf 581639) (lf 3195139) (lf 581639) (lf 581639)) (node (lf 10994736874783114616866) (lf 16643981319) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 29139004465171) (lf 3326257) (lf 29139004465171) (lf 29139004465171)) (node (lf 7084346957107568115856) (lf 136351522422836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668971721) (lf 13208364209366475784230)) (node (node (lf 4093878293) (lf 3539291) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974313) (lf 138552827412566) (lf 101717107974313) (lf 101717107974313)) (lf 14027448521) (lf 68726792429613)) (node (node (lf 95119098552483) (lf 1089543) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401697964) (lf 14564384981) (lf 1085498367919587504))) (node (node (node (lf 1417361) (lf 3178765) (lf 1417361) (lf 1417361)) (node (lf 4094009381) (lf 13422362641) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 14967087265)) (node (node (lf 47832446984211) (lf 3359035) (lf 47832446984211) (lf 47832446984211)) (node (lf 33538661834789) (lf 105565599039546) (lf 33538661834789) (lf 33538661834789)) (lf 120410282221763) (lf 66527500738601)) (node (node (lf 6375596059) (lf 3506535) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184553) (lf 16107044966) (lf 136902151184553) (lf 136902151184553)) (lf 6107586579) (lf 139104127590605)) (node (node (lf 56627600613411) (lf 14228168788) (lf 56627600613411) (lf 56627600613411)) (lf 96114251527134608856825886) (lf 16711885001) (lf 16712007864))) (node (node (node (lf 1302673) (lf 3227925) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 16643981329) (lf 4228259887) (lf 4228259887)) (lf 47834058006599) (lf 6778806307)) (node (node (lf 14563860629) (lf 3342661) (lf 14563860629) (lf 14563860629)) (node (lf 846777897163456660) (lf 125357211287616) (lf 846777897163456660) (lf 846777897163456660)) (lf 13758980293) (lf 1117024664621449416)) (node (node (lf 10805829789) (lf 3424627) (lf 10805829789) (lf 10805829789)) (lf 1548349) (lf 119311307415701) (lf 61030076833839)) (node (node (lf 31339370061863) (lf 16912523388) (lf 31339370061863) (lf 31339370061863)) (lf 9371810785588751548574) (lf 51133398294605) (lf 2072701)))) (node (node (node (node (lf 73733) (lf 8523817073) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 14362001415) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305052832) (lf 16980353229)) (node (node (lf 3422724115) (lf 3457321) (lf 3422724115) (lf 3422724115)) (node (lf 35737416605737) (lf 139649252048936) (lf 35737416605737) (lf 35737416605737)) (lf 48933166948361) (lf 130307497435301)) (node (node (lf 50031738724379) (lf 3490133) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558581) (lf 14227914836) (lf 35737953558581) (lf 35737953558581)) (lf 13893198023) (lf 68727060930667)) (node (node (lf 93469629776035) (lf 3539325) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 122060287959190) (lf 7584194665))) (node (node (node (lf 1630343) (lf 3293443) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 17046683655) (lf 129204361715875) (lf 129204361715875)) (lf 46734143692867) (lf 17114587355)) (node (node (lf 10182981046450943836164) (lf 3424565) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187619) (lf 105565330604086) (lf 3557187619) (lf 3557187619)) (lf 8560262138234951729288) (lf 57731273498697)) (node (node (lf 10537361557) (lf 3342687) (lf 10537361557) (lf 10537361557)) (node (lf 12953526455) (lf 128657491050586) (lf 12953526455) (lf 12953526455)) (lf 132505178579145) (lf 132507057873125)) (node (node (lf 125905692565667) (lf 1187973) (lf 125905692565667) (lf 125905692565667)) (lf 1564735) (lf 136903762043081) (lf 1085497268139327664))) (node (node (node (lf 1679493) (lf 3293453) (lf 1679493) (lf 1679493)) (node (lf 11611234469) (lf 14362001425) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 14832836817)) (node (node (lf 12282159251) (lf 3506491) (lf 12282159251) (lf 12282159251)) (node (lf 33538661720085) (lf 119859250413626) (lf 33538661720085) (lf 33538661720085)) (lf 1053955576194228418) (lf 62129453998121)) (node (node (lf 10805829787) (lf 3441003) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 131957099724906) (lf 1531963) (lf 1531963)) (lf 51132995625029) (lf 8855504637150434525356)) (node (node (lf 56628540137507) (lf 14630821978) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117051) (lf 52232909905995) (lf 136904768684216))) (node (node (node (lf 1433735) (lf 3277079) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 17046683665) (lf 7449468971) (lf 7449468971)) (lf 56630687883331) (lf 7181459523)) (node (node (lf 14563860617) (lf 3342663) (lf 14563860617) (lf 14563860617)) (node (lf 31339772698647) (lf 136352327729216) (lf 31339772698647) (lf 31339772698647)) (lf 15906513101) (lf 1117024664621220008)) (node (node (lf 12953329821) (lf 3252619) (lf 12953329821) (lf 12953329821)) (lf 68723839311931) (lf 118761551593620) (lf 69826438291503)) (node (node (lf 89464347826477860678582308) (lf 1105937) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356260913) (lf 68725718605853) (lf 1711436585126035516))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e468387ba9a170e845288d0185861f1a111c22314d92166339871d0d9e1a3a41bc991106d1ac642c8074844725140d08a710ce61ac453a871d0d761a3c1118a79104a207c53e87e11501088e21e822314b212f622585c714b9088e04c8097012601ec03c8a010b7e1bd41118229097a0d146804d0985760c1a682c7170e2613a426646b194e2026404b807b00f23414358871b0e4a1eec53e8d078fc21e5a675c097012a0cb41918ceb14a9341635e86bf14f2340e2eb8a588d6325140d08a710ce61a3c21e86b114b2112c2e48a5c929f16c453046b18b4e026404b809300f601e450086f30f7a088c25e82290ece074c238831d0d62253c42789810fa229e41a285bf1a0307c400c849099ff0cb415e837905c133f642b805299f7026404b86b90d9e33a267cc629102133de3e886bd14d933d636a8cf388961a3a673cc190d1d2e7e6738a58906b20d45cf4cf19302213c4918cef94da33b623d859099d7338c5264ce98f7e29d2673c6c914d933965268a8119c70f942104ce1812e02544138a550ffe20641bb83851502107c1ef8a5099bf1f4418e842299bb112c3478cdb982e15aa66cc22f0466179c2f2811f0246132c2638b9a90cb039c4324cd7981a1a42485c98f12150ee621b84f708d90ede1dc8061076d0c3e0cc830f05e533563388b5898f3150463c4c23875e308a669c4ff09f61a82668c33d0625333e28280670c421d8a666c50108cd332e2dd8b2c999317442dd8b06998f140423646df8dbe2a6454586c515291b7e66386df0d9a2d5a663cb110d8e2c32662c05700b202643b187be9987274c36689e699830aec15e8abd0fda2b5265fccbf161a1b6454a4cbf8d7e1b04545461782c205b420f46158c2e18524adc7ff1326213c4ad89730e22177c3e34cbd8f1214e43de4cbb86aa061408a4cb98ba619b265bc3ab05e132d62db85a097772eec3e84cb38c861992617c185185d32c606685c9022132be15a841a995b16ac6254cab8f7e0a2c3da4ca983ca0892653c1e7062d24164b88904994b190c24485a29947212c4c54ca186a61f6264fc3530fad26864a1876d109e26844084c9d863a1f6264dc1d3062d326635c86e91801325e4d18942924f261c4934c95974a1642649c9a3124532461a98c3e991f2f644a14c8d8d721b8c600c9e518022782474c86912d223a2645c1c719131b9c3514c8788f61ab2642c3491861320e1a48c2e99030e54177493f86920ad420c486d927e210e03a884310d931fe1c2836a9203253c4d1890098fb10d424648a18e9e019a426c84d114122764c3889c98f730645eb4c01804a008c6004c798e9e1efa62bc75318ad31de1f28c3698eb2e2c45f4c739716246a638c76d18df19c43564c6d88f631ae33886b298d319c43b686bb0d5d319e1ec831498cb0a4c04448e391c60e4a631c34d0fb122f64cb88bc98c316e42cf4c5f8c76167a62ec5430de60ad43de4c5b920631664cb894498af1d540334c558dde1f52629c7730d6d261622f857a908f211c4c24881931e2202628c9550d65312e01280211895313e3c4853b0f75313623280669897151c2b74c4986760c5244fc849113d311e3e388bb134625ca3acc75900cd31164cb8994988716d43ec4c4186761f6261fc5bb0fb130f65cb88ba987721144a84c398c52167a61bc335062930d62d88c338c8a167a618c2b5084130be15a8422985b0ddc2114c2b86f20da2614c62100cd231642688c4984f0d5c15a8226984b0d5c3eb4c23875a019a610c337062d307e2b78c1d9096247a60dc693183315bc60bc94912e2247260ac91f182725044614c11932e2462607c3510fb530365d688c0981716ec3ea4c0993462682603cbd9130130165de87d0980711e43564c018ce21a4a5ffc90512e226225fec5c70fa9225e4bf889697f70d043eb48d7909e235a5fcc84f13021f425fbc6e508c6130a483c84b120d2fd62e587d497e712042c885150d592fc64938bef930e269a5f6c34d0fad23f64bf88fc97d719e43e34be98a9e18ac240859097cf16cc2d04be58b7219143364be38fa22f865dd88bc97bf1dd43564bdd857a0e141704bdb85760c840ee82e50d6622ec5ecc9a3129d2f5e225869297ab19c43484bd38baa1f622bbc4650aee0bd41d48bd1874e019a5e7c5490f8d2f362da859e84e709cc11a4bcb8d4a1a8c281875100cd2f2635286a30a06119a5e1c52717852f1e339871d0e252f164d1895a97870a5c0444bc18ce61c5a5dfc94f134622625dec9451777265c4c14bb981b2035c5c84bb7860a1abc5dac8cd12ab25c44aa4bb3816a15b25d8c1a10d4d2ebe05a82e4975b21244a44bab863a2ea60ee8304974f164c2b68ba59246213c48b41cb8d4e1a8437581ca9733001c0d78b988c2b185403348658b82168242cc8651073014c41c885897471da43574ba1906a02e45cfc833000d2e7605d8b9b800e2e660298833131e215a489c0071226263c4194b979346231a5cac6cf0d212e4e427847b129e1ab25c8c1df03c22e3e0038075106e26444324b8d90ca01d25c5c84713312e264b989a313012e1e07385a0970b031c2bf4b8383720bca5c0c0cd0afd2dfe1968abe96fb2afc5bdc33115092de656085ad15892dde5ba8abf065a2a825bac323064e2a925b9cb73169e2d6435d8b6696e72dcc5a486c316992dce35e86cf16ad) (q (ReplayFast.packedGroup 6 0x35160738cb486bb03341ae4d43887a15fa675c1ad17a9325e64b88c69097212c3228cea9a7b1c6c3474d378ad62f6448b4d3583ba1aba675ca8110962974329863b14ca15246758a790fb21f546508a491a6a34f452286f106ae34dc53a4d3d94da29a433886b9035a34f453a86ef14b22f5c4a1884f12e61f1c15d8d41868e293269eca6d14d219c435c876d1a7a293469fc2bb187707743e386af187625d269ac6e31a6a29d269ec3411a6f208c52a4d3590460d6452a48cb930e232a699c9a712a7261c4a94d2f835a0b846068bd699d72a04425863b14ca29742a4865319d634bc524882114aa34cc52682bb1a6a260442789730f8e29b433c87e314e134d652e8ceb1502212c31d8a650a9234bc5248653104229546998a4d06460aec08485af14b234d440f8a751a6e1bcc3728a6d148a29a433881ad1a771f1c4b9884f1176250c69cc2e50ace1a4a69bc099012e01ec03c87bf0f7a1d043cb4d358132024c35c84c10b3629b465d86cb1489042604c8097012a1f4435c881f14ea1efc402874d084629a41aa81089a6702540498d3181ce0cfc08a4d2f99d62a0404b8095104229541d5834b084534b605a857099d7212c02c80550c76189a662c31d19d52e9653488c314d92e7e4958941119d248e492899712e9230e2a3847b089616445d2856a9097297453085470c5217d404c80930ca62e7c42588c314f229542d58d2f1a5a26044c1884f108a248c48c85910ad611c421e84bb198a2962696c8271a5a29f2697c09501260c7408a4d2d8132025c3e886b9105629d4693c7bf0e9a29b435e8a6891872974530884b14f22e7c31485f51185343640c8a7c918716ac2a38099012a024c08a810f06aa0c7405a8a451a32245c48c884f108a248c4c185910fa211c435c86e11a4d212e0498b9f012a04545cf86290bea02540498055137e0c741a98a49021e0d1c1ad80b501a22934522801705761f5452e8a610132024c03d8a0100b226fc6868a6908da06b417288c31096247c68c85a91a622962686c5470dd2296453685a908f6325664a8d18974f06b41744b9f81a6297453085470c5217d404c80950126343453c85ab0b262e9c49180b5109e245c4c081170ad60c7421e87d10d72130c5cf4d0d94ba17d43148d2d149202540498055137e343406f834701a2045a686c0d314ba29842a38099012a024c03b8a0100b226fc52680ef0576005c0568117063a0d6c5228d0d119e212c49585930b3216a42388a5909821ba423684ba9a5b02540498d2d1a5e29e41a981169a5f034c53085470132025404985ab0b26248c4278917130215ac21e8117063a0d3c6974d31892212ea697c7d1148a1ae437084c314b134b60698a6100ee280405a80ad01de310453c85ab174f151c5d34d2b99262602694c6e10fa1349e2608a58994724ac65187d09a4b213c49185929a470ddc1704d218bea19aa68fc5f50bf2299468ec63f0cd533a62a3856a92931d9c356484980ae29c433985a7016a172452e8d1d0b86175c5308a590a8e112c2b7891d1092252434a8bd70d7233a268eca7100ae172452e80b50ce6169c53c85bd0ba6298452c85470daa112c63d4d1b86a21f5a68cc5470ad9343e4c187d090af014c266890b10ad34065de869099f71af45c4c7c717121f4267bc7730d59339660c869480af015c66fc5d514f131ce63987fe9717034c086494f85860c1a4a2c5d10df50cee3ff8b8b128d042636b8a4480af169c084884512a2260c02b8a55034229c43398097012629b435e87d1063a0cc4522821f0b7a174c0e98a6114b2088e23d86b280af0684538805704462914339833b063a33da19dc097012a024c10f822903a61ae43e88423075629246758a8114da0bae3b986ae8447025c04a81ad0dae29241d58cde80af068453886730d06016402b8a7d0ec6088c5228cfb0132025c04987d1063a209410f8a7503a6346c3dd4223812e025436b87d1063a0ca440c8ce4821329c43398945132a088c52281ad14920cec53c86d70212340468c837705d6253c52a83ab14fa1c943478d0f0ffd33be2fa8580929f088c522833b14f2253c0848d010b4e1b5c18e87d11302213c4918099012a209c53e88211502186c2e2866b14b218a431f8a650a9e33ba68dc7670d5e29b268cc223148a04240d68a490342033417a444988921a3a68bc551106934060848223148a06b452481a11a01345639287fe9a270f041834d118fca1942680c0cd05e504264a78223148a06b452489190342169c52e81091a02112c685410994e225d41118a45035a292419d894f128a29e452e86730a8e0684688810914f9344652e86730e4a33d4685c5d314b10426084833905ea342c526494f928a0cec1118a61129e297453c8a710ce61a0c2dc8a5919ea1bf46744d0f8bea10f42c04d0783ba1aca681c54b0a9a2e6a25ec6730e4e1134347433b844629140d68a4912ea251448c81a1097a0cec68185c314c1340e2d38d0114ba172c52c86d914e219cc347871b0e4a1c7453e8d0714e934062a3856f074302d4179433b94e219cc3e9833b069a293452a8ce90d1e1b6452c85cb0b7e29745308547074133a604c80970e361c746744cc588f629b21d0ca710ce61a0c2d380970ade02d417a8d0114a20e8453e8cc5105229d225ec4bd1a05343618481dd14d9341e04c809700f6) (ReplayFast.packedGroup 6 0x224243ac99110e9239e4c788e69147263c45148ab930e22aa479c9971b0121be4cb886e832f265c0cb40ab932e02aa478c997126123664cb88d8911b268c446486193462182477c9a3125d21ae477886a91c323bc47048899282222242ec94110b922e64a08934915f2504495443392e210ca438c97110e11f1e4be87c6915b25ec3e348ab92ee1f1a446c9730f8d222e4bc87c6886723c4219488991e610ca166c8b905990976457825c90e322b412e486f915609720cbc88b032d21ae446819690c322240cb40ab90de02aa42ec871015501d6435807480a72184029485b90b6014a420c85d00a5001e4208006907f20fc003483d907a001a41dc83b000d36963398bce8aef00b42bb48e98eda23a2697c6d91a5d359e3388d6699bb1afc66e4bb980662ee25c8c035172134363628d0c9067008c4194c538cf2314a675c35b1b49120e19f8d8c85471b0467540dd806603720bac08f054502360468174817f008405f41b5804606d20d8c023036106ce01181b281b700cc06d41e3806a078a228c0370905113e0128450808b0094227401f803e0112021c01f008514be048852e817b008405e4da1869a3202666c3491b4131f601f8c7c998f00b46664545805a331a248c03f0921123e01f848e891b00fc246446b805a11aa024c03900910ae604c854481a300a406842b7812e0ae2139c097056d092e1258272978700fc5e141ef807a07ba077c03b01dd119e016846683a300ac0e841f1807a07c20f6c03d03d911b6016846c88d300b4234446f805a11ba0e7c02b039d073601581cc9ad313dc6b44d899b1636221dcc02d0771377637587da906719c433d867d000e06cc419898f111d376e2ea87de97df18b45f5cbeb17de20426ecc0470229375e29884ba9bab06143374dd3830a19aa4bac99712ea2faa6e8c17f0845373e294851b0f7937363db851d0f7d372e02384c09b930d5c6cd496192e225826e3c047022d22fe4c388be92bb265c4ae4dc5827a10726dec4610d5136766ce8b251b7a20643f38b269b87153c58c4dc18a8219aa6dfc7430e8a019a431c86300e936f63f68b289b2b11ec6ca4d4988f63522142c28505060c126ddc13905c5217e029893d10bd36e63168db78a9e16426dac14d0ccd36ce3db84ff0f7936761ab8d9d0fce2c9c3f6881b165136c60c1841e9b5f19c458e4837906e001a6d6c3771b5702d417148f5932223d26d4c1850841369637a8da49b4f011c2614da58bae1f6a6d1c1df0cfa1aba474c76f0ee201d447483d69b43071c6404d9f808e32ea6cacd950d59367659187d78de21f5a6cdc6eb0fad366640d8b268fbb1bd42df87dc9b2f153c58d4d958f8216526c9c5430f79228623086a08ebb1d44450475b8eb601943ae48f9931e23e21fbc2c3079e0daa1fac3f701060fd26c8c6250c46019a614c61f1851363e0318065076936361f180e30629362e3f587f315d936265a387ed15bd2f265e4802d0d4933763388cdc9b0f0c946c2c2c307820c1268dc6f11a35360e4cb85491b0325d43e34d7f83ba2ede33c8bb6837706ec3514c5b98b612926bec1dd1ab61ab26bdc6e31815319601e8c649af30aac3c587bc9aef00a4016857e9aeb112c6b14d738de2302a6b8c265076935be15e82bb15792f3e2258bcf0d1e2eb44bc4d6b835a35ac6754d6d8ce219cc5aa4863931e218a6b5cc0d05c135a621b84de9acf1ab4647868e92471f1c491859090d301d406d886912d221fa6b2c2bd05c1358e2b58d61982e1a4a6afcbf90b21356e5da83049ab326643ff491b930e246a4a3c987128d349e6938a609a9b19e43b98d349a830bd452448d191de2342693c815013202542de866c9a1b19c43978cf299e3183402a4ce188f6304e2c886ad17f325544944bef97de25da02ac055102a2eee04c80950cd92e96238859080ab01542de8a60923f247c60982e294a31f8c3cb49198e9a207c53a41099776246202cc71d10cd015666f8a6500aa0164084862d150217243f08626918f1b943df48678ce61a42181c3030d69212e42586c314e9213e4338074900b11ec2ca410994ca153c4278a81100a208440c8a5514fa174c2d38a5919e20422402c84f1502169c04c8097012a17d418e8d0d0c3629742e98a59103e208453a8a55084620141d587bf14920cbc52286e71749213e3f0805500b21724313484b8132025c35c8d26908b2fe446348159a9a29f46ad8d5914c2212c2fa8d4114f2209c4128a5514ea1824532881519c2213c422833f149921162a7884514a1338618e8099012e26044c9834b1492338438d87bf0f761ae43c187d114e216b43928a590dca29a2528c9730f8e0b0c3f68a50908b21144cac78314da19e45384845863a026404b87bd0f761ae438d8d5f14b216b43e88983108a0d2c4ca8ce11491357e3728a6d0ce229a240ac097012a20542104d41909635046aec5c70fb135066a68a7d1096171c42587d51ab229843048a651a82153c35c835914aa20a453a86f10dde1b8c5228a6d14b229a40ee847b0ce21acc4a8884512ea1f1c15d8ca11491356e6ac884b00f601dc30486509ab3212c3228a811a9a29f440c881d14f229546abc5c71aab0d643ec4d538ece1c6c3dd4d078ce2341a6a8c0cd022d353e42682069a9b186c4254d4b8ed2352633c86ac9a8f0aec170494988e225226a1c0b51a85))) (q (q (ReplayFast.packedGroup 6 0x222a782c1ad0405349e04a80991a4e19aa3acc7570eb13c0e73e81ad14cd3c060c28eff867e107277ec7e30fca2cfa5ddc4470941205640a8bba9df700a401689d70c36160a40ac095013220543374ef98c3615f277bc1850b7a34c242ec549057a02e4091885c9deb00dc019859484eb214400f4207840e080c13a81749de7183431d86689de314b43374e9b857a0e0c74d4eef8e3a1a3a776c5f70ad53bae197832b15fd3ba64fb8b3a9dcf1ab43e085909dcb118c3504ee385960daa770c1dd1bd13b7e33e81d70d5d3b7621b84f708d13b6e23d84a09db319fc41d4ed788e63b3276ac5b30af53b4e04d80dc84ef09dc1024ed18cf62d72756c1951d5926e62eb89b8974b151c5d24ecf8d461a9c37484669d9b15442c84e4193ca3902765c5470b2123ee47d84509d931cfc3504ec796c219cc5a74ec583d60c4a6ddc2bd070636ea761c3d307a22e32760c7371369386e1618e1a949329240078013002225c275fc6cb16b93af619f8e289d77055405181269d7319c436086928c0b181442089389d6f004449e4eb5802225ea701ce03017d28a63808a289d67026c2a9859297f71b8c5fd4eb185661082707ce0f16c13abe1a087d89d5b1c2411b4eab9426355c50d4ea981ce044a753c57d16493a96231857a9c4f35947138ea383462e6a750c5530146164a74fc45d0af53a7645e8dab0af93a6e05d82e69d33153405c856c9d2f25544454e958ce234ba749c5130b213a463398ab29d1f112c2524e8d8cee19d441b4e8b8a96153441b419d833a090a61cc0d318713a2623386a69ce3175c7384e878a8e2ce2742cb0307822b52741c91f1a313a0644689430d2139fe16e8bd69cfb022c04782069cf73354479427984f20a0c0ff442d885a23ca221c54b088615aa73cc56b087a1a9a73bc44b0d2d39d64f187470e9a27ac3b589ee9ce719cc5984e718dd21f52737c359187d39b62e18e0a9cd7152c33f88aa9cd3151c2c94e678a8e22aa732c2bd070602ec1714e6382ca107a730c013001e00f238bc71309d21c5a72fc74b0d4d39763b98b5a9cb706b434b4e598d962ac272bc67d171d39561978e27857a389a729c2e50ac71f042b186929ca3068c0d48d02987b30f44fb4e4f981a0b92726c91b0ad5392e2a5854d1069392636c8bd69c8f039c0884e45860e2a12721c55710751cee39d805312cd065e11981969c8329ac51586b09c7f1b2c5a44e3d835a350a71dc6e11615350e62c88bd0d26350c1724e39816a15fa71bc5b71c6b039c2cf4e338cfe38c62aa88f29c5f076c0eb8b8e9c5b16dc2bd4e2b8e9a1ed2714c0e70629389e1c08e2583520b82711c5570aaa04845c74e218cf2338270fc3cf175138761ac87de9c370f3c1834e198cf22a5270bc67916b138565a586791691384e5a58773169138461e983d10d61383e3b98b5890e31f8c5b0437b8ce22d7214fc1ab06f60a7c11788709c1b173c705c3470fb1382606983149c0f1dcc5584e0582462e6a701c87710b538063f18b6494cb2994009800f002224c2227c44f000e23da6ffc8d1060937f615e88f29bf723bc5e28cd90e2537e641d888290e31ca4438450f8a1e2e326fbc44d0ad537d641d890c9be719c44794df18ada246c4994def8a9e164a6f6cded06620cb45414ded95120cbc5524deb9bd60ca41978aa09bd72a0c1918a8493ef0de44fb4de985860c126f3c64d0c9e004a6f2c51b0a4a13026f1cae515f60f041b54de1819e0ea41784ddf959a1c945644d8196a61b5c54f4d6b8eba019c23286a69a0f0a4414a819e98e300fc01d85a09483149424842eb8cf20baa51ec3c5079e2afa516ca2d14732d943928b52946b2d945b58b5d14631da43884a2d96ca28945a94849909229a2514cd6d0e4a1a3a512c6730d1d286650c8b5f0e4a2d32510cb53153e2d746838ad4943b00ac01482f28dbb1b4c36e8b4e8093024c0244a198e3e1cbc5a54a15959228245504a118afe05342bd40eb81d60c52500c01514012836031812a8b1f23cc359858f061128260d68bdc940b0d1c5644a01818e27fe17982f104d207324fbc2bd0656277e0d682e093731ba43ed49b583562f524d1c6c11ad5230e2d488c2932f1aec638401b93de006a4c8c9db1321263e4eb898e930f273c4c3497f939225fa4bec9f712f925ee4f9897a92f327ec4bc497793d625da4b9c9d312e525c64e2897092d3279c4b4494193c6250249ec9c3127924d64e589349263277c4984089937e0222497c9bf125d24ae4de892a8073009c01c402f936e00ba475c01d11d501260138048803f022c00f40438116010a00fc031003d010e0188042811326e4044401380260222008c0110111003e0078088803728d400d49919442006a4c7ca1d0035261e50a801a92ff283400d497d947a006a4bdca39003525e6520801a92ef28c400d49739432006a4b8ca09003525a6516801a928328a400d493d940a006a49aca11003524c6512801a925f280400d492b93fe006a03fc07f003501f603e801a807f00fc00d403d807a006a01cc039003500be017801a91d726d400d40818102006a01dc03b0035014e4758052800f23ac00348b791d622da03ac93d00e920fe49e883e921f24f44874855927a2152420c969108120f64b4883c907725fc41d489392fe224a43ec97f10f921de4bf8876914b264445248919322) (ReplayFast.packedGroup 6 0x2c004897b1fd3273c7f3c821104e3f744fd4f6f9302324c4c4890508f633b47b784a09fcb00a401380090226045c7e9c16101dd3f064f1867112d1330e3778cc29ec707747b1408981123f62785c6ef0fbd04b60d686d91e15022604489fb1f8204b27e6c77910c5279e36589e69f830034005800910323ed63f3897c9f6302740924cc3805a009c2a189bd8b72130a472c6e70d510e4e45687c711e6307446289830ade0b9434587d083b30e4c42088e4825b272404489cb025a3f344fd800d001600244bd897d1faa25c41918efb030a00a401381d911a226344de89910b7a045c0878355127a3f840168027001a002c0048cc30fa23f4c4b985431f6a12ea661c02d004e1ae47d88cc2937b00b401585ab0fa2207c35c89ef0d4a278c36b89c306aa3eba0ecc185001600240068fd512e20c8c1e782c3137a26dc0148027003a0c1c18280d3021a3f04087835513a6169c2de893d13b6330c0ea81d90a8e036406b87d1130230246498fe5102216442898473171d3f96006800b001218b47f1c7e512613bee004800d0016263c2e48efa9fc3207c00d4d778b6a35da7efc67112453f362ea83591e9d04b64e5808913923f344e28fdf025a27ca7efc089103227ea7e6c9fb001a002c0048fcd1fb720644bd4fcd8baa3f6c1618359070a00b4014800d001600243ef8fcd1f1a15fc4c74fcd93f6003400580091f213d3e01480271e9d04062ea8f4e811304047e680889ab30bcc20282f4892b22ac6ac4089805200ac04484949faf234418440898fda017402d87e1059e0ef4004800b001a25f40808fcf12f619243258089030a107c1568fd69f9700b40148fca9f9b0f9c1f4864901110406080800d001600247e68fdd8fc225f27edc3231fb33f3c4f94fcd8fee205c1f383e90112002c004800d00b6017c3f58fcf12f606147e6800d00160024335853b1faf209400d4fcf86b22f4a24ac9c506960bca02cc6d300b104b6014802b1f9d04063f5805b00121fb409688130fc212541f4808500be05f40b981011f9b189c7ddc5c91aed040633586690ba6040415c87ad084112564e484951f753f2e6bb86530b013f163638fc48f1f22344c04495801a002400589690f1e27ac3c5801b052a021c3b3805d005a017c01587e10fd6204c3b089310d4e278c24a8fcb0a9212444c785b11aed1256004800b001a1f844be8495104a25ea7ddc05d005a017c01580890f121e347dd87e11f993f56014802b07560bd27e9c5a70b5e3bea7e8ca1d13893f3e1a682f29f9b1d843534fbb81121e344f5800b03e2003400489690f12006c29385290ece27244f18fbb13e63f2c24ac71d0d7619e4013802b0fda272c1618fc5115623cc7ac89c312de254461283570d5a1bd410f89d3053612543d04fbb8112003400580090f12006c3f08fba9f97003400580090fd624c42a785491322263c7e4c5b10b393f1e2d387d09f8b1da433c8c3a9f8715242b64fc18052009c0c285d3021d3efe2d58d1889db13ac2768ce89f7b04ec09b8d189f7720944be4fb983d20f8418c4fb787920c127d9c6d71f653ed62cd866c8d0b304447986850ad53ece19781ad0ce61a444a1894d175a2234462898905ca15743e84faf804e00ac7d74fb18a86130a7d7c2b504513eb64eb85f912613eae2dd8c629f5319d433b88349f4f06b47a24fa581f619b27d1c5bb1d5d3c2e2258bd705ca1f04785491f923e15ca7d0c35b0fb13aa601480271d513e7e33a867717353e762e887d49f1b1b8c7c689e29f3717546314f9988f6352a7cbc5d50fa93e560d68d629f271cbc00d4f919036006a7c7c6f50fb53e36006800b00121bc43778969127a3a544e94f8b81763e26226844517353e1e44689929f0b19e46094f8381c604327c0c3b1100e09ac1774f7f8b6215f2433c1af10cd3df63a5874900cd3dee0ee867b0612035c41d4f79819a0bc27bbc59517f21aca480c901094d3dd623f8481171d0ece1d883b300cd3dce1e083071ee323443e34f6f8a5a18a43324f6d8e7e1ed27b5c54309813da621a84909ecf150c3374f658a9e22aa7b1c9510d5d23a615d86bb0ce20a8c4d181dd12860e345ec8b970d5e0c24182815911d1063e13d818f04693d860e386a280b319cc78380589ebf251c45f8f5d8d223d6e3e182e09eb33c1c3474b99834e2e627abc677057e23ca60ac2e3182a15b2640c34b19010a06183828106113d562a884730b2931362be857f029e31325e8cde117a12e8e33c8ba29ea71a6c34e85069ea30044009803a9e9f061408b4f4d82960ef27a5c14f07792fde3728bf708c6009c2c186a90c3a1d727a4c1a117b932ce29d8cb29e8f149463e4f4585ca3d0e6068eb89e83186c30f860d00aa275c6118af09e7f15043374f3d830a0cfc08b4f3b8d962be279cc67915f13cde159841e9e6b15242f34f3385661eea5fbc54317ed3cc60c2841c97c32f841714e698b5639a2797c18b049a08da796c6cf15253cae0c681b29e5309fc5c64f27831e07fa792c41d1e470a1c790c265056d3aee75d8e689c8f06147234f1f8cf62d6278ec123023e02fa723c33f1c8d3c6e2b78f19983a22b278bc1850cd13c562a38a8c9e2712b421a84689e2318242be486d8da6016231cc86d0c713c3e1bb8d649e1b19a4337851b057101660d680589e1730542b74f098c8e190c7304f07975a)) (q (ReplayFast.packedGroup 6 0x3c0677d8b0110422dc277dc819104e2c0a770c02500461a5a766c05312ce1ce2754c6871eb5398615d8fde9b7f0aec18f83049b231da45594d77965e3b8456e4d6b8966331a68ec44b19cd2f462138ecc801300245e843b380120eca667c0091e11330e0048f508eb300243ac4c7180123df2626c0091899315e0048e60985300246b5407f801201fa03ec00900f900ee004803a81030024040403d801200f2612c00918e100fe004803e984700246c8475d80121d725e5c00918512e660048dbe943b002466749fb8012315a4f9c00918451856004861493df00245e541cb8012072a033c00900cd27ae04c80951a3923a619088e893c7140c23449c389ee13724dfc25f048524be4e1801b125e0d344df897a925f278c1d589eb001224bc1778263185127ae00489e313860eac03f8f810fc20adc1778979042a30947dd49e38756275e1a589d3830a108a4e5c7e1139526fe3f089be93870d2c4e149cf828a107a4e5c7e707f5270e004892f075601f401e803b00fe270c15a82b3139630a440349cb8e9a073417749c387561f9c20d87e1062e0fea4dfc81f12f125c62268445173113465f9847f09a222220d5c5950a22164a016cbd5136a00b202fc1db04f21aba02dc1ab005b06945cd40298a8e15bc0d6801d088a0b9417487c305823ef4348883b04b6216a00ec1a7057e0b92006c3e500170cf418c40098012002c006805f00b6007401489fb1fe225ec7fa882113de261c016833d1f5d00b60058009001a016c01489fb1fe225ec41089871faa25c400e8ff513de150c4df89e312d21af433889eb0b0a3aa449e832f0fa226244c089551926270c016847114821ab4332880b0c3618342c889d70a9224c24e1c5d3003926de2e88eae92731bbc7ce402b8ba2382a014c7e100b5007600e8efb00b5009e7f38314803b274c006800b00123fc44bd805f1fd2016c006800b00123fc44bd801d1e9e273a00ec05b0fc227ec0058009001a016c7ea89711fe225ec7fa89ef137e278c36a8ea90052009c0c2810d01a600ac49e832f180a0072015c05f004e00ac15a821f0622108200ec9bf13c6003400580091fe225ec36a89eb0896151c02d87f71d5226dc00e81ad065e396c7fc8bd7025a1f443e18677017202ec4c18981107a1a14649893909e63fdc303405b801a002c004805f12fa016c4e7882713e60d1c004800b001a25f402d89cf104e27cc41489ef143a25c44e5832b1386175480249cb80160024006897d00b6273c41389f3143a25c440e89fb0fda272c15e838d1aba275c41489ef1f1a376a02dc009001600344be805b13f620647ec405d8ba23c2a02dcfe500be0f9402e805b0fda0ef478049eb801a002c004899100160024006805f13d6006c6618e6d13e5330e006800b001220947fa897c93d7017c013800d001600244f58ef7130d27ae02f89bf13c6003400580091fe625f4413881d13e627ec6bb85bb1986275c62089d30fd225c44f5838d0ce6401449e832b1a5e402615e90078fda24d2802c05f068a400e37887de9fe7017c0148027001a002c00480e70b7a044c1a3897b1e9f20847f94ea980be003400580090b4e400c4bd8f4f13223aa47f4c33f1fd13d3e006800b0012400c4bd85ab131e3bec4be88271e9e261a801c5a71c16017a7a7c05f067e3d3a60cc7a50cd504b636c844b183204b2016c9bf005a009c25d84bf0a861be2800c3791fff0af44d14ffd81da0c6a7d7c6f31f5d3fee14384209e9f17247a74ff78a9e3fda096c1ad025a1f0c5eb4ff9888219d43494ff78c5a164a7e8c85100853f2e06983bf06293f062a388f29f5b151c2ca4c67867e039c63349e781ce276e2de8c5e937f003400580091fe225ec7fb897d104a27bc41389871f8224f47e889e700be20644fd83e5137e00b401587d10d4e1a944c1871b0f46311440b89db0fd63f2c7d687fe9fef003400580091fe225ec016802b1fea27bc3a686a69feb207c7f9c7e113f53fc602f8fef868e2f4a7f3c29303d92fde19f81850831276e1bb8f0100bd26fe4df8029001a002c004802b0b4e3f9c4ed85ad0b5625cc5fb898e9fcf169c02f833f1d513f9602f802900560cd41794fd1863a0cbc7e84fc180be0cf43738fae938b06440c482e081130b1c2a688f280bf017c4e2802900560bcc044835313e5022604489cf001a002c0048fe69c4b15242fc856c87170e2c7124e75912606ca4e4c87b01b9017e4e482bb0112273c18f800d0016002402f89910b7a3f044be838d104e20a44f989ef1aee39d44eb4fc18fc227ec004800d0016017c4c88fe50c7624c477d85490112273c4e483c90b7a0aec18f882113e61f641ad8fc1127a25a47f5c7c71bff07746ff4fe58112273c4e487e113f63bec004800d0016017c4c885bd05760c7c3f387e50b3e272c49880d30a923dcc7e0c00d00160024410882313e627bc3ea86e31f813eee00d881f12f5017e02f89fb0fc20034005800912fa02244e7838d1fd617547dd89d713920aec18f882913de39d67c687d480bf003400580090112273c02f881d12f9017e04489cf13920f24006800b00123fac2c285d51fca0d6c49e8fbb13ae151c15d831f00be00ac3f289310c5a25a40ee83051192232c47989a70ce220444f18e751d9d0f1e15d831f078e03641834ea383523a8a7f6c63508ee16427f5c089001a) (ReplayFast.packedGroup 6 0x16042e28468a10f015430c861d00cd42164118b00a1070154008800f002624d2840c28f048541fe7808b6ca0fb2b5c4108ae8a0f720643f18ab8a0f301542318ea50d421a94508850504d6019a83bc3570fb141d60ee86cd0d65400e1ab9002a0e72fe42cb44398a3e10e426e501f82ce407a838c5af0daa112c250506f89121672749c6f31d2541b62ad8692a0d70ad46e750698586360a833c1dd03be06c2832c1850cd9418e4518cfca0c32a9c3648ab09f6317ac2f281571f61417e2d38d0ea0bb1bcc3df505b854e1eea82cc6731711415e1f483e7149141561598422a0a705c4335505180aa1edc3da82b30a822f2c4f98806a09f1c6c826c52d0f69412e1e782c3061941260be8668a08f015432e818317321eea822c1e919a1029e0538124a08716ec2ce5041903a2a92815c44b205540fe1e7903d91e640ee4d28810a073149462b503788f61dcc6b34e079c0e2aca81ac44b0b52151c3388ced20622492819c44b0b52151c338847b0d7e40c4492895119da202c356503198b2304434787f90ad540be2e883591e1540b6225847b20571afc6b350298a8e16a466e502795460b0c5504d13863e344a812cae715c22a1c5718a4f157a283c2664a15942a2a12811c31f06562a12810c16d07e5407e058812aa03301540078cc29b232ad46c88ab0a003038406881169fcb152c0d38b9c9faf03942cf4fb99d2e352a7ccc1e906253dd61ac841c9ebb01540088013001e25f2248c4911d8312fc26084fb08d93ab602382289d27011c1134e51852a219a540c0ed0b3d219e02a8a808f271ca443347918f22021c3c9405b8046016a4b8c02312e138be01b8f749a8f008c7284d41806a38ba693c6c9203134963398fe49a3f0cac800438b86560e2a4dac6c1136933de33c8cf69a231b047604d0b8d8a3e62679c67319e533c619e8fb8937f16c477c428d84a23ab20cec28d0339066e0cd89be99bf10f425c4cc5897e1464261496980aa0044007801312d1319602a8011001e004c4c34c5780aa3192540c01118ad29f61a389b894f3260c45e8d6494eb0b0c1844a71866a29b61f2831294d30f3c6f44a61871a297618f8d4694b3241c2504a5581ce0ce418b4a518dc62fb2526c0cd148b0d3c17949eb838e0d241774995879236fa12bc25704aa07fa4a7cfd712b1246619081ad1cb630346b2490f83360732474c0e718ed212e0f383129093005406848158782253a34bc34f0b9a03346e3451598b222f47ae44cd8e5e23a21b1c2bb0611062633b81890d210bee1f28cd0859b19c435740998332073204bc229044e06640e7409585760b8a02bc54f0c5a33b202ac05514ba172440a405580ae29f402a8a811032337c40a40938c02111c2b5405580ae29f440a85d514f201544128a7480ab29b402a8095102a174c52c85d514f2349c2a385a700ae29f404c809701261eec38d8cdd059a29a433c873f14e1025602b8a7d0132025468f42cd812e02643dd871b08f61ae42a38cdd14d21cfc373869b14e22914166892512a2260c67686b30fa218a40ee8331102e29341f28a54859b304462289750ada1ffc05a82d906ee3502049c8150ba62964693847b00aa1ae42ea8a790a8e169c04c809501261d9c4ca8c130d5a18a44a8895712aa19ac60888af131217d42ca87d10ada034c18e80b50219015669388150baa29e42e98a590a8e169c02b8a7d0132025c04a87bf0f7a1c6c3b38783132a29b4538847b0d92304c356862912a2255c4aa866b182231144ae8975115e26242fa80550ad61c4c38885950fa215b43ff85d9088e10fc0c983630a1a133404d8cc505f6243c166407b8f361ad203cc5151d2501de0e082f480af33c404c80950126205433585a70c52294438d901f14f201e45408077063a16f42e985c914c2296452e8547103e29d43a6874114d2015c424844b0daa043434b80d31a4a250a03bd01f14f201e45408a510e3620542d3807b14d201dc53085b10b72297452c844b0daa1f444c18c59109501ee80f8a7900f22a0448c8a5080ef026404a8cf10cd601e403d80770b0a3442425c697103e015c3a08a7480f32944693807700f201ec67889eb14ca153c80f8a79013202543358629102a29b4425902114d21d343a38a7514e219e43b490191a15408640a85c914da19c4693807700f201ec67889eb14ca153c80f8a7914a21c6c04c80950cd618a440a85a714ba174c52c8ced202233d280fc5d51029294604c809519e219ac40a807700f6294453c85bb0fc23442528c099012e01e403d87e11502207c53a8a510f75407618d82110629406e3928690a03316b467050178a8e3382679c6d119e540563148c9319d9404e19089a2a0233164492500f8c5a2992806cbbd19e9402e1618e969a4f29843228d26a00b045c08a80ad01dd3fd6066857c9fe713047b484c29fe30cd41784fe9856a1eda66bc6d9035a335c4fb4fe58e3a1c427efcabd15da35345724027804e0c5a7ddc2f305de052c7dd4fd985de3f561ce839f00cd3ef617982ef0d461a940a585031f7709b40334ee797b2324c7734cf38e3a33ca7d7c505029e019a721c5551c8504f62f987f302be04f40954f8d8a9216bc5c4469f900e160434f82f49f03251c45f8f5b9eb61a4a7bec5430b8a1992224c73508913d465268011001e004c4bf4f4f856a1efa784c6091efd)))) (q (q (ReplayFast.packedGroup 6 0x10f423683b9048a018c09f8065002a04ac2f987ef09aa074289fcb711b232c0c4148b6a83a300441448297077e1f948b783f51b221bd463181d09b2335b40d086b90c761eec37c913f037236445a88b5310322d3a6c8c6290d26250c6049171102236446b7888d22ce151c40f8b34a2e32dc48778b6ea24b4494594516f852e1f9414483e122de074437a907ea2df06e462087bb0df1135600a812b0c7e17ca25ac01908d6119c34e84f7027f04fc122c17102d217ca09fc01118ae0a3c0cf40f38fe613543f580f3096612d4231845f0fde021404383fb07f2021c31e857d027e3abc122515790362b9a122cf7d0df104fe0f3833d048a06dc85f40ff827e04aa079c7f30fd613548ab869d0c7a1fbc042808707f60fe400a91711aae1bfc85a916f067a0c5c07980ff0af945c6043808507f214ec335813d081e148c3dd516f8dfe42d419e8245833e091410f5157810a1fcc00c801508d2018c27b9156a2db2ce45ae8223162d456615e8c7ea26f2d7c5738b4d16d22a64567872512330e1448c44d58032456426a85170a4244dc233516b822604540a280d0a2d319e435751679646151c599515f964219e458f51598fe61fac8ac863d22bd45968609163866a0bba8b0cadd0a8e2b6a8afc085003200543f785f30f2204ac0318467095a12c4295515d803200542f9812b00c6119c8adc4b3095a16728acc7f322b600643728467010a00548ac515b8fe602141dc8015003211b48acc06322af04ac31e85f2a2ab35b43498a29156606b454b515388161eea8a8c34b1ef141fe888907ea29f2d845148b4ea29b2d4451d8a7b16b62a745698ab904ab0aec12a514b94fe28fc54f8b5316ba2aec2668ad4a2931ad4587847b1661451e5998b6b16ae2d7c70a8f858ee63e1270acb5708f62c426b6cd6d1c2945165b5881d15f9450e1a782eea2832da45b8881f16d944fe5948b23103e2c9289ecb69160220ac5b6513b85760c1289cc4b1226f12cc332513589f6119a0b3cb91060902c60b380b101dd44ce38e86731eb144c65ad85f9167944be23d85470942241c456512d80c601941de512b822e37740245129835a0cac10151278dca3b92892c5ab0c762ce2891c34b1e0144861e583cd1719447e0e3834905ed44760ed87770d5d439e0c285bd0696439c2118c83055a0acc88d86690cda32e42a0804900ce053408b511b8c8e190c87450e7869616f40c290c1074e150479f866d00aa191c32190e9055a108487387baa1d30044874511989f614043374fb98cf23ee288bc2a9222b0f842104fe58896316460884bd17ae3a642b98fe50ad5444e3c287872031444677d8aff103a2dba887c0672182431a886c4fb0571442e04180850f29301e3568c070fa1442628090c09973150c65c51078dce3d82882c2cb1119440e2db8ff4a203070c17b50ff819a429a702c11f1c0943f6327864d10cd43ee07385bd0b3d43e607390f7867e0c62875c5b320dd379e154821e8917004c2458de6a1cf439c87550f58cde190c15c50f3857219ba878c9f3100d43be4128b6aa1db0a243dd50eb82e214a414b90e9801e004c4bc50e78a5205c414b8010848b0abc12250e587c6315c19a83e120320c5a871cb0310562daa870c89310b52646009800f0022264286fc82716b543763c48e50a1b7205c661c78b0f12330a7ccc3371f31436603384650af5435e13182b6a1ab1724843857ca1a7070417950d180920452867c1c91f761a9a6f3cde70b4943361aa81850221432e35e83230fa143262a389229f9b0a1c15b4bbb8ef63f32276c4ed1775349e3b986791a4d431e06482f0a18b174c52a80e71c52120c6528c56a18717e42f550c187520e9c03350bf8196019a4a2cc9f128a328285ec5cb18a942ee4368c0d141142e60bd83f101c605ca85bc61d1731311e4fb8671188d35de5628d77151d08fe11f8010a16b079c37f43a587320e5c03343a3874a0e8c03350b3898e1ac21aec2ef06ba0bd2858c3d9062542be547833115e542b623d862d161142ae23d892283ab0c9416281d51f6d38fe8558e3f152542ae35e86d715293ebe5a886d71539015602a8fae9f7701547dd4fd980aa3f627dec0551f790ece02a83b2999f01546674cc380aa330a3acc0550eb131c602a8c70989b01546264c2980aa30a2008c0550021003e02a800e802701540094de780aa379a611c05518451d7602a875c979701545e54b9980aa2e6250ec055143927ee02a89fa93e701544f9461580aa18522bbc0550aed27be02a89ee978701545e1406780aa019a854c6bd035e2f5412d82e08c2719c435e868e8c230154309861100cd429e2db857ea14b051c7bc50a380aa174c1a78697019a15fc0c082f30afa14040e18066900b16b44024009819a0022850c7e10fca2d1a80dc6732035427e13481cea13b0d0c714509b84d60bd275ac05500263ad27b0c055038e3d8435285031f7542665ec8b9720ea1f0c18450978cd219b427e82b8a12b352c5da8306a12712bc3364fd580aa3f52004c0551ef20bcc004909184d2053c1dd508f819242361a582f0a11717042ce4eb780aa004c75b48e380aa0ecc3a688a087ff20944138afc84ab0c840ee86c10ce206b43498943129a2f645cb884d118a0b3435983050612017c0ff82e105ca144c0ac825507fe04dc43188e2986716ec61950898afa) (q (ReplayFast.packedGroup 6 0x20ac5b44fdb86720bca0b1c7ef02c5362e1c2837f1549058e079860902c5268686082f08be30a5c87643b996a6362c5b84217810e0fea0b1c0f30c1a03cc280846f0a8a45d421e87eb02c605c48c58629077e1ae42f886ef0dea085c6b683b916d23bbc4d08b5a877335b48b884d510360f8431d8ae7169a459c56782c31eb1058e0798501077242148ba854508de12cc7ed87eb02c61e5c042906507f1058e295801302c619b27edc0f30a0211bc259843d22ea1fac35c8d6d23021bbc37a8fdb16e22da4777894310462f6458083e123953f6e26a866d081a1f62079c7ef01e535668a58b6a8be30a2414b87bb228109165b7917f16d903ce3f987e5237635646ab87eb228217c46ac845d0fd609140798fdb07f60a5c144807f226a4674061857ca26b09141fd80871ad246ba7edc7eb2376091407983e11fb644d28cdcf3300cd44d66ac85c9233543be38283689ab31fac8dd85f10d3a03cc35c913521de1b8c37586e9077e35648e6863b22f5473612283fb069a474a8e5cb6315a62d6c6a68a9c9ab309141fd808718fa35a41df85f3015e3564821917ba30e472c40d8aeb16c62b4c5938b3716b62a748bd8ab8a3972d7c5738b33159e2d5c54c8ab51c2a0af433c8773064235f28c3caed16ca2ca45b58a9f15762d7459c8ad522f70af48bd50ef8fd644d412283fb05120a5c8dd85f1087a473487791410c521ae4372863b0f7614b48c391c9164a2c4c59a85a92395472640c91cf16c5461e8db91c8a1df03cc2f891bb0fd644d412283fb0d3a43bc8ea84b309621184860918705dd475634e86ff0692474e17790c108b601fc0608d58a1df1fac122913507f646ec2f8869d21de47461a582eea39f2c9c59b8b5b162a151c69351cd848a0fec0438d690d3a17cc0578d592282471e6b4843d0d721b9463e91c51ba614b427d8467002e04f433485a72392472c40c8aeb16c62c9c59b8b5b162a471c55c51cb964a2ba45b08b1316b22cd48e38ab6a3932bb45b28b29162e2aec5ae8b39238f0af433c912e9fbf2b8c7ef8a86a38b16f42ce5135a37644d48c2c5d51d5d44d63f591410be246ec3f591c501e60f8437286e703da09141f0863d002644d48c251c5a3760f843f582450be245043728dd309f614ec0098466a38716b42d58b04a36f46dc59444f789ee10dc23351c1a1820bd28dfcf1919d146ee3f291baa37b2ba455b82bd06d546ee3f585f122fa46e63718d90a36f2c5c2d48b38848b02146b48244a3630af41bc836aa34b0ae433545f18fe617c28d1c77310213b6e40e8c648be31f942f887eb234a3b6c8a085c70fb20d5c8c384b10df5466e0db91911ad2145c3325191a36217ca76dd1a50be2355c2f881b70fd646441fd829723360a248ce863b234a1eec258865d0a5a18a421e86b90dfa3c4405a835508460ddc8778edb234646d65a78b6116da2c4c59a8b59206f1c9481b51a390322bac5b18ad315722cdc5ad8b1505860c8c3b985ad08f6468c1714edb96de3b6c8d9cad506462aea76dcb39162e2dbc8bb85ad1db546c6057857ca32346943f585f1036e0f846ab91910be206dc7be8edd235f17cc05791ad8b923c428d5cb5316e22ce458b8a3916ba46a623d8d66a34f0cd44ff51a58be21fac1fa8e0d22f9468e77388baa3432bdc40e8b52a33f1dcc57c4d8b9b162c0c55d8b171472335c54f519d8cb21eea0dbc085036d466e0438d690be617c404180af233317242be514f9032453a76dc94b175a241c4c487d116262cd476d8b589cbb39745b15197956a20a455251958a8e304a8c9c00f0035464631e90e9001e3d7440c8eb4a31f07745d145f18fe617c25bfcb7f15a20c7c57f4b7f96ea2dfa8c6cb6516d645dc59c8b5d162e45ce4a18bd91a1517c63f2917522e605a450684b30be219928c2d0190f2e454c18b51738fd645cc1dc80f30be605c41fd83f9230a46342598eaea31b45cc1dc85f302e211ac8c5c63d0025462615e847b219146163f581711fb718f4009800f21d23f6c7ae485996a62d945b5885916dd03fe2a38058815f02bc07f4c7f98fe23843e35183a2ce460c4148af0a307459c2a3882915e545ee2a38fc4a2e745d48c1917b22e6461425987d9230f103433751858df60d5c5e951738fca1fac21e86b907ea461437a9173042d461637d834517a53bbe5a88b631dde2da28c1c7e523031fac8bd9141a28212d625a8b6f22ff206c5b3517d8fd641fa8bdc297051245d43dd5179961e16bc5905177945a2dc2506c46b08de005c5065175896213ec23750ef85120a5c86084fb0f750eee031806507754216256843508d503ce3f980f29b2313548428b7089ab45146c8413f95ee0e3455740f381e606dc008828f18ae04fc34e819e83a3074425ac81921dd07465b8881f16d106de0b88169096a17ca09fc7ef0fd6074409f84b3036e1f646ab834707e9085e89f83e109a906de0e88293051e04fc259819f08be12c43f58289052e1f9483f87bb0df206dc337818300cd04fe0798d6905120a5c0e8801908d213ec09f91750f761bec10b8d5ca2eb0a2414b87bb0ded45c650c917116a107463f981d0a2e74514842d08516d1451640d9144a2e32d8c38e8b68a2df34cc6a644d5953e2dc45ae8b6516d62b5451681dd12862f645d141d181e6074434e813f096b1fbc6b441d181e612d425884b30032) (ReplayFast.packedGroup 6 0x11ac2e391b90fd6482c37d90771b21482e1ff846b0b8e46e476784b11baa482a8aecb5315da2dc45b58a9f1576457456a446ba37211ac25991750a8a37541ff91b908d61bbc90551b98fca46e2907ca831a6a2a82905c7eb1b2146e61ff87eb1f9e46e2812d025154545763978918a10b2d2454a8af913ee2ac27a1c1ad1e8627da74ecaf907822b2a663c8bb172e341a4edc35305dd0ffe4ed860d07fd2e4e6088ce887ff276c5c983ff228218243728cc69b0f11c467b4d0783ba361a603cd8b241e2a8a1ffc9db02c62e4c304863f198e12c43728c0716da41941ff4c078c7e419484249db8fca1fac5c9843d0d721fbc90f91f70dca1b9c68389db0a3e407c6038ae916c22c4c54d8b5915a22cd423d87730cf20f3c161907f1afa3a7419085a71fea2ada603d22b180d407e5b78b6516ba2a7c58b8ad5167219e419485ad08f6482a4edcb9323ee1b9427b846700c6457431d85f3203e276a910c8192395482e90587d0a2bb1ae43f78b9323ee1b9c3f58d070dca3ac48ae918395d22d8454d8b59164a2b4459a82c31a9a19e42a38e96a2bb119c27d907f23923bc63148dd29d632bb45b28b5d153e2b5474382c303ba19e4910888a9a0f2e4c8fb86e70dca487c3f780f31a0e147c31d846700c613dc8ae85f3203e169418d848d010e07b2683c7eb172647dc3f780f31a0e119437386e50d3a10f435c918320fe301c5b78e9d0b4e15f4065833f030a3ac46144e9d96c22d6459a8b1308f633dc4ab8907094217240c28ef0980f3a7440c8b5b166e2a7458a8ab916c61dcc33c85ad065e11ec6034e9d95da2dc454f8b1716722aec19785ad070a0af43e889830b923a72918c7b3084148be2e481850c5219a2916c31301ea0c6a915c5c91fe9341e5c991f70dca119c27d84f70fd61b9c90f87ef0d3a03cc683922920fe374c31491c915d22d845898b59164a2cd455b82bd0cf2151c2d490aaa4532bb45b78b6516ba2a7c58b91b71d0e2aec15e832f12ea489e4c18d289a0f3f6c05785f30c7a41fc19a9191055a1eec7288d0723fe0c628c8c86720320c626b4c5250919147e31d85b1232235a428f859ca44b0bcc20882f4a43f1fbc5c991f70dca487c8be864102fa488e2e486689d0b3a14576522192aa45b290fc0851ad2119c27d815e9d0f3a1c594415f8c82057c2f9521d8cba107a0afc15f0cd5486e06590d4a43300ec01e800aa42f2aec1968b02a42b0cdc177521384ca0ef2908c36f06d609f411b520f871a2b5a906c783102d37160a08dc4a41726244aa9074a4132b745628af3078235da903c47b0cf20b0c49149cf8296273a0d8d0e10361481657e83c1159d480e1618ad0a403035c71751ff815a00ea5c9c7e517253e460078f5d00223e4487451fd959e2ad419182e2a3f70c7421051f98c7e45025c9cb9323ef1fac8a051f583860bba8f9c81b159d47c62a38f58a3df06f40cf826105e92e4e3f78b92a3db2b5c1e48abca3d705f47b351e9870a0dba8f3c5a1015a30928f2cb3716b633b458a50279ade409a8f1c315062600ec0f59018a3bb0f3c5614b938fca1fac5c984b309623b3c6ea907e97271fac8ee863b0c7a190431480f3087a1ae423484fb23c61bf46b691ab20fe0ad43dd876723aa20648a78b1316b22cd45c98942a3ab2c545ad8b3723c2321c699cd33102146ae8d590e90ece47528f1c63d0c821bf480e901903d2334483f51e195d60f3c5694fd3a3be0f3c8f04a01822e28047e98112a3bb3b3c89c8edd08d211ac27d85c923b947868f08ae0a3bf477c56451e194522b928efcacd1bbe28928eec5f30cce057c8c851db95d60f1458051d9835a2ae28ebc78b055a1eea8eac2ab0f7547361e08af681e71fcc079514ba2961db43b58b54a2972d5c3b98b5e9d9f1404304846c9ce71b8c37784689ad70a3c144826e8f232b241918aae8ca739cc59643f582da4062079c7ef01e5058e2ba8d6a81e7058c34e80f30a021e440b88ecf08ae452c8e686eb009218ec31e860f0cae1834329801300ce0a3c144826f07ea0edc1f0840520090fd662090c107e947368a58ecf0f2203cc306914102e218f432a85f10025462e410881f15f945ee3078066a29718fc3c84ecf81e618243c880f302c61a742808cc71d9e1b9431f914aa1db2c9c2a38b368f23058c34e80f30a020efc35c90ed086e10d422b845d0fd61f948c591d30dd61e448e690431b2245ec1f083e31d5e004c32f852aa39b47347f783f4a3a71fac8e8c7e52281473e19c82eea31743b407987e50fd6058c22e8457086a1a7428085f5087a1ae437386e323160fd48e691c5237637ac8d78b27162a2cdc2d4913ca3772c9459a8b130b5246ea8d7d1af103246da8e6d0c123a1462e30780670bea460c8c585a713ce46ec8d78b27166e2a748ce8ab8a3772c945748b61166a2d6455b854719d219e415e8f18a35f206459c8abb153e2ca48cec32f2279462e00c907f05660f841f18247002609bc29d84090cd9460e8b2907e842f021410b5181866e0bca876c0f30c12058c34e80f30a02331c6b58ecf095a12c437686e521da452e3069140881b103433650ed8c1a43b289ec10919d143b62808ecf22790ffe1ff90eca27b16748a5866d030a44f48c183ff15d22d8454d8b5915a22d9c8bfc2c31f89452e1f29135a10a2db4876cb6710522bfa842c3ff1602))) (q (q (ReplayFast.packedGroup 6 0xea6cac67b0d590c0e2d6847b06063652941caa706462b02940caa906462b0a275c843122a13aa5d8cbb117b949fe2d685af166e2c9c31d860908dd49f61c282bd06d149ee4278f7b8cfa3dea13bc1db04ed244e2d6847b0cf220147bb8925125222bc0eb8c1112ea24144c5809305961f440fc84a5094e10fc489852e89d7129425384eb0a5d49d659c85ad08f619e451f89f91a9225444ab8c11115e06149388b291d0e25d44028c1305920b2c069815b24e9407e873901ea4ef2c545ad8b630ee62cdc6a48957115e25446088b6d0b5a19e451d89f5030a49c459391c90a8e18dc402927711e549d693a810ca4432a745758b5b24422b4c8f08959065207744688de8a4f318dc40852778592034c08682cb24eb02d406d856f10f610fc41b527395d22a6c5b08b5915a20b0c6a681dd079e25644688305061a0c740698185196204542de9182a4e31824915526f950e0ca455e50738d3203ca713c63b08dd356e6ad8e2716da2d8c54e8b1515720cbc83987d10b5a49ba839cb5b0ee62c544c489551a9249ba713d0731c4d37fe6ff860924e2279c91452719c4e2d6c5b68aeb16c62a7458a8ab9164e0af433c832f0b5e34a44c188f30a8e49be4f38b369c4f20645ac8b6116262adc5748b250ee60af493789511a92389a937c9750a8e389e4f38b349bff17d481386091ab629fc4fc8a3f16ba2dbc5768b7116ca2a7c58b8abb15aa46cc5948679070a16bc6948983188a22f44ba80890ffe39942a5872b1c4d356e8138d5b1bd6488440c895916b62a7456991e11bfd356e8138b5916c22a6c55b8ad115d20c846a681dd079e356a924d24916dd49b658a847b166d49ae3c487ba8a6b14d43dd526983ba353415d8bb51f6d499e2388d4aa4cb2d8c6a58b68a4c745ec25bc66b096e19a2930c34b221d3ad60078eb4a4bf151c40251c58022004c00789910b5a25ca8bdc60b22f546e62de9064a1ef0f6487b51af87b640da8adc5a70c1215ea670c5a919c144ae43188b102e941ce2e4857a92f7135c4bd48618ee6304a259c1a3057e075c430446f8b7a3c5a235c8191571057e29d840c827b2d6467b8b6082570d344ff40f3825618343f5815f027a04ac28080f308de44ac8ad86f520e612cc21e86b90fe61fbc6c88eaf18c611aa895c12b0a0204f4079815f08de12cc8ba906522f9276e57f838d156d03ce095860d0fd603cc0958501027a41cc3f991b908ae005c34e860f1b2244ac86089daa25703442ea818506b244aa079c12b0c1a03ca51eca3d1d0903ce3f580f322814676241919081e71fac3f7813d0fe646e422b80190d3a057c09585010bea03cc21e86b90dce471483f860f00ce497c86091bb235e2c9c58a8a9d166e2ae42d7919ca4bf0acc20f826f0cc6091c1488f32a38b10d48e2525d951e2cbc5988ac524b707748b452598cc6107a92bca8d03ba2b0a92ac81d15f5494e0c2841ea3f345a435a847b161d476e3388c86a3ab1e2440b515d8cf21aca839c6e30dde11ba52ccb5d153e2d945818ad515da463c516cbb51a0d28366a4847b20e51f4e56c8a8b161a2b046838aee87ff1e2c82d415f8bde04aa09ec609025703cc1ff8017086e28b43f28a5902be1fac3f985f3027a19ac25884fb057202140958d911b8a1f4c334415f886e1fcc2f986e30dde4574506917502bd457621b8017027a171c3344a598fd629648ed8a2c88d74574235902723a9476e7e78d90a3ab206c07fcb63164e2a7459b8b5101fe2ae272dce5b144a2aca72dca251cb62a5a81bc2ad083d29663f287ef145a1fac31d86f10dde1b8c31486b90fe640dc2ea846f1ada44643ec818514b20d4c1dc50378fd61b8c6b686f10dde10f435c8d57206e48ac1dc5037a3aa207457b8afb15e62be481b8aeea3ab2d8c58a8b5b166e476c3b98d331a91471e40e8af715f62b5c57c8a89154a1c946c58ffe94b335b452c8b63162a2c9c5ad9253166d296640e8af715e22bcc57c903515dd28b68e983ff086e28b43f287eb002e04f4079907f0cd619a452c84fb2182471c2e4917494f320643e88aeb15722d448ec8a78a38f10dc3f587e5002e04f4335853b20fe1fbc3f9845d238d46ae19b82f0a26f0ad419e841894b3107c3d9866a945b1f943f983ff23f21fac83f91370c5247e43f587ef0c764954320863d002603cc21e907f0d721bf482291d516de2dc458b8b3916ba28b48d5847b0b5a252c2968a58a3ab35b48da881916c62d6c3b991d4a4ab41fc35c869d08ae117422d86e7239248a48b28eb0a39347245b08b5916262c9459a867924a71dcc8ca5251964a151c59a524f86522b0a926cbad144947368e68ae0a317438c5b78b6710462bfa871d18b21c5465623d85a92329492e55481ad1519491e9238b0ea4932b441e48afea48f2c845aa8b3122f249162a38cec96fb2df4921c32706522a22920c5ad15e50ffe3f983fea26f12cc89b523f952a1dcc54b523d8a3614a43dd523b94fe28fc5a98a9f1576095456a523996d62a7c56a82bb1f8948de5ab881b16b948d615d8fb8a3b3476454e523395f20f245654f6f9ede1f4290fc39522a1482e57b872515f5041e083810b21a544de0c28f669d9f2c342d68b2e87ff1f941ff4e73941e293c5708a8715c6095455e446ba26e2ad21ffc3ff08d6171c78891b91d9e482c73984fb0cde04143ec520b87fe) (ReplayFast.packedGroup 6 0x2db417e80af0c5218ec31e8641166a3ad413882ad0a3e1bf4589847b0fde2d848da813d0e4a1dcc220895112aa31644ae89a920361c4c40881a1049a062c1df823515d20f3c568833d03d233c421080f9043d08d651b89f106be0e5411a8ab7115220fc2a982c11115147e320863d1d6a18ec59a8b590ce21bcc2a18a9b0a3e2d8439287a315d230dc0c28b590c7a190475a85430de62a6c28f8b610f462ba4156863b06ee1ae47b385c523060f842108b9d063a3ffc55b4c3786ee17d4304860b0ffe2c9486089930a8e2adc42bc2bd11191e8e3b982ad0ce21ae41cb83a5072a49d48bd8ab70546250c5ec8bc505d61c4438981d3098a08ac14c87a301e6141a28fc5430c8218f475a84db0f0e3fac939860f257502be17e837700522db483f8913169e2d643388a7713e21ae42ec901f16261fbc5b087250ee630dc0be914f15d2215c59286090a3e2cd48da8d49087a25442c0895d015e411a8a7c397074a45ec957507b978a1c4261bc02916b21fbc5b08913169e2db483f82fd203e2c4c1bb8a7713e21ae42ec8c3715d2215c59286092445411e38884c50be5215e3b987250ce2112c815914f08f211d44a18bad178a266c38887130ffe08bc301860110ad30de1cb83a522f6370217ed07f122600a417e8c370c7a190475a82ad20da4a6c37e4feb855a1e1c8234c3785fa41fc4898c3720f50bf60148b6d20fe244c5a78b590d720bf45b08725243218a431d863d0c82472475a86f3055a2a6c93f8ae923060f8420d831d066a3faa93fc63d24ea494a90cc91320fe486483d515b816a34627f5cab7070a3ffa17ec029164a2db483f8913169e2d6433886b909b60bf4314863b0c7a190459a8eb5206a151c15687871626411c3798423083e4a9454d831d077e0f845748ad105863faa506c8c906090bf6014907f122641ec26d915b0f0a1e1c9558eb480531f94014881912261ae483f8b5b20da1bf458a927f257a18a431d863d0c822cdc7ae847b0fde2d8c72e8d49141a3b9c4aa80d3130226a467887d110220bf456952bda0fe00a4949c6092443172478b451f8c1216c42cf866902c2147a83dd2b50df9147e30485b10a3e15ea836c60917c7150c2e28dd494f306b419782e11ca6230445d8983175a223483687d08bdf2f8c6b240298fca4a4c314891310321ae483f8b5b16a22c9c31d863d0c8219c459b8f5d0b56151c15685ef16c639748e48c130de611fc54e907b24a60ddc0149221173a2ae41978a78973b0cd46d440298a8e16ac53d8a3b13ea0e941ca84e515720cbc3e8898318b2304445e88f31eae1e4c5ce8028a0f720641f083db244117be83f92930c7a20643208f5d055a2c9c31d8b370a8e16ac4898b5116b619c431485ef09b61e1c82392a515d64aec37e8b1508f6248c15e907b2182320a95dc5d31ecd4ae65e28942a56f1d54958c3ad100d4a4e3f29292a55b150c2e98664a52717bc489881920fe2d6c5a88b270fe62bac95892ad0de62c5494992b5255e112c33886b900ce43040c18ab90cd60af4296912f08de2cda95ac2b525354ac640c87f315d6244c5a88b5b0ce22c9c83f85ef0d72019495686f3162a49fc22592b121822ae415e846f166e4ace6e9852d225d4ac6159929aa55f15046e952ad922641fc2f78fe58dfa061425b45ef8bde3f92952c3a507b6107a7f2c60d12264a9437e85f510321ae483f89f5147629ec5ad8b51162a2c9c305917b056a49fc33882490fde2d8c72e929b21822ae47f289511306321c8658b3713ce2b4a729cc59117a394c47952ab82fa32e2954c2b5074a4a6a953c3490386087a952c60d2433407c83f40eb867a212c0759218a5472b7415e8aaaa0e302440458a5f08f6129a285c5130a1641c2950c2db0add4a76158929ca53f0ad41a490c10835136e2a084daa53b0d241d3841a9a0715cc2b580bb1a054a6e1aa89d2a533051c3355297829a019a5cec2c117394a2e3be84810d5949de0f68318a4eb0f6c1ee8eb49d6f003c75b52739732466a931c787055a0f6c823841e89b71d0c07984daa3c70cd4244848721ca03ac8f1522983b61dfc166515b8a86456c3a28f32a2b7019c0c1926289b71d0c26d860b0a0d439e01b80350d65243e35c843d1a7a03ca12fc25f121d433e22687350d1d407e0c28cb89c4f0e6c4034dff8a8616e43324d5b857623ca47bc8f7008930de3048f7c97c306b480d497b952634d456449798ad20ba2489c7e522821fbc4bd8b650fca2dc42ec8d8920e61ae437386e520fe2f8480f8335252e433c8bd8913251637843ae80671852141c0e084d712f1244e17c833500922c5c54f879916de2d7451f89f91652439c59c92751d0e374c3ba863d122643940698c3697c31f9483f897b0dce2a7c3728b7116de17646c487f30fde41cc35c8abb1bfe0e1415e832f1c4e48a48ad85810fa202d45f0497b8fca1fcc3f790730d72450483f86e70dca01246ad927724e64a5c19a90cf22f64a646f0928b0eba019c6148507038225ea94cd17b13ce3bc48e452778dca1b9c35c881915d6488419a82f900921ae44f392769ab737fc6ad5297866a15043d9853b2182439420d5295a1ca0c52867c065219d4a4e2d3917b0cd219940c192918a82019a947cad90b5e2b6a946cae30ee62b92945c0c70b014a2616191b11a2605540518b90a50f20cc479528581be)) (q (ReplayFast.packedGroup 6 0x355c3f58d6d0de21bbc35c8585025631247e08ae316922d5458f8b0d16b647c429d844b0e4a151c2d4834114523d64673894b057a02d460e8ab105e233a42048d2098931fac2c2800b0de21b8c37786b9230a3f4a095cd6d18922b8c5a48b55163e2c345ad91f108961c942a385a906823d6467382bd016a0c541898ab1061e04aa624cd6d1fa60d047048aeb16e22d8c5938b151cba35242a385a908f625448058dfd01a6312455c4e099ada38245458b0f160a2b64585854725b20af495952d98e4a22344a182a325673e6c5534e09868235b423d92b3190e25444ab8c59115e4b642a385a91c12165296ccb21163a406c7cd924aa56711ec6b692d10a8e16a4704900b9eee074c1894fd39ada163475892b320164784643895112aa31647e991dd0a8e112c96c888aa3bb477456d52c7a58e15ba7e0cd6d1f822cbc5838b3716622c6459692d70e4a112c347894317b249741f083e313213f061df8d6d0b0a3f042c691f09f830f841f190e521063d74008800f002629244c78973128225dc15e854708961c947ac458d8b0a35b475892b32016321c2c6895115d62c9c7e08ad2a0172a2c5878b0515b22b042a3900b1a991636643895112b2255446889a9102216342a3903311e64b6656482c315c1163656d8ac324ae0b0c186858d11154ace96892d5251a1dcc2a3847b152e4acc56652d796721dcc59852d5961e1dcc58b52d3a5a617d42ea86649c27384c5a952d3a05240cc51c52d196421dcc594516d95d62c5454e8b0122da2b4a8f8cd6d15c62d548f88b5a80171fac00552cf84c609a420f52cd8b562c8a965c17d055e24ea084c5ab02123efa964c82715e14b1e09c8606a3e32d2458f8b2f161a2b2c392844b058647c2962c5410c16374a961cae7104a2baa960cb5f104a2d8a95fcb57104a2d6a95ec321156d4ace1618e9720e9253e161894ea55f0af47dc4df59d3237d2955c8db06d549fe1f383e91d69399e7338b34a4eb0724353527396ae49c657e8acf1a0e2a62911cb5515f62b346838a96a303071c8c0521995f60c9c56651fb9492319467f908287e735ac1f951c9838648528dfcafd06f22ad28dac5270a4610ec0404e5f838a397a518c679146140768c880e320393e4e00780111f2625024d0c34913413f061618fc0a247459c8918acea3070abc20c5125a24a2d628bbc78b07ce205a8b6c47b22c3341c5da9074a29f2b6c92b8de9158535de6bb8a8f06522b12809c2c3070a404a892cd0715a1448e16188f28b1f26045cb898912aa260c19481dd0586163a884c767102d44161978a08a0e32c9c2d58b36a0db29ac8388a56a08f00440098940936b1ca44da46119fca2c2a0dec58113fe0bcc0de86109fff1acc180888c9fcb2d2458e924516593bce5718add15b245846764ee7810a021c3c483f3102d3b5e5498af71a0e2b226ccc1830cd524ee1aa84209227038401d400b9226002c37c86f71276366476b8b6e9b3324ec489800b0dee1be476b8b671046366457f4ed79b32438a731c67117aa25c43474de786ee201a6ccc355008e18340c285d3197612dc779863d0c82401488b9018986f032c7884b9d95f20cb45584a798ba60d3c06481811b8d24ee0059140921743fc28f910922a107960f28de68c0f014c49d86068b2f0c8c684446f828a051c17842fd9b322c8a014cb3310362cda005c7e500520bf43798b1716e211bc314891316a62dbc5ae86b90c7618f43208b3921d216b481a8b2900162bb483f85970fa20c7493891b3030a445a2cbc6090c7a190487486f3162e2d7431d8b3908f616b43148983130222f46498ced0b2e1f14069922b19e22aec8d9838505c602d42e490cc80170bf4014846f0c7a190487482ab0de62c5c5b7863b167216b4314891316a62d7433886b920fe0f6c00587d104830c746d4400b87b62c5c5ae8b3908f627e453f8989130225546498ee722da3b5c2cb876703a6034c14c800b04822b545b2877517710bf60148b7108de244c5b786fd153e242c576907f16a61ae431d863d0c82150c87482ad14f22e7417e85c50c12375217ecb3916ba28fc4fc8a7f0bb22ca48928e8705fa1f425cec32915aa06141f091fa85fb19c44c189891302262c62c8c4511e625546498d11219e184c16582fd088a1ffc1c4802c921741fc01489130dfa2dc42378b6f0c7a19042a190e9055a29e48368a9f16a62d7435c912512162aec1978c05054529e6156871b14721e1c3dd490b8c7a190487483db072a494a237c7e508dd1e8e403842302fe27ea28fc5cd1fe911be23792930a3d11be3d1802916521fcc576851f12262d4c5ae867116de1ae47f286f3162e16bc225890b15760af423792b31671242e489851f0f463f9448589e7a55e4302485d2b50a3d134641f8cfc85fb19c447982c905963164867860319fa242c17e8835145213423d1c02916521fcc5768b7112262d4c5ae867116de1ae42fa87a315760e1415e8a79153e1bcc58b85af08962e745a98b5d0d72279c3f78ad522ee2ef48654b9d96522ce474391be907f392c88288348f47147c8bd82b30c1643040148b6f030a448c211455f8b4e419228fc7e520fd0bf6222855f11e60b2c1648834846b1a4c6068a5c80531f94014413d82e2398a07cc2bb0ce206b41908d4d1ca62542057c2bd207900a64898029169e2d6433886b920fe) (ReplayFast.packedGroup 6 0x1d741598dcd0f6e061480f879723760a5c21e841f04d21aa2985d17d25ca2ba407f87e526154c364b0888aa6170af45ac930b0fd60912985cb25166a3a5c80f8b12a2fb1f948be53098ba605ec33453078cf21fbc5b0530588c2019a6e5c5d30a86372a981ccfd10b620d444980b905c60b9c19581b2a2fb4b948be43c3878646c2963c0bb0ad900b6360802c86071b24181501d9f32407281ac6bf2069238e37288e2a11f0ea484751db8d7e476a8c7c6c7231d430e2a490c29dc31e649634167860e036406b8166805b3b84016458f8d96163a80ec34f203913b62d484eca2ab1a0c8aa4c8f991e3872895c08f225549a61959268a27b16ac89e4f9180263e4284cc1dd21313e4e0098f92a4531b049144d298b5e34a288ec6792239431619c90c49a270aec6894c378b9230da922c5a924894a9e15792a6896719f425953018eaa3cca8f4c2bd23d142e632590b8a22f0cf488b52ff8d7a1f42723c5bd1c8d451632290fa947b0d7c51e504587c241125bfc2cf16fd32de19a8cb6a23720248a249c38c8a446a21bc4371385015613680549d5b0d5475652fd8eee07848b452fb813a484252ccb5d14b21b1c54f47db8b861f6a97cc2e310ae22ea97bcb4b161e34bc54b52f59f7a071c1148225055207c2979cad31a0e2a7268bc5531a2d3ef60e08fbc99bf11c466f52f18a021a82977c81b16454bb633c888ca5d71754974c35b0fbd4b9e40e8ad49d2f16a42a386711d2d38762ea8e1ca5cb175407f87d4a5c71a34173504f903a2d7274bce97209d4b861618f711a0d345656b8af715f6362c68a512f84d2019a827c5470ce2222c5d6844b0d7e476c897868f0ece413a96fc6c120354b4e3e28bb305e14a26338844b20e503e636080f8a4e3141427e87bea31b1b34549518795322b9c5ab8b4d156a2bf461e927081ff1f9407f50739e3215aa095d0731d6103fe00580ff16b604ac5ab88291f9e2be207fc7eb01fd448e80c800f22d503fe07f800b025639bc6c840ff801603fc37586e9009204ac9698d910baa06141ac9097010a4012823c67920573a5c6434f9b87824a2207fc00b1f361fac07f4731a2462d3207fc00b01fe1bd4095873120861fbc2389171230e411c8c6881b258e2ca48158b16a31b2dac5918b11229640aa398c00b01fe1bd409586b90bb21fbc398518796a22c9c58a92d920551cc63989171230e452c8c692dd90362d328c6c02910360bf45888e15205503fe00580ff02561bec2e88d9120862516257906481ff46344a2812b0d721fbc07f525d93261ffa805c2bd201619c440d872f153e3a1c78382a2a31b04ac6c886fb136e002a8c3d18d16a503fe81391872296497407f8b68a5b70a4c0f852d996d21db45b8473193ea29ec5b48b51164e2c545b88b370eda1cc2969cfef00154ace3979012a3270a5c1fd4945a326251483992b2a58f452c3b48b64a5673ac40055193801625147cdc12b0fde1d6c0798eb18c12171c2bd49458fd62512690c0112325251669089449203240435649458fde002c4a286eb0dd23ac459b8b630cf23fbc7cd916c9d631fbc00589450dd61ba409586b91fde3ac48a5925d90362b9c5af86791ec546a62258b169a4304ac0058fab1b2128b6131826505e91cce5168d348e63151c22585a923b646a44a887330e6234824a2c12b001625141a88bd2a31b2ca458b844b231948c62e88c62a38f098c4e951858ba23102891c82915ed411e5a6900b90362d4a7b1ca99159e448c7b14fdf801e411a1d0c1a1074104ae3f7812a940303341a985cf14013f4e6a189509f8320745784f15915e22b26bec5d51881323e37786f100920d640c285d5022a19b4802816d246131ee22582f105de02d40d08c7a87733c54547412b801604ac30485c70cca15ec3d780f2825704ac3f583b918932d745ad881d15f10ee600586e302561fac6b686f10dde1ae42ec8c49191e16ec62083b90fb20c7462f91c715d62c545a88a9d16022ae415e83791a5d323e6b68c5f191e2cdc5b88b6313ea29ec58a8b510a8e16a423d8e5d0896359c35687270e522544690cc11258e33a2647cc8f2342317c6908b6520662cc2690cd2115e6207459c4d21889628a44a589070b5211ec250852d25a5317e5938af1103a2ca2624c00b0dc61fac6b686f10dde1ae448c904308e2312462f8aeb162a2a74580916115a5317e62f8c8f962e20745774c5fa34235b462f8c8e9993207457b4c5f8896317a647cae5152e2b348b08afa98bf1c945148d6712861dcc5ec8a2098932bc456d8b051586458454649199fa63482095c00b0de21b8c37786b91aae04ac6248ae3152a2d245aa8b1f165e2c345ad87250b763eac2258eaf156224645654c498256002c6ab87eb0dc61ae46248c5f06823abc18985bb1992332c0e98b3716622c6496b844b191e0b3262fc12b00161b8c6ab87eb0de21bbc35c8d210b763eac8218c5f0fb2409c23880d3063a35f47e08b7116c62c9c54e8ad301f22ae27e0d0271afa38247e08fdf15162c3c58b8ac101f22a9a6becd6d16a62b245708a931c260f3c6be4fdf889645527e0c943129a2f645cb88c51fbe288470d8a149c132b6c5908ac3163a2a345548725202534865838b3716622c6459692d708964974647cc8f1451312600591850016355c3f586f10dc61bbc35c82171cde3f02095c00b0dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x4c663e480a318be4b943209318854b0a9495253199c3a0d640c285d5200a1bac0244e0986b2061470453178baa3e8437d87d4a62706142ea8668a4732d9491c8abaa6230d6c6ee5307a5a22c7a358c9e9145e29bc35852f393c2289c53386b0a58b14143b045a5807e00ec2d24fd981ce0d1c7ec8e28a4e70aac918c1e9044d480657592f3160146865ad8b510ce246828f9c7bf0f6a0a2c13951f18e4a2aca8eec0ed2031468635f8bd6a3231d7435050aba4e62b9a820c55d05c5402e375835125d13e3e1a28f8e9ff70c7c1928a829a130c7c6844ca781ce329a7eccc57062d00f601d803d062d3f56163883a992b151c64a48a18e9e22827c8c061039227ba7b1c3531e2f3f547ec82f10392032403340f38d4e03cc3514d9588fe36525e8c62917a1376e58786cd152d312e58b8d4916c924b6546832b1586495c15d8fb68c7f00dc01980351eed16363018d1880534b94320863d0cb61f9431f86290b1a3e4401486aba46e2d6a17ec42305121072014c2710fca0d34355802912320f3c16182fd0a8e312c49692c5260e206c2d48b10925b0ff424985d124aa1f7c35c892c98972d4496c8671207924b62a382c3103628cc4f68a73169a2a6433881dd11e622347b1889b119225444a1877d20961acc68880d901ae218c8958e2f10a2069400f8200923347cc56947d781b24802355cb391d0e48c480542fd85fa2ca22c6c7e525ca190431e865b069a4c542c6896909b647c435c8dda8b1b4b94320863d0cb61f9431f858d1e2d196e1a68eaf21ca0c4c32d8ffb23211636972863d262a1f9431f834d0c8216345968991160e1afc26d87d71231136e15687871fd6108c86084db1b65163697293150fca18fc31485472016163492285a9124a24b44938c1111a2269c625904105860f3c47988110ce219ec33e86ab0efa1dfc5338a272096413e06c80d7171d41065699035159116363f2834d25ca18fc31e8641158225cc1e78ddb055a1ae4378858d1fd6136c8608422a0172d4c8db8b1715aa19c48554f17a62a0d3478b82ad20163abc872865b0841402e58e8b050d7e2ca458c91dd1bb61bc42c680491fd638262ea900499334b9431f8abb18be18f43208e09156a206c9884c5f98be326456b4cab864a3eda64cd2e50c7e1f9464c8aec98bf410462f87e525ca18fc6c886e3193d317e62f8af920164b9431f904e98bf41043f292e50c7e32ac972863f18be19c48d04c5fa5ca18fc6c88c5f25ca18fc3148d7d0a8e4c4c98b8b0115a60b0c47988c9193e341c3788a9ca62f207457b903515de4c563778c9ea6272c0c56a82c3193e23cc37888c91a0e2a7a62fc7e525ca18fc62f5041a5ca18fc55d904126231f9455c530f91920c22974c1c71f7a47861148225050e07c28ddc95120e942ae16190aaa34346845a851578e361eda624d16d166d2eae156873f0f0e1eda051c0a3175618fc31e864118921f948ab91bb16b5455e3f2867123c24ba498792c51b9201240c2835922ad4b1633892c4a61f0b3c70452e9859e382496292dd8dd23872962d2dd16a149561ab8f8ea3c319e48f051578baa382c8024c498fca18fc624863f0cf247843f7915697e32fc492251e18fde2d928abd25516c52eae051863f0c7a19045d58b5d22ae402c8ddc2cf1c1248da8abcaf9103a402e3f28b5a9d771bc49744bab814618fc31e864117562bb475d87e515d60b3c70491569d772bb43f28d9395ae326640e8aea97571f9415e80a30c7e18f43208629059e2eac6c98c99166e2dc42a388ad11e622bc4d29245162a174470492d910223abc8f04c99859e190431e863f0c522eac6c982bd0bb246ec9858547115a22bc9228c99258a2c4264cc2bd2616151c44589550f8e238444688bb128622b445783851c3a1ae437486f51932439c8058a7316d62a645a6928b035a3444867869305ce3a6c67e8e110ace220475d836aa6172ce440d8b32a60f151c491847b1c2a4b1640d8b16a3770b3c5d58e099c3a06141ac85d5205e1bc40249005022e045406f901901a20ab41f089ce9b272ca45938f1710362c8c8dd8b2910362c8c15686831b2638228ddcb1d22fb1b8c70e4e099c3a06141ac85d50de2108402483e12009364e15686ef0ba2364c3ef90030f0e0d047044bab98be2eac655cb3915e6207459b4bab8a8e36446558bab16022dc41e28dfd134a20443f78e5c9757151c15e88ad0f8e22bc46892450baa45f440e8af715de1b8c6758a7d0fbe2a2451e8bab157d45f658b8e7116a532ae6c88547057a32ac5808dfd111a249445d924513ee2c546758a9c995717542a382bd070a40d476d888d117645f440e8aef0dde32ac67587df0e362a2418e89a2a2fb2c0c58b89f719d62a7a76dcedb21d132ae377854319553c5e00780131e2d331e66389f692e7003c009801112e53c5e008898e81ff3a6473140a3a5ca2d6498387e525ca45f457482bd166a2c942a38b5916da2234445899312aa028c3f780fe89bf0abc0e28eac81ff2d9c5748b6d070a2d8438f8d0b0ffe2c4c2fa85d31e2d028e3f7917d25ca2c9457482bd166a151c47989250f8e23849858b4f16b228dc53b89f116c21fac5b780ff030a407c334866b16264b142d3853b08f649147f68595101e18dc8ac927d0232028c11982310be6213c26f8425107503fe8be92e501fe0b3c2fa860f22f6) (q (ReplayFast.packedGroup 6 0x28e651c8b70a5eb2cec5a28725167d4a9e712856f24632c542258b50a3ff15048f94d97a3c2365a8facb010bf22bc28e7ca3d1bd1303e3788c0ea3071914332447983ba11e43b786b4a2eb07a417d5143a3ea019a80ec5cf26453d967b28b469baf444c5a34d9f95aa2d740ee83628d2f0724033451f88ea11e45c74427884e114227ac32305761b547c644e18d0223ca1d0c3a10add085610a842283cb174c0f28d9e88a7206c5a041e58a3e03840f286970076121c84585d30a3e13d40f280e10d2e00ec24383ab01ca039c023845320320aa494d4453810e146c0f884bb254e114c03344918c8a16720f2c51f01ca038448584910dea1bcc37685d306aa011c6eb901d0eb613848a081e50c8a45d4832501d8a3e039407085d309ea039c1aa80470fd240741548293043e4a9c0dc80670076114c26c843b890e10ea80ec7f107f513862e984f50a3e039c48584910dea002c37680470032121c27084bb08a6430403381c3254e35ac0f844f586aa03240bf8dc689c345d421d84f50a2e13826ebc51f01ca03842e98355008e375c0f28487097614f480e4ba396ce2d645d18b60a03b174c1aa901d1b8e05fc9cf501d86aa0324078918283cb00ec0dc81e52032122425d853121820bba6ebc1850a3e242c24886ed22ea1bd43798be52281147e1aa851f01c6268406480f11bae14dc29e901907c2460a6ebc04706aa174c248851f134203240788dd70dea1bcc8a0906507ca192480e4dd787561a5c8e791ff03860854033841908a643942428dd69343174c1aa93a2928b2094591451f8ba62514066857f0a3e14044d049458ba60d540238945030a40124a2c4910ba60d54023817902de371c064894502da460c8a191ff08a614f425d514382da460c0b786ed0032450a8f0c5490a8e2caa8a1c53d09761514333469783720eac8a144918ba60d540239231010a0394071817925ea1a5c8f08019092147862e98355246205e46e380e3008e05b48f082ed083948c62e9835524624e8e0c28dc6a463174c1aa8047019a030406480f1273a47fc9d184bf090a121c80c80ef055248c29cec01903723ef46548011273a122476053a3a3fe114c8608067055e4e8a8c1d0c12306019a9d1d3a1044e106418881f0a743021c04182a9044e315c20c539fa1824404033539d807603bc9cdc1b903ce08929ccc3e708414e5e0b683faa72b1474294866ca727027c09b8b9aa14b033c1a985cf214a045a9c8c549168d4e3e58b8b290b4e16bc6508b6ea71b167c07285a4a71725c42b753898ab2444a49dc3bf030a24ea9c3c04725d31bb49744ee19dc22d729c2caf30b562bc28d4cb2923522d4a996d32d16494e0e133826d083d4e060e486a2a6ff20947ae4da78a6e369a690c0131a4128364ba8a0ca6fb209c57d537b8d922bba9bcd33515954dde395872d10b525de009800f002225da9bacb210b562cc29b9c17912754dc6455895f0e214dbe4578594a6db039463045a5801e16929b5c1dd04094da6562832315554d9e5678323156906ae42d8cfd107606ac06b8280a30303048c0534b95f619e49ae51cd838e450a6fccdf9024d3eb601b80331f5a287a0d5c863106a035c0d54f2d95ca0f0456646dda39a2b22368c6d116ce4d2c5a646d18dba3cb454d46cf8d9e2d9c5a686d516211b3e36786d116254cb6589844b169d1b3e367932ca6cb121c845496b808e4ba23c0c96b0f014d8e1938af6a6c327bc0e2806696f70c9c5bd535f806621a23ebc547130626044798c930cfa3b2c3eb8e68828f106c21083a5218209b40a383bca6bb2b5c42b8aa4a6b74cd458693598daa2d229abc67310ad1b6e99e8b0d0db62d5a9aac2b30f6d4d4e1718a82a6a3107c082841aa4e70d0c02392729e07291c7818a42a69f3b5c570534d808e3fca9a5c6d71531426e02a909aa6932d446378b5aa68f2dfc5bb8ab6a68b07141104dd986aa37629a1c1c10d4d4d065b48ab5070a2b9a997d32f15c54cfe5b1867316a131b658a8b3718da2d4286fd0df15f14cf636186c916214cee35f901b23b6069c3bb8775171d4ce615881c304514cde57c8ab123622b8a0dfc1bf0d454cd635e86c916151ee6158822904d61ee2999c34f1ec14cc65ff84a8a65f2ac41c28b5aa65b1b6c58546d18da22d3a995cb690d9e2d42994cb61169e1c945b653278daa1b5c545532593ee30344364fd38ce20aec83a81ad1fa54c8e061857ea637173c7d04c4998922d6a842d08515c5172e2e586f50fa92fd63748bf4a62b2b5c573882915d54b965b58b530da22c5a96ac44b035a2a2a73bd01b1ced169600980110b4939de73b8b0ea31b2abc15d8ac8a2271fac014508386a62f4a730c5190cd9326623d8e6098bf0e9420e49b9a5aa2c3226dc04706b645aa014c0290c761fcc97240a3a2262e6438c40298f92136c3f980a318be32641a687e5262a26e4014931aa02f17446aa4a518cf21c4a32dcabf10462b3a26dc7c90cb61fcc05192e518be3264314863d0c820d34528802915ba2b8c56d8aed15b2420c57085a90d7e19c426d928d202d32fe65f8b0b231a2d22990c54720554c7e13287bea63b1bc497541cf84d6073a98ccad3103a2afa7c2c013001e00444c8897312d23adc4bb854708f61b347c2465b8f921fcc05192e518be18f43208c990cb64c6401487e526372bb4573881b15d5) (ReplayFast.packedGroup 6 0xf4532854f0c5a349c4bb87e310323d7213cc0130022003c01c886706aa089a01ec0291d6a004c008800f10321f944be4029820a004c008800f0052006c01e899112d209e4874882310361db4632897d0fc625dc33c85cb264625cc3628c8712ae22bc02b8fe28b970044009800f0052006c13c90e9103625f44118c650fc600f44c881050b9625fc6ab8eaf131e444c2e8900f1f09172e008800f002600a400d827921d2208c632803d00720be470444cd913625440ff879d059909e643390190b9609e401e8011001e004c26645cb8022004c0078029003631944148fdc897f0af462342a19abe1ad201ec5bb007909e61a0803f87ca0c6201ec013001e00446124029805200fc4b940298026004400793b30542173c0078011002612fc4c88bed1fbe25a423d86e3007a3d440148c650b9643a41e481dd04f2458483a893512b223446df8a49170211947b1427983ba1b34192847b020a004c008800f125623ac01787c10f8619f433c867b1f6e25dc46688cf0e7e227c4aa88af0d461ad42ca8fed034209e48274bed92d219c4007801100260a842e78c25132225a423d803d1ea200a463285cb21d20f2498d8ca11d6e29240ee9075176a36fa2e5c2a10b963f7c49ec6e317f9172e4b4800f0022004c15086830ce2172c98d893c8b9725a4007801100260a8425f899108f61fac532854f007a3d4401c81f320ea254450088f320122922150c10500260044007898f0b6a25044b4911314ca152415085cb0bf2337439289318fd225da2e5c2a1002600440078fdc85430044009800f131e0a848898a650a9216d44a089690ce200f47a886f11d6e00a46328edb12fa1f9c97089348543172c1508d1b14910a860098011001e16d44a0898f12d200f47a882bb1d2e0a822e5c0130022003c2e591131261172e0088013001e3adc5f6897d0fce24d42e5803d1ea20b0c0148c65064a004c008800f0b6a25044c783791d2a25a25f6c0110026003c4c785490b6a250475b86d90052319401e8f51064a112c08285f90ad624744908bad118a327c52481ad071a3d6a2e5cc9f149116d63718f968543302c4c840299c3a004c008800f007200f4704802912d2004c008800f0dc6250433886ef12e61ae401e8f510fd6299408287e1097e3d744c785490bf2112c8398d6320120b0c0d08a491b4224d2014c8670026004400780390b6a3adc01e8f51054229242e586ef0dc625cc4a0802919222642014c9690d720774874810500260044007847b18d6255c45780571262355c01445cb85422fb452445b58de2309a150c2a10022004c007803d09990a860088013001e355c167803920320d642e1916a807f0044009800f007e00e415044bf8b6a3092150c5d11ed500f61a3803c820b12c41508e0d020a348400780110026169c25882a1184a264425f8f510b96319485e87d51f4232844b489730dc63adc52481dd08f6250463581ad0ce225444ac8c59109a1a4c24f91288b97003c00880130b4e12c461284cd8072382225bc7e312f900f60098011001e00f2082cd39096e1e6415085a70026004400784cd12fa186c77c857b020a446487944cd854212c46ab8ec0896f1e6469c84b10542004c008800f17ea172c4a08eb712d212dc7ae8f931d8212c42d380130022003c495802f18c60d045248f5120261332760c82918c912de3f085a7054212c43f28d390026004400787d5203200fc5f386510c3612dc89c81050b0534e625885a70fb10a8625885a70022004c00780390542420c89142a18022003c0098039007e169c258898f201626442d489731ed6006c25f831d06b20d1c1a9835b18ca3d445248eb705760a8476086e9128225a40d681dd0ce207fc44d8c59117a34e28e2c56705c93b0625880110026003c4c7900b132200e401f85a70b5225cc7388ec09ed71bbc7b5500b801e00442d3801318493e3e0658181021d12c6008800f002612c400d8eb5103e20949d644dba23215ea258ceb50b4e0044009800f0962263c2d58c25132112c626d8eb50016169c0088013001e00fc01c84b120163e3c8e2500b8a8612ea258c96909623ed62d380110026003c01c90190c3615e47ae810f030a209c63244b1887a169c0098011001e3fd4524900b238a1b9425886f312823adc19781ad1d72253446291390cde19440c2900918ca47ec170838d1f69402e0088013001e3e3e01f90191969136e75a80110026003c01f901909b625cc8e285af196a263a26dc5a70022004c007803f276d12fe2d380110026003c01f80390d7225a425f8eb50d921b0c9d844bf92d21ae42d380110026003c01f803920324ed400d86bb0d8a1b1c7ef8973127a12fc7c784632016136a9dad3b512e6169c0088013001e00fc35c93b780723daa9dac9690026004400786cd27674c7449e53b19a423dac4b953af869a1f7a9d6cfdd21d13a962e2861b1d49395e2dc85a29773154433f88f28ee3035c5dc86b50d661dc472b53ab9572209455a53a9829e189a9d3c4fb0a0219aa9cec5c1008e0d3c07280e1273a00fa4b5c6b915f21af43648af712d62bba9d2c9a710214e8e05a80cd0ada2ca25efd2fd01b2059c7178bdea73f13243ba8710a647174492a51ed8dae1f445de901aa3c3298c3f58a7e9d0f08c41b44e859d0e1fac6cbcd9723c22c6251ece85147a47b26efcddf15a5))) (q (q (ReplayFast.packedGroup 6 0x3840728cc3102e0efc2cb88c9188a22f446c8e3317ba45641b48123023e062c126883b1c0a4ddc2fe87fe92e71d34645458f92d62afc3e489730fd61f843f687e90b1e2bd4580913515ae2bec5778c3105860d3c79c8b77184e16f40048af10a921e3c5fa49739e0229e43f28af48b1f2afc3e487eb0fc21fb43f48af5160244d456b8afb0ba6150c161858f1e7225cc02390a30de62bdc2618af123ea1c9421e854920e61f2c7ac458f8fd22bec3f68ad70fd62bd44b58abf1512346c5168af913022e5c4c182c30fd62bd433c89750b1e07742a48af3061231945784a2d8ba62afc3f68ad705861fa457d896b145a2bc42a487d1270a191457c859f12ea0774069930e9a373cec5444a2d8a86174c066922b21aa15fc84d8a2d0f7e1eec35c88130f121e2c3e88cb902f63ed2618ca890fda25ac57786e1186234a43e88af10b4e16b4066857f15e61914670c59d1dce31f2618ca8915ea26045cb8abf0fda2b5c16187e915f625ac6188af90cf2163c0ee8af3061231960698c3498632afc3f68ad705861fa457d898315e21524612c97515f129e655f8b0321c63c043f387e3188e2b5c57d8af10a9229e45448c2515de1b846184c2595121f9c56b87e315f6319454486b90dae30947c88af698cb2afc618c98f15f130962a185d3179647cc337818113f529e66238af1157e1f9c56b82c30fc62bec581896b069e3ce444687c7130223448e78e1b03a6034c5fa8aef008e1bcc2e98a792672044c11289fb17960bb44034bf58b5e1f445bbc6b9186125ae55f87c916ee2dfc194924312d63c043f287e715ea309456b8a3d15de0b0c5fa4c318daa4ccc57b4bf58fc62bec79c87e715ae0c7452989cd21c61f343e78c4715e230c45fa4c47819a172477c4c318a92369463d844b111622ac393872906ee41cc5d688db06d217ec5eb818b0361309657a896b16062afc9218b77063a011c6128b010fc61f9c57d8ad7147a3ce416190e30de6174c8518a790a864ce457889fb179615243da866511561d9c31493a4984b3bec4b5cabf24862ddc18e896b16ee2afc92187e915f63ce43f68ad705861f84580831d184e16f46124c278fd22bec3f58af515e6153c4468943122e309c1798a4d016a2bc49c28e24984f06840e3901b15ed309655f924316ee0c7456b82c300122bc478087eb0c8a1fa457a859d0b3e2bec8fa854908e203840728af912d619e44ba8fb912a22bf43598cc303a6205c81082ab1d262bbc2d7928917eb2bdc532c6e726652926243939c80133fd487f850100112646069859e931f35345da85ca92fb2c045788aff15e64e1467485f912fa41fa4bfc1a70006007417081371c0525f63f58af492e70d3c9c34969806600d41b18a0a92830d5461848a5914a20dc49ac123242124c62a7902a925f06b430d8ef90af602d421e8f44925715243168ce091d715648898ac715961afc3388549158a16a423d87e3159a21843f08ad490c318b4430486787e2004a3cecaf51dd22a4225bc17b0cd9076646588ab0ce24d3a082ca5916d500e6281857a805f1b5c5f04013802625a2014c2e505c204dc12d81d8802700a475a800f18ca00bc41090e88023077489d400f80720044009800f0f3a12da01cc013001e0044475893500523ad401c8eb70d9604143ce897d125e292419787d11312255401790e92032219c4bb8d4d21ee25fa475c0291d6a00e475b86cb020a003c00980110f3a25f44978a49065e1f444c08b97181226244aa8983005e43a480c88670b9625fc3f189770cf233dc6fe88eb077e0c6a475c02f21d21dcc408858b0c5216944c8479d805e1e7487445cb8652077453442778f860afc160883b1a82213c3bf86ae807f00e475b80291d6a4064009801110ce003c198803f18c909d61948981172e07746f483cb079a0b0c6498be924f6163a01ec981172e0774194898912aa1b2c35787c306120c140ac867b0d6a3b7c649889f0606035c717883504ea09da017c03d18ca24ac7a8802f0fd6299480c800f10ce004400980291d6a00e475b803d18ca00fc4758c351322153c2e5492b90ce40641f2831a807f0c74194803f12fd23ae0148eb50022004c007898f0fd629942a480391d6e1b2c01e8c65020a40643e8898311d6292463b8f51005e172e01c8eb700523ad436581050fa2172c4c148eb8022004c007898f0fd629942a490090b9725d4498403d805200f475a4279982239e201cc03921d200a475a800d18ca00f60088013001e209c7ee4039801a319401488211d6900be0098011001e0b0c803400d801a26442de80130022003c01c90191975006e2a186f3098100360148eb5020a004c008800f125600e4475802f2032219c01e90e90fd600345328f510a9e09e400d89411492402419185cb0fa2260c4c4898111e6255464989690cf61dc44b985d31975172e01485cb1d692fb65e588068ee32fa4361854f19da11ec402862f0ee12506008800f0026006c0148eb5125e4dfa13cd01910ce004c008800f00720ad413c8a490692087c1a4818525360bb4086427984f225a40098011001e1b9c4a0867100523ad435c803d21d21fac532854f2032219c0068f51020a40241918b8884f30ad413c403d901200a475a80130022003c01e879d12fa1f8c3cb8c5d1fc11e7601488191d69172e3618968807b25cc0148eb512d2) (ReplayFast.packedGroup 6 0x3e5c37887e51b2e2e7c51e81d9134e204446d91430dde44ec89190270fee112c2ea88eb0fb20c7464c827f1ce532663f18e0684ff16a464c89e514d628ac59e8af9152a421499b83791176048409183691a5e324c746827f1fda2e325cfcabb16a62bb45818a9f097e2d72308ca9315c22b2457b861116922e7c6835143965a2b745558af3151e12fc597513b96162a9c56c8a8b15de12fc5865123963a2b6c5468b1f155212fc5785115955a152455450f3810a020c3cb50e9950e0af454140b3816601f2748ce91155d436e5558a8f1a3e2bca86cc3e9083d03a657682bd157500ee074803aa1a34e4459450a3879e468a70ccb2f0c5a2cf20ecd027117e076484249dfa04e42144ef8ba926a5277e5508ac913be2a12450c3e900251f3637288a0877314141358b990eba1d8a06fc0df151220844138e19153d037e80580df153e206440f8a9d1fc22a6206fd00b0f9a1f3c18e80df150a0ee454c88251c331f8454e43b9830a41547ad90a307d2004c29d87890cd60ee43dd805508450ee60c290551eb60fa4009853b20ca16f42e483b9151a19ac2fa83df150e0b0c20387e905e22a5c05a856d122e386444650a3830a41547ad8cb915161fac548841d0842483440b8395152e1d9c3d68a95150e19e483282c3126216f45475055855a4e62829ca970e4a2a4a827c14b01a200540f65021830a3d9c868500b9bda06146f5831d01be2a7c40c881f153a2a648078483002614ec8108bcb0cde16f48058a8ea0430eb482a5019900e101c91e500f855a4452805c31d1bda061440c8a9d103e2a6480387e5152218b42a787e3152e14ec7ef8a8b1a4e2a52804c88d1286245c5eb82dd0add401e40190551795037e0c283e508421f8454e882515320ab424183150026037c32490da9fc70a2c0094fe1830a0d2c1d58423211e0acc4fd8bcb1f253f7e0c285d30cdd064633e88f303221aca7eec61b100d29160608a449f6b0dc47a885ea9f270eac4034f6b9f223daa7c2c7e325a13da60648f689ed72f2c8f988070a820eca7b4c33905e10316062807c9eb719247ad4cab951a2b0c92b8caa9ec71a5c17742b7883a108c14482b69eb7192c0094f519172237a7a2c5251e7705bc0094beda6de22b23c3c7850f0e004a34dc7e5168e15243f18e710fce2d9458b8aed1c3a1ae43718b6b16ba11ec9578abb069a0eac177869b03922fb279cc5c50b723a12785cb5316ba2b5464b8a9e9e03207457a4c9786420aec1518c9717513ba61618f711bd13b6e02a8c189d830b0c15d8aeb073e2ae275bc17100253ad6065814f0af939e62e78353019a044a1fcc085010e0fe207fcc59182203fa327c64f0025332e66e8cca9c633c2c6c84e0396ba2c0c56a8a9f1a0e2bb221cc7ef08721c626d6c67b1c61003e1f483e7001d368622a84b8970b11a45c2807c9b17421c86c4d638d461a840e4846500cd357e27f875e98e738942fc8c729a7305bc8024d2187ba004a3b2c06300c20ea4064911f0ec9346e03382af253534560be9053083901fe3b58b6680fb01f403f408186923784860914280ff020403f801299df421c3374cc3874a0f7420f4c39830a174c6ec47db86b21f6a618cb250bf22d0a613c62d16893096761927917192fd64f9841c8863236c499899906d60da42f287ff032a10c427482511c092f7e20e84211b8a484a5bbcb510da62a7253ccadd05862b12516c3391c51261e2bd857d08be25f6067806692d716c461a864501e219a22c7c645102d038655f858f154a0aec0708b031e021f9c3f187e5147a2bec57a8a2d15ee19cc4b58af30a9e18b4479898692d7038478087e315f628b457b86730fca2bd4871858f154a2afc15d896b12fa22f4479854915e2186c4df80b501960b8c4fd8de692fb03842de8f010fc62bec3f38a3d15ae2c0c4b58abf1192269470d80d30b3e18a44be4a2d81c23c043f18afb21c61f9c51e8ad71606163c5528abf057625ac53c8af30b7a2ddc4648a2d1872386a5bbc74d0fca2bd43f18afb117a2be44ba854915e2186c4df8dad100d29e63f28af50fc62bec5818abf0576153c3168c25145b2c0c4c3c9a512fb467c40840e18b1e2a9455f82bb12d61f245298a13139a1fac3f087ed0fd22bd4580913515ae2bec6c580e115e6153c4c3864915f225d49a58983122e22ec5ee82e3034202d45168af714f23da44be86c90d962bbc544801b8ba6011c00d497d887a2bcc3e487d112fa16b42318aee94f31a9435386b90dca1d443e890d5238528b6552934b13262bec33c82bb0d061c9435e8f592196345421e8cef2709261e57c8abf0b1e2a9415d87c90fc244d43f48afb139a284c529896b0fd62bd458087ed15ae362c0708af31dce29e440b83bf145a153c33c8975269628343e388c9124a254445d81d3138a23842cb8bdd05c645641b4809b01b2068405a81190456067c0598987084a2e445ef87cb17d129e63f58af50a9e1d9c3c58af9002619e40bd8cb915de1b248154a2d8f921f8489a87ed1dce1fac57a89cd1426294c55f896b0b1e2a945808ad70fd22bec6c580e115e6153c15d80d3145a1e2c57c801312ea05ec4928cb9100a2bba516c0d30fd62bd44e68a1314a62afc4b5858f154a1f8458087c9226a1fb456b87e915f6362c0708af30a9e0aec40b83bf0b2e309446440e1857616f4322859f01a6)) (q (ReplayFast.packedGroup 6 0x2ad47068acf26362a6419082bb148a355c57e838d05c622ec5cb8b838fda42aa522cb6b103a355c57e44598b9e03342bf802b1c1a280452280cd06a6173c5268f791706070c03e84591d6a019a522c5cf002a005c80e8a451fea071c2808b84940303341a98049214a35446488a0108ca3de489782f29aa339e41a985cf1aa2058480e90ff01dd3c160668fda8baf0aec33883210d8238f226ac1dd06421b04782402ba02e33ac2eb802b0fda135253ec5e70bca04c42148b9a8baf2a645738fb716d63fec53e8b4d15fa175c5ab8ca11c1a451455a9167097d3fee2eb8ca11ce2461a7dbd11b00572da47fd8ceb005639c47db50218fc62d7a7fdc5d719413ede3f391869f37034c7fb4f858a9e19cc746c2bb035a3a02739c3df083938665b28aed1d0a2b541618e0996d64b945a991a9226532ae5b28abb16d62d4c02c8a9e97070d445c143b5829609a417683b4991f33ac98b4bcd83aa2bf455a8a9916be49a43f08b6a973f1e646c8492d90522d6a308d0f50cd1162e26490b283ab3fbc0ea427f857a22b20eac58b1f2e1bbc37880490b6a323c0ea87e7179a280489d8c8f03aa3e5c37885b5179a1f9c704827f15262b845648af70c222cb213fcc8f03aa3e5c37885b50dde01245e68a0104fe1f9c704858b0fca1ae433890230fc22e7c3168caa83ab323c70481d51f2e1bbc37886b90b6a2c745828a8d15862bc43388e1916321f846488b291552331c4964e1988f645843f38ada9c13075458f8d5703aa2c7c5e68e090fc22d72704c1d51f2e2c7c3f286ef0de201242da8a011c3209fa6c6c3cf1dd107567f781d5191f3e5c37786f1009239bc0c283591c121754647900702de4082330c661200d277e30f89f2938303f418c48eb9b1a004a0eac7e103a907661e08ee883ab3e5c37781d50b161bc42da87e7210644ea0ead0831fde162c3f28f970de21ae42da827f195607543f38b9f0c5a450a0eac5b51f2e1ae437887e5195609fc2c587f711d627945588b4914562b2c57c8a9516ba48cc15d844b0fce06b43198e7303b242141bc88db117608d41b58b970cea048c0ea48eb9f2e1bc435c85b50fee23ac57b8a1314a62a2455f8aa50896077419089df239e0952475c5b51f2e1ae437887e5195609fc4e08aaf152623ac56449c19f2e162c37885b50fee112c4e08a8515421f9c25f8e72938319c47cb858b0de23fec4e08abb15060f240ee8ee91d1927067cb86f11ff619c4225858b0dde1ae42da87f705763e144e08a43153e18c41e487c7115a234447087e7060a39cc1bc8f9b0fc64bdc23a84cb11113e1615d8ffb03ba331c6838fb7247532ae59d8a91158e2cf45a38af5155a0aec0ee8f848b171f947cb86ef0de21ae42da87c50b16365c3f090d11fa6448c8b5919f23f632ac2a48ac703ba39bc6488af5222a3e161928cc71f6d32ae8fd8f970fca162c8cf87e10de21ae4655920f15e132ae5618fd321a21f143e08cab119a25547c28d34a41f162c3f28e6f1b2d47ee3f2858b1cda365a0cbc1d7032d467e59e8549163d45ae58485491609448e59d854916393f4e54885491519162e70687e70f821f947cb86ef0de2012435c85b51aae173c5e690231402153c13f8b3b16122a445568ac7167a162c1908fd2979b173c7cb85b519221f6413f8629179a167407a857d0afe188c789502395e62b145478b2f15ba341c46689551a6a1f843f192d69ee32b142a78ac69b0f2ce42a78b469a5f1e1c3dd4c999ada23ca497ca8b151e33b454a427f9f2e1bc435c85b50fc209fc5578a9315922bdc5a488eb96a649a43f18b4a84ff16d47cb86b90de21bbc13f87e111d61f9449789e5156228ac59e8acb15f22a545ae81ad07921f9c5719085118222ec5d688d71ff24cdc0908123172e07561e4858503aa342441e887f01b924be7cb86f10fc232647b8892f15122afc0ee8321239e1f9c56b492f84fe1f8464c8f710ce23e5c35c86f10dde23ac8118d87150a1f9c8138abd06f216ec697892f1585361e7cb86f1204609fc3f08d870fce380a6c3c2bb1f2e1bc435c83c91a122ea406985bb0fce2a1c3f18a972146269c4a98d870b413dc67cb86f115062a845528d071d1b1f9c5514c998ce23e5c3f086f10d7223344aa8e8d157632649074e8d9f2e1ae437886ef0fc223ac74689df919a255444f88c918b219c45448abf03ba41d40d6832113be080a746c8c9117a3e5c35c86f10dde1f844758e8d150a27dc3f38abc9d1b232c4d387e11f2e1bc435c8cc7153e0f2440887730fc62a5a663c8cd12aa227c4648c590ce2077483a81ad2252277e24c8eb891d72a9c5458aef15822c3458b92690fc62c3a13fc7e51f2e1bbc37885b50fce409c13f8b0b160e2c2458687d30a9e19c47b8427f8fce3e5c37885b504fe2a4c5708b2d15922bdc5a4861188f618448b0427f8fce3e5c378827f15ba2aac5798ac5151e331c597427f8fce409c7cb87e50de216d413f8b3d210a153c45d888d0c231f8c6b6427f8fce3e5c3f286f104fe2afc5508a85157a2b1c2a784be84ff16d47cb86f10fca09fc2e787e70c2211ec338902720ea2a445438a891506153c1e08ffb06f222343e388bb11a2277c30d80b50af918464a888bd0c22153c556879d15bd18464aa8671204e222a13fc7e70fc21f946cb8f970dde1bc42da91232276450c2d486110b6a) (ReplayFast.packedGroup 6 0x43f6860841d0836060c1598066a1eb3d6c40b50d985860ca422c50d782fa436285ed06523ae3d6a85ac2b120b942ce2de8b86a15b056c9af50ab8efa300a852c82715ad416619f89d2a04b06144a050178e6e216a7c5cfbf0ad63a647c54d4f89f629f262acd4f1299301e6038e711fde420c8128add15c62af48528a8715b231548898adf180e409c7fd8ae5202e16d457350179f9e1e6480b5025957a3f3c56b90a5150e175462a8adb22262b7c2a48c0715c63a545738c91204e208c7e2905915d93a5637187d498ab31545738e9515da208c6ab8ad69d2b315474a50178fc64c5262ac93d180f429462a85c7180e2af47068c549b2714ec63e4c0798aa364c6038e959aae1f8498a4c0785f2364c62a87d9063a2a1c5708ae303aa42f45758d5714022a8c8138c072156268a6c9caed18aa355c6c94c55a22631545768adb15c6405c6c94c559d2a1f8457590ad0ba2318c757925518aa4092856c7e11d2a24e498a4e95a62e2b6456d8ae115c63f3c85685a703aa2bac3ea87d90de20c741a98347150e2a8c60390271d2942b68898adf15b6075457585f915b215245718cdd21571c9482cc7e915c9405e56f8ae106b22bb480b8ad920b230fc56e50598c5a19c435f88c3232a17e43b6905915d542961ad8bd29ca7069c7298f56a133061419f8420a10b1bcc6bc4d939b262b5a667c81f15cd04f652a90fb03d2333a006c2b50a861bcc62e87bf0e821d343aa89fb143a36640c18529027a107c14b800ca0fb201c0e28bca9ca71f043e28e529b270ff46c9907d104641660ea8ae69caf032c3ac86a108ca117472b8066a08f055c0ae91bca04316cc83c501d82463a1e161883b106e213c8908e869d133be430d80cb1d3e1d646c58e57837e030a718c5c90afa3a7c0614a7d85721464321859c8faf008453e47718b561f5a35dc5ad0ee1133635d84cc998f00849c948618cf221824c7c6d9198d122e365898e81df38c483f40d18cf24e7a063c61b1ef901f6063807c8187030c03e40c1818201f200bc01701a1005600a80ee87db47d457a43bb945a039c52a83e507e20fbc1f6848b18ae43f42cf8e570b860eec0f6918100f90eee0e090d31f7a42d43f082ef01921d741dd8e889caf122472b4f7b92ea2d7a308c6cb1531051630e8f7f028a18423a3c6ab0e8e1cfc61bc7e92281212e065861d08c6160a3a4c62f01b239a2355c6ab0dbf1bac97546ab9fde30dc96e901d186e1fa43a3884b21061d2c63887490e7e1c6c36f81831ef61aac8108b7115722b4c54e92d905760c840ee8ba9119a232c4aa89a70d6a204423890ad0c52410c59b5021a042408e40d802aa0432aec5a38a9f15aa2ca42fc82bb06422ea44648c450ffe0ddc1ac82b6a03b407402483bf186e31c40bf8359083a052c080501da5ba30da7bdc61d0b8e3c360c18f0c986f1d1c3f48c369cf32bd46d4c54915e1329605a80d3022532564148b32986f1cfc6c84bcda2622c7a142c423050a10725c2d2d916b5212e3a387eb0e7e212c8a04129825201f2062cfbd018a0bc2425cc71186e444a333c1850ba6199a281c5b91949082628182091569140e15e8b84841308244258acf0f8a0eac17787e50fc61f845a08b6b179a201c1358da90ebe3254281857b0b4e16c42e28b330d9e18b48a34da987561d5c3ac81c703062fd421183e121ad325659182ef04d61f143e18b4d0ebe13fc0c28fdf0cde2c4436785a718f52f361d582ef238e2f2a425c2c3170908265b3914104122b3c161884a841345045b38209156a0af4425c7ed258508265e68da9015b325486083a7062631dc20a82871f9a3d6c4258209102e4e9c3f4910b1ca246d405682f2992b0c4c20d828705de082486b4bcd87ca0f7c56782c315cd2e0e0308759038a1bb435148698a0a107420d814904ce019a22cc6d720b10a1614490d680f30ca44c48981007a25545cb8c93213241d406c87c10f863dec03c8285109d00ae2ea802b16ae1f5470587d91f42328435c8acf06b21f8c5e6402b8faa00ac6508ab51c160aec56743018f8616a423d8549124a25449228be90b2a321c359862f014a0c04141886880571164591802b162239e459985a916ae32548898b4116d217e42a48a73146627b49448b4d0dd62a648418fcf17a62ad457e831d071a3a0c05d901d11922e0c7058ace97070be45c1501d871a16a42fc85492512304445e88f31b5a024c1c5867d260539e664a8e6d159e11645919113168215240158b1116ae420c3228ab51f42167415d8a9908e23fd470ac7e916bd32566c8835916d611648898b4116462da42fc802b16222d5c7378b3308f618b42d49033192a2d3405a86eb0092040222ccd5715fa11645a087eb16d6385440e8b689c2b11643f28b4088b311645fe4a4581a60d8a22cce7916d6291498d8a991aae38345678459156a0aec2e7802b16222d5c3f48b5f0cf2385463e8ffb09222cca7fdc47b0a9e3fd270aca9915fa2b3c5888b570c921fb4573916108e238542ce8b329feb19e44ba91ba9f6f19a43378649057139e66ab8afd08b22ad47068acf0b9e20246c88fa10d722d5c54c9269204135462a79046948b173c6aa8a4516d24c6c7068e79119222f46a84e798fce42aa6a8ca4516d2116455a8e0d159e4c6c54c83210576173c2bf80b505c646fc5c2c7e715cd29162e78e3908b2)))) (q (q (ReplayFast.packedGroup 6 0x6e465484b09963011c9cd85430ba6372c261843501824a140894a81890e36824ffc64321d525ee3238a808b8703dc90587f702ca209c99442838d660a0c35641fb86723de20b2c9ff1962170c0b28ca122150596536897b0d7e27fc65885c30fee05946ef80f7241635b450c8fd9087a112c34681fb14c235cc2bf88c120a602d444f8bdb093213527ecc0f724160e34536897b0d7e27fc65885c30fee05946ef8d6d143208d40d68ebb20a505967ec81649e8f38d47a38b869fb327fc2dd8cb082cb27fc658849314323aec71a834701ce2e1c02481150a4a05947ec49ff8fee417497a80f724161fdc4ff505d8fee3fbc6ef8a6d08f635b42a7905d20a641d44a888f30576420c885505da63a28624ffc7eb13fd3d7606181128c9f19343274d7d856a33226aed0871ef933262a1905c94733ccc84340f79ada28643fb8d7d2652206451c87eb25ea03dc88590e5007e38fc66482b3055a3d6c6ae81eb222a07ec7c682bd1eb9445684392209abb1fdc6be9329103228e450c8cc9055a3d6c80f4cc98fee35f499490e5103228e450c871b189e44547ad801302fa33243df8cb90df933263fb8d7d26521c6c50c88191472439488a8c4f00260fa487a8f5b1c7e00fc07b910b0fd64bd46b68d5d0a8633240f582bd1f1a07ec8918cb10b623f5a891c54f0b5a2e2288ad1d70f16150c37e87b6a1cb1fdc6be9329103228e450c871b21ca0f9c8eb91770cba2502872c71b14321fdc6be9329103228e415a8c4f002641361f4937281ef1fdc6be9329103228e450c871b01ee414c15a904d07ce0fa486ecc4f0025413615a8c85253e05f42a091d724d6004a628c349056a0f948228ce321ea0c4c0be90dc81ef1fdc6be9329103228e450c871b03e631446ef83e5066a31dc87e831300ca150484c8099217a03dc9124c518fee35f49948819147243948268b4903ba2d2c0f98e3f0fee00fc3f592f51ada3144658854f11e623244a8898306121acc2c487d098a3077462888f3141a25441df8d350ece163a628c6450fd6314489150e58fee35f499481f31c7e00fc40c8a390fd64bd46b6872516aa0774872911511e615242a781fb19621914628cc350b62034c2ce830908e2314446651158e4a2d540ee81f31c7e1fdc01f8d6d119225444c18309175234d463587d1077e1d9c2c4858f196143963fb8d7d2652206451c904d85863d763f68cc89e271b0415d81ad05c2230445d8955172e34d44068ba89afb355c3fc8a190fee07ec88992f5205e25ec0f5872516aa1afc225902f06b2152498e8049020202d42b8891d175a420c8aa4d5d82fa1eb42a08cc281b311dc06c8e8699932b943928ae097a715143324bb3a66a4d625d0c7b71b9a1e5a536cb490e4a2d524bdc7c912f527fe40e8a3892f71fdc9948a1912721fdc99485d516922d2c4bd88bd13fe0c741ac834706a604fc885918d05c633244ba80b514721fac97a91230a9e2cb43ea857f0afa1404789849092f71fdc99489ff12a223245a48d6d06b20d6c1a38cbf12f63b5c70987ed180d27fe3fb8bd3265114d6159908689c322f41c282bd17722e8417143a7858a13820ded0c1080e14d201fc1bd20a62ecc99483291bbe44544ff831d090645c46ae83e518ee0c4c53683a7013235f4807912f007d35f663b80f11fb529b620e841b01e20acc5364d5d837a2ecc9948819147132c6598872516592ece84189ff837a4454829910b065e3f3c99441fb96421c9458e41eb961e1c9458541bda22a0c748b8933f16a22a740de8ab923b20cbc994902f162a357436c8b2724622f5c4a58bad183a39bc5938b3721da16a42b782d5111506f654e911522e206f46ef8329265240bc5008b15197e2c9c6488b370b5207ea0ded171063a44546be932916c61c6c0de904d14722ecc0f580e31eba0c660c2900e83d744cc8728b371f5e2d6c18c81d305d6254460881eb010605e40f6841d033243041798f050a7e02d45939071196234620f5d133063239447ae81eb050e27fc9a887bb0a7e4302899c3e107c6004a872d0e514592ece82681bd222a35f49948faf226643148b89147176544ce0de904d222a35f49948faf01a6039c8994bb3966e45c429c8a39063a35f4994933f16c61c6c3da87bb16b6397400592f50c5a153c5d981d306320efc203903d10223de44d38b2720e2246c9698cb18bea3f7a5d9c31d05d625443e78c11030a3f7c2e98cb10bea04445d98b26a2672cdc8b8853914720c746be93290e36451c3da87bb2266397400581d325ea0c4c31683bf080e20447bc89a7164e249c73451478a52407a899d1710a724ca45b1871b0f6a002c5ad92f505d6255c45787cf1fed41368b8831d222a1c6c1f2848306264134898c087225f1e2487a504d9ca23d7440b905518b719748eb4a6d81320bda0dec049222a3bdc5ad9171063a44545a88d7d0dfa2c549948faf153a4cfc5b1871b166e16b423d81fb164e3c147bc80cd03420e9c04c8c5b1d7210f40de92f50a9e21845368b7098b72c5459b847b1286252c5ec890718da321c0fc8767209a129a0fdcb5b162a2cdc23d8b51246207ec63681f503f2316c8d041fb92a2255c62c89071d7207ec2525115a22a2a745808331064a0cac9948ddf1afa2ae288ad053225e445457b512fa0a61c9457d911586620c9419593291bbe35f4885d1f1155d) (q (ReplayFast.packedGroup 6 0x614211841d056e0a2403280610c4e4c4c7ef89c302e214dc328416596d62d745a985590df62c5c8d483570b8634340b2894b183a15c40c2929b016a087408b4c338ab217e46eb4c238fd61f945b84b939d962e4c49243a198b230441d08692976b1f9c70c4a6d8b8e318a50ad14b142a02345b54a15a29628540468b64942b452c3b4808d16b928165ad8b690ed22d8a4f0cee116d524b6065858291db1114349476b8ed63492443c0e712f638dc67886430025204e36589751a1d1e761f2833f030a426420e82651f9a0c4a399c3ab050a0bba398c65b22691b7617981c9189a0bc232dc7f7063d195e3e491350fc2438a312c0bf00064bea287c62b0c5e213a25bc47b15dd11e661183b11846072423c82f4895f117435344799846072431287590af21a9a1e3cbb517510e2e2dd8ca101f504f6653813c81f703ec98b431f811a36420e5c609222503ee2dd93110092023473780fb0b3e16843218c7d091a006418f838b0302195c1e386a7039609a44038d90878f1d646c8438b811a043c337814d002e186c6c8431f857213fc03281ca81f716ec3ec80fb063e18a484b866d0a32410a18fc5bb01a63fbc73793110056023418f87e71b210c7e04685bb0fb20c746038a3d1b221f8c52c914b1022269c4658e1b0cb502362ea808d1d2a1f543ec86e9063e30cc07d8402863f175404687d50dd21bac3ec83591d2a00ac7f784af063e0e2c1e3847910521f845ad44798cf21f84414916c878f0e2c60387e9011a3fbc2ea8e9500561f641ac87d50dd61fac1e38af887170c7c257808d1fde420c2ea87d906b21f5437586e90fd611e457c8aef15ea2a2455f838b154911e604687e70baa3a54015892d011a1f9c2ea8e950056420c23c8829157111e6046831f095e3fbc2ea8e9500561f5437586e90d721fac23c8a8b15222a1423d854f246911e618f85d5011a3a543f384af1fde00ac3ea86e90fd620a458a8ad3168a0e2e15d8ffa863f12bc0468fef0baa1fa474a802b21061f641ac87d50dd61ba435c87eb167e2a5c5aa8afb15660e2c3f3831e87172b340ee82bb161e11ec57d89e914de28bc6038f2d06f2341c8b088c9119a19ec33e88bd11b225541c58de306d247e423c88a502423ca2257c7e9166202347f78ac50baa1f543758a8f165e1f641ac8af31d2a00ac18e8829231e2cdc4ac87e711a24822201c6450b3a398484b431f90522d8a14ec067210e199427d857a811b0c7c2ea88130faa02343c587890f5212dc0094237870a1252046c08d262d07662388fb8811b12bc04685d503b2318c3f687e924aa301c3ec89391d5e0c7481387e10e622aac14e8a8e83b312bc18f8767011a17543f587e90fda1f843ea87d9127233ac60386b9063a35b411b8c4103b22c045698b5b0e662a7211bc403046e0af436e43f5852e0fd2257c6450baa167c2878c0b0baa1f643229043095e3e92287c5d5063e302c98b81618c8a1e2c3c487a9002619b40b0859e863f420c18f41d98fd6301c0ec8e9d240a1fa441483c795122bd455f8af315f6153c8bf41d983b22a2457a8af9157e2bcc0ee854f0ce23ba20eccc9510522d045678a9916ae153c33881d8863f1fb4603808d0baa1f54443831f15622c347e78af90fc22d6c3f4931714da35b43788cd715290c7e7e7808d0ce2221c2ea87d51fde1fb4603831f15422a9c55283c70de22a0c8b0847108f6124455543c7910e4c5a18fc5d50faa0c7c3788c8e863f023444385d50fb20c743ea8fef063e1fb460387eb0df6075428783c70c8a163c619859d0fd20efc06984710f3a2a245778afb1fea2afa3cecc99119248040f58d1f1c89143e3f587ed180e1e742ea87d9063a15242a7850f0c8a163c619859d1dce0efc07a8c7d0afe453c7e98ac315e2263c582479d96122b1c5488af5131e341a287cb0724122bcc562898f151d0f1e33886fb03aa312435c8c07228622ac44588f3111a44ec46d8bad113e255446488bb08f640ac64684491e06439c3ce8bdd1412285414181a7035e2a241e083c72362047c70288390882143c21948878fc21fa467585d50faa1bbc3ec831d0d723fbc18f87ed180e02346b691710e6223b44438ab91f9e465a476ca95150a2a6454b8a8f0c8a167c40b80d3077e16742389094910f1fb40d6829d0d2219144a68817118a0efc2cf859d05c22f740698471265e4d045b1909515a51cc667585d50faa1bbc3ec831d0d72301c04687eb1f9e08de8b88d6d046e1b768cb8ab8846f1b742a7823715211b7636e873116aa2d6c85d8a948e6322344a18691054647644148a888dbb2bf454c84bf16ad100e5978b31166e1c9486d431f8fda3fbc813429d966e2ccc85d8b30846f2d145a090bb167d02367e7808c827f05f4009408d811a0be42ea8a050fb102363f686dd180e420c39881d516a204fc5578af715920c7c8c687eb167627845138a670baa1f543788b4915263b5c46488cb188a22f446c8dad11da29841c5927d2362062c702811f0242048c2fe883710761ffc44388a70e56023411b829d08051cc639887e116a1332e66982b8983f19c42258c1f04fd32a615e893094330b0c6d245c383d617e481441d983ba07620b2c5a702ca332a0f5c7f701ee4ca42e181eb1272286207bc0f7104e482a524c64f21d64db400941b9890e122402385a71492044c08a80c102f6) (ReplayFast.packedGroup 6 0x29dc6228a35070a1ffc38d88bd0d461a840d0843d1aca1f3c4144a59a712298c2a4806d00d601a4027804b009a0af40468a7f103a206c5298a731c8223cc338917d14cd28d62ac85f914c628d48898a76946b17e4506c81923c1270e3438f2a905330442b588190a924782277c4630b8a15fa216c42b085912ce27884ef0ffd10ee11984b286a30ab40c289d3084201542f842df80ca0184313427586a20b7c0828b7116ba2dbc54f8b4714fe27e451f90871652434441493a90a023bec8a08185072a2bb4161843b0ce22d4c3e686a7162e01241768d290b5e045c13a85bd167110ee54f81dd020a2dbc36588f3119225444c183090d661f4406985890b4e2ce421d81109053421c8688b2906a22d742fa882916720bc421dc5f5029a0304033850109f2270c21d8b16938704145b78a9f1a5216bc4c18c11274520a60828b6f153e1b2c08486dd816a0bc21a8c31d153e04145b7832f15760ca456a844f16720cc458186dd218213f427c8501029e0b7c2fa861906a22ca2227ca551fce38a21a8c10516de2b544e18185168e15241ca8aed218213941bb8b5d10520bcc0e6835116ca120c0139141201e090c05143518d0606145a3854915aa04145b88b6f153e1b2c53f89f9147e19e450687ff22821cb4807844f1266296458b8049146a04344928929250a30444ba8955084a15ac2b682cb059244741a887d694b30614372901f0ba612e47a28110946b124c40280491715113e33c8b470a921b2c53f891b124e254c7b2856b17d2447416582c9089e20148569244889f27e451f844e941b2d1c2a48a7f13f228fc4cc8c451236249c7b2856b06020b2c1649141089f2c5c2278bd1203d20a60c2810516ba2dbc54f86cb2746245c5ec9141201e07b418983e32266101c91e81bd19721d9c3c38c4a8dbb2a7c0828b6f06522b541978abb06622c0c18e82df16ba2d1c2fa81fb165243440c286dd029a019c28084f913864e8c48b8c11228220a420e8fe707b2420452a8b3905de2a7c0828b6f0d9629fc51f81cd0d421f343d58b170e322d9418092ec938716bc2d58b17218a2ce236eca9f020a1b745b742df820a2dbc54f80550a0a019c0a682df0dbb0cbc36e8aba85bf14140338149029a015438d810516e22d745b78a9f0d9617d477d91410c3a2ca48688a0d05361ec41568a3515aa077416f85a70b5619b44e18b3885bf3bec3e8898313123044622889f0ada1ffc0ff81a105be2aec1a582f6946b04145b78efb1c8e0cfc59c841d0b560f643e88aed130631143ff83851ed22aea506c055020a2dbc5b888291df6107c1df90d10e362a7c5ae89d306960cfc55d8ad51e160aec0ee873f141a2d92414c10516de2a7c18e833108462c0a375c105153e0cbc5b746dd863a0bc234fcad506522a7a34dc383242119de403869f019e1d621bdc37b11e5175e33b85c385922232214c84110b6221441d84291f61139e8998bf6893309a40a5806688c32cfc2fc8b20871b14f423084c2846b033436e41938bae2542082c193020a171c11a8c41140108d655d810501f62dac5ae8bfd0dc62d4c3388a9f035a064c58b86cd0b8e07545b88d571fde2c0c56a838d0bae08d444d895109aa1264510410589ce2aec88990d101f62dac5ae85d503262a7c74a8b53235206b43388eb912863fbc0828ad489cf324407d8b6b0baa310459481d516e2444c5a385f921a2064c58b8a9f16ba1b3459c91b708f6327c37191a91a6e2882268c71b0ffd03ee3cc80fb0fc617546aa8b9e86a320ec287434d82fa330a0c9c19315763e7437780fb0fc608762e88c631b21064e0c98f9d0dde03ec2e887e31d5e2b545b58e7116a62d7454f8b7125662dc41678e711ab1064e49c808d01f61f8c89f416580ca14148f941058576223207dcb6b16ca04144cc894721062aec07d8b1719d6059207dcb65020a26648418b6b0926254c5ae8d0b01f62ce20b2ca9f1ce221b45a9410583262d945b5810516a6059459485c7043a2aec3f38c071aae3e845819325153d08760b28b290b8e310463187e716d61f641a88a58820b3fbc0b28b290b8e064c3ea86eb0fce355c082419382ca2ca45b58b711052355c58141658ab22dac0b28c2316e22d1c86881931f2e08740c9855916ca2dac50a8b53069a2aec2688fef15aa0aec70444d1942a2dac0c9834d0dea2d747f79238869b2d943f3834d162e1bd48c28a58869b1f9c60386730ab229fc4fc8a3f092633cc225938f1286252c5e28c1d178e34942b5822f0466139c26585fb09a108763f386eb1fde29620c9cb6516d628540c98c0b16721a6c5a9871d043a28d20c9c55916ca2dac50a86b903262d4c38e834d1672170c37a8a3596ba40b458b45c396ca2d4c3398b6b0e3a2a7c7f78ad5176a3a342e88c6315750d362dd8fab1f461f6455d8ad506ae0aec65541938d361bac59c85c316b905962ac8a7f147e2d945b58a150e3e196c61987ff22262d1c86881651c3a1ae437586e916ba2a7c58b8679069a2544608895d146a294426584c7049e170c59c91b7126215b40c98cc68b873eac7d19238869b19e46a48d3516723e8c56a41658cb6059470e421d8ce64c8c2e88a9f275e1f7c3698abb06823a3456a41658ab2196c88990d1168e0ddc6198b5d02ca1bd410e8341069a48e210ec65b18660ddc2ac9113168e43440b286f50fee))) (q (q (ReplayFast.packedGroup 6 0x30d20cfc0b30f121e2c00987df0fd6017415e8827033e0fd41f48af9039625d461a85a4833f02cc2ba819f14b31e2c392cf5b0f12004c342c5bd1fad15d605987890f16004c3ef8701117a0e143fb82bd059e25d464c90df02fa0fcc0d08d65063a0cbc21082b520150fce3c58f5b0f1215d4009419f904e02cc3ef87eb00ba16943c4878b002605f47ad87eb101222f46228385057a0fcc7b883231e92067a1f9c78b03df3d6c37a419f9d0a1c0419182e3016a1724336857d0f5217d435181eb0ffd02ce3ef87eb1012017445e8385057a02cc0cf90f50b1e07bc4e183f312ea3a1434285a58232153c57943f38fee437c1f8c2ad213107be1fe88270e4a04620cfc7eb00ba03dc46c82bd077e0f941f783f124fa456400982310466142408c8121024645140cf41cb95f239e44ba419f8fee38cc0b1882721be072c5794163946e27c45c741199686209c57a40d9904e284a059c7df11b202cc2c783bf24fa08bc11991590c8a1fac02e80f7070a0af408c882701b203843da917707d214ec2d2411992ba236451b89f116862b445ac8e330242048c7028e870e56034206cc0b30b1e191402e88bd059e209c070917707d21694627853b056a103c3368be50dfa37ac33585b102c62ec2059c7df0e021fac02e80f711b222f41c282bd016625d4479867f0d0232645ac80d9165d02ce4048e850fd622f41c282bd01661a14597854f167902ce4048e850fbe1c0402e88d9117a31141c287f7057a0b3c1af83b716fe2f7417181a1016a296440b83bf24fa45641158119233217d484387ff07e609bc6b581eb02da0ac4353845d03de067c0594a5990123a147ad85c90afa195482d9086946b209c59a46858b223d6c8eb86550cb219742be868520a9164640b800f189e14ec159840f210e19aa06ccacb13ca28ac1918bdd05c6068435186b90dca3b3c58687d11302324c06c8629102e0efc8ac8b3d0c5e18ac80e40d98b223acc06c8592941b1fac4e1c72516851f7e02e87df0fd225de9be8b608fbf1fac02e80f711b222f46228385057a1f7c3f481eb167e28bc4f48b4b12ee1ffc5ee85fd0bfe06bc42d856319311f7e02e88bd070a1f7c0d08d650fd225de0c282cf16c20cbc191900b159a0f944a047df8fbe0fa41f380131eb6313c29d87890566103c3da866b0cda421c37286a702c7058c27b84350a551f7e3fb87df22ee483440b878912ee15d635386a302fa4e9c3f587ab0f52435c335866d0aea4ea23efc6451eb61e2c8eb82ad0a86195432c865d08421edc18e86b90d4e1fac02e843d0fd22d8459f8b3116aa2c3c2a785ad1edd1f563738fe88e4b2cd40e58b588deb0cfc1f29177102e1e248ce445391b238cc38484528ac71774721818b23d1114e702836e80bb023402e41cb8a9e25d2080c25921c2270a02ec4530396040402e82bd0b8e04145a987d50de21bd41c58b5d1b0e37ca229c1cb0202017462283850baa02345a98105168e2ca42fc87ff0e5e3aec5b541cb820201743f58b53039631645ae91130ce2171c2bd890f0fa904062ea87d502021b8c32d410180ba0404046810482030d5c6ee405da046017440e810108a624f457b445380ba207408085c7117a4c745448a090642382c55f41019aae0176889881d0ac6017459d8af51c3a1b8c229405d8ac6207402e8af1163a45f4977405d903a206c01583850a9217e415e872515ee22f4608810115920d0402e8b0b263a01242ea8e6f1e7a2cb405a85a91c4904061ac902f263a01245498101064236aa392cc45070a1ffc38d88bd18221b8c35086a3087a06842b58d650b4e0c743ef4563988a0e143fb856313ca2c7c5158b3d179a467c3ff86878e4a1cd439b80f711b222f41c282bd1bfa3d5c33a86871c0a484474d90628ac720741c282bd103619c44798d971cf2283458d8b410ac63f4c2dd90028ac722f462c81ad0d82158c1734a0d9b2e22f41c282bd059e152459185bb2006492c5468d6505ce0c8405a8e4715851a1618e8daa81ef03dc53b868514a627f640e87388d0b1a1452d80f71aae29da4ddca7312c7206c39cc08d14fd03de45e8385057a03dc05a82e3065a294c40c882514fe20a453940f7870a31144b18a63009e012c035806d009a01a439c92f30d0a296c15e896511e6153c52f8f7f0bea1ffc07b88190fd229fa4b2c67114d5258e2ec8a0c8e731ce4506490188f61dcc48047398e72209453947398e72209c52947398e72153c52f868514b616c445e8385057a258c4b280b51efe15fc84384630566206453f8645189e31f42ce49658b620b8c19783231486221c52549638b621d443ae908703062064334864514fd1ce63428a5b00da01ac034804f0096013445e8c45070a0af447987390ffe206441388250bea29fc5298a7310522f7417181a1016a13bc7bf89350e7e1ac433c8a6a926b295c52f85ad0d461ae43e88bff20d91ce615e88f30d0627f4036806b00d2013c4dd804b009a236445e8385104e20644128a5314fe29cc4148bdd031a39046d689750e72258c4518935106920a619783231486292c3e7c2b507ca4262342cc45070a0af451a87ff14b229dc40c882523c21524479868514ce20a4533854911e629cc4fe806d00d601a402789bb0096013460886e514ae39042d78dad12ea19f474c873910762592342c8bd0d0a1f3c754482994b2) (ReplayFast.packedGroup 6 0x18b45c78dad114a1424761868722b21ffc2f284e91c0913461c28c4500ba146440c8b670fee07cc0e781ad169e06148078b7f004603dc15e82cf06be2e2c0248b8f0a761f7c26882b30b9233ba5c7c185201e44cc0099099083a038c1598f4d02192e2e0c287f70ba6234c7b39133213210741598f4a96ff3bdc024901f0dca234c51ac6470025240636686791201283639f80f293c71c6c3514875964a06b40d48a3700463114751837b1686181478487ff166a2ee476641018046210442d8101110a20ec4798555024d1a1e02e8a37039e008c07b88d9070a0af42ff85fd096a0dac8f4824d1c2112d62fe85ff00ba28dc0e780f7057a177409184b515361b9c5a78b59035e4a1a25aca3700463a8c1bdcdad16b1073e0e784ab00ba0af41c288bd1aca0b9c05a84b506f62dbc51b911100420c7407b88f1188a30440c286871536273c1908ad11c8e403c0718b350026142443a8b250a8e23cc268800b0dca2d0c6188b1316b2270c31685e50ffe16a433d867d09d237d426744d1966a2c942a388f30a7628dc6228c110fbe0acc4698b130b52024c2688dd30bea45ec3ff8b430e36067c3da878516c1134629d863d0a5230c426848d38a76407c7ef85290bea134626887b490eb14ec2e48f3d20ca012429284630dca12e2343c4ab00ba44440c281cf057a0e1445e8d6505ce02d425a837b146e008418e80f711b2311415a86e712821f7c1df927d22b204c404e86590026315c14b8bab268a1edc5b0871b045e08cc3ff83ed21aa2c921f6c0210c0215841f6885a8cb306144a08a37188a30440a9817102da407c8668b130b4e17242de8b25166a151c4798093032a196478f883a8cb3220c42d812704a217e43ff41cf8956017415e8385117a359417380b5096a0dec5b78a372222008418e80f711b2304462c82cf06be2d3c32c8ad107ee0c84098809d15360ad40c28421042e073c0a9817102da407c86685a70b9216f4592932d166a151c67488f31eae17e433a8df8839f061415a842113a62d3c0098c57052e33547498b13169e02d401086870ab2172405f8877039e1ae43488449202d073e11087b7039e015400c89e30b051a1e5898b4f164a4cb45eb86950d72455a32cc2bd00ba12ac1c288bd1aca0b9c05a84b506f62d3c51b911100420c746228c1118b219640c28e47201e273c07180130a76234c43a86b90bea406c3ff8b610e361e1c799917b210e1a1a4e7c10d0222174c02448d380ba12ac45e82bd070a0b9c05a91111aca12d41bd8b4f1c8e28dc010831d188a304429d87df056621d42fa917b210e1ffc343cb43164a365c3434875830a3f7c337866b0b4e172431e8b25265a365c618856a8fbf06142d289d28cb301742559111096a0ad40f982f9057a0e1445e8d6505ce02d41bd8a3707fa008418e88d918b2158c0c289d306660efc89988d311aa45642d288750262027435c86f3017e3ea45eb8b1286f7444418e82cf065e206480591b3056a391c2b1818513a644cc2d2800b0dce361c1bd8b528b4b14ec6e687bd1b9e3b6a2bac2cf065e402c1919025157d158e15a9098896b12ac02e84b48a3312ac02e87f70f324502255c05d0fee02cc89a805d016611846228385057a12ac506856289572d9c3f586450fd22d8438f87ff0bea30c42d8859d230615ec25585192219158e3f48b6088c302cc23088251c29118605987f7059e0d7c4128461063a0cbc1918a99159e0f940c2909917be107488b82af21720ef47ad801321ea13ee0a7851d0cd511863f580b3070a31144128b4113da03dc46c88bd0fee0af45ee82e308c21ffc2fe85ff09f6216c126836f0bba25d495f44fb81661fac5a085f9164617d44f68a33016a0af446c856311e619cc5a684ef030a17246ea8fb709f6160a230c0b3070a20944f68a330fd62d0445e82bd05c602d438080f70fee1cac8b8819f11e6153c2a48b33164616c42778453830a100a1f6ced911e5072e82a8f5a833f1a04396845281671fac02e8c45070a02cc38d87ff0bea067c1f684610232153c0e58a350b49036606c8a3688c30fb40cf8c45070a02cc38d87ff0bea1fac404805d0fee0af4167835f08c219147ad878b07ce0ab432c87bd0fbe0c742ba8b430a9e2cd23efc41b225a051a2bac6b90f821c6c45e8c5905c602d42be85811e7210f434c868f16162cb48918b3a88c30fb4622838501661c6c3ff85f522ee1f7c09fd177027d0fb60cf8c45070a02cc38d87ff0bea1fac404805d0fee3a146188645104e0fb48bb8461027f1e2409f8c1888c31fac3fb8c45070a02cc38d87ff179a0174618882707da20240cf8e850c8a17d42c7800f0a76374a0cfc2bd016623cc62283850e361ffc3f587f7033e2f3433c867108c21cfc58e85f91675067e15e80b30aea23cc413805d188a0e1438d87ff033e17d45bf89cf22ee1f7e40b83e90fbd273e7ad8659139e172433749cf9fd6060c3ae8d6c8cb33d6c1f384ff0f62196432e89ce96ff2be433c867112ee1cfc57b49cfa706019c4e7857c8fbf004c29d85c90cc915d615e805d188a0e1438d87ff0bea1fac61881cb16b2270c5b088f30e7e19c45a741cb8c8a16c47be91830b3a364c2bd419f8bea1e0c3c4878b0f4a3d6c009866b02ee1d7464c40b38fd6017415e87df0166067c5ac89c312ea1fac5a187890f16004c2a48b2501ca)) (q (ReplayFast.packedGroup 6 0x129c5ff87d0824f2dc472e9348820b3b7c0eb8c6b0a261142080c17d0cc634ba07bc2af00cd02fe0339087130902a60548ceb020902a605486df020902a6082931d262d028e3ae8751243501761c282bd188a22f446c80f700ba12ac0e7802301522dbc51f80bf153e1bac88281a305c62d4c05a8101014636ec7328131016e1ffc594836b23d23afc0c285c909de09f47888b1700922d1c0878f3d16ba034c56a8dad1b3e07741e6883b119a147c4538955051a1aca051c101117a0e1415e84ab015202fc37582e3016a01745b78a9f220a2d4c0e781a31caa14645b58a3f0046068407b88f111b2311460881270146217c42d88a910ee390c47981350ffe17d42fc8b2909de2c5c7bf86e1167216b43e889811926189405a8f7f167228fc01182bd1c663a8c9178eb2826b067c76640a38bb21bac17180b5096617f43ff871b0e5613a45b280a3165243442f2856b0c5216bc80f8b1681471bac54f84ef1d7e2c5c02486a708ba06142e4810f1e7a034c6cf88d1131a1f442d68b390afa244c07290d50c3a08f43c382b301461eec28b8436824f22f41c282bd095602a405f86eb05c602d402e8b6f153e44145a9851916d6073c0d08c45168e049c09a87ff0c0246b459441358e5628345b24127895602a445e805d16de02fc54f910516a62d1c0058385039e068462288cf039e008c45e84ab00ba02a45b780bf153e395407b8cfd070a0af437582e3034628fc3028e4b017223cc7688ea2820301742559110817f12ac02e9111095614640548b6b056a02fc02e8b6f039e03dc46c82bd059e049c18e91b30ac644cc1df87df24fa4564005818b049a2d1c0918100824f12ac28c80a916d6049c5a986e7070a073c0d088bd057a0b8c09a8b17016a0ad405f81f3004603dc46c8c11030a0d5481287df04420efc62b927d02da062c12681110366169c2e485bd112a2ca4742809310bd049e25580a9070a073c0d0805d16de14645b588bd057a0b8c09a8b17024e027405a82b5017e03dc0d781a70daa04040c28355204a1f7c11083bf18ae44cc0e9816d15aa044418285a7108904d615a86f31d59049e1c282bd095614640548b6b11b20dac08ec3bf204904060f98a3f0046316435c800b0dce1bcc5a38b53162e2d744198dad08922e6a079c5c51ecd02fe255851901522dac02e88d9117a0e1415e9111056a02fc171813112760daa05fc4ab0a3202a45b5805d22220ad45b788d9059e0c748d98563077e44cc8ac87df023e002c5a340a98956017488881cf0046068428c805d01ee23646228c11070a1fdc15e82cf06be20645b38185017e2a6c15a83551282274c1df912d24fa45640c5824d01e604045a781b30dce223c44a87df04423ab462b8171023a217c25981270152048c5a19293164a18042b84127830a250415a83550dce08843ef8c5702a6220451b883506f6049a08eca37025e047408f875d106a2d0c354842508ce18240db410191b2017428c8b67030a2a6c4a083bf22b231141c287f70d0606a40808135023e1ffc5a187ef265106a646c83bf22b2017415e80a91cf5040607981cf11b2017428c8b67030a2a6c4a083bf24fa09340c59159095628dc07b8c4518220e1415e835f03520a4c0a9817102021ffc2fa86692442169c188938b1649040639a8100862317242de92508527061454d894105260d5415a8a3718ae0fec3ef8b590622002c1098833022a3bdc47985c91b2d03ce0e788d900ba14645b38185153625041df927d049a062c8ac84ab0342008c07b8385057a0d7c05a8131013a03cc5a781a905260fb4188939687db2d3c51b8c11187243342d385c90b7a2c949968b3519d2151c3008f9f11e506a602e8a9b06aa073c0d0851916ce0ad451b80f7188a31641c282bd1d26088458986b900162d645a18833024212d422481010ffd03ce04e8131016a06144a08355056a1b9c32c87df18ae088205fc05d0a32206451b81cf004603dc47888d9117a31146088385057a06b40d481a309a20c7419f82e315a202d41fb83cf0262027493e8687162602fc2d385c90b7a2c9459a85470126210442f8cfd1d46221445484e1085a3cbc45280730bf2049a05fc1f3070a311447880f700ba14640e781a1004620640d681a9117a0af4268831d05c602d446c833f15a20fdc09883cf24fa1a1c0248b13045602745b38b4f03460614608810f07da2d8439f80bf0ab21fbc5a18c310ffe3b3427480f290e714ec83240f389ca152404985e50b5218a459a80e50f0e10e42ce40bf8e7e28dc05f80f310e62d0c1bd883487db02d40d181a9146e311443a87ff0bea0fb47534875946e1cac38488751a8e23ca467c9e30ffd22960d181a9146e008c60888750b52340a343cb4f030a2d9c51b8543203e174c37288d31ece13bc31485f50ffe1c6c3df82ad0566004c8bd86471686365c2f28cd909d23b32268c05d039e146440c8b6703e606b45a7818501ee236445e8c4518220e1415e84d115a20fdc19082e3016a04c404e89cf01a6386c46788af0d0e150c80f85d30dca234c7b383511e751a1e0f989cf01a628dc0118b130092045c2d385c90b7a2c9459a85471eaa024c75144d180ba073c28c881916ce1fdc0f981ad169e068c0d48185146e008c07b88f111b231141c282bd059e0d7c8078b7f166a134400586e5168601245ac89c30a9e) (ReplayFast.packedGroup 6 0xf042558a7e905311ec53545198b923a2226fc4df14fe20a428c8a729053137c53f808f14861b7c13eca53104e09f236fc6f30a8635e47ad8c5d1afa0ad43c4801302fa435c02a866a839f0ad40e745d1808e0d540c28c39200a05bc0b692cb2229137e0478a431042206440f8a5314f629cc006cd7d001a13463a989f2839f0d5474941b78bf233a20cfc3551e61062e0cf81cf036e297c268808f14860d0452b8a6b051a1b2423d818a8683061419e85d30dda30e40238dc709be038c1c68067029605349d080130a6e379433341cf836e297c268808f1486169c2d585ad14b6295c42586ed09be362a0dbc1b714f61b7c1f285d0836f01a4035804d00da012c0278e41039e291c3f087e50fc629fc53187e70d62293c33c82bd1052296c2a488f312a206dc1a08cf6836f13440478a43036e1b245398a570e9a35f2414c08f14861ce62d8888689a3134441481fc8dbf023c84e8a4289a313440478a4307ca44cc53f881f14e614ec2af86430a52297c62e85ad14ad1346026804f00d201ac036804b25e60a3436f804d009e01a4035806d00964bcc39c8a7f1306262448284d114d6073c52383d9149e017453d808f14860cf435e881f14e60ad4419875313f627cc6e84833a26614ec0478a43056a0f8c6be87bb247a295c8368bc30cb216742d88a5a89a31344414c08f0ac6290a39cc1cf148e0a34036806b00d2013c025804d0fda1f845278e4114f601744c192fe8dbf4bfc53546878a4a44ca32cc28d0116024422586d526621f42312c6d50fa104f619b813c8c0b071c25a428d863a023c521828d14960c8c1938a4714a606140fe82b5204a275c86083ab14f616ec2e8c81914fd16ee2a0905507d23d6c009866b0a0a49aa28cc82504f9145e3ab8f9289d31b9c63c44b18d9229aa149c3e522ea43d2146c31d039e291c1968a53030a023c52183ed14e60ad481289d3105244cc53f853b103229ec4f98753200e406433541cf851a294c0c281cf03fb0fb453941cf851a294c0478a43190631441d581ce836f1b0c53541a9819a29340e190d4811f07f453b84b1065e0ca41988a471496294c0db8a5f011e169c2d585ad0352296c52b823d03f5023e0db8a5f03fa29dc258833114a60c74047806900d60134036804b009e39040458091030a0a4c358890114ae174c40f881914e629ec270d0071ecd113e314901e852707f453b808f10321f8c53d41b783fa29dc258832914960cbc523831d011e07cc52a844f03320a4c0db44b1811e07f453b84e1096206da270c08f03fa29dc268c81f14e512c604781fd14ee12c44108a528963023c026806d009e01ac02580690962291c3f186b103fa29dc72087e7149e122c52587730fca298c3658335096a068473e889918122f6417581d306260efc40886290c5a43ec52f44b58756458a258c1fd14ee0b3c047806900d60134036804b009e390436581f31042294c3f287e30fce298c3588a4f057a122c52584b11cfa3c0c0d0874d0d461b940248ef7126912c6047806900d60134036804b009e39040fe8a770d96226c44c897517b2153c67b8a5f068311c4859427d8fc229ea0cfc28d14a5023e13e806900d60134036804b009e39040fe8a770d96023c523832f0682067c3e84341811e291c1a08a7314fe12c44c1419f83fa29dc0478a47104e294c1a08a7314fe01a4035804d00da012c0278e410d96067c19f8a4b09a2226c258c0b309571fb4527419f8b4e07f453b882714a606141a08a7314fe07cc82a8f5b203e419452b80490a7616b408a84b101ca297a047c1fd14ee209c529834b03fa29dc0f98a7f068229cc4138a530632292c194806900d60134036804b009e3904365808f03ba022c102889f13121f442d3818520aa3d6c80f8a570092067c08b4319866a1bd418c8f5a868307f41f68a7683fb07f453d81d514e612ac0468a7f03fa29ec1a08a5700d201ac026806d0096013c720808b012212d42d387e30b761ac44808a5e896b3abc52584b518c6291a25ac4b52226298c034806b009a01b4025804f1c82296c2a481fd14f6075453982bb1f8a1f8c53744b580d201ac026806d0096013c72081fd14f6075453986c7011a171c53f876d096a3abc3f18a6d14961ac452381dd09a22efc8b444b583fa29ec0ea8a7309570dec529434183fa29ec0ea8a73011a174453f8341148e318c4118a52868317440fe8a7b1ce21f6418e804d009e01a4035806d00964bcc72081d514e61b1c0d687e3095507f64dd89fd14a601a4035804d00da012c0278e41096a40bc52b86cd03fa39bc83641fd80d201ac026806d0096013c72089fd14a6420c523902f14ae1b34481890900ba213452784d114960d045fd83d906264bcc0e981fc89a301a4035804d00da012c0278e41011e022c190936a896b40bc52b84b51cde297a25ac5a91aae296a255c04d00da013c035804b00d21ac404780911cfa226c44e8c5912de406c53d81d514e6285438e87a088cf0fb453988211032294c53d84378c361d3487843ed904a207c13ec27d14f50dee411873886571b5c3e84293863a0cc417783ab14a50a36413828d14f5067e2d7819e851b208413ec7e114fd08f6860861908be160a0fec1ad011e022c0fe820106560cbc36c8a5314ee40bc52b41cf94fe06de40c8a7a835316ac0cfc0cd14b5062e0458091026b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb63648031006e241425384a30b5e10f42bd8a1a84fb09f403d8a1f06f7190c87d427d80f6287c2de897b0026207c4108a33142644cc1f841fd8a861b947b641038c8e4c2207dc1c706920ad43738fbd0452088407d911f242a4b6c081893e81f71b9c0e383a913dd01ee03d827d011a28fa03dc1fd01f6288c2a78033006e28dc36186c90d7a28cc50b8a2700f61d441bd8ef50b3216ac3148d5d14350dee0fe8a370d7a289c3618a3304fa28fc3658a0306f628ec03d874f124a0fb4503805d08cf1fb450743ed838e3eec1a480d880f70dec51d81fd0d7a289c3658a030d92285c3618a3304fa28fc07d8a2300f60fb47728a1a87db16142d58fad0bf224946088ce9087a1aa40e38a07104e01745098a0f1fd20ad41ef81cf0f124dcc728437b84fa1f8451f427d81f6288c2a78035006600dc3168599125225546298a2f04fa28dc146c81906f509f601b803501f6288c2a780330c5a1664494895518a628bc1bd807b103a387450941fd81f6288c2a7807b006a00c4019803704fa28dc0fe8599125224144aa8c6b0d661ad451386790ece28bc35586a1087a023451f876d14661ed429685430946285a13ec0fb1446153c03d8585051a286c2d58fad0c7e249433c8671182228bc513827d06f71f8c51d427d8b5620942fc8a3304fa33a2146c0fb1446153c01a8033006e0a3451f862d1032166451d89290fc625546298a2e851b0a341abc7e114750a363e4882501b228cc14680f3142d0a364128a3301f6288c2a7807b006200cc01b85ad100a18fc49486790ce224145178a27094a09f621e8ec881e706142e4901f0a8603cc7ad90bd210e062e1f3938281f703ec3f28a3a82c3207c51940fb81f628dc3f58819147d03ee03d8bfd222501ee01a80370d7201ec51b80fb144e19c4635895112ae3164457818b14661bbc50b8161143609f4511890f1d6109f603d8a37006e00d435c80fb144e31ac4ab88af0066153c2cc81fd8c5a0234054418b806e00d435c80fb144e31ac4ab88af00f628dc019808d147e206c51d87e5031503ee03d8a370dd2285c3718a330d7200d40198037011a03ec3b686b512ae22bc0b08a1b0256062e511854f0c5a16620b0c5850b523eb209ac135144e1ae401a803114061bec89484d5142626dc5054135944e19c435c803500621bbc3788a17140644a40d68bd71d5501ee35c8585006a00cc01b87c90016288c2a7818b0b4e16b42d58a17143601ec5138c6b12ae22bc2cc86290c5a28fc13e87c914661be44158a13030a0d542e89115055e338a03dc18b0b56286c2d68a170b4e058450386e50dda118c09a807a8317058450387c90016288c2a786b9006a00c401980371dea3ddc0c589290ce20cbc4828955144e280c35a86e70dda28cc50b879b094d05860b087c90016288c2a786b9006a00cc01b85a70b5a16ac50b8a1b03fa289c6358957115e166431481a90df209f62a180c720ca036451d41fd8b56286c2d68a170b4e118c5c041618f92002c511854f0d7200d401980371eee062c33c8671145e289c3f18a3b104a206406c8a33147e1b9c18c8a030652282a03dca330f92002c511854f0d7200d40188033006e05843768a17100a16b4494890512aa01ec253416194661f240058a230a9e1ae450186ff065e118c0c585a710960584353418b8fa234ac77a41618eb2209451d41358d72068409a8b81140d04d65018a33006a00c401b832f040622645ec8d4b103e28bc3f48a3e811f0b147ea408ba3862c1c2d78b1880db15044f9406b968207545a14069984e2cda027c6a5086a2f22026c6011bed012e0458a77011e290c09a8a7b03aa29cc1bd8a5306ae012c61f8a5e809701a4035804d00da012c0278e41011629dc09a8a7b03aa29cc1bd8a5302c229fc3f186b10cf2023c521932314ae1b143b687e514c624ac98d8a5a82c3022c0468a76826b022c53b808f1486258c98e8a72816727cc29e861f1fbd022e0458a7f07da29cc0b0827d011e290c048c2b5030a0d54812929b20aa1694450408b89be295c0458a5b0cb2299c1f68a7302c2023c52188211032294c53d82b50e9a31e44f9907d0d45022e0b0808f1486062c1f68a73011629fc410846714a60ad463c408b89be295c25884df14ae0a340458091016616b4414813481670fb45398a5f0b6202cc43a861b14f5062e0fe84df14ae0134027806900d601b402592f30daa062c525828d108a29ec40c8a7f23c21fb452782c312ca448c52f85b10167206453f87ed149e209c529818b1496023c5218c3501a621d430c8081148e02cc46484ab0b2d21d64b5857c908b137c52b804d009e01a4035806d00964bcc36a818b14960a343f2861b0fce298c3f18a4f0d620b0c339912314be26fc4b5884482c3137c52b804d009e01a4035806d0096023c52181fd0dce4bcc32c8a5b1c8219c43e4800b14c61ae40c58a4b051a21d453d88271032294c53f87ed149e0b0c8918a5f0c8a16c40b085910f5e419243ac4df14ae0134027806900d601b4025808f148607f437392f30cb2296c3e4800b14c61ae40c587e1108b29fc410884514a519662d78658908b023c52182b500d201ac026806d0096013c72092f30ce2295c52587e30fce1ac45278773058624c452f85b1030a4a6c41989f290834d1488a48338c323cfa255c3bf011e290c8128a530792) (q (ReplayFast.packedGroup 6 0x25ae3a786a892d327e44f2877313d125965b08ab306462b3203fc07f16c1239e18b831503a6239a4b1c3e5102d24fe0b0888c92771cb439584de926b37ac54d92bd15a1243e0e08c8092172604649898912aa24267ff859492031ac432c48858df22212474cdaf163d239e1df808e80d7208c03548d3903a02a2467c6ab09bd22c62258bd70d1e09640d841638c9e137a047cd33059900c6018808e8097012c0b144298062012c214450f8062012c28748a9809600c47c548a58062012c743458b809600c42c543018062012c18047d78062012c3eb40798062012c03c40ff8062012c07f48a1809625fa44ec04b00623092443c04b00623a8a28fc0310096147a218c031009610c201ec031009600f235dc04b00621aea43ac0310096331a13bc04b006209da431c03100963e22014c04b00511dc602587708363012c0d841ab8062012c0d5485f80964dda42dc04b00624cea0b3c04b02cd213e025935e908b00c468b473b80961cea41fc031107d181e02586069087012c0188e62907b00c48954639809600c431c44eb809600c4275483b809600c46814839809600c489048378062012c70248358062012c5dd4255809600c412a482b8062012c6fd48298062390a02dc0310096016a3fac031009625c2016c04b006200b23eec04b1c5d1f6e0188e8a8f3700c472546ff8062012c76146fb809600c470840078062001a37cc03110791bc601888368dd300c40258e228d6300c441d46ab806220d2352c03100962e3232cc0310096213a327c04b0062218a31fc0310096210a03ac031009601d2308c04b10bd014e02580528a73012c42d44e1809620e226fc04b19f912ae0258d40894f00c40258cd888cf012c5c844538c3a032c2be44398d9a321a1ebd3271c762a4a12fcb4f164a2d64338854904bd0f2638c84f908710c2e54d8b4f16b24b7c5b042fd8f16163a16fc7bb0be209ca15bc5c90b050a36843897d211109d684385c5130d099e8438f7e84bf2ba457f8a9b25c22b420b0d20315d1040e37984b880df0d2c0b0807b00de1f248fb81610f92040a03dc1850b8201ec7b3410380de06142e0890b03ca0d2c08182df00f6450415b8be50a7a430211ec17901ca0442102d0c700cd0746489811082c301bc0e887eb040a08f46cb834b02c20614101825f25860b0c47987e9258219e495f425f872a39ca0b0c34b03ca05840e8823d1306080c12f87d1257e1b0c308425fa0e22094129d2cd166508f62e680cd047a45420e8c06f0f92450403781d10a7a3f7c27c85050c3217d42e98185223219b40328267040a05840f2834b05fa1fd43e682530d720c2c38c825f051a0bca129c34b04a617d403785d3030a079425c8f45148238fc0888019016a09d440c8345966e0424593430b8f0e1eac0b8842085fb0d2c129806f03a214f40c285d30cda3f7c28286190bea05841ca841d07ba004c29487b50d720bc4146c0b5051a0424593881916510a3659c8819166d07462e990c122a2099c0c281d11ece0b7c93042678f92099c80f91d084cf0d2c3e4863d0c82004c8e982538ba606142a183511ecd01be2e9806e82c3058419482058ba601bc569834b0409080e0c28202840b061440c882515aa2b3c101c1cb203d05860f280de826b108c13382b6820706141a5866902063f7c321853d0026430417e40d98c8a19a203dc54320ca0d44038c643146901be0c281e5069613843994037830a4aea01ac2b3179500ce18c879c806328ac03d8a1f006600c435c8c0a806301ec50f8033006a00dc01886790ce228bc513806f0d6a1fa451f876d1af628ca018c03300f6287c01a803121ce25444ac8c59109a01bc513807101b2280c09a91290fb6284a06cc07121ce01bc513895911a2255c483803300f6287c0b087dd01b2285a0b0c31d068a25a206cc07b143e00cc018803718861f6450d85a71d1d01c60198a0700f6324450f406f80f6287c019806f1922281a037c95911a200cc0378a0b12d20c741908d9b140501be019807b1cda287a019ca3700f6287c01a803702c228fc146879901b20ff43f48a2f0cf20f242298a0b00de280c1aa82b5006623344aa86b70d661d9c35c86c90d7a3fa43de8db3142e289c3a68539001e051a019ca0b006a00cc18482c308cd01be0388035006201bc01986cb21ce256442688d1040a080c12981751162239c185830905860f5a229c33f07ca38a21e4c07b143e0f245018329065e282c4748a06879301ec50f87e9145e19e43f58a2306ae282c1918a070fda07943f080fb141e285c51d8a2703d64cd41618bcf21ce286c4a890ff18b210f4514435781ce0f2437a40d9946e058451f80d906ad0fb632691d4851b058451f828d14650f26678864e851b20941ab427d8b7a114a0b0c16104fa282c01a8033006e0fb425386c90d961af450b8a03144e011c25583c9061623344aa8c53051a28ba1e4c3bf0792409450944ab94160c7419192e9140d129e01a8033094e12aa258c395185d129e01a8031006e227c4aa8c5318d61ad45178a270ece1cfc3dd87b505361b9c501832904090fb603d8a1f0b7a09f45058035006200dc2968543142e1b24258889f120a25541f684a70946314c63585af087a28bc5138a1b0e7e43fc84386a7140e397c0d083230406280a258ca0b006a00cc255c8cd2096283c40c87e71475) (ReplayFast.packedGroup 6 0x924159831d06960cfc4dc841f0022381c5658d29077e0aec21647a38f46201c3e489f28f471e8c8a581d51c1e20244fd83af0cb64ad47f09307247e381c19780108f4720248a587a30f9227cc403874d1c261c6c95b806702fe48fc5aa81d51c1e196c0058fe1260e19a43378e071f66146c3d882bb09ce2b2a3e4d14b030a002c79f47a3a2961d9c15a83550f4627cc3a985410f7500468a581d51c1e1d9c404818500161cc44dc8d291306260462c8b9700223cfc878871b0e9a384c6b68cf4802306148a587730c3e2f2c80389f305660d2c19f841f1c0e2b341df80108e63150c7b386e3a6022f2a216c80912d2260c4c08b97085a2c7c59e85af031a3e32216c77317522b320c6cc110f82457c2b5856d085a111c51786810cfa2d52005d14b0ece002c5e5865f2601002e2de85d30b4e452c32d818503aa383c40489690ece1b8c27287530a82201c8288f930f7619ac1bb839b0d72002c70382b50c524a346cb923f057a0cbc3e88983130222f46fe8c931aca0b8c72a818d22be491c33f8a2e8dc720242e989b90b4e452c0ea8e0f13e643c438d874d1c2635b45d98fe11c0e4ad491f832f035a34043e8465b830a186c2e48833256e42fc2be4615a29618844fd45d580164d5430a435992b2167c4688a448327064c706835883270234054835b15f20d642e38abf0baa2a2432d893d12722bdc65f8a0f0ff6325c40681928bab0d642e3808d01523aec88d435b811a234a1acc08d01523f04015c359011a02a440d8f970dc600aa1acd08306b60234054881d06b21fdc2ac9113197e01ac2a485d50e623f3c5778af715122be48198671035a2bcc5eb8943111a0aec73693188e633554552435b86b64c7404680a910360d645888b4d246e40cc61f930a8ddf026c18346d980ca47fa2dfc17b01c60452266c0130a76190c8dc43c7802e244a1c5c44b0db228921acc08d015224e48114347823e02f4190c6f910f104964778f34813b1fdc398408f813a04c40924069811e01a218fc1c9179509565e2888d0e221c4c164821d8996131c11788ce83db1bc437f8810811f17543ec8359063a3fbc04681d51f4200ac05487e70fc6301c51e8823011d04ae3f18afa81df1c7443680591286153c2aa855717b22f146378edf01a207b2057c8c5175e3be2047cafb15fa2afc57c8a8905860f1a034c255127203bc593808d00d20954889806b0a9216fc5b4812b16a2364492a8fab16b62a748ec8ab9011e3abc569408f8ce2077464e82bb11e61332034c0ef2226095418f9323011a0c7c5b88069015e08741ac8b6902562ddc0468b7116a22d6c5c2808f077e06143e48f23084108760578255063e0d64077808d043a2ae45b4812b16ee2dc403490ed16a22d6c5c2867118d2023c4a883bf11e60c4c15d8ad2815f074c12a831f06b203bc046821d15722a745b8806921da04ac5a88b5b170a19c40ee8ad3062642c41df80af180d0956841838b04aa04ac5a8804923b239b459b8b1501de2c9c2d48255068e0234190806b025648c45b885d5234215244a186ef12950e2e046832100d62c540778b2702562d445b88b5b0ce21afc98e8b8512560e2c59b46ef992630747fb8ca50add0c86077911284ab1754569812b01de2c9c918808d16a22dc45ad911300d615243778a9d04aa328455c425583ba19c41908d8d04a91bbe58a80ef164e1bbc2d48b37263a0e2a377cad311f62a743778ab9181e41dc18f46ef81de2c9c046911300d615240958b5116b619c45b89231162a27d415d86ef11e64a2444689510bee250c98e91a116d206bc0d3899708ea28ba47dc0ef164e0234889806b0a9204ac5a88b5b0ce22dc4569923103e607746508ab9229a0c846c646ef81de2c9c0958b5116b6444c338806b0a923c6a0c9c671032634d2077d31b1c1a03ba2e7c525062e05c462b45b5a10e160a077cd5717fa173c04685b514020d4c07745b596022a745698b5b03ba02345b8812b16a22ae46c889950dde263c58a412b8b6a0c7c0958d57164d04ae0468e1d0dc62e147388b1516b6372454e86cd11f649b40958b7100d22cdc922892912aa1ad40ee8fef15a504ae889812b17f923ee6bd8e71071507b637888fa833306640f64a379e42107251ac74f25e128ce03390c1029a0bc2517c0b90176233a515c64f1275289e5f6895105fe31aa3eed2fd0fb9288e4c189811b5a2e5c0b3403d8d9600f43e84a1f834e0b8247bc913022514fe5778821162d14c63e182bf05821a4c00388f688ab1bcc29f84c2844b1d9c63741e7808e0d0c2988067198a115411281e7250a3d72112c22504c6089a298c45f0a62130a50dcb4315ea04644108b45142f1f845a34a158de632c2509ca09181a2f82507c671112f0c84789434d8f7614ec2a0834d00251f260c28f7480d70234054889715ea1f24507806b1689283e04680a91e02225e3e48fcf1685078e32c889703c524263e28bd919262422506d1692291282e8b790a2940f11ec4304a038ea6201a2c5c231045e162a4fec8fd0cb107c60428083091a00640f849e382e240e21e3c3c7231d270e1a79100937708cc41b496b819a0d3c0e382f290cf11944b546978d2e45921f7c3ef10cd26de358850e930f033c93a8066930b16844bfc0d31c3525f60658150839b09ac00c81cc92e3117c76a496f8b622cda03fca1500fd))) (q (q (ReplayFast.packedGroup 6 0x16b45a3858f165514561448b4109a2150c584806b148e2d0a268c37708c22d1408c8289168207bc0358b4307722ab4268871b00aa145459d875d03060e643378adf0b4e01744c188190fa22d1c35c884b0f7914561448b4103de14548128a908a2b11845a2811900d62d0c1dc8aad0dae06b428a89830fa219762d38dd489a30a245a08461168a07bc0358b430f760ab487a8a4488c30a245a081ef080e134459d8efd0e9a41443728b0908c227cc40185410f761054156866f214201c45958b3d0c5201ac5a185c91b2e349a230c74d08c2299a268c1ef05122d0420384d111a6118432e87b1083d234e2688289168207bc0358b4307722ab437188070e361d044fd8b3f030619cc20e841f0cde0c7415a85a7152217be19586d7035a3402268c289168201ac5a183b9155a0ddc1cd89f315be187c2a087530f6a1eec35c82b5082a2a44337832f035a169c2f74407880e27cc30f85410ea619ac20a87ba880f101c23089fb0f6236c2230c54120a243c43d99258880f1b8c4038d9913f50a265218b4500d62d0c40f8a1681ef27cc5fa841b030603da0f7c06b16860ee4556828903de0c8c1978b45158e2a441f29133168e101c531440d8c422f2c30f83ad1a35101e15a853b0f760fa626892b4851301ac5a183e9168e10341f48b4705120efc0358b43080e11845a087bb0f7a1b8c3a089fb0d722cfc0c18d990cde18a42d387d1130230248d18b3c88c30fa45358b46880f0fa45a383bf00d62d0c2039133158e11844f9854114c511865358b410cb61182330c61f09fe201a230cb1b07722ab415d806b1686150c58488d30b5e414435c87d113022e5c59e8ba9256a2a42205c3db1a41101e0358b430a76298a1f4c28907be0fa41f38f5b15be004c3f0806b16860ee45568b4508c2260c203840b0f7a1ae42af87d0880f01ac5a1853b104a2d02144c06b16860a24203866107d2004c29d8a6d96821f845364661968e101c0358b43081e1ecc3d890510819101e0358b43080e2d043308a6d904a2d12330d0a1081f29ac5a0440b94862d02203c40f080e0a240358b43056a2a442058f5b168e198459d840d14cf1b8c3a688068cc301ac5a183b9155a06b436b8819168a1b8c403866f0e361d042d38b3f065619cc680440d90322d12205c2b51522103c205806b16860ee4556866d0cd619845a2840d148b20645a3440d877e258c1ef8ac715be35bc02e88c917522cf21dccb3d14da2d040358b4314ce20645a38319158e04641dc87670f161e0c3c48f5b167e003c009867902fa321454886cb1a6a25544c487d10b4e19b42a087ad2182435a1dcca6d168201ac5a18a6710322d1c18c8ac7023229fc1f483e714ee3d6c57a8a7b11a226341dc82b5081e2a4433686cb1f8d0ee60358b4314ce20645a383e71eb629b45a083e914ee0c6408c87f714de1eec3e885a7148a19942068b1b0c3a01541dc82ee95eb29b45a0806b1686299c40c8b4714fe0fa453b8319158e077454882b50dbe03ec53787bb16122cec38d867115ea232462c8cf514b62c6a57aca6d168201ac5a18a6710322d1c18c8ac703ba2a4407d8b3b0ce21b7c58483df15be0b0c007850907ce3d6c1f48a77077e04644ee8af523722caa57ac1670b5a11ec2a8890b92161f4253fca6d168201ac5a18a6710322d1c87a834b030a415253dc3bf07be37a456f4a778a76150400990c122ee0f9c156921c94e71cd42704a6f8d7229b45a08db32182275a536c06b168620945334a6b80d6207c5a14a67968a42840358b431fc2298e40f8b408a2f019c5e5851694bf14f47ef4a5b830a172441990c122a104660f7831d00d62d0c412881902322d045a38319158e0ca45488185204a0ad452bcc830b764302529c0491ded07be0f78aac83cf173437981e683df01ac5a18323158e0cbc548832d15ea06140358b43104a206488b8b4103de2d1a527c6ed1ec129361af8d88949743140374a478d922cf2522c06b168616bc0378b08948701ac4128b4294830f8420f414580c616c40a24a3f8d92352251dc6732245283e4138abe940319c4635828303c502360468ad113732094569499788821a3a046c9971aae2afc034808d25cd265e561802b00d1265672b857c931f27c455b83850ffe26644c988ab11ae15542ab836b24fa048411988a492d330f4892493d964a15244ba49398ffe44443f58c3091f739d429c48d38b5e1c6c3a0874d167e2cec36a8673201a1f4206cc5bd030a036243cc18506720e541ec841c86b70d6c034484b855a1e9c87a46dd830a0f9c1f480130a763d6c335866d1046172436e482387ce0fa4009840700aa49aa36ec6dd256a2a5236ec7eb07ce0fa4009853b1eb619ac3c486e30cda0f9456583df011a2d6436e850506522b8c5ad8627104605348468ab08dbb02345ac83e515960ca458f83e707d2004c29d8f5b0cda169c335878907be2b8c3f58b3d0f761ed48a984070d7219843e88b5b1306208c6088ab10dba3892411cb1f00ba260c2e98d2916191f261598cc285030aec14047a38a8617148eb8f5b1aba19b4159817d21b9185650887588bef173442541e783ce49cc00945d5819227ba216c4c70bee17920eac3551ba1004619a85410a7644cc87e400ba2961d9c40481d51c1e1e8c2fa86150baa277c0c2865b00164ad48288bcb200e4c1c398923f0d72) (ReplayFast.packedGroup 6 0x4cfc7774bf5a3fa29ea503c54f140d0d161a28a7697bf018c78648eb867e23aa004c5b7001121862a7886097a32e147794b6f9aee29b2540d247152128865b78a20817f171405f4a2f8dce4d82216c549085928560108a2e8aeb0cb42ba48878ba612e20b2c4fd02c9218e19c8a148047008c4434025804a218a0d8c023036121fe2e98da68c9b193443f45b38b662a025e6c335252921a602a886897930cdc7b04bc38b923e3a5dfc6f324e50a9603282a4949f0d3c52749718c4625c229fc53f14dd1d2e3a593808d0b191c3424bb389262eca5ded3ab14cd2eee9b48a6c976b4e145564b9d973a298a5d8d32b14ed2ebe8388a7697474b0c3d24b9fa57e298a5cdd21915212e469608a90971f4a0c53747918f2229625c6d28114d52e2e93787a4970b4a3c3d24b81a36602a25bfd17915212de67678a6296ef485c0544b739f5e29da5b7cd8101512db65bc8a7e81bf037c54d40e181c22ab25b3d00b15352d8665689f08be717cc03547418de649cc02385bf0a86372c00985270a4a1ed471587b90cca1d0450e4b59a1f601c40f48b4683cf1bcc93981e6969f2ae453b832d16012d1e0738343062d24e636186ae805700ac49c4b458056383a4b4c02b12d1263e015898e968700ac70b493d805624f24b2c02b12c92d060159346926b00ac49a46d180561b4249fc02b127d05860158160809700ac025431180560c424bbc02b12ed2cfe015918a861700ac1854b3d80563b1a0dcc02b03712cee0159046966b00ac61b420980560822367c02b0d9d2cae0158ba2964b00ac9964b1b80564ca2589c02b22492c260158e6695ff00ac93f4afd805649224edc02b13b52bd6015913495d300ac8a042458056091256fc02b23792166015885886bb00ac1ae4ad1805641fa563c02b1dd521c60158870956f00ac66a4a9b80562a6a4f8c02b13e12ab60158afe952300ac5b04a7f80562b4253dc02b16cd29de0158b6c94df00ac5894a6d80562cd2535c02b1649299e0158ab694c700ac5ac46f780561bda52cc02b169d1bf601586fc949b00ac5b94a47887a184a053c5e50bd6055c05340a59bde153c0528ea1115a22e42f3487f8912422a12fc02b04bd1be637c887e948b11141c38874948700ac86f8b58946f209c57b4a278de64d3250dc6f3008e174c7f94a17904e2bba4bfc6710a9e448c2d6847b12fd284e08f84de93bb228c3558f2f1ff1242e2d6847b121525fe4798a2691a700ac59a8b13164a40a45a743ed8b1e0fb43f5c78b0025079e02386f306861fac2a185d31eb616fc33686650986052428081e70c4d233e01589f115d22d84091811f0f051f662e690788cef0b0c7b9447988f219da2e3ca370841162e55a8a1316bd00ae7e7802a86b70f3423343538fd601aa0c9c7130b161c42034c12106d900ae034802b06b62bc42e381930fb20d4c5524215842a0a12448c0cb04cd141655a8b5f16662d347c28a988073141401c45938a9e3c542c9483b8a0a13e438c47a7857a048445592aa8f4b301c57440a981522dba3c1c4cb098e233a377c2b104dd027e04f86ee8b430ce41d98f691ec5158e24480128a2b0b043584461a6ca244a20ac6f11071103e19a831288134bfc35e831d193645a20aec15902ba39a2202c3a1130507be3278fd109d504fe44881b28233172419c823480d704640358a1a81333e640668fdb067207ec1348313046a026208cc13f168e04640358a6d168504fe207811983de04641dc813f16890ee63d287a70ea627ec4f986210306107c335829702e214a4009413f83de04643d3806b168620645a3878b0f123d6c009813f00aa435a08cc3b9168a01ac5a181191612150c2e990bd14890ee608c8b090a863f7c0358b4307722ab408c8b091afa2a44197854303de186c5e58b1b075a0acc3df86b90dca2cec59e84050fa216ac5958185203e145420f44058ce207bc3b3898912aa34d482c8ac682330ee4556806b1686118459d86d502322d1459e86710ac6101454881ad0812186c58d8bd7177a34a2204c3b9155a118459d8405152206b403584930dfa04645a2856316861b5440390f106ee0e6c2a08adf0f7e359420a88bd20be3cfa202d02508c204645a2840d100e0e6c87882b503de0a5c3c1840909a210142dd817107f510260f7846102322d142b18b3b07722ab40be84090f0e201c2d08b3e8f07118408c8b450ac62cec0f783b9155a44cc3c28529167e1684403840909a1158e1dc8aad00d62d0c191832f158e2a442b18185081a44cc80c84d08b4301ac5a186d513ba17d430d8bcb163609242d7844b0fa2260c62c8c111ca612f441d44d19b8243c208cc06b16862cec36a811888c301ac5a18a4708c22cfc0358b4307722ab408c8b450fc21f9c5a38adf167a13440c2865b163616bc3e8831d065e401c54890f109d30ad427444d183de1d9c1dc8aad00d62d0c4c4898112aa2e5c6a48cf7165611c4268832321662b1a28ac29700e113462de90b30b4225fc5634119823207bc0358b4309a21f4440c85ad168e296459544d180d62d0c1dc8aad1306017456f8819149911860f7806b16861f8c3c18a4516890a262a186e50f6907be2688461168a0a245a081ef00d62d0c40c8b4721ea0ab492944d188c22d141448b4103de0ee455684d10a86150458483a515be01744c18515023201ac5a187d11032)) (q (ReplayFast.packedGroup 6 0x2a440548afd168a2eda0d9ca910e3629fc23180c5130a0ed453b872b0e5a2ab434189f114ce276c5a082bb103a02a41a987ed0f4a0edc1e0805d1192217c53081a114c62c4c6c28a9b03be1b9c0e281b310ce019c44a812f0c21217e3d289f11176235c1b58369023e1c24119885f105224fa449c1b31126217a1dacaad0fc2186c7ee87e7015217242bd8ef908ca0ed40a583b3145e27bc5338a9b14c61ae49344985818a16d63778a770fc22cfa062c46308be29bc548871b018a1bbc53b87e10c3643c436980a908ca1a842bd86b90b4e16c45368a0714c5031623185c9018a018c0328d8a818b172438d8463018a117c4c286a704d212642da49859522298c33c8a6f14fe296c95a86a70d42299c54d893503421ae43d98a6d08f638e45ed47b3857606840c28e2d214e421c05a92cf05ca0efc45d8b97175110de33c847b17d903162e4846308ca117c38d8437018a02a44208c4f21ae1ecc009869d0f161eda420c2b3055a421c0338f5b030619a23d9cc4f21ae2bfc00983f3083e316c40b40c588ca298c5378a7f15222d1406292b515361b346a6895912aa23444d486a30f6621042bc91c114ce24d415d8ba9077e494a420c185083e19a41df8cf88f670acc3d990871852060c33740c59012119434e80c5056a1f545178ba1052e36c2062c69d03422024531846508ba29fc5488a9b0d9a07746a68959109a03143db8ba1052e494a062c29b056607fc033831d018a24d221bca9108c6117c53f84371686210221bc465086e29dc8608a67074a1e9402e89a515220d4c30480a914c625a691790a2908311941d2816114de29fc38d88410152298c4b486451eb629b43c58ffb130925a685e91150a7609a457f83f3102d2106232843714ee430453383a50f4a01744a888c902c20ddc5378a7f13e21c6c4b486290c5a29b442080d30b4611c45318c7d20ea149c4c2c7d51535210653f904b1c36074c18e89350dce0ad44204969879e1cac39689bb0ff2300a231c45f0e362c6c59e871f0cb6025636987e101523f7430d85c90af61f9c30d857d016a03343d2837714fe299c5a08d8f012a195c23488bb0a9e10d45cb898514d9117e38d85c508c62c6c52c871f0c363f743f385430af615f40a587a508be02fc87883b3216a2ab453389691535118e2e285f708c61bbc53b861b0af530de1f7881698671f347c8910e9863047c515c1211455309e6a28d691c6d309621e907298470f3c6bf4c1988ba1a82230c4610b3d259e3f687a48e7b014c4b3873c981f1ae46074125824a245a607cd4d14c503e607c8a7e98170c74714486b846621aa603c6730466069c435c1df10d5300e3bc87050ef63d445ffc36f06d2047c37d49bb902240f44d2855511b20dac4dd836897fb058481f409594ce29fc5a0809497f720a429c4835968a02a23bdc7790ef61c0c2f481638242047c0b140698e0a01a441a4bf791e22e1c26585e497d711fc2228b92970f23c44798f35059220da5acc11901151c7e5488a7b0e3a2962377ca910e3e29ea148c5fb004903ce0798aa514ce1f845ac42478cf21dd460141c58dce0ac40df87b7048e071437742478522091a2fbc5f70eba449a053c8f1074e25d41638783014d2d664138ab881e72e1c079848301e60f945ac8b7b87e2004a079ca6716f62e1c5d880f317d62a0c36f906097d7299c5bd8b87176239640794bb1a04a24d25bdc3e71eb6415c533818516ea2a9c5c3853b0cd6208c95a893515061b8407946bb930219ec6498bd90d752dd629b85d320c903ce5c38aa116ea2a0c0798983131226044aa8b9716f61fb48134b7b86a61fa45598a8317620efc5f58aab0a9e2dea5f5c7e91566163c3b3925b15612ec65d48ab081e7299c07987d096eb2dd45558645204a415c29d91b896eb40941a987e90dbe2a9c15a8a6707be415c81387890a76448c3de86e71d2103ce53385a715422dd455a8bb1155616ac2d68aa901e62a9a0c5c18b1eb52ec63f48ab30fda19142cf8aa30b3a034c2388ab1129f07744a7915c848324d41f382a904812e1e3f08bbc96f725d45584b758fc21e645de4b5987ca44c24bfc78912c50a4e2d390450906004c0c2939505250c965bd8a7f064a2a6a484c3550846052c08847419522298c0058bea8b9f039c5c385cf1c69195e15e92f882572d046f6812b16b22bca095cb411bda195c18e812b15de174c3a088a183ce2b42095cb411bda2be45528657096e2b1c5ba86c90b5a228409583530fd21f843f68afb16022b5c33c82bd00ba24c45f6892312a21dd43f7c15b000504ae32b8b4115f237b425b85ad0d922c0c3f78db912522b44581895519ee04aa450c54f0fe70d4c3f7c6d315a1000e359828303c6000c42744b788e242cc00d84b715e51f0e03890fa81df1da407744318f8610c2002c6c1000902b619a80ac80030afc00040a78f8a029a3f2c7c3121101e623d80788ca31524953462797622fda2ecc5d90ca1138e2ec862689bb176427141298bb21372035c12900d5135e26b806a8c831904035463d8c7a01aa31dc63b00d5183e307806a8c1b1834035460b8c1601aa304c60900d51b4e3f2806a8ba31fcc03544298fde01aa077c6d301dd00860108428820b1afc4bf4005800a04120dcc34f0371000600088a0807b0ca401e45cd8b9a17421f9c7e107e501e62d6807897ef) (ReplayFast.packedGroup 6 0x29b41f084630f4a0e941cd8b1b09d22d1454d8541030a32e4531866b14de1b34495860a88c70b3c1f8c0a722660f841af83f1030a0cfc84c900f0566004c1de80e31b8a05ca1f8c9f30a82187c6e943e1814e1c6c1f08b1b167a1f9c3d286d30c523f840c2833f0906299c803900f057a43c403880131e7e29b480c85a7062a034c2c940358a861b943e687bf006a43c21f0c0a708c61ae437386e514c6012423e83e107e111f6548867914de18a4053871b1eb601c40548a6d168a4654535847d002614ec31e85291e66281c843865c88fb190450385a7067e16fa231c0a70e360944899848316f5094629d85290f69070e35c86e514c638845374131855a0a543dd40a78262029c2e841b38566275a0abc6e7036504ce29d863d0cd5031640e8aac814f04c405387e714ed029e0628a6b0a9204c41af8a7f152227c438d81eb0dde1cb42fc81330152070c54d815704a224ec440847d08c6060c53181dd014e25441758c530d9a11c453785430f7e221c159930488c72a44062813114d607ac377872d026602a40e1825113e224ec4408157168a1c6c5488a7f06be15242fc80a9153611f44f88a6308c6077405383a512a246bc17586cd14de0a248a3879688fb27c46078a63014e2542128c1330152055c5a286ef03862a6c0628a6b152207ac3fb8549026229fc38d812f14c619e412880670a82061423186b90dca30ec53782bb1256299c5368395235e01c48dc44638a822a445318679153602a43df87b5055a43cc00985290a4e4e9c4438a6f0d9a24ac8dc8a6c84a304bc03282b309c60614128439d8a86231a128d2a519862e841a680130f5248f433541578266055a0ecc6e7056a05f463c8cc283871bbc0f586e7026604c40ab82b518f24aa20abc7f715a104ce3f68131818a29ac53f8a9113e21c6c3d28161038607640998a7702620d4c2a48a630cf222b445c815704a2096e15a8c4f15fe4092128ca6b06a6152454d8c3b0d9a096a0abc7750eee1c0c61890c282632a440998a770e561cb40b087a5018a29ac53f89f101520f3c09885f9073a1fec1ae413184a21e9453f80a9079e2a440998a770e561cb458d81d9038605840628a6b0e36298c5a2867912ea40f4446888b0f8e1fec3fc8951134a245c47083f706d2055c3858233046204c42c286390a221adc67b81dd153635f407d8a6f14ce118c21f849d142a15b2231c57108662852098c62914d627c45368635113a1384098856d0b520c3680f8a6e84a302a40998a771636070c0ec81610f4a03145358a7f15221c6c2a38a6d04a2298c23185470a9a1f041e789f10e361a9c35081a10d721b9c54d81dd181e282c4a889590ff62364468886b07ee0c343ed81571391118e054863b168a298c0b087a514fe2a4423186b90dce1a7454d8c23063a24d4177837186e24302231c63b0d4606149d3806705664b3c3db8297174109460628a6b0a8e29b431d825103850dc62a091b884a3060c30785bd0cd106ce6078a9a8267070c0ec81610f4a03145358a7f152206cc52c8b3d0da609442a4813284a30f3c22f41338f8e238439487270fee1e641fe89f104a20dc41b4813309c226b441842518fee1e641fe825108bf1f84054425b94de150c2e990bc84a31c1412d41b38fee070c0ec879907fa05843d280c514d629fc54889f10e361a0c3f086d3015215241e7847d030a09441cf84e509e613c487890070696299c0d9870904b740f4319863108bd06ce1e7854904b60dc409189f108c620c44af81b31355096e46d88dd123625842b880b908c5094638d824904b609445e5836909a22364314903a88fb1f8441a446393e21c5c418867f0d021aac4d5445f8462193c4d58830873f152439e85fb023e0e7446d893306e21c2c2f541d98f4a29fc0e186ef14ee1f8405483cf018a29ac369854914f605845488a630e8218a43168a6d0b7a1e7c0ec859c873b152473588ab0d021c2438388371f6906ce73581b311550d7646d89a70739070e0628a91155a070c5a0835d0e3e29ec3918721167e1a0c3d28a6706f229fc1e08a6b13e20d4c2a48a630cf24b8442b86571dd222ec05d81df11f629721aec1c31682299c3d28aad018a29ac548835d163629dc56883530a920174464872d0d060de453f83c113e236fc5318b130cf2077c42b8657117602ec4498a6086bb1b4c3d28aad0386299c1bc8b4114fe0f040b080c514d62a444f8871b0a920d745318679127a24fc3d3865711563ba44a888bb0176236c0f081df14ba0da40d082590e0a0e7c3938689142a137c356847d0c9d0e7e6448a5886bb031453585490f4a2ab453f8a911536298c12fc67925c1070e53f87a5155a0f040b080c514d62a444f8871b06ba2c6c52c8b3d0e3e1f8436987270e5202a42a488ab111a236c4d38917073a0ddc40385f51796097c53582b10386332417a8b251a590e761b583690242047c382823109be2044318864e86bb1e940628a6b15221c6c2da835d19162a6a1aeca7f155a298c33c92e10a921fca0d9c6810d5503160d98985018a118c38d845f02c20d740e4908724550d76645835d073a0e7c614445f952206cc38d8a7f08c603144c283b514ee2ab422f8a6f0c221e941bf896b14fe0f045318a9b064a2c4c36681dd11922edc46c90ee8c23298c5568a6f14fe322c54d83250d9a07743f68a6314fe)))) (q (q (ReplayFast.packedGroup 6 0x18a45358a6d0b6219920bbc53b010e201c3f087e707660ec41fc81770db209cc37e923d07e21eea0bbc53b066e0c4c18a820d247a05da106c53b041e09440bbc66b01fa1992085c71b00d22c6c40380a70fc204c408580130f2e05dc1d983b10a821eec3da82730436083c610816d062505de52c8a630e3604c458d8069100e042c05387e10f2e082c53786bf01522d14548867914ce05dc3f380bf0f4a1b4c6548a6c8417150c3dd87b504ca1bcc1394177814e2c6c3f0810b002602a45a2871b00d22a4452c880714c604c45378b250d7e0a1c10881770fce363a0bbc2650746019c1ff81770296082c1068f8284231c6c0988b1b00d2201c592828714b2298c53786bf14ce029c3f0810b0f2e004c0548b45152219e45d087bb0a820e8c3d283ff057a084410987c30b7e29b4188902a8217029c58d87e101522d1438d8069100e2964531813115220b7c0858b25050e0d740f4c1e907660cdc2a085f106250d760f4871b021629bc1ae87e707ff299c53586790f4a0af45a38295a64229b2143ca5914c62ab454d86fd0db20e8c1d987a51e86299a085c0830fc2150c2f882870f760a5408542878a8617c404187e1050e042e08586d3080e17621aec6c10d7e2a6c53782ab19910b7e0538b1b00d21c6c16f80bf900e16c44df857b029642cc63e80bf0a8612b498f42df96361f840548131155a1f9c3d283c50e361b4c034880706ee29b42a7922b0333299c15e8a9113e2296459e87270e5222ac1ae410b8cd6199408589c080d3029c03482df14c62a440cc80a90c1a04c455685f51796186c5358b4507fe18b41bd8a6c87ff19e412489f108fa0e7e2a483c510222694478842d17ed0b7e0cc839e84c718b4922419980d214ec0438131014e1c6c1a987e11eb61e2458d90f50f761ed414486e705be01942798263228a12bc24784dd0a5501a6098871b00d219540cc861b210e2b441ff8f5a854f1914568419980d21954053871b0332191403885f1073e2f2c15387bb052a101e073831a873f04c4568419980d219542fa8131155a06641a9860d06db0db405441999522298c33c8a6b14da151c3148131155a27c438d80bd015217645a290f30f6a1ae44958a6f0dca2c6c52c87270e521f9c3d283c517ee40ea05eca910cf229ac2a3862913e21c6c3f087ed1eb62c6c53b87a50f161cb4395828917ee29bc49285a919d901a6053871b00d20e7c05483ef102e1e2c00980bd0a0228d435386e70332038c18d40bd880e118c03480bd073e02a4053835309e60fbc40b878b0026019c0a190b88a23170c41f44f380ca0184271439f880e118c03480bd14ee04c4062436d903a29da05ec68314d629b42a385f502622ab43cc80a7152227c43fb87e10c1a2f2c30f87e7015209243d2862d078a16845338379057a0e7c279842d0e1224dc470836880d3101c535846314da151c2fa8131155a2a444f88b1b14b22cf43f0860d0e4e1ca4054862d09e61f9c3d283c517ee0af416582c9134a2044382877b126624dc48d88e1017a0db40348a12817b151c1be8539004a21dc05e857089e722ac49985e50e0640f41e2847d8fce1e92231d0fb014d101e09880a70e36186c8438b1b1c6e101a17ec3ef05f9101e2fb8a6f14ee2ab45488a6d07c20464533881d01521fb43d283b700ba07144a88a9b14c61b346a443e18ece2d1461b80a88263029c0988a6b07c2421c1599099026229ac1f0861b163617dc53780a70c3a186434b8a67152229dc39590870566092430489f10e360efc1f283d9226602a43d28dcd168a01741c282bd14c61ae4373895106ba19e44dd8a9b0d5a3b7c88e88ab0c66155c28f43e1826229ac1f092208387281c536413187c2029c09881c3030a19ac29d91331dfd070e0c281c317960acc0538131067e108a0e1ca77163604c41f080a70e36118c5378407038611f427987bf1742198c52044f3856a294a23ec6e714a5101e5488a630cf229b42d4847d080e1ae43738a9b09e61d9c3d5843912a242641f283d901521e94503805d0c16183c34b8a6689e7258c79980a9140e1276305860f00cd11f62a0853b0cc644cc89b841f15360acc3d686cd00ce258c3078a070151101e5318a6d08f616a42a38a910cf217d43df87b5056a0ab43b38a9b0d9a10e44a88957182222bc6748595087a034c354819908fa25fc0548407140e183a23ed1330635118e1f0901e882713042938ff282630f8405390fb0261070e1f2881707da45dc1ab83f303323ff2098c3e1026214ec0e18dd287e344e4291850683871c6c1f081310386029c4bf80a914da053c5318b45080e0fc44ef8b1a880f14ec6e687b5056a0acc2938a9b00ce182c280862d110e29bc366919487e3151c35c86e70dca2a6c53784391256254430583a521821e946fe8a6683872d0c548413195222d0c53681310a8e070a098ca6b14b629ac20387a5014e0f8453686f5015244cc53381310c360fc2098ca6714d6101c3d2871b014e0f8453686f5015244cc09890f107e104c6098912c880f0f841cb9114826344cc1fe840713e63d043cb854109a204c4209831287e32d145318b1b14ee17dc02e8a6f12a210e48128a9a8387029c0e187ed06320fc43d241c394da0f84053871b0152118c53383ab0022430458d8b451ba6157c0548a910c1618b40e18c790f6a0ab43cb44638152) (q (ReplayFast.packedGroup 6 0x18ec2a38a6c854f299c02e89a5124a2d0449a92b500aa00dc53789f10c52202c88a8669171a169c2de8311012629b47f684e111390a1e0a38ae9024a24d45a0831d0eb21d5c1d782870c424a6c15480131a2a05b461c82b8850f2d043ac817f075e0c7420e422d81ca06562e08dd8828f1f845a0812515fe24d418e8195056a1d3c0a341959682049457f8935063a0652113c0470dda26f20cac185084221a415480131eb64c2433584ff0571049638d806d126a2d042848125044e0d4c079832305761f8453b8649030a2dd4537826d222a2e342a485f9050e205c1df83df0f4a0e143ff89991326246c46b836b06d2048c09082a720ca46e42d38a6d1a3215ac04988ab087e065450a822d00950a9e29987e90ec10a1e324878d0a3a4b14335426d855e09b494d427380c2486a132c0470dda14dc2e98dc71bca36d2120c81f26cd089e09282270eb22ba2113cb41024a24d418e806315d2021c04289cb01ed049649a8b41063a0ad437387de811b0efc1e78419074a1e92036cb41126a0c74036808d159e0ad4373812515aa413410d874d0e9e051c1f387df0025086e15a8fe91b9a1faa092ca7f0436202449a808d159e2d0415a8a7f15420c742ba8185042a274a046ca7f011a1f84092421f9122362a0eac3970732362a036ca7f00da4d9c09281d50fc22b4a0eaca7f00da4d9c3fb808c80db01b449a8b41063a30ba036ca7f15422d040368acf159615d40c281d51702085410dc81915a508564f983af073627ec4ef8541042e17c475b84d083ab2d040c282411eb6003c29d88230cd501b603681d50f321bda036ca7f0f2201b49b389b9168227cc1cd902713be07545c78a7f168208542d385af16da2b0c716818522310856565867103aa2e3c53f86d5043608545dd421b959607545c7893503e611ec10d88f32056248c5f689510ede1fba10dca7f0a9e0d4c092421594fe2d0406c8125903e2e02036cacb168224d410a806d0249085649a8b41056a29fc5508ad30aea06142d2800f10322e02109c1151a7219a2107c849078d075649a8b4114fe084c18e81d5041e14f407b89b926cd084e0ea820f126a2d042e9831d042a084c5c04215968209047ad90648427174c0c28421055e2464108cbcb0cdd083e2e9831d126a011c5a08185022e32ec0b69005041e085425d82110c8601c462b82a92232084a10ac93516820c7429e853700260aa462b8213844e087c24c82148423174c0238667098212ec0a685790dda005c2a2420f926a011c2e9831d1682061465d816d200a12242cd801318ae0aa4849822683ab24d45a081c39762407c00d89e3039d049615a8f4f0ea627ec4f981d482171b1c3618a9a820f0b3c1978b66818b1fb457540998dda1f62034c71b00d21c7c3778a77013229ac7528a6f0da61f840548a910c3629ec53186c5014e15ec23280c4814f169c2d881c281332a440348a7b0e421c8c38f86ef14ee029c4f8871b013229b453187e101521f9c36987a5167e1e7c0838a671f260c7c25a41078c5a1da433c8547057a4abc455903d090224cc37d85fb023e3cd207ec5fb023e04942b540c5a1e22cfa04cc09906f6029a05ec5f51f86183204cc0690dde29dc05380990fc23af459f409980d2029c3778a770fc244cc59f4069814e1c6c09880690216026487d8199054d026638d80a7026201a4085819914ee2a44531867913e229b407e8629017a29ac2fb8a6f08f6031405483530fda19247ad854f0f4a0fbc138878b020e2a6c36680990e061dd410786b303a60c6c0698599124a23c42f285ed0bfe28aa107c95100ba48ac533409994de1b34536847b08722544609805d0b4e026453341078dce0aac3db40c58332031453b40bd8e36029c098806902160664568855901fa29b438d80a7026201a4085819914ee298c1a985f9017903f65368a910e36029c09880690216066453b8a630cf22ab4083820f0f4a0dfc06280a906a6153c07e81c50dce322c35086a314ce10f40d082bd10ae245c45d82e7016a079c86a8a6f14d616a40db40fd814e1c6c09880690216066453b8a91020e083c3d280c5015229b41a9854f155a0dfc5318679153603f453382bd158e215c3e388bb11c20b840d086a30d721b9453789310ece1c1440b83bf24f903f607e81fb14d5083e0cc820e820f066408387a5041f1fb4568410783320d7c1db8107245629aa083c19906be0edc07eca6d0a8e2a44531867919162a6c1068a6f0b5211ec36680fd0a5a14ec1f0843912ae241c45784a10b2a0ce421e80d32686009a07ec66b0cca0ce408380fd004d083664585430dca3e448f941999522298c33c8aad0fc2201c3f380a90f4a2d1436983c5033208345358549041e29b43168811207a269c15e892714ce098c4718a6e841f2a443f080a9168a066487d420d8fc202a455687e70f4a0f1453185f721f629bc536862d1022269c4a98c870d7214620ccc7e101522ab43f387a5078a1b4c53186790c5220444d389a5124e254c0cc85f714de02fc5368c8700ae1ae42d38994817f190c05f41998da61f9c3d287e10152201c535893d057a299c1d9897311c61b6453786b904c60bac53681d314a9042e38d80a7026201a458d810b02ee299c29d87e101522d14403837715222964394872714c619e455689f10fce1b4c3d283c5057a06644dd85490a9e) (ReplayFast.packedGroup 6 0x476c2148b4480db04945a0814f063a24d4617818503860d4c812821514ee299c11083a50f4a01744d28217077e00546be8b810ece0a5c40880130c5205a433492210cd617cc2d383110f5213dc0368ab70d422962036c767024a2d040a7831d126a30bc0c281c306a6409410a8a7714ce08841d287a500ba254400a8d7d14de005c536806d0576298c23d8bed05fe1ada110c60b225a04cc20541c3926a2d040a782b5024a0c740e18a77030a30bc81289f30b7608520e1c12503861e940a7893516820c7461783732049070e092801714da2d0449a801500da299c0a7825b170218b42a7805d124a25444d283cf10221d9c62e8fe90faa29bc53186b90f2211ec33886b305fe166200bc9351682053c15a806d024a299c15d89f1002a070c537801706a61fa482687ed12ca04c410d87a50fc21ae43738a770f222cf4531805d070a254412382210ffe263c4cc8993133e0f3445588d7180e155c2aa88a4844317d406c4017838624d45a0814f056a01b40928015063a2e0415487e314ee298c617902506ee005c3c881d10f76150429d83a5085201ce53786bf0ce2299c3d2805d12a242ac46483bf0b0a0aec4f881f10442236c46f88e1128e22ac45c899f08921524535823d00e61dfc18d423d8aaa161411e83a302a618cc009828f0e32131476e85e90bea38b21d1c4670cb2412c43e80dc847b048408f85dd0d4a1ffc39b84e08443299c3d2805d12a242ac46489f115be49f4090822b06361c643bf81290cb2109443e846701ba412a0f8c557024631fa0e8c5bd204a30bc15a87870f0a0fd432383dd047a168c8dc912d093207c43d48220802f16f48128185056a1b9c3ea81d117561f7c3c383f500e208f42d18909002e12321aec737035e1a420e8c6e703a10aa65c08965024a053c5a081310b0a01b453382bb14c62d1433c82a90f4a0d7402e8385134a06142de90a30c5219a42fa87ff12b6266c4c9896111ae1c443898b3b0a1a08c431c435d829e049400a8935168229dc0c282a7069b085481242a9926a2d040a782b5002a061481285bd08160f6c116d3950699070e49a8b410386053e092893516820c740a7835d074602a415483ac82f305e411643ad86a6011c0c285d31b8e0eb41099005029a138c325853d20c90eb62e981851b8e0eb406c42a9824a0e8c054814f126a2d0418e81850b9a29241549398875b05340ca43a3824a0d7453b881b14f506562e08047200206521aec14f168224d400a80b381660a9a0a7c12506ba2e040a7806d14ce0aec5a083a313e60eb41cd87a5079e06144ef83af14d60ec62e484da875f29ec531876d14de1b141d78533076229b423d85471f7221c21d8c1850b7a425c314863b0a921f8c3a043af830a19ac10886290b7a20445f88a6c8747053c00a8935054e2d021aec7e1029f2ba43f68b3512ca2d040928a77030a2ba45378a7b14ce24d418e87a500ba25441ae841d084244b415782a900ce43d47ad814f234a192428e83a286bb04945748b41166a25945378a7b075e2ba40928a771682299c02e8951166a25940c28a6f14f60ec406c835c8763299c02e895114de29ec32f840306b90ebe57f864914ee299c02e8951074746e41aeca631a1629b218fcda3063619ec358431b9b461abc35681e10a3d09ce2de827283a330640dd80c303a10a9e94d8807055e2f2a139c0712719090630d85c90af61194878412580da0c8c0798abb024a09020a3c2650281049649a8b41063a0ad44e9806d064603cc55d8b411762061410a846a802b01b449a8b41024a0fa400a832301e602362358aba802b051c5a08935024a0fa453b806d14ce0aec18e808d056a1e440c2902513a609b402a8229171a00542d3831104e62e641de8b3d081641cc143c5f9026509ce18e8b41126a02343c8812500da299c15d8147056a025c1f489d304da08a45c680150b7a29b402a818514ee29bc1cc87a500ba2494139866b0f5e3a5c53142738c5249145314015856a274c02a826d204a061404b8a6f0e363cfc334866f00ce05c429d87af1212315c110909f002a18ec53185490ce21afc7ac4229830a1724419827300cd051e18e8935011a04945a082b5012e10f4592818513a61724136883300aa24b40334097808e1bcc04b826b04510496153808d050e1b3c092806d14ce0aec3c8871b126a2d04122826d030a051c2e48311164a3d643f18b3c862727c4327804b016e137a153c08d0fc21fa43ad4287811a24d45a082870ba61fa41074287926a04940468b410ba6083c3f18244841f06143ad826d0ebe13fc1084147979608445ef84ff00cd0496036832301e6090455d408d80da023419180f31576049412041418b82011c0ca822d022e004c107814b274104960798abb0e9a11aa046c71b00da24d45a08a670576051c5c082870e9a1d443ae873f14ee05fc4b292b506ee01540a082a70ffe0234314880b222a19a45c683110bf217cc2628b4326e10236143874d14ee051c5c0831d168224d40928a6700da1d743a7873f056a05fc046894108161e9402e89a505bf2d1440842a7850e1d3453b8a67024a2d0449a806d0eba05fc18e82bb028e2e043a7873f056a02344b2894108161e9402e89a5256a01541bb812f0ea227c44cc89931236235c56f927d045e08cc11882a710221de438688ab0dd20c440518669171a))) (q (q (ReplayFast.packedGroup 6 0x200c1d9895102ee096c20481e923b90d9e3b98549139a0d9c31490fa83db1af43b9862d10c2120423f836725fe0c7447380d31fee164c49382c90596269c0f64367930626044ae88f31812175c40883d107a60d9a23bcbbf0f850bae51683390b9d063e3b986bd0a921f444c1898918b230444ae88f31ca625543c9846f08ee0b0417587831146063c5e0447788de031c3c984de88df15242fd92c688db17d45e580bd0ad609242228a1488d71c6c4fd86910d1e04bc3fa432581162c8458e8b1f16322c1435e8a0684b71bf436c42118c7a1e5a0a7c7e308d629fc04a8a6b01522ab44f88b3f00d22a440a7874d0fce0c943d281610da615245318b450cf2097c147893f11562a6c31988bb12be322c0c98e6514cd053e2358a9114fe025453580a9167e2cf45318b450fce1e940b0814f14da1b4c2a4893d134a096a0a7c161029e151c14782110c524ab2235c7e308de161459f80950fce28f4369846b16062ca456a8b6515da2d7419385490586097c33c8975111a1f1c54f8ee90cee260c45d88e103be06e4341897315760de467f83c30cae0da4769822f027e21ea0dcc09516522cfc5a9847925fe2c5c2d385430de6006c02384870372130c236854508ed11e62d7862488ef363c50144738ce6356a237c7e3167e0254237874d0fce0c942358b0316523a1459c8ad516ca2bb45ae85ab0cf20b0c97088f3153e260c37387d10d9214fc2a18289008e174c2094325802a25cc192446f812a35b43f3846b16062ca45a98e8516722b545768b5d0b560c9c1618cfa88d7208407042139796084a231c32726f10fae84e83eb0f850ed633a8a14875f19cc5ca431f8c522e92105cc59182223cc9508bd6833328543038e828297190400940c78a92113477640bf887e132c2398888812b1f8c04a87e1188e2cfc3f385430c3617140638e2d1efe19bc06580f1075e27ec6b88be7095a1efa04ac7e1167e14fc30d80950e9a02fc54883b5033229fa05fc61b167e1d3436987e7188e02fc552812b15f62b5c07082bd15f21b2433c831e817f311c59f87e70e9a3f746c783770c361b4c4108abb16ee2d940748b5d0d9219e48918b39137e02d40a582e3145e22ec5cb80bf1c05025659f87e70c3614fc6238d6d0416299c52c8a9101521e9453186bf168a0af423180950da624c405f8a6c88c7296435f89fb0da6029c0658ef8863f448c57980bf817e43ea105c31f188e2a943f38ad7057a04ac29f8bb31ada1b4c070912304162bca18fc53f176635b462387e70c36208455d8b7716ca2bb40748379063e3f746c786d322462ce44df85b1016a15ec1718469086a22ec65a90b3172e034c6898ad4863f2d4c30d871b0da6448c59c89bf0b6202d42bd82e3087a493446040758cb201d43c0831e88330afc28a440793e201a4548876903250f0e09083c287ff0af44148837114e1a6c29c422588e208921fccae726ae2d7a1fac47114010fc65d98996841716c430d8f470af5031e36985c90c36031c2a1866f030205ec4fd85d91fba021c294820a87df2acc5538aab1562153c3168d2687cf1b5451d43e1951e43a489143db8d321852196c32d02550d9e16583671782132c264890085eb11dc3158db6851b20a432c41cd9fba11e43aa89fb0ea6033c14682f5235607321e3cb0306622a7a1d7c61b100e1f844fd8b3e8747135c03e4325864a2df4556439f968a476c531437d830a17244194373806e14d484c42ff8fc22d92154c9f10cb2012c25588fd1dbe1adc3668450843b1c0403489f10e220874389429594d61524380806913e2222c455903d12c224cc1e98713032617ec253428f94fe2ff43d2425b829e084485186291bfd08861e28811073e2694117895d14a1053e53180f9155a1dcc33c860d0c3629ac2a48bcb049217d4380806913e2088445588db12be1c4452884cb0fce1e941e2839f046618cc0a7423d8d7e3692110c7e70ee619e4306861b14d62f2c12485f513e21e940b0839f042b18a431690fb14d903e607c8a62842329bc52c86bf0ee61c04034867920563d64536843d1c5a2c9207cc7730cf208444f992b5153603e453780370a862f2c11082b30eaa1ae43df40f98cf208444f992b51536196c53581850ee61b341108807042a1d343d8853b14b23f8427380f914cd088632d8a6b030a18348038549067e0d2c53f8d3f14cd085633582210cdd084632d8a6b030a1d4c2a0861f1e7e13447c98fdf1c4e169c2de862914ce29bc3d2918914d905a6380800b02d229ac531867900ca29ec0c2861f14be29bc36282150cd60844110c6290b7a465453642158c3e297c53786c514d619e429684ff0cc23e4c1cd8a670f4a0af414a818514d61c0403486790b7a19a4314863b127a15244b689a5207a1e8485183bf0536426453f41c39c6e38a43438d4482d3188c0c283b0829f1e9454880690e2608c438889f103261324467837d1dc6012a092c7f10fda2a4417580a880db182c24e90c105661d140808422802f11bc3ae401583860d4c00b812514da053c00a893516820c740c28d7d185e40945378377042a29dc03685f5093a18241348b8d0b5205a4674891b13321ffc214806882d310f44728b2480db04945a0814f063a24d4617818503860d4c812821514ee299c11083a50f4a01744a880151afa29bc5c0801714da01b43ea8a630f22) (ReplayFast.packedGroup 6 0x2f438d8f92852309ac0a2829116522dac5a98b6515aa1c745ae89e10726005455d92ff0576260c204897487272ca44fc80950da61f9c57682eb14962c5a148c81f1ada29340a2809516462d345678b5f0726005455a82bb052210262a486d287272d7c5678145164602541d586d30fce152457390d915320d2463d806f16210a465a6867307261022135c7e3149a051404a8d6d04d62ca45b58b391d0a2d4c5ae89e116ca1c748168b1705222aec23992ff08ae1baa239c98110ae1f9c5764291828a2ca45b5871d205a2c5c04a83ab0da601bc65b84b5066a02d40d087e719ce2f5457689431296175c5e2888d183a2f1c96982cb045e0a4222bc5d3078f083c059426b84d6051436983c50fce207c6b689ed169a2ccc5ab8b5f03da2b9a135ca4d028a0f1c00a87d11306207c1358ab4878f293404a86d3103e01bc1e34443812a2c8c55a8b5f0ce610241c9833f041110263678b110fa2112c105898287b71c6c3468d23100d0f162a48dc2872711643398a99072602d44d040d781ae3fda135cb4d16be2b3c8b38472828b025430d826b1d4a0f142d881451b161d6495843c584d6311c75286d30fc61f9c36d83c7103e38040748b3916ba27846a88b1684d70f1404a861b04d609d44ff91331d7909d62d8857b1a9e3752135c6d30fc6186c3f3826b149a35b413a83db0b8a207c70080e916722d4c2a7871d1eb210f42bd43db9ada293440f80e916722d744f08931162d09d63f18d6d078a1b4c3f38b6b13da2d345af8ae716662d5c2a781ec84d70f1436980950fc6186c7c984b50e360684135827526b60f1c40f8e0116722d4c5ae8b1722e60eba1e3cb6b16be2ccc5888a0716ad0f1630d8095078a16c42bd83c71d4a11940a283d18eb243c21e3c61b078a16c42bd843d0fc60f4400a83db149a0f1a1edc61b0fce409c00a85b10af610f44df80b5169a29345ab87d11306316445e861317ea1c6c6f343d18c36440c1e243c7903e301442c43c584821b4c3f187e7149a35b46238015204e1f444c188f30a9e2ce440f8b328483025412085c907b614621d9ca2f15350cde986871280431524608856d0ad63a6447883370886008219bc549182223c474c856d0d621e0c4418fb0811f30440478e9911090886378822085033dec5ab422190f61a9406e8280842b3154348414f8cf2053a04ac7e10129036e37c80da811f1524608808e800b15342a5898912aa260c62c84df00b623e43cd8bd70009053e4c188f3131225544c087e501120e9c3ee408f91e215b40478f3482572d844ec40958fc602540958a6b01522ab40a78a63168a1b4c3f387a5042a0882175c5490cf21afc11e844b19ba1a3c16585fb04aa250a110c549152219e41e2806913e2088481e88110bf60b2416589a512ba0872095c7e302550aae31d90fa82ef23b413b412b829e2cfc04a812b165205dc3a682eb0b5616bc59c82ab162d0bae04a812b16522cfc0bb874d0da615243f38aed16ca2c0c0a782eb16ee03a455d837916ba19e44ba8813111a195c4c18a9f117602d43e886e7037633fc36481a106862c5c35485430512115c2e9804711ee104a175c09502562ca459f81770da615243f38aed16ca27e40a7897308122d741e38a9f0d721b943e88813162e26244c0898b0596255464981b909122ce20dcc2470cf2152423d80bf248a457431784aa82ef04ac5b2809516522c0c0a78b530ce62d740bb85a70b562ce43f38aed05d62ddc0748abb06f2096c4c181b9153e3d0c2ad84be84b722f482088f282ef04ac5a98b5d0d7a2d94339809516522c0c0a78b3f0f321f9c24c86d30a9205dc97f83c7066204f44318b39162e096c23d8903124a25441808bed12460a0c5f4815b03dd05de04a812b16522cfc5b28b5316ba1f9c24c86d30a922bb435e8673160627e40a78983131226044c58c59182223c447989550bae0b2c12d833702ee2a7c88e813907a22ce209cc9b50d7a12f42a4867305161a4c2b7856b027219cc02d878308fe2222145c445004a1ac441b85fb0a1e3cd20bbcb3f0a86053c3798cc9216a1ed41458bcb02ee1e5a19bc6730e3620042478691053e068490a8a9e84b7304462c809516522cfc369854916a62d7435e814f162e46a467a83a10ad61c6c19b85f5100e096c1d9449995da1af433989f916ee03a455d92ff1306316445e88f31ca612f43c98e650f36137a247c71b13f61a3c097802483d306b42a486730fa211644c182bf0582316460887930d2611bc012412b829e2cfc04a81e90e9a2084578812b176a16bc57782ab8a861b9414480e70f7e43cc2818fe28257208459f81e90fce1d34369809515e215240a78af915f619e4247935d13022b5c55282bd02561f4440986c915122bbc66482b10556150c1448bcb0f2e201c29492991ae1123e369809515e2102435c86e515de16bc5038af3091316f4175440992e61d347b543678fa244f44c185f5117a3c3c40341e9829e2cfc3cc80951ada1b4c3f38821139a2bc457d8af715f22b5c2a486bd03d22a94095935d1bfa0af44a18899117625447c684bd0f26399467b84e110a622cc00f84b7151206b410341e9812a07a42d382eb176907a657c8afb0ee60254578854915ee27346b681ed15e60d9c0f483d18b720baa0f4caf915ee4bfc18e86bd15f602545788d6d15de112c63d83a11002)) (q (ReplayFast.packedGroup 6 0xd3495a4179814e1f8c07c40a7815e117c04080af14da029c53585470fc62a4403f817914c602040578a6d0cf21f9c369862d051d05e60578a63015e02540bc860514ce1f8c03f8a91014e020453686790da618b43f387a5057a0a52053c179015e1f8c04c8a9114de298c0578a7b0d8a1b4c05381c282f302bc22f80af0fc605fc0bc82f914b2298c3388a4d010229b40f986d30a9e18b43f387a5031e311c533418f952201a453d8a630eda0af46fe8fb9066e40f44a88481046608c41e9818e82ff02bc0408a6d14d6296453d8a630eda1f8c034902d14de2a4404a81790ce20c8c3f387a502fe18347ef418f83c62caa0bfc08114da02543168295057a07945334179815e117c0578a630fc62a4452c808114da02bc53d87690ce21b4c2a7862d0fce0a3a09fc0950dce1f8c3a6813f0fa902060408095030a0fa41aa85bd200e3cfc87841458fa2260c60880c71302152404a8e5310ae11b40c78e2715c504fe04a82b507722e847a782970a8227cc92c90f081f3025407c8a9081ef05f41f184208167102c20f4081812a02cc1d5808113d603da040c5b1010103de0598a4d015e1f8c59e8a5914c61f8405486d300fe2a440348a7b0b0a29ac3f385490f4a03dc24985b9076205841478f59066e3ee43188633084e08c44fe40f794d629bc11e813d02c102ce0578a7b03e6299c3f080a901661a0c3f187e70da601a4548807f0f4a0af407b8a6b0a92298c33c88ab0f8e0a5419b895f118a18c43198233046208bc20386a5027e3a6a07bc5b1038502ce3f180af152201a452c8a6714c6051453580b30fce1e9415e817914de16e407b40b3815e05145358a63152201a452c8a6714fe0aec0bc8a6f0b7202ca0bcc23d0da505162d882a682832a145668813159502be3f080ae81cf0d2c0bf80c9022d01ae22e806a817b039c432817919e2158a057c095017a169c0a28b6b015e1f8c3f381c30da62d9459485490b5616bc59c8b17030a292c0748b5d13c21b0c33c8fb912ea11c44a888650b3a24e456a864303ba2a7c1aa8140815f05145b580bd012a2d4c0578b290b5616bc59c8b1714962aec1048c671dee03a402387e303922a7a104c7e3028a02f42d380af165216bc58b80b3153e16ac59c809514962aec56a82bb16a62dac0e4cb650e3a3eca059c09501661f8c10740af828a2d4c5b580bd0b4e38043f381c9153e082413a8abb01d21bac0574209828a072454f80950fce2bb47008b5316d602f42d38ad505860ca40c28209157602be43681ad015e25320e4c7e30681051605e85a7012a05140e181c904aa0cfc2e78ebc83931f9c3f181c904d50826104809484272c8c2d78b10839302f42d3814503860254142818506aa072410c866f0cd2084c28d81418dda050210cc40d0129084e04a8355030a0a140e1866f0cd22f7c28d87590572332c88c86a70432400465d41c9812a0d540c285a701162e0c02382128387025430d8ea50af62f7c23283d0828b1f8c0e480950386051412a8185067e3bdc07380490a0644cc84c8f2521f1095612a80bc828b02f40a283c721f503de1e38095067a0c8c332861f01ee41bc89943c7812a41140384323812a0cf429b853d06450ec604a83ab239241145e580711f26357c33241c3839202f42d380950c361b4c1a08185067e070c910866f0a3644cc2ec80830b8d0d0605e85a7054d0c8e89980f6854f186c04a8185041e0ec48784275812a0eac0fd41c98fc607243f3826a84130d2c39941c9817a072440f85a7012a2c8c2d7820f01662c420e4c7e704d602f42d382090c36025413a897113e60722040c61b012a3e4c01c808084131f8c05e80950412051440f8b330b9a16b45884291830a1cca104c0bd0412095640f82528413186c369881f0da202f42d38095159e2ccc0c285ad0cde2c4429e806f21e21c6c28241c9812a083c15341458b4e02541e3808a817b02540a280bd0fc61f9c36981c916522dac5b28aed16ba27842a486c30cf208240d58abb01d2215c479898112a21f441d78107167228fc1a08b16841319e43618ad5058645fc4798a9f13060a1400a87d0839302f43f186d30fce05140e481ab0412207c5918b5f16ae2b9c55a8a990a920af4083881284131f8c369881f012a411419e914b16462d7c5ab82090a9219e445688f3115e269412a87c3166509563168ff71f9620420d5c2850355072605e87e30da61f9c0a282550a9207241358285002a409c667881f22962b3c5af8b5705020f3c33c88c913060c1c81e87d101a618a4630933c850b02541d589ea84d7333c40f8acf16be2d5c2458a9883931b4c0a287e30fce09542a4914b103e2b3c5998b5f16ae2b9c16183cf17dd06ae04a83ab096a0cd40e482850306145a06bc3230c5a0f3c15d89831302304446c88f1074e2ee46048b97192611bc21688110e92035c0d587790702229205ec7e30179095640f8b22817b09ac0a28095052202f45948b6b16a62d943398b5d13c2095455d83af25fe102423943af87261baa12ac71d0ce62ca44fc809507561b4c3f384b5066a152457681a1075e250c4a5888d183a0b2c96985fb04a902f605e881f169902f640f829104d6051404a8b2316be19cc52680bd156a115c204844288af041c1c9c185222e1f0a05ec0950da632dc25a83350a9202d40d08209111622b45d68c1d0d22) (ReplayFast.packedGroup 6 0x2be42b88bb141102560f583d70fa2260c62c8e7725aa396a03fc00b16a227d45b98a9d23b21f440f485ef08b2260c3938729057e316460888bd11521a4c303856902762e9a02dcadb1b3a2bc201ac603004900360058b7116a62a7c5b281ad23d9002e02d800b188e003401a80af0fc62a4454d8a7b0fce06ac0b086d303c629aa01ac0951fc2002e02d82410da61f9c3f1800d001602bc53d8a9b14ce2a443d28a6b057a152401a807f012a277c36980af0fce1e9415e87e30fc202a40c2833f083a44cc1bd8a6d0c5a029a01ac6d3001602bc535854914ce1f9c3d282bd0fc62a440068a9b14f600d403fc1cd14fd00d604a80af0fc61f840548a91030a0cfc01a816921e100d604a800d100204d2005c7e30fc202fc02d80950e9a00d436987e70fc600340a28015204e002c56d8b8502f1002e04a805b0fce051481380150e9a00d436987e30fc2003406b81c900162a5c5468a8b152a1b2433c8f8c8017016c04a874d006a1f8c3f0800b16fe01fc2d78b171582122c586400b801a016c04a874d006a1f9c3f0818513be2f2c159841f042e0efc36987e3001616f413985f1052e1954828859f0d72034c3e88981172e165c56185490281035e04a818500b61f9c0a29027002a1d3401a86d30fc61f8400690f109a23cfc31485a70b7a0f140e4814100162a5c5458a8f240e2a52005c0950da60f1400687e302821f8406b89e916ca2cc45aa800b0079035e1e2881300fe2cbc5ae89e5161a035c69441798a9205e20a2c00d00b602543a6803500921b4c3f387e3030a0cfc77b8483201e401c1e2808b0026134480c82510c520c5435c80d3028a041c3e8898119262a045e8892f1bde0af44098b2e828b1b4c3f183ef031d016e04a805b075645440f681450fc6003453d86d315222a6c3f38a6b0f4a15241078a7f22fe298a107c05b028a02540068335052105160a2805a83db016c04a8fe1015d01fe594820f1585016e006805b0c361f8c3f3826b1536299c52c88710f4a06b415e81ed14f61b4c4368059128625342a78c09178a2314536845f1efe01fc3b580b5178e177c1738361102109ae02d80950cb602ba0f6c65b0129016e3f1805b015e29645358a67167a07b212ac85712cd07b60578a7b152210240068a9b10da250c42b847c80b71f8c02d40f98202107a02dc05b0fc202fe07c80a880b71b4c00680bf03da016c3f08a9e83db02fc3f08b5280b702fc0c7805b05fe0aec0068107027e1f84594405b801a063c08382ff0fce016a0c7c0f3157502fe04a800d101202fc0c78a93152e2a0c546867309ea2a2c2a18185006e174c4ef862117961b8c4fd82b3272a1e5c2f8841e831f02fc0c78b4b03da1f9c57042198816004c0be841c831f1f9c04a80bf030a0be400a9027031e2c845598ae50a920f3c10c85a716fe407c39886290ece35b481e4219835a152436b832b1306304445e8e531bfa031c72a83b505c9063e17c9027002a003410c82f9031d086609f8adb041f122c58f40bf801a02540c280bf15262a5c5428b6715062a34339833f200e00dc02483d715163bdc23c8f8d07c2260c1608e2718b211aa05fc095030a003405f8aaf15922c74083833f200e00dc0248b0b1dee16bc6948b2d130218b46498fe4817f1f9c36b8095030a003405f8b2115662b345728107035a0cfc15e9007006e01245878b7f1dee112c23c8f8d0ca60d9c4c1871b18b2396a05fc095030a003402d831d002a041c803803700923bdc1f7405b812a061402d85a7017e083c561833f201e401c01b866900e2022a107c13f0b5e16ac81382bd15b24a8c104c33f00f502fe04a818515422aa419f85af200e00dc553405b8ce61b5c04a81850656260c62c88bd00b606b40f486930d222b0c56d833f057a401c1ed405b8656260c6088c59131619cc36b8095030a00345508aa915460cfc2a484bd200e116401b82cb00922a9c77b844b1c922aac2b580bf0bf6016a0f6c48b1691078e53f8549039b3f1453141c99576063e5598aa115062a8c2458ab082f32b94543881315c504fe2a481ad0dae19cc69d81e8823b1b3450340a79522298c5a28679052902062a488128097048c090804a801b029c00687e1027d00360538081023a051400687e1167105167f08094801b05e40538095001a047436981450fc200540548b5315aa2d9458b8abb05760f9a0a2c7e9028905e60538095001a0474040833d0fc21f8c5ae8d6d01522ce45a98b170d7a16b4369854f02f2063c0e68b2882f3020459c854f014e2d7423d80a90b5a2d940e482f903e603a44ba893102f210dc4a88775038718bc001417f9ada4d6c5c44179814e07242a78b5d012a0ad407485931246034c23d8cf1162e1bcc1f48ba0823b04740538809028b05fc04a411d82f202540538081067a070c0e487e31ada00349ad808b0da60f14192814516922cbc5718b0d0c5a0734005811c839b078c04a41458fc6025400581c302f21f8c0538081012a00343698325078a022c9ad8d6d03920cf40e689d9165a2cc456e8b0705d61c6c0a28aab03c70eac63d414590ae051460f89431cfd07360e181790fc6029c0408095001a1b4c19283c501164d6c6b681c912562c3c56c8b0b13a207b208ec3c51ada0fbc15e811d2079072604a833d07360f6465741c3812a196c053418f812a0eac0e6417f830a))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c5568377070a0ad420d83d90f49025e05a85d3008e006c23b811308e229b40698bec809b002c53b8a6b0ce2223448b804d1176264c4a188f312a2226c00a82f90926299c3cc80971e3615b42fa803713b64b8c0154097801619c453b89f1017602e416e84e10d26214c45988d5004a007c40e83332452075c0ba8200806b002c2a18a630ce229ac53b87c5057e0b0416982d505a2025c35c86c1153600d439b8ce5087a174c23b887f144d00d60058a630d822a6c3388a77006a1c6c6be8ad0806b00d44cc87ff0c0600946724035928e246c34a80350ad9025e00582d105aa0b4c16082bf0f8a19c45358a771836025c01287371086252c5d68c1d133615b4015818f8bea00da04bc00b13e219c43e282d305aa306c2228419121a113415e87a5015229dc301856d122e24745ec88ef175a406c56883d9181629b4945901f006e426426786290566179424e40518016010c5318a5914d60144360809595362b4402dcd7d056a0d5404b40518016298c5338a5914ee014404a8ad1031e016c39b838f035e0b846068bd4831f002c2dc854314ee0e4430180bb01fe0b8c2a488bf0c7626646ff866d0ffe127438d80690566040202dc00b14ee016c2a4863b203d05262a6879b004a137c2b98c17219d02560058a5914ce014415d8a7f04122b42028c00b14c619c453b8a6d0a8e2b44028888d1286245c45d809501fe210c39b805a81ff0e4430180bb1829016e338888d122e22ec04a89431086016c3fd8a1e812b02e474c87fd05c5016e338888d1286210c01287f920e50146005867114ee27c415e82bb057e0b043d28a7f07b2016c2228419012a014439b838f035e210c7af894d133223144bc87fe812b11342228539142a02541c886031242246c462899905d21a343ff40958a7228542c6405b8a8e00dc81285f51f2a2a6a021c00b00862aa458e8b2711d22c7c35e809501fe2ca43f481eb0292016c04591450c8a1fb45618b8520262a344138af1237240940bfc53b001d016e0058b2703d62c743e885ef1306209c546805d00b50526554832d002a1f3c083405380a6137c48a86ab0a5e110423a84a0812b002c0218b1d163e2c9c554809501fe2ca43f481eb0fda2b6c15e8385104e268c54686df15e103fe0058819164d02560c78aa88087002c04a8b5100860d4c3f481eb1ada04fc07985f90a9222ac4cc87ff070a03fa09fc0f3057a03fe3f68ae0812b010c3f48d6d06a6152407980ff26b6000c0f58095011645143f68015204e2e147ac83850ace195a04ac3530a921fa404a87ed228a0054813817e812b0d4c07987e9000617e4413854926b607ac6b6813f19ba2bbc0c28095063a005408382b519c502561a987e901e6000c2a4935b0bf2209c0f58d6d027e3374577818502fe025415d82b506aa338c560413f8a922c34597844b1a3a2f3c16a913c8007002c9ad8d6d06a6152458a923116b62d8c2d784f504162b4c4928951130645148f2824725fe2cdc936862f065e000c40240ff8016010c07f8e3f0d7a1b7c52140ff8016010c3f4813f03d60d4c2a180ff0b4e052432287ed1bfe19b42798a1d228a407c0bd8ee702b70fb42f880128293002c2d387e90a860d4c4138bb51fbe42f42798a1c81ff03cc1a985f9104e05240c787d11306304423780fe82931fa4079835316aa2be40c786df03d22a5209fc00b0a86010c1a987e901e62d6c5b186bd02b6072432285b90fda37fc3368aeb02920af4271813f0a022a7402384548393002c021815b0fd235b41a9854901e62ebc3e881ab9302215c062415b801603cc5a786df020d010e005804300ff2d4440c8b528087002c046807f26b6056c02181690ce22b4440c8b17235216bc0d5898325fe0ebc00a41ab8b5e3164608820b219e33d45eb854b0e6e1fe40d38a150ae5010e005935b162a48c42d78ad100861f440bcc31d002a05de0c2900f0f85010e0058b5b0ce216bc4fa8983131231641058905234215242a6854b035a069c31d86ab10a2010c8dc852d0951056e9ad808b02ee05a4338881916723a1458b91a908f640d41058903124a25444c184a524be2fcc63587d12196056c0fc800282ef002c5b890ed162a48c45ad8b370ce2082c492895119da202c8ed407f811a01fc0bc81770d7a1b5c0d58b5c82ef002c046807f02f2150c40c8b5d0ce22b4480f807b041218ec038835515aa15241568177153d06ae2e98543152a1bcc023801b0986121c2a2881d006e2be20bcc00b0a862d6c35e867115a2407c03d82090c7601c41aa8ad30a920ab454e817785763a346a98c3a80ff02340c7807f02f205da0c7c32d020e407c00d81cf13c640920bbc00b103227e45ae8b391d0a19c42d592ff13063164608805d1ca623cc57682bb15a22b5401b83d90bea40944548d11153d01fe005808d00fe0c745a78107185e00dc02a8d7c80ff002c5ad86710d7a2cdc8768baf16e2023497f89831312260462c8e5311e6255464982bb25162b4c03f817702a618dc3c38ad11cd2061401b833f18ba034c4e785f5016a0d120bbc2bb02ee07cc1fa801a82ef002c33889f5153a47640bb407f8016049c5b18471003601fa0bcc6bd02d320645ae41458b72150c6ff866f1fd601c2046c00b0119050640c8aba827703dc3c34135911a250c45d91c50d29035e2fa8286817f151c8648cdf20e5) (q (ReplayFast.packedGroup 6 0x2ba48ec8ab91c7e000c0508aeb025a04bc4a88c67239504be00580a1025a2bac5b18a9d16b627d462c88bd05461c9c01482bb18ce2b4a096c00b15d62d8c5b88e5d153a2d6c71f8b37025a254409391cb24da0f641b9412d80162bac4fa855918b222f4151872700520aec56983d9025a25544c492ff0b5a0dcc58a412d8ce210e46ca85308143002c5b18b7116b62a744fa8e3f09162b4c09780a112a2049c2388d4481430af43388c59117a37f41518eb9136a3594172842b0e4e0e0c050812c825f002c5b18b7116b6122c5698e5d13ea2cdc09789511306269409392ff24da161c40883bf06e504be15e867118b222f45dc8dfd054626d46b285530e4e0e0c096c539032e1ac2089ca8f15ba2cc45048c0d005d03be2a785ad15162c3c56c8673015d037615e8c2a81ab002c0d540bda4822bba05cd26300e100d615680128007002c01a800314ee29645338a6b14f61cbc1228a6306a619c42a485f9009a1fb411b87a4810f2cf412a4003801600d40018945164d000e005803515ea002c01a800316a201464128b4c8007002c02880f3006a000c18e8015020e1fa43f683e5030a426488b841d055e3d6c87a83bd00a713ec3ca4003806a01441a9854901e6000c2fc8825001603cc59a87ed22e20fe49a0925c8007002c1a9854913ea2d6c338800315a60aec27a88ad0f8e222c4468b15118a2eb44b089810ba6061485492ff175e191406c84610fd22f943f684fd09c6061c8b88a0516c6189c575812f004a064c06a885c8007002c5ad867116d227d41a98549166a1fb40018b6315d6124c15e885701de260454e92ff017a2eba028c00b006a2ba2021d04d043500d6005804314d600d4028831d002a014c53785a914da05dc3e18ad1010e0bf2029c00b00a200540218a6700a62b1c4508a9a80a7014c0288035008629ac5338a5900b62a6c005831d14c619c453b81ad0d8201ec5368547111a250c45d86930d22159c3fd82e680a7150c0288015006a169c0218a67057a1e940298ac715361bcc1f580470036289c2618de5090a2f4a029c04314ce014402d800b057a1e9416882d30a8629dc7ef85f50fe201a419d830a80a300d40218a6314d6299c52c805106a61fa40348a91009a014c54d80b9047a29ba05cc00b14ce1fa4026806914ee29ac1a9854914c619c436f89db1f0e00aa029c7e9009a01a41a985490ce206b409a4051801600d40218a5900a22c94568800b14d629bc2d48a6d14c61afc2d3867114ce29dc04b80531536409495a83bf06ee096c46480b9016a0b8c46088bb175a22345148549017710a454840b9a19a391c069830714fd025e15e82bb0f4a319c53f405180a2025c059c00b15a1025e0218a6314b21b0402d8a9a812b0b8c63a87fe80a3002c0288543008602a401a85a714b2298c3388a6b14ce29dc04a843d0ab6159c479888d12a222ec40e82e5155a06b454d8c5d044a040a04ac00b00a200d40218a5914c629ac533809500a719c40d68eb91f4e250c2ae888c80a3002c0218a6314b200d402886c115361ae453382bb14fe0af43d285430b4e0fac023841318ba2b42028c00b14ce0b0415f84930152298c3388a6b13e2014422286ab10a2014c00f8ad1057629fc15e87a507b2409484c8a9b053606b410a405380160afc16089f114d611143558851083222d42b3849314ee1e6438d87370d1a00941c882e91182227c40e8aad1afa2a6c00f820680a3002c53387c50152298c3388a6b14ee0144029868f129630742b8881d0bea00dc556405394ce29ac531867100a21f1438d8053155a002c1b64053806e35f42fa8a9b0ae206b46b0405180160aec53f80a90b4e29dc4f88799016a02ec2b282db05b21a4c7c0894d133221343ff881d0e361cdc39a8ad109c235f479e88b315360104103403580862964531867114d6299c01a8a6f164a1afc028809700a6005480485470a920aac5364097801629dc1a987e90a9217e40348cdc80a7002c53186bf0ce229dc4f887990152014c2a6854b012e02cc0d386b1017206bc0a486010a7102e61c88603123d02ce7278bd6812f002c3cc89f114ee02a402985490a8e29b431d854b0a9a1afc3388561062238d453f80970d1e2b445d691b9030a266c29d86690ffe12741bb8385056602cc3d2409781761cdc39a84e1142a21ec72981df11920d8c182815901b9014e35f867104164a2407f888d1eb23c6c48189510c02250c39b80b921562f5c0d3805280a31afc3388a6b012e014402680a8812f1f1416982d51835014600586bf0ce229ac3e2820b12a242ac48182bb14fe0af43d28a770f3201440968a9b103a2ab41ec902480a3002c15d8a7f05820afc3e286bf0ce229ac53b89f1016a02ec16d82d91aea3e04300899900a61cdc01590331c8e29b201ac00b00862964531867114d6299c53b803506a61fa42fc8069009a014400a87ed0f4a0e143ff8999228a2c22028c00b0fd201340348a7706a617e42a4854314c619c407f809700a21ae436085d31536011c61284c2812f002c02683530a9229dc78c8e2480a30d4c2a48a630ce202e47838842809b0af44b340358086298c5358a6714b202a40288015006a01342a3854914da16e431d8e34809b002c00a831d0ce229ac5338a77111a250c04b835d0099025e0058671111a22ec53b86c11536025c78d868b103a) (ReplayFast.packedGroup 6 0x3304238809f12a231bc3b38591007209b43b1409f8ce21af462c8c45117a01746a18dad11e6300430990a915b2069c2ab843d08921aac2bd84df0bea0e443ff4095803e007404a898325fe169c0c28355204a41540078f5b10e5025600f86df0fd207ac00e86710d7a0d4c62c8c4500ba30045ea8613012a23cc2a7812715b902560d381af0fd207ac1a982c105ae1ffc25985ff09be1aac1f887ed15b1007e3f481eb003a1af400f895113064bfc2d380950c8a16742388c6f0ece205c2c8800f007214ec87588410dfa1ef204ac7e9012a1fb408940958fda007c4c192ff06a6153c3f486710d7a03bc04a8a871d1a080c19f8abc812b19c415e8385115600a64cc818f0ffd007e62c805d05461fb454340018016003400180f3003a19c435e8001003e4bfc2d3809f166e0614812864502fe19b200fc00b0dbe2c543f48b6313ea0d4c4c4898101aa25545cb87c50a9e155c2aa8247166e30d43f6835701a62bac569859706b60c22000c00b001a1fa45b183fd0f32000c079801d0d7a202454e91d90002226c4a8898325fe169c41689b11366215445b801f166e191461a87ed0b3a034c5758471129e4d24569876712c5007e00583fd0f3216b458a801f040e00dc12490868003002c54e87e916c627d41fe8799003a19c435e83531012156462c88bd05461e4c38d87270f462c547fc802925fe16b44168001166e26ac4d689af186a1fb435584e1083220a40698aeb024602dc055402980162d8c4fa8353130203543e282e100520e0c21d8bfa803b002c5cf800b14861b74812800b0fd22d545ad8a95005e253446291050fda2b8a006c00b15d2002c5688095085206ac55d89f9029219c435e80950e02003415a801d000604d4464898325fe169c0ac8b39025a2c5c39c92b5030a0df4812812715aa409c1bb83bf15da165c18280d303be433448480b500ce0b8c12488c111762eb446b888d089215541ff41ab903200720b4c5ad00ad05260b4801c817316c45cc861d03060e6405c8668812b000c0a48189000605242d8801d10322d7455d89f903d635b400682b5026a232439c92b5030a0df4812812715aa0ddc1df8aed01d2165c18280d303be433448480b500ce195c04a8249105217f42ff85388207150c62e89490205052600e881916ba003459c814913064bfc0acc5ad00b62c5a0a4c003157604d602e8aed024f4ad41be83a4803b002c006800315722dc45748ad1003a049c2d8813512a2256445e88d10e724ad48128ad306ee0efc15d859705c6034c05a90cc826b002c001812703122d6c33886bd02921dfc14182cd08e2078409a8ad28293002c0018127025a2c545ad86bd0ce242ac55c8159001616c433889f511921ce495a837d204a2b4c1bb83a5077e0aec2cb8aeb060a034c0ef90cd016a0b8c45d88d7029222320acc00b0006049c0968b1516b61af433890ab157227d445e88d90e724ad41be8ad306ee0e9415d82e115d623cc0d381498dd20fda09bc739000504d62d8859d00e23fac88b412780162d6c59b8135013e4bfc4c08c931b7210a200ec00b15a22ba45ad8ab9001a000c00e895112aa26244d492ff013e2cdc0c4800b11b22dc472e8b5b0ce21ce495a837d204a2b4c1bb83a5077e0aec575881106d61784479409f801616b402d8b14803b002c5b18b711cba2b445748b5b0ce21af455c89f5001a000c09382cd08e204d42c285b10312052409b809f134e26944a38847003a1e4c97f863302b22c5424b868f0e724ad41be90250e4e2b4c1bb83a5077e0aec4dd8aea82b3150c6be81030e36291a09bc5b104e201c42ce409f8d7a0b340e9813708e216c40a481591192027a0a4c00b0d7a091c58a85431afa040c38d843d0c264ae4068409f8016161435e82cd0ce227d431f865911fe052458a84750e724ad41be902515a60ddc1d283bf1b46119c5758829013e195a0a4c4931afa0524228871b1286132c83d41898c1218ec9104159801625742c282cd03a604dc00e80d1048e1c6c6be8b14826f002c3198811077e0f546688ad2803b002c62c8793117a19c44fa863f0cb21a9447f8149162a11d420c88f3105200740c489c50e4e04dc2704149892635f42138d3c826b002c5ad805b24d904b60a290b71af902862e28c5d23d61e1a006c00b000638fc050800d025a2ba4568881916ba2a7c3388135113625444c192ff0b4e052459c8159032e012458b8ef715aa288424d84d482b31d9c3c38d3512f62b520a4c5ad162e150c80f8037210e1d1479987670f0e34d40b8837315a904d640c805d0fe22bb201ac7870f6a1edc29d8034825b0504050400d8016028471f80031ada07ac0a08ae915a22064413882516ca2a7c006802f035a250c4a68bd9172e2134462910515da04b459c8c6716ba017c56a8d9f057607745d48d3502b20b840ff82570eea20f2096c5ad162e061401b837d0c12421c1d2854f0566108c746833f15a90286005800315722d6c8ec8b7115d22b4440f80a1025a04d2080c145210e18643a282b3029204046618786826b002c3f88aea825b002c3808a9d025a23244c185cb25fe2b4c2d38135166e25ec3c38a53032f051485b81498a8628e40a24135801616b458a812fa03e00dc1b9908722661d14159923c825b002c4fa8c59117a0a8c75c8e551aca13c41c1873a8143002c5b8882115a2))) (q (q (ReplayFast.packedGroup 6 0x6ac5338a590226000c53180411522011454d81ad17c2250c4a68bd9118a33dc6a68bdd08e229fc3d283d91a8a29b41cf837314dd011600080a9008206ac022800300e6059c0008a6d0a9e18b45a28a9100d22964531867114ce27c415e811b04fe0cdc2fa88b9094d01ce00080a900822d14548806914c606ac022800302ce000c2d8800114b219c4533811300ba0e144a889a50142040c039843d0bea0cec51240a18002044c533805d12a233dc4d288c9057a161452c867113e229bc1238475026e29fc1e78da3214607c4319822080e737fc2a18c5d0de618a403885b321460a5c0754041800229645318671015206ac022811314ce000c0208a9b00e629b42a780af0fe21e92039c5b100e61e9405c81010dfa00d40be864707ba03e433440738b622a6c52c8a630ce2044c15e8385112e268c53f871b12f61e1c01a81970df901060008a63015206ac0018073024e01140008a6d0a9e18b43808a590ce2299c08989f100061e9415e805d070a09fc44688ab12a222e44a189931176236c9458bdd035e069c02085f5210e1ffc2f385e50e8a1cd408f8123106e10bc6be8bff09be0a0c4ee8a6e808300040898a670f4a01744928a6d008a000c050804114de14ec32e805680e71fc40008003035604b415a8a63015201145338a5902261e941c2813714fe0df41aa929b204a05d40e8821700aa01ca0bac0010f4a044c533805d119229fc70d80d3070a000c09685b1056a298c52c818506fa0d549109025121207443218b9900e50116000804514da10a403480030c12299c52c8a6302ea2a6c151894317b20e7c5f18a6e82eb10a400080450006182408d8167824e1e9208dc00114da299c52c811300ba25441cf805f806e29ba022c18900050106000811314ce1e941c282bd14b2000c02289a3153601043a28228808b000452c86710226299c3d2805d12a229b4945889b057a206c1fe89f10006156438d873500822a6c0d68a0900be230445d8bad11ae223475c85510aa6059c08d88f50de201140eb82228237044c53387a5070a1bfc352811b15bd059e50488bb11ae06b439a873700ba226c00686fb09be22cc93e884502ea3c9a020c00114b219c40898a6700ba2544536928b1206232415e89f100060ad40508a6f08f6476c3b3880d0f7614b41488a7f1c36059c06984410b9232ec02084a285230ad4899909881f3421c159839701f103ae0758a7e8017002c27941d180160742143c00b0759079e00581e6850b002c271427580162d3a139c00b12dd09b6005926c84d7002c1a2403f801600fa12dc00b2121095e0058b348013002c004425580163b02122c00b0ec909060058bbc847b002c8fa423780161942112c00b2461086e00590ec842b002c932420f801631b2105c00b1485081e00591a08407002c62441ff801648020f6c00b163507a60058bae83c7002c5d141e180162e7a0e7c00b172107360058af48393002c72e41ab80162ba20c5c00b048905fe00591e482b3002c8e54149801627d209fc00b16c504d60058ad28227002c53b40f580162c02078c00b157103be0058b26818b002c5b440b780162d6a055c00b16e1027e0058b1480ff002c59b405980160ef2028c00b076d00e60058b50803f002c54e401d80162baa006c73714e50006005800116a20144005800116a228dc000800d0fd235b409f8b490006007400f8e3f0dbe4cd200fc00b06a61fa4596912316161e8c0c2837d203e062c3b1401d801600340008aaf16a2000c3f68ae100ba23243228c3522ee034c392881712c60efc2cb8ac8801b002c03f80018016000457a800100060034079801d0d7a007c02c80390c8a16c461a859d0fda034c238809f119225446358c6f03a61d9c41282fb102e2b3c1df8596813f01744128ae68073016400f800d0002000c079801d013e260c97f8825166616b401c8b10813f007c0068001001603cc02e87ed17450166005801f001a0004079801d0d7a1fa43f68ba3104a162c54c401f80160034000800301e6007435e802f003e016432287e90b6230d42ce9171140a11c46b39265087a25442bd857f117a421c05a80f501e20abc61682e280b3002c33886bd06a62cdc2a7912311e62c544c192ff00730a4c2e6401f801603cc0178b690ce21af41a98a9d003e153c59b896f0c8a1fa42ce84711c7a2544932402f80160af4062401f801601643f48b6280030034079801d0fd2000400f81eb005e00e404ac827228a038201cc0f306a61fb433886bd0072260c97f85a7104e2bcc05e8ad70a9e150c37982bd1eb2289c21e887e80730174852402f8fd2209c4bb8a89005e253446291050fda2b5a00fc00b000200343f4800301e6007435e8b631602007c01c86450b6230d43f6859d01a62bac23882bd06f202544648951102a31ac56981d3168d02562d88c59117a0b8c05a8f7f0afe099c30c843d086a0ac451284690e36332201cc00b0ce20d4c59b854f01aa4bfc2d385ad162a150c3798047210a104c3de8f5b0562357200fc00b16021fa45b189f50ce21af40798353153a007c3e2854f0aaa2cdc4b786450fda167457584711c7a27dc1bc8d1f12a222ec393872918de235c21d88370e0a0dba00fc00b153a2c0407984bf01890006005800d0fd2000c079801d0d7a0d4c404800103d6007c36f80950c8a16c43f683570b3a) (ReplayFast.packedGroup 6 0x44c1c282bd14c602a437285f714d617e405980e9810e2a440348b45014e19e44ad40b18052010405885f5020603a405580f1016e007404f82bd0d9202cc0dd807f024603bc2a4812d0b5e3e344c1867b0cfa19e460888bd027e15ac2b6873f0f0e111c3ea8a151caa007a091c041005202c408180e901e202cc84382b30c3a1d7405b805b0dce012400f812306ee061477b841f026a0fec6b5869d0f65048e373801f0ab20074055810f857a052477b81350b96232445e88d91b5a359417183f70346048c1908f1c80b716c484382b30c3a1d7402d40e98282040c058804110322d7457680e9162e017436488c91306209c3e8812d1606169c2d68b29030a2ce484380a30566016c3738049153e34c46cf8ad501a62ea408783bf0af24b3c353405ba10e016c0df8c190f7e3734489865518fa168a081c0b10bea00a402085430dca17dc081818901e202fc04380b2817f007415e80ab00fe18b40f480ef016e04fc2e98679017d06260a08103008217dc372802910322d745768b39165201742d580b313061f4480f86cb0bb241ac54f4103808217dc05885f50052040c5ae8abb15da2ca42a480b301560e14372808716ca19e442b89930ffe407c38d818900e1040e02080b10bea00a440c80f1003a02cc2fb80ef0a920af405b86e50a86021c09f867912ea254408187cb0d9641cc00f843d044d040e09f80b719ee11c4104801b02b102c601481a7020602340f68b5d016202aa0f6c81903a302dc03f809f03771b242d68ca300ad06be32e853b0bb24882081c0b3011a069c014804102062d7405589f915da03a458b805d070a1b24464895113061f4409685a716523a7c6598c2706fa3dfc246812900262b5405d8e31016a06b41388a9f030e2d945d486790cae091c1e6828c8207069c0148041103202dc00e809f057a1b240d780ef025a3e344c08679172e04fc04386e7020506be2d88f7f0af63a7c6598c7d08ca04a40d6813f0b623a7c05b8c27017604d4245801e835b1cfc3c38719047e479a0d3c0370165066640c801c832f16e42a18f670cca060c038875d03130ab41ce417589d24aa20b3c543143500a62e8802882af0f640c2833f21ee403c086904f083904c680f8185006e18f4320849d054a004a057c63b030a46e42de86690a8214ec24e83a508163cda014c0af008200a45ae8abb15da03a40598b29015202ac02e8983025a2c5c3728101026e2ce47428b650b5619e43e8888d0d9622ec54f8bdd056a0684756412d8d9216bc3e84029815e0104096811313e2299c5318a6b0f4a0af402e892512a22694059802914de055c53685470b5211ec7f680ff08522a440988b450cf2314c19b888d04f608bc48b889d012613820abc11314ce1e9402e895111920af4531804102ce2a440ba863b030a16f471a866914fe12745d48a6902ae0acc54d81d306aa4d120b3ca6b0c76010453387a50052044c02e88c9057a05d4020873f14c616f471a816714fd05d631d83cf21f629fa0b3cba915361b9c7f4835503a100a60898385057a298c0808137152204c433c8b09005104b6057812d02ce022c40c814901e202dc077809f00fe086c00e826d0d921f444c189891302304445e88d91bfa241464984ed1cca19ec33e9245101e05d41c08607142a09aa0bace65057a05246b28199049a0da20b3c12d015e02cc020881901e202dc10d801d03d204dc09f867910ae26043e886cb003e35f43ae860f006d04de37285430e7e021c1ce817d0c820acc24e866a825b02cc0208101085202bc40c80b701de027c0e4813f0cf21b242d787d11312255435781d3025a012477b8158825b18ec37382b5030a16f41aa8669268a1272080c63b1bfe0404307875c8237206407841038092007c2e58ef70269040631d8dff073a0acc24e40af815e02ca07cc6cb0d922a2a05dc0a31c6202e637381ba815f01042fb81890ba202e43d2811314ce02a45318a6f14da017423d8951134a02bc54d86cd19ee02ea057c609015e10a453f8969152102e602081890bee02e405580b7013e01fc13686c90b5a1f444c4895519ee03ae214813e817301042e881890bee20645ae8abb01632c5c59c8aed0d9216b402e8d0e815f0ad4304833d030a028609991330841021e39f803480b716dc50891908083000402087e903da299c52c800314c6016c54d80870d721afc53785430b8a42147ad866d1aba0ac465e817b0025021e000804112ce000408980a113b62ab402087e903da2cf4533804d06a62964001805d119202bc53f8d1301a630d4536854f010e3d6432b85c9132610f405a85830bea1ffa057c0010226299c02e895114b201043f48b3d03da298c02d8a9b0142276c5568a91009a0d4c00180af14de091c8a28a6d0a9e11ec0438f590cae1f1c7408283132612cc22088e1035e069c1e18312815f1fa40f6835302261bcc2a185c51af245147ad8a6d0cca153c2fa808724b902860008a6307fa000402087e903da2cf45488a67009a0d4c4048a5913e2044c001879900b62a6c36f87cf14de29fc41786bf135626bc0b3838500ba23244a8824725fa193c1e687a7060a077c414405b809a044c4d1838512cd0106020800114b2298c35f86c114de2a6c02d80b2808301040594073a10e06141be83a500ce2f0c058897c808b0f640c2837d067e317a020c0010152)) (q (ReplayFast.packedGroup 6 0x1cb4010411b830a150c2e98037217a0154425841e82070d4c1e28103001e022c07c87d1130626244c0898b12ea255464982c10576271c562810f95862b040dc8a84801f06142a185d3006e407c85e80550c923d6c007903682071fa459089e926ea2cc45668a9701d20aec365901f0fa218a47ad82710ee10246011804100e71b9c0484043808601042fb80c300e2008c0798073204e040c5718b79161a2a5402e92268207172405190bd06fa2104627818500e61fa42fb80e906a619e407c800f083e0ddc75a8067259e09841f9881721ea195414c857d1c62074c05a818705c6230445d8955172e22343598a0d0a9e155c2aa851313b22b1456e841516dd03a65aa89e916622b345878ddb152e16b403c87d08087010401182b50dce028c02140d182261ffc4c988d7133625843d28a7f13e2298c33c80d1127e263c2ab855510721bc4119836f0bc61c52061c023012f19148bb8685099901c601180578dea0cfc0c281ca804317e462283a700420e3c3ff4023804602ca014c4c50bc9008e0118a630152015c014804100e229b404b8a6b017229bc2d4817515361b3450380e881731b942a18a6d0a9e298c0548a67006e407c05c83dd02d61fc45488069168a43cc33c87b500aa030a05cd01f006e174c372854314da153c054862d14c6021c2ec8a9100d22d1412885250cf21d7402a84b9028610f405c89a510220efc061c86906ea0cfc1158a7f05760cda05cc11314d617e46088c45127a15c416c87fe812f01c402b804100e717dc09380c3009201ca038c02314c6299c02b8029008201c404b80b9127a03a63f88a90817325440308a6f18ce05d453f8a9b03ba1b3409240718082015c2d880b900e1008e01180b2817f1b942a185d302ce006c02383430a4e0e343dc806703020992047c0bb0c3218745174085904e2be2011c057005201040428b5d13f2008c59c854f011e076454f86cb017e2c5c02485ad0fa2260403c8c9315aa2014069804502ad02fe05585430dca17dc59485f90b5644f43e8843d1302221c80f8c93063d023e59c854f13f202ac5ae808f162e1b242d687d11302324c40280d301862ca42fc8109016a06140ba89cf153e0cfc03c8ad4811f02ac2fb8b290bf21b942a18b39203e05d42ec8525153e221c365843d2279008e02b8029017e02145ae80410052015c0308b17157602ac0478b290bf2152409685af1306304445e8c67030a05d4266846f01263a642b58ad5153e46bc21f82bb06ee008c170408f8b6201c2042c11b0052021404781ec80e705f4022837d0f9201ca061c5c9008a049c0c2837d00920e9403991af0ea20acc1168012811f015c014808f017f0f7405c864702fa16f407291b90cd205cc2a08143050902e6323817d0b6220cc33485351985023e04280570082206405b809f0d92023c077812d1312255463381750fe20562047c58504e601c60ea808f210e0acc0c289d3235e107c009807102bd023e2d881d5196615f4009840b055a4d42042c05706be00a402086e50bee20640a480b701de018403f81e90c5a021439f80871afa0a240a9801f0ece1b2c3e889831312255476f8d95031e023a042c04100c201fc31685f703d203bc2a480b70292072409f8175003e1b2c40987d110c226244c0848108fe25546048c9304ee057440840618dca065c03d805b074a1044938405ba03e06148d7807080af02cc03087a50226299c02e892511920af453180a900b600a4020817d010a29bc05c8a6d0c5a153c23d826300ae166453585a701a620cc09182b5121228ba05cc17d0226017446482bd14c602a432380bf0b7a46e407280b90cd2150415a8909050902fe323817d14c602a42d8897b106619a453f861d1c3e0eca042c17d0f4a044c533805d11920af45318085008217dc0588037203e059c005816f02e22a6c70f8a7f067e273c20e814d00b10186059805b010a010405f8b5d01562aec576805d1306030c58b86c9025a1f4459485a70b5a0df459c864701ca25ec10f80a30b462b54030848d18fa28bc25787b3153d030e5ae80850a8617dc0588b29167216ac3e886cb0ba6289c54f40bf817e046a058c17d0a8602c205fc05b005201040cc8819016e02fc04f81bb0d0a01fa05fc0c3103203bc05b814902fa150c37280b100fe07a401b85f5017e1cfc6be8289003e1d9c365803d021204d405a80e3067e273a061c17d0ab217dc40c80b7013e06ec03f82730c8e20cc334861d210e0acc51780c306ee185c2cf40c3813e06ec03f8049021e007a058c6470b7219b202dc0b10f4a02cc020802914ce040c537811300ba24944648385057a298c054805b14d617e41318a6d01721b9c07440b99536012470f8ef714fd016e020802914ce040c537811300ba249446482bd14c602a402d8a6d0c5a153c23d80570b32169c0d780d30c3a06143ae81230dce02e48668c190185048e54d8049022a0cfc70f8a7e80b701040148a67020629bc089805d134a25441c282bd14c602a42c281230bea016c35c86e7153604a45488069168a19e488e824719ee256c3ff8475102226641e988ab0aae0aa2094c61d0eba421c2d887871e6614ec32a801304760f242ce41238b62044c1c282bd14c63dfc2bd8e9f196602d4232848d02520b8c0d688c1117622fc5488069168a25844cc867910ae1c442ed87fe8207) (ReplayFast.packedGroup 6 0x23cc62c86bd13f21e641df83cd0796001458b91a9063628a42858074800b00045a98671130631648678c450c7627e42c2802f1bfe17d424e87ff04924a741c48005153d0166000863b030a0d2c2de806d0cd100be000863b03d616e42a180b1028a19b4017841700d9011619a8176808302cc000833502ee06aa01ac00100220cd407b802f8e3634bc0f54023800202cc010ca5b0355005652d800080070b3c000c021039a000400180150042062c18e8185008a1e72001c0230fda008c1a9800114c6000c0178a6d0a9e008453d8a6702261e9402e838512a201043778a910cf2195c42b8d0b016a264c53787ff0bf213bc535402f86a600840008a7b14ce044c3f687e90f4a1bbc548805d070a19e44a8802f14d615242fc8094805f00bc35c86c5204229ba001c00114c6008c0108a7b14ce000c52c8a4d006a259a020c7e9004500d6089872f0ce20d4c15e805d070a25440178a6d0a9e22ac7ac87c7133210f446287ff05c617d405a82b6805f19143f485b10b3a499c5484023804206aa000c021006a03c405b80c5035600bc1a9802300fe153c000801f008204d47e2804d8fd204fa020c00100421e740d54001804206ac1a98035004601fc078802f018a02dc0a48041002a04d40008051009a027a028c6c30b5a010c35d87d080830cf40c28044804700840d5803501e2031405b86c30c8a1fa40e786790082005409a80510fa2169c011801f231e07741ac40238042010400a81ab00460002028c64506a603c4010898901aa25542a4821501de11c47e44023804206142de80230805010601091450355008e04c8022806b008441281ab06a6078412080351666153c020810715321e7456782bb00a2014e3f4828080a3077401082410d96209459981ab119225444c183630fa216248ae8e14808300840d58353104a00d4599854f030a27b40f0824106aa011400a8acf00020aec020804d0db62c443e889831312260402e89551926078c5f48ced07be288c3149109060501361aa8099050d011601081ab04ae0f943f68ce3222e107415790f51eb6011201ac02103c2090441281ab0b7a451432287ed002a2b3c0f1805d119200d454c81dd13220d8a01ac021048206ac3f681e300ba260c8a280150002036432285bd20ca13f44128355009a00d414386db0fa1013604c8a7c808b014c02c402386aa061401140419666094c2d68099162100d60108355030a084c011c6ed028e0652010c021002a008c1a987e901e61fb401a8275065a2e745638aad13b601444f8804d152201a43d28a9b0cf201744a881e7228a29bc536847b0a9e215c455888b1286264c46d895f00561ffc1e18401011e17fc0f880dd14b2064c42d870f088210ca01ac0230042015c00a40238166008c0338a6d14c602a453381130042005418e8799008206145b3900f006a01145378049011a29ac05c8c4500ba1e941ec8157083a038c3f88377002601a406b87fe8173151c2d486cd08f6240c49289511d963fb431b880b0d6a076c0fc84ea811b061480785c906fa16fc08b8013019614ec9ca875d233501160108015063a00d4011806714da298c53381130bee00dc53585f50a8e01143d28385011a2a440348679012b215c92e408d8dca174c01b85f7030a021c09b80e3001604443e69296808b00d42fb8067004602e40984035830a0104011806714da02a453381130042005418e800314b2172402287a500ba25444d2808d14de012437e839f0b7e045c01a80cb173102361b9901f025e0efc31482de80cf02340108107065a010615a8021002a409495a81852266169429d86e7000617249ca866f00aa1eea011c0b302f2008602081130042276c01187e900d22a44079804d06a6298c33c806714da153c4468993117600ac3ff82e30bea02d48cc406780460104089802113b62ab43f48069152203cc02683530fda45143d28a7f01a201741e085f9119234246328a6a8083019c01180f30fd20d4c020809500fe04fc01780b70a9e19e4021809f0a8617dc0f48813003e42147ad85f70dca150c2e98047197219941c680a383020a1204ac02306a6019c04a83c500421fa405180bb104e082c4bb8af3157e2bbc33c80bd8d92242a05dc0230fda174c2a180a3012a019c011802101e61fa41a980bb144e192477340a3812a019c010802301e61fa41a980410fda02ec05f80a281770f14413820b12ee2ed456b8a89057a204a051c827041625dc5798ad715de19e415e8042812b01042fb80670046008407987e906a61fb4028808f104e082c4bb8af315ae2bbc07c8679057a448a048c8270179023e05180bb038a421a033c02301e6008404880f50fda00741bc802f0fd204fc3228353008202dc33c808f01de152406a8857025a22ec04f82e10dca37fc65c81a100160604033408f812202dc01187ed003a1fa409f8645008217dc61a85b1228a167404f80d3026a11c4364894f011e007a048c02300420252038c82701c1019e3ae8dbd00cd008601180f3008201c4061802114da29fc026807394c61fa45488353001e29bc7fd807315350086061802301e6008403f80b706a600bc3f4813f0cf2010c007809e80871b248914021818601c401180f3008602441a983c50fd2040c4f286dd16aa2cbc58f8acb152a16ac2fc82bb01fe046c5868d290dc2260c7c6805d031a)))) (q (q (ReplayFast.packedGroup 6 0x1f444c18c1100d62604649898912aa262c1e292c9104e25dc5448af315de25d416581b8811f000419c8f0503f603340e0825b004e160422e9284810b441c000407d800201c401e80050fd21b9452785f7002e023c042800506a60f1404a87d100fa260c4c08b97244602e44ba4095904e2ed2047c5d30a860d4c32291831972059405140178002174c2a186e5067208343e68f91002e3eec102825b0cdd01c6000803d01f601c4022808d800201740374071807a001403880010696061436e9055084243f47ad90f510964e9c3d586a080fb260c608806b078a025456e4071800200f407d80050fd20c6452d800f012e022c07487d10cf2260c4c48981131630444aa806b011900f601e8071146e1af41054071807a082c0388005007a01f44c187d1104e2bdc5788bb508f245140658aee80fb01c400287e9007a35b40f58353018e01f404780cb078a02ea065c6451dce032a047cc59011e429416188271b5223ca065c6450fd20d4c2a18dff1972002c50e817b02b5031e6228c1118b207ac1a99145078a23cc85282c9104e2bdc578823d176a184c8678e25148a1ffa061d11d027101c601e80b100e102fe00080b10b92191467090fe817723cc85280b98586283a031c0010a8603348818a4904ce018c84d85f0816300040668f0503f609a486a409b957a2b7456c854f017902260d48000807b001401e8001002a00143f481eb06a602245718b4916aa2c7c18c8acb058636940378b0c8113005400280890fa2025c007808a811300143f48015011235b44c189891302262c62c89551802023204ac98119262af45728adb0e92053a047cac319ea2b02046c0011926001418c87e906a6003c04b83c501d2223453c808d05860b2c087408d957a02f456c408980ee001203ecae1159241a458e407780020ad41a4818514ae409201ec03d1c7d0026000834b0011019e1c487fe80c719142d8858f1292167201ec6df26b5001605981ab000200f4055801d016e001407d801f0d9600540778063026a172c24588d1027e263409687d1013e00bc0f44063807a018c00280ab004601740e840638356000401e80ab003a02dc00280fb003e019c0778063026a172c24588d1027e263409b812d013d018e0008005007a007403380ef016e004402e80630556027c34b808b00fe086c03b4067800202dc07d801f0156019c09a848b01d500f601e81aa80f300042fc8ff1016a3efc0208b38807b000403e881915da27e45ae800501f62a7c3658015165215240468ad50586022459c85ab0fa200f440980790ece2d940fe8b1681132a7c56a81dd165202245258000811b000403e8819002a2ca42a485f916ba001407d8a9f0d9627e417c802300ba2ce458b91b7227a0424096847b087e260c4c4898112aa324c0c88db724be18bc04d80da80fb06ac000881915da27e45ae800501f62a7c365807d15aa0b0c0108b29011a2ce474285ab0fa2260c03c8975162e04dc5b2408d953e07740808089962e01240968981172e29d4043c0d3010700040c2834b0b7a045203ec001103200145ae806716520aac02e801100c62ce47428b17236e1a5c03bc12d0c16260480a8dd280eb423c000406b8256275201dc00100220cd46e9850709b2148489985d9010600ec93b402180021824214806b0eba00849a181c108ca30a42bb90c1056609bc11c80750a76004c320904880eb3ccc1088664804301ac03a875d00ee0004232845d0d3a008203bc0010c121a9c2c0898700fa150426b8f5280d7000430481830752033c0a8858100ee01aa03ac0010eba358a031c001066a018c0c1860f21fa04cc89940678002004419a8de10c121d7434b84652686141c1d1858080bb000419a86e51865011607c8b0d0dc22a52020c001218a0e4c529402f8dca02c40434023808a0002010c07d2381001e000834b0b6e08d2002c0b30002001401180b7015600e403f8671000e04d440f80c514b601bc10d80bd013d001e0008023007202dc35e8671000a01fc055801d02920cd401080ef043607a43e889831312260460888f112ba23cc4aa8c091926175c165928b0356004401780070d621bc448886ff008218b406388110efe1dcc32c84cf024217b2020c001016e01fc338928b02921bc4003891103d2086c020806d006e3bc40bf4041839204fc44e82311a0900be23f8d9510163b2a011c001000a06ac40c8b5d16722d4c338802315aa296c0378e85017a2c5a011c00110322d4c5ae86bd0ce22bb40028b3903560cd40108e85165216ac3e88983130231646088c45206223cc2eb90cf088a46a401b85f51f7e008c0178737070e1ffa017c9f9089e2e1a011c0010bea1274036824903d621d43ff402180420002002c023008202cc00280b7003a03bc0178001025a01bc04f402f800604d41618039016e19c407780ab0292260c4c08c5911e62e5c53481df0f36223c017809f040e33d412c9066805f01bc000400581660104011881916ba2ca45768b5315aa19c4161802f1306360c002402f800204b40378b16800b000c40c8aed00822b541618b5316ba1af433889f900462ca40d580b31306260462c88f3172e00bc6f48ba903be2a7c3cd888f000a2c5c67a8bd70e6e419a002cb530ce22bb456a82c3130623cc058800523263172017c98912aa24145a98b5d0ce22ca44c180890586) (q (ReplayFast.packedGroup 6 0x16ac5da803586622a32016c0f50662007a008c001002202ac00e80b7000a0c74016809f0d9200d409a83290586007c07d80390ce2296c04880ad00fe086c1368923101640aa01ac001002202dc002831d003a00b404f86c90156296c0c2804101460244077900f00fe086c1368169140e18b44928929027e3164608890512aa13b40c88035003e00dc3a380750d2e019402a8ec9268600ec121883b0f5604ea02ac001087a116c2b780b5139e434c942403b80024d0c01d4037813e02dc10381f5041d00d60008003013e02dc0a481f301f600e4112867101fa22c2016c001015602dc0a4806f03ca017417c801f007219c452d81851496407c01b80a301de01fc0f4821b0c5217d45f58029124a25445f480a51fee48a4069884f139e055405a8df10bcd00a60018c1111e223cc7df8f3505960b241a34011800a00d405e80010022028401a80bb000a0c7452d8185078a403c01680450116015403a875d0d2e0194272881916ba27e45768a9f16722c5c59485f90052140451a93430d4e090c0d080c905361eac41d8b650cf2033c03c837705da273c06980cb24be1cb411788af04b9033e48b8c1106022232065c67908f6034c942925f1eee2fb4212892503b6075c16589b717ed03260008a5b1652061400880f713a61eec17687670f0e273c5b280d3147e2fe492f402988f619ac31492451726249421e88f10052141a02ac08b008a1bf440c8b5d16722d4c58b8b2900123a5c6088300805b000405080bb14b60f140c28035000a0c7465c808d006e18a471f85f510322d744fc8aed153e2ce45a98b290ce216ac5f58055019213940658389070e2e1c26f89250a2202944a1802c819716ac33887ff18e626644c98947124e23bc2eb8d110c2602943eb40c98002061486082850192273c17b80d3034237bc808869080ab0004002831d00aa16ac52d8037001617d40c28cb90c52174c04680110e3600fc39b8735018e2e1c88c84f9124a39a476580d308e2221c3d58719033a0c5a02ac037030a32e480780f713a6004c02a923c818f000452d800b1465028601a8005018e02f201ec001055a0acc050849d13ce00f2063c005063a028e0008011030a403c050866b0c16127486081b2814318f40a540358002028401a80fb017601bc40c8b5d15da2b5459c8b53162e0b0c08240a1800200d405d8005063a01bc52d9025185e022c1d490c10c1615046e986290c820fec2f88b9910322d745768ad516722c5c742920716c900d600080a101f60ad401a80bb03ca296c04583c510322d745a98b1701462ca2050c005063a000415a8185185e028430590c08177001405d8041017b206434f40bb800a0c7405cc041015b00042de8185204a30bc056817107f643042a083511e7d02b60008371185d028e2fc8cdc813b000489988eb179a3b14942409b8002296c0c280ef021a02d411b4091800216bc52d80ee810309f4045407d80020d2c2e4823480cf209c5778af715e2286455f40538bfe019a023caef0daa2bda01ec0010696275c0c282ad056604cc20e801302da19040868dd301924a42004cb29235206dc59c4005807a002405b801d000a0734062814906a60144031827d013e04d4023807e801300f404e8825000a00f4031805100120d4c5ab8ae716462b3c5888549025a0b0c029898280e320945a68b5715ce2c8c5678b11042617e42a482c325110146000806f03ca00ca004c03d00120272023c2c300a1002603580470002001401e8063104a01bc004406b80021724066834b030a045c0d4804880130d4c5a68b5715ce2b3c58882c3020a0024599406380020f940569098808f000406684ee808729c463b8001019a0c3c8d3403d807a011c00f800500d602dc3f4813f0cf200741a9806300e2027c03e813504060b0c05f80430b5e03ba03ec001013e1b2c0a48353023245145ac80ef00fe010c3e882cb131226044c58955192606e2038c0f5003a17dc00b80ef026a15249704063807a02dc023801f0d9601ac07a80050fd204fc33c801d06a601c409a81ff25c223342a4854f12aa03bc03f8063017d01c601c86cb0fd204fc0a483530162451407781e900fe4bfc02189831312262c16482cb18b2304447889550185011e000803d016e00143f4813f0cf20d4c1a78071149e071c373896b009e027c2ea82f713de03bc09a8255008d01c6035803d016e00143f4813f0cf200741a9803900e204d4161801b013e041403f80bf01de011e2a4878f0259006e000834f0a861bcc2e9801b008e4214261843526723d6c6ae8bd280e3000401c86bd069e1fa409f867906a602c48a2886301de0f14045809f044a1014096406b800200f405b8005003a0c6409a82c300021fa409f835300ee296c04b801f03d2010e04080ee807b010c038803d0416209c9bd403d800200f40388043149e082c36588271511013e3738bc90001010e038803d000a1fa403e806b009e0254074820b000a0d4c33c809b01221f444c4898112aa2e5c64992090fa6153c23d8be919da010c05e8805050618bc165884e812b2994000404f80d601f4038803d000a1fa432285bd017e013c852820b000a0d4c04a87d113022e5c91192c90cf2152405c888c812b4b242d78a16809f00040e386e7009e1672035c001000a01f4038803d0fd20d4c08c914506720214852820b0116) (ReplayFast.packedGroup 6 0x18b43f88a91168a001454d8027003a061403b841d14fe0efc6998d4c801b001400a8a6b14c62964005806d15361b04054800d14de1fc454880690716250c00e817717b2353453f400d804e016a005c005001201fc02f8a6314b219c405487a5002a29ac2fc8549001a2a6c360801f14da18b44618a6f004a002c0b0893f051e2c244a1877d0efe24cc68890cf02c63cd2005c5431fbe002c00c4025800a01fc0048a6314b21b0453585490bf219c40548a9100d2029c5a2882b05960b244a189931a2228a40298024803300642418786803300d400c874300e9006601a8185201e031c41d82430336067400c809d008a00b402a922c803f00140068a9b00be005453585490f4a298c52c86710152010453f8161079e07744798ee911920c7482580d300f60124041400d800a002402f801514d617e45318a590152007c536862d118600340288a6e803f007c05c400d800a002403f854914b219c40b088ab126617e43d2828f1e6a1d9c3be877f023e048462e86a514de003435f8bce80bf174402f406d804e4ad202fc005002a29ac5318a590ce202a43d2808114fe05841e7808515361b040ee808914da151c4798c3b1dd225445a2831d0d6601b423d805e8113001453181dd14b21b041e78a6b00b22a440348b451a9a2edc4a8831d18b20e2c03d8a6e810b0014040801514d6298c52c80a9010a29b40028009009a40cc5374085803e02b2040c035014501fe00289f08013044c002c0050fda0022000c0e7000101b6036800080f3103c000407790f2000203aca33000101c64f5800080df29c4000406b81f60002033c9d7000101963a5800080ab06f4000405190c60002026c1e50001000e00181b0808f478c000404585e60002021d22b000100fe8f78000807749840004039999a000201bcc77000100d619a800080670334000402d85de0002014c0030369009e1ca8000803f0d24000401d86960002004c0b3000a1fb40d58001004e02ac002800906960e548e6808d003a061443c841d235e007c1ee84cd03a1009e0d5800100120d2c0028f17072a0bc448780c108b602d48e6921f0e9e0234022818510f215048d7841d04320f7426984cd0a0e20642fa8b3916521a7c084401d8ba20012004c00500121fb40d5401187be067a004c001000a0024008801d10f2007a00ec001000a00443f6800910f202f2004c001000a487c1a5839500221fb400480ab007203bc00e8049013e009c23c818513ae46bc20e83dd099a01fc032803c8013000400280110fda487c1a58395003a01241eb80270fa2260c608818513ae46bc20e83dd099a00f440c8008804f0004002921f072a022c0c28083235e0394266401d8002001443c806e80230004002834b0961001600e81cd0066011c0228001008e00443f48005003a00cc01f831d00522df40218037215e0d4c01680350bf21524852882701be25dc4e68aef007611ec33c80cf1c4a024c05a90d305e23f6c01383770342034c06585951eee1cb4117892503ee21ba023c033000a00a400e801716f9010e1dd8000807f001400e803316fa023c0144033803a07340148005063a0212014c005003a00a40198b7d0022451401b90af06a600d42a487e9007e00b418e803b1c7e35b441380df12ee42944e68af7008626644c9899d128e246c4a988ab11de175c16580c2808717e42a480530ffe0ddc1c3804705960b2402180251c9a24ca023c0011d0222340d0891722b60bda021c38705960b241b28783218500ce0028029003a02c45be4029800a00a400e8033008e015400883530fd22e6c0f5804300ce4292021c001005200cc002801d00aa07ac5cd8047019a172486a857d0afe270c2fa843d06ee1ffc4cc894723be28949b14033803a073400d80108053000409e81a90052022c0088353078a0be40f98005063a1fa46b6935b006600e4077809f00fe02dc112847b074224944a8817f05ea070c2ca4033803a00441a981eb0416209c57b8af315e208f48148aee8053004400e81e703990076000801d00220014028801d000a00cc0268001030a001400e804300660244037809b0b5e00441a985f90a922e2c18e87e9012e011406f8329138e2b145668acb0cf211ec0678e250ad602d421f89cf01a610dc7bb82cb06020b240ed86b10a1e00a2019c001003a00cc008404380fa000400e8011000a010c028c033003d0136412807880870004002801d00860044019809100a2026c2d783530bf215241eb87e9007e037c1948ac9159a112c66d8a248087000400e8011008601bc03540438086000200ec0010112028400881e500ee0294038801d018a04d4161827d00020d4c077854903ca02dc1368fb9009901c6000808900220d4c03b81e5014201c4052827d078a02040f981e103c620945918acf16222ccc2fc82c308f601d4481892512a21d2417a81ef25fa1fa40e740758002071c140807504f1029600081e50db501c6000807703ca0284008835300e2007401c8135013e0b0c13e807f020a02da038c00103ca01dc04480a1002201c41a9407780ee0042050c0110f9e018a01ac03515e1026e5458329158102469278a8c80f32b3c1948a98802300440d54075848a31c2023c463008d007e00f8329026901964c189811822324c7cd809a80230044059405581ea0c9c09a403b952a0cc457c4037a15e))) (q (q (ReplayFast.packedGroup 5 0x298c3f48a91002629fc00a8a9b04be259a00ac0950029004e0028009002629ac00a800106a6003c536854f00162ab453187e9152219e403487ed009e1e9400b8a9b06fe29bc366802b1332311418088aa802b0024002800106a6003c536800b14c61fa40348a59002629ac2fc88d3003600141a98a6b155a298c54880691536259c004807f0d8217e42a7867906fe1ffc4cc899b1326251c4a988ab053e23bc2eb8a25097a4474165828a80270014004800106a6003c536854f00162ab453187e9152219e403480b10fda24fc3d2899306fe1ffc2fa8042801f0024002800b155a00043f687a506fe298c3f48a910cf201a41a9800f14d600ac2a48993228a24fa007c0010c8a16c4229829d0fda002c0198685017e1934230803f18ae0fb2005c0050002015c005800d8fda0582005c005001a000402b8a7f001601cc536400d8012001453180010fd201a41a9800b002a29ac2fc800f11a5002e04b80018166001400c8a6b001a002c0548a6300d62a6c00e8a91000229b400f800b00261d3c3a8803a802700740058289073a43cc156914700250006002807f001202a4006801d00d22d145318a910cf2002c0358a9b003229ac2fc854900020d7c341806114de1b3403b8a7f03ba30ec6a682c5058e25444ac8c11188a257442687ff0e261c4412784c7099621d401886ab1c4a15c4453888f093e092c0148200803b1fc4000c0b3000a006453587a5001a002c0548a6300d62a6c0008a6d0c5a007454880a702c2017400fca6f0b52047200ec005001a02a40008a6d0c5a002c0358a9b003229ac2a487a514c61cfc00e801f14de16a413186cd08f6249c15089a703a607744088a7f077e01e200fc00b0dca1f34032803a803b0024002862d0bf215243b3877d0efe0a2453785a904c61b3423d892512522e4c4788955087e3cd40c8804a80030014004807f001a006453585490f4a02a45318001152201a45a286790046058449f828f1156264c319895f00a6064a000c005001601ac54d800d00321e940548a63004600bc53f816100920774002800914d617e42a481850b7a000400e86290cd246e42a08284803b002403f83cf003a061404180d301ca412c26688c911960ab4479842306ee10c200cc0b300fa002a006c0b3001a002c03580270262012401e8066801b02cc002800d14da002c0548a6300d62a6c2148a91168a19e400c8a6b0a8e020453f8161051e30ec31486cd06190066010800a801b02cc057800514c6002c0358a9b0152040453786cd00921e941558a7f03ba01645488d4d12b22344043904a801702cc0028a590152298c02f800b00da2a6c360800d14da) (ReplayFast.packedGroup 3 0xe00080050012002c00b800f06a60054536854f149a2964531801315221da433c86ef0f4a058449f88ab066e3a044c9895f046608bc0298a31098e000a00bc00b00020024002800f06a60054536854f149a298c0098a910ed219e437787ed00de1e940e98b2b12a231144ae897500a60b2c164821c802b0004007827d000200240058005002a2a6c5268a5914c6004c54887690cf21bbc0078353002e29fc69a89510fda3164622895d0f4a4b7c029917f034a155c10e4017801e00dc07680470b72124200ac001001e013413e40138fd2003e00081aa801700040028a7a800300140008353001e29b42a7800b155a)) (q (ReplayFast.packedGroup 2 0x24c45364009800209f2003c00b000a29fc54887690cf20d4c0048a9b021634d44a8800d0f8a153c49e800714d90026000800500121bbc01c8071013205841bb8a6b0a9217e424a40118002018c0074003800a298c0098a91001e0d4c00a8a6d0a9e005c0068a9b0006009c008400d8016001453f800d1f89) (ReplayFast.packedGroup 1 0x40e6800514c6003c0098a910006004400387ed000a002c53786c50ed219e41a981610012)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h59 h64 h76 h112 h115 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u125 Z3193 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,Z3942,Z974,Z974⟩,(R u64 Z1594 64),Z2346⟩,⟨⟨(R u71 Z310 71),Z3441,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z4014,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,(R u57 Z2506 57)⟩,⟨⟨(R u76 Z563 76),Z3652,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨Z1336,Z4100,Z1336,Z1336⟩,(R u70 Z1949 70),Z2700⟩,⟨⟨(R u112 (R u76 Z778 76) 112),Z3858,(R u112 (R u76 Z778 76) 112),(R u112 (R u76 Z778 76) 112)⟩,Z1486,(R (R Z2168 u105 105) u122 122),Z2830⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3271 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,Z3960,Z999,Z999⟩,(R Z1638 u128 128),(R u112 Z2371 112)⟩,⟨⟨(R u1 Z377 1),Z3515,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1181,Z4048,Z1181,Z1181⟩,Z1820,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z596,Z3715,Z596,Z596⟩,⟨Z1377,Z4118,Z1377,Z1377⟩,(R u71 Z1999 71),Z2756⟩,⟨⟨Z845,Z3880,Z845,Z845⟩,Z1514,(R (R Z2220 u105 105) u123 123),Z2882⟩⟩,⟨⟨⟨Z141,Z3327,Z141,Z141⟩,⟨Z1045,Z3978,Z1045,Z1045⟩,Z1696,(R u112 Z2412 112)⟩,⟨⟨(R u76 Z450 76),Z3568,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨(R u57 Z1226 57),Z4065,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1850,Z2651⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1408,Z4136,Z1408,Z1408⟩,(R u112 Z2051 112),Z2781⟩,⟨⟨Z880,Z3905,Z880,Z880⟩,Z1535,(R u76 Z2258 76),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3380,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z3996,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1731,(R u112 Z2474 112)⟩,⟨⟨(R u76 Z504 76),Z3596,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R Z1291 u58 58),Z4083,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1902 u69 69),Z2667⟩,⟨⟨(R u71 Z717 71),Z3806,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1430,Z4159,Z1430,Z1430⟩,Z2124,Z2803⟩,⟨⟨Z916,Z3925,Z916,Z916⟩,Z1565,Z2289,(R u125 (R u121 Z3132 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3211,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z3948,Z978,Z978⟩,Z1616,(R u112 Z2356 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3477,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1144 71),Z4035,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1777,Z2554⟩,⟨⟨(R u76 Z569 76),Z3660,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨(R Z1346 u59 59),Z4104,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1958,Z2707⟩,⟨⟨(R u1 Z795 1),Z3862,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1491,Z2179,Z2840⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3279 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,Z3966,Z1003,Z1003⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨(R u1 Z386 1),Z3524,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1194,Z4052,Z1194,Z1194⟩,Z1825,(R Z2593 u122 122)⟩,⟨⟨Z613,Z3721,Z613,Z613⟩,⟨Z1384,Z4122,Z1384,Z1384⟩,(R u71 Z2004 71),Z2760⟩,⟨⟨Z856,Z3884,Z856,Z856⟩,Z1519,Z2225,Z2891⟩⟩,⟨⟨⟨Z190,Z3335,Z190,Z190⟩,⟨Z1057,Z3984,Z1057,Z1057⟩,Z1705,(R u112 Z2416 112)⟩,⟨⟨(R u76 Z459 76),Z3574,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨(R u57 Z1234 57),Z4070,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1866,Z2655⟩,⟨⟨(R u70 Z674 70),Z3780,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1412,(R Z4147 u115 115),Z1412,Z1412⟩,(R u57 Z2070 57),Z2785⟩,⟨⟨Z889,Z3910,Z889,Z889⟩,Z1541,(R u112 (R u76 Z2262 76) 112),Z3052⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3386,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),Z4002,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1742,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z512,Z3610,Z512,Z512⟩,⟨(R Z1295 u58 58),Z4087,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),Z2687⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1450 u61 61),Z4163,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2135,Z2807⟩,⟨⟨Z929,Z3929,Z929,Z929⟩,Z1570,(R Z2300 u61 61),(R u125 (R u121 Z3142 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3237 u59 59) u61 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,Z3952,Z986,Z986⟩,Z1624,Z2360⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3489,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),Z4039,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1798 u115 115),(R Z2563 u58 58)⟩,⟨⟨(R u76 Z576 76),Z3670,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1365,Z4109,Z1365,Z1365⟩,(R u7 Z1976 7),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z806 1),Z3868,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,(R Z2191 u59 59),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u64 (R Z3290 u48 48) 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1019,Z3970,Z1019,Z1019⟩,(R u1 Z1659 1),Z2396⟩,⟨⟨(R u65 Z405 65),Z3545,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1202,(R Z4057 u115 115),Z1202,Z1202⟩,Z1837,Z2617⟩,⟨⟨(R u6 Z638 6),Z3735,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1393,Z4127,Z1393,Z1393⟩,Z2038,Z2765⟩,⟨⟨Z866,Z3891,Z866,Z866⟩,Z1525,(R u112 Z2250 112),Z2901⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3351,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1067 6),Z3988,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1716,Z2434⟩,⟨⟨Z472,Z3579,Z472,Z472⟩,⟨Z1270,Z4074,Z1270,Z1270⟩,(R Z1876 u5 5),Z2659⟩,⟨⟨Z682,Z3786,Z682,Z682⟩,⟨Z1416,Z4151,Z1416,Z1416⟩,(R u57 Z2078 57),Z2792⟩,⟨⟨Z897,Z3915,Z897,Z897⟩,Z1549,(R u112 Z2266 112),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3408,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1110,Z4006,Z1110,Z1110⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨(R u76 Z554 76),Z3627,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4091,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1924 6),Z2691⟩,⟨⟨(R u71 Z732 71),Z3830,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1454 u61 61),Z4167,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2142 u58 58),Z2813⟩,⟨⟨(R Z950 u115 115),Z3933,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1579,(R u125 Z2318 125),(R u125 (R u121 Z3149 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3265 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z993,Z3956,Z993,Z993⟩,Z1634,(R u112 Z2366 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3508,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4044,Z1158,Z1158⟩,Z1803,Z2579⟩,⟨⟨Z580,Z3708,Z580,Z580⟩,⟨(R Z1373 u123 123),Z4113,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1991 71),(R Z2749 u113 113)⟩,⟨⟨(R u65 Z821 65),Z3876,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1510,(R Z2196 u59 59),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3320,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1031,Z3974,Z1031,Z1031⟩,(R u65 Z1679 65),(R Z2404 u48 48)⟩,⟨⟨Z431,Z3560,Z431,Z431⟩,⟨Z1212,Z4061,Z1212,Z1212⟩,Z1846,Z2647⟩,⟨⟨(R u6 Z651 6),Z3746,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u76 Z1404 76),Z4131,(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2043,Z2776⟩,⟨⟨Z873,Z3898,Z873,Z873⟩,Z1530,(R u112 Z2254 112),Z2908⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3373,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1076 6),Z3992,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,(R u112 Z2466 112)⟩,⟨⟨Z493,Z3591,Z493,Z493⟩,⟨Z1275,Z4078,Z1275,Z1275⟩,Z1884,Z2663⟩,⟨⟨(R u7 Z703 7),Z3792,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u76 Z1420 76),(R Z4155 u115 115),(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2117,Z2797⟩,⟨⟨Z903,Z3919,Z903,Z903⟩,Z1561,Z2276,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3417,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z4010,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1752,(R u57 Z2499 57)⟩,⟨⟨(R u76 Z558 76),Z3642,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1322,(R Z4096 u115 115),Z1322,Z1322⟩,(R u70 Z1940 70),(R Z2695 u115 115)⟩,⟨⟨(R u76 Z771 76),Z3839,(R u76 Z771 76),(R u76 Z771 76)⟩,Z1482,Z2161,Z2820⟩,⟨⟨Z959,Z3937,Z959,Z959⟩,Z1584,Z2335,(R u64 Z3172 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u125 Z3194 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z975,Z3945,Z975,Z975⟩,Z1608,Z2348⟩,⟨⟨(R u71 Z311 71),Z3445,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4032,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1768,Z2541⟩,⟨⟨(R u76 Z564 76),Z3653,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨Z1339,Z4101,Z1339,Z1339⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨(R u112 Z781 112),Z3859,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1487,(R Z2169 u122 122),Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3273 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,Z3961,Z1000,Z1000⟩,(R Z1639 u128 128),Z2372⟩,⟨⟨(R u1 Z379 1),Z3517,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1187,Z4049,Z1187,Z1187⟩,Z1822,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z599,Z3716,Z599,Z599⟩,⟨Z1379,Z4119,Z1379,Z1379⟩,(R u71 Z2000 71),Z2757⟩,⟨⟨Z847,Z3881,Z847,Z847⟩,Z1516,(R Z2221 u123 123),Z2886⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3328,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1051 u69 69),Z3981,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1698,(R u112 Z2413 112)⟩,⟨⟨(R u76 Z451 76),Z3569,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨(R u57 Z1229 57),Z4066,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1851,Z2652⟩,⟨⟨(R u70 Z668 70),Z3775,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u76 Z1409 76),Z4137,(R u76 Z1409 76),(R u76 Z1409 76)⟩,(R u112 Z2054 112),Z2782⟩,⟨⟨Z882,Z3906,Z882,Z882⟩,Z1537,(R u76 Z2259 76),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3382,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),Z3997,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1733,(R u112 Z2476 112)⟩,⟨⟨(R u76 Z506 76),Z3598,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R Z1292 u58 58),(R Z4084 u115 115),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1903 u69 69),Z2684⟩,⟨⟨(R u71 Z720 71),Z3810,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1433,Z4160,Z1433,Z1433⟩,Z2126,Z2804⟩,⟨⟨Z919,Z3926,Z919,Z919⟩,Z1566,Z2294,(R u125 (R u121 Z3136 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3219 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,Z3949,Z982,Z982⟩,Z1618,(R u112 Z2357 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3479,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z4036,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1783,Z2557⟩,⟨⟨(R u76 Z572 76),Z3661,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R Z1347 u59 59),Z4106,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1968 7),Z2710⟩,⟨⟨(R u1 Z798 1),Z3863,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1492,Z2181,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3282 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R Z3967 u115 115),Z1004,Z1004⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨Z391,Z3528,Z391,Z391⟩,⟨Z1196,Z4053,Z1196,Z1196⟩,Z1826,Z2607⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1386,Z4123,Z1386,Z1386⟩,Z2005,Z2761⟩,⟨⟨Z858,Z3887,Z858,Z858⟩,Z1520,Z2226,Z2892⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3337,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1060 6),Z3985,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,(R u112 Z2418 112)⟩,⟨⟨(R u76 Z460 76),Z3575,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨(R u57 Z1235 57),(R Z4071 u115 115),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1869,Z2656⟩,⟨⟨(R u70 Z676 70),Z3782,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u76 Z1413 76),Z4148,(R u76 Z1413 76),(R u76 Z1413 76)⟩,(R u57 Z2072 57),Z2786⟩,⟨⟨Z892,Z3912,Z892,Z892⟩,Z1545,Z2263,(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3388,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),(R Z4003 u115 115),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1743,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z516,Z3613,Z516,Z516⟩,⟨Z1307,Z4088,Z1307,Z1307⟩,(R u6 Z1918 6),Z2688⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1451 u61 61),Z4164,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R Z2138 u58 58),Z2808⟩,⟨⟨Z935,Z3930,Z935,Z935⟩,Z1571,(R Z2301 u61 61),(R u125 (R u121 Z3143 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 Z3251 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z987,Z3953,Z987,Z987⟩,Z1625,Z2362⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3491,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4041,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1799,(R Z2565 u58 58)⟩,⟨⟨(R u76 Z577 76),Z3689,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4110,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u7 Z1977 7),(R Z2722 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3873,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1505,(R Z2193 u59 59),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3317,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1022,Z3971,Z1022,Z1022⟩,Z1661,Z2398⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3546,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1204,Z4058,Z1204,Z1204⟩,Z1839,(R Z2618 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3737,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1400 u12 12),Z4128,(R Z1400 u12 12),(R Z1400 u12 12)⟩,(R u112 Z2039 112),Z2766⟩,⟨⟨Z868,Z3892,Z868,Z868⟩,Z1526,Z2251,Z2904⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3352,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1069 6),Z3989,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1720,(R u112 Z2462 112)⟩,⟨⟨Z474,Z3581,Z474,Z474⟩,⟨Z1271,Z4075,Z1271,Z1271⟩,Z1879,Z2660⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,⟨(R u76 Z1417 76),Z4152,(R u76 Z1417 76),(R u76 Z1417 76)⟩,(R u57 Z2080 57),Z2793⟩,⟨⟨Z898,Z3916,Z898,Z898⟩,Z1550,(R u112 (R u76 Z2267 76) 112),Z3098⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1113 7),Z4007,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1748,(R u57 Z2493 57)⟩,⟨⟨(R u76 Z555 76),Z3629,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4092,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2692⟩,⟨⟨Z735,Z3833,Z735,Z735⟩,(R u125 Z1458 125),(R Z2143 u58 58),Z2817⟩,⟨⟨Z951,Z3934,Z951,Z951⟩,Z1581,(R Z2324 u105 105),(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3266 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z995,Z3957,Z995,Z995⟩,(R Z1635 u128 128),(R u112 Z2367 112)⟩,⟨⟨(R u1 Z370 1),Z3509,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4045,Z1163,Z1163⟩,Z1808,Z2580⟩,⟨⟨Z583,Z3710,Z583,Z583⟩,⟨(R (R Z1374 u89 89) u123 123),Z4114,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2753⟩,⟨⟨(R u65 Z824 65),Z3877,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1511,Z2214,(R u64 Z2867 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3321,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,Z3975,Z1034,Z1034⟩,(R (R Z1687 u105 105) u113 113),(R u112 Z2409 112)⟩,⟨⟨Z440,Z3563,Z440,Z440⟩,⟨(R u57 Z1220 57),Z4062,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1847,Z2648⟩,⟨⟨(R u6 Z653 6),Z3749,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1405,Z4133,Z1405,Z1405⟩,(R u112 Z2045 112),Z2777⟩,⟨⟨Z875,Z3899,Z875,Z875⟩,Z1531,(R u112 Z2255 112),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3375,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1077 6),Z3993,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1725,(R u112 Z2468 112)⟩,⟨⟨(R Z495 u12 12),Z3593,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨Z1277,Z4079,Z1277,Z1277⟩,Z1886,Z2664⟩,⟨⟨(R u7 Z704 7),Z3801,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u76 Z1421 76),(R Z4156 u115 115),(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z2119,Z2800⟩,⟨⟨Z905,Z3920,Z905,Z905⟩,Z1562,Z2281,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3424,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),Z4011,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1754,(R u57 Z2502 57)⟩,⟨⟨(R u76 Z559 76),Z3644,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1325,Z4097,Z1325,Z1325⟩,(R u70 Z1944 70),(R Z2696 u115 115)⟩,⟨⟨(R u112 (R u76 Z772 76) 112),Z3840,(R u112 (R u76 Z772 76) 112),(R u112 (R u76 Z772 76) 112)⟩,Z1483,(R (R Z2164 u105 105) u122 122),Z2821⟩,⟨⟨Z965,Z3938,Z965,Z965⟩,Z1586,Z2336,(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3204,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z3946,Z976,Z976⟩,Z1614,(R Z2351 u48 48)⟩,⟨⟨(R u71 Z312 71),Z3446,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z4033,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1773,Z2547⟩,⟨⟨(R u76 Z565 76),Z3656,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1344 u59 59),Z4102,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨(R u112 (R u76 Z784 76) 112),Z3860,(R u112 (R u76 Z784 76) 112),(R u112 (R u76 Z784 76) 112)⟩,Z1488,Z2170,Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3275 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,Z3962,Z1001,Z1001⟩,Z1640,Z2374⟩,⟨⟨(R u1 Z382 1),Z3519,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1191,Z4050,Z1191,Z1191⟩,Z1823,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z601 u5 5),Z3718,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1380,Z4120,Z1380,Z1380⟩,(R u71 Z2002 71),Z2758⟩,⟨⟨Z849,Z3882,Z849,Z849⟩,Z1517,(R (R Z2222 u105 105) u123 123),Z2888⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3331,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1054 u69 69),Z3982,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,(R u112 Z2414 112)⟩,⟨⟨Z453,Z3570,Z453,Z453⟩,⟨(R u57 Z1231 57),Z4067,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1852,Z2653⟩,⟨⟨(R u70 Z670 70),Z3776,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1410,Z4138,Z1410,Z1410⟩,Z2060,Z2783⟩,⟨⟨Z884,Z3908,Z884,Z884⟩,Z1538,(R u112 Z2260 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3384,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),Z3998,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1736,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u76 Z507 76),Z3602,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨(R Z1293 u58 58),Z4085,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1905,Z2685⟩,⟨⟨(R u71 Z721 71),Z3813,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1434,Z4161,Z1434,Z1434⟩,Z2130,Z2805⟩,⟨⟨Z925,(R Z3927 u115 115),Z925,Z925⟩,Z1567,(R Z2297 u61 61),(R u125 (R u121 Z3137 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3220 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,Z3950,Z983,Z983⟩,Z1619,(R u112 Z2358 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3486,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z4037,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1795 u115 115),Z2560⟩,⟨⟨(R u76 Z574 76),Z3665,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1348 u59 59),(R Z4107 u115 115),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1973 7),Z2713⟩,⟨⟨(R u1 Z802 1),Z3864,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2183,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 (R Z3288 u48 48) 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,(R Z3968 u115 115),Z1006,Z1006⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨(R u65 Z396 65),Z3531,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1198,Z4054,Z1198,Z1198⟩,Z1828,(R Z2615 u59 59)⟩,⟨⟨(R Z631 u69 69),Z3724,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1388,Z4125,Z1388,Z1388⟩,Z2011,Z2762⟩,⟨⟨Z860,Z3888,Z860,Z860⟩,Z1522,Z2231,Z2895⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3339,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1063 6),Z3986,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,Z2425⟩,⟨⟨(R u76 Z463 76),Z3577,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1237,Z4072,Z1237,Z1237⟩,(R Z1874 u5 5),Z2657⟩,⟨⟨(R u70 Z677 70),Z3783,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1414,Z4149,Z1414,Z1414⟩,(R u57 Z2074 57),Z2790⟩,⟨⟨Z894,Z3913,Z894,Z894⟩,Z1546,(R u76 Z2264 76),(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3390,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),(R Z4004 u115 115),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1744,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z519,Z3616,Z519,Z519⟩,⟨Z1312,Z4089,Z1312,Z1312⟩,(R u6 Z1920 6),Z2689⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1452 u61 61),Z4165,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R Z2140 u58 58),Z2811⟩,⟨⟨(R Z947 u115 115),Z3931,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1573,(R Z2302 u61 61),(R u125 (R u121 Z3144 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 Z3253 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z990,Z3954,Z990,Z990⟩,Z1627,Z2363⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3495,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4042 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1800,(R Z2566 u58 58)⟩,⟨⟨(R u76 Z578 76),Z3696,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4111,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1978 7),(R Z2725 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3874,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1508,(R Z2194 u59 59),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3318,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1025 u5 5),Z3972,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z421,Z3547,Z421,Z421⟩,⟨Z1207,Z4059,Z1207,Z1207⟩,Z1841,(R Z2619 u59 59)⟩,⟨⟨(R u6 Z642 6),Z3739,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1402,Z4129,Z1402,Z1402⟩,Z2040,Z2770⟩,⟨⟨Z870,Z3896,Z870,Z870⟩,Z1528,Z2252,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3357,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1071 6),Z3990,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1721,(R u112 Z2463 112)⟩,⟨⟨Z486,Z3582,Z486,Z486⟩,⟨Z1272,Z4076,Z1272,Z1272⟩,Z1880,Z2661⟩,⟨⟨(R u7 Z697 7),Z3789,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u76 Z1418 76),(R Z4153 u115 115),(R u76 Z1418 76),(R u76 Z1418 76)⟩,(R u57 Z2081 57),Z2794⟩,⟨⟨Z900,Z3917,Z900,Z900⟩,Z1553,(R u112 (R u76 Z2268 76) 112),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3413,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),Z4008,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨(R u76 Z556 76),Z3633,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4093,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2693⟩,⟨⟨(R (R Z761 u12 12) u48 48),Z3835,(R (R Z761 u12 12) u48 48),(R (R Z761 u12 12) u48 48)⟩,(R Z1475 u89 89),Z2154,Z2818⟩,⟨⟨Z953,Z3935,Z953,Z953⟩,Z1582,Z2329,(R u125 Z3155 125)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3268 64),Z35,Z35⟩,⟨Z996,Z3958,Z996,Z996⟩,(R Z1636 u128 128),(R u112 Z2368 112)⟩,⟨⟨(R u1 Z373 1),Z3510,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1168,Z4046,Z1168,Z1168⟩,Z1813,Z2583⟩,⟨⟨Z586,Z3712,Z586,Z586⟩,⟨Z1375,Z4116,Z1375,Z1375⟩,(R u71 Z1994 71),Z2754⟩,⟨⟨(R u65 Z830 65),Z3878,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R (R Z2217 u105 105) u123 123),(R u64 Z2868 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3323,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1037,Z3976,Z1037,Z1037⟩,Z1693,(R u112 Z2410 112)⟩,⟨⟨(R Z442 u12 12),Z3564,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨(R u57 Z1223 57),Z4063,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1848,Z2649⟩,⟨⟨(R u70 Z661 70),Z3756,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1406,(R Z4134 u115 115),Z1406,Z1406⟩,(R u112 Z2048 112),Z2779⟩,⟨⟨Z876,Z3901,Z876,Z876⟩,Z1532,(R u112 (R u76 Z2256 76) 112),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3376,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1079,Z3994,Z1079,Z1079⟩,Z1727,(R u112 Z2470 112)⟩,⟨⟨(R Z496 u12 12),Z3594,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨Z1283,Z4080,Z1283,Z1283⟩,(R Z1900 u69 69),Z2665⟩,⟨⟨(R u7 Z706 7),Z3803,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1423,(R Z4157 u115 115),Z1423,Z1423⟩,Z2121,Z2801⟩,⟨⟨Z907,Z3921,Z907,Z907⟩,Z1563,Z2283,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3425,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1124 7),Z4012,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1758,(R u57 Z2503 57)⟩,⟨⟨(R u76 Z560 76),Z3645,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨Z1328,Z4098,Z1328,Z1328⟩,(R u70 Z1946 70),(R Z2697 u115 115)⟩,⟨⟨(R u112 Z775 112),Z3841,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1484,(R (R Z2166 u105 105) u122 122),Z2823⟩,⟨⟨Z972,Z3939,Z972,Z972⟩,Z1587,Z2337,(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3210 u122 122) u128 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z977,Z3947,Z977,Z977⟩,Z1615,(R Z2353 u48 48)⟩,⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1142 71),Z4034,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1774,Z2548⟩,⟨⟨(R u76 Z566 76),Z3658,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R Z1345 u59 59),Z4103,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1952,Z2706⟩,⟨⟨Z792,Z3861,Z792,Z792⟩,Z1490,Z2175,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3277 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,Z3965,Z1002,Z1002⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨(R u1 Z385 1),Z3521,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1193,Z4051,Z1193,Z1193⟩,Z1824,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3719,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1382,Z4121,Z1382,Z1382⟩,(R u71 Z2003 71),Z2759⟩,⟨⟨Z854,Z3883,Z854,Z854⟩,Z1518,Z2223,Z2889⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3333,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1056 u69 69),Z3983,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1704,(R u112 Z2415 112)⟩,⟨⟨Z457,Z3572,Z457,Z457⟩,⟨(R u57 Z1232 57),Z4068,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1860,Z2654⟩,⟨⟨(R u70 Z673 70),Z3778,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u76 Z1411 76),Z4139,(R u76 Z1411 76),(R u76 Z1411 76)⟩,(R u57 Z2067 57),Z2784⟩,⟨⟨Z886,Z3909,Z886,Z886⟩,Z1540,(R u112 Z2261 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3385,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),Z4001,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1741,(R u112 Z2483 112)⟩,⟨⟨(R u76 Z510 76),Z3606,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨(R Z1294 u58 58),Z4086,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),Z2686⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1439,Z4162,Z1439,Z1439⟩,Z2132,Z2806⟩,⟨⟨Z926,(R Z3928 u115 115),Z926,Z926⟩,Z1569,(R Z2299 u61 61),(R u125 (R u121 Z3138 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3221 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z984,Z3951,Z984,Z984⟩,Z1621,(R u112 Z2359 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3488,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z4038,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1796 u115 115),(R Z2562 u58 58)⟩,⟨⟨(R u76 Z575 76),Z3668,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1356,Z4108,Z1356,Z1356⟩,(R u7 Z1974 7),Z2716⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2185,Z2847⟩⟩,⟨⟨⟨Z88,(R u64 (R Z3289 u48 48) 64),Z88,Z88⟩,⟨Z1013,Z3969,Z1013,Z1013⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨(R u65 Z399 65),Z3533,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1200,Z4056,Z1200,Z1200⟩,Z1831,(R Z2616 u59 59)⟩,⟨⟨Z633,Z3733,Z633,Z633⟩,⟨Z1390,(R Z4126 u115 115),Z1390,Z1390⟩,(R Z2035 u48 48),Z2764⟩,⟨⟨Z863,Z3889,Z863,Z863⟩,Z1523,Z2237,Z2897⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3341,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1065 6),Z3987,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1715,Z2427⟩,⟨⟨Z466,Z3578,Z466,Z466⟩,⟨Z1269,Z4073,Z1269,Z1269⟩,(R Z1875 u5 5),Z2658⟩,⟨⟨(R u70 Z679 70),Z3784,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u76 Z1415 76),Z4150,(R u76 Z1415 76),(R u76 Z1415 76)⟩,(R u57 Z2076 57),Z2791⟩,⟨⟨Z896,Z3914,Z896,Z896⟩,Z1547,(R u76 Z2265 76),(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3403,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1105,Z4005,Z1105,Z1105⟩,Z1745,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z526,Z3620,Z526,Z526⟩,⟨(R (R Z1317 u89 89) u122 122),Z4090,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1923 6),Z2690⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1453 u61 61),Z4166,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2141 u58 58),Z2812⟩,⟨⟨(R Z949 u115 115),Z3932,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1578,(R u125 Z2305 125),(R u125 (R u121 Z3148 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3262 u123 123) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z3955,Z992,Z992⟩,Z1630,Z2365⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3501,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4043,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1801,(R Z2567 u58 58)⟩,⟨⟨(R u76 Z579 76),Z3707,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4112,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1988 71),(R Z2726 u61 61)⟩,⟨⟨Z814,Z3875,Z814,Z814⟩,Z1509,(R Z2195 u59 59),(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3319,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1027 u5 5),Z3973,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z427,Z3551,Z427,Z427⟩,⟨Z1210,Z4060,Z1210,Z1210⟩,Z1842,(R Z2620 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3741,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1403,Z4130,Z1403,Z1403⟩,(R u112 Z2042 112),Z2771⟩,⟨⟨Z872,Z3897,Z872,Z872⟩,Z1529,(R u76 Z2253 76),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3372,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1074 6),Z3991,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,(R u112 Z2465 112)⟩,⟨⟨Z490,Z3589,Z490,Z490⟩,⟨Z1274,Z4077,Z1274,Z1274⟩,Z1883,Z2662⟩,⟨⟨(R u7 Z701 7),Z3791,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1419,(R Z4154 u115 115),Z1419,Z1419⟩,(R u57 Z2083 57),Z2796⟩,⟨⟨Z902,Z3918,Z902,Z902⟩,Z1558,(R u76 Z2269 76),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3415,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),Z4009,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1751,(R u57 Z2497 57)⟩,⟨⟨(R u76 Z557 76),Z3641,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨(R Z1321 u122 122),Z4095,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1938 70),(R Z2694 u115 115)⟩,⟨⟨(R u112 Z769 112),Z3837,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1481,Z2158,Z2819⟩,⟨⟨Z956,Z3936,Z956,Z956⟩,Z1583,Z2334,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3269 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,Z3959,Z998,Z998⟩,(R Z1637 u128 128),(R u112 Z2369 112)⟩,⟨⟨(R u1 Z376 1),Z3512,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1174,Z4047,Z1174,Z1174⟩,Z1814,Z2586⟩,⟨⟨Z590,Z3713,Z590,Z590⟩,⟨Z1376,(R Z4117 u115 115),Z1376,Z1376⟩,(R u71 Z1997 71),Z2755⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3879,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,(R (R Z2219 u105 105) u123 123),(R u64 Z2870 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3325,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1043,Z3977,Z1043,Z1043⟩,Z1695,(R u112 Z2411 112)⟩,⟨⟨(R Z443 u12 12),Z3566,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨(R u57 Z1225 57),Z4064,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1849,Z2650⟩,⟨⟨(R u70 Z664 70),Z3757,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u76 Z1407 76),Z4135,(R u76 Z1407 76),(R u76 Z1407 76)⟩,Z2049,Z2780⟩,⟨⟨Z878,Z3902,Z878,Z878⟩,Z1534,Z2257,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3378,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1089 70),Z3995,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,(R u112 Z2472 112)⟩,⟨⟨(R u76 Z503 76),Z3595,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨Z1286,Z4081,Z1286,Z1286⟩,(R Z1901 u69 69),Z2666⟩,⟨⟨(R u71 Z714 71),Z3805,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1428,Z4158,Z1428,Z1428⟩,Z2122,Z2802⟩,⟨⟨Z913,Z3922,Z913,Z913⟩,Z1564,Z2287,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3427,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z4013,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1760,(R u57 Z2505 57)⟩,⟨⟨(R u76 Z562 76),Z3651,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1330,Z4099,Z1330,Z1330⟩,(R u70 Z1947 70),(R Z2698 u115 115)⟩,⟨⟨(R u76 Z777 76),Z3854,(R u76 Z777 76),(R u76 Z777 76)⟩,Z1485,(R (R Z2167 u105 105) u122 122),Z2824⟩,⟨⟨Z973,Z3941,Z973,Z973⟩,Z1589,Z2339,(R (R Z3183 u58 58) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
