import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2460513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507057873069) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 3244363) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 68723839311931) (lf 126458065109076) (lf 68723839311931) (lf 68723839311931)) (lf 9076770979996205891734)) (node (node (lf 1302663) (lf 1007699) (lf 1302663) (lf 1302663)) (node (lf 102816082665643) (lf 3449251) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171361) (lf 14832853205)) (node (node (lf 47832446984211) (lf 139105000063196) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691421747) (lf 12214255623) (lf 3691421747) (lf 3691421747)) (lf 40136939708425) (lf 15369789603)) (node (node (lf 4093878293) (lf 3490073) (lf 4093878293) (lf 4093878293)) (node (lf 9076653869361651826838) (lf 125354526933016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14966972615) (lf 66527500755017))) (node (node (node (lf 1089541) (lf 9298240007368015970476) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3473751) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021045) (lf 136354072559706) (lf 139100906021045) (lf 139100906021045)) (lf 119311441764505)) (node (node (lf 1204243) (lf 1126035161941164210) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 3473791) (lf 7315234859) (lf 7315234859)) (lf 97322144410151951708749891) (lf 9298154428528259072156)) (node (node (lf 7896026205551489900678) (lf 925761) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12550824099) (lf 15435874311) (lf 12550824099) (lf 12550824099)) (lf 12175328513094859710530) (lf 13134550210374361710628)) (node (node (lf 2080595991) (lf 3162407) (lf 2080595991) (lf 2080595991)) (node (lf 101717107974297) (lf 131953475846196) (lf 101717107974297) (lf 101717107974297)) (lf 6107619411) (lf 1117024664621465828))) (node (node (node (lf 1630343) (lf 132507192090799) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3391845) (lf 127005338427555) (lf 127005338427555)) (node (lf 35738356244511) (lf 138555109113976) (lf 35738356244511) (lf 35738356244511)) (lf 67626341195803)) (node (node (lf 7748434236364146507923) (lf 136905708339416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 12214902838) (lf 3288719403) (lf 3288719403)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 88520954912905) (lf 3449251) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996995733) (lf 12482723857) (lf 103915996995733) (lf 103915996995733)) (lf 6241755211) (lf 1892455)) (node (node (lf 8191210140627843104918) (lf 3473717) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184537) (lf 12482838586) (lf 136902151184537) (lf 136902151184537)) (lf 48933972369429) (lf 131407546245291))) (node (node (node (lf 1286277) (lf 132507192107241) (lf 1286277) (lf 1286277)) (node (lf 15637717129) (lf 3539307) (lf 15637717129) (lf 15637717129)) (lf 105015911309487) (lf 8191345281055680184474)) (node (node (lf 117110136283283) (lf 16980599019) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 15436128358) (lf 16040452263) (lf 16040452263)) (lf 56629748359235) (lf 122060287901856)) (node (node (lf 102814874558611) (lf 3244303) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835947542) (lf 15704342545) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 15906611405) (lf 135805324288199)) (node (node (lf 1335331) (lf 3522875) (lf 1335331) (lf 1335331)) (node (lf 103916399648923) (lf 128655746220096) (lf 103916399648923) (lf 103916399648923)) (lf 990909030104334484) (lf 68726792478821)))) (node (node (node (node (lf 548899) (lf 139104127639757) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 3211601) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738221977645) (lf 138552693194836) (lf 35738221977645) (lf 35738221977645)) (lf 48934106603593)) (node (node (lf 1695903) (lf 679987) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 3187075) (lf 129205167038635) (lf 129205167038635)) (lf 869299194305118384) (lf 121510733455565)) (node (node (lf 84023517546408279781031942) (lf 1139548160517701820) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 12885426183) (lf 3959873587) (lf 3959873587)) (lf 99135164195684672269221896) (lf 15772442819)) (node (node (lf 10537361557) (lf 3244315) (lf 10537361557) (lf 10537361557)) (node (lf 31339772813337) (lf 136349643374616) (lf 31339772813337) (lf 31339772813337)) (lf 1712209) (lf 66528037642313))) (node (node (node (lf 565253) (lf 62129856929895) (lf 565253) (lf 565253)) (node (lf 56628540203047) (lf 3391835) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557138589) (lf 131956697071716) (lf 106115557138589) (lf 106115557138589)) (lf 16711885013)) (node (node (lf 1812127763) (lf 16577781975) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 1105925) (lf 11879686315) (lf 11879686315)) (lf 15235326147) (lf 52232909938719)) (node (node (lf 48930482233367) (lf 3162371) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339638579237) (lf 16107044871) (lf 31339638579237) (lf 31339638579237)) (lf 129206375243971) (lf 128108474425541)) (node (node (lf 6375858207) (lf 3309863) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184567) (lf 105565330604086) (lf 136902151184567) (lf 136902151184567)) (lf 6107586579) (lf 61030211084331))) (node (node (node (lf 684626317392527492) (lf 131407411994799) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879637157) (lf 3539301) (lf 11879637157) (lf 11879637157)) (lf 34638576148527) (lf 104576584816600607743361050)) (node (node (lf 46732801122323) (lf 136904768684216) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 12885991488) (lf 4228243495) (lf 4228243495)) (lf 97926681079912863791333380) (lf 14967087265)) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 589841) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 57731273252903)) (node (node (lf 10625473221738958618640) (lf 3408183) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638710399003) (lf 125356808634426) (lf 34638710399003) (lf 34638710399003)) (lf 12544200349672429731860) (lf 131407411765419))) (node (node (node (lf 1679517) (lf 132507192074417) (lf 1679517) (lf 1679517)) (node (lf 1044936280432230564) (lf 3285391) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 864796144299262110) (lf 9224371956382669815962)) (node (node (lf 117110136348821) (lf 16846250171) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126800) (lf 16107217008) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 56630151012419) (lf 7181475939)) (node (node (lf 120407194820755) (lf 3178773) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107957927) (lf 16643981329) (lf 101717107957927) (lf 101717107957927)) (lf 6376005711) (lf 9076870068535266394310)) (node (node (lf 6644080675) (lf 3440961) (lf 6644080675) (lf 6644080675)) (node (lf 105015911211163) (lf 14227767368) (lf 105015911211163) (lf 105015911211163)) (lf 52232641372183) (lf 68726792478765)))) (node (node (node (node (lf 1597573) (lf 132507057823917) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 3391829) (lf 15369281699) (lf 15369281699)) (node (lf 68723570810909) (lf 128657222615126) (lf 68723570810909) (lf 68723570810909)) (lf 48934106505241)) (node (node (lf 139273) (lf 2023635) (lf 139273) (lf 139273)) (node (lf 129205167022243) (lf 3416479) (lf 129205167022243) (lf 129205167022243)) (lf 869298094524989600) (lf 139103053766813)) (node (node (lf 118208171548823) (lf 778303) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840787) (lf 14227767303) (lf 3959840787) (lf 3959840787)) (lf 99135754527527676485861384) (lf 57731139264549)) (node (node (lf 12684894365) (lf 3211553) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136281) (lf 105565196386356) (lf 66524279136281) (lf 66524279136281)) (lf 16174948559) (lf 15638257893))) (node (node (node (lf 1613957) (lf 61030076833871) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3195229) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139100905971885) (lf 131956831289446) (lf 139100905971885) (lf 139100905971885)) (lf 1117012018962530456)) (node (node (lf 10134659219) (lf 2039929) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 1187845) (lf 11879686309) (lf 11879686309)) (lf 14161633475) (lf 6376054815)) (node (node (lf 84628054252200188107210760) (lf 3227907) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339638464533) (lf 16912449543) (lf 31339638464533) (lf 31339638464533)) (lf 129207314800843) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3260715) (lf 12819112095) (lf 12819112095)) (node (lf 12953526453) (lf 119858981978166) (lf 12953526453) (lf 12953526453)) (lf 14295916739) (lf 61030076801067))) (node (node (node (lf 237573) (lf 1080995317645164718) (lf 237573) (lf 237573)) (node (lf 11879637129) (lf 3457383) (lf 11879637129) (lf 11879637129)) (lf 4228341791) (lf 121510733439179)) (node (node (lf 46732801187861) (lf 8389615707) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 14228168788) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 14832836817)) (node (node (lf 1269787) (lf 3178765) (lf 1269787) (lf 1269787)) (node (lf 846776247694688404) (lf 14362001425) (lf 846776247694688404) (lf 846776247694688404)) (lf 13758980293) (lf 13208364209916567371814)) (node (node (lf 106113677910169) (lf 3522871) (lf 106113677910169) (lf 106113677910169)) (node (lf 94905178124558541550665754) (lf 136351925076026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 121510330785941) (lf 9224444023324234301610))) (node (node (node (lf 385041) (lf 132506789224625) (lf 385041) (lf 385041)) (node (lf 1044936280432214152) (lf 3424627) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 35738356260897) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 8389501021) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 16912523388) (lf 16174686383) (lf 16174686383)) (lf 127007486173379) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3162391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015642841255) (lf 98966247473176) (lf 105015642841255) (lf 105015642841255)) (lf 100949364644900102929465414) (lf 9076870068535266164902)) (node (node (lf 87650737709102135901454371) (lf 3342661) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 9224227824150620029082) (lf 15435874376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 12617996333166656798742) (lf 68726792429645)))) (node (node (node (node (lf 1335443) (lf 139104127590573) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 3539285) (lf 12148121765) (lf 12148121765)) (node (lf 106115557187741) (lf 125358956118106) (lf 106115557187741) (lf 106115557187741)) (lf 66526426865689)) (node (node (lf 1187977) (lf 2056371) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 3359103) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 6644342851) (lf 16980353229)) (node (node (lf 118209782210711) (lf 1024113) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170899) (lf 14630469639) (lf 12148170899) (lf 12148170899)) (lf 58829979623499) (lf 57731139018789)) (node (node (lf 14832607389) (lf 3178789) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023577) (lf 119858847760436) (lf 66524816023577) (lf 66524816023577)) (lf 5839167571) (lf 136905372803301))) (node (node (node (lf 581639) (lf 7449927759) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 3342687) (lf 12282355879) (lf 12282355879)) (node (lf 9298010295745849426076) (lf 136355146301546) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 51133398278171)) (node (node (lf 12013723795) (lf 136905775456473) (lf 12013723795) (lf 12013723795)) (node (lf 15906218149) (lf 10201636888) (lf 15906218149) (lf 15906218149)) (lf 46734143692867) (lf 14967070879)) (node (node (lf 101715094462613) (lf 3293443) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464594523139899412) (lf 12080021521) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173398221003) (lf 1062977070778040484)) (node (node (lf 14966579355) (lf 3211569) (lf 14966579355) (lf 14966579355)) (node (lf 16711622837) (lf 131953610063926) (lf 16711622837) (lf 16711622837)) (lf 14430134419) (lf 109412288176133265261609002))) (node (node (node (lf 9887797121271134814212) (lf 7584211025) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12416589989) (lf 3359083) (lf 12416589989) (lf 12416589989)) (lf 106115691405487) (lf 122610245066907)) (node (node (lf 99516071190675) (lf 1007675) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 14630821978) (lf 11745452199) (lf 11745452199)) (lf 8412670172895966150788) (lf 122060556402896)) (node (node (lf 50031738707987) (lf 3293453) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772698647) (lf 15301640209) (lf 31339772698647) (lf 31339772698647)) (lf 14832771277) (lf 13208364209366475784230)) (node (node (lf 10805813401) (lf 3391803) (lf 10805813401) (lf 10805813401)) (node (lf 105016045559979) (lf 117660629778496) (lf 105016045559979) (lf 105016045559979)) (lf 121510330671253) (lf 62129722712165))) (node (node (node (lf 9961593105864873607174) (lf 1085498367919390896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 3252619) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421873) (lf 68725718556701)) (node (node (lf 47830433718291) (lf 139105067180253) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607917) (lf 10200743943) (lf 132504104607917) (lf 132504104607917)) (lf 1035941177349128326) (lf 106993846205060452603936802)) (node (node (lf 2214830107) (lf 3293463) (lf 2214830107) (lf 2214830107)) (node (lf 7010591510958326464662) (lf 10201137176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16040730831) (lf 66527500755045)) (node (node (lf 15235063971) (lf 3490121) (lf 15235063971) (lf 15235063971)) (node (lf 1548349) (lf 16912449608) (lf 1548349) (lf 1548349)) (lf 122609976533143) (lf 110016824881924623227781164))))) (node (node (node (node (node (lf 286725) (lf 139104127639781) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3342667) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 128657088397396) (lf 33539064504365) (lf 33539064504365)) (lf 9076798002144061472918)) (node (node (lf 1433735) (lf 1007667) (lf 1433735) (lf 1433735)) (node (lf 129204361732267) (lf 3473785) (lf 129204361732267) (lf 129204361732267)) (lf 106115557105825) (lf 14832853197)) (node (node (lf 47832447049751) (lf 139105000063164) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959857203) (lf 12214919222) (lf 3959857203) (lf 3959857203)) (lf 57730333745221) (lf 15772475619)) (node (node (lf 6241361941) (lf 3522841) (lf 6241361941) (lf 6241361941)) (node (lf 9076653868811560468630) (lf 126454038577176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040714439) (lf 66528037642341))) (node (node (node (lf 73733) (lf 9298226494919463764140) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 3490135) (lf 1368103) (lf 1368103)) (node (lf 139100906021037) (lf 138553095848026) (lf 139100906021037) (lf 139100906021037)) (lf 16711885015)) (node (node (lf 1543675923) (lf 16712130791) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 3178881) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 1826911)) (node (node (lf 7896026205551422750854) (lf 8389599297) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 15436144742) (lf 12550824083) (lf 12550824083)) (lf 113813212455107) (lf 13134568224772871192612)) (node (node (lf 6375596059) (lf 3211559) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297269) (lf 136351522422836) (lf 136901614297269) (lf 136901614297269)) (lf 5839151171) (lf 1925227))) (node (node (node (lf 1122313) (lf 132507192058063) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3424613) (lf 127005875298467) (lf 127005875298467)) (lf 4362592315) (lf 104576584825608357357961290)) (node (node (lf 1220629) (lf 136905708339384) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 12482723845) (lf 3154468903) (lf 3154468903)) (lf 55530505183301) (lf 1004422578034032798)) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (node (lf 99517816152213) (lf 12483436602) (lf 99517816152213) (lf 99517816152213)) (lf 7315497035) (lf 57731273482311)) (node (node (lf 1318945) (lf 3506485) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 116560715481146) (lf 16711622809) (lf 16711622809)) (lf 51132995624981) (lf 130307900334251))) (node (node (node (lf 1417349) (lf 132507192107217) (lf 1417349) (lf 1417349)) (node (lf 15637881009) (lf 3178861) (lf 15637881009) (lf 15637881009)) (lf 105015911309471) (lf 9224371956933029675162)) (node (node (lf 99516339658901) (lf 16980599003) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 15704342533) (lf 16040583343) (lf 16040583343)) (lf 47834058006599) (lf 120960776274080)) (node (node (lf 120407060603027) (lf 3260687) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437233557518980268054) (lf 15704662122) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8707854109071898132676) (lf 128108608413863)) (node (node (lf 2617548835) (lf 3195197) (lf 2617548835) (lf 2617548835)) (node (lf 103916399583387) (lf 131954281152576) (lf 103916399583387) (lf 103916399583387)) (lf 990910679573102740) (lf 59930565189709)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127639725) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10773348923200854310916) (lf 3342673) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738221977629) (lf 119861129461846) (lf 35738221977629) (lf 35738221977629)) (lf 66526426882133)) (node (node (lf 1695919) (lf 1666398938913718322) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 3219847) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305118368) (lf 139103053766869)) (node (node (lf 100615582834835) (lf 139104060407996) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405347) (lf 12886007872) (lf 3691405347) (lf 3691405347)) (lf 99135754491495030974873608) (lf 15772442787)) (node (node (lf 12684861595) (lf 3277083) (lf 12684861595) (lf 12684861595)) (node (lf 66524279136309) (lf 138548666662936) (lf 66524279136309) (lf 66524279136309)) (lf 62127843434569) (lf 13282196226605860044872))) (node (node (node (lf 1122437) (lf 7584211051) (lf 1122437) (lf 1122437)) (node (lf 10846928735012479320070) (lf 3440987) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 139101174472885) (lf 136354743648356) (lf 139101174472885) (lf 139101174472885)) (lf 14564368537)) (node (node (lf 5570224147) (lf 16577781943) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 1089543) (lf 11611234469) (lf 11611234469)) (lf 13624729795) (lf 6376087631)) (node (node (lf 48932092846103) (lf 3187075) (lf 48932092846103) (lf 48932092846103)) (node (lf 33538661834789) (lf 16107233392) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 128108474425509)) (node (node (lf 86441664369572614550798358) (lf 3162411) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416639129) (lf 12214403126) (lf 12416639129) (lf 12416639129)) (lf 102157552558725185994768402) (lf 59930565173323))) (node (node (node (lf 237585) (lf 1080995317913796814) (lf 237585) (lf 237585)) (node (lf 12416508069) (lf 3359079) (lf 12416508069) (lf 12416508069)) (lf 34638576148511) (lf 104576584825607806998102042)) (node (node (lf 29139004497941) (lf 2056315) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 589829) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 14967054545)) (node (node (lf 7969822186296669536392) (lf 3178761) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 846777897163571364) (lf 1187912) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315497029) (lf 61029808365607)) (node (node (lf 10625612834976808796176) (lf 3424567) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 33539064487963) (lf 126456320278586) (lf 33539064487963) (lf 33539064487963)) (lf 12544182333624451366932) (lf 9224444023324234498250))) (node (node (node (lf 1679533) (lf 132507191877809) (lf 1679533) (lf 1679533)) (node (lf 1044931881714614408) (lf 3482023) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 864796144030826654) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 16846119099) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 16643981317) (lf 106114751783085) (lf 106114751783085)) (lf 56630687883331) (lf 6778806339)) (node (node (lf 120409073901723) (lf 3195157) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091751) (lf 16644186232) (lf 105015777091751) (lf 105015777091751)) (lf 6375989323) (lf 9076870068535266394278)) (node (node (lf 2886000675) (lf 3522881) (lf 2886000675) (lf 2886000675)) (node (lf 102816351084699) (lf 14362001480) (lf 102816351084699) (lf 102816351084699)) (lf 12617996333166656897094) (lf 68727060930661)))) (node (node (node (node (lf 1204359) (lf 139104396091597) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3424597) (lf 99517413499043) (lf 99517413499043)) (node (lf 95509714830349899919622172) (lf 131955757547606) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 66526426882073)) (node (node (lf 270353) (lf 2023603) (lf 270353) (lf 270353)) (node (lf 837765199746654370) (lf 3441021) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 14832804045)) (node (node (lf 118209782161559) (lf 7449862207) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282405043) (lf 14228185172) (lf 12282405043) (lf 12282405043)) (lf 1663051) (lf 59930162520101)) (node (node (lf 14832378013) (lf 3244321) (lf 14832378013) (lf 14832378013)) (node (lf 35737953542169) (lf 12080185396) (lf 35737953542169) (lf 35737953542169)) (lf 16174948557) (lf 136905372803303))) (node (node (node (lf 73735) (lf 61030076833839) (lf 73735) (lf 73735)) (node (lf 11745419427) (lf 3277149) (lf 11745419427) (lf 11745419427)) (node (lf 139100905971869) (lf 136354877866086) (lf 139100905971869) (lf 139100905971869)) (lf 1794139)) (node (node (lf 10403094675) (lf 8121032761) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 1089553) (lf 12685025453) (lf 12685025453)) (lf 15235375299) (lf 12913148743045081579550)) (node (node (lf 84628054252200188107194376) (lf 3252619) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11363464596172608782372) (lf 16912539772) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314768067) (lf 128108474179749)) (node (node (lf 14966595743) (lf 3309867) (lf 14966595743) (lf 14966595743)) (node (lf 106115288703129) (lf 125356540198966) (lf 106115288703129) (lf 106115288703129)) (lf 14295916691) (lf 61030076604459))) (node (node (node (lf 368645) (lf 1076488969238724782) (lf 368645) (lf 368645)) (node (lf 15637815463) (lf 3506535) (lf 15637815463) (lf 15637815463)) (lf 4228309039) (lf 121510733439131)) (node (node (lf 83417800140907063963435012) (lf 8389615675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 14362001413) (lf 11879702695) (lf 11879702695)) (lf 954875284410613892) (lf 14832836769)) (node (node (lf 32437539397651) (lf 3195149) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163456660) (lf 14362484822) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 108202919607636519910162470)) (node (node (lf 10805829785) (lf 3178809) (lf 10805829785) (lf 10805829785)) (node (lf 94905178124558541550600218) (lf 138550948364346) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 121510599237829) (lf 9224435015574619766954))) (node (node (node (lf 647185) (lf 1085498367919587536) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 3473779) (lf 1400875) (lf 1400875)) (lf 4362592289) (lf 68725718605901)) (node (node (lf 7822230220957885309060) (lf 8389500989) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132504104607919) (lf 1187847) (lf 132504104607919) (lf 132504104607919)) (lf 127008023044291) (lf 6913024035)) (node (node (lf 981886983952629915) (lf 3211543) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015642841239) (lf 100065759117336) (lf 105015642841239) (lf 105015642841239)) (lf 14027448523) (lf 9076870067985174806694)) (node (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (node (lf 9224227824150619963546) (lf 15704342600) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 12617996332616565440534) (lf 68726792429613)))) (node (node (node (node (lf 1597587) (lf 9298240007368016167116) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 3359063) (lf 15369347237) (lf 15369347237)) (node (lf 139101174472891) (lf 126458467762266) (lf 139101174472891) (lf 139101174472891)) (lf 66526426767385)) (node (node (lf 1319057) (lf 1859795) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 3383707) (lf 1417261) (lf 1417261)) (lf 5033746499) (lf 16980353181)) (node (node (lf 6715326495144419672198) (lf 1024065) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12550856883) (lf 14630838362) (lf 12550856883) (lf 12550856883)) (lf 58829979639883) (lf 59930162274341)) (node (node (lf 8117414157133615939732) (lf 3195173) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11511308769138242404376) (lf 125356405981236) (lf 11511308769138242404376) (lf 11511308769138242404376)) (lf 6107603027) (lf 16175145189))) (node (node (node (lf 1122439) (lf 7449927727) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 3514795) (lf 15503581351) (lf 15503581351)) (node (lf 9298023808193998979228) (lf 138554169589866) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 52232909905995)) (node (node (lf 14161207443) (lf 136905775456441) (lf 14161207443) (lf 14161207443)) (node (lf 15906349229) (lf 12080021509) (lf 15906349229) (lf 15906349229)) (lf 55530236715075) (lf 14967038159)) (node (node (lf 88520954929289) (lf 3326211) (lf 88520954929289) (lf 88520954929289)) (node (lf 11363464596172608667668) (lf 12080783412) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173398212802) (lf 1044961022799544484)) (node (node (lf 12819095703) (lf 3375413) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280857) (lf 136351656640566) (lf 136901614280857) (lf 136901614280857)) (lf 14698569923) (lf 109412288176132714901618730))) (node (node (node (lf 1286289) (lf 7584210993) (lf 1286289) (lf 1286289)) (node (lf 11879620745) (lf 3391851) (lf 11879620745) (lf 11879620745)) (lf 106115691405471) (lf 122610245001371)) (node (node (lf 117108257235091) (lf 8255266907) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 15301640197) (lf 12819226795) (lf 12819226795)) (lf 1026937276964839556) (lf 999920078052524192)) (node (node (lf 10404224882845128286226) (lf 3326221) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307680279) (lf 15302008932) (lf 34638307680279) (lf 34638307680279)) (lf 15906513101) (lf 135805726957799)) (node (node (lf 12953329821) (lf 3440955) (lf 12953329821) (lf 12953329821)) (node (lf 105016045559963) (lf 119859653066816) (lf 105016045559963) (lf 105016045559963)) (lf 990910679573217476) (lf 68727060930667))) (node (node (node (lf 1302673) (lf 1085498367650955440) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 3375481) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421857) (lf 12839352759550854397980)) (node (node (lf 30238650343447) (lf 139105067180221) (lf 30238650343447) (lf 30238650343447)) (node (lf 16174817457) (lf 10201653272) (lf 16174817457) (lf 16174817457)) (lf 1035945575395639430) (lf 15504023779)) (node (node (lf 1946378261) (lf 3375385) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925158) (lf 116558433779736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13893198023) (lf 57731273498697)) (node (node (lf 11476983971) (lf 3539273) (lf 11476983971) (lf 11476983971)) (node (lf 35738222026805) (lf 117661971955796) (lf 35738222026805) (lf 35738222026805)) (lf 9076798002144061571270) (lf 132507057873125))))) (node (node (node (node (node (lf 286739) (lf 130307900350669) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3440975) (lf 55528894275619) (lf 55528894275619)) (node (lf 33539064504349) (lf 131955623329876) (lf 33539064504349) (lf 33539064504349)) (lf 9076798001593970114710)) (node (node (lf 1695879) (lf 811091) (lf 1695879) (lf 1695879)) (node (lf 102815948431523) (lf 3506553) (lf 102815948431523) (lf 102815948431523)) (lf 106115288670369) (lf 16980353243)) (node (node (lf 84022336846697872777953286) (lf 139104999932092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 12482723847) (lf 3557187619) (lf 3557187619)) (lf 57729259970569) (lf 15504007363)) (node (node (lf 6241624093) (lf 3162395) (lf 6241624093) (lf 6241624093)) (node (lf 1515577) (lf 128653061865496) (lf 1515577) (lf 1515577)) (lf 16040845519) (lf 62129454227529))) (node (node (node (lf 172037) (lf 9298240007367613317292) (lf 172037) (lf 172037)) (node (lf 30239724199971) (lf 3539287) (lf 30239724199971) (lf 30239724199971)) (node (lf 139100906021021) (lf 126459138850916) (lf 139100906021021) (lf 139100906021021)) (lf 14564384921)) (node (node (lf 1812111379) (lf 16712130775) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 3211649) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 52232909938767)) (node (node (lf 1253401) (lf 8389533761) (lf 1253401) (lf 1253401)) (node (lf 6863008549520194945170) (lf 15704342535) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 120410416455883) (lf 13134568226422339960868)) (node (node (lf 4228112407) (lf 3227943) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 138550545711156) (lf 12953526455) (lf 12953526455)) (lf 5839151123) (lf 61030211084387))) (node (node (node (lf 9739988966106397196292) (lf 132507192058031) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 3457381) (lf 127005875364007) (lf 127005875364007)) (lf 4362592311) (lf 104576584825608357357961242)) (node (node (lf 29138736029715) (lf 136905708208312) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 12483338298) (lf 4228243499) (lf 4228243499)) (lf 55531042054213) (lf 14967087321)) (node (node (lf 119307280490633) (lf 3514795) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916265447589) (lf 12885426193) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 57731273482279)) (node (node (lf 35736342749209) (lf 3522869) (lf 35736342749209) (lf 35736342749209)) (node (lf 9150449853405433594008) (lf 117660227125306) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 46734814781461) (lf 130307900137643))) (node (node (node (lf 1679493) (lf 132507192107185) (lf 1679493) (lf 1679493)) (node (lf 15637815433) (lf 3309933) (lf 15637815433) (lf 15637815433)) (lf 864796144299327662) (lf 9224371956933029609626)) (node (node (lf 117108525703317) (lf 16980598971) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 15704563818) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 1859683)) (node (node (lf 120409073885339) (lf 3326223) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437260579666835849238) (lf 16107044881) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1695823) (lf 131407143526567)) (node (node (lf 2885984291) (lf 3350935) (lf 2885984291) (lf 2885984291)) (node (lf 105015911276715) (lf 136352327729216) (lf 105015911276715) (lf 105015911276715)) (lf 1761367) (lf 59930565189677)))) (node (node (node (node (lf 1204357) (lf 139104396091621) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 3342675) (lf 11611185315) (lf 11611185315)) (node (lf 68723839311925) (lf 125358687682646) (lf 68723839311925) (lf 68723839311925)) (lf 48934106603545)) (node (node (lf 927837191354318982) (lf 2056439) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361715875) (lf 3375485) (lf 129204361715875) (lf 129204361715875)) (lf 869299194305052832) (lf 121510733455517)) (node (node (lf 118207768879251) (lf 909407) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405331) (lf 589831) (lf 3691405331) (lf 3691405331)) (lf 99135754527523827993837576) (lf 8634112179769926238370)) (node (node (lf 14832345243) (lf 3522847) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558553) (lf 100067638165556) (lf 35737953558553) (lf 35737953558553)) (lf 12396716465226540220432) (lf 132506789404901))) (node (node (node (lf 1220741) (lf 7584211047) (lf 1220741) (lf 1220741)) (node (lf 10847144907794593103878) (lf 3490139) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139101174472877) (lf 138553766936676) (lf 139101174472877) (lf 139101174472877)) (lf 136903762026649)) (node (node (lf 5570256915) (lf 16577650871) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 1106053) (lf 12684992683) (lf 12684992683)) (lf 14161600707) (lf 6376087583)) (node (node (lf 84628054252200188107210772) (lf 3195139) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 29140480991253) (lf 16643981319) (lf 29140480991253) (lf 29140480991253)) (lf 120410416439491) (lf 130307497681093)) (node (node (lf 10805829787) (lf 3195179) (lf 10805829787) (lf 10805829787)) (node (lf 16711622839) (lf 116560447045686) (lf 16711622839) (lf 16711622839)) (lf 14430150867) (lf 59930565173291))) (node (node (node (lf 368657) (lf 1080995317913796782) (lf 368657) (lf 368657)) (node (lf 15637733541) (lf 3408231) (lf 15637733541) (lf 15637733541)) (lf 4228341815) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 1024123) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 1089608) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 14967054497)) (node (node (lf 7969822190145161576584) (lf 3211529) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 846777897163571348) (lf 14227767313) (lf 846777897163571348) (lf 846777897163571348)) (lf 7315628109) (lf 61029808136231)) (node (node (lf 106113677910173) (lf 3473719) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638576115755) (lf 128655343566906) (lf 34638576115755) (lf 34638576115755)) (lf 12544200348022960848916) (lf 9224444023324234498218))) (node (node (node (lf 918828892453732484) (lf 132507057856721) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1044936279761125512) (lf 3359091) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 860289795624386718) (lf 51133398294605)) (node (node (lf 7822122132367603810436) (lf 2072701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 16644087928) (lf 132503030849709) (lf 132503030849709)) (lf 56630687948871) (lf 6778806307)) (node (node (lf 120409073868947) (lf 3227925) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015777091735) (lf 16912449553) (lf 105015777091735) (lf 105015777091735)) (lf 7449731147) (lf 8781695141208057757862)) (node (node (lf 3422871587) (lf 3547567) (lf 3422871587) (lf 3422871587)) (node (lf 7010609527555859234970) (lf 14630469704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12617996333166656897046) (lf 62129722662989)))) (node (node (node (node (lf 1335431) (lf 139104396091565) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3473749) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557187765) (lf 136353804124246) (lf 106115557187765) (lf 106115557187765)) (lf 66526426865737)) (node (node (lf 401425) (lf 2056419) (lf 401425) (lf 401425)) (node (lf 1053937981860438178) (lf 3473789) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 16980353237)) (node (node (lf 118208171532435) (lf 1720442135247568958) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550840499) (lf 14362001415) (lf 12550840499) (lf 12550840499)) (lf 58829174317131) (lf 55531981545509)) (node (node (lf 12684861589) (lf 3293473) (lf 12684861589) (lf 12684861589)) (node (lf 66524816023605) (lf 116560312827956) (lf 66524816023605) (lf 66524816023605)) (lf 1080978823360118928) (lf 16175145191))) (node (node (node (lf 188423) (lf 7449960527) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 3342685) (lf 12282290339) (lf 12282290339)) (node (lf 7084401006900703232156) (lf 138553901154406) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 52233044189211)) (node (node (lf 14161191059) (lf 8120901689) (lf 14161191059) (lf 14161191059)) (node (lf 15906250925) (lf 1187973) (lf 15906250925) (lf 15906250925)) (lf 8338874188302428700867) (lf 14967070935)) (node (node (lf 88520954929301) (lf 3260675) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608782356) (lf 10200743953) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 981897982156300482) (lf 130307497435301)) (node (node (lf 10671579287) (lf 3440943) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184565) (lf 126456051843126) (lf 136902151184565) (lf 136902151184565)) (lf 14698602707) (lf 58830516477995))) (node (node (node (lf 630789) (lf 1974385) (lf 630789) (lf 630789)) (node (lf 15637880999) (lf 3539303) (lf 15637880999) (lf 15637880999)) (lf 4228309023) (lf 121510733373595)) (node (node (lf 83418980732527781374738436) (lf 1007723) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 14362386518) (lf 12819243183) (lf 12819243183)) (lf 1026932878448541828) (lf 14832771233)) (node (node (lf 50031738724379) (lf 3244301) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 14630469649) (lf 1499191) (lf 1499191)) (lf 15906480331) (lf 13208337187768711561254)) (node (node (lf 12953329823) (lf 3211577) (lf 12953329823) (lf 12953329823)) (node (lf 94905178115550791936065562) (lf 12885491776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 121510599237781) (lf 9224444022773874507946))) (node (node (node (lf 385055) (lf 1085498367919587504) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 3506547) (lf 58827831877675) (lf 58827831877675)) (lf 96716463925156082222497824) (lf 68725718605853)) (node (node (lf 1237015) (lf 8389369917) (lf 1237015) (lf 1237015)) (node (lf 12953460909) (lf 1105937) (lf 12953460909) (lf 12953460909)) (lf 127008023109831) (lf 7181459523)) (node (node (lf 981886983818403986) (lf 3227927) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015642742935) (lf 102264782405656) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 1908841)) (node (node (lf 11476967587) (lf 3408201) (lf 11476967587) (lf 11476967587)) (node (lf 9224218816401005428890) (lf 16107044936) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 119311441748167) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1597603) (lf 9298240007368016167084) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 3408215) (lf 15369412773) (lf 15369412773)) (node (lf 103916399665325) (lf 128657491050586) (lf 103916399665325) (lf 103916399665325)) (lf 14564384981)) (node (node (lf 1450129) (lf 1859763) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 3408255) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 139103053717709)) (node (node (lf 7895918115861830975622) (lf 991345) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12282388643) (lf 15301640199) (lf 12282388643) (lf 12282388643)) (lf 58829979607107) (lf 13134568226422340206660)) (node (node (lf 1302559) (lf 3227941) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 126455917625396) (lf 106115288719541) (lf 106115288719541)) (lf 5704933443) (lf 16712016101))) (node (node (node (lf 1237127) (lf 132507192090855) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 3342691) (lf 15503646887) (lf 15503646887)) (node (lf 1564735) (lf 136355548954736) (lf 1564735) (lf 1564735)) (lf 52232909905947)) (node (node (lf 12013756563) (lf 136905775325369) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 12080685108) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505150531) (lf 14967038111)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447603) (lf 12214255633) (lf 103916265447603) (lf 103916265447603)) (lf 1679437) (lf 1062975421309026468)) (node (node (lf 14966579351) (lf 3391797) (lf 14966579351) (lf 14966579351)) (node (lf 12953526425) (lf 138550679928886) (lf 12953526425) (lf 12953526425)) (lf 14698569875) (lf 138004750246123))) (node (node (node (lf 1417361) (lf 7584194665) (lf 1417361) (lf 1417361)) (node (lf 15637815461) (lf 3441003) (lf 15637815461) (lf 15637815461)) (lf 106115691372719) (lf 120410684874907)) (node (node (lf 99516339626131) (lf 8255266875) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 15301910628) (lf 16040452267) (lf 16040452267)) (lf 1630279) (lf 122060556402848)) (node (node (lf 10404368998033204142098) (lf 3162383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 30239992635415) (lf 15435874321) (lf 30239992635415) (lf 30239992635415)) (lf 14832738501) (lf 131407277777095)) (node (node (lf 12953329817) (lf 3473723) (lf 12953329817) (lf 12953329817)) (node (lf 138001528627387) (lf 125357211287616) (lf 138001528627387) (lf 138001528627387)) (lf 990910679573217428) (lf 62129722712141))) (node (node (node (lf 1433745) (lf 1085497268139327664) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 3408249) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389089) (lf 12839492372788972978204)) (node (node (lf 47830836387863) (lf 139105067049149) (lf 47830836387863) (lf 47830836387863)) (node (lf 8855301943827497320592) (lf 12080021511) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1035945575865442438) (lf 15772459235)) (node (node (lf 4093878299) (lf 3408153) (lf 4093878299) (lf 4093878299)) (node (lf 9076653869361651925142) (lf 117657945423896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14966972619) (lf 66528037642343)) (node (node (lf 12013854883) (lf 3162443) (lf 12013854883) (lf 12013854883)) (node (lf 35738222026797) (lf 119860995244116) (lf 35738222026797) (lf 35738222026797)) (lf 8191327264458147414166) (lf 139104396091627))))) (node (node (node (node (node (lf 548883) (lf 130307900350637) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 3178833) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860085) (lf 136353669906516) (lf 68723570860085) (lf 68723570860085)) (lf 1777753)) (node (node (lf 1433759) (lf 811059) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 3539321) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 14832853149)) (node (node (lf 84023517438318590189256710) (lf 1139548160517701820) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 12483354682) (lf 3557187603) (lf 3557187603)) (lf 99135754527527676485877828) (lf 15504007331)) (node (node (lf 10805813403) (lf 3195163) (lf 10805813403) (lf 10805813403)) (node (lf 35737953558581) (lf 131951596797976) (lf 35737953558581) (lf 35737953558581)) (lf 8781650092566125297862) (lf 66527500738633))) (node (node (node (lf 303109) (lf 1957999) (lf 303109) (lf 303109)) (node (lf 56628540137507) (lf 3359067) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557138605) (lf 128658162139236) (lf 106115557138605) (lf 106115557138605)) (lf 136903762043033)) (node (node (lf 3422724115) (lf 16712130743) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 57349) (lf 7315365933) (lf 7315365933)) (lf 14161584323) (lf 6376087639)) (node (node (lf 31338296188951) (lf 1729450434685173824) (lf 31338296188951) (lf 31338296188951)) (node (lf 1482805) (lf 15704580202) (lf 1482805) (lf 1482805)) (lf 120410282221763) (lf 130307766132963)) (node (node (lf 6375596055) (lf 3260711) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719513) (lf 102266795671606) (lf 106115288719513) (lf 106115288719513)) (lf 6107586627) (lf 61030211084363))) (node (node (node (lf 9740205138888510980100) (lf 131407411994831) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 3506533) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4362592287) (lf 104576584825608357357895706)) (node (node (lf 46730922074131) (lf 1121531562716496056) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 12885426181) (lf 7449468971) (lf 7449468971)) (lf 55531042086981) (lf 14967087313)) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447573) (lf 12886089792) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 61029942616103)) (node (node (lf 35736342732825) (lf 3359031) (lf 35736342732825) (lf 35736342732825)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (lf 12544200349672429731908) (lf 138004750229675))) (node (node (node (lf 1417373) (lf 132507192074449) (lf 1417373) (lf 1417373)) (node (lf 828759099600830600) (lf 3342701) (lf 828759099600830600) (lf 828759099600830600)) (lf 864796144299327646) (lf 9224362949183415074970)) (node (node (lf 117110136316053) (lf 16846250203) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 16107044869) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 6913040483)) (node (node (lf 102815008776339) (lf 3490067) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437260579116744491030) (lf 16107315312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 3422855203) (lf 3408193) (lf 3422855203) (lf 3422855203)) (node (lf 105015911276699) (lf 138551351017536) (lf 105015911276699) (lf 105015911276699)) (lf 52232641470487) (lf 68726792478797)))) (node (node (node (node (lf 1335429) (lf 132507057823949) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 3375445) (lf 12148056227) (lf 12148056227)) (node (lf 68723570810925) (lf 126458199326806) (lf 68723570810925) (lf 68723570810925)) (lf 66526426882121)) (node (node (lf 1187857) (lf 2023651) (lf 1187857) (lf 1187857)) (node (lf 129205167055019) (lf 3391869) (lf 129205167055019) (lf 129205167055019)) (lf 869299194036617376) (lf 139103053766861)) (node (node (lf 100615985504407) (lf 909375) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840803) (lf 1105992) (lf 3959840803) (lf 3959840803)) (lf 99135754527527676485877768) (lf 1876069)) (node (node (lf 10805813397) (lf 3178785) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023607) (lf 102266661453876) (lf 66524816023607) (lf 66524816023607)) (lf 14027448525) (lf 136904835916005))) (node (node (node (lf 1351813) (lf 7449960551) (lf 1351813) (lf 1351813)) (node (lf 10847144912192639614982) (lf 3539291) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 139101174472861) (lf 128658296356966) (lf 139101174472861) (lf 139101174472861)) (lf 16711884953)) (node (node (lf 82814444134824463330082835) (lf 1117028512710705334) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 139269) (lf 15906218155) (lf 15906218155)) (lf 15235342531) (lf 6376054863)) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33538930286613) (lf 16644104312) (lf 33538930286613) (lf 33538930286613)) (lf 129206509461699) (lf 125909316706469)) (node (node (lf 10805829783) (lf 3244331) (lf 10805829783) (lf 10805829783)) (node (lf 136901614297241) (lf 117659958689846) (lf 136901614297241) (lf 136901614297241)) (lf 14698586323) (lf 59930564976683))) (node (node (node (lf 630801) (lf 1080995317913600174) (lf 630801) (lf 630801)) (node (lf 12416589991) (lf 3424615) (lf 12416589991) (lf 12416589991)) (lf 4228341807) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 8389615723) (lf 46732801155093) (lf 46732801155093)) (node (lf 91277957943850287122169894) (lf 14227767301) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377182403) (lf 14966988961)) (node (node (lf 7969822190145161560200) (lf 3326217) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 828761849185206420) (lf 14228267092) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432139) (lf 13208364209916567371846)) (node (node (lf 10805829789) (lf 3506487) (lf 10805829789) (lf 10805829789)) (node (lf 94905178124558541550665770) (lf 131953878499386) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544200349672429617172) (lf 8781713157805590528170))) (node (node (node (lf 253969) (lf 132507057660081) (lf 253969) (lf 253969)) (node (lf 1044936280432230536) (lf 3391859) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1581121) (lf 68725718605909)) (node (node (lf 7822230218758660702340) (lf 8389615725) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953460911) (lf 16912449541) (lf 12953460911) (lf 12953460911)) (lf 118211393151171) (lf 7181492323)) (node (node (lf 837756402579759250) (lf 3277077) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 135802505339063) (lf 16912621692) (lf 135802505339063) (lf 135802505339063)) (lf 6375989319) (lf 9076843046387410583718)) (node (node (lf 6644129827) (lf 3457347) (lf 6644129827) (lf 6644129827)) (node (lf 9224227824150620029098) (lf 15301640264) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 12617969311018801217558) (lf 62129722662957)))) (node (node (node (node (lf 1597575) (lf 139104127590605) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3490133) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557187757) (lf 138552827412566) (lf 106115557187757) (lf 106115557187757)) (lf 48933972287513)) (node (node (lf 663569) (lf 2056403) (lf 663569) (lf 663569)) (node (lf 1053944579064430763) (lf 3539325) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570601027) (lf 14832803997)) (node (node (lf 118209782145171) (lf 1024121) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170915) (lf 14362402902) (lf 12148170915) (lf 12148170915)) (lf 50032947060803) (lf 59930430971941)) (node (node (lf 14832345237) (lf 3424547) (lf 14832345237) (lf 14832345237)) (node (lf 66524279119897) (lf 117659824472116) (lf 66524279119897) (lf 66524279119897)) (lf 1728595) (lf 16712016103))) (node (node (node (lf 319495) (lf 7449960495) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 3318163) (lf 15503515811) (lf 15503515811)) (node (lf 9298023808194401632412) (lf 131957099724906) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 51133398278219)) (node (node (lf 10403111059) (lf 1693419987324829752) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 10200743941) (lf 12684992677) (lf 12684992677)) (lf 1613893) (lf 14967070927)) (node (node (lf 84122774184073) (lf 3285391) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363446580124630417428) (lf 10201735192) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053955576194228418) (lf 1062977070778040516)) (node (node (lf 12819095707) (lf 3178801) (lf 12819095707) (lf 12819095707)) (node (lf 12416622745) (lf 128655075131446) (lf 12416622745) (lf 12416622745)) (lf 14430134467) (lf 109412288176133265261609034))) (node (node (node (lf 630829) (lf 7584211053) (lf 630829) (lf 630829)) (node (lf 15637733513) (lf 3178857) (lf 15637733513) (lf 15637733513)) (lf 106115691405495) (lf 122610245066955)) (node (node (lf 86321931657363) (lf 1007707) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 14630469637) (lf 16040468655) (lf 16040468655)) (lf 1026937276495052932) (lf 14564335777)) (node (node (lf 50031738740763) (lf 3260685) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638441930775) (lf 14630920282) (lf 34638441930775) (lf 34638441930775)) (lf 14027432133) (lf 13208364209916567142438)) (node (node (lf 106113677893785) (lf 3359035) (lf 106113677893785) (lf 106113677893785)) (node (lf 94905178124557991190806554) (lf 116561118134336) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 119311307415701) (lf 1941613))) (node (node (node (lf 647199) (lf 8892402629997261095088) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 3539315) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421881) (lf 68725718556749)) (node (node (lf 30238247673875) (lf 14020088513050138345532) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686381) (lf 1187975) (lf 16174686381) (lf 16174686381)) (lf 963883583311200390) (lf 7181459491)) (node (node (lf 1286173) (lf 3277079) (lf 1286173) (lf 1286173)) (node (lf 135802505322663) (lf 105563317338136) (lf 135802505322663) (lf 135802505322663)) (lf 14966989007) (lf 62129454243941)) (node (node (lf 12013838499) (lf 3457353) (lf 12013838499) (lf 12013838499)) (node (lf 9224227823600260169882) (lf 16643981384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 122610110881991) (lf 110016824881924623630434348)))) (node (node (node (node (lf 873787397950718084) (lf 8855504637150434525356) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3424599) (lf 125906229502117) (lf 125906229502117)) (node (lf 103916399665309) (lf 131956025983066) (lf 103916399665309) (lf 103916399665309)) (lf 136903762043093)) (node (node (lf 1712273) (lf 1728691) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 3441023) (lf 4094009387) (lf 4094009387)) (lf 6644392003) (lf 139103053717661)) (node (node (lf 7896026202252887867526) (lf 991297) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12282388627) (lf 15301927012) (lf 12282388627) (lf 12282388627)) (lf 12175256455500821782594) (lf 13134568226422340206628)) (node (node (lf 2214846487) (lf 3309861) (lf 2214846487) (lf 2214846487)) (node (lf 12416639157) (lf 128654940913716) (lf 12416639157) (lf 12416639157)) (lf 5704933395) (lf 16712081641))) (node (node (node (lf 1368199) (lf 132507192090831) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3375461) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356244535) (lf 138554572243056) (lf 35738356244535) (lf 35738356244535)) (lf 52232909840411)) (node (node (lf 14161240211) (lf 136904835801273) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 12214255621) (lf 1433647) (lf 1433647)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 119307280507017) (lf 3416479) (lf 119307280507017) (lf 119307280507017)) (node (lf 103915996995749) (lf 12215001142) (lf 103915996995749) (lf 103915996995749)) (lf 5167996997) (lf 1062977070777794724)) (node (node (lf 14966841503) (lf 3424565) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 105565599039546) (lf 16711688377) (lf 16711688377)) (lf 1744981) (lf 131407546245323))) (node (node (node (lf 1679505) (lf 7584194609) (lf 1679505) (lf 1679505)) (node (lf 15637880997) (lf 3457387) (lf 15637880997) (lf 15637880997)) (lf 106115691372703) (lf 9224371956933029675210)) (node (node (lf 117108525670547) (lf 8255135803) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 15435874309) (lf 12819226791) (lf 12819226791)) (lf 47833655337027) (lf 122060556337312)) (node (node (lf 120407194837147) (lf 3211535) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835947558) (lf 15436226662) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 15906480325) (lf 131407277777063)) (node (node (lf 7084274890716363292816) (lf 3506491) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 103916399648939) (lf 126456722931776) (lf 103916399648939) (lf 103916399648939)) (lf 972894631594852500) (lf 62129722712109))) (node (node (node (lf 1695889) (lf 1007715) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 3424633) (lf 96218878664867) (lf 96218878664867)) (lf 106115691323553) (lf 12839492372788570325020)) (node (node (lf 47832447000599) (lf 139104127525053) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466419) (lf 12080701492) (lf 1466419) (lf 1466419)) (lf 48933166964805) (lf 15369789635)) (node (node (lf 6241361947) (lf 3473689) (lf 6241361947) (lf 6241361947)) (node (lf 9076626847213796245654) (lf 119856968712216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16040714443) (lf 62129454243913)) (node (node (lf 12013887651) (lf 3195211) (lf 12013887651) (lf 12013887651)) (node (lf 35738222026781) (lf 125358553464916) (lf 35738222026781) (lf 35738222026781)) (lf 9076798002144061571222) (lf 132507057873101))))))
set_option maxRecDepth 524288 in
private def p2460513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x230a118c0f50342049c094893701fe343c3ba8abf044608c417f86a511562b7c3be877915ce345c56d46a585fe088c1bf83a5123e2b1a118c0f50342049c094893701fe343c3ba8abf0446070c118889311562b7c3be877915ce2b6c48f8ac7074a0bec1bc8d1908ae2aec56189a507f21242118c775157e088c0d080f500a22abc0138025000600045538d1b15760cdc4dd894913ae286c5368a990e8a08bc56f89a1134624ac497898f130e056c0ae85a119b21a9411881cb05860fec1e747458e8a1d1c6754d0f957e088c0e18027004a343c57583ad114e33441bf838115760bfc44c831b087a2b0c699833b137a24fc4fa8d3f15be23644d24d458a6619a269fc02900461e5c6318d3789ba14345654d33956200841fc840707f62bbc5638903120a12442b082f519bb1a6c03649a580a22abc013802500060004553833b137625244eb8a1b079e0b0c11589a3134a24bc499898712c2057466e80789a1f2afc11189a7934e221c6878adb05fe2474573879b1a2f247c56383a505f60de468c845715760c0c5614ccd8d02198a4d3c027004a269c56f88ab1a3634cc55d49c5928e27124d3cab1004234dc68b8abb15b60c4c1cf8d1b043a0d3c447834b032a2474573879b197d24de1118127034203d4028800300022a9c5698ccd0eea351455f8109115a25cc4bb8d1b125e24dc55d8987134e056c0ae822b045e0c0c46f82c9058634fc5758cfb137625244eb8d01079e0fec5634d45999a2b4c094812706ba35146a58aea9a9f0efc17d826e9a9b188c4604d4b8eea347a6a2cd451a9322a46a3cd3f15bd35161118d3f15be247c5638d4315b61e1c5654d438eea00a4013802500461bec3b784dd15961e2457382fb1a322aec19b89bd127e27d448b850915de16246a0c80d10f934fe3c08aca9a7b10b40364ccd95a6088c09381a101ea0144557800300022a9c6668abf021222b44b8897312ee24ac4978937131e261c4d3815b02ba08ac46f82c90586346c55d830319f626ec4a489d7079e0fec0e54d37804e0094699c8b714fa2a444de83369a370c4c1cf837e999b2b4c0948127034203d40148027004a0d746668aeb114a347c3ce879715962b6c56f86e71a6e220468d8d329a77172c69cc945142d34de45286231a6b00a401380230e4228fc5208949127e29b44fa888b0a1a165c26e86009a672b3c698c7211a5f172c696ca4514d62852695ca171a5328ec4e14d27877e230a692ca911421348e1dc88c69a43323c4e04d1f8c46347645288c09a3716b430e85ff0d6a235c56b4ccd824a247c5698223004e00945638ccd11522b7c68b8adb123a2b9c17d879b116e29f449f89bd066e2aec68cc3b1043a09a268aca9b153133365638ad304462ac45548027004a00846668d1515be22dc53e893f137a0cdc55d83b11a2e2b6c10e804904d9345e3738d0e9a2b00a40118acb116e2a0c4a189f70a1a13743b786e50df6343c56d4ccd80a22abc5538ccd1a2e2b7c1148d149a2f00a401280230f222b6c5658d0f116e221453e8a83127e250c50889f70b96143456784dd0b5a18743004d1580f22574689c92b131e072a688ccc914f5343e01480270e42328445b4d0d89ca1d3a685c6e70e4134264fb8a6b1505341e4668aee995324141fa89030d3615846544d01914e3402682c629118108c65578003154e01e411889611a0729e44d24d018752230a67fc94913ad33f61ce837e99f70c0c67cc027004a0cda67bc3a9118933d61da8cf3866e2aea678c78f118133be28689f9928a27e2676c80311c2240a675c9150bce222a674c5eb19cf2454672ca1f19c72a0454f4ce1876a230a66fc6ef111533762d086a509da17aa66dc39d19a533662f584dd0ede1b944454cd78b36172a666cacb199a33564fb8943150622da666c02900463332669c42b0921334618988a707460dfa667c7931181333628685670a2126c653489b099970c0c203833299932a6c5254cc7898a1c82662c6e70e3d330e46d859b1115329e2a98ca6998316b430f85fe997f1cec39c855f102201b265ec73b0e72157c2694cad8b0632b265dc2910fa932e637487d90f7132de11b87970edd32d6421808c9967228c4504cb18dd21f843db4caf95362962656c2e3011932ae37487ba99530abc0364ca78aaa2402652c89f07c2198a651c28107e532865208a9114f9327e0818101192d32761af87511937273464cca6b14a1325e113822918c331840054c9587e206fc3314c9382da198a648c4bf0e39323e4a18a44991b03fc1b04c8b8bda1724643cc871435322649f89bd0669321e4a48a0e990b1e7439b4c8393760cd2636c00b040e31b2640c68f00d931fe2128c6698fb1f343ea82bb0aaa01b263dc2df040131e6545899092bf257c4a9c059125e254a63bc8290ea131d6494800a98e71c2429987d298e30344637c00b18db01644948a8912a131ae54d89c698d325242738a4b0e9d319e405880900d9319618a841507e1318e44e889318a1318603c892d1516257a62fc95f00f131764a08a9298b729b454d8a7a98b312a425287ca98af16dc2dc801e98ab08dc3b74c5382261802628c23d0edd313e07085de989b083c1a74c4b81ce0d3a624c3951751311e6228ba9072a2e32622c38b071e2e42621cc43185630cc3bb8c3c9887310c612877d1851310e3bc87831861) (q (ReplayFast.packedGroup 6 0x2b4c45681270c0e04ac67b860715d62b4c4568053155e000c5538ac71aaa2aec67d830307f626ec4de8949127e275c54c89e7079e11d4160807904fa33d63558835122904a6569812702a200940118abf02522b1c67a835706b6367c5758d95026625f449f89bd087a11345618027004a0cdc48b8abb1a262bba6cfcac7114a366e1df8d4a9b33367c5634d43876a231268cca91137933d609380250046366c1ac835d1b3204cc4be8981127e25144de8a8519ea2bac6a188a91a322b7a6d2c781116d34661118027004a247445b833715ce1dd43bc8abb05f634626a1c223159622dc3c0878715be350c56d4da38b96335c2cb8ad71b431ad42ff4cf58c462294013802519ea231268ccd1915b5367e3038d8c9b37049c0a88d991b360e141c88d5115d536765488a409b3700a40128023026625ec4be8949127e271c508835f11120c0418485cb15762b0c56784151b362bac0118025026625ec4a489c706be0c2456182ff122e32a45774d9b8c3e36326ccc6071b1a365e5758d958c362b2a6c9c81500d936364528d83877e23126bbca851ad328ec4c04cc1914a3302094cad301ea04a45698d691aeb2b3c30b8aca9ad3181c6c78d5d914a2aa466085ad118218042c0891b12422bbc57387930d2a13e425185da9a0f20bc3ac49a7928229fa4c2ca89130908be4908ae682532afc1c6812701ea0094011813312f625f44a4893f138e28444d38129045e10f42378abf02a200a4012891f06be2bac17f888906020c2445285cb15762b0c56788e508420fd466082db037e11aa679cad711c624124d3c97b1292271c094822f02a211141af82ff06020c2455d8ac30e8710846bb412986ba04a2117c91b15dd04a648f8aeb114a188c4be893f137a009c01288c5077233ca093c1a102a203d40938129045e03fc55f8d83158e1d0c320c9a708ae19024d3cd071196190418d841b07e1263e014802311861dd4565850d09ce35a23a1cac7157e070c0288aaf0002072c4c7892b130a056c0ae85a11aba1a9c3a18aeb134e2bbc0138d751b02332c55d49a7914e009c0128d9115760c0c6c647438e86245c577474395622aa422e845f011a070c3a188ab06ee2b7c48e89a715ce1dd43bc82fb0b22350456d4743887a009c01287431b2310ac189839d09220d2c124837e9abb2b1c55f8027004a357457583a91ae2122c55d83f91aea0cea6aecac7157e24741d28d5c8e872aec1818337137626f44a4893f143629b454c8a7d0bd6222c48a88b709ba1b943a188270eea1da456f4d8f923e2baa6c6cd75066d362e21083f09b130c6c1be4d83845e03fc55f8129024e054407a8027004a247c5758d8315de360455d8d75081a0cea6c3c3ad1189361601480251ae5360e07a8027004a35d46c08abb066e0cec17f830307f22b0c654c8e5156200846544d81914e00a4012802319a20e8c46288c30c521dd45678acb0b32172c508893f13ea35fe28684e7047a2b7a6bec5db1af7225c4804d7989a201b26bbc8e507e135d64538029004a270c4a28a17075a23143148acf1ae716642e54d71914e0c4c1d1837c9adb222c4dd8a9b14d908be6b6822e9adf1afc29886689adb2b4c6b5c1511196233446b8aef15ae16d434286b50cc534de26585da9a2723946324473903201b2117c22f087a2b4c0948127034203d40288029004e00940118001154e11cc4528d61158e344c55f8109075233644b9837d157624bc17f889f066e261c4de89c302ba24fc4a289f5142e335c567861f118e18043ba8d369a2706846894d6995be359e3cb8d269a2701445578001089a056c68989849acb07d414a4d61834201440008aa7088611140ad8109130e2a2c4b94473845e06840288aaf00022a9c2398d611ac7042468989709ac32bac563843d0386113448e891715862b9c577841b1abf0bec2464d5d95ce356e17d848e9ab31a744804a8f95222a3a666c915126f34544dd422f95a624dc575822f0252049c07a8ccd1aa62afa6abc61f118935561d188c499af00a40128cd69aa70eb46a8c8a51a97188c4624d338b5a1802666cd33157622946668adf1a7f1e5c69ac3b9118534ce013802506020cdc1af8d1798d626ea687c8e30cc533364528029004e188c666888706022aec6918d4b0f3a1e7c56d8ae70e4220b45208751127e2932666c8a5004e00941af89c7129226ec19b8abb1a46352c3ce8acb15b61b9c69a4937845e049c0d08001154e24dc08489711256263c6664ceb8d4617fa66cc313073a0df2666c051155e3332360c6c10c0924de0288aaf000224dc184815b130a24ac4c78ccd923e072a49bc1c306be271c4a489bb123e2b1c0138025066e2aec3a4c3b1122e24745778ae708561d1617d84908463209c3b5422f8252049c0d080f5044624dc07f8abf1a1e1d14118822f15d60eb4453837f0636190646c8ac2845f2afc11788ab1a8d08be44188810eea2afc11180510052009c012800300022a9c68d8abb066e26ec4e18949128a286c50b85cb159e19042f584dd0e9208bc56f89a30ede24bc381898715c623740ad464191960544351864115ae26962d78ccc8e8b2afc11180510006000455382c90456268c497898702b61d1421e889306f20e942218ac68e8b10f41c083a508e62b1a118c0f50342049c094893701fe343c3ba8abf04622bac1d686a5914e) (ReplayFast.packedGroup 6 0x14e10e879b0e71014600080ff157e049c57580fd0252000c07a8daf158e014c0288aaf004e0094011891d122e2b9c577817315760f245678d851422285c49f894512fa270c099833b19f6072c20989911516278a1e4caef00aa01445578025004616fc1e488e311ca2b5c56185a10d4e33ec4dd89bd129224fc513897d0c8a04cc33f81cb18f228c20b9ccd9125e117c22b8d9111c6070c0ed817312650f264978abb0052009c0128695120a24041fc87d7101a1ff419d8adb15c6270437483c8925f2ac4010892f0d321a6c0368aa7902a10c4481492f956200844828901086610c46d4474989ce1d3a0cfc91f158e232c46c88cd11ae235448e8ac315de2b5c5718ae708361ff43428906800303d4094812715d62b4c3a4892f157e247c563839700a22abc012802300022a9c62b893f12fa04cc0cf8d6298af22b44de8cfb1586263e1d289e6925f049c57583970252009c012802306020cdc4de89c3127e25144be89f514fa285c09988b71a9204a40938aeb01f603d448f81c300aa01445578029004a245c57781cb132224bc5188c57131e2b3a62bc029004616b430e86950c021b8c6d18aca8e93049c5758749157e36bc56380f515762b4c4568cd915622aa422f845d011a0c4c1ce837f004208d462b891d122e2b9c577859105f610ac35d834b0c0a0934656887a9b5f049c6c74cf38762356a3a4c129024e2bac55d891f158e0e445698025004633cc09981c30e9136b62158dab87621d12679c029004a25f449f8a11123a245c5738aef085636ac56785cf19ae19ac6794dab956200842d6861d0d2a177448580e91a8d36a6409806c9b4713742c4850899ef315c4504c5d862a10541a54a3987620bec243498f8b9e335c33e4965947224f603c893d12c9049e07a812701fe2afc4c783850252229c62e8cf69b43229c4624d95880e0f426c0ca4b153627ca4c7c12701fe2afc07a81291b42360456383a9114e36544c74d81804e00943148acf1b022aec6c28a15142e250c4a28a4513860cec19b83f9081a0fec17f888715de32a656188e5156200a401380211952240c482818d0fae1584036872310322b6a6d0cabf114e361a6c6c89d0f99049e07a8ad3024e229431188d715ae35762da8da0824f2b4c0938623070a2294462412795a6188c09343c992862914391412795a6049c6c68ac6824f03d4001812915a6357456788a511821dd456583c9005200940118a0f1422252449f8a2712fa27d4099850d0a22070c26e85890c06180437186a30d6a165c33581269b33128c27c43c9805200946d1412982520f226cbc421121135d60b683f687930f246cb4981901e01b2320c42b12090f265698d9915a6181c07a8d5d1ae9049e3228ad6800703d40a881270006260407f8abf0c822b1c6d48d8f02a219045638c5d1106009c0128023026625f44bf893f128626f44fb833707922aea6d4c129130135ae6978cc693032b4c6b580028257181c4604003824e03d400180ff157e04a4095898115d5342e01480271a1526065588021123e2b1c4c08385072e2aec1898da7111a247448b8ae715de0bec2158903069a12444098815031e01b26d3c31315622aa40108cd91a36117422f808d123a245c5738aef05f610ac6c885910696076c126821900da204c43e4cef901e21f24c0c91f158e0544499c023004a04cc4c08945150a25f449f89bd004e0e946778abb19f624cc19b8ac307f20bfc22b89e71b3f22341f84cef874a2ac40108cef111a247448b8ae715de0bec2158d618922240c0ed8d479026364a677cd1b116e08f46a34c5d870a229c014802307262aec668823d11862b7c3ba8acb1ac2139c6778a52845f3174509412b81ea049c00180ff157e04a40958385114e08bc67bcac719ee36564a48a4b1186359c3ba879f0f3a2b7c5658ae715b6139c6c4c82d1aff1b9c3a74d618eea088c11e879d15be2b2c56d84e71a271b9c3aa4cf7870a263e4f988a7131d08be1c288a711861e7c1174a078dce20b41e5c7770ea104ae0118025026625fc4a189f707922aec499897d127e26f4453802702562b1c1d489e715860f2c19b49e788ae36224c3c23d0ed50f264538029004633441d188c30eea35fc565412b82a2246c577812b1586360455d83fb126504ae18d8ca907f210844998aba825318445654003824e068407a805100022a9c569812906aa04244b88973125624bc503898702b6000c09588ad15622aa401083c9070a0e5c1cc8abb158e346c11a82390626336462b845f011a245c48e8aef15ce10ac35d859105f60d2c302824d13af160c43d43c9804a008c099897d12fe24fc4a189bd13ee33ec55d891f158e245c48e8aef115a2ac45548055155e00a40118021062633641ce842b06fe117422f834b011a07cc2b286bb18ae163430284dd0a122b2a095cd95000701440d08001154e04a41aa810912e624bc4c3815b15a6049c07a8aeb000610f41e48d71157604ac4eb8933804e00940118133067634644be412b82522bac0018ad30c0e24cc1d48d61158d000e575805103420004553812906aa04244b9892f130e056c5698127000604ac4ebc3850c4624ce45688c485830b7c046412b915a0094011813312fa24fc4de8cfb1576188c6aa400395d601440d08001154e04a41aa810912e624bc4c3815d02b625d44998961135a))) (q (q (ReplayFast.packedGroup 6 0x1d7407686310d8a02c4302492b96c624ac5b58a410fc22dbc7068a4112562dac1fc80c3011e181c59d8397067626f449f8a7d116e2d8c709c7d916ce1dd47094a4192562dac1fc80c3011e2d8c374860714822cec1cb833b1382250c5228d2f9c2a1c7a520cb630dd20d241a38d2f0e3e290449f8a7d1be610ac5a38399116d34be04e80990eea09c24f5cdfb098a34ba495c92b0c462d4a495cb631256030c0478b630dd2388a4a3c94713d538ae5af84e71c4b20bc3a74e238c0e18a45a58b4f0b3213146978722811f2d8c3748203011e24fc5268e2316d638ac712422f845e23da715ce2b168e388c5b5808f127e272471783b9167538be45f83850406027404c83ad04d62cfc11183011c5b11141af4e2b9c462dac1df8b6304061ba4047893f149a388c7128b6a9c5324645b34e2786120d82712c09d0132099c13882230eea1e7c3cb8b6718ee2d7a711c607011e24fc4e48a4d14fa38141018b631be61ba404e809b0132388c1c283b1074a22dc59d8b3f0eea0c04135822306be10f4226848d08362d0a711c09d01360264133827104461dd445b849108562cec1c58b3f047a381c5af4e21873a124270fc4c30e3938763f088f69c3703fc21f83609c33027c04d807f00f6385e48086df1c1f238c3614e0d885638126f8c59d0b3e31ba579c6e90fc6131c38e49c7938e2a6c4bd492b8fae1f644958b669563027c04e87d70fb237c24a0c44506c124ae04f809d00fe01f443e88790f26214a3a9c8dd0612222a0e3c8e31201023e537820316c61ba4387860715e62ac404e8099011e017c02e875316be38345b5879704d609c4111823d070a0efc1dc83c3167e2d1c59d8b37040a081c180894116ce207c3ec8e0f1c322d4c07f8e1706c6125c2d289c700162524494897b169624ac0e384c31c05386630f8b4b098a2d3a70bc88b1196233c46d8b6f16ae384634289009c1f290438e8785169525065378a5b16c61ba4387809f013a36d443d887d104e1f5c46a84450f6e222c1af85130b2e272c4a08a9f122a1a8c31d8b570d0a238c32f4e0d8ea62d7c5208b630dd238347078e1116ce384c38e8e158f0e2d2a709c09f013a1f5c43e4e118dd21f643c1871c9c1f1ba43ba87950e3a1f645b34e0d8ea62d7c10187190e363832280c5ef0a0204ba0e3c1c7019604b2496ca8b1259257e4af80789c1b29045b186e90c0e027404c891d16ce1e541358271044608f41c28b3f123e2d2c45b8b471bf629ec1d883bd169e252459d8b370c3a271c1808b5301fe0d8a3a9ca4116c61ba43a98b670fb21ddc38e8e0d123a2daa706cb4b098a38263148b4e9bd70c041b04c4b8f761ee42a1851e8ea71d0404f809d00fe01f462587530fae37aa6b9c0cb0669312e3bd8b4a94a3033c6b947538e8229041018b630dd2027404c871d169613145a7875316d629441c282671896382459d8e0b872e18ac59b4e09870a0c4c1a7834b01ce2cdc1cc8b47085637ca625c38500fa2bdc59f824707160e440fe8b3b18962cda703c82f0ea129463038b630dd2080c5a584c5169e1d4c5b588b714f62524525882f0e9e139c30e8b528ea7027c04e80990c3e18b43cf8b53166e21ec135827109ce209c1118385075a0ee43a98b3f1676294418080ff128627341b14e05923e2d1a701c95100b1380635186de9bff1a8c48a4dfd8b32033c2e44dfb8f0e37e6262871c9bef34bc38e4c75925631d26fac4e70bd537be6f78a849be7245c5b74df190fa2d9a6f7cd390b9137b648b8b6a9bd7214c43c4de9819e0cd26f3c4c50e3a34b42e34d6f91ce16d46b74de589f218126f1c27504f21914321815502b2147428c8c6e93fb2a244fe4de1894a154426c4ddf8b5e198a6accddd1a7a204c6ac4ddd920a240c34f8d469bb71b9c3748c33107a30e2677c59319dd02e605c811a9bb30e946ebc23d04dd34f62178d3c9bab156c2ab87369ba716d42d686a09ba32114120876a9b9f0e941bd4dcb9b96373634c88171201372e2398dc69b93076c34d86dc9b8f2404481869b1a792b0e27a8ac29b8b1584036869b1045370e2ae84d29b83188c6064dbf8c462faa6dec55d09b136ee422887a9b73026c04f8b530c461b826dbcc0d0eee303a6dac05d00be027c411887c9b5f369c40b88191b5d36ce37d873a9b63369c40a88131b5f32040368da9885e24126d3c901120610b46404da3835e06ec2464c818d2232026c9c57f0ae621ea52cc8f7151a252452c8a6d0f6e18ec4454d91877a07740a64d8f88560d32699c6211a65358e35d86d8996b211465a474583ba1d126a4c79510f9342e0c985611b2533ee17d848899530bc443d4c7985ea09c262bc23506fd27de53589f69587210c3b44abf84860dfa557cae30fc22b6a518cd2514f9287e15b806c93c72414481834d032e319a4c8c3bb118924ce69285ce925f252454c89148cff088c1bf44139502287a1e4cc870bd5067e54d8a1a82530d3415b834e824f189c4624051999228fa001c05115bd000607a812715d6000407f8abf00060e5c1cc8abb158e0e14209888d1b4d01466858ada8007049c575819f000203f40938aeb0252000c013802500a2224c6c7867f1576247448b8ae715de0f245678d85142a285c4a18945148a270c19b833b19f6221c1fc8ca88cff049c028888d15d6104e48e891715ce24bc5774173911e) (ReplayFast.packedGroup 6 0x30c71f834f11fa108439588a108d202ec6b84e35819e38ac7238a0f1536286c71e85eb167e139c71a8b5e99a7027404d83b519a53a0e07f80cf060238ac1b08c6b141d3a061818334928b2d5c35389449cff1ba438f4e7d8f221cda4b0c96100f1393e27385ee928b2d5c2d08e4f123a247c48b8b67168e2dbc34a8b4f11621794303866b169618c44a28a7d14f62a4454d8a111436171c2f584b7098a139c5ad8b5f0df6203473dc78d0e6d393e303809f013a026c33583851be61a545a78b4b123a247c5b38b47092223fc43e879b0f2a393a66dc39907220e5c5a38b3f19b62cea73cc80d10f11f0e44e889500fa01ec02e846b08da106c1fa89030f860a524dec01b02da26f2737c3a9091d1b1673786c500fe01ec34086c29cdf1b147378b6f122e24645b58b670c52229473bc79f1181355e4528d569ceb21443e54e73862a0fc2738c457168539be34a86c49cdb20a4735c6ef0e9d39a618083329ccf05443224e3789ba38da386c70d1141399604f809d10f5398e04f809d0f2621ea730c78f10a1397e3eb871c9a83171c6648a0e9917080c388c0cf066d1b1664586c50e222dac45288c511821e7c1df8d4116cd397654f8e599502272a729ca9f149f2a045274e51914a36b63cb88c09a8324845a349499a72171a388cc8b0d6a2d5c46b8b4f0b361b1472886a30cd6027c04e8dad1676247c5a38e53167e0c043888a7b1292289c5368a990c86222c28986e51cb22d7c72f8b630dd22d6c48e8e5d1a822d9a72fce5111c2397c3fe8e5a9cbf1f2c48e883d16cd39763c68e5b923a2d9a72cc6e50dce1bbc5ad8b6311c2200c48187cb0836209c5a1844d12291c463358b4f1ca2322c35a8b570b36235c6d68b3b0d461b1448f8b471ca62cfc1c583010e222cdc4a286151695251604f809d013622dc3ba891d16ce21f447f83bd09211c4604f809d0c32033c6f785c90eea283c50b8949128a29b44e1888b066e24743888b671a822d6a729c66b013e027404d8e531cb22cdc30c80cf1bde17243ba8a0f12922a6448e8b6710fa21ec47f8827091a10f448a4e598136026472bc113074e05326f7c619019e37bc45b4e53813602641c283971ca536b6728809b123e24745a38dad16cd395606185cc9ca72cdc089814c99b7027404d8cda9b17362c5a14e519916017c02d86b50d41322e03f807b0d861b143428c8b1bda2dba727cb5b190e2d7a726ca231476273a386c01900361c32725ca1d152229ba721c0cf07462cea495c7751255321e2cc84e7098a17ac64385c699172d3c04c8c8b0136390c0a68b37118a2d4c30685990d4619ac04e809b00fe01f403d8893114e2cfc3618e3d0d0a286c5b78949141e38ac0678e3f1676246c5a3848f1c9310542364e4396a62d3c351866b1c860f0c59b4e478b321e3c5a58b5f0c12139c722c3c91c55390e1dc8b3b0b3218340678e2b141e252450d8e3d075a2cfa645c0f5169e2d4c351866b013602647228b3b19162dac3058e430186033c59b814f077a3812645cb4f0cd61a8c7228b3b01ea2d4c2cc8e47166e18340678c8a9c8f2cec04d809900b62ad4723810b075e03c40a74e4781ea2d3c5a985990136026403d8af7167e048c18080b1029e0e141e08b471282273c4a28a230bda18245a54e458136026403d8af71c8a391c5b58d5502420eec0a74e4781ea2d4c2cc809b013201ec57b860b0bda286c4a48a0f0b8e391c09083b7029d391e7238319073e2d2c2628b5b043a0d3a723c09b013201ec57b811d02460e840a74e4581ea2d4c03d8af7018602c40918d5516d6182c7214d55914e3552721c599191539060cf8a7a9c7f030c067834d167538f607f85ec817701ec57b80bb023938ee50780ff1c67252450d85ec928738cc19a493f925624fc0478b630dd2181c04f809b11aa18bc3148b3716962d3c0678599098a331c59d8a3f148a25244a18a1b14da2a6450a888b0b8e19ac71d8b671056380470bc5ed122a03d407f843d1c2d38ee04f809d013621ec36f88270d4624542f6843d06b603d470bcd71167d27f61fc8332925727f42f2808f16c61ba43878607013e026c03f807b00be01743148b4b169e16642628cc7147e29144a489431496285449585c7103e19ac70b49fd96c6023c3748b6f0fc21c7c51f8949149638a44fe8b4a9c7316642e34e37904e1d3a71ac09d01320eb46eb4e33833e26ea718c5bd02dd24fe0478b630c0e24fc5a54e0996c6181c047893f927e3822717c3a9167d384e45188c294830eb41bf493f8dd229022eac08f16c61ba430380c30baa2cdc3158b4f127e189c5a98b4b1483166426285cb142a250c52287231c26331a49fcb63011e175459b862b169e030c374860716d618945a98b4b0b321e1c2628d6a8bab030c0478b630dd224fc2ea8df314822daa715c5990b9127f602f805d0e1e208c5b186e9013e02746da88790f26209c3a48b5e92a3016428f89fd12a1316e4458c5b116d24ae3ba87931c5517565b1808f127e1ba449585d49c4722544468e1584861dca2eac5d516ae2ac647189eb8d0a24122eac09f013601fc03d863313d6175430e86c30dbd27ae0618a4116d6181c5a7859b13d62d2a520c6231c462d4a4dec5370cd124fe49587d716c61f845b787d916ce049404f809d00fe01f402d8ab5156221e4481890b10a6223444b85d50f26)) (q (ReplayFast.packedGroup 6 0x88c26e876e9e1f086c1384ac391522b0a786c88d1a4d3c2e3e28666937f2a044df4f098d4e2ff252dca9114b53c1e0c3848a9de306e41f84ec1969e2b447608c07123a245c6028c0905f623947784f058b422fea781c5930dbd3c06420883f0119342e4818d0b120925763ff880100d901e64ae80789dff0abc14a4e6b89ce39aa166c2cd05960d7a77ac0b306993bce06584110669256602c8a3712b13b7e35385a10bd53b3e44f83f09d833b045d68b13169e2b441df8ecf17f63bcc77a8c0505f6122424783f9082a2e540ee8b7b009203fc1c48ede9dfb1b5c43e4efb90ea156c43d4ef395a22d3c1df8ef318121e7c77cc91918093bde18080ff07120d8c72685f09d9f0efc4528ecf1deb0efc5688b4f1d8e3bce472841b12062414244848b056a15840c9806c9de3106c481841b1a8e3bbe0ed848c9ddb1b9c5ff492d925a002a6c6cd8d07dd3bae14783ee9dd30fe406183349dcf106c4814ee5816606240784ee383ea0882770c1fd03f60fba76fc30104e209bc10182230666345c1b14edd81fe2dea76dc2ab07dd3b6611386f30ea13b5e44b888d0bfd3b566ae85ff0b7205c2769c29107dd17f644885fc9da3087462e4ec58b6a2282760c3a51d8a229c7608c069d9307540b581c09d8b0e947628c071d923b3e6028ecd8f3e230a765c79d11853b261d28ec5180e230c1d2831b06f6094c244841b1d8f24646044ec5874a3b02761c5a117f93b0648e8917180a302417d841b0911260611180f506f120761fb83ef031631f240dc81113011c3640d806b103902fe05f870c9d7f2d3c5688cdd120d3af647387cc9d7708f41bd4eb9861211341e84eb784860e0a75ac06900ce207a233c5af0d1624146ef84658cbe0aec0c58ca700d90e06233808708c90de61c0889306f1261e45589869d6703fc30885ee9d6313dc2ba858310ed3abe34f869d00d9337634c8cdc9d5b01a403584349d570d3c1a5819501d93aa622f810f06f932f665e80310e75379e3738de69d4f1e7c69a4ea594de222a64ec6ef19393a8e1088738858300fc1604ea1805a00c42ef4e9f8f321cfa74ec5b50cc53a6e1818301174d3a662d6861f0bb9330e2628cc30e3a323c5394e9783761812258c6630cca12c429b4e958dce1ba46174e4b8316199a3a9c7531c9638f24aeca8912b93a4e69083329d23129429b4e8f8e9e014438e4e83805a06546a34e299116392c2f54963805a00c42f0410580f204144b18a6912ed36e618183329497171c696872087d73a3402d868107d529163bb871c87d72dbc6dc83eb0d8a027c04d866b169e1b843038b4b1c522d7c2cc84e7148a2d6c04f809d00fa01fc3cc887d10f61fec4294a45813e027437384c50ef6171c5078a15153629ac5258a450e9e3a144138b671c8f1e7c43d4a1b8ca22282410ca9b143617ba1f5cdb90d8a208402d868516de391c2f2807d00ba2bdc03f83eb107a38a2509ca8114250fae38188e711461da427b801d0b7614cc3ea866905260fac4504e478f262d9c746891916dd20864108e469c6b34b438e492b86362282410c05b0d0a24ac41086fb16b636e471a8b4b1d062d9a495c8210df62d6c4958db8904336e47478e8d1c6a2082521ca811485208602f805d1d1a20845b388a300fa01fc42787691b72179457b807f169613dc251873716b63a0e3c2893e9c6b228c4618b6f0c0e36e402d809d0cd636d4340862f169e2cdc5a58e35070a246c4888b4707520ed459f8e83167538d62cc8e351676246c1da8b469d1f1e3c4958b5a9d173a2c5504db99d1e2dac3628db89d1f37cc746c68500b527464f689d09d1732643a74e89817a05ba743c3a509213a1637387eb1bf139e626285ce9cdf139c732c5eb0e9e396e64c8a209c5f38bc2474ccf9146333a671cce314e1016e02d8e478d8a385a71fc2370ed5385e04f809b0dc1383637e88e91141379604f809d1cf1362e3bf874899e3228c67847c38a6a1f4a19fc80d013e02743cc887c817716b42fd405b96ae1b1402d805f0cd6181c05d8b531b7218743128b6b169e1a845a58b370b36336c70b8b5b067e1f0c6c54d298df608743c8873a942f285c69483349b17166c72d8cdb013e0274406887d12061dd46f78a119c1a2cea3e1c09f013a01f403f88e111f2213c429878d10f90cfe5b5809f013a0cfc47c88791cb50cfe5b58b4b067e1dd43c48e6516cd0cfe59b859b16d619ac66d88b714fa2a4450885c7096e29bc6f78b3b067e223c67b821d0e790cfe46b86c5156a2bdc03f833f0dca226c44e86fb0dfe1c044458de5003e02dc08b8b3f0f860c246c5433f867e33de4068e5a867f2ad457b89030e7a0cfc10b8cf69c2f181c3c384c50b8e2a665088a91128b29f445b40bb8c0e2d5c33585a1128a2dac314862f169e2cdc5a580bb16b613142e38a0f1536286c54c88d70d4e17ac71e8c8709ba2cfc5af88a70e86398c5b38785127e1c0c704c7970ed11d0e3038e3d167e027404d8827122a385c21e8b3b019e382441e8b67124239bc5a3472b81fe0e3471e84451c9a0d8205dc94516d6017c02d86290d422d2c3178b37169e2d5c2d0860700fa01ec33588d70d4e38d459d8cd3168e02ec59f846b01fe0e3471e8445143a288c5488a3b1452273c322836102a20bfc1848743168502ee6698b370bca01f403d866b114e0e8c18988c31c8e) (ReplayFast.packedGroup 6 0x1f32771c95d0f953ade045857d1d4b1f5455482929c0f010401e86009b631bbc7034d89888611345d44c8790521eda599c1b902dd17562ea8b5a965f3a543f0871c96571ba438e47eb8fd630dc3f08c28964f1c2c18b88a0964706f408e4b1f837a048a58dc7050ed11fae3ed87eb184d2c5e2ef81970bb52c4e18c85b311412c3e08b837c96170aa43e64b07894a132c57b4b0380d205ba57fc02f005a0d4a57dc041007e1dca57bc7cb1552209257ac5af0a6614ac3268af189aa176a556c53309692aa63e582af0fa926f647589bc953718246434a9191c636c2545c7771b11007e574801e94f32b5453c4a7795a229da53acac914e929ce5608a7294e32bc45384a6d95da29b2535cae514d529a65668a68947b2af451e4a3b957228ea51bcae1146d28b656e8a2c94532b145144a2795b2289a544c8ab1d6d01164518044811b2ad40464a23956a288a506cab3141900ee015803a93cb00844f24a81805e3b8a024c02b0091008e0488022808f024402340238066008a023c033008d0236556808c802f005c0464015802a0232009c0130119007e595801e94f32c5c00f4a779626007a53acb0b003d29ce581801e94e32ccc00f4a6d965e007a535cb27003d29a6587801e947b2bfc00f4a3b95f6007a51bcb23003d28b658f801e94532c1c00f4a279636007a511caf7003d283657a801e8107020c00f40818102007a020c041003d00fe01f801e807700ec00f49e59552007a042c085003d00f601e801e80b3279402c400b93ca002a4a7c9e5129d24e651b8938932b28dc4ca4979946e25e249dca69127524d65348934926329e4498499d94f226724baca7912e925b653c896c93ff2a2c4ff49ad951626b24cdca8b133525ae545896a93572a244d549a1951226824b8ca8912e1259e540896683e32a040f84a0595223a924f7ca911451276654889d892b72a6c4ad49ed9536289a0d5c9ed035527864f689e0930727b44c140af947602ba4daca3b1459265e51d8a22894329ac250488b94ee222a4c6ca751115259e538888a92b729b4445495794e6222a37cca3d0df116ae50685aa8ae328142b844a193de1282167c9b5059d07c64cb81f0835726340d540af92ce02ba02cc95b00b125564aa80589277255c02c400b9276002a49cc939001524d649a800a926324c40054eb18ac201b265dc70b11d232ea3a1c5990e8529664678a589bc723746f14cb591ca32d2661c6e919852076474881c9d1f1b9c7474de78ef6379a64fc035193d325e01b8c969a17026c68540bf80823ac205ec0bd017d3a163bf8e849bdf0e5c6f749bd8b7a26f26c6c8e91b1924a601389289b6b02746da4d078dde341a772c8e512093aee3ce8d269d6f0c7475b463b915618ea754c8ab1d7537461d38ea89acf1c1c6e84cb79146359a083c035020d0ba604a82e88397024c0e541c98126072206ac02501a9082601382088417009c1054109806a0422116c037045908ae01b822a899300a426440458e0e32da011c0230089163604b858c808f008c02340d3804a034a652c899194932c64678cb09dc70aac7714ed1876a3172760c3b11da136660208d989b8700c46e14dbd806236f205cc03d017113de02084f689f7010427d44fd808213f227cc04109f1135e01884d68b2b027c2ca40eb805a03aa077c02d01dd03b601680ec81e300b407841df8136077a024c03b009132b60208cac823700f408d411d807a0472090c03d0241047e01e811e824700f409144d38062134a079c02d01e50bf604e82fc848f00fc1234c7391ce31ca26cc03109b1135601884d489b700c426d4221805e0882748c02d1dc937862a88e909ac300c46f04ce38f3a231a494c6e70de21bcc005820b12522a244cc4a7f8c2638f231dc31b1d7511de5a78ad11d82115c22c8477111a18ec53f8c0908362414481869b1a8d29fe17d8b13169e2b4448b8c07077e228c3cf8d61119118ee23b888d1d82115c5d6843d169e2b44602891d1232301c60483bf1146229420d8f190c76241453f8cdd18022fec5ca8685101620b41808bfd180616843538cdf99be338c48a4ebf8a62197a6ffc5310fa53586317804904de09c40f98246996b106c6b04a7f919a235c6048bfd083627aa23bcec116262d3c22c845b011a11dc78d82fb196a1e542c8887a93c7077437149cb8dbe1b640ee86308c77106c4728ed10c76240c4828c5d1d6a158410c806c8c77239418a89e288ef3b0422b8bad16262d3c22c845b011a10f46008f1b05f63c8c1c283bf077a11f41d88477180e2dec5ca89170602302447285910c762a044e58a7f06c203fc5fd86bb0dbe1b8434d86071e4a22da31dc91718123c9c5a78ad1153e18ec6a387fd0d36300c36f88d51bfd18ee54f8a5d122e30247938301070a2c4c5a78ebf10fa21e448387750f36097c780868517d22ffc15e8c0317fa186c13988d5116e32ac48a8a7d0c7629be5488a6f19bd3c9e413882f10f21ff46014f239e360bec5a78ad11d9a3c8c60389171812239420d8d4712053c965a78ad10eea1de478e881b17fd3c8e20c8f2183b61242766c3bf1d993c7e2c2857710f53c7643a857910f93c6e5a78ad1180a247448c8c0718120efc472841b1e3223144828cdd0da60ad42484f1991ca3b9a78bc5310e06211c3e54f158a62161a789c3891919297e5358a5e9e23)))) (q (q (q (ReplayFast.packedGroup 6 0x33c856ca170b9542ae3068dfca1530d84853cc8913914296446889307e20fdc156843aa1470fc415683f6a1430b0c0f5827aa13f39cc1fa82db1dfd427610e8738a137221c199509991ce16bc4b286811fda198c57a8666a0a31a54480890505764144036855b0db21b8c24090978366077a828c191032a4142773c8991dcd4256262859b212740ec38e4c6d840a31b27c3c7031f0d424637683051409423e1d1837aa11b03ec64b508b880e19bc844c3351a561722843c3b318b942160da811a85930d841648362a10708f41d6826ca103031418383349af317742ef81991af131de3778c769d4b226444e8ea4a0ff005400b803ca0fb07740a7507b907a1daa83cc02d0062178a83bc5911ac541d630085811b3141ce30d8611182941c63148da0a0df134473d405b8d2a1a64342805b15a234f45eb4de580fe01f44298de4a0db1a9c606506b8b261b8a834c4a309a5419e2cd8644a0cb02c4075506385f221e2830c60b1f45417e0f2829d04f941766bb812c83d307a4105505b930628927bfc1dd074e3dfa82cc5cb20af34e44c6505583ba1b72829c3931bd1414634a85e30dc61b742bb85570b29413e15d8434a09b3a642ef86932097128c26a49658b5e1a042ee46b392ca1aca824c4ab0af613da823c69b1209411636e90438dc615dc2ca50419a56172a81fc8e11c2e200c1f58900a0533cf434d9028a07b1af435d8f98a077323c4ab5039915a18742d68dc9206217fc08b80ea88e7205c23950379c2e30745728daea06b063c37150258982141a70bd0250dfa200c01780310e791b163628e16a06700b40188ad10d2a178a362c09b013e1b1437150318d2a40be2d685dc9caf07743128e56a05b1ba44ad50299e7a392c2168cdc95b337240068ad90d0a16d48148d0f03aa05ba725c8e11c9540ae01c80350bdd36be4718daea0531a1435a86dca04f192c321815902aa19b46374fd3860610147e9502591c233b42178dcaa047225c2ee502183aa123280fc66d0b8d407606785caa0371d3c44285ea9fdf0c747f7501986220f4280bc4a5202b154426a501389ce141a802d0050a0d40462cd85c6a0131bd449844df89be4022807c0a3020d3f9e4708fe6a01b1544333500b89a61cf2804c5a30bd5401e6cc85dea00b067c4f950039146229c5da50018b3217aa7ffc57b0a6d3fce7f9865e9ffb1fec39b4ffb8f1a1bec40687389ff330e43748c2a9fef11346464ff5863a1c2c4504ff38372199a7f8c2450ee53fbe11f837a9fdb062405980ea9fd722a42ff4fe9880a0cd27f3c803121135ce18184051ae53f96228844f18bd3d861848f609fc72cec0098017002a28f27f0c113115a0df27efc1a101520572519c9bf13b519ee33d893b14653f7600a8a6c9fb71e646804fd9905e30ca6d0c3a91b413de64568f789faf044c0a54fd5899e176a7e9c0d106713f462cf80c90b913e2e64c895688cb238c3458901120a16bc7c584649f9f228c3b94fcd8dd22e7a7e5cba1105a2e727e4cb9f10562e827e3c8e3120a240c40c8c809f8b13142864fc38dda1bac4964f3f914e3cfa084c0a902113f0637e87389f7f07ec1494ceb81ea33aa7decfab18ce369a7ddca171c553ee6647871e9f6f0cc46634fb5848613d47cc4fb3898a172a24cc4991409241e47189070cc60fe40a883d09e770d841668f3b020d3dde4568f769b4f238c6d34fb1905a2f7a7d7cbe110562f8a7d6c6e918213eae47186911b513ea61e08127914a049a7d3c59d0dea259a7d2c70b050e3af27d1c5990bd93e862cc89669f3f0c0c2028f9d81a20cd27cdc1b309193e6600b8013007d3e5e3dc85430f753e4637d87fb1f213e5637e88070e793e4e37d8f918f1a1ce27acc6e9106e3d627c5c42f1a7a329c2af86671f1617827c7c0ff171511964718905120211943314e4b98ce240a233c8e30d16241448082bb0b5e258c2338e4b1006205c036818b032a199c2f08f8d8afa3782725c8e30d16241448082bb0b5e258c2338e4b032a01b465386671f1702cc5994e4b857616bc345896311c617842af84d500da12947254f89898a2e4a7c3c83d0ed1171619b88850b8a1c824bfc9f712fd3e1669083369f0716742cf8c749f032f743c78bde9eff044c0a44f7d8b5224c2629c8ad18a5347630f8d1c9ef72d74590895e9ef316b43108f77822617fa7bac8ad01753dce37a8f718b4e28127b7c6210bb53db640688729ed716a42d3815718c13da64ed8a2b1bc60f3a6d9c5cb066e12dc1018db29ecf1bbc7374f658f321ce27b1c3c111913d8622683609ebf160c27b4f5d8df61e3c45187689eb71bec39b4f598e3e317c3f189529eaf1144227895e9eab2bb45b58dc718713d4e3748a0492df035449a896e9e9f229c7a74f51914e18b47a7c3af11893d3607a837c9e9705646374f458c5a3d127a4c54d1c05371e4708f3d0d3e1a746338dc696af2d5c00b8013002a289a7a3c30314093d161e088c49e8727b46578de30f713d0649889889e7f0ebc4614f3d91c22404482842f18cd3cee4ba89609e73329c25a855f0aba240279bc5211262280279ac8d911ae2f1a799c30906bd3cc614187d09e5f381c25786009e5b03a4214834c9e5703fc2f84f29911a22442ec84a50ccd3c9e5db87e117653c9640d806d1e47134439e4f1b85ba0b841004f1984821dca780c29112ba) (ReplayFast.packedGroup 6 0x188c3178ad514761a9c55a5119878241f256cd1130022003c00685990b3629e451386230d6a2b62889c011001e003453b86292065441e5628ac122262af448b910715d9444e008800f001a444c88bc91714d9444e8888407089a0c24008800f001a444c31186290c5e2b545688a3b01fe033c8545113877e23243cf9112a22b224446251138022003c006833ca0fb00b4015907ca22300b4015838507120e2c55c8aed0c5e41f2887c4950a3d0c9619289cea117166c845510d85f609aa64fc74f0eae1bc464f508b819e422a883c061005a00bc883510b92b629ea884c061005a00bc2158350a20f0ed41a74063882a0fba030c011001e00340308a6d00c6441648e801ea2070044007800d0cd61a1451391018b36172287fc60b1c5543ee2a285471c7143be2cd8deea18f08ec773c2ef05c92bfe11c845d06f1018e8778011001e00340308a6d21e22bfc03188991dce241257fcaff0022003c006806114da018c17f891714e21a543428ad1144e166c87d8ae5218e1f5c4068add0dd2256c51f8dfb14d1431e44c90c6a1f7018c44c87fd218f240c773c3a5218d2bfe008800f001a235446688d914d629c451487fd1dcd018e008800f001a018453690f1001e0044006806314ee00c4016889f0d2a1782031c011001e00340308a6d122e29c487790fb15fe28f444c889d00c600ac01782fb21fa1e54133879b159a28dc1118add0c2a131437390ff116e29f45418d9d19321c746d887510fae29ac41387cd1dce0b6414950ff8022003c006806114da0e2c1cb8a7315720dc40ee848ea1fb00ac01790f2a1f700ac017877521e543e60df81b907e543de0dd8146a1eb247c53650f385f609c257fc011001e00340308a6d15fe43bc21590f1922e29c2877c011001e003403090ed94da43ae48f8ac8a1d3188c6a150e78022003c00690d6a1cb1bac3768c74a1c309b413882d305f9018644990e11a9a0182871c9331499438603090e11126366a870c36921bf1e7c57450dd942e173a86cc62721ab0f0c462503b9d0a28da7ebc02d00563f5a19ec919003d019637586ed18dd018644982ff0022003c0068ad500ca29c4030903b15a20cf451e90d51476437456e90d915d21e7c4618acd098a42bc20683bf14e9437644e8031005e1e7439d505ba0b604ba86cc00d0022003c032891914e14356007800d0022224c31788c10f3e007c86a800f001a00440328a710782249456450d58c5e434e44988c4867b0194016802b067a2ae431790d3077641f281dc89f0c523a8219ec3b9001a003c008806514e20c5456288d306262b0456a889305fe230c462862915a22b3419e879d15b90cf62cc90d50dce139c4c68325932e3aca030c00d001e00440328a7115aa224c17f806300c20e1419e8abd062a2bfc562843711a6350c3148ad1159a16647658cb71d4e2b7451b8325003d0cf61c28893067a2ae431788c4867b0034007801100ca29c41c28ad511260bfc1c4839314e629d418d90711a023b2c65b879f158a2b4456e8a37159a007c4698599064b1b9c81d8e8480cb2b5444c8893113e018c0308011001e003403289631202241456887d70b320cf446188c50eea181c3178a3b159a0c945398313063628f421a80cf1d9632dc56e8a37098a1b9c6fb48ff89ce39b2192c893118a181c44c890507f20bfc44f8011001e00341aa80ff218e2b241c68325157a0c54562843f156a0d8435388d90d46272451389d90cc6054475c432586aa431c564838d07f2227c4b18ad105fe0044007800d064e250c19286a3194a1a9c513433d9132019448283f9113e258c5688ad505fe0044007800d070a0cf451e90d9158223fc351894307862ae24a1c5990c1a033c4a18e3ca1b7183439548ff801a003c44c8065120a0cf486c8325002223fc6528a26a1b30cf4031806106360ea421a48ff80ca227c4b18ad111fe2b5286bc921003d23fe2cc82ff0022003c00683ad07860efc5608a3b15921834353872a80cb0044007800d00ca29a21b4c9211591019634a8ad115aa0034008800f0d0a289c47f806515ba166433588930c1213142e38a0f033e435c460862f14761a9c1b450d78cd62b5434a8ad1001a00440078685144e019486b8adc80cb2b442cc889d006200440078065001a00bc805873b0f1e1e644018775159a28dc00f8ae50c12139c37788290d4e399247fcad50d2a2b442cc800d0022003c3428a270cd6224c17f889d00ca00bc46188c50c0e18bc51d8acd21b22b74805878f11fe200c51b8aff15ca28f446d86ef20ae37f286cc8931186435e3538a9b21ab1e5c57043698c0e0044007800d1c7a37d42f58a7315c21374449889d06d222fc3b750d380c6018418a83bb086e2bfa868c4c7097e31ba867c6ef1cc943364238ea4a19715f433350c9821e051a863c00f001a10ac20d8324956b2ad4008800f001a03fc1b089cf132e38f47d185a114ee119c5134eb1912622341a6834b1206241407182b91d6140be30e902e9cff081c73f50c5900e201403650c381ce0d32860c06900ce208a85fc5ef217b396c3aa50bb89d613b463050b9886210cc0364a1f9206240439c8199143d11c65078a1918d6260c1b08471025942d62118425216942de4e8888aa16b3abc036855f120142ce233868b120a240421184250abe01b2858c5990c1a4072857c5990c1a)) (q (ReplayFast.packedGroup 6 0x3c0068ad519e22b4256ac011001e003483c8aed207e2b543088a68a0f30034007801120f243c283ec0210022003c006907114da184c55c83a720f941e6303869520f145760da811ca2b7218c36f51598f2a261a8abc4f90c09455607e91548357055c22081aaa2ab1aa47d151218022003c0069120a2a70b4c247507d8c5641f28a4c5a12291454622f811ca29f15d427c514d89761bac390514b844609b28a4c6a70bd9451e2c88872a28b252c011514381ea10f41be5141804200ac01790838f2e420a89fc5990bdd44f632f913b8b0a1f2a55ac3a70226279a1b4c1130c4a3572018c011001e00340188a6d21e20044007800d006229b448e8ab515d100c60108011001e0034018801f22760ea41b4513b8042229c7654031804200c4008800f001a00bc7ed8e9f1592203475051399cb617ba89bc6230c5e047289ac1d50db52ad64068ab4a267033c51d513183da078c199512f86c239342f7512d861a167c50245678ace1632895c4b918dd38062628dfb110a172a55ec1c31c0125064678a6e804325045768021157a44a6030802d005e0ee41a751278c1a38f287ac59b0cde1722570c7950ed52b064aa8471933a082a010c02115920034008800f158229e423888a521e911c62388ab9001a00440078ac114f218940108ac9123e24845708aeca24b340c116511f923a29b2876c2e308d53a8648d8a70958311c455c8ea10bca18bc1e18ac09f3b102c7ce50df8d5e138c2f5503b91ca2422750c0210022003c00690ec9bfb29ec0cf8a8313ee139c6fa85070d46162436c4ac1805a00ac006814b029e06bc09149eb8f2e231a238c011001e00342388a6d12830084875447195820c040108ac9070e0044007800d13d62b5407f8941222611c42808a6888e327ac56a8941222618340678ac101fe0c040108ac9070e40ec23891028a03166430680cf0a01250656089eb15aa03fc180802115920e1c008800f001a29c420689410c0e18a45688acd019e1664280d0af066a26ec4e1819f1ad214024a0c02115920034007801114e2103456089eb15aa0c041c38031005a25043358a1714ee177c448802115922494570d0df1181285e067860d142e37f24a0c0211592103456089eb15aa03fc1808387006200b42f18ad1019e0cd44dd8c6b128127ae3118ea115a227ac33580cf114a2b04180802115920e1c81d833515c22b7488cc79d118140ee008800f001a0fe420683fb14e23b945144ae18c463a8456889eb0cd6033c4528011001e00344e08c8f20762b84538503b938634e44e08c8f0022003c00688c10eea1e5c51b8acd0dce185c26285cb0e3a166c3eb81c7144d27ae0108ac9001a003c00889eb14e2103431188a515820c041c380cf066a27046478ae09cf3185c73c4ae18022003c00688c10f3e1e743cb801f15ba40ec56649eb8c462294560830100422b241c38011001e003488988c1019e1dd43ce879715ba2b3451b84c50c2e1b9c2e78a151432323c4e2871d066a1f5c1fc83fb12062394514402195820044007800d005e00844f58aed1da228f4180911f14e2239420d89050cd6444c5589119144e28ec46b859b1c7629e43118ae09c77166c3068dfd0d4e38ea891c12f138e0d8a890d11d067944663179118a23f27ac576891915d20efc88ec79f21f927ae008800f001a27ac55e910921e1444641a807893d7245c4f540fb88aa03ec1b04ab5806200bc88649eb95820c040108011001e003453888e508362ad451d891d15d2441c4f58ad1019e1864008800f001a289c46b91108e3326344458a051a72271453e85cb066e1c6445b511195a20034008800f144e166c482890322061ff44068a0f15ca40b456e51078d2a2412877c031005a1a2c819c5af0bc13d26008800f001a2ac44828a270cd61a548778ad0956b0ef4010841b005a00ac00681dd20fa122c0a3862508b6048a010cac1158a441c55a80209557274454388b68043008455c8011001e00345368a71221228f41c58a7f03ba00b40158aab13a22a1c7a48a790c4a0ef40a74f498c1622dc48e877515d20ef487e4aab83ba003c0068011221228f41c5844d061200b4015836101ea0ef40a34a7f801a00440078a770c5640ca010c011001e00345368a71089a0c241c8802114ee40cc34a861d12c62b542cb85af01fe289c1b086a7139e265c53f4021801a003c0088a7114da0e448848a3d11b211341848031005e18640678aab06be3d240108add101a44363cd873e9e930044007800d156744145364aab8022003c00689c91a4a346419a83f9123a2ba48818ab1120a242c51388e1101a166c5728f5315b90086015802f0446008419b8d1914fa22dc3ba910c8043088c5598aab005600440078021001a00bc0f1820705f609ac3ba8795116e2b3451b8a7d098a1b9c6ce8d251a32172c2e7871d1f3e3e0c7a44ab5801a003c008910714e22ad4560503f8c3e3a862d68ea095b31b9c7144ab5801e00340089109147a2b1446c844d061244448898ad915c2188c3178ab515aa28ec51380ff019e2ac41b083f9214d2b86007800d0022442451e91132222446488d8a3b019e2b844c6895b1a7226ec19a83f9120a440c678c61714d12b86007800d002233c4535903f15ba1b9c65b8ae099e31ba43778add19e22b8288dc88d1b052ad6562844d06120044007800d0c0e) (ReplayFast.packedGroup 6 0x458e3088e6ea2c31f646fc515f8b5a187c2ed51418b7a16ec53951338ac206640364f7d8b4e3df2894c65f0cc223ac0d6818702dd448688e88e50d3633746a3911f8846240a88ec8e5120a24042128d46a227166c30a8c5aa2132384633843312094416482890b112e22642f0873506a1440e3ca90fd84761daa70fc7f11c3d3d0e46d8f42a1e32cfc00a8013002e29ca874c8a521d143be17d887c94c3278453050eb8d0240ba873c917123e2f9a865c3190e06224c18b8afb062a3a942aa84a509561da469490c58f2a2092700c6151c012ade55b8b3512b142e602c8a670fe942d62d790cb1bbd28ee59b8015002e004c51d4ad986022b62859c301070e0d7a83fc89f11220dec1bf81bb023941f60ca80eaa0f3237c502505d869e02d46ee5051813a026413588bf04cd003600690b2a07f003485a503d801a42e281cc00d207940a6006907e88e700342394fc7801a4312725c00d1c95371e0068dc6943f003450f4d79801a35e27dec00d20a13ed60068fc69f3300347de4da7801a369a7a4c00d1f693cf60068f9888cb00342324f25801a3c92797c00d1e793c060068f00810700340414ee3801a3b8a040c00d010100f6006803c810b0034042403f801a00fa703c00d1c0d0106006804095f7003457d4eaf801a3cba685c00d1a1532d60068cb49d570034757481b801a206a66ec00d19b92076006881c9b5f00346d7495d801a25726eec00d1d55372e0068ddc9b8b00346e24d47801a351a6acc00d1ab1361e0068dca9a7b003469e4a91801a2a42640c00d190132fe0068cbe80db00340364c7d801a31f2633c00d18cd31fe0068c7e94470fe419c43418d2a2264482889f0d2a361c5118eb10bc23d240ca83410c5603aa7a9c4d50bc13d2651186951b0e227c2ed8eb18abe1352511c00d0d2a361c44f80851446203423988170b2a3ac42ee8f49031e1b6a758ceb10c5229b27a4c00d010a361c40188170a6e288c23986951132224c44f80811c0e17740c486670d853ac66c3880d2209361e34a8cfd91322402636c5510a692b960c5816e959b1a544804ac985560a4a55ccacd003e2ae41da911e957300345648acd0856288c5728c6d1132240c55c82b50ac201b440f8197043a0d4a636c00d14460d2c1588cdc95cb2b24566842b120a22641a5825d1e1a2aca564c00d0856020401f803d01062b9456489051132223467e8ad495930034636842b007e00f45118ac91e920c4c1bf834d1d62361a7a4c00d08562b242488a2318da392c5728acd0102020c56a890308e6158440f82b906a607746c3c69501d92b26006842b15ca020404183b5073a29b456a8ac898db0034572842b0102020c5768491076a0e745368ad50c822b26564890295db10ac23e8193031e2414574c89906992b962158489076a29b4566910495bb063c2464ad591ca11b2566c3b115992b460c68170959b00345118081007e00f404182fb001a10ac65a848909222b346858d471132063c1a64acd92062264446837f08d92b260068a230d36351c8824ac587720d3255cc7fd003e2ae455ec92114e92ae6511896294ff22a43b94963801a40a242bc4c7097e31b2046c1df0dbd0186381883d0ed900c62f7856f0bd900ae2f68abd025900861028305066d00461d28378801f03fc096400d811a00ac0068ac9123e444c576400d8056023453f800f001a00440469109147a00ac53b8a3b004229b41cb8030804341c40104031802200340078a3b00622b740469109147a01840158a7721de289c2d08acd15aa24743c388b715d229f442b88970d2a3d2446b890108361ff45628ae506063d4a42bc08d001a0044007802b14ee1a544b1402b959a00c456e8011001e003442b8a6d0f0e01842628599011a2b54010802b070a22dc53e8d250b96247c53a9109074e44cc51e402b8022003c006885714da43ac008800f001a215c536803115ba1e1c03084c50b32023456a9109147a00ac51d8397019e00be45b802d9462172a015c00f001a004442b8a6d123a2ba4016802b03ba051c010802b005e0bec1338375091d215e01088571572241e3178f4e90af003c0068011225228f40188add098a01842cc8ad5019e172c50a8c8f141e332401088a700622b7426280610022003c0069141075a28dc46186e709ce1dec3cf871d0e9e215c00f408d801e00340088a71011a246c564408d801a003c0088a710042245c57683a9224101860068011001e29e4007800d00220084030801f123a2bb43118da121ce2b22030cad500622b74010802b0022003c006802f1b0e29d472b8a3b074a0bec88e90fd04ce29b43ba8795159a08e451b86e7207e023435d8061087a115c56288d9122e29c48849039147a2b441cb88b70606033c53e8a051b3a34944ec85970b3637ec8818a270fae241a030c00f002200346c38a7500420e9488e8a6d21e2003c008800d1b0e29d401083a505f6123c0e18061115a0df407a802b005e099c11c903f011a1aec88e8a6d21fa1dd472b8a3b15aa442481c8a3d15a20e5c45b80cf20b940fe01088ad00c2117c08c837c9faf1e7c4644d87804222b448f8aed19e3188c6c34ad580420044007800d0c0e2b5455c8cf114da40fc53c8fd7074e43aa81fc011001e00346788a6d15aa2ae43058a7714fe29c4491907d14e933c656a8ab90c0e3d3c0104ad58022))) (q (q (ReplayFast.packedGroup 6 0x1cb470541f583ea2b22842c0b72109469e02e80150026005c51b51a580ba0054009801714e9457605b915ca34701740098017002a2bea8d0c1bd0705467e11e8c32858301741604f3d802a3cf28cec98314313b9620d8ee4a337080c25b873ea16711347994ec591c63b12847c3a3118539a61c38e689ebb129c2d684d29e270c844504e8d8bea2302721c313115a044c1d0837e9c6700640754e27819e0e2419a4e0f81ce38161db834e9bf308746f9c3b1069537b622290b28463088c1184de59ad204ca67bc78f1146231a66dc1fd048d334e061835298a30a443e64b6f846a0dea5b5c01901e12d9e21f8e2696c700640f98ddc96bf0c041b14b5b9c0603dc63a4b538dda078c38f4b4f8bc617742d884d496970c047894b479e8a350c0754b43803603aa19dcd1906752cfe373875096770c4c8474b3791ca027a583c27104de07cc1104a11895613e2495c7fd12011b167268f2a87d710340a3c3010669027e456892a813b16843538df48137133c583405f90a23af202ec05d169e017c5b786c50c5237b202ec05f16de017448b86c50c5e2daa03fc1a50bd901f633b84c10b8d017602f8b6f1bda1b140a38599166e183402f8b6f013e027404d807d00fe0fac36f8b4b0d46246448d8b67168e1e7c43e887b0fae01745af88531bea1fec50e8b5b1b3a1b9c3bd8df880bb027404f887b10fa228c41e8ebb00b924fe3c788c28e870e34067840d0602429c0474727874a3aa22eac5bd02da23ac331414796a6051c6f28b6a828f017c6f9409981da0d42047c445191901ee299865e80bf3a3404f809b01321b1436f86070d46383c3eb805f16d601ec1c28cdb166e18943158b5316962d3c2cc891d16ce20343fe8b5b011e17542628787028e1c9407a8e33147d01ee02f8b6b1c1e1f5c36286070e4e2d6c03d8b530c3a2d3c5a584c50f0e22dc53e8d9d0e851c9e02f8b6b19ee383a03dc09f01363a3436f807f00f6179436188e3120a017c5b58a1100be2dac04f809b1d1a1b7c03f807b0bca1b0c471890507f2383c362872708363812393c60716b62d2c3c388b714fa34645a187271b711d0e3928727923a023c3fe8b66867f1e44628405f8d8a18a45a7862316a616643178b371696383c3eb809f01363a3436f86a30c0e027404c807b00fe1b0c55883f9067e2d6c262805d0ffa2d9c3c2805f0e4e1c7439286e704062d7c3cb82708e4f166403e807b147e291c0cf8d390bda38f42e580f5167e033c59d8cd3084211a46b8405f8b320e1402f871d110e42bc59d8cd307462d1c3958b3e80bf166451f8a47033e34e471e85cb1c862cfa02ecb5b098a1f5c04f809d00ba017c5b1881f011e24fc46a86e90e461dd43bd8a3f10f62d7c68a819f0e850cfe5a58b530e4e01f403f833f10062d9c4278b631056466c70c8b5f1eba228c3b584f71186128c125873a9c331dfc70c519b8eea1e3c5af8e198dde458a707c09f01363a3436f86c500f601fc70c8b6b0c46383c4804e199d1a027c04e807d00fe24745b3887910fa38645ad878d120223844294e1980fe01f403d8e8d1216247c5a3842b1fc6106c5a1830311b2027404f891d16ce21f43ba86c51202386447188e10c3a2d8c5a786e9013e026c74686df0d8a01f403d807f16ae1b0c3128b371696336c8895199869e02c46ee5197895e13e28cac38304aa0df28c9c16d07e946463f0871ea2c3183c73750518b3239ba731c4a909b136d63c291609a5f05b4333476589521352393c6c50e4e1bf45ad8db516de22546978b6b07d624043fe8b670e062d7c3bb86e516ce0fac04f809b105a18a4311862f0dbe2d3c5a98b4b166e1a8c2cc91628e4f36d45b788951a5e2dac1f58901111e1b9404f809b00ba017c5b1876516ce207c37d872716be23044148e63169e188c31786df16a62d2c59b86a30b321dfc8b14e639a5e2dac4478db516de22541f5890100ba017c3b2881f0e4e3412723cd9d1439382e2548eb08ecb36d45b78d2f16d60cfc4478e0b0e0e333c731876500ba3a9c11090509c1734bc5b5809f013a01f403f88531c8d379631186c49a5f36d45b7891d16ce34bc37d86fd1bc934be48f8b47123a2d9c3628db516de2254372807d00f601fc5ad8e8d120a240432083f908361f5c3fe8fe31686023c46c8d2f1492382c4e28b531b7218941cb8b369a5f1b946974e0b860628fc524895b138a16646dc8e0b169d463e6508dfaa31b2814738c9c9191938be50e8e3c9b6b23b4372809f013a026c03e807b00fe233448b891912362dac5b38b4707d61b1436f86290c0e188c3518b4f16a62d2c2cc918d1fc636d45af84e71c520c047388e2e9b6b1c0c37d8db49ce30c041818e71167d46364478ea69b6b1e4c6da518b829e053405881228ee3223c3b85189915622828c3c0e70bb9461640284cd0f96160c25a4d6588ae0e7403391830312063c63283ed090e23a41688d650695460e1ce834ca3030bec43a50c58f2243128bfc42f18cd45f6453879f22f70eb446151798fb21eda80acc59202945de0cb8dc3003603b28bac8e905221f4a8b5c34f069606548b55173862a0d2c8b8c41d083e01b28b7c3170e0245b61a7834b0e721cec0ca855f22d70aec0364c7b8e161efc15c8c7b103945a63cb8d22a2cf223444983f107ee0664156806ca03733240cf901aa2cb0b8c2368089109d) (ReplayFast.packedGroup 6 0xf2946c57509ed4a2e315922f0bb9483e35c920ea3ef078c161829d23ed4a261de81dd02914a1e16381eb0e8e08b2942c77925070e2c45b51118b3238a287dc8372221409687d9024a5031e548775161905e1bbc8b0527f81c60d32301c23d11560dfa2fec5fd0c0549f63378648a4f710a4213806ca4f303940365275a4ea198a93bc5af1bbe49d632f81650a5601b28fbc22d23ee082a564c89711361f545548ac8a4e716ec2de8a36a4e3229430f80baa4df49bc5bb838f16e549be1cc83911751425e37190970db149b646e88db178d49ae83f8235007d497e6e5925f24d3240c480869d2079499e47288a096b70c2467f8c6b07ae0d8413a8b5aa4cb10ac449888d0696240c32082b90ac2207a931c20f06954986482890124bf204c81e4f5f8ed63d7c3b7428d851a0052791c4f70ee517462e8843108663c8a2e8c89f112e0d4492f85d108e6242292fc89f01d20d4292ec419082e01b292dc30112814966212842300d9495e28c895e9e47226c03684731e45495622b837aa4a716b444b8917123a247c60b8c131ab22f628bfc83f1082004a02ec05d22fd31ee02e8c7aa2670174899516780ba459a8b5c05d22d545ce02e9172a2130174884512180ba448288ec05d223945be02e916e92c701744b1400d80ba003281fc05d207d40f602e903ca073017481c447380ba11ca81bc05d206d3f1e02e8fc69c9701747254dc780ba371a70bc05d1c2d287e02e8a1e9af301746bc4fbd80ba3ef27dac05d1f69119e02e84669f3301747cc4da780ba369a7a4c05d1e91119602e84649e4b01747924f2f80ba3cba780c05d1e013b8e02e8ee2802b017400a401380ba004a00bc05d002d32d602e8cb49d570174755481b80ba206a66ec05d19b9207602e881c9b5f01746d7495d80ba2572741c05d1d05372e02e8dca9b8b01746e24d4780ba351a6acc05d1ab1361e02e8d869a7b017469e4a9180ba2a42640c05d190132fe02e8cbe809301740244cad80ba32b2036c05d00d931f602e8c7c98cf01746334c7f80ba31fa568c3f507de06dc56852518ef2081c66282a70665493e02e8f3d0026005c00a80410ed9493637387790e39492e02e868d0d1201b2727c60f1c9d46463749190a4930adc110524780ba0124133524580ba40f4481924385720d427eec05d002e3f72711c5810b0a388a920c8e70f9548fe2af85610bc145b602e821d22d948f62228be2a4771b7437085590b2945c602e9170a4730aec15c8352a46f017463387cca3530174455837f0ede46a43b55235831a46d2919d2310bfe16b42dc80eca46302c408d4ef1837e3bc2802d0050bdd48be02e86930d2e01b2916c92117cd48ae46688d7184548a64668c3e85271f4c3e582dd0525489e02e80150026005c51452258f961f44385922385b60a4a910c05d0d1e1a4481e8e4aa43f01748848900a43b2f8448f8c38a437439c6205219977e247c5e8521780ba245c4b18ba4a42b0efc4f58b9d1b0622945cb9215172527ae45189eaa42b3f5c5d084e7105a1dfc90a874f00ba0efc7eb8ba1149a367446488c50f3a22444468b9b12322e944b18b9f1b6a2e5434a85db120224142af8d3ca42b0efc3738b9b0f3a23227ebc3bf1fad484e27386112206396e72d85f0a42315ec2558534a41f0174295806d0d0e057c331520d91461e5c3b5520b822e0e0a904c2111e35481e00d811ca36b06d48da52058dce37ea901c18f03bd48063c6876aa3ff18543c384c50a0d47f60b283f4a3f720bc5cf51f987222e328fbc9a1133147d61138208a3e7077437051f19356380a8f7c2f9092147b60df86dea3d7017443a887305f2164c66e8d3d1215045608a8080a3d31f5c2c48872a3cf11341848366a3cb06f40df837ca3c7017436781db12ba21e28f0c2391b9d477e31185faa38313148e051dd92362e428edc2450ed5476622691d7940a475654e8914a3a7139c8e8c82f1d1d473e02e85330a5605940b6806d18f6020a8e4c4c50c1216643738df5239228728e6c9191741472e26286090b321b9c273877b239228745268df5121a1d3a8e4cd9d1a4a1c7447885c6a38f139c3f08e8ea38b13148e1c4e723831dec74751bf88fa1b828dec5990c12379a8ddcb8f06122e328dcc5530a6d46de334865f031a05ba8dac0b702dd46ce3bd877717e946c65d08b95173a3a145c9502980ba004c8144a458dce29120a7c10d01e2053a638c59d040a31c28d7c1110bfd39b67c58e6ca35b08e41bd402b8602166407f80cf0c1a0e2464689c9139e34946b489970b9219ac01550a7a14e32328d5c05d002a005c0098a70a35306ec656518585c23cf28bcc1190bfd3cf602e8f3ca04f237c8134eaf8e1245e2047c38d011d250e1808942965f1e8c5974e7f8fca39fa587c88f1d5d213618f8b0e8ee301740c4806c8edb1dc43b6484b9096022c42650278b36409a42bc02710ad42ee01c90baa2c31e048b04e19905238628bcc5232309422e181908a92870e244a1409b8952026a7bdcadf1ef545d63749178a2ab18348aa506f901e41ba7b9c8db1ee53ade2c28eb69c4b1bbc7124eaf91363aba881c77f11fd36d63748db4a06321148814f198e0e3c62587c8ad161d3ae646c8eb89f7f1c2c8ba4f1791ce3c5a1b4c8ad06d12bfe1d28afe9c171874818410983420422564c2d91f7d28462bd8a108e5b)) (q (ReplayFast.packedGroup 6 0x44dc98c866686ef02cc1bb53539b2a4d264f0888aa26f16ec2de8082a16b0b7c1718087216a12dc44a888d11c61dcc9a99349226e11749ab86a30d6a47463ba83bf118a18bc8e89354a26f223444c838105be021c26b801b075a0dfc89b88c4a6af358498c8660a6a7238c9a4930da61a4d3e48b934d923230f29a4c2e305aa4c4443c531989ae136c00d8b02a623155c26d52af85aa0b8c93d855710f142d625184d6852f0a5c9889351002a42d4475934926324aba9a4c7010e664d22957d0b5052e4c449a8801511d64bac1ed890908b20b54171801d245a21e42ab84d4a16b0a5c9889351002a0b6c17182c10b5e4d3438087331d7a4abc9a78de125d6197c85a818b12121e749a9535597f230ec61a8c17187e2e2c9098bbca6a70b0400a82db0e02080444982e3003a17dc78c86a3063a3af416a86b50c561b2c43c9355122e4d4a9aacc3d18662fdc61c8bbb182a2e24909c0ff24254d4e48e8c3e8bef17dc27b5351837e06dc6ef866111ce37829a6d34d0e16239c9a0534f8b5e00649a792af912a4aba9a6d34d052e37840439311003a006426a80690aae05bc9758895111a42d49a8825f0c5223129a8c2d505c621e43d0534f8bba0ddc975534d852e378417180872622007400c84d500d205bc9758661111a3c6435a84f6a68b1fac9a28c2ca6970b541718878a6331c2c9a05311852e007498c93110e021ccc9a4801502d606fc3308de10a56134a9a4c32105be4d1e1458200a45b4c549168c3ea62b246498a534598761f6461f5319852e4c629a1c8cd11b22f4a9a0c2e305b61f3298cc01d09ae134c380873300d2154485ad0b5261306fc0db86618cc2225c33250b5802a0b0485a82db255f226410050b580320054160816f05b6199c44f82009c4724645e74377831205ba14bd30926324d0439986b70b5e0a5c4738ebe852f16bc044808b08da1c04711831d00324abc85a88a102de229c4568067052e0dda957c5af0112022c236870108d2223418e8235255e0e941bf8049026e04fc2ee52af863a08d41d28201255e099a711c31d0116022400c8f171156090c45082011c460a5c033816f0cc215ec2bf8e14a683022498493190b5e007400c84d500d215440b786b70cc14cfe1818d94a64f2e745cb8b9f22062e4a98cc01d26324c9a99ec6ef0ea14cee602859918254cc660186ef18014c9e98493110112022c23687330e024cc42c29241264d4ce64718d3d12114cde93d9335873a0d2a999cbc50b322f0a993c31d003a134c11a9326a663022400e801926664cc433253338112007400c88970cc24cc60b7806909a54c9e100806b052d4c26984879f264d4cbe6138c0d184a2fbc2738e24a64f1adc993532d919a235461d532b8766430a993d309264e23ac85a83db02ca16bc32f85250afe15cc036890920c6486a7eccfd918714ca6613882f18494c9e984879b2621486e974921aa64b30e45978c2a86ef22841008377115d498e1dc9262a3a324648e8532387720d2a8e8c7eb186230dc6148c13262e4742990c70719654c7e3ab8bf309ce3042867cc13186230dc98b882f219d4c5e61884e717e93a5674a8c270dde309298ac91b17c54c2619088eb01124c543808733261242d426883e907b60594100806d046a4c5c97e53098d6e4c2498a531d9f7e4c6e4258586a6134c6c3998701064223ac00e84d3261215447df866510960fa43af8200a63723ac00e85b50cbe4c6629284d2a62b007498a852509a94c5e17a82bca62b23ac98885af26271adc32f5311803a135a987c34b06a20edc076530d987e2474620530b86020d7a984c7330e020c84475801d09a615442ab86650b0e0fa427d876304014c1e2ab84d2a60b0e141c5837f21e14c0e4548600a603325c1af52ff8ac249028fed17123f94bf616f846aa5f71f643749092a5f330d43378c1a8fa3139c2cc850713f226323e7c7d1112a1f3a780c06900d610e2649c8e91e0101ee47385bb00f5112e2de8c92889311242258c5ea5ef08741d88352a08f296c5264d87a08e361a97ac3971b49465e44d86fb0c0217fc2c09196a5e7155c2ae86e29cdb1bbc73652f185de4bbe22e848ea5db0bec3ca826e98e313146ce8d2515e6331c7e885cf18e2171a709c7931c254bae2d790b51bc2199a974c91725cf246c5f252e59c72171c2cd8c0aa4ff01b493d927ea5c70c444ad52e191420c5c18c8040a5bf22741a752dd8df61e4496dc21119794b6610c8352a5af1bec3c8876a9e9705547a552d5863e0c741a052d3863a0202968c905085e11ca967c113074e0de2075c5df162e03aa966c23906f14b2e0878378a59313cc02052c78c3218545bc52c5a30a1dba19fc6fb067d4b0e2798772a5831b8c35d8594a57f0e9430152bd88ae0fc295ac23d074a1e5495a52bb8b2a1b8a95ccd3d12154ade08b928ea56b46a439352b38b0a06fc1718014a563045c2dc8604a55f0bd414b52ad88be0b04189839d08ba40a41bf52ab9086211481452a9933a2552953c313073e3aa2952c4f309ea004c02052a38322077a950c0170026005453c529f86260e7c3014f49848a3d2430245238a46161c2ab84b4a53b252c023529b832e0ae494cc56100d94a5e0cb80ec8acf14342b3851085fb09bc13682b105f94a56189839f23594a4e03684d10bb54a46034818f0b2a1b6a947c7070e0a) (ReplayFast.packedGroup 6 0xfa614b83e78aba136a1f2c92f147d06360c681b702dd0a5e14b8b5b11ce13641f487290e664d047308765099e16bc9a884d107ce4ebc042935b0f321e3c2ca88511d7a0a241f2806d1c1a22e481a85dc87cf16bc4739341089649dc6ef808505120f6c1f38ebd057a3834434875b10a139867f38423084a0f6403685510fa51d963b281bf09b22d6c47383e90e524d0414b939b202a1614730935a8ecb2d6c26c939b0ec93ade8b8835087d313645ad88e71d6e16bc1f48909084610941ed900d00d90fa675b84d924464ce45ad82970eea4d449d786a30b5e239c21e9017202a199c413858507d2005c8d588cd0fa629a49ad86e5111e1c0c8d38915153e293c3a4937d25414ce626c8b5b05c6405c80a52239d6e16bc5ad88e727713ade26c8b5b11ce0a5c6b093091a5e1d9475b90150b0a005c26b501591ce49043e7889b07d2199a75bc2e318b2020a3b2c8e70cbe198444d83e90fa513665ad88e709b21ca49a0876526a2134499c84d90eca133c14b935116b6239c39493411d6e11a4236907126b53ade2d788e72682377c32f8ebf02de14c4033818b2446242475e8a71122e29b4730c7991cc11d965ad88e709b21ca49a08297202a06fc75b80170ec94ce699c8468a02b2d6c47384d90e520a5c03d87649d7f239c2de8ebf00252c0e0db80810b7a198a3b2d39b276e134a26cd34d052e2d6c26c935111ce4eec3b2801b002616145814765852e2d6c26c93510b5e239c80b866702de01a4033876505252c0e80a8b0309a94eee2d793b9a02e197a9a6cb5b11ce0b8c80a93b49cc74d3462044d991ce358498493b509b24d8432f8eb70b0a398c581c06b244913666b088e71606005c33384d911364ede0358292a76b0b8c798cf3124494ece9ad93b191d6112c88d865ea75f004c2be8d2f91d616f46974b5b838e2d6a9d6c88d25d54eae831806ca75318142fd862721094e9e48b8c3b1812305c61a8bf9274b16648b053a39bc2198499684b70eea36649d189cb0b12155c269801b22521b7430393a7122e2f4c61d8c09182e30d45fc93a517494e9e6038bd118722fdc6198c1517464e9618186ef0fa14e8e30285fb273318948424b5b96b61e749cc53a1909e468a9cfc78d26194e76307860b17d14e669cc930ca737154425284d2a7331e6c5ad53979b3218129cad27b06a14e4e82b8e38a7232f445d1830307a14dfe189919906fd4d9e6018bfb175a2fa46008b7b2426301285ac30307f60f425adc297087a12dc3ba90b50b5e4d445ad88eb25d605b41ed81651212446c32f86a326fe116499693670d6e18a400b91ab0bba2d1c5358a2d11462cbc8d38a3f105e24ba9b3c6b726cd4dfe85a8b5b11d64bac1ed890926fd4e3e3cf922ca71b20bc48a538ba3564e1648d91a4a6fb187c703511b9bc212940424b5b838e42d49a885af26fe2d6c98686290bba0ddc88d92eaa6ef0c4c1a753698c3a4e0a997ca43149e1c7499752af923a2f3a8fdc5af26d219825adc79f16b536568fd8b9c96b742d49a88d9508da022c17182df16b60b549bc86b526fe21e49bb86cf0b121a8c996843d096e1dd44b280c3270a12441fc92af26fa4e1e6158c3918822fdc60a8c3323a71f848e9537d922e2f4c61d8bbd174a305c61a8bf906120e2c417860f09ce4df419a5385870a0ec41de8e5d122e4c945fb8b8920e6404a72ecc3b177a2e9460b8c35171620bc5a58e5d12294dde2d7937725d64da61bb85dc9b2b4dfc85a935108ba41c49b490b526fe41c422e932d26a216bc21e84b70eea405c32f8661113222340a8837712ca181c315938505f60e949c386df10f244a423d8827016e0d341bf82231b2a30b45d28c41186a2e2c5fc8b3f1a224bd26cac917264a2f445d18a3f060633fc6ca538989ce3a3a9c3c5570b22005c26a53858cbe4e1436f912908fe004c4218878a70b223444a88670b22468a9c1c8ad0bfe02ec814811709de01029bfd37f24594e063748bcca6ff1e7c90d537da03626ea9bdc91b17b94de63658878a6ef223444a9376a6a302249a84b5ba16a16bc045808705c60b7c6f0865f0cc2225444683770bba2d6c314861d0f424dde3b99375894613da9b9c0b702392d6e85a85af010e0ddc2ee860702a2223444a82d505be0b8c996843d096e1dd49b9845d0c52187443c862b0b12155c36b84d50036124c251816f0ee605dc0c58e95092236ac1c29013264a2f4c6168aef16622db461d8bbd174a31045c5871d0e42081445b87e316b629ea992c9172649404e5238c8f13f22a0c45b8bf7182a404c6195373a16a16bc04383770bba18a490d5371987620bc61a536d97de2ecc6138c25181a484c5c05137876e0d3285ad0b526be44da9b2c5991cc94d7e4758900a26f44dc85a8d6126120a5c9b2935f26d94dbe009801ea6db23ac6b0844b0cbe16ec9b5c33d14e14d9614b90b5226e1e7c6b0930926ca4da635b801326cf46ac48b8fdca6cb23ac6b0844b0cbe16ec88bd11714e144de85a88eb1ac20a5c171845905aa44dc33383db12164d92624cc4917760e1c5f24c49988a31229b2d31110f248b29b1c3131b1d4d862dd85bd010942d685a81b726312c0e00b80131606136285ad0b51ac219840df935f89ae1adc00b535d8606139c888535b8d6e005c009911723554d660c591b4a6af236446a8bcca16b021c6b090b5052e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ecc6cb901709aa4f7c7f985570d6e51843cf936aa8c30c5400a828b07de105484b53b3862a1ca439984d1114222ec8b9508797ba1f845f04ab3813216bc63488eb1566175c8438315202e34bc9ef8ff31b2e51a4107941b2435421e39984d11d6d2ace04c85af0bba0384074918718d223ac6cb829727665194559901709aa4f7c7f9855728d21adca30801505e6425a559c29718d202644758d9728ca16bc2ee93b301c2405c9ef8ff30d6e2acc18a8707041e08dc84354658b5e17749d980e1230e23aca32901700924f7c7f986b728ce51a6041935aa8cf0c541078015051608cc17883ef068e099aa32c7a1276703a42d7831511d613448b8806d07de39cc1448281050a05ac9d940999b86026278dc6b71e35518e00a8233210d026604c84d6a8c30c544758707002a090414582e507ee1d6c32c88a09e3700548438f1b05a621e29a3c015047e421a88dc16b0d72198204ccc690e6602643cc8ed111d6365c9165087a68e005204ccc69052e446c4758d970e66134c0348d2f24360c5420a90870131517e4758fbf010a516e92091c7a832214288dc31511d615446b091710e660fbc7398eb702da1dc41448285223531a6a2d91c718d1514e44c9452a8bb16bc2ee88c5111a4fda9ecc24506f531a6634879f18d25174314896528b64f642d7901727ee22346c1922ca8bb516c26b535592324d5273ac8e7283244f473a545b8f3a31a2a2ccbc117962f3c5e28b75174e484c5e65453913e199c7f98e8898d3514c634868b1b85515e6928e38881b10042068b8ea8ab043c8145453838e31a2a28c5b50d6a197a96ac8ab25aa2282a27c0ff1ec14fb69f690730c262faaa26c62b230d512e79e902906f147ee2c084f8a1d743ac35a861d06ee47ec9758de10af6223405d5449816e00f2634cc69288f1e6c98646c18b6a1b02a20c1bd288151161568200a88711145df5441836a1982a1ec6b9287a1982a1fc8e70d72377c7d281ad10ce1b7aa1ec1ad0dbd44f6473913ca8770394945513d8a6244f2a1cc283286f0bac15e5435807a00fc008513b91ce14c489d4fb19f622f8aa19c313073e0d2aa18c18b1d1150be1d2801304722bfc177810b248d4c4e4738531262550b66078e3d170539867308c15180e18345c44e619cc22fec3098b7a84fb0f541e882c504f950ae3e482870cca057c03653ff91a64ffa206c40d177d50a667c8aba9e0f062c7835427975637d45da5425861238a256ec19515b9508e72c89daa8434aa4104541f86122eea8d1d1a31e322beaa0ec0b1007931a68e38c68a8370ec41a754198f960b743e9541787160e5c5b9433d802646ac00a833ca82b0a0c04182330401504e5dc8ba107160cd2a08cc1718122e945288b8aa81f0834100540d82d20202969c31f25a54dce11c837b07060eac9b9540b84320d2aa04c9191771501e1778488a80b16648494c6998d24c329e7c57f1bc136f6473892a98d331a447393cf1b7a24aaa01cbbf088a2e9a9e7d3f327b231a447393cf2803405c7f953cfa43631a447393cf05f601a42a884d727be199c9fb8b330bba45fc9bc53ff880e0f529fec6010162381a9fdc70b051a3af29fcc70b050e1f4a7d2c15f02d23e9403653f78cbe4fa43334fa59f4a02029facc17186a37d45fc51bb9d3646ea634cc6927e716bc26b53f1889a2eb29f4c1b906ed31a663491c79b7a071a634d1c70d6a4f643519357052e12dc3ba84d500d2155c9f487951d2a486c17d8879104e4fbc48b932517ee30cc60a8c69147d4fbe5fc8c35182e4f843a48e539ca624529f6cb7d0c1e2de29f5c84505e621e29f4c6b71bc21ae49f48667236a4f6c57f921aa7d3226444693e3205208e46e7921aa7cb22b430053e3911a22648ca53e197a611345de51c7a7be4f64446921b052e12dc3ba901709aa135c9f0866100d2155c8da93e527c618ac3ca82fb1d2a21e441393e7122e30ac61c8bf7182a471c61953e797a62fe461a8c41177a305c5c58309089a1d241c88c9b19194f9633086db035a47ea9f1c61d1ab94f864468899202e13543308069236a46529efd01709aa157432f53dd97a6110c5f34dbd8d1636f29edc01302dd4f663408dbc87d310fc5ee4297852e1e741f453c3a78620b44158c2ea78730c44178c36a6fb0ed41a650158f32135214bd015052e0fa49e1937d26194f5e16d82d505794f5645485faa7a72ecc1c58b9aa7a30a243e953cf8f3613527d6cfad18194f3684285fca797305c5d28bbd16962e2a75bc3151d6d4f26475934105123af43e993c78a6221429e2c1bb20514f0e64084231f69193632692410b0a21429e0c34b06a60c6407644d98b7613629dbc8a1164e0c6404044d991ce006c29984d8a02b0fa43ce9015276e0a5c342930d037e1adc363934b002d4efe48f891d17c54ef6343806ca77330242cc8c16a76f0fa414b9015003616ec252937d0f3a063433493af91c64c329bec79b07d14d366038c1517ee18246038bd1187230546198ba30b3238e4377830320ad4ce60cb819906a11d960448764a66f0e7c9bb5015852e1a0480a5327978a49de07f8b74a4474c9c5d05035a4f64bda80acdc3052d403618993369cc318643058b7c9bff2a6471c4b5b87424dda497c8e7050e00543858dfe8803101c2008b9090d349ec1a643e9852e1a041f44765811611b226cc18d0cd1) (ReplayFast.packedGroup 6 0x22fe92e83f28d8339ac2738e5a852f017c342930d00be15740e3879b09b5071e340805f852e017c00d801d0b76129425486c12026071c599879f2762198489486df0aae1654044816f245a3c1c45f86dc96672ccc794805f094a12a480986c1052e2d1c9aa86a3094a16ec35a879d010e12dc98c8667111a1e5c91691d323a14cbe74a932ea7430ed41a54b47a6aa022c2658595010e18a45a386e29677229c59d53558d6e1ae400b4b3380be12942dd88eb0cce05947f98f290d4612a480986c100360a5c35b86b5002e48b4599935f0f2e0efc177848f09121b340ee83f9242a2c8c57f935526cb30146098bb912862e1a9afc315082a0ed49adc3ef05a21222599c01b0c52132c2ee8b3326230a04036530585e61232809c8e701313ca63cf86c0968f12942dd801b0bba51740c783771e522d1c0a181de9ba318243068b7898d3472c5ea4b33a4ba2d1c44983ee8d83017c59986c1094a16ec9d7865e8d83017c25285bb1666197c471888d1196007403d93b10cc2006c89484a3052e12dc90d86df0dba31a42c4855710e2181c572927b091e51043608dd1262218ac3ca838524361dd474a9013074a4c94982890d27cd374625285bb0cbe223425194410d82238c00d91290dbe164436e921b1132007403d93b1099e1e343188dd127454d1e44c839f06994c7617d83a5090d31a624688710dbd2cce02f84a50b76006c6348b3311c6199c7f98ae512152cce634805f16661a8c98688e70d6a1e6c35c86b7002e0a5c25b87952436232c3ba91d3260b3a549c38917187630d441793eea27b4e9c61c8c3317ee301c60a86ef105e3b6a599d30d18d2017c25285bb00360a5c3338ff316662b940c3913d243549ce60385991829474e446889923c10fa61f48bc89fe322ac7f8513d8d6e12341798016a22f09541724c6998d2242c20d91211e374efc61e892117c93b6e273860926c93b4e90e891f17aa2f5c5ec93a517bd31a602f84a5095223ac04c85bb0cce05947f9801d052e4c3490d935b05e631a49f585570d9e49742464c699da61ad435184b70eea31a49d3938698d300749ad930d24360bcc14b84cb00da4974634825f09113b4e00e8733099a01b4634d21b26b649746344d6181fe2d7a634c281286d15a65dd844517c907862cc8df4813316ec7f9913d2832005a02fcc6911d615a40f0805f0cbe1e7480b405f98d223ac2b481e11202017c7c68ff31a5e0a5c25b809906424c846b0922d10961adc00a8d7985160bbc98e4d618f3e078204cc77514d629c448c801f0f321e4c35a8a2d14d228dc8e98a7880bf0a5c6348ed303c202646bc805f1ac24c126bcc799202a405c26b85571a5e29c448d8a750c52278c84c4729976e30444a18b8480bf0a5c6348ed3260a405c14b8c691da607842b488eb01321ca43c7913d1e364e6c02f85510cb60fdc706925d051222e485281951af13586475865b07e20c8c9b541e183c215a463488eb052e445c6b092751db6105c90d4d61852e31a42b481e1222e23ac769934724e623ac2a88d61207e497490d5347852e31a42b481e1222e23ac39489011e36486c2a8925ca22f23ac1ef890b268e112c88b534791d60f7c9a38d2f1fe651a29a3c8eb07be196c1f883f306460a3c040935aa60b34bc9b54ed391d63efc32d8ab287bf0c84769405f86460f7c041805e9e3723ac33383e30fa52ace1908ab29bfb223c75e4c9f85ae21420f0cc6911d6240463488eb0ad24d1c7c6866702ca3fcc3518c9f1bfa4c1419081e11e36026414b84b70eea486c35b86b5002a0a2c17983ef082e01b42ab8879104e4e1c48b8aef166230d460b8bf9174a30ec8b0860f1cd6139c2d285a314a6326449689f91506253428692f500454d1e78d856918d223ac9ef531d84660b9278dcdfd0e521ccc9828c9f18d223ac2b4832111420a5c98e8f8d0cce3fcc78d828507de0acc9af88af268e4e7e2bb858510f14d7e47594509e370594190806d0aae3c6a98ec8eb0642197c98e8de1279e0a142b983ef056621e298ec8eb0cbe198c2a8816500d94c162b48c6911d64ec47c692739a5e3fcc041890126b548f601e803f070a0e2c1bc8a72a28305ac1fb4edb8ad231a44759275084624226fec795193f31a44758901261915a62d784d70f3a15a251ec919186115a62b493f2941b020c0428081274115a676d856893cb48f45dc456998d216bc6fe939b0b6a446c30385bd113e22442cb889b01320a5c25b877526be4c745368a3d007e29a401e808313ca2834538808524e629e498284e7070622dc8a08a7d150629ec18089f71932067c4a085071bea393c53585692482209c64f531d98d21ccc2d79307273616d49af911b113e226c98e8f1b1396486a98ec5af27364c746344dfd9bfa3b6e76d939e9bfb1ccc2de85b50b5e227c4488597013231a425b877527363b6c88d93b314da29dc51e803f14d200f4041808524e629e430493051bfa22da9d9cc690b5e4e6c88d84d30aae01ac03485b5113e226c04c82972766518421d8f1b1395518644f88eb07e2196436c53b38b5e4e6c634911b09a6155c98ec5b509f63adc35b931c9db74d7c6344eb7913e226ca314ab385220fda04ccc6911d60a5c18a8099156615742ec924b22e23b6c75b536da6da30a255ecabd003d2ace04c8ab30c52259407080e9052e16bca268c6911d6)) (q (ReplayFast.packedGroup 6 0x4d0c6048c3516da2cc457794e300922e2c6f88ba529be53ec7d282230fae36c402892049be31b9c18180cf25ea0e5c38c8a7d1b3a34645798f9f004237c27d2c2f900d6534c10c94fb27ae11b415e823505310cee0358bd3288e30b461a86e718121dd4473880100f62fe4a749491098a2e94181833b055a4a140ea86df10ce3af47d2889b0cc54a165fc807b1002239c0338c351dc629c42de917f2626198c75e906309f246d444785890c0a3afe3e88c168677200447382f90dce538c8718b8b0b7a4bd41cb866314fa05a42e28ebf040650e20e3c917181230d490d836911d6112c17d8bf92922071c50492850b26272c36f85b528a20754a3885550a4a29c443c91ab06420a2c171918507de4fcc1fc8415090201245c58ba504ce033c97a839704060cec53e528591d601b40b28e9d096215cc3304a0991d6112ca63807b24ea01b492e8a71113e059414883f4838f486c48b8bf929220bec1b488eb0896511c6168c350dce1dd420b94e321c64cb461d9371038e1f5c4369205139628fca288caf2941071e475844b05f6105c8718c3b171601ac60484c50dce28245d292f514fa36746928a5b198e50441019451038e144c13987baa1c7019c4ae94eb28d50da634283690d4619aca238917186a30b460486b5182e2a6c5fc4c71a4ba116424643698d0a511ca7f866b122e1dd490d8aef16622db461a8c2d17f230249a18683277a0beca4886e7098a0a6c9c98c3b26e2438c93d8ba512662e2c6388a4d14fa1d249428c1706d22ef2871cbf929c601245c58933174a0ec410c94fb06a6088c06190e31b614e4e5fc949105f64ef43438bd3186a19ac4ae9501174a0c0c4998b8b077a538c0ee848f055a1364a818c170b324e4aa81c5b50c4a0da48f9876510ce13e475e888f0bf55406343895d05f64ef434194d324f636ac26c94eb29ca29c22e2cd9d1a32171450254ff922e1a14a23866b243630d46168bf918121a1c34193bd05f6524492e84c529c601245c58933174a534c1d8821929f6115c22c8353048e53f600c80ec92674bd4067893314f953ee1d8821904cd53e630385daa9cf16bc2ed494d929a539aa1ac8ad074a2dbc4269434a9ef0e9467d47f78e42152c3fb4b6f863a2dbaa7ac68128a2405c34085af294953ce04b809116a2139c28754f1865a172aa77d4c729a70bec1d8927b0911531e2c994c6a90f521c28f54618b9e171c0688df0a87f2004a6953fb8d025304819837701d22574a1f530f8512239c8c994eb14d9107620e8219062a0d2a504c8eb0896019c18a841d04324c3a2b3c94d1412008c2b34e9da77a1b6436f81d9030e3a743184ee38e165184771801499a7080c6694ee390824fea71bc8e70e1214cc25a8e371dc553b62d7806b11ce1a044d2807b287e0ddc7a954eb841a0a1c15e54e984320bdc033806b076249eca6f94e328720d4c75f80eca9cf008c28854e583aa1b548bf8878a9c70ef4a70c1dd09212aa638485331551537e0ea8daaa40b30d45fc9205181153760b288e7277a5204a6dc1910dbd53662958fbea9af239c8fe852b0fa5535647387090a665184a3293a4a3fb0c548fe806ca983164ca6054d3883a0bdc1448219057953464738fbf07be14ac92e546d864651b2a67c83909da1d3a55ac8ad1569530e18a91712985533681e8908a987239ca6154cba68623345f391ab24ba532642082f308b2478c24654c387e20fbc0b294c2a98f1ffc02f94c0955b1c2455654c58a9a1c72a61c28900d953063ff852b0d06158aa5fc039006e1d52a5ec775096e397c02f547991d651e2a5dc4c70fe21c72a5cc8e30d0a4982a5bc41b121552d60d694b3830e077aa58c3011409529630e85daa88f52944719446a58f4b1c5bd861b17d152be6188db1186d52b6956837ca957181c9de86dd0db2076c2c9806ca9532f2c4178bcca94f038481954a5a88e36bc7088f1aa947022435c84b0a943144c3db4e11901a3842a4fc92914095276085803ca937038c1a954998de21d3aa4bc4e51c4952565ca838b175951d62d780e928e9524e2da8917277a1ad453881630cc5151649e8a0b0a89524630d860f0c2a2e2c60b8c090d6a1a049f9548f880e0c0c1e745458a1a143c2a2858ca91b1ac448a548b8b5e1a04a2654898a7a01b24c0c43d1301521e4ff8fe4a90b1cc402f5483a4ba4af2a40d2750cc2227c3e283f4a8ff105c15783eea57b0c6c95e547d97f2139c60b547b88c6118400a547986420fdc172816b0029464e1919192a8ef3efc14882010a623af41708850a8eb492c2f054738b7651c6331865f02ca149c036546f89ca325aa36c16d0896428c9de527f876649fa7eec0131fb951ae03d8a70a8d3005400b80132542183c5345467913e0fdaa32c841051e3af2775d3411dd54ef634193bca8c718948f954618a6220fc920530588b24c12737c6091cdd4ebe45692b1275d51764178e64a88314b400b53af911e4ebc30254379ce60fd416d8294a7e7189482a53cf923630ea9d9c2b708754ec648b8ba4a75f1bfc380803ca74f30cc7128c38a74b16ec00b816b0cd1447e88f8c80a74722943025319811206bc91d51d1917248ea329c8eb113e194c851501385521222794c8a523bd396e36a848c968f246c5f04b338dce1d2214bc041007a17f20e3c2f924ba0af202fc05f0aba071c26d879d052d) (ReplayFast.packedGroup 6 0x3054a63925d17a249ec5d183030f460bec1fc88cd0dce2cb457587750cd61a1c9de895d05360ab415b8a0900922e240678e79141e285450c8cff12b6323c4e2859f0b3a331c19a8205070a0e2449c848f04ce2eec4d9845f058209f40a88d6e941331cc17d83bd2a06123a05bd21b038e30cc3ba80b70d461ad435b86b9182a3f741798bf729c6139c0248b8920e6282461c882f0d8203d407f8aff1775282635c86b71fba0bcca718b890d6a30543518a0905062e8c248848d074a10f4362cbbb0d8a2d2a141c2f31082478a05bc0b70d02071c62088cd2436511c6158c330eea2fdc17d94e3050630e43f0882f089623ac6de8c15270e39ac25b8a4d2066296c65885130cc20ddca6f8fec88972fdc34085af185630cc373865f29ea144c60a87b7208e39aa141c2fb29c6012434085af11ce4c4c03d8a090cc64f7c22540b78eea0a0c05b86a30d6a44f205bc1c718660a0c61c882f288e30ac62087e1180e486c3ba8bf705f6538c26291c100922e24992938709ba185c51f8a470b6a33246578d391b6232c4111851314665144330888d0c0a02dc6d1811b22523a1a519c66b277a173ca7d80cf1745136632f8e310cc90d5e14083ee8507071c6038c41288e30ac619877505061a8c35a8c1523922fda141d4c711ce071c6038c41119a486ca238c2b18661b9c5fb84db05f6538c26291cb00922e2460a86170b6a0d5c5e884d928a24c4c3318a1102a228245d180cf1466076c0ea895d00da46d49ed82830c0a21046fe4a338606101c248848d070a10f419a8a33267d282617d94c729de36aca6f82c103b653ec03644d985f60d5c5e894e317121dd43358687277a2574a7584d91746101c06783030b9e283c50c8cc9138a38dc19a8a6d070a539424844d9a77a0bec343895d29d653bc6d594fb09b2539401f435791ce0d5c03d927510024c3a1abc687277a2574a6a930e838f071c1ab836991c61a2c6e5892b1202351c741818b25d640ca1abc1c7122e511c3ba921b186a2fe4a4883691da61a8c35a86b70d72305c8d584e714124cb461d93711cd61b0480d8c9901ea29ec5508aff116e24541ab8bbc94131ae435b91ab0d6a305c3518bf929220bec3ba94c71082497493d91e3174a282457a8b8a9413139c97a8a0914f6123c9788c6b087a2d2c5de4af585f621048f188e70d0218ac1de86e315ea123c4368f309da70da490d8917038e511c6168bf929221a0461a87751d7e30ec9b88ed31f4a2e946de8c171cd6326454192f51716415631590549b7b1a04a7a861d1dae1b740d78dbc9f4b2fe461a86e70d021dd4a45927b0b261b7c36c81d508f6187460b93e71cd629346ce94bd294e2b9408e93e313493b4e5fc8681186a23ac92e841529ea164c5d28c170dbe39ac0ee8c9917162a0c97a4ebf91ce531c4d2925d24f6062c21c895d29d90da690d8917288e30b45fc949105f630d4373877529c62e2c1b486a30d6a1adc35c8c172356139c50484910912116422e82e326864fbc8f1937094130e141d288b7177a29ec0cf8f2a86d3245c90d9447038e30b417d94e317162fe4a488c350dce1a042d7877506d24dc45048ebf174a4bd453e8a831b3a3264a5e8749294a305a75fd37118760beca718bf9186a1b9c3408775076236aca6f848903b636f460b93e71cd650cc22e8a4d040608648d58d9d198a01b42c894bd0fae14942b14dbd8d0216bc30e90eb0bb5282661d932d05f6538c5c58bf9292230b461a86e70d0216bc3ba88eb29ea197c60b85131cd6293464c8a5b15061edc3dd88b725ea1f5c1398385174a122420e920523f90da648b82fb29c61a042d788e700f626949ef836927f6112e7f6903286d3239c17d844b21c628220e3cebf1522071c35a8ebf0d460da46de8ed29d7f071c35187750d6a44f490d81c70d6e245c35c91ab05e6302435a8c170b32182ca238c2d186a1b9c351891f298e532c42091e318e22f4c5fc84e71c520c0c90b8e9da4f636aa6f8c7b7195e28fa650c815067710b448541c7838e238c1b4833b1202238c4368e9d1a8d0cee47188151201071e1b49447122e486c61a8c2d18121b9c0e3934317a60cec75f8c3b26e22fe4a558df1194201a4780859313961b7c2da93f303aa11ec0248b8b1f4a1f5c2aa91c128a2198426e888d236a18127d2c3b10b262fe417d877500be158c43c85250a4e46141338203041e331c5388c8f109a2a0c5de8ef5872222da650c4c50dce2db45988aef0eea01b493d81db174a1b7c1818ca10b121f445c593f3182d37c6a558bf905f630ec5e98c09288e30b461a8b6d16622bbc3ba94e317163e940ed806d0b26272c77a8ba5194337c497a8ca11cfd3bd62da81db05f60ec424492050aaa198489494531de948162c9805f0ac621e49a5852510a53e9617d94e317162f4c5b68b3115de12446d58385074a2e9445b91bb1be2033c53e840319113afe19d8917038e2f4c9a19447185a30d43738c0924360da43ba88e7298e01ec0368bf92956076c74e84c50dba162443688671f4a10a40c58ba50cc60c0c2da8ebe9f4b486c17d81db11ce538c2468631244a16d4a49920f1dc50cee48b81c717a64d0ca238c2d186a1b9c6048b6d16622bbc90d83690eea0a6c035833b18762fe4a4884c51f4a49ec5d283031be22e2c9f98c17139616243e84fa597f230ec17c829b17a6))) (q (q (ReplayFast.packedGroup 6 0x3c549b588a10182209c37281510ea229346ce8d2513b235744668e23267e404e8d88b9a9abb49ac5c547ef8ac220920c6c18d204205ba0b4c66915ee05a421b82b505761224171846c886f516c3e98765055a404a094c1290fde5214a8680b6825302dc3f794db2a2202dc1dc85af29b6239c094901727be017c32f84cb104a176491c4129816e239c6ae83b90b5e536c89b93d702524dac3858317164e083c93188b90bb61a24925927b22d650549fc93c7086d04a6a53831901c204a492553d791ce2ab49eb84fcaa231c34a87c05f2a1b16bc34095078c52176a9b7c01526dd523e93d8e3109154e2636c85730a9e16523f7c0b70f3a1fbca6d80b721d248b23f7d5071812305c61694db187e2db457787750c6620b45fc87ed8b3213143048b33271229343f787ed291d541ea8394db2a1724646145509979e304c99d8bf5262e2e1c5dc88d31d66490450e5507a9b624646098c052a0b472c5fa550391ce01a4035852b0d064c9426c52178026485a9bbc20301864dda6aec8a50c3e3572634cc6917b154064cb898ca9ff18243088b7a99a713146b582ff12b628fc5078cc719a6172a6b5c4c5069a0d2c06182031ad553d60f9803ea9e730d4a77c91b17bd523e692948f1c7153b648d8bd8a9d73024a74c91b17ad539648d8bd4a9b71e7c05b54cb8036046a9f8d3f11785523ea4785caa46b22943118d5d8b6a35742fd8a11246953164178c10a95720bc5f95493905e300a87fc2b1056e123254cc60b153243faa48c8170d1e2402a47c1830cf9522e2c98683139548d632f92350cd151d61818e6ca8e3396464650a982020324854546b93b60f42971c89b0ca24b8c57b4fa19f423052a23c819042a1cf2a1cc21f0e7950be5eb8b910e222dda9fdc57f0a6d4fce6088c8d17094fbe5e58bcf17822f3447f8bc4a7cf087499b53db981a304c8ba8c0f1052304a9ebc089003614b40b78668a783062c03653bb8dce2f7a9d3c4dd15594e4e2a494c4a70f469421f90f0a6f3160c2bf84b501094dce9de8662a64b4ef4907865e9f2b086c7ca4c878a261bbc643530f8dce256a21bcc7d055a10da97fc3b1041e0d4a434c3b110d1490699d924117714b8e29592fe9bbf4eec6ef528580d2158426c526b9812305c8558ba4835b198c36f81ad030e4f6a2a9c5530cd140ce469948e9bbf377c1bb903292a323744a8524186122812912cc090c16305a910cb5d29e62d2290bc015002e28b2902d20517dd0d763aa835d12b548166128bff03c230328f1cc0117f62ccc5f4517f83b61b7a04cc7090a66026250dc70b1d7a49040ff8a1aa27b0ab463e513780ce51d2894c8930699445e44980e3226d2ab62dd8aac8f43043401e40b7a88e02dc3d044659dca1192875c68b0b5e238c4828901084240f42af855527ee40ca4f8cc670d22238c63f8904929f253c4f850e387f2242a839cb8f072e2dd2823c2892325406e16c81fb048d3d1e46c8f469f4b0adc15982669f3703944b24f318b6a3afa785c3b108561a3c640821905ea53ec806834b062e091c16f84889dc7059478591fc9da70ec4215868b19021a4410c93c09d8f238c910921e946b11749b9467d80b228d433e4ebf8b7616f49354e87871637aa71bc39516e138c60c78191069937f67638c049be3304c48c8c169b7b3a0c4804d6f874a115c1bc4c73921612440eb8d4695eb01b410c900c8d8b3e0c9718c74838f0c841fa40b7838e30cc05b86c515221a8c471877517ca1a1435a8c1514122f4446c8443125648744178915153e293c7358bf68d8b1b1405b88e30d0a2404536c86d29b6351a504c68522391b1655880b6889706fc7cd413b85b60fc205bd447038e30ac61986e70eea486c62088cd016e112c35186b50d6e1ae460a8fdd057e0bcc5fb91c909ce301c3628c39270e4e9c3f0882f0976293464c8d9d14b62a848c887b9122a080c14e81e5087a28245e8844d17760e94a17823915fe123c133813b164528265968aeb078e105413d8ba3136624e42d2830712ad1b1634085af17ee1ae435b8fdd05e61ad460a86a311ce531c420828324ba49ec5d18af5171241cc504895d0316199c3e286c5222e123a362c43d08ba1b12504c6810b5e017c9bc85da92a30c0c4ad444b816e0fe40e38c41119a486ca238c2b18661b9c5b48aeb0eea18cc5fb8a0918721f844178a6d03aa112c5e88951180e1a046de8c15270e39ac25b8a4d2066296c1bb8c72889730cc61c882f18561f845fb88cd0dce23ac20b925d08964ef42c98c0713961314a2893250a2637c2536c1c71866282461c882f288e30ac62087e1243602dc5fb83f9119a1b9c5b48aeb0eea18cc5368bd112a2301c3408dbd0dbe1b7460a93870b2618ac73584b724f629348198a5b1fda31ce3db85130cc1254641787e1119a1b9c26291c1264a13942708a3f191e32bc54a87b70f7223dc13a86790cee2542536c41724ba4ef47814a09a436511c0e38c2b016e0bec5fb8c411866239ca638ebf180e472c60a85b5141207740ed81d5090211ec4ae806d1dc60ab46398a6d29ca45fc42694510cc631f48428a11111e1812504c1c71866511c615921b016e2fdc6208ebf180e472c60a85b5298e49744738a090dbe514433188671422062c8da806d0c0a28ce156888f18f928260e38c33288e30ac90d80b717ee310475f8c072396) (ReplayFast.packedGroup 6 0x46ec466923514a22fec5e28baf172e2df42268407019e0e2419a89bb19fe4f5a528c0f3237a46ec5288b4117962f0c5829333171e2e9c5e68b7512821834067838901fe25f44e48a1d025e03ec16485ef006201e4273929c94a303cc8de91bb269229445ce8bb51706101c9efc44d214d294607991bd2692166446691bb14a22e345cf8b711282183407f8a1d0bde139c5c94a518b3203cc8de840727be2dcc5db860d019e1bbc445895b138a283c19c8a51040612dc75d888f0e754f7e203859901e646f422690a7170a1bbc44589e127af4cfc0a892b11d75429e0678389214d4d2646691bb18022b3c5a68b11172a2eb49f88c0329262dec2038b4b0712272472c8d1913b2250454f9081199640cc2d1891503ca09dc35786b118c1100635280f308024f3c9164401a45a10045d28c17181230d435280f3246a4d0c5f38bd307f616649a49341171510063528401245a03cc9e7d08f275201249e3c21d077245bc138826d05e2091a9d4c62f07762322200c40124594e8e36f94b30cc110068be8400a6930c0c82989bb12b61bbc9e7440181e653b48dd934112362efc5eb8b7717aa2ea45c8840101fe0e2428053418c5e4b8e1e188c8a5632234448888f0cc619a49de939b10221cda942d057071a2dc2931c8e70dfa1fec39b87392736087c10b8292a46b239c8f4c6fd0ff6477e39b87392736086c1088292a3a350640fa87d29f170f0c46146a58d4a229431180f311811a963528c2d181230d45e980f30c66305c7c5934317f21dec0ff8c69061234045de4f8b8d4a30245e980f3268648b460b8c2d186a2fe4634830906062ef48478ba498d318242cc86e71f151a960798d1f0d4a542c63486a5147946f63178f62a2d70c242038389215d31a663480f31a021b9c63486a501e646f446483c122d546f6373862f22d5423e453908ea2d72464a844e1b86120e3470d4c69a45a1a9635283bf01e6347c35283ad0d4a45ac6348bc926662e9c1e18bc517962dd45e0860d098a139c7598a1d077234945288b8e98d353bc634937a864b18bc5f78b8109ce0c946464c698d4a53b48b583c311a60e140798dd118d236243e883b9237546c643e887b1002214a3e8c5990dce28144e48a4d191a1f445d5516b877e53a2352c0f3119218bc02486a512362efc680912e8d4b03cc3528d01229723243178049225d3bf617d826f04e207cc924822109220ae477e512f85f609bc13881f3048e0b8416f887b0dae123a634cb73061244da352c0f30d4a53bc464862f0c0e31a45ff8bdd1b822ecc5c08bef0b3203fc18483e9071a139c8974c699192188ca74891b18d11a9607986a4a26f1b9c5bc8b7d0b323e2e7c587d0a0ff080c8a55057870e0e245bb5021a6923ae2047c309140a27240474f15856e01b2785c3130b7a16ec83f94f51bb91f462cc86e712ae323c262877b16661f4438e882723d13b4e059818901d93afe5ea8b77019e39e26efc6e7098a292a64fc5610ab221f2497cb9d172a2e6c5cb91bd17250dc61b88c308ccb2e6c3ec8b9e81e703cc471892f0d0a2ac4a488901100611cc2b9c18b032212c433285730dbd29b64718fb5292240f2497c0f311c624bc3428ab1120229b415d84d91d5a10d440f818b0322199464dc6df0a62165226ccab10d0a238c7d58d3d194e156ca1e84d89497415c2e34991898a292a497c0f30ca3238c3428ab1120240f42aa855b287a4a120a2c3b92972238c6d386411da63c2c9328c811322051491c40f381e630d4a6d8a3c81e702dc3ce80f2886f1bbc143cf8b0e9106b664d8b4a81e702dc07994db050e03cc0d680b6850f239ca8841ad8b5e1a04a8694011bbd03ce05b94db01e622942da923523be239c26e93450ca2542c48c8c0517ea4f0c8e040f3835a536c3ba8633050e239c21b868301e506b605b94db0eea18cc0d682870c4604a2328cc2d18122fe40b491c0850f28d449741ada9b6239c0d68651050e4ef251ad3452786286ea858df1123237f45fa93172381194647381ad2a0603ce26d80f2886f536c05b87750c6610dc497891918263014a828c2889f713148494437914a16d4331865f14224ea20d6c07b016e536c27d8437245a0eb445389071d7e540c33193130b2a06b40438a34886f229c03d85b50cbe2284508870b27464ac401e40f3a9b602dc3ba86330cd603cc9a2923506e2246449743719826301461491bd17e907fe5778b6d187e30b45fc8c1702d21fb2094cda1245903cea6d80b7245a0efc1b893bd29b604a405b9235245a0bd4343865127ae03cc447870b118a18bc36980490922123c7d2818d85be091a0b4c82d187d04864168c2881e71a1c05b9235277a536c17a81ff112605a4298865523a207540ee833d024203cc060936b041a50520b4c6870d064ef43348169086e0aec0c641ffa77a0bd445088c50c5e1b4c0248491091e0aec7d2934103fe091a328d3bd1136227c2de85bb25c619449b5820d27f2505415a82bb10a21d94244922c83ff07fc0fb8a1b03fa1f4c2bf8c9f04cd0dc6a6d8371245924be5778b6d187e30b46048bf9182e20b43f644fb863a0c7c9b542879136227c2de85bb26d608d4143940e86e302dc1d688a70cd604a4a6d8775277a48d434382f5118a241c36886d300923afc07992f1091e12449eb843d08be0aec7d284fb067a24bc111837106ea)) (q (ReplayFast.packedGroup 6 0x2fa49b386c1114e0ea422e8f4ca62f36843718bad27e2077448a8b7b153e0e24a38496f91c61a14480890505760c9c7568435032225bca7285950dc6181ca9888d9262d54c65ec892118254c5e18185991c52139c98b952392422f52a72cbd7265f2484602496f91c61a14482832712020aec21a817707f21f5c1818c810ffa4d5c4b794e517b22fac60694c5088613143bd8915265e2a7aa72c599131a28144cb8a9d03c22f54a558443122925be1818bd717f62b3c5888bff2926110c48a917d153e2eb44df8e5912ce0e1c64685a30b4a25ba666c30301e61a8c19394e52692333460b859911b226344cb9522999b0c9c35194e526920c0c4698ccd27ae16644c6899703c224645fa552d8b3238a448c9316999b0c9ca7293492a561e7c4698407060654b4a978b7d181a3f6c91a8baf298a11346668e26aa5f16646e8898d1c52265c27392051f462de47ed80ff175554b602483270e1e3bf29a4cbfb18122464602934912323014a95870f123230140249528a6932ffc7ed8799246a46f49a4552b8f3e46f2a94c79f1dfb0efc77e8fd6a9cb53aca72952797b2549648d8c16a9cb1664a9285990606234c4c6899703c25392a92cf47143a548e0f08bf8aa432f748298b80a06f0bc481b551f9876101c3944ae59b5e3e6474a40bd8cce02f457255138026005ca89548b985246cca45551d8026005c00a8a68a91730a45fa84c503c22a6ca458a1caa370e4c5b9551987863b2aa89c01514ed25be1c38e69066a08144b7548b9b3a1c7433587d712014d365d58c69176532063cc8c809f171e7c7c550378f3e21d226cc5a309d638a2079c63301e61004619951309b21b9c3778c2b206e4c3437386ef187248d46154ac1809209c226cd513080213646158daf08023104986840109b230ac07992351581398e06790b123360ce2560d5130802301c5e88303182a16644698a05143a259c52e888b13c2256c4dd8a0f09b230ac6198b2d16d22bac61c882f1cc62b045c481dd0dba1b7c5fb948b0c0e164427381e121be17bc48886b1267e40cc0a880a904f209dc33089610a6e124c4984ac1880e234c18180cf21560ce447886770cf21ee414e82791581398ea898401180e305407983270cd61a1c9de90ab10360be45c48f1d10ea0774429934d05c612dc24682b70e7d1366a89840117a203cc26c8e62aa2b297c4ab44d989b2369a731c303186631044698e63180e545460a551790062402a89d51308022f9460a8c0701e6545c6158e112a31545e5e88c332a2e54664908c3caa2f0c0c46c951598d22fdaa89c4012435110622090b4aa2303442e44e5da65a3972047c8d9011d3b8e4738ee29267185449951c98ef64722853c301214d3c2e2da8f0a98f70c8463d4b338ef62ccaa39c8eb28e55376475946ca4fb166c93e521f90aa544270ac8ab1c29482e470921e9b9b0c7c9054d65883e3592553caa719ba49826c3cd871b9a34f2980c361020604049804f59906a3d623f6c7850fd93da646d8f689dc73b8c036548180ce5372a2dc8e9290150ae473945a8f8f1f1ca1550258c1240927dec6291f794d6e22c935aa86f0c54a1b4dff8c1637fa9c1c5ad27054da62d69368867b005c19e50db8b32436a7a4c8ad1e914a460cb9290a39f1f148e7524580d6491263dc29118f5427e18a909ea6bf11649af4eeb91d23baa9d2c8eb27492c0e0df8b02a5bb007496e52f58c364bd293ac8e924e949f6468927ca41f239c907400d91c600327cdc62b1f35078630481e0a08f23a482354fb85ea53eaa88c74127854f4647493d0a7b322ac9ec51fd91d647f29d7c89b275d539e40a9062a7ff0c0c9ff533f91a64cfa495c8e11255465e44791969c2b1c1c70a52f1874a4bc2a53c779116d3dfe3128f7ea4131c04904523791c248da905c8ad241535961898d64a07f239481f4c938e16324a942c46f2509511e3809446a9231a2ca73543191c652428e9c45d23a538464718e10a32723ac8c943df91d20f7a559c8e9156531261938c48a6c70e749b153ed91624fb22fbc5810bed0cfe455833e9b2f23946cb510f8a7e443a8bbc5d922ed41be37d906e87c30f84a184c6d894a31b2899c2bb226550564018fc0993720cc114933c8ca3203448044018802505432894a6926f24dc82946519f32238c3428651156224047568c670316064464d8660a3bf1bf440191deaa13226c2dd8cbca85b50b45da550597f62f5c5bd8e1b1759536e2aa881ea967229431388c6a94f10042b9c8e30d0a194455889010576136475685730869505620088e3282a1a14495541588022a44a5c88e30d0a2ac44808ead1a8e06440c586df0b2212c2640c8e31f6a20349b989010dfe320415b82b31d3e4c1c43e540f866a25444dd540192a226ec829537391c652444068a1e9dbb3b745fd440181e6347c2004a51a2de0874138826d05de091a352c2791895100635280f3080229441da91bd19c2223c4488893111a4dcc93d86830cbe4e6c9fcc5550e6d4dce1a5834d043e3b4c9b9516f842e45ba9efc55d0e6d294620080f31a02100435280f30c6646ec8de8a5117a62bbc5b68c09182e2e945de8b8b0c1a0e2407f93e11ec2429c4e48403080a3494855929da822152433e4a5194a24a749ebc91918254a765288e23239a03cc8de8ef92376101c48c8bb927be2e1a528c0f3237a) (ReplayFast.packedGroup 6 0x195445f4eeba23e48b263dc8eb0baa197c989927515ee005463d8eeb056e51da9bcd3bd24e92bde9b587090a6601ec34184db15ee2ab49bc84fcaab7305c6048bf90b321dfc1434c858f8a3212aacc73b05721cdaaa9c16b11d6554c88d41ff986a30b48d981ff1869555e8e4816b29ba2acc04051c9810e02248e45555843e0d429fcc16b11d6446c33194a32736226c9fc55538db6153ca514ce38786338a88fc8eb0d0a2ac488f8ee5084a49642ad8ca70dbe1b6488d862f03bd2b8e5718b2516c2257aaa8cadb163a2d644af554f808200f4302554d974a2ef41808ba5177a2e2caa5c3890e21545e4528113075e545c7f0554988d2512aaa3c2f1047209baaa0cc35185a1b9caa04f138e023c4a09dc13b07e955163f08b9eaa87046481455418ef6331aa9fc2f104dd3afe75f8bdcaa7b0884a45553b8446080c135551f8b6a17ec2ff8a112a3d54e640d8736a9670f0ca59544386c23d84a2145c18b820cd2a9bc999041554d63ce83b9291d54ce5eb8387172946e61d68ecaa35b19a48dc86629bd70c6c23091ac8ccb19945d04387870e37aaa97c21b0e7d54b60679122aa53086c39c551fa10a19a221dc2bb0875315e0898c5693e327c488f551785820dfaa79c03d007e0dfa73ac6fd11d639d4a158666a9cb224446154d98dce531e3bd8d6a8c9b531c326542b82ca3f1a326c6fd100a14ac32693612855531e40294d89c8b1664722543780ce087c65f4eaf9da650da326c6fd11d620142959419285639d43268eaf0cd205b4a2f54998f3a0ee48b651fd900a47f29e7c73d00be1ce29d4d0a30529253e453831b06f513262759498808f011c4a784c8a62f1e647fe52638602259a920d43124b12906453831b1481391e7238cc6a3bb00e401a8037217d447e475911f120147368e68ba4a39314cc9d24f998a660a440404ee788021ae435b8f0b076a1e6446492630d9a1b2c77382f3091e0b8c43d4ee790a611b47cc4d9588021ae435b8f0b028a1a8c6ca8ee7229728f461a4ee7828a37c47e5844d061237f446c859922963b9ca96891922a718245fa514b985a05a437391d69f9750245de4d9588021ae435b8d951e170ed44538da106264ab41bd86cd22a6512a708c2f310820a0c248927b298e3bea6cac3b50f3e452a536c62f231525be05e88d912de36bc5d291cd017a1c3c5ca8b97173a10043518fdb2a564c5c8dd8b9f0dde54ba4b7c401172a2e5c5ce8b39157602f43518633173625bc5d08fcb12321fb45c9496f97362e545cb8b9d15222e948e48b92817b02f45c78bbf12de52e46db40bd9b2a02f4536922d0f324f3a05ecd95017a2f7c48d8c352972248461840bd9b2a10043518e1123ba52e4342920b1d2a4d5c9e180bd248254c205ec8e30d0a241481e8ca72416100435c88a70746241c78580bca48316646c48915153a49046c48915153e259c184892117514776a93922d1c221004351917d27522f9c5de830921b647745c553a992362f748e48bd4a3bb1e7c9d44e1197ae53aca5c932e9b2b2e44200844311b22e5c35191dd29ca1a147088ae51b2a245454f8a4f244553965c8891b174947765ca8b9d173647745d288e30d0a24043eb8d95238a2e4aa49c921174136566ca892b1f95523e10e916f291709c413682d3048d3ff637e8ffc9f331e641da8ce110e6224c407948f103505166d78f9902894d2671e8e4d1c3525a64b480d2a46b0c24a808e3c99031f5c43a487f85e61fec4208874893b0eac96640f381e6127443f8bcb0dce1bbc5e48bcd15ca2f4c98b8e2295cb239c342951690ff1adc35c86a319022b9443f8c35080e28f48d38c0f18021a8ca9582f31706250c5da83a91fb6117474a8283091d21fe572887f064e1bbc9a492351dce522c60b816917f207842098a9f122a4f843ce8d00a917101c48c93db9d761e7445391bd26c93b9e3738ee6a46b54ac9ed8fdb0f3248d4a8f53db80920c9ca944ee7aa1630b2640cee711c61a144808c8127b6521e618947192422f7a9edc6ef28e21b9c9ed4c81990224ac74a5471900630dc4908be0a7b72f744908c289dcf3b9ca794fab923630d2773c6e70dde48b47738799246a3eaa672cce503c14c5e3cc92349f572d1c61d4f4d8dce3b9e9bd8c2c893b03cc351849d1802303c5e58599060623644ad8a3f13763b9c7a68c351b5e3e645488c25185e30c46da8bf09e9b3004607859917962364181895b1376263469c8407147a54ac5c18bf1019e250c8588335200613141c28ecb18493b9e1818c0117be0fec8298921170630c46d3c62f1b171e7c971449d81e61adc35c86a3093a2f145e18d8b1dce36bc7cc8da7179252a43eb91c517813b9e5e19227178a0c9c9a18bc109ce182488882ff2376229c1d4845d2359362e5e18ccd11c61a144808bc103c2288464c8ee7179e20b46c54ee78fae2f0c64087fd179252a48e24db792422f3a666cbbf12df246c5e9449d81e61adc35c86a30c660c0c66688e30d0a240448287d7057625bc6d78f9915223eac69e93571096536c29e855b28a63d347738b51162a2fac6098c0d1b6e53146088db5098a470451f9093093a139468a8caf122a521c9ed4ee78b32522c4c68957140a487c4cb8c9914be2a740f08bf32a3a2fbc65c8915140e09cc21e82231dcd3d369ab8bfb2a2630145ff949318061ddc98b86070c5e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d345da43e391d60f8c25893bd2266328a258c8eb07be519c33143e385e21e7c475903710fa0b7417586d1194a0fca19ec2f10f3e23ac44982eb206e3bec19e835782ca01b421d8356867b224447591670cc50bae043808b11d60b748c283f707de09ac0b293b2811b00ac3cf934122fa07fc17583151d4e0ee444888c90c0e0cf423594dd1bba086410793bd28e628b453c8a7714d228dc04686e70b32531a19ec8eb011205ac33193bd0da20bdc8d842eb80561e7c9a0804922fa448447582eb08d60cf42c883e30d0e4ef417b8f1d055e0ae421d826b19b60fba175c02b0f3e23ac044816b05d606c425888530cb61c5436f887310f60ad49de47158b261b44a51465b82d61e7c89088eb2aa6230434393bd11260bdc43a82af08760fd2258c02b05d606c421e816b0f3e4d048be81ff224223ac258880112ba4ef499294810dba516c2cb88910b120fe446183850c9912c601582eb087a05ac044879f268245f40ff912111d6196c4488893264a0bdc14491b107ea16241fc83db083e53a4a768dd10b3212c4853891b16ed196e8e4802b0f3e4d048be81ff224223ac46088c3070a196c17b8259049e4ef499285d522362c0c44d889f1f32080232dd1c909ae530421e816b11d621d443e85890da2198c58187c70b2e227c1fa83f90c9b0f6c20f94e929da181c19284fd860212c65b88b93173a2e6c07f84e7098a1dec8024325919a53bc30383250fa244da20fcc1718122e948538b8a87b711f45de42eb82d602243cf934122fa448447594dd2aae047c42981c1039e429446086d30dae50f4a51855510e50b5616a887a83ff07fc35c86b7028a00ac3cc912111d64d040249535067a0bc467783db0d0e059417583f90276224c19188c101de1b340cd42eb805644840a281ff0f324d0402495350d721adc19e82eb0d464d04890841f29d211f4a76891b16ee250c5c8447d92362ea220fcbe7177a111472e42eb8ff61bf4a3241ff828a00ac0ff82eb011611ac2c8879926820f8c34393bd10360bdc78e43e391d61b7ca5a81df0cc6064476742eb805607fc0a2912105d50f7e2ea828b050251cc041408da2e2107c2c9808c85d70bac3cc88eb26820124a9a833d05e233bc1ed868702ca12c21edc2f10f32206c036903704364614135433da34a46ac950951321e228ec3a18fe285d74c5c3fd939b29aa370c26985930db218bc9d141ff8f320224043816b256223040ff93f910a61a1c368881b10e507fe98b91c92aae4e6c6e19308828b229c8dc402b916200ac0798401017a1adc35c814b1e1607fc6ca8145179e099648c8bd283ff22c407980bd0296196c0249534829725bc5c7402b80561adc35c814b03fe1b243418685277a0cf41758c7083ff00ac35b86b902960f6c27e86a311d618cc77283e3067a37f47e5845926be07fc4668df10b320994aae9127143a36746928d19202642c418080cf12860e2425b8a05066e0fe438a936d051e2ab41ef9193145909968de83c103ba18bc8c58265091d0f8e0a58ee500561adc35c83db0d4623ac1f1865b120e4d7c22c847d0c9a0efca0349078d721adc351935500260054950951d234e43c451d801f242629aa32dc79d237919361fc891927b62e8227dc3c103ba29b21f1c14b00563aec326925d0dfa23ac44888931cea4e6c32d8c8507e90f6e6d0845707521b34247894f05a6512a0a5c14b0d0a48b2106c6fd05123f1c3e9414ba45a00ac35184fb1096241c10686b709fa23ac4828901084a108492c87d70aaa34bc58f80f1146a18bc63d888f11223ce433383db07c60f0c464814b04ca095ca3c803a946b4f0c9b3936d143654c48e29486920f48b401586b90d6e23ac4828901120e49642aa8d2f1646194a50dd52317e9194e18d88a7075a2904160837c89f727c4916420da45a23ac9208904805718cc88f802b143637f49a281ff041a19ac329420da23e286c0158eeb11d6175451a88910cc6197c0b581651d5e3b4c45388930c6637f40ff83bf041a1054894420d80923f2c6fe884b265a23ac27d87751af24974036935b05ea5104138820d26d535e603585252a7a0cf422c8d789d5f077431786dc946b3bac50d8c7b0c66447c6fe81ff00564cb447583bf11861dd47988fcb09f60c54768841504320d341078eae89f737c42cc8e95268a28d46128b9d17e20c0427d4f3191d63cc44f3915d0cc531ee31790d494373bac50d8c7b277a0efc3ce82f5043646f45604c7b9122223c47586630cbe05949cd8af711724e2257bd5590e6e15540364a1b9d763baa23ecbbd174a0c049968c35187e30ec9b886ef2ab500ae775911f11d650ac23e802b111e2244449866302d631ea23ec6331bfa07fc475866b0d064ef492e904708fa286c44d870b15ed286e9e487d70ca724641b8447da77a411c47583df0ca62bda015c633223e50ac6fe81ff1dd6175403d936b06421c2ca3b8fcb143610f422d8459067a14c4a2f866119761f5c1ed88270af21b7c0ee847d1da655741a68df100562e4c5cd91c51739286e2ea807b26d60a4438583210c6637f40ff94d1103a1f5c4138a1b1479389e1808e26aabb24645c3547788ae0ea45b7542b9dd61bf4326947700f6134ca1585310b2a1b7c36c8ebb03b622e4aac806ca85701ec2ea86fd28be50ac33054778c9a1bf44758687277a3f1c14493c927a2) (ReplayFast.packedGroup 6 0x202764c6fb099e3c4c450832318c93b1661c8c2b0fc23102750c23b0ed939de2558b1a9ceb13dc3b44e2d8e0a2282708c31d264138269c392269bd72f1493b8ba69aeb16bc6ba4d9581b6177a6bad3f70bb91cb680b872d0fa934be31690d4883b0ee420e4ca3801a5242642c5af0d1643ac482800d20fa17825a3c84921f92c8e27b8a3494eb08f41d691a91d5128de4b784ab146928265e28bc326662e9c8938b7481e703cc5eb45d590921f5220fc041007e020c632876d0e06213a145cbcf1e662ee20a5c5d517350236475840102960a2c38287070e0602340b581bf14190b5611e876c811b0234200814b11461adc20f408d880228dc4518ecd0802228c0a58a370f26154c35b82d51412004c04682d11b75282651b84010516282438387051d4229d251bc2d702961adc200828b113a23ac51b816d002604ec91688eb0d0a496455ecca71a5d28de3838705157928360438081064629024f8cd67002919663678c7085530aa414a428b880232dc14542d7996e1002145c14b0802228c145879306d60b5c6b386b900290f865f3844517790b5e200814b05161ae4451879306d6329416b8c6500260f8c04642d791461e4c1b58017108a0b5c2a9887a86d716042c287688517052c475840111460dac9168c8507c2007419093211d8a19641458087037e2acc42784f7146d0f8620088a3245a3214651922d02961ae44f88401114632149338a0d11d61a14558925907c2149c333428b9146005414583f705c613dc78c4a41a7520fda16bc2d705a61daa2a9c6cb11810f8e16c82dd0ed50dae0a58401114616042c28e0882971004451814b1aea3b3445187931186447c38187070e0a226c1b58553010602049c28a7086d723ac044808b010a51b4235836b06da29020a5c8eb0802228c0a58d750f26210c2c8896f10f621cc15a93bd0dbe1b64330862f07c652d2534cc0d17662d2c5c047c794d2301232dc4c517d642ac5bc45d597fe2ab4a90414b91d610044518d750f2636540a58019003a359c00a816b235a16d43e3414b880235d46ca87931146336c2a98c65168e0c94341814b24ba0be42ea801708b6368c764414b8802228c6ba87931b2a336c2a98c65064a2d1c2ea93a50956052a2eac79311460bb46ee8dba829710044518d750f26336c6ca855318ca0c942ea911f11d62c8c99686330ed21dbc4228223274a3784aac88a105fe0c6c4618da7070a052ca93891b17ae2f745f08ba90dd2196a6eec6d1118136563c988eb114620f47c38d7926f20c942da84f69af30a2440087cc9aeb100465b8eea8bab4b24794414b977a2f9c222814a8aa723ac0b685530ba926f614283f48aa7154c4de4cdb8b7616f46324ca5946a0b04656876a994716ec4f88a0c990b16f4191926698cb00fc020876e968f23ac32f866302d628d4255804096470c546594b1f802e0054aa74b03811602242dd94410cbd2ab65cd8301176529e63b7876905c2213a536d2c5234529a64158c02946f23ac4518fcf234607ec8a0463b875a18ea51ac76f230a1da23e3c797114613dc02287c68fa31bec27b87d1197925be2bf857b0ed1241e3b585830edd1f46a7a876e8f8f13dc01f876e8e2b4a14a8d465389ce2b62326d25d0915107e205841e89fb52ac5f8441fa052194a205c3ad1bd5100601588a50d6a188c20088eb08163ea46d0951e881700ac35a8401223e48b445286231ced1026aae8b8a811b23ac04642d5a1da0b5423543578dde1ee20a5cc1718122bbc5b68be7177a2e945c5814b1696183420584091392349494e8d5c85d72ea44908bb882972f9c222841e81e72f645d48b77017b1664893408d864635d2015c8b1005602340798401017a052c35186b70d720ed47738d95178a2f2c5e18bc1244e2f24304877b0dce3844a549050811b00ac475808d06ae0c5420a83b5069a13f422b952b00921e7c17544fd882a319424581dd1da512c62c886b710f60be423f93bd0dbd10ee777881a87c70be49de86df0cbe1214a724357805602341ab83df8f3e3bf49a0804886af3f6c3cc91bd00920bae1df912f1fad0b969bd87e1168d07fe2cc8286811b00ac890879f2682012404686b70d724e2c17881ff0772232413786cb05c221ea0ffc02b224245f43cf9341011a1adc35c938b05e201240ff88eb05ca10f487692fd05b640dc43d8efb04d6162436582b9118201b4449816507ea0fe4a7583db083e53b46e8859909fa233448d8bdf17aa31a45ee42e585e21ae435b879f22420b9446086cb10f621f48c282eb04d60c8419ec2b904410b96178879f11d6224c17590371df60d5c44990a507ee0a3c860408d80561e7c9a0804922fa023404382f105ca0ee4137827125fa08cc10c94dd01060c969de947285cb00ac04682f1010e1e7c9a0804922fa07fc89082e5087a43b497e903710f63bec135826f0b120ae41c293bd00da208c0b2927528b6165c44883f90c9a2302172c02b011a0bc4043808b0f3e4d04024917d03fe448419e88c111860e141f18165296a0c944ae843b05ca46148ad826b05724ef2172c8eb10f61b441ef83ef05ca0bfc11194eb265a12c49968e952a4e196e2cc8a05139238b41b180ff16ed0c96178808701161e7c9a08049206e21048c282eb265a09ac17f82031d2a549ca7584b10b32256c4dd954d285e111419244b1975e)) (q (ReplayFast.packedGroup 6 0x229c45292a10c2228ec27d9581245955eea8e8d332afa181c00b8015002655fc95086112af5560634a94690bb6050c97992baaaff16b4703557d802a005c0098a772afa4a84304951caafb54743038d33114a231430b957b878628eaa34c6950bb934ce7ee8015002e004c02090292a3a51a430a861b14ee28ec91e8d32961f2c3c454876ea50746f47f683b5119148de0338289246d48f64468013002e00540208f3d123a247c48b936f234a29c4abd9121154e258c5488d8714ee28a479a8fe314d62d5c516859b06061ba45028a7d247a209c41791a7115222ac3b692a121e21dd43059282a47b223448e936f002a005c009891714e22a9c48f91a52af62a445ab8a770b363f8c8908a2906063cd44b18a6b1b0e28b43748a0514fa259c54f957d14e622b445592a1234e182c35394a7122a10f491e557da98e5472abdc017002a004c48e891726de356453855798b461bd4502557781ea17faabac5570aba1b7a1f9c62b1fa90fb61f9889907d955ce6a380e91c1555c6189916c807b044408689f1007955be45485f9037a28d2ab6c0cd0b914ade3cb8313253e4adc53a520991120e5c19a4dcd867e13cc11e879111521bec483929d1b9a319418e8a892412550a7d8c0f31f62339a0efc6d90dc2064c0ef556ba4a61772418c51b10621eda846c30118d6256c743835f0b52169c846527da2660664384873d0e721574252805f00da1a8415688e10fa5001e4688007014a49f4833856b0a4155a62ed8901120a157c69e5567a90a54327b1c7991ec555963148964a49f09dc1e743fd87fe0ff273ace771d9e25bc73a4ecf8e0e3b3c8528085249d558e44d85bb0b7a319411b8f5eaac31a9c800544b8dd22edaa01c599011d3b0e761944b17f536266c494029e4f3c9c5de555f9e664c9c1b2555d9832308c3f08c1caab743d42e5955797f213146164df7898a37daaa9cbb1088a2f6a761d44b1d8554ce3c988a31a6954ae48d8bda99d31a9c2d08ce89f1f246c7c7552397ce19bc5eb55219b123cca909c8a32612210c909551f8d7a188c2ff4d238f3e348aa8dccc11b320224918551391ca1a5478554ed8b5a18042fd81bd29d949c6938923093cb27945f18ba1070e2ee2a7acb9317aa2eac2228386a817235446b8c1c937b0c844de5075a81601b2660c61f0b5a229483a8cc0a4e302240de8d9924e153b6918811b0bba006c34e84d4a3f716b445285df01d602c400d8cc123f618026cac62d0b663652a72c90510163372a6ec21f00d9535612c88c2a9a313842728c60a98f0e2c18094c18f0e444aa5ac8e5120624042118cdca9571bdc50254a39efa2582934d13324d1524645187971185521e38194818f2e29d2a3cccd317e94dde9bb85ca8baf134c27b85d7205d51de255853792de14daa39c6fb130e0cfc22f8caca8db227444f84b4a8cf0974248546581b22ae2a2fc919183d31de61e8c3318ee30e2a2dd4fb00d9512e2cd85991815510611d82ef04dd4b6693d92d900d950f60dd846ca857226444a8ea9047a46a2a03c20323a21b9439053f99202156c37153f78af2161437053db911e224ca4c53c98856240a9d9c90312024ea634c903c9b5b228c6d653a58bfe044458f5173862a0d348b980e9244f0ae4036485790ae172a7f9c8a30df61e3c483922683fb07f444c8893113e2274483876b10921efc7f98014a747065423944658d0a11929c5cbd90c162f5a900d201180d4d365d48bdd16ee0c249a65389871a2e22585c801161621d29b7c01726dd47e68148f3d23f14e1e3c8909ca6f32dd47138b8e94d7005c009801514d54db60ee8b86a5c31bec970536b92ce29743db535f8eea1db28dbc9bf1cd146b625584f682df004c8d691b7002605bc29b534d97b22f8464686e9216d4cce4cb85eea6131bec3c68768a5fb54cc5d64b1f80262c7a966cbb907162e8293bc9551c0624c493b810105914b1663a89311c06262413a840302ba0f52958c21719b50aae061941a852b0aac14a4f419e820572823c313208d4a7611e92d6a08f043c823513f807200d489f8b14a4ef01e463a810100613b9e3c18c3d18521e1c5fa47838f063b9c5fb520197ee13146154eeb8df648023c1c7831dd549d65ea8db517b9499e65f9243843601b21fec3fd12a5490646e86e91c51489e37d8f22a4271e3c37d8a34a3f3346c7f14105806a04128e4c385259946e6244848f24ba49ec15d81910871468e5df89511721464e8028bf123171e1c61251678dd225428a0c3f91cd13c4e4828f13120144de3be8bf10f1230c247fcbfb180a2fa447f8c00a25f0be443a4d118ef209ac1388223070a1d4468894a6a24f12340a184888a4f149c33443e987d22e6a88fd1332485446e6168d7f1869358660b8b8b174a2ef41cb8d60a1fb31246238ba2a1db505c8fc8b708af7086c13445278af612ac8d6416f80d2149c040816ea1d730fc5d08407179d29a661d86e918590fa65d983e914d14296382870701050b4616881f489b31bc426c50518fae1f3a823c3a106f91df63be878117e93c3e17a8f0ea07f0bdc10c8270a06f012413550138e02085439c50058ef21e045f74fcf88e601b448482b70e713e6607383529e630bdc13882b910ed3c661db916c9a1334242884f139d6a413a785d03f12093bf684286049dd71e245f74ee78f0a30aa767c7050e0e) (ReplayFast.packedGroup 6 0x238448087370a2f157450f43cb97722ecc3bb8bb483930eb45db409591be278485a8157079e36e410382051f3e1b9c4ab8c99128e274404a905f06c226cc4d789ab132a340c4db81c9045611d4174885b0795025601a86e7128e27846dc8207040a0cd4064832728523e7c46f90b5079e255c0ab905f136625e44ca8939020e072427584bf08ea128404a851712b129164b18a6b07f2238400a8e9b14e6270c69c89bb18d6270464780cf148a228c5368bc117aa2eac5388e1b1b7e2302536c5bf11c2131473c861714de19ac2e587750f0a24ac6a6933a948b16fc74d8401148a29b2539d0531c4e2ea2522c617098a033c4708e790cd6172c49589010b361f5c5d88c1f1836389c6908a4494db29b45e04a718b7e1dd45378797080229b2537c4c51cf2185c33585cb1202221472f4a6d97da2fc42cd88df261d29ae47089050d36392a51dc90101ca413a259d493172105d6470892b0ffa1a6434d8cdd0d0a240c15982ad0966210441f801302ea1a1434a85971d86229431186bd2a3e28ec0d786e082eb2384553801502ea0eb48dd417591c21ff449586990d361a144818cdd05660ab4259883f1082004c41e82b70d2a2a9c1c2801512c629ac44788a7114a22ec3e98d89070221f4a0a8f350a6a1b1c36a8a05003627240ba81c101ea53d4a2192fd17662ed46348bae94d723843fe892b0d321a6c342890319ba0acc15684b3107e210441e8a3b0f3e46c251dc8671bb912ce3e78c7d10f212cc2c88534945b157c2ed4a29811611aa513c4c516f124de0748c668ea7108447289050ea624dc345c68b01191d4e21088e5120624142b0831500321d4c725806d213e02cc92249378842239448189050ac20c5456882af00da1d4e0cb8ac489f73d7c256876e85571c2c14687cc852f2fbc3ec8bf282df1fec75e404191b629ba01dc7910df61dba00ace092969004e00991a502de247c7ee40138ea64a84a8e816f1fba01048d3878109f6005c00a801300760a5c3128a3b144e0aac53e88b725ea0e448fc8a728557005c01d87532542004c00a8a272a9e227c2cb82970c3a29dc3128a3b2a3a05bc7ee8041234e1e0449b936f05f613ec6ce8d251a32391c3cd8a2d0dce1314663802d0b96080c1558fe2944f05bc91e8fdc807705bc7ee923d0ea64a84a8e816f1fba01048d38781126e4dbc17d84fb002e0054009803b1e7a289c90b879b04de0e1445b8a7d1a32391c53b861d2afd289e3a992a10d6a2d5c02091a7126e4dbca8e816f1fba13ec00b80150026289c312861d0d9a28ec53b84c50b3600b47f191f91b5639246794a278082469c3a992a12a3a05bc7ee84fb002e0054009803b20523644703957f1476165c53b84c5005a3f8c55c901c805b4bd4067802c808324dc9b782fb0ea64a8400a80170026010401d90291e7a1e5497688a9161e29b413583b111361bec1108b1f05721b2c43e493782de24747ee4753802a005c00990d70ea624dc51340618f2a01823a9c16f1fba13ec00a80170026010401d8f3d0b421a9c91e891d122e4dbc538879505f64bb47c391210ede37641de8a6b14521b9487887531475435ea8e816f1fba469c49b8b570b421a9c8b08a6b12c6407648b91aa9c8f005c00a801300763cf4137826b070a0ec41d283bd04063f8c8788a3b06021c4249bc16f1fba005c00a8013123a245c9b78a9114e105be27d8017002a004c0b7801f126e4a8420f91a71242246441691a514e2258c53586ef2a3a1dfc3a48a53132e027451384650801382663f94e49b17265c2f6441f802a005c00988a302de1e5c20f40c58f3a200ca5a91de815f0c0c2d0815901f2031484080af138524de31188a5126e360c8d24937802e004c00a90d702df54740098015002e05bc70492a1126e362c51d4e09914a55226c5c16f2af64694a7990f109f6005c00a8013270a29c41b48b570b421a9c9a49121145124de0b7862d1b1505be3cf8017002a004c8a08a2d14ee13140b78b57126e469c373877b29e613ec01d8e091fc63a9c1dc88a529164a841018e47013938260b78b5711ae005c00a8013228228b453b84c5126e469ca7990f1060231a468f92a0926f166ca7990f109f6005400b801300823cf4451876f1d4e1b9446b8fe311860c041e1895b1476283c80e416f802a005c0098a772af64694a7990f100823cf4200808d11461db47c3876f145238249ab8ea7104e225444d83091fc6230c0b783fb07861a8c51d89371229450600a8017002653cc020803b24261e648a093c71fc5450600a801700260104909840116ae1e6453b957b064e4504335866f14e2203488e890b12023ab444a84d30e6d450600a8017002629dc020921308022d5c2cd94f321e2469c3cc957b234a13ec9c28a71101a55f48a088cb11b624045358dc3262d4506180888b1496271425b87370e7e22541019141120555f640680170dca1bbc39b8a6b1b8624aa9c2d3852af73cf400b8015002600ec6a7c79f1a9d53ce4538ecd29e5552630f957ea9e70eb4a794d338d2a24aa27dd549147613ec9b78da71a6555260098015002e181c699957d2a924a84308951caa932294abf54f3802e005400988a729e60c6caa444fbaaf654746998607002e0054009803b118a229c45292a10c2228ec27d8921234955eea8e88551a6655f43038017002a004c01d957b1122))) (q (q (ReplayFast.packedGroup 6 0x16c4a0d820f18c91cb61d89239206a21a4412883d219507360c383b124721c0c470880318ce01744048eab1b1e0d4c89492ff22e6227c18c834103ea1784251872d0ede211c1249185039a066c0db8486830f0ec491c8773030e1d6c633805d10123aac9b18353033645cc12e8487036e11b23adc7730f221e541d892390e061fbc4128afb0abe211c3de875b0bc2004c589889f0b62506c10780808ee71e443ca83b124721c0c045884904761dcc3f788250abe178444885b10b5a3c8a3b9d2390e0601744048eab1b1e44a444f8773209617820c3c1d50762004c4238afb11c2319c02e8aed1b1e061c97f8e7306320d042978ea495f71e443ca83b124721c0c3f788252196157ca0d85e1041e22442d985b115f53f8e034903d222d3f86a1183ce9fbb1ffc2c988729f3b497422d848c9e7b22ac11e879514113c662158a6a9cdf18bc6674e5f980e19bc6104e49908a210c0094e478c621b7270dc6a7184538267f2948d18bd33e630e85fa99d71ee4229827a98930b3441a8960969734f42454a098e0641ea24fc8d113b628ac54983d1079e190c47b81ef093e150c1508f4a812b1ca474d8095189233ac0bac921170d025682b8f351d86362474d8967111628144ed8a9f138a274450e89151f3a33e453894431412248416683fb07a236e453993650342081c5bf8b7d166a02545c28f6921f619b470140959d3627141fd8a7313a21e8c0ba80951c262d2a675c6e90dce31245c18b850f26333c3fe892b107a1b444394c49a1b629147d647299e6a3b0c74d8bb3175a2ea45b98ba712360e4c06783fb177a0cd452289bb205a1ca25a5cbcb17be2ed470d8b82961f17aca7f8dd117d12b4609f8048895312a400e806b0abe0a4a459c88d112e46ba1e2c3a11fc10d1e4598ba9111a2254465834717220c049df90e7224223844718bbf1b122f845ed8ad117ba1ba41e28bd90b421a9c50289c9153a548448a8223104e20bc5ef877309ba50943078bd4878b439c4708be115a22f7437488e317b64efc1e2834717222ea418088b311962c3c68c8a050b362f5c34a8e0b0186039419a8d4721c52c3e1e2862521ce23845f093bf224236245df88b31752223444b88951196272454e8f6101ea17fc35186bd0d762454009882f20622f7a568d0e711c22f849df91211b122efc1e2834717222ea418088b3111a225c5878bd90c4a2d2c4e48ad119d63d825a5c80d11c62f6c4708be11a322d2c5ef80410b362f5c34a8e0b1dd2242a5a5cd191a4a20344718bdb112a1e347c98bd50e6e080c25b8333066e0fe4061890b1c1619ac5eb859b0c2a171a587c80d11c62f6c4708be117520c044658b4516122b1c2d086a715a234644f78f73008228145ef86f71f26080c19983f90806242c33586430c8a14647a54ad19752223446589c9153a548448a8223104e20bc7758bde81d7225c27c8d99003603aa1e2cb77078a186c5ea43c5a1ce238c5ed88e117c22ddc5d4834717220c0445988cb168a2b1c5ea83c517be2c3c5688bdc878b01245ea8b77175222cc87393bf22422efc1a38b91060236244718bdb16962f647048f6101ee03d4a90822311c22f8445883c5168a2c2456387411c8e22dc53e8a7b1a4a34647b98d151ae631240f1892d1272268c4cf8e4917ae29cc067859b10ae100c1054e498602223444b88cb0c3a17fc3518915059a08b2624cc491721391e890888d112e22543ba87870ed61dbc4838bdd108a13cc009826d101a1cdc35e821b0bfe33742eb8ead121538265bb8b911392274468c8a87116e2f5497a878717be2f744068f9304063126a1783370186382a5a5c61301fe22d45a54ab981fe323445ace4d22910d1e45a8b7711662ea444a88cb17aa186c9df90e7297244844708bdb177e2f841848ab916ae2f743748787116e29f4502859b0b422f5c5ec86952ae6382c1a3890a96af203402948b5a77e439c45a94b917b522d644b93bf21ce381c5eb859b112e381c5eb8ba922422efc18488e117c222cc4658b5712b629ec45a8bd4963f0d2448548b59132225430a88b70eea22d2459cba9116249bc6238c49277e439ca5c912117b62efc6c48bd5061222ca45ac7871e322f72459c8e117c22d5c4728bbf070a226444b8895168a2b1c9df88b3116a381c5eb8d5b163d381e0738ddd8c5651a26adc8991196166c6618d6b098a255c4b387e30fca0fe45258c8f13b60f3c3388cc703ca5082690c99722912d5e44c88950dde1ba45ef8bdd0f223c6258fcbdd0f363c62587c8b1161e2f84470921a961f2c3c48b8be6961f1bbc3c08ba9112a232c5a28ac711ca362448e8be3101a014c5c892f5150629ec64c949721192ae60248bd511ca2efc5d4830924de2ddc4718bdb11c22f844658b45158e4efc55c8bdf15a22f743cd948e95a31e04377861b294e29f45418a7b140a3dcc64c8c6b0b5236c471280fb28dd2ae69df8b7717aa186c02488e5177e2ea4184926f11c62f6c4708be1111a226444a88cb0f2a45b481f8bdd19ba1ba43c388b714fa29ec5028c6b0b361684a908bd717b2088c705861d0ed609bc074886b212d29de454929d1b9a08f419f8cad03760dfc27992d294e300d401b8b5f160129be1de8d5a94db26b4496815904f926de2d082869367166c3538e6e932b2394a5a84730d36109448249798d4e517242dc6fd1006) (ReplayFast.packedGroup 6 0x33462dc85b70101318e0df8012976b03940cc85dc88d3022404584688ecf318c301425d8f2e1e7c3ce83b904ba1d9c59dd20b275229aa3b3c5e50c521004761862f0c0e1d9c6148bef184a2e046138bb309ce440c07f91388ecf3a5431484010c5e1dd43a986070ece3a544768b3b19a22ec45da93c313652cee2f28b3b26cd33469ab8e950bca3b0c4768cd30856334456b8b55183e306c90f87ec99a336249ab8e950bca3b0c9e18b3b1f6226cca2c808f17051d9e2f28ec317da40a45d5425d8c5218bc45c83b90c0e0d541898cd1233209343b3825c99a31e5c2f2879d0c520c4c1aa84011d8622e43cf87750ea60ee430388ed1ae20dfc21e824d26460d3c81e80c30d32482c9ab93c31676245454f8a130826293c90291e31f66097259dc6a727862b5c5aa8bfd183e40b45f647678bca1e5c2008ec30f3e1e743a983b911da4dfc59d8cd1043210f407a8cdd24164d5c3b386a727862b5c5aa8bfd183e40b660d87ed18311d9e2f693c319cd09763cf85e5175618bc50d8313077210ac9b1834b04ba0934244876719a140a65bc87531782237c3539234a03b2fd448c8bf89fc70fd41f781b708d53e8e45290d89ee318a457d85dd1faa3d5606f80809e470c04aa54ef58c1a416c7d14e978b36185c87a85c700fa0334063912a9a8b16ec6a241c791d20a440e34e738de23dc2718c47b2545356e9738c409a532e1c3098c1298f31af489a4c738e0a13cc632d3d50d763192627c4d5189e0202632d3032ade4f52589d3ed182a2e243088bf695f748bc9494a7f8e721cdc10f84d100d928d607489378d2e1772405ccdd0dc520261b58a348ee7227c82e425ba58e2e24603861717ed08be87a866f045d04d6449834a81c7116c1f740dd88b6004a041c3b1085603743b981351012319c40581d71fc6038c93f835325fe0c5418c80810922122c177825d04b643dc041477388560ec417d8d471b56064c639452fa59229fc1a082c0826b0ec406e8773085614bc189823d253e4a9c9b19433026a519c8d4486980da0bd4a71452f81ba10ac1d8852f0f223ad44348899062a19042b092d900da0bd42488489028207443b282c129f521a629783b101ba10ac1a5825d29c51dce44e87050e0e51946c7452f81ba0ec43b982b9043a207c93285610a5e2254320477388560ec41a9834b01c62264320856100da0bd41388141092114be21583b105720874434881f0ac23b9206ec42b007e0ec43eb87730632363c1a580dd01620ae410e8c671a8e01b495f92650ac2190477288950a5e21a6434893709120bbc1248ab18ed6241c427493783621d9465248698922122c12491650ed51dce21583b10ee648e45748cdd0c811dce215803f01da4a5c0c791090ee636ac3c88eb48ee710ac1d891090c82225444c8ae922da03b475a8e311b5514be47181cd043a080c21583b10eea0974244843d0ee614bc3f7c91d185114be963852f14fa367438f86e9123a30da3b9c32716d22bac6158b89177630e46108c0717a22fdc30b86e90612356a3b3c0b122a11d6e2de85bb010113c61c88b86868306fc74b40838e06004c51b90cc807f0ec401f80850abe15542ad85610682020c409842b0696430c10780810e0a16c425a85db009213c496481870eb65104009876183aa47b4245475b8c0e13741d8842b0696430c3ba879704ba1d844508ab11196122421e875b182a1d8e48e8c128eb71d6c610875d923a307a3adc5a10d4e17ac2098997153e2a1448a852f1eaa1cb64158c3c8a5f24745dc8ef5170d020e01f80850abe15841a08d290762020c11b820f0e0e08041a1870d0f82483498643438f2a0bec134434181c216cc2f04083810600fc1d880810b621dcc073834900920734986879521e50736451879719c1061e45592ad254d020e01f83b1069a0d2c070820f0102061c3ca8797261902060408082830f061c4518ce0830f00fc2d880850abe0ec486185550e0a12d4024944109e2004ca6f930c810b0ec4796927b20e900fe1d8889d11260c5c18c803f18ca07340428187099e157c86092d901ce0d0c3b34187810a00fc0e6889f076234a438682fb030e15842f080e706862b020c3c085007e0734694870d21820ec496c806d01ce012481f4085807e07344498319062e22746328899076235640428d291d6a0d0440f92d90572039c0c343418ac20d020c3c72d103d02161d884cf0abe3ad440f92d90572039c3b3403f91320ec43ca8791007e157c04281871d6a4b6407391770c81061e49b8186810b1e442af84d50f2a1c34862809b030e1d7c073804929f500fe3c8879506320c5c44c8893113e227401f806b0aaa15842f080e7068601241a0870d0a5e51b49db8083810a020c009452f8f221e5438683b10ec61d7413382ef21950d0644c8640807f1e443ca831906260c5418b83b124f600fc3868eb5103e0d0496c82f501ce0124a7d876328da14bc23285388a5f1d94244403fa4f60c6418b83b1030e03a40738c6700da012417a94fb04761d8c01f946d0a5e004c24881b1237107360c38343062e224c0748c6701ce038438183b118ca1d9c0e6875a8ecf157c3adc06d0e5b012463c41cd91261c0c5a3889f00d6155486584b50ece012413641878e06061c3ad877311262d1c0e6923f0e591dce1d8834d10d244cc3b7c55f0bc11d6e448889f0b66)) (q (ReplayFast.packedGroup 6 0x97c1008eb7051a09fc66e8f128237347c7288d530c4616e42db879f03be17f498c811a9ca3188c728512b913e226ca4041df89f215d404481dea2132dfc5bc909517013a3666888a50f2e3a3402250bd974244245cd5057a5821b727fbc70125b53ef6942905717213e2e0dd85fc9e1b22943ce8d4c9d3f146c92b4dcb812a18a47de88c4812b1e7c04a4dbd86062632654c4e7217a37d2369c6d321e1320e34c8d3c9893342c24849e9887e3cca45ecc1b0b363002394cc190b362ffa38ac5fb0c0253b40de92310bbd0b9e430887884973a548958a048153372c34a8dbd28d10256054888d118218a4054888d1f1602a444688c10c460b9c05488e31d862234460860711860e1447088e51196092c786917d2376362489c9153012a1c545fd8bc51f5a033c1fd895b19051c5676187150d4e1cac3944715983a2ec438a8bc6812b23944718b7b17022df45bf86a701291c567fb80ff1392273c50289970dd2452460c42e78152223475342598112021c429414b8e0a28da054d34104b21ff48a8911d05ce4d5c930917d2376092c40a89051d0622f44518e95114a00ac761888b13a227146a3842f03220fe40bb814b22ca541405486071ba21b745cb8bd90d460252054cec3237602a489c871514e62dda45ec8a3112217742f088bd0c5a0124758801d2a790306060808085cf0b9c4609151223a09643fe86230c523b0c2b986b908021adc2a983e99c9232a400942e784b2351c8a88905085e44748be8d890ffa4d5c460860711860e147c59261237606441fc81770496188c31480a9137631ac4ad914128960fa2054d3571b12454c8dd87d72852052c8b2918912ce222c4c6895713b627444cb8c8f079e541489f91730406079414e80a9171a29cc5b940a992ce276c1e783d1111627444f487d71e660d849f98223034202a474f82e710de11d436f80930d4643448eb90931892340c9435141a37631ac4ad914107d146267e6814b0dd22f845c29053180545ce3918db91f1145965d393791785454e9a68bbe9f9b3f345cd515184b2205412587fd1b89450637493f2a25749b45e688df1839287e4518b9d0602400a3e1c44d27190966480869904b2229c4518a1f1202240c0cc806d055a0adc15988751e3a1a143e18e9ea22f303c3538c1aa0db41b460c4e9f9b4e40da3e1d117048e214c00e87c284b32404481819904b1287e48089030332223c12cc8c10d3201b415986d110f9092e3cc880d0496287c4478895118624044818199056601b42ae82591d3d287e40687990e6e287c28bc5171201287e1258799101a1ce444694d4849720343cc885b10fa21d4413824b010e211417182e122564dcc39b87391baa12dc1018a1f1196226444688e516ae230c46083850c0e3534314862f0da23b0c983890b00360fe469e811d070636248dd9139066626ec4e18d1519fe256c69c93310b8e172c48a80cf16ee2dfc5ba8635216944e65b88b9117322e3c5cb8b8d226b1a9c9a4512b901a1e6443e888f112a23043688900849720343cc8f1d10ea216c12586fb10a5092e40687991e3a21d443e885b1baa287c4468b571182214c31486d10495445e17082d310e944265c98db5172943de979904a87cb11341f250f38ac20ae44ae881b104543c666e842d23dd11e64858479273d439e17992eea1c3256c51f8a0f0663331c19885ca83db1bcc50281ed0ea9289e5138b7aa1b31a5448550d78e0646226e1c7390e7e225437f8dc31211381606c8e04876f0edca4d50cd87ae40b432450cb8856242a862c8a31a7d423637d83b9043a4e1c13882b5043a438283dc4f325c1417660987750f1e454c86745598f3a34d2125c55920ba1e6444688c3101a225439b873911ca242c75684d30946092c01d505d8f323c322acc799101a2404481905d1a7a1564877505d901a240c890880d120206643cc8ead086a287c15b86ff1b863a7a73dc6fb1cf5416e18b8319010120664818905103233727b2c6fd0ff63d92805c8e10dfa200c6768901033201b415b927d2015413e3cb94b2a05b26d44ef4323864602024ebc4f7251a275a798d3331319042e11e87951d52180c0dd91a925564a3c383876d022e042c94680491e6208841364fb387564b2a514c01d0e0e3d7a466cc6d0afe1f32168c87310ea164463682d10f9d218641f884100251f060d881af07051ef60448a28897b24b425e895287031fec3fe87d70f7a21043e0883f107a21844328863002606dc0d88fb3205a2334827905d0702071c123833d20b609a282ec1b1037e124482e83bf1881417621e8c2d186a2ef45d28385077a2e2c180877920ba0d7c111907b191e2a0c45b8607237d41ee3bc8cc5040640da82ecc3513a22a1c97a8bf8a09f413c6d58380a09f0c541fa48cd907a1ff44ae87fb0f7a1efc420883f00263ecc81681b710ca21843e0904f119a0e040e383f5048e224c18a833d20b6230c90d505ba4360f0c81b48cd919a06c40df81b710ca209c21e845b0922416c8dd905d20f62a4c5468d1519fe245448b908d0dce259c2cb8669077e2e8c610863d267d42361df8c2aa0f7233443187d7122e0efc5d1840711ee41d6335917ea0bb245c1df8bd0a0b706c46d54f33861242dc799504f83622194a778491122e0efc619502d88be45f490d4fb3836206fc7d8d13322b535c63e6857f0fa5) (ReplayFast.packedGroup 6 0x1e3c59140df900e4ef447386fd01be02042dd807b0a664d547b8840111461e3c1f185d481bf3f1c06f80ed01de1004074956481df085c18b88e70dfa32cc3c785af2a11037e40393bd01be239c7e388050dfa1dc40af95650802228c3c781fd1142197407788471592241a076c807277a1bf407688910b5e16d4200878f048219843df8e748483239c35c86b70cae03be20f828d0ba903b640393bd11ce3f1c33386632626483c3df86b5002603bc2008f9b01da5592077c01d04823fca076cfc7031e201c9de9313100a1fec07786292575037e4038fc702ca03b418c808d0b5e492c7cd95651ee2037c83e81c68633200c3fd930c83272acc9598cba81db3f1c0b288e7100e20148b88193038e1f1407686691a8a16f404040ed900e3f1c0b2880522e2071c473831502763bc40098ec101d9064e37e91fd29ad03b637e831526c244ec70688051f8e45c4a618ee3032e44a41b787bc81630c841914051816201445d040b186060c045e78bb900bf115c472841b1dca017c4814051a61a064c5dc888905fe4d8c215834b0632225c44688e311c2307c253890b0572087440f80510abe176c303861d18263b9c353803f219d014660282ff06960ae461b8889110e220c6148eb5103e156c02880ed03ba1b8c5fa8ee70c0e334a028cc290fae080c17f80b10c06346c6188c43044636c40288cc4894f10ac1ddc34b0432337218cc42b0c82240c0cb84730572319c6e2419385fe0c241808bcf1742106c4728d8f0c82240c94d834a8137390445b405f8ac2122c2448193056a01b200fc42b0106240a006c62f001a3d3c5dc400da5c6097c0068401183e235c00f8c050b362fd4618877521aa22344528c1309ce182435390cf186200545e7884f2849007e00f88c9078248b200fd22d04be00346028c3f17ea30c47d48c132396132a006c01f001a0eec02f862d245a230434a9513112222342ee8a3b220d017e00683bb003e18b491686952a260c643ce90d528d22234072890118ce3c4a006c62d078223141e0862d11922294609888d001a0eec25b8bf504be30c42538c1f00be52143eb8c290e1a026c41391c2894f2294609801f174200341dd8f5117720c0412f8c310b42129c427c6e709971e7461444a78eea2fd461888a5182622344479229050e209c9e1879d18dd00361e083bb1ea22ee400f8ba1060218b45fa825f18623ea46e3800d1192304c2fa8c372786307c3ba85a1086d0eee7a88bb9003e2e84180862d17ea097c61883190bb62c5c1dd8c290ef61b9c86a8fa3111e22346098695187e48a498a950d245e307c17a89b729c6209c89e93c2877718b43ce8ce3111e556494c873686330f0c3169114803f18b407383190776177c44f85b1109e007a1ddc319077618b486980e7077618b470790c3109e086404084a709962ed403643198c5a006400d83190b6636547029187043a15746274b5b81ce2d6a637d01718dd026e02f809b1d61194e2d0865298df026c75887ca92bf055c4af4abf8c8a190c0bd849518dd108e4728a89084631fc75589009513241434f8e4a927f228ca8c452f914624fa086c10d251d0ebe45183af022614bc44f8abf19a114be1d786271eee314c27a8a89037e14bc44e951695132134544452f8c4e314c27a8f77037e545c656831d063e14ba544d2c90bf22a22841c1bf19493fde7de879f189a18a44648c4d0c523ef43cf83c307725594a8686811fda4eb44604fbd989a1554386922d0c5254341df805f11913ed6724876c9cef1e5c1d68e769ca33ef45b98b8d07262ea2716c26f04da28a417b8220990b0f0c4f54c4d989a10044518e2d1d9a10047288c849d9f1e5c1d6942b1c22012473bd0831d9e375a642cc8508021e5c451808d0aaa012473b83ad047a420c6eb8a291d9f0ac41104e77a9d639dc5c88b8f16e23f345cb9403171939de6c48e77199a549c48d840717ae2ddc8538ba89cef39dc5c54eb78ed6093c43d4e7794d22f4c9dc8c1717ce023c5de4e2d8802155465b922c8bef0dac2fb8a7899b70eb44f54c85a18a10022aac6850aaa1a2c626c25f08011f4645191688aab155400d868b0802228c47189010fa21e3c37d943108e614dc71647d1812a1a2c20088a30ae602344718d3f1e2515ce34582d68aab1a2c2008cb70d1610046428555114602344718c4d0f1e15cc23994531f9e242439c88a125623ab22b9c68b080231343c78c85114602343e8836b0ae51f463458555189a100466d801d08021e3c45188e328a21f4266dc78f190a228c4718cda9c5b1a2c200878f1146238c7168cdb99b6199c0c58fb49c5b1e3c6a9c01d1fed313604a868b011a238c6268f12990b1c143838080989b155404a868b0802228c04688e3190a03b4a29884f189932160348eb52999313604085bb1c59213e1dc8c4c8aab238c48080950d16100445188e30aaa213c3c7881f05762412427c84f1cee3b3c29b4a3789e62c6a427c57f109e4fec04390a5146d1a2e3458466957b065415b834908691a2e471827e8beb232ca05932d04fe4d5a2dcc8d517c109fe345808d194624143169259157a321212fc3c3292108ce3118c0a8237046c668889f114a0ebc62b4045877e334402285f513d508063ce8ff6823722943118d83114a353408d86bb0d7a004c3118cd1113e225c44d88a50f3a1e7c119922d118a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ff2716c6231b41359646788a7075a08f4716447d9c4611f2617c8ad0d7a45e25b0c75505961d3a557c3a121851ca603485930aba425a172c2e511da1ca482b48efa45e41523f5c5a10c1e316a394d1150fd6369c3f58d650f3e40e44769087080255742cd88ef1d2a2abc39487e10fe62c945b08c2f22a63f1c84790e91e4e411481484e71d2d454e3f59151864e0f7a8a0c3011ada389a843c7eb11da450479389171d8a228c3c988f111e6246c8438ccf2a6646f481c8fc71aca0c041c48a171a9a41122a3c8a90a8d451e0ea886b0b263e728a0c8ed20ae0b943f587931a0102fe3ca915905f60b5438280bea27b19bc722513b8d761af400942d58f2a0b52869ce4905821db2867d0052315429643a8f1d10a5233e1d18e128e53429439483df0fd51ca688a84010e5223b4aae9039219e35946128e95184e1fa44678b5915b62c7487490452052139c74b8f2721a61dd48474e978c1a19bc07f8eb31e6228741858d251d2d445671187eaa1ab1a4c74c50d3a07223b4200955d184a3a543f59029265226cc6e08fd6a19f4dec3178fd70fd5431617c922ea15339248a39060a14b1faca9983dea0fb1aec35e90619c92004c179887490130c2ca55410d9152315498185fb022204344044c559152226c62a8cd0807b13cc27a88a90079415e48b8ec4a08b30443f08c0ca073300c3f08bfea0532fcc3f08bee9fe7117422f80129fab0c4ca564fc7aa8a2e6a6b2cb850fc22e0216cd27b091612240ed829585f201b20fdc415062a35941ce845713ce0dec0da83ed05b207ec14a8c5c836b3f1c0da80189f8f51240da8170929b2244a8345478c3a13d42fd44bd91c2356202bc0570a9a151c25e894c9f7b18946294d0d907234327d4c79523013cfe0ee8a6e9d9f1fcc4aa4d95a56e3b3a6b5c3ad14ed29d6381879714ea3cfc18e8313009239da667c629199d2e9e0dd811c971f1ba46b54b758b964674097426583b646d2093cdc5177e32dc7028bc11b2a2f0c2008bc70b36049c5e58265179e02543cc8fdb17a62e9c3378d1f237a2f149938b750092182427385ef143a34948559535171d09965e58bc11f522f142738d95178618242008bc72ac22f2c7d48bc10efe21540938a2119324fbc70b82649f53049c4528eba9b6f1e644604d959f520efc5df8d951b6d3ea60938f9b8f3a3dc631488c8999b1bfc0404bcd951249a49054127824e2f3404a8ccd1c4718a47eb4d95812a33325e6ce2317a6049c70286291b061dde34a862911222234ab44127824e2e9c4538401178e2f2c70283a917862f245e08d951a962f12093c12708023cd45e58bc706aa2dd45e18bc91b8a2efc7b88bcf1c461ddc5e98963179a1f647cd8fa92376330c5e04fa997922f3c3bb8bc30b361b9c87483b508562f1466990289f37185c5e04f7186aa166c5e486e7012a2f4c3378f9b1ee2181c7eb4f9ba1d22f146ca8bc09ee32e3c8dd80cf12b60f0650785c8824f10045e18bcb1c0a2f1c5e483c1178236540938bc49b2b1a9c373877b15363b6c337882d1b2a2f4a7a8d1d1279d2206102888121213d3e0ee83a7091d3b8e9a1935712c6381273ac19518cd056e82d835080ef33447218c4f047240e2003c59b11a21914321800702b601dc2904e4b874a1222720ccef101a34f47c985d19216086c66e42178ba2085c07847278f2251cc39348819102221444485c49c0b2efc6e2c46f199a48644908d95812a2f3a4d4c9a9045912f67e1871f0e3a081425e4d8f8e0a1c1ca0e4ca9912a0394239873709a2133c654806c9b17068c0d493909a23075436f4449861224c449689610892493a671c9bf20a532cea34869501ca16cc2398afb1953404c06d4c7f874a50aa639c62b0bba16cc06d4c578b2a15d435d80ba989f18947bb4c478dce32a2591c8dd25892afe0128abe95cb1b9c6884ac991ba51d2191c5e5064500b630c802c92f31bbc4bc47c391aa1f0a51dc0f11ee1283618090a8864303c4190484f9f7a02da100c01d040120c63778830909b16d4ab14807a392311a402c31d18ad200e0b38a0c8f8b1ae499247bd99a24ff22dbc5b718e50f1618983c48b6716c47ea431f95ca1552078c5b1063d038618e80f081030384040416182c202020b3c1670101045e08b808081af035c04040db81b6020206cc0d9010105b60b68080816b02d4040431f8b660202059c0b3010103c618f808081430284040401b803603c20b8c01b02e1047e00d811e803300640b8411d80320472091c019024501161d792b7008a0ea453b8ece8ee3548c5ed465d808230da32bc211248d193634b902f031e415a316c66d0b910906354810320c107f63fd88031f8e03b40fe82411e1a1e744028145268248b41df81db0baa19343168ef88c9b129c21e864d27c118b69eb866f12322e845c38e3b1771175660f8919184516f6aa68c08899700345c344a79d86308c5de8c0927962e2c60b89cf01fe18343538d8a883f19bc71d424184823f1c40287fb0d2e18a41f1c1db20890dbe5ed859b17ad0c8ea1694270bda37d407f8b7886431a5c7b843198322063c1a843178d4e2ebc2228bd88483200c3fd922c83fb200c3fd922d27b61e746704163a5f23002077c8ad109a2dbc04040ed90061fec98680df900e4ef44738fc70dfa037c00c801b0b7a058c33193131ee21ad435c84011146) (ReplayFast.packedGroup 6 0x4d3a4b2c2d711da2154986495fa012281249bc4891e0246e2459c625116523365968aeb18c122f652d89d911a62cb45758c21177630cc7b9815702b23d2c22487e710611f863cd91808f270b5c5758b2d008a2764819933f04ee05544af41e9854a4aa40f4449986d6420a16bcd19151e234c203830305ae18a43f08ccb066a080c06184990f26223c44885dd0cd623dc3eb879d0e711e4e3c98ebb09331e4c16b86291b060b5c3148d19080e0c0c3f08335018625943c990710932276454788d311da223c448888d0bba177c7e5866b089a23dc81987d705ca09cc46647e18f260b5c838849911da3f2c1c4891909951e4e98a849985ae18a448d8d19080e0c0c3c987e117ba1e64464838519960cd410180c309311f8616b8ccf12361e4c5ef8d1911a6101c18186e7140a18a4193879f1b4e45f468e8e5117b20cd42d080c312ca2f6a3c9ce2305ad126631487991b6e223c4488937197d0b5e3c982d709311e4e24c891b17ae100468c840706064c547098e6f070a37a45bb449992362a3c469840711da12643c9836f0ee22f6c5eb88f7262a1f8445e86fb17b91f8648d8ac716121f823c9c3bf09321e4c2978adf1232384c54788d3080e30145328ae7165219bc55b4adfa2a2542a3c9cd1911da2b7c8de87930ba92b7e20383031d2e0cd41c294908933246c68c849915be2ff460c8bdb1df22dfc7ad814517613be68de879928bd2b7e24c891b1a320c0c56f8bd717fe300477c87991fb62eb48de8d1f16f63b0c1c480411996300c1018f6495bf246c68c8d250cde166c48c8f470dca22f498a84cb1eb642ac5dc8e2d27ad22f62cd866f117a45445ee48bd951e101c46988f70fae346469287990e6e1ce425b82030b8e36e430383851191126654788d3080e23b424c8adf18022c8460d8163117a2ade47b87e18fc21fc43f9804513b23464469840706063d1c84886eb0e263d2c13e8fd323e1126648d88d3060624643738a051d860dbc5328499183d2996761859b180a12663118fd684bf301482984ca808b011448d8b44808b01145a6891716d2388c48c8b64808b011448b8b68808b097c5aa859b151e126420388d311ee01cc038806f009e012c0268303123624645a28b65008a3dec0208a050dce2d643fa87991fb6299468f91bd167a2adc71d8b50808b126448c8b6512362d1468c8d250f2646f459a8f5b21562cf40228b5084bf346412f44999a3219bc5aa891716d2097e2df84010932097c59a44998b7e1004451840706063d6c8298b3d168a3aec53a8ff683d31c4c0f44497892e1262909c54b0a9223da907c2f303ba538424791332695460e1899182a41b0eb4a488400a41743fc39f52058f1a02da8fec795016d4416485910501d211ca5e6c8e1179947e637691ef861e256a8f6c99f0415478e45593d928aa0df28efc0db0bbd43ae15b819500d903ce5ec90eb01e547268368b81176602f460651c78d4e17528e1d22b011a4d0a8dfc4cb180a307c5dc841f18250f2660b8b8b0c1a0f248584317862e554a784cf0917f546c68e387ca919b23343e951a791d202c44504215842a01b209cc1391981462e2c9918aa33b07547ce518b8d26425a875c6a717b5328e65184009e270fbc231846100253c2e34a888d0eee25347858f129f931a54446894d220e4ecc2af903c81fb18a48bc40f981fa03e463047c78c2e1f1a6a6d00128ae28724f2c08106991f1e0678df6825704ac8c58d4d18261f1c61f855510561a9c2d084cb1f922ee407f85ed144a27449e19175114634d465b89e49a9b4f0c45191751a9904ae9e188a322ea04aa7e4d3c3114645d48bd47c7a31645d48ce87c7234e3f2498a890d1a0223b400691b10baa02348758d1f26c946c65dc84cb0cde38ec68f93d6a357283c0cf9148a34f4f0c451917519c24c52794c6a31e5146960618df6a33b45d49e188a31a09462e8c58cb72785050e31488c50d2a2394a8991071b96178c0a192589057307c4158c1ca333367469293770e41462e4908faea30f393464641ab81fa06aa8bac797278545a63148d42918f18a4a8788c6a1ab03942f1401591c200527adc4071c4d36563c78f5a9ad735ac6ca4c95992a04ec33186670afa004a64ac16b19293de646a882b22e92c7e0898c2f1ef22bfc35d80128e6b184404e469f89ce184479545d989ce2f520adc15b08673aac21885d882b7085c34f847301d210cc2f08735099e056a34fd0d50d3e333458f873c999b1c0466650d5842e178434fc4d1207a242a2ecc69f1d5611cc10f85d906a2227482d84cf0e791766755821f0d3e11cc2ec873d288e3332826c5ad1f46188c452904d1e52180435e916922e648c486a51698b5a413479486bd1c5a45a48c35189968638cc3de51879f46188c452915f205e480c87bc6e325e6315a826c6230b5a3e8c82691871c5a30bc901916921ee457a826c5ad0c4641328c3cd1d1f46461c3cb951aa30f188c68e91871f461e5c8fd51878c4622948bcc3b9118945ce2d68623114a3ca430086bd2462532c26a85de80ef201403b51698d2a48b28b2c9952459454e036922f0db2155c2ed511589ba39b2861c2e32789421e2d0918ca0af369c006504583aa004a0a1c14327f140e66ea8594a0531b9c2628d3b9a7636f27e3c303136d3c9e2ac8b9091ff30046018be90efe23fa74bcb7f019e)) (q (ReplayFast.packedGroup 6 0x206c408943a808b0b5c97480cb004e080c4b282d7008a27645478d2511a6101c4768303064e0f1c0b78917187a077417d83bd14de538421e8f0120664cfc0f2829d00ca0354615820b0f3626644cf839b04d20b040df815312b2484c0ae80ad02b230840bf8c070cee17320bfc68120a905760ee8a6f05f60ef43cd826907360b040ce8985165a31d413e815c82a72cb40bb815302aa206c63a8c210e7e124c269868126a103564ec82d712ca30f40ee8a6f087a4cfc0a883bd05f653840658203151e234c20388ed06060c9c1e3870f03d203540bb817f02aa10e447b8c2105763b1438991fd11ce28141cd826910ea0dd47f982c1218620f494481bf031a26945b541e993b210f48198273267e0b5c065820312ca30f417d88d3060602b40ac8a0518421b943748ddb0dce47f461c84b11d7a30cc13488e705820aec11b875b0f89035603280cb13b20b5c4b28c3d03ba29bc21e9033053a079499f8b2d008a2a3c69288d3080e0c0c1e3833901aa06740df81e911ee19ac36e90550c0e0dd442b8c0683d31fc40f443758c56189493940d583ba29bc16f83bd05f62cb4160846d0736467c1ba91fd04ae24a40a68e57140a18ac76140658196276416b8965187a0774537843d20660a740f2933f0406009c02288d3080e0c0c1e380c302f6029406a8c2b06720b7c0328375287901966158b2d1a4a4a24303862b0c4a301c9008c151c72166433b806514090ce616b83bd0196080c4b28c3d05f62cb40228a8f1b3a234c203830304d20d0c5fb877523fa30cc610892902ae1e4c70f81e911ed0356052817b0186077453783bd05f61e6c06a839b058209a20b7c2d711da05bc986427d9ce63dcc6198f91187105be16b8917171209f40b7867317760e2419c4673874a275219cc91705ae2e2468c840706060cd406790811de62cb413e816f0196009c02289d9151e234c5dd8eb9089a40cc0f2829d067223dc33989550cf62674498863904161bac5024673951e101c4698303008a0b5c065816f04fa245c68c8b891de6420419a80cf180e27645dd8eb9089a40cc0f2829d067223dc33580c305f6080c19383c70a7a19cc6108675131226bc0ae819d00ea362c07d801320be396454f87c3186608ec81b46758b5e2cb4013899d1262082c249870f1ea50ce617d8b2d04061f5c8c0804904d646140ce81e90fe21f9c6158fc1187107a6013893b12aa07a44c58931140a169c0ae427d922e1dd4065802705ae01144ec8a8f1b3a234c2038303165a47f4610879b0f2a30ac5fb8c33040e081473986e7140a387c7be8f4b135e255413e86751c3905be16b8a8f11a6101c2b2816f122e0ce447b893723fa308249bc2d7165a032c013804513b2234c20383030cea19cc3c983d127fe0a747ab479385ae2cb406588d3060618e40ac879b0f2a30ac6198207293d0ce62c8816f122e0b5c5968565011223c419c8c21126e05543c987f10f3630aa49bc0cb004e01144f789d911a6101c18183d127fe2444228844f03ca528c322479381960a943eb82d7165a009c0228f570f2630e443088bd85f621e219cc7d7240a02dc78b82e482df245c16b85910112032c02289d9151e234c203830302de2eec75c844d02a240cc0f2829d06720bec6c9887d10f61f5c41f8e4911ee30e4335866111790ce617d8f1e82df080c17d83a51581032e16b8d19080e0c0c6dc8339070a29949748917019605bc5c48389019e2eec60382fb0f36275478e8f1f0b22204440d922f22fd05be16b92e903ba032c18188d3080e34646dc83390186299448b8b2d004a0e1402289d9151e0bec3cd8a6f073610f4819933f02f6029406a801305820b8c43f857b04d221d461c82110fae09d413c88f702de301c078928a82df009433b85c312be255206ac27303ba29bc5968a8f1a4a06740dd928917ee181c3158625180e30542cc8a0500fa1b940f780d512621bc425c9579186638e461c8e5f107a05ba06ac98912aa0574150866f11ed032e16b830311a6101c68c8db90672030c5328917165a4ba40128385008a27646928d9d064e0f1c61580cb17763ae41c4817b014a2e2417d81dd091e1d9406a819d03764a24303862b0c4a301c9008c150b3238e450290910cde1bac7a040d59712077417d848f29c230ac061801305820b8c06a86e90dce24dc61c8c33251201843ca90610686189427b801d067903565c48bf71856030c012896b0b7e18ac06a896d19021dd438f8e1f1d9d32061348875067a44cc00e8eb10bc525ae5fb8c2b180e480466387230eea320249bcc2b0dd21b9c61c8c3300c21e548308343007a0aec091822081970b5c48b80cb18550e6e0ee8de929c1032e16b830311a6101c68c8db90672030c532891711da4ba40128385008a27645478d9d064e0f1c17d839b1712033c0658c0712d627542c88f1d10f61f5c49b883f1bb623dc391843d187228149099033267e09d431c867a93ab0bec7f9848f03aa004c4e9c0492a8d25ae6ce877523fa1e546108c330dce281439085970b4212dc60a861d0bbd0e6e16b92e914ca0bec1aa8303080e34646dc8339122e2cb42378025070a27646ce812515be0774a70839b087a3fcc4e989d5267e37a44b5817b014a1dd406a90e5198e2fda6f4c5911e3a21ec78f8fb098c30e2c5d48f3f282d2b7e17d8f4e956f293c3ac4a6585ae) (ReplayFast.packedGroup 6 0x2ec4067860d0d4e44f2026c73b094632f2025c09116d20da45b6809516ca24845a283bf009635445a8404b80de01c402680730096013c04b8f7b01222da41b48b6d012a2d944908b4512c62b8c3778b490efe20b42b98b550b421a9c4d98e19169a2cd43bb8d2e86d302445b4891b168a24645b28fd70c0e0bec3cf83bf00de01c402680730096013c04b8f7b26823dc43118b35169201245a6840116a209c45aa91cb09ce19bc3538b591c8a08740678b38812f02445b488a30f2e34d404b8b6d123624645a28b651d760f7a04bc09116d2025465b885716c902465a48091169a025c5ac891d16ca15d448f8917168a2db4190c2fb1b0e203467788951a7a174439c40918aea024448e8b65123e1e4c5a2813185f633ba048c32109622d24026804f00de01c4039804b2aa21e1c2ba813101222cf44af83690d2a44845aa8d3316822b8c9ab83090dd21fac5a892530c3a176c48f8b4505f61e2433d85b71d6213543e2c59325011e262c88f1f0db115d62588b49009a013c037807100e6012c190879b2aa2025c5a685751ef61b9c45880b716aa1dd40988091167a247c46b8b450d2a371c890867b15c62d042c8882f061226dc5a8861d1ac5025e30a80968cf70bec46b806f00e20134039804b009e3decaa886e716922cf46ac86951b8e448444b8ae3168220bc18489b716a218742ed8d9929da0774a7184d31a7915d63ca832089f715ec47744d38d2641aa211c89b09f50dce3158cb284fb33342f04131826209f40378071009a01cc025804f168222340488b3d1692247c5a288d9122e24745b68b6512c6361c5488d59154e554474a8b55169a531c59c4339902634f213ec88d00e601c4037804f009601344548b51123e245c48e8b4516da2d946c38d592aa22d343058a648263245c48e8b6d22422d92049c8910c564a2c0728afa812319ec1b9809301222d4409883a512be2d24024833916ba08f419f92ed09ba2d943c4827c86e7024c0488b510262257c5a4833916ba0cfc3c884dd28e609f456f878916c90ce64af878109ce09f2049c4d3012312c40378071009a01cc025804f02620e9453b8f7b12762ce44af8daf1b0e385c5aa88cb112e23945718b410dde0c0c0488b4d0b3628145268a7d0126389445b84dd06723ef459a40938f022d22048c1311b0e225c0378071009a01cc025804f074a29dc7bd893b1672257c04880930c3a382c5a48b1f01862cd430d81331aee4bd2098c93b1672257c039807100de013c025804d2aa204c444f8893063603845a084230aea22dc53e8a7b008a2db44b18ae30dd225444bf8b510f8a25941b98ff30d7618124bfc5a10b322d542328b4c8f8b257c039807100de013c025804d09ba13cc7bd8b490ef209f2211c89f0846181c5a4860f0c2a2d4458f8b4c826304c43e2832115be108a3e2c1311fe624745b28591122e2db43e286bb09a51f1630391f30db21f1459a4131809a013c037807100e6012caa8895f026222dc2bac787169104c6026804f00de01c4039804b2aa224ec59c895f0122024c53e8a8314f62a144fb819f1ad2259422b8ff3168201145b6897f16ba4afc07a8131166a044c0ee8b5122922d5434288e30d6e2c0c36f949d0af215d470a497f92762ce422b8b41008a2db41d287410ef21b9c7a3891d0b2e2d9417d897f1026351c69e8f2092ff3fcc2c882fb08be21e49cf8b49244232b404b88ad0bf618745a64965950a35a4258893b1672257c19083a50122024c56f8cfb166a34f409981310b26204c06780f521de2d349f18d589277259449d807300e201bc027804b009a25fc5a689d52aa229965a4809792be024404b84c50f0e342445b49d593aa2cd449d839f12be0244039807100de013c049804b009a29dc9f38f7b018604cc6b48a851b4a2d224bfcb3512fe275659a893b12be0244039807100de013c049804b009a2d244ea92a7253e06ec07a9207023a04c4a0e8d6927ce2a14aa88a3b8f0e22da4eacb491276257c048807300e201bc0278093009601347bd8781244227ec4fb8983150604cca5380c327ce2d624bfc93b12be0244039807100de013c049804b012e0134456861d0b5a30bc4ea86bb017617fc2a38b4909ba03d47bd87810a1e25fc098493b9276108a4eac013252a3fcc33d493b862624dc5a8860b169a256449d4937873e24da4b5c21d11a5257e4b58b3d07160e441c78b3912be2cd24b5c96b166a0e5c1cc8b39168a0c844cf84b0830f210c0c349a58f3633ba4cfc2fb11a610ac10c8e21133b33740ed8d4721951e263c48b4892d70e144b28b39072a2d140ee891d16ca0bec79f94e11fe6164448b8b6d1a7a204c87884790dbd259648f895f968a0774190891f168a36ac21584b092b3383c10780f09277039c7078219251524de456807692530c6c92a48d3862610ac99a485792422d123e2c6190d2a2d323c9c91d16ca247c48b8b4516da1cfe34a880d25711c4e21593a08cf7247c5a241b59e0e06d233ac7fb1ffa1c0c41e87cd1d7a1f3c446855124223e1a339c2ad19b9134e5a8860f169112c648b8b6c88472cd419cc61b16910c8648e8b6484fb024404b8cd50a1d07a69b8911a83cb178425b940682ff416c042416f83aa1b54173415d876231720a9c2f500d9035639b873909a2084410d832100d9032e108821b147502b6211846680cb))) (q (q (ReplayFast.packedGroup 6 0x1dd4682460b8c162bf433dc38f016e2c8431487d08c1700e41688b15071e02dc59080371dee2c043148cda8a1f0e3c05b8b21199e2ca21c7c2d1162a00cc01c8b110c120e3c57c850f163a131433d8a2113ee14343c28da71651143e1c78af9016e24fc590438f816e2c841c783850a5e2c7458884c5071e0e141688b150c12166405b8b21006600e4287438f85a22c5458886090b3202dc5908033006a00e41c78b090c162c742628b75019e2bf41da850f9c262ca43c2850d0a1e27ca305cb1105a22c5405b8b2111461e3c3058ce115f90e3e092804905a22c545888609016e2c84237838f163a1e3c3058afd2a664232305c599006600d4067812f12f6143e0cf902a871f0b4458a8b110c12166405b8b21006600d401c84c516ea033c57e953316521e1428689f3033e19ea168c38f05a22be405b8b21161a228c01b8033006a34fc3cb8e8d1ad62bf468e8b011ca22c4418086172a590e3e05b8cb716410b4605b904f164102de1c7893b016e2c54168838f0eea347458888a5006e00cc01a88c311820e14303862715f205142ac8b0115fa0c04a96438f816e2c54168838f0dce3c3458e438f8c1652fc1c78b1d14aa274452989f905a2215c2878b0c90af0e141d68a708a1f02dc58a82d1114a00cc01c850e8c1752fc1c78b1d14a627e405b8b1505a22294019803915fa0ee4586850f9aae231458886071f890e3e05b8b1505a222941c7855915f90e3e52a89d1016e2c5416888a5071e29c41c28eca871f0514168cb2d10b2182c58082d115f20e442878b1d0f36143c58e803700720e3c42b450f806e00e43bc8d13071f29544e8897e85a3182c580850f05a20e3a42bcd0711062c921c7c037006a215c4e691e7160a25fc1c2838b071e2bf458484150e8925fe01a803723ce2c1448b8b5f16622bf44728aa690af00dc01c8c991a0e344c3ab8b25163a209c3fd879b10e5143e05b8b150c4a182c01b803300721624586878112fe27dc64c88570a1e142c6838d130c2a12dc5928b1d16223e54917497f960200dc01a89cd23ce2c1448b91211661215e3c080b7006600e44fb850f0a16185425b8b1124a6176a305c0b7162a182c42b8965900a334242bc857016e2c54305895f8d76313a42bc0b7162a182c3128c2f10ae004a42dc91f1611201645683ab1009215e48e891f16522c247f982f31e9d182e57c860b15fa00dc01c8917123e2cc45848b0d0f024bd45418c991a0e344c5928e171639182e48e8917123e2ca4598899f1611050610e83b105f61e6c8b7827104d20fac97b9433031a01240a08a3887d70ec43cd821d05f609c48b78429197e1bfc96f80d9009102de30580b7165a0b463c08b0c816f00e401b83eb1632168401a86a70be6288464c8d07164a02dc16887590dce215c42d8b1c85a300e401b83eb1632168401a86a70be6288464c8d07164a182c05b8827105a2ca4168893b963a1dec58642d18dfa07f498b8f6510e60b442c888e918da1f2a42bc039006e0fac58c85a1006a1a9c2f98a211932341c5928a2513a202dc44386e7163a07f448c891b16522c248de8fdb15f22c041b183850712230c0b98afc8c170fac58c85a1016e00dc01980350072182c59686a70be628844fb8c991a261d543ab8b1d0dca1bbc4138b2503fa1cdc25b882d165221cc2c4850b1619182e1f58b190b4202dc42b8b110c16477437786e7164a2c74441c91710b7216c598485787d62c642d08037006a00e43538917123a17cc5988b2914421a544958c991a0e2c921f5c3eb165a215c598891d123e2ca45488b0890b32474594485787d61e2648b8b2c87d702dc3a083eb16521e24410c4010c52328a3c9c92116110fae200956501861a0431485af012a3dc459883851182229c5808793289a46f457e8b0914e2345c1f54793880218a446088a716023dc41c29565018600dc019803500722be45868611224604bc444882112f51e2648c8b30816f00dc01c8775016e2cb43c48b1d0dce344c5268a531b3a265c586867b16221e4c58c94bd2a191e4e01c80370eea1e2458e8d1314a6265c01a85a10ba11e2605b879d165919ee2f28609227d174635385f2816f17443a088b1016e2c642d08775006e00cc01a8039205642fc51086e713ee326458e87570f362ca458688590a1d17463078b0c8aeb1c0437f91de8adb0c4c11e92a7073e4a7c8d48d8f069914fe9ce8beb0c2a2fea258c08701123c4c7f1436989620da43fe88e1120620f43fe870311c21f2c6538d3c89630254615879b10b50da604a87fd11c22fdc48184b105f60da2258c5931a790da6025809508362f4442a8d3d1522125446f8dc7180e166c47087fd27922e8c181853d07f230cc3bd84c50dce1e8c5758b2d10f2209c7a3895b1116293451f89e11a1a1d3c3a8872109c2078c1038f4b14da3f941e8430d9fa204048d540979242247c2cc85bf0c1a03fc1c680bd21b64d2450e8a250826220c180830b061a371469289ef13a22a7c2e38d8506ca245401b809711ca0da424a808d17462a9c61e4495983e02546104369859600dc321856d0a7e1254498892d1402268c290882f0459025e48f846f188248b4935808d2a66308c61a8643107220bc29f84951e6d024648c91be80e7386c60b407184de09c411b924880df013c48d8b7717b22f5c5ed87711c75013e5d78b73175a) (ReplayFast.packedGroup 6 0x2b43148891111e28d41ed435b815a0d6c3cf83b91ee10d6e0568da7015a025431488a306b611f661a891b1fae2f7a1adc0ad0c523f5c31480ad0eee02547a688a71ca20d6c917866b015a0254015922b009e228c446889308fa19ec5c88b770d4e1684180918d12ce10f46c48a2b1cce428a23ec0951f1e111423e4777812a22947eb952686b702b404a802b245618a402788a511460d6c3bb8fd717b11dde0568da71146229c452804f005602b404a922b0c5222442ee80c306b619ec2d08fed104a2f7c5c88bdd1ca22ddc18086e701fe1ddc44548258c523f5c0564777809e0c044468893138a274419a83611ec20fe421e83f1024d19ee056862900563f5c5ed435b812a5494222809506b611f648d8c35185a308c5d286e70b420c0485b838686b7025407f891b1b4e2e2a056c0ad245a0d6c314888d112251a47e486951202241473a8f0a86b718a4446889106b651a434a8819274624021add22d015b0efc0158777245618a402788a5114623243ba80ad02563e6c74a8df1016617548a585a1203a139c3a48a531932265c55085f3122a0d6c143441d9ca62cfa06fd25d091102b631488c90eea1ddc3ce80ac8167471c6f840ad914640744528df1005648ac02785d522961a9c2d084e7015a24644168c2d22361b9c5298c99132e2a842f9891506b626da056c8a3203a22946f8914b09ce00ac2ea85a10d4e48ac027888d111e30a426586e70c22458ca128ad9104e049c8e68c6f083a11f2015c8a5114600ac05980ad0c52037c91683bf11922294451802b016602b406f922d0cf6224498986292a1a2234449888f2ace543c45d8c6f202e157c41288511aea0aec9ad40b3914a228c33d80b31fed012e02588cc80af012c85c40338066012c02b40f98066012c07c44498066012c2244a8f809600cc74f4a7f8066012c55f43fd80960ff253bc04b00663822538c0330096534224fc0330096127a536c03300964342532c04b00662c8a51cc04b284127ee019804b24ed27560259300820b012c08247ed80961fb2362c0330d8919f6025867c8d67012c01986b28a8b012c0198544939b012c0199460934700cc0258f4a933f00cc87249838066012c87d497f8066012c7a1497b80663df24b0c0330096409a4aac04b2175254e0198f82929b012c0198f58927f00cc7e1493d8066012c7f2493b809600cc7ab49398066012c79d4935806624e2005c033001524c60198934925b00cc49648c7809600cc7b448838066012c7b5485b806624c242cc03318e9215e019804b18bd1f46019804b12c101e6025803300f11e4e019804b1279016602580588f1f012c4aa47898096254a345c04b1c050f2e019804b1bc506260258c968167155445288a300562234ab2950d0c52559c97592830166062440d922c8167062444885b315f6404c05940df914a228c015888f0796037cab380d487972294451802b0c52369c3cf8f7107724262175ca4f08261a7c5998b80809f229445388a3009e2ef4175868b00550bae80188a7009e2ef404a8bb9105a22945d788a3111a2ec4175877712c6361c35383cb1d2a2eb476d8baa88fb48bc4a6404f914e24645dc847d009d0f6e3cc881b14fd013e4538bab114e22945d788a308022ec43538bad0cde23b48018893111e139c3048a9b0e5235345d980c3096e24641ed804f17722e343cc937d0e6e203c93d404f914e2eb4451840111da22945d7900301220f6c5d584e72396013c5d9862f1ec51ca627386091c8919ee340802a8c1746446168c0914d2555c39045d186fe2e9c1bd450d8b4244d21c7c38f0bb51196917902e871f1ca426a4363a83e2f420e8c1d102220522168c7a102910a4e20a935a83ef307c3378c04816f305c54c8c08807300741494037922e302201ac7d70a261f3a019c03316620b443c44033806a00cc1688b2d0d2a00dc485880d10b100de01a8033016e2c842868b0905a22cb469e906f10b100d61688b2d10b2143458480330d2a00dc01a890b1a7a02dc3e28b20806f2c741688b2d0f0e2c3201ac7d70a1a2c2401986951dca2c141c78afd0606119458c8dc7164a236c58e80b7164200dc58083a506c6287453e860b006a157c33d833d057200740fb810b103d00d601982d1165a00d401c85db0b2e1744929467b8a1a2c240198b1d0d2a371c59284651632236c1c78afd1dca2c1418187d7006e2c041d280b7164208f41a1855f1a7a207c17a94e3248d182e01982d1165a181c31588b7072e2be21b1c6e911b600cc6ce8a051656165c2d084b7294a2c5201bc6e905a22cb40198037006a0e2c1b189c913a236745028a871656165c45b84b729f10e3e01986950a1a2c2405b8b21007e432a019c2d1165a216c58882d1165a0e3c57c8619016e2c8448e891716522cc43ca82fb161a01246ec8b010722143c58e878719aa00ca287c2fb0f2a39021c7c2d1165a02dc590891d122e247c5948b3116120beca718d3d10261f12019c2d1165a18540198039071d1436168891f16590e3e3c38fc485a32c3428782d1162a1434308838e8a1b143c286838f95f20e3c05b8b2111463d143c9450d8a1e21541c782d1162a02dc59088a3006600d401c81250c161a8c3538b192a1a1a042d795650c5212dc061878f0a1a27ec4c1812f0cf60e147f688c719ee343c84c870c8f1f0e3c05b8b211146)) (q (ReplayFast.packedGroup 6 0x48ca452c089010e13e400e82468ba30c742e848a38aba412c8b94851800e372a415c313155d020604085dc8e6b1cd496a4825869217823f6c27913451dde2f185df1d56511c078474b913e256234ec42b0106007c48588990d3a02123a3cb790f0a132a39ac8ab01e216b412184228e5b03d41b3465b9122196c078472b800e18a46db47138bfe4a44832467b800e230232dc237145117bea6e900c89b3268c1eb447d81d23334a1c806c888b180420ec0f51ec1102655e873c87b72b0c72491db00250d96268856281f309dc13c80f886bb1c2c3e943198c3a305a149c12b05250c5e455929c861b001c75d430b841e057216bd17102750ad661c8b9f07162eda149c72d187100ae1bf837d044600aa100c8eb0eb605b4333417386c6256a0b1c7e90fce1a2a090c7a10bfd02ce53d819f150632641ae85ee815b224c0b9821d10364ce418c86de8123216c3e8408f9dda3002027c88d25a22402015c43d0839001e451808f111a001c6c389631d2a17d404a88a5005602b4761804f114e224c048866b19ba10b448187d705720ad41b88713125e0c044c689571a72265c64c88ff29c64724059865b019e1732059d10923921e145bc40919146023c44680071b0e258c74a8095025617d4452802b015a3b0c02788a7120a2404772864107f21f5c09391bb0496113444591d7149a271435191171e1241b49118eaf2366389c8844007824202cc04788a5005602b476188a7000e2fec7848c09172a11dc5f4812709ce0b5c50e8b0f1b4e0242003c1210166023c452802b015a3b0c02788a71146001c6058c2317320efc5f684e702c608043ce91bd00922dfca458eb30406287468c8f2282c72e641ef8090800f0484059808f114a223c0038b97174a2e4c353866f09ce182490a81e11536353445c862f14422e6c25b804919321cdc48c81fd17422e7c6a782231a0d001e059808f015a013c45288a71146001c60b83bf02c608043ce88c9237a181c0248b7d2916033c10190f51a563c8a0b1c3df1be1001e027800717f219bc71d8b791b4e4072003c6a7009e0c0409080b3005648ac04788a5015a3b0c453888f09ce18240f08ad92222136450e86ef0de634640038c2d187607f43ce8739237a080c2de40078c1234946c289ef0d4e19bc02290f500fa0c34068800b1262280c4c58006824302cc01580ad009e22944518c0f183630040b18b9d1c762e0c6d3914a81670c2c05688a500563b0c45388a31126223ca4c80b3181e445c5f88c3502c6309430484c51c72283c0cf83231232415a059c88f1126526418580ad011e0ed4015922b114a3b0c02788a305263f5c6f8901d0166139c30481e1143a104c6ce8d25153e04840938ed1082a080c1b2954082431134a1289150dce0482149c88f1126526418580ad011e0ed4015922b114a3b0c02788a71146181c45c862f00920c5c6f8901d0166102419180ff143a28942098d9d1a4a274454f829304da080caa08365082a049c226923523ce1d2c48a4365911e224ca4c802b158a536406190f518310a4e04783b5015a013c45388a3111a224c1118b6323ce091c1498126862f0ed417d8d4f04e207cc0c6824729a60b8477d430b815a023c015922b114a3b0c02788a31126223c6008bfb1e122fa4273949908ee2ffc6fe81270dce3f5c30394248197248424a40c590b21a2a047c8a5005602b4761804f1146032c0478c0f222e30045ef8b831ba2436c9a48a1f024e1d4c7d5408f8196229401580ad1d86013c4538317018a0f6c0478b7b1e122fa4308872b2692246c180812718121d4c5ca408f809e229401580ad1d8622346e8808f16fe2e045bc88d70d4e139c54d8ad9123624843358b7117164984265408f9ba2013c22288a5005602b476188a7011e0c9c1808743214e129c39583f9012a1a9c5358c1f105611f45f6408f809e22940158ec3012e30645cc86e7011e049c3a9891b1845025e1c680ff088a235c353914921b62874512841312362484443830b1b3a34944e88a9f012e36141b289150cda19c43a3860d06b62fd404a8bf88c1b30a404a8c2c86b71314663835b0e390f6e76180f3158e2f6c5bb8bd517ae2f7450e8a2111ae1a9c30684e7098a1b9c3bd8c471b3a34944fb8a9b15b21c743908227204a19c41adc2a51471031618b80cb114a00ac0568ec3009e229c449888f293203140798bdb16ee2f5c5c88a1d0d4e38ec1808041128619ac3b88be107f23f9a062c88f1126526406580ad0056013c45288a7088a031448d84a6818b223c4499499062e032c452802b015a3b0c02788a71146223404a8995103203141fc835b1e124d9a1adc4451ba244e4853892109950c5e4529531012a549a065c8a51b4e54c46d3800d015a032c4908bd68197369c50d8da7001a0d6c416802b009e2294453877f07b6111418b80cb17ba1b9c76d43db8c12139c6d3800d105a00ac1ed922d11da11f446b86a719ce558223ecad70fda30621edc79d26810d6e6d3800d114651c206ac0790d15032e8b28d88815b02b46d3882508fa0f6c056835b0f323dc41c280950c5200ac02788a5114e228c44688931122223c02480d503fa206c34b85dd019606540c786e30dba164443786a30d8609ac7788223024e3624aaf8e5d1392273c16b8997172e2e645b88735172511f605680950c52228c23e43db86b6) (ReplayFast.packedGroup 6 0x1f64374816702d3166c3e341679522001c5eb805b1b9618a45a78897032a2d0c578411b97222ddc09388d914d62384756885120160dbc5eb8bdd019e185c522811b20522f7a094c85b135d025e0b383f080ef131c3368e3880e701dc03980970c5e04a203bcda700e701cc55f8c0902d2032c2cd809707c2555c5fc91c3185a2bbc5c580490c2e01dc5d280cf0b96283c50a8a191992323c4a3811b186a2b8caa086e70ef640a418283070406081c195832917a607ec1118a071a261d4461f84e110760f7c4968a7117ce26e40e2844705d211d20fdc3ad000e09b4494938e8237521c18e8e7680ef01cc04b8313290e05a40658bf9157e30245c58617186a025c1f08c2d0ef60e8caab859b0dce466450e809d071a305a039c09700e62f4c18d83e1075a01dc08d8cdb2256180c45d932115a239da08dc077012e0eb40398bd306360f84534816901962fe455f91c3181230b40038c3526e21dec4d98c17023607ec31381131eee1a8c01541fb97f20f846168c350ef64dc403b8ba5012e0eb45348abf181205a4065859b2aae2e2c0248617019e1f1c2e59345141e28543cf8cc9191e2cfc83f954080ef025c003807317a6102c1d683e114d22afc60481690196166caab8bf9238630b40fd824b186a4dc43bd89b3182e01dc5c586172332293454e8d7f167e1374111894f26fe10f4107891519a23ca2125c097075a233c11e8797075e012417e407387c229a40b48abf18122fe461680070496305c03983c91a7e30d49b8877b1db50ebe1d7809687932fe455f8c090496305c304816900e60f845348c3b0196166c04b9557174a3d1c4a88a1d141e4fd4a0883af8c5e336a125c3c7157e30240b480cb0b36025c5fc83e1185a0f245d2811b0606136c1d7862718a630d49b8824b09ba1dec54c44db812e0f8455f8c092aae2fe45c58d6b0c2e033c57143c9812e001c3118e2d15f101de04b83ad000e01da1c6c6231aa905a604b8abf2419025e04b879715160f243038bbd07c22afc6049557000e188c0b48c23189a023442688e70e06049c450838d196e2f9a1c6c3091716305c07f93b91812555c5fc838d16ce436c4e489cf0d4634944cb950328223acc26d93a720b505a65c58bbd182e03fc55f8007229228746928d3f2821025e54583c90c0e2ef41f08abf18122fe46168007186a1004373877b0196166c3118c1728fa01cc04b8e651d9a05a2545c62f07930f246428bf9157e30245458609182e3e8c1e44a8b87922ef40038a8b174a348c560922c95172afc60484010196166c1f08c2d186a1b9caab8bf923862bbc1808ae3140a377c4ad8a4d0cda28fc6d39541187e081c1028a8b09c226a21e4c3e1157e3024aab8bbd17162fe430b8dad07922e94560800715f3348c91643c9957e3024067830115c5025e55f8c090196166c5f38bf91716185c1f095570bca139c35383c9012d2b8e55f91c318120f846168c3508021b9c0658ad98b364162560c3bf000e231233dc79f0cf52afe560879f157d2b164c1868a9583001c916872b8c52360a31dc58106fe06fc16044a7a45e178a1f0c30d158a0c34916872b061a129c21e93dd0c760f82253c72b1cde2e2ca998ba518120c345f38f0d182e129c046812707f6429c0a28bbc894f1cac73795331e1a0514253472b861a3c34003814507c22b046db872b0c5e10040249535094d2b16395922c95830c349164aaf800e559c6824a99949a446a252c6ff094a1cda514c80f27bd279e07688e71ea126b64d688569353032406880c4924b24d44d4490987663e62458c42b01062422420c6950c0e22c44858905112e176c2af86950c0e2c4c0728d471e36077482190548bab247c5ea4575913615d224ad0231ab10ea607885dc848f091c80d88410f9908ce43c85910b26467400941b5800e0ea44f38457036a4af20d6ce111ced032e0d68bdb019617520d6c5d5012a22c424a892517fa06b43358a251832001c1df88c511863cbca488c1d22ea306c5f687d9238a08ca2eac5d51452306c3cb892518462ff451295331b4e2e645bf8a990c46302c0248d6507be2ec43a18bda95332a646114a299846246460f8a291816188c54ccfd72a5528a65f6892517fa308c51291cb183122e68af88b91d3124963148007118a23041df879f14522f6a0d6ca251832001c4928bfd15322e646978bed16fe2abc60f8ac10f2e306c314904d118a302c41683bf075a2ccc5d8955303592b064928bfd157f001c6824aaf800e24945fe879f1a092a66003892501fa2ff2492c92516fe2a460038c7a924b001c4928b9907722a4461188c3118a09741194a91924a2e6400389191d4e307a492c0cf144a30644588bed1cf2285450c8c8f138a2a645ed8393124a308c24a8db5183a0054535812707f23a02492ca910f3e249460f4a99944a30640678bed1cf2285464780071d9a307c54c8c2315223a143cb8c1a9533289460c80cf17da39e450a8c8f000e3b3460f8db512c63072548c00715223b34a954a9191da001c693922c9453248460f40cb9162032a512c30d17b622c451280cb18452896186952a943f21640b14063862a018a4c5c7d11a0608aa4acd33d263d19d63c68674928755cc86c493189ce25e2497c8131215233613b8275151d06be4468899240606c40d7837c91770eb43cb942a917349c466048a78b02)))) (q (q (q (ReplayFast.packedGroup 6 0x2802037c06f0f3a01bc0fe85bf015e032c33786fd1236001c46087370c0e18bc31184b725ca283c0cf80f3800e3aec0a280f280f725bc8d6406f923623b42df8007036a07243818a750f2e4d04a488cb711824c545c88623107a3e1c75b84dd0aa61b44946807b00dd07260da891b11da16fc8e184010196166c33781c9075a0f0c1df8ba917222f545ee81ad17be0c046ef41c9836a246c47681c907be1e7c5ea8bdd17be23248e586232a4d072648c800717ea30a451e91cb1a964f5a0dac919000e23b41dc8ea71a7e23145fa8c29147a188c8e58df08147028c1b041ad96ee185c5ea4197832e1b8a0a6c1d3021e05320bac0130b221aeca31412b80361e8207ed0bd173d03b64f69066818f2e4c0678b78815f100437d808d01da279c9cd8d94812b44ac45d81ac80e72d0c7584015815e248406380af002a049c0398095000e2e845fa8b3b01fa3014095862322f104ae04a84cb0c2e1554065859b186e04ac22188d918261a9c9a4891517722a741d1908f0eea417461484c50dd2466207ec00701f9031e00a8127015e01cc04a800702ea1c3c18f8a2512422fd40fd84cb07262b9c1fd830308862364602825f018e166c06786171376270c8448d1519fe34e485a83cf0b96055c0ac863503de12e448a892d00160b1c3d8885710721be20bac0af124202bc00a812707f60c0c22188d900e62a4404a80071852132c5fa839302ea23844288c05098a29148578cf1182505d604a8c290256155461b80cb0dd2031c8268c130287168435391d6818f301412f859b1ad900560578073152202540038753002a2394a5a827f132a050c2fa87d70196031c14b9493060224846148c3709962fd460284c50dd2033c30b8ad8818f01cc3a980af08de02540ba81b5018e12ca0dac095000e050c9974175812a11bc50d40c780e6265406380af152205d4490860c82eb239413f80cb0b360d54a5a87d7002a265404a81750f8e1ba474a81c92921031e003877522f502be0398a91012a001c0578753002a2394a5a827f132a050c3eb80cb018e06d45ea8be316ee2e445f08bdd0f0a09745eb41b591ca09fc20d81b4818f239413f80cb296a1f5c00a8995000e050c3a98a91012a0a5c063888906022ab45c88b7117262e7c5ca90bd098a3b9430b8a470cd6252214bcbb9176e2e345d98b7317562eb43c2825d8dd205a2063c8e504fe032c0038143018e166c23b836e818f239413f80cb296a1f5c00a85f5000e050c4ca8753012a09740638ba117262e7c5cd87851985031e4ca8007028600542fa825d11ca09fc06594b50fae2a44063829717aa2de4772866b077e38ec6df88c4852f025400382970eea1e1446183bf17c5031e472827f01962654548800717ba031c6e08d82852f17d484a8cc31d2a32dc5f0425d97fe0a5c5eb40c797ba2e04772866b1c7502be0398007015e366c063412f86c2271c09740c780e602bc06385730196001c12e85a11d76303212ec073024e02bc063825d0ae6032c54882fd061a2e6c5c08bef181a2ecc1c4944f01fe184445a42fd80e602bc06380071d7601cc68087751b42181c2b980cb12c62fbc6068c27126232dc612425d800e350c67090e9061a097460640c78ae6258c00380c722d2350c67090e9076a10ac76187750c0e1c3c09388d904ba2fac7d68cd317f5031e003872b0ae6049c46c8007018e2e5418182971b363b0a14bc96318061ba404a8c05000e281452683bf196e231431188fe818f15cc065896311b22a4404a859b018e2dc45c28b87144e1d1c18192fa818f15cc065870f012a258c09580c717ea2e4c5f9829706061ba4565859b11b2001c1df8cb7118a2fc4303804112ae2a7452f826c818f15cc065859b0e1e02544b1812b11b2001c2628617077e32dc4618e950eea031c0678d3a818f185c2cd870f15762e7c7e68665217a330c6fb8a3f062203340b340af95222ddc057831f104215542338bdd1d8e2f5c5c88a75148902be0938007015e031c2ac8bdc85d3087c66e426d91b21edc3dc851b0a3a146413b827904ea09b44ad8a0f05d21e24338956c85d3236449e88570d5a475a136c8d906220f3449689150d5a215a0b3ccaf12b61edc3dc830f0237147428c8166818f2cec5f080950256032c5488b77158e2f8c5ea88d90e1e1e143ec86e902360dbc5eb92750c2e37dc51f80c7019a32bc7bc8cb90a3a146413c816784ea031208dcb3b17c21ba4387809515222ddc5ea88d9209a18a45ec8d550b421a9c3089235175102be0658a9116ee02545f18bd5024e2364024800717220c0c08d812b17c2059c057870f0f0a1f64374816917ae372c82686950c52225c5ec85db0b4212dc84940af97c20254095812717220c0c0658b77158e2f8c46c800717ba09b41b78bd7019e185c0578403080a0ba468f88c317b20e143538e1917be0bf437a86f7063a34540cf89ed122a45544b0844f151d0c7650789bb1b650bf6353830311b2254488891d7141e138c316893a85d31e745ee426d9032225c0038d050d2a18a448587310bb5059e5488b7717aa001c1fc8ead02ce2f740578bd703f718a488c40af97ba049c5c88303158e23642cd861703f626ec68a819f23461bbc37a86f717be3e042978d1f070a2f6405786a721be092e496893d122907ee0a28a7282cf2e445488b77012a2f8c5ea870f0f0a) (ReplayFast.packedGroup 6 0x51aa2a9c12717a1031628e85190189151617b82bc8a5f1c2c62840a791560c6c04f90d70e0e1c1440181171e920e0a051c0a7014509f644d843309a209f2287c0af0a3d1406183885a88f30e74189837a88eb529c3bc83850cfe4cf2233c965189d0db603c91450a89082e4cd820a83df462481740cb83de2f6c065891f18410b1e553889516ad07be23381ef06da0b1c21dc86310ca204c6a38d3d0d36076c24686df07bf0b8c1dfc1bf0b0a004a1b6cbed06da0efc61184791832140460d86e7019630843c381ef104e0f7c5cc847512160fe420d8bc708760c0c79f8b7f25ea29f45418d1919320cd43a480c31d2e382c605443b86da0efc6118c190a02306c23a890b083607bc171850f08760f840df846c88eb0f7c5cc80cb184219ac34a847517fa2dfc2628932887707bc1b683bf184611e460c83df1732075423d886112163074a05843a8a1f0db41df8c2308f230640f783df17323fcc22b883f0b0a3cd460e843b121611ec1f0447987be2e640658c2107160e5c5d88b7f15be077423a8ff308f20f82280c1ef07be2e640658c211c9214041c5839717622dfc22f8ade8a0307bc41e8c1d28160db41df8c2318320f7c5cc843b09b71f1495c443b819630843c38ad70cd61a5466e8bfd0536185426288b714fa3674692888115e627321f0cf0325710db60658c2106da1e0460d850f08750db61f08c1d019630841ef8b99077e308c6c39121178e143c60d836d25ea2dfc0ee80f317fa185445b838521e2132e95c849585f626921b6c6ef112e07bc41383df1732032c6108a8314f632646358e6b267a38946868c0b09ba13841b6838b072e2ec47de8b7e86db088c1ef8b990606223444c889703de2b5c24a8b7f09862ec42658dcf05c63fcc1b6913b0af217ec369890b08f61b7a265c88d1132225c302838305c644ea261cf6101f603dc0c444958c4a3ef4300841d17610f860658c211c2e10ea0f7c1ef058f0efc61141ef858e0f8460f84b303de130c24a86cf10de1232261c1ef07c2307c16381f71216351c0ed8d5e83df0f8460f81ef1a7912ce2598d3d0d32164c40986df090621e2259c471092a351c4378eee892b164c8f592b910e2396a238c1f7121645fc6a341539a7a2d2c24481db02a50b1e0658c2107be2e6416383bf07160e5c6118bb116fe3fcc238875c88eb1a6c66e8699085a21a2238c2fb0b2221e419cc33902890b1e0658c21087611c421e80cb18420b1c1f08c1f10f221ec0fb87fd1a8e1dd460e940b03b645fc37186a30c0e22dc53d87951a2a4e3460d42c7887a032c61084751fe62ec406e8bc7058e34f42c9875c858f0f7c5cc83010196308456b849507c2307c1638bed0b7e12f439f80f321b2307460c8b7f0fae351c37487870c3605dc45b8a7d14f636747a38c6b165639fc7438c8d098612ec02c80f70b55125634c855b12150b1e1ef8b99019630840a282c681bb116406e4475819630842c8875c88e30bec233c3e1183d10ee48b8c2287bf032c610891707bd02ce05988b6881b0bec1d8848888171fc43c443df87be0f86065891d18410f7e61183df0856307c55388991be50f7e61180cb18421d742158dab043226721d4c313010a1a4c0fd83c920d61b640ea83df08f602045b78235115a04741bc408181e234dc0404349841e0d241d443df8626021417d848906963fcc107939f01e228b21e4c1dd0c56134c74e43c38c5616b458f43bf8196245c61043b991ea389a1dace491dd507361d881cc875f01a430e864c810303c404043ad85f612246d59181036239221d1c7811cd50e361c680150c5219eca04438d975a0dc6006801486df16cc2ee85db01b6039465484d10e023f3a195c7a30dde3fe49848c328653236c4b388c6806b237c445898d12ce27844da8a93079e190c47b827300690c7e92f88971c0d0c36603859b00810bf6238878e859316442c994d324f636ac0d881db0582516a163c2fb16fe0e5c74b8bfd17da18542c885931a7a0b1c95c866b0daa12347f98bb105fa0c041648a7c85fb0e5c45b92f50f0e306c2878c1885932fb45fe8d251a3239e43888c1904061e6c6e142c78c2a1f5c3fe880d183a30643c386e9231e22da0e6c21d213a55c48b6873b0abe226481a804922ee294413888b105f6073498642979e7e18c213fc2f91f39097e18082c884bb2714665420d88e603943bb41fd8a3219b432141fb873a164c2c88ff305b107dea738cdc836b4f0c41381b503df204c2c988bc836b4f0c0d6cd3d028b0beca7140f383ba1a5431584d3194249e424a40958f360bec21d918080df01bc314867b26290236474820c80df53a4006c91b001a2f540468bdd098a01bc5f086e9262a0b9447685bf238631340da8da706de1dc45c881ad1d7e28545098c8f15261c8c47b832b14950036037808d05ca24642df80f3189a06d41ef800d174207dc02491bf012a0dc2079c08d00de3fdc8748623242a188c037808d05ca246407983bf13d503ce06590e90c463a541df83df119200345c38bf518521dd40b4408d800e02343118db7118a0efc98a408d92360c3400393151b6e18bc5bb88ed17aa549c0f795331722033c3cc88c3070a18242cc85bf028a2ea418080ff063a14040cf840d011a03ca0f7c6090b7e001c2008bdf01961dc427386a71c8a033c79341c9973e033c5c240af90b6)) (q (ReplayFast.packedGroup 6 0x119a02ac885077d00ce02a8032893f221c24f47158b5a1c52294c7090a51182e3d1860a875b1e541d641c58b36556a0d5c1c5035507f646d81fc8d8722a445e45478d76151a350c8e115110236033808c8c6718cc36146678c661a8200cc633003105c631981708a7318cc29c45358c6614d229dc6330a75032e33380ca8cbf197c06546638cc6032a471d40d019505b60b680ca8a5b14b406546898d12032a346c68d01951a4634880ca8cab1954065415f82be032a0b2c165019505ae0b580ca8d1f1a3c06546b98d72032a35bc6b701951ad635a80ca8d0f1a1c06546858d0a032a341c68301951a0634080ca8a6314c406546bf8d7e032a292c525019514ce29980ca8a5714ac065475b8eb6032a2dac5b5019516be2d780ca91bb238c06546a991d6032a2a4c8e701950efe44383be80671524019460d86062992224c8dd089116c646d860c8a5316c4294460b8e1e182a1d6c3b107590ea6a09862681f30ec41d44001800203e20d5c6a9035523fe2d08930816f02dc31148f580d2462a1f1c06907c5233e46c8a768217038408548cd8b4225e22ebc4a30bad23266b08622918f22a483d48c58f36499a0fec59b03f9009601289a887b722ac1ed44b1872a3182071c0e3096100a60148a6c804f009c51c48c3a2764da2460c45d23c1196e2d6865a917b1c1496144239122108a2a3c5ad0a8d22ee1ce8fd4917322ac8ed44a98aa212a2418c8db106122d61d892d887e716c41f948b38f2251ca458c703168d22be4748d7887bf0eac1ef452f91d214ba2eac5d50c3d228e35e88b290e322a451b48699a8e43ca432c6fb270d21469c5862e909f41cc2a9484da44a188a41cd3d308012076a4a85ba900b128c9834347868e18ba0d8c1b11c611d9e4028cd11f79149e3cc83850a4e20849df4527870a1e645c8839716ee2f541ef8bd90c1e08f40878fb3037e06dc301843d08c64efc44f8899177e3cf43ca88d9103a1d9c26e852719d2032a410ce49095d20763cc8385104e12bc7d743df8226201466883de8cc3198406543df915a08f43018379113a038427992c307be1812334c66901951276089880519a2313c7de913b047212743cf82db05c6227444c80e109561f52401cb9112461f22257c795047a22ac16a92d7130e12bc44e810a8f932e94311839517cd1f168a786048f3f22b408983ab06fd001e00392e88f3b001c7ec4297800e0a5a195c00706550c36003830c856b001c15a4799800e43f20b9c00702e50d8e00383628097001c0254375800e0dd23cbc0071e351e160038ff88f07001c6c54051800e01423bbc0071ab51dc60038e468ebb001c7734753800e2c4a12dc00704b51d1e0038c768e77001c900472b800e1e0a37cc0071d891bb60038fa08ad3001c2b4467f800e272a33dc007272119960038e608ca7001c8cf464f800e486a326c0072439192e0038dda8c63001c575462f800e2f92316c007187118a60038bba8c4f001c61e4623800e310230fc00717ed185e0038c148beb001c31845bb800e301a2d5c007174515e60038b8888d7001c4574433800e30ca200c00718550fde0038c4287eb09ac1de804880f701ec3b443bf8dd61bb44fd438d82aa1a2a1aec9ab10b2417c8a640b38c1e139c0594325800e49bc5dd938917c908060038bbb182a2f4491a8b888327001c60a8bf71746194c6154099860e031200bc0172659025e0588096802f48ac4659343002e05ac04c80b102da0a4438581930faa207429791cf0a620374a3d846a8327001c9a1838d002d02669a1801702d6232c04c80070e124c3419288611af102660039343002e0594465864f013225749864017a686232c0c982011a8a14cc00b42018326232c2dd8533277a199a0c9d343119602c40c983f5038e0a243ad93bd1929064e00393430326486c92e852b19761a0c1004193800e4d0c05888cb032614c43e483f701ba486a0c9d3431196064c33486610eb60a441ae9133038d064e465934301620efc0c993bd04010efe14490a307ea0b8c15d87d311360efc334401795521614384828927a20aec1f690f905c6005a1c6c16b10c24c321b8c007261904e646b864a824f18642e385c9019a29b2037c00715d62f4461c815902aa0312006c309216e2d9a003c0070af201bc8b4800c802b10cc882400d802a003447680070af23b346fe406f80de32dc2bc406f8af2001c766812700de10042bc8007155e3d143149098824f01bc2008007155e213c682406f8bea188c2bc837100de16ac7eb8c0480df0054311857900de049c0038d571e8a34748388139070a47ec1c691bb0d26228c2678cc1089a405407a8361123227240228ba08beb0dc42bc85f5172a18a490a45f5802a0dc406585f50af201bc0938007008a287430b85a10d4e187c6008f4520e22e0c30883228c3f17d40378127002a011450e80cb06e2185c04e8607158215e230bc579000e1cac5fd45f58bea0dc45f445f58c2e17d45f546178af201bc0938007002a41c47a291690c520e344628b7923762e4c2268385008a39c2306c7b9119a1eda300c15707a504e630f85ad0bba457c09c88b880df001c00a806f001a1cac23b427b935a09ea2facf0d0c3e19ec82645ab923200522bcc06f002915862b08a2c8a531f2c62c8529162e01b22b9c5a12a0217b22acc5510bc11556181815712ce) (ReplayFast.packedGroup 6 0x10cc377830d02e615544038967001a3ccc52689bb018603444ed80f50452089c734867b079e080c15281510f5203043f18717004a1a2c3a784e900f10306200879b058a1ce444d889d0dfe0302399c2a50f86158c35587e300f254da2e9c00f0b76166c2a9862f0a7616ac1fd87990c5210fc1b193570c5a18c43a085d31e8e25444b38f33153a26ec4ed8e69079e0a948fb87e30ac5174e2a9862f0a7616ac1fd8629087e0d8c9ab862d0f0a1eb47fd83cf040646dc4ed453b8c52154c317843f06c64d5c00785bb0c5a18c43eb853b0df210043c287d90eae2a9c3f187e50b3622644b3895b13b62a7c507856307f2242c3358cdd0afb16ec10c83510e7639522b1c3d1079e055c0aa87a904ee1a2c48a86ab00f114ee3cb82c70c9d13ee0a8866287ab1bdc42c400f8fae18a4532800f07aa112c3bb44a7923618ba23ec4b71cf5112e3178acd0d2a43648908895112e23742a98a511afa51a4268819511890f563cb800f94ca187c31687d7001e151431186951b0e4ae44d48895112e134439b85db0eea181c30e861711fe1e44219400f94ca1f5c1ea844b001e01a403585930d262bec36c85630b6616bc2be853a801f112c3eb8a6507aa003c88682b721d6129a007c629001e05142bc400f824a003c30b85ad0bbe2c5c23e9065232e2312007c73f1cf6187c3168611001e13ea225c7d714ca0f5473d861f0c5218b4303861d0c56185c2bc844b21b213ec24a800e89f710cc27386231d6628740a0925b0b55070e37784e71e61003e2cb88890b421a042f080c3001e11f42d5400f871213ec4dd89c318d635a4646800f087a070c6af44fb866e080c27d444b892a18ac2bc861d0c2e1cfc92e927b0ba6188a1eaca650c521f5c268873f0c460f5430e862b0c2e15e4225925d24f6174e2a985ab008a0e244e4944e8897112c27dcf930e5d112e31585790c3a185c2e986290e660bec07f86071e3a21d443e8de10d961b5c246849101ba0b8c1c285530026513c0db89cf1a4219821eaca650fae0f5422584fb0e5f05143cd82fb0fc2012485282e104d513ee26887330e5e0bec3f088c5214a0b8c777444b89a21bec3c6844b0d2e2312225d0a903aa1b7417d844a87ab18b453284d10e7e188c3f387e9002e18a431887d707f249742a98363133a13ec44286f50dee1eb43d589a307aa277c4da88f10c912676268873f0c4649ec2d5925d0aa6011454e862d0b5e1a042ee90eb1f2610cc3e186a30db241542c88fed1bc2198227dc4d10e7e188c93d85ab24ba154c02289c906c60fe431486310fae267435186a70c2e16b427d80f50bfe17f44548d990b061f8227dc5ab0c52479c7b08223070a0e243cd82fb09f615e24cec44d0fce1fa43f688f113392996314862d0fae1be43c287d9159a1a5486c91211196223446e855306c611340a380f3257210ac2bc85930b560e2484386170c3a1c546be86d90b0244ec9f58d98828f44842a98acd11ba223444b90d90d2a18a43178a51028e35f2528c6070c3a18ac30b850d0af1051e89086950bba030c0a380e7088b23d481e41478aa60fe431485ab0f323ab40a3880709aa26ec2d084a318d6111430b4a4591ba240251ec75b0cbd28e6455823d15610fd617d83f5068521de3c886fb108a08ec178876d10ee201439b47018f361aa443e90a510ea0b8c16e83ed07de059444e8dd511891a963c9804b14061a92162c7011d4509ee162827a899f1bfc2678736946f1e6c39b4a258c2e1dd447f4a1b8df61e44a944a078b5a3dba347c6910d1d27ce92c903a93d71f7c3ee868a93cf016453387f8939723744b249c791fe187a412c897112a13444128f24937325ac2d540ed81da283a154c45707de24a49ad84891dc20aa2347c68f00d926b613b8279009526a646e890312021a3c69e499d91aa20d43d48949205a261e1ea83cf02aa24ea3f6c8d5122a475c54e85a713b20f443f683ce92f30d8c8ec496f85f64e7a4b2c65f27d2032a0a3c5ab0c521e640a3494f92f61e3a4a3c3cf07ae0ff44a3494991aa20d441b87a70c8e055c0aa80d4928f055c42b460191aa1ea430089828fb7236c4f787db0a3a190a3edc9ef140a419c18789a28fb318b431387d90801151631687db0c4d0a663cd82f7202621d414c821b0a890a6616e829892630e9417d91d3208a123a491cf3f21d9246630b86290aa61e142d08f3291d70ef4248819502910ed616083b491cf18b421981b519bd18ee4468899112e044c629863b1eed22f644688970c0e1aec2fd48078606503a3abc8dd154d194672182df078900165c885270f320e5c5ef8b770bb200145ec849d08ce044c1df8be10d461ad440388db0dde2f5421e882f0f023a2c48a400597aa2e441cb8b770f2e1e642938bdf0bb222f430787810c9e001446b86a7119a3b7c5f08a1d144234cc69289ef13ee32645eb902503da23ac3358cdd1c56171c7e8829b14fd00163cc8c4517220e5c2938bdf0f2e2ddc2ec864f117a183c3c0885511ba1a144738bd711d628846fa8e4f21be1a8c0d3890d000a0afc08281d30dbe16243ab865117b91d5e5998d8123fd041634288dd0026164436f81d91a8e2402002c36d020a27cc0028cc913161d5a475c64f193238944958be091cf237431585af015122f62cb85990b422f5c315864f11ba02a22ecc4dd0ece17645ec43bfa276))) (q (q (ReplayFast.packedGroup 6 0x5ac0ea845b038104a62cb88850b3e167432f85130f7642840f5812888fb0cbc05680a50fae1be434294b6865f029419786f922421f62197c0a5094e265431140ad814a02b4311832f132a1f62197c0a5015a44843114225a60a004a0d1c45300f103062a282e50c5a18c43eb88270f3a1e34854887510e6067417c8593130601b40bb8162815b02b430b854505ca1e6c00788ed014a1f5c06086fb10ee2b0c009864f02fb1e6c17d81d519de3e72060c54505ca1e6c05287d7000e0bec67790a524ba4c1439781db248502b62a282e5001e16ec31688ed11b6029431486a7015a030421986ef02fa16ac760864e82fb1a9c337859b0602246c71d91d70c5e15e40bdc43d1e7d030635385bb0cde166c46d86290fae21942d583011c7615e406086430f56475c21e8f3f0ad103062dd866f0fce1fa42cd88db0fae28ac5098fa712ce1bdc012832e815b003c2dd866f05ca166c31688db0c521f5c3ce87a50f4e219432185ab24c628aa052c62d02fa188c3f387e906c6154c9ab800f0b7618a4318844d014a19bc29d88f309d102960be86230df2089406083630aa64d5c00786290c5a1f5c05681a30f1a42a405286f50dee1eb437d87d70f1a42a435c81d50fce1fa42dd817b13b623c4509832f018600942d594370e6e55d493d806d0d0e057c0cd432f8b7611f42e640a5889a222c4f0817b0f5202948eb417b889a23cc1e740a592ce2a7c44589e112b6283c35c87e70fd216ec31887a904f209dc47988f11d720cbc2da88a90c3e136452585c9097205ec0528a1e89b3181c8d7825a834702b42a98629089a18b40be86230fce1fa437c822501820d8c9ab800f0b7610cc3ce86ef1282475c4ad8957111623cc4788a4d153a283c4f08eb9079e068c3d7827904ee0cbc2f286b30ade38940a0861f0b56136425c8503004a172226cc5cd09420092197c5bb0c62185c35788cf0f1205ec2e481f18c12187a056c17d0c461be40608225001e16ec3eb85970b32185c0568895113222340f8832f0fae28da197c6b509b218a49cd879b065d121693d859328c50cbe35a8553089a16ec39c84fb03ba23143418cef0cc2120c2428ed3065e0d342d544fbaaea01b417c90ff10ea0b8c85244d98f1a39ec85481d52aea23120f8c0ad111a225400785bb0b32185c35a88850b2e05f431186f9018208941b1855326ae18b431887d702ee076c34381630dba254c31281f10f1a39ec854939b02be19820f8c62d04f218a422684330f3a089c0f8866102a242141eb860513b6137455b41f18a264e6c3dd873d14ba080c0f840ad801e16ec2cc86170d6a22142cb85530c5211340be86230df20894060836326ae18b431887d7015a136444788a90f3a13ec32f86630a2605442a888c502ee058c4a9827907ae29843dd45518aa228da27dc6830d0e231226cc5990c2e1ad42cb84d90cd2198c341868700da0d2c17c86050bf6368c31286d129964fec83144d98b32185c35a85970c52136403481db0d0e1b7432f862506963bf226cc553089a0cbc8da85ab0c0a231c0a040ad8b76166430b86b50b2e154c226862309b2062c056832f07d616aa056c5bb0b32185c35a888f118a164c0568f0089b31ad42a9844d0c4619a43318683033249ec1a585ab008a27241ea888f11890f5630283d50bf512ae1c4857887ab189407a857907120d821a5c4ab1ffd0cbe2a98151236a4cfc2ff89db0c4a26fc7ad857882fb030411283630aa64d5c00785bb0c5218b43eb834b08021e144d4844d0b36222c4f087e50fc623b442a846f0c620cbc1eb83cf02fa1e245528926865f23b442a846f0f520cba1a5c8ed0182089442a846f06c6154c9ab800f0b7618a431686310fae1c3c4d4859b089a136427d857903ba174c167853d0a9a152c95c90f1076616ac1a587ad065f475c35686ab065d0d2e226859b0c7e0f5c0ac86310696249c52e83d5154518fe4ed89dd1426297c2e680c90695174e3eb829b054e0a8466e83cf07c2276435191d489f7154c31480c1089a1f5c11288ed13521c3c42a836326ae003c2dd862d0c6213ec167829b054e0a8466e83cf2196276c2d589bf1c4d13ee3eb80c1044a14f495c8d3d0532337226cc8270f3a1e348f5434b8c623e5c49386f50dee2164551432f84ee01e45518926859f166c4f3867102aa14ec4ed8a2b07ae1ebc324422581821f5c3ec85450c46361c44a8899044a432c2158cdd0d32087c9ca873d06960ecc8bb42258aa618a406087d90a8a188c2268293001e16ec6c388dd0b36225431686270fba1f7c1b193570c621f5c2d582cf137608941c4857909f6136419784e912ce3e9c2b1c6f7004913ee2a9862901821f642a28623089a003c2dd8d8711ba166c44688970c4e0d8c9ab862d0866239c35186a70c2e189442e91150bf5136650d879119ba1ce4485820314450b3e67f89510dea1bdc3d684d8844b11343ee87df0fae3e7c4f584fb07f2242c335853b13b6297454f891510be1ab4355807904ee0f5c167863f044a1eec37a89a28a77166c7d389670dee1eb43d589a3219913ee2cd8335019213a41eacfa707aa259a274c9db153e158a060c7970c9e1f5c06088dd0d0a240221fc5ab0aa616ec19a88071376166467f86170cf61ad427d40c18aa618bc29d85ab07f61e64314843f06c64d5c00785bb0c5a18c43eb859b0ba6) (ReplayFast.packedGroup 6 0x21f421986070c3a289214bc8ff0c2d04c60cc81d502c616ec0de800f0fae1be421b8131115a187405d86d90b66164427c41318c2e0f0431687d70df206640ea843708661bbc0b185bb037a415409885530aba0a5a1e0c62d0fae1be40cc81d50c4610dc21986ef03b6058c2dd81bd20aa04c42a9861f09060f0436c887d10f2181c30e8775104e185c02d87490afe293402288ff0b5616bc32f927b084e20921e0c62d0fae1be40cc81d5086e10cc37781630b7606f400785910dae016c2d988ad09f202ea0ccc1630b7606f4007862d0fae1b7c36e83e10b22187437c819900b61bbc367843283331b7c2c88ff30b261234179856282c706f400787d70b7e06641e0890b0c46058c36f86dd03f6164c2c886070b563fcc246848b05f20bcc1c283a700da004c2bc81310ee2154c08c908b02be07020b1c1990fae0f0448586f9037a003c0ea843702c6117423f879b21490a5e20685aa82c7076c2df81630db2119c14b416383b6164c0b143c1833206f4007862d0cd60f1c3428cdd05f20f0436a84711c96075472484330dde209c0ee8579087a115c7f98cad0aa61b842d5821911a51b862cd88db0606033c4a891d7141e1a9c2e48617117a342a1e0c3c719ba0be4342859b001e19ac0cc81bd0c5a1234710849108ae3fcc2d583a70aa616442c285790dc210cc06786070dde25441e0477790fa3c7436a8776878f1be40cc800f0fae0f1c3cd90ee8aa31a0c343806c878f164436a8ff3263906660de800f078e154464186f90332119e23383a50f36125439fc0491e1e01b22a8c00f078e154439f87ab0df60f6c22f8dcc8f571cfc1e381bd001e1f5c23383a505f61e96024954721491cfe3cd8551801e0f1c45681bd0fae1be4200841b085634f41f093570aa616ac2c981d503ba06c424084830db215e42598607019e392430f804908662dbc814924919a2166c13388dd0aa246121e3c5bf037a0f1c2c8867f0fae0f1c39f879b19061be239fc2fb1e3916162c887d7108607dc439878d0df10f1e2df81bd001e18b43eb8ff300b61b943c286ef08660f1c0cc878d1f2628a478a43c78f1a42a40ea82970db9016e30b805b0b320f1a02dc05b08560fac37c405b8b7616142a987d7001e185c7f985ab00b61a5491786f90aba0adc7c9405b8b5616ec2c285530fae003c0de86171fe6016c95c86f90aba1b3e73d86c9a6ea0cfa02dcff30b263c0436f84b300b607547244585837a497420b869311de04c202dcff308de12cc69e805b159a214c2c983e11132223423e848106f515763ce8433001e18b431180450c3e293427387491a0e1dd411183a505f63cfc024826e878f16fc30b81bd001e1f5c1e385ab085607ec93d86f90c46030433f855d0c0e47cc332455d8c5a1a0c2ae86a71cf61bfc677887305e6214a1e3c3c70aa6497420d84950df10f1e193861707f2003c7f981bd0c5a1f5c1e3830312a2283c4dd85850df21b242bc81dd074e3d3c87382f9002610e40878f0703811b263cd8e628b0b16fc69e85930d320a5c36c41bd801e1f5c0de86f90d9e1cfc4858cdd0d921b1c0fb82f90b0a1dde7f9848c8e7f34f434c89008e73474c89d46cf92de3fcc49841bd8f3606f224cc60713c61d4a0dec00f0fae1c5c0de849900260bcc43e86cf25e11c5e2c8858510e5126612c87e0837b1bec85488ab093206f411e80108dff1dd43c684331ece187a2b1c5631fe6164436f847f0c931e6c78e463f8b2215fc8bf93aa8ac7158c0ea931c8ac7004c2c8917f02c701b417c8e4a8263003c3eb831b08ae52dc37c81310d52058c2b192bd07de059424a806d05f20a04142823300261d6c2c285518afe197a0b1c49524b904c63eb94b7001e1be4316816324ba154445588ad0866185c30f875311fe1dd4098455186361c9c3cd82fb1182429223ec2f305c221e221bc78d21510cbe17982dd10f1069e8b1861e82c7003c052c45729ed003e052832f08fa3b0400740ad8d061a1c14a8162801f0cbc05280ad0d5211f46c386230a8a1f5c00786830d0e497403682f90f36058e78e887d01ba396a007c6290b560c04056832f014a1aa423e8d870c46030431687e90a8a23541e3800f0b7618c43eb81a7087a058c21b85791c4e270464c8a5f0ba615440ed879b215210cc37791410b2e166430b86b50cc6197c09490851a0e1374302888f27362bda2a8c5d30ade1544009925d05e626922e9c6a902d61ae40ea86630b6a1dc221bc8d503ba15bc21b80130d72158c36f859324b910de30f81dd05e631c42c9906b19de4fac1ba86250eea10cc21b86168adf164435b86de8ac71aa42b14163815a18a40d3845508a616ac19780a50d5211f46c386230a8a003c31686310fae0fe4208816300f215942a8456382d61ae41f8889f0cc515462a8817d0025154617988770e01069e3eb80a5065e11f405686a91b0e188c2a284fb0c5216ac060862d001e16ec47981a689f716ac31483890f360bec2bc8f1d01ba3cfa0d3c3010d52361c31187e70fd2235431887d709f6389c19a857901a207740b1861f12e2140c0d3859906ea185c35a86dc834f0c0419a8e2712b6222c8eb8a0f13a21a8c1af83610dba44c40d388f10c0e009480784b91c71140e37a856289f71aa446a83c70c6227044dd8a5f1a2a31ac48a835f06c21a8c07a812912b61bbc219878d2152)) (q (ReplayFast.packedGroup 6 0x1bec455906f099e3e4c15b90eb08ca08f47af40e7801e22ac069805b0fae242c0f38cfd036616ec8908acd112a225c46e80c101ce090c81e859305420af61cf82bc859f004c7248ff0857b0d3c0d786df23ca18ca150c3450f2a50aa121c7d7036616ec56688dd001e016c069890b03ce448444a88970182185c2d0862f0aa6110c1fc86cf047f16ac181862d11aa18c420087850fc61f9411f40e78fae06cc2dd8acd11ba003c02d80d31216079c8908895112e030430b85a10c5e154c221862d11aa0fe43188ddd01ce039455e85ab086a3fec181829b08021e143f1823f92ce13a2060c61d0bb630bc0098e49018209147f886c3071e412c3288eac8367034c3eb81b30b3629120d9c0d30fae242c007874103660adc15986530f2a09a413583ab009106ce3eb80d319fa016c48581e70c5a003c46a83f911da18bc0d9859300da496481e81770aa6110c11f85ab10aa090c75490c3095d090e181861f0b7e18c4121423f8b560c0c31784430b2601b40bb861f0b7e235447688ab10aa18c411f837f04870e141d5857904b6033c82990891376270c2a68cff1a720f3c2e582a1098a279a11fc7410ca506ce3eb80d319fa003c45581b310f221f4724875f0f821b7c0df91a0836716fc3eb805b01a6242c0f3800f047a0bc4009823f048606cc0df86e31f6617d2121c6df0db2074c2fa423f847a22ac89d81190dbe4a7c0e787c1063610d20f3c59110861e5443940d38fae034c2c8819919ba08fc42181e6847f066434286950b76166c66e862d11aa034c2c885650cd6016c31787d708661e74377823f0d5a187c89085530886090c1fc8431056616ac43e83031e8e1dd44b38a4d13b61d3c85a83cf09c205644d642438fae003c0698199086618b4377868500b618bc3358cdd0d2a16ec3ce823f0d4e185c89085530b36235412182990801090e30f85bb098a1dec481889712be096c4c88a4b04060c0ca1985aa847f1bbc14d8631035606f689085528357166c46a8443122a2a744f781fd0fb504c635381e081a7016c09880d30d8e1a8c335805b0c5e18b431887d70b7606ac35a913b0d7a236c2cd819919ba0a6c176887910fa209c72484330dde1e6c20087e3048506ae316800f00b618bc06986a3047e236c15e88ab0b76185c2cc866b0c6218cc0ce81bf033233740d5829b08021e143f181bd2242154c221830306220c3c3ed85ab143a2a7482389150cca20dc41a804b09be187a15ec0d30d8e016c31782bd047f1a1411f42bd8c5a10cc37785bb0c2e1f5c319879d04b221cc158c7751366187a121d1210aa6110c3ed91d482c747bc362411380d6019c33340d382c6044c06981ab033108fe48d862283571c3c2dd86170b3219ac02d862f10aa003c316863111da1a1466e899511b60a6c2a986a708860b1c2d583fb06060b3c0de81fd0f5a28bc4f083ce81a7058c2dd81130c2e1664335805b0c5e003c31686310df210043c2868519ba1f8c3f288db0d4e06f4890855308861f6c1818311061e2a7448a87a9106e20d44a48a2b145e284c4f080d307a618041c640d38b320ffc1fe878f0052215c4b685cd0356034a0dec8db12ce28ac322864302a21e9c8eb843d0886154c18d88e52145044e0b185bb0cd6016c317800f0c5a18c43eb81130df2100434287e30fca236c0de889722422a9c48185530b560fe422183030a7613a20dec6850d3214e4070879d0c5a236c66e8785037a30bc12c86d103cf0bdc43c41bd989e10cc2dd86850b361004335862f0026187c12d877b1bbe264410181e7037a1cec6a041bd8866100430f877b19ba0bb415f86990d0a22b41aa874f167e343426e85fb0da24d2c43c82dd057a4a541fc9259131616ac2a984470aa9038666e83e7037a0384121823f00263924176879510e9090e44d889719a2240c12182b7288908fe61786d105ee35220dec01d0e0a13cc66884b48227058c00787d7033233740898a1b0026046466e88ad10a606f443c86d1185e17f425684f8837b0acc1588819112a225c9cb873c8227003c02d8cdd0d0a18b446d87d7010e0bb406084330f3a1bbc08986d10f3621f2089c087018210cc15f869919ba1a1433587d7047e313c089889f19a206f42fe9447100a4d2a11fc62f132a154c221829b0b76166c476870f10aa18c430f825b047e245435586ad0f26299c3fc85430a96292c2e38311061e285453884a1009508fe2dd8a9f153a284c4b38f470b920bfc2d580c3207a55520dec8ad070608fc17082d319a217fc36888788333016c32740c18df603020b1c05b02631a5432740c18f1a0f6a02dc00f0fae06f40b185bb02621a5491786f90c460be40cc8f4f07820d94060805a86cb1a5c34985ef0d2a22b46e9861d0bfe0d946179065086e401a02dc3c102c616ec098922f05f2003c0cc8f4f0d2a1be434b86810c5a1f5c30b87530b421a9c37f8777056e016c3728cbe8783058c2dd8131245e0be400781991e9e187c34081bd0c5a1f5c2c885851e3a418c21987750b060d9430b875311fd0d9634986970d2a22b46e98cf88333058c2dd81310d2a1be4007922f05f21f5c3248ff28263058c2dd81bd001e1f5c0cc813108ba3fcc23d847f0b22436443c86f90afe0d942b14131833207540ed81630b7606f430f862d0fae04c456692b91942242c25989a9112e164c2418e4922a6) (ReplayFast.packedGroup 6 0x1ad41edc5990c2d0f4e2d58045153a28743cc81df071215e40a291330c3e18c4351890d11de1b7440e86070c4a0dd403e861721be1e24467438d871a0dc21e3c15f0cc50e360ef85ab071215e41be8799070a11cc40b842f0d36538c17780130b2a1d821b5c2f50576538a0a4c8a909ea241c1b58c5504461cb430240678c56019c07284652516052409180f086fb0df41c6847306e10eae6a9875a871b1e641be838500d20dc404580891b0e2b540a9437d83be1e641c282fb0f360df42d58389073615e21bec79905f60e141cd90ec86f710f4226848724ba154a1b7c6fb15850d962a8875b068b14c4186c6b70cbd0bc620b841915f50ba631285b683bf18a4095862921da0e140ef87450f31095e295865e83bf18a45c690ed0f32077c5dc84b103ba0a5c12b42b3922e18a214bcd3d085e106c6a38c830b261d949a58c6307c10966043808b05c632943b688a909ed095e48b8bbc84a70beca3188a90c4a164c2ff86dd11d634f46e941df923a18a2095c91d259904165b5812a81a7185c1cb8b7c801f1f5c00780d30fb2151431181050b76077c44b825904a6022c12b425385661a54313861d0bb6134495c825284b3225c30f88dd0c5a1a5431384330efe09342ed84d104b10936303861d052d041631680d30c4e1f743ef87d90a8a188c00786310fae041430b824d08660bc447288dd0aa61e5c42e830d0b56432c17488d2861b1a9c46a88290dde16641818ac912ce475c2768a2b127619c40aa906685e3034c3ec854503be188a176c6a703550ace37d833f0f224dd439b424d81a61f5c3ec86fb1cfa034c082800f0fb2093436442b18d4e146c271858b21be104c2b8424d801e034c3ec85450116189c311810504ae0932076c67102aa03b42e342638d0a237451e42578df61e4451c424d8c2e187c304862d049a10ca127c68511ba361c170424da206294c4cb809d11ba361c12941058b7e034c3ec85450c46003c31687d7115a041435d824d275e0cfc3b38579049e2cdc2fd86051096095c9cd873d0422086c08b8cdd0a46096695c879684af18b421986ef01a6189c3ee87df0a8a188c3eb884b0b0e163c368890b25720fe481e838d0c5d093e35d8cd104221cf49cd824f1eb909562cb859b11ba197a129c9210c5d094633591010d09093e2ab931a849b189c3eb84dd09ea10cc30f877f0f2e26544d485530b362b244dc41df9b0e1e5a082c10501a6003c2a286230fb2189c45689210c5e361c1d2889923a6550c1be410581a6003c7f9879681cf313c456861d205e30bc2d985fb240613e42c886da81a7039c3eb800f00b6034c17681df020908fe354816d0cc5077e327814d8c5a10cc377862f1216265448093570aa61e7446e8443029a077c2dd823f0c2e1a9c48a8a9f08260926098861e847f240446e862d08661bbc485899526ae1e740a681df0b76166c446855307f233f43178c4f0af207fc11f86df0b2640f42d58303280108fe36b92a30362096408c91951ed907fe6278c2f25461b720efc62f132a154c221843303fe18741a28c4f0b66077a0ffc61f0c2e1a9c48a8a9f0826293c04e87490ea61dd41b9414d8c5e26542a984431202237421986ef0d46245454f8a9d0826293c0a6861f035e185c3a4809d0eea181c1b78752835f1aec1b2414d9202237444a89950aa60c341818b570b550416176862d01ce10cc37780d300b6003c3eb86f90802242c3ce814d035e2b342dd81050d6e1aec38b82b10c2d04162c8808b01121b7c951895f020a185c30f877b136506be3eb800f00b6034c07386f9029a04f42d585910f3a242c1fc862d08021f943f184330dde18bc31888e511ba154c2218303047e1fb42cd85a10d4616ec30b861d0db104f667e8aa71b2e11a4446859101160e7c1bd837d035e42949cf824d027906be1cf859104a6092438b813da66e1b7c36c813d035d05363eb80d30df233f4485800f01ce0bc40098853029a2a9c81e888d0b2621e4439826304a6346c0dd837a829b100407384330fae016c37c80d3001e187c3bd879d0c5a235417686ef0b5605348908acd06ca154c46e8fc70c2d0536073800f0df20bc4009879d0fae034c67e862d08021f943f1890b05da10cc02d862f0c3e1dec0a681ff22423ab20ffc2b307f21bbc92c806d071a07fc0e781950af2093c12890c8829b1f5c02d80e70df2034c48584010866187c3bd85ab001e0bc442980130f3a18b446a83f919fa1f943f182ed0dde18bc85288790b2649642a9838d03fe0c0c2bc825504ae0efc0a6861706ea0a1a178c0e7001e1be43ce87d701a633f4485840105da10cc02d862d05e20eac1e0c239154e40f41cf888d0b264d2c1bd43ab84721f5c30f837f12160fe467e87e50fc618bc89081ff8b5616ec46a86ef0aa60c0c1c685790f3e07fc30b438d8b56154c18184430b7623543189053019e0e4c4df84e911ba10fa178c00f0df2100417680e70866034c02d87d706ca0bc41bfc77b0c3d0d96485861d1afa36641a2ce0b032a18749f28fbd088a4192178c6f900b618bc890855308861f5c56688dd01ce1e74069890b07f20bb431684330dde185c2d086a7047e187ca2691630af10bb63eb805b01a6225c170c9010c9d0b7604481190d7a3d7430285d70db90b4e37d9158848739248ac419991563924834930881cf039c0cc41b38f1a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3602e82ef0aa61e6401a804f09f601740ef82d111a20bbc2a9879903ae013c1c286170b4216ac1808a05143a1a9c30f8193026207743a286070b76134c92e42ef80ba0b4430b8799006a077c2d5804f11a21a9c2d08045143a293454e844d122a209c7d491810fc2187c21987751072139c373875506b217ca168c799009e0bec0ef805d0b560c0401a81d7070a0bbc1b480170c46094c21981dd0e8a3cfc31283f9087a0b4441c826910f2164c2c8925d0aa601144e48075086e152435a85b509f21b741ea85510d0e28ca03ac61f0ef61b9c2d58553008a293468689c9087a17941808631024a10e421f89db13be27845218967136a2a5c70f859b0b76111c03a883b0719111e2d385e5024a111c234819d0d5a004c16d87cf0a26405c323866b140d11a60c487d123ce25d4083444782ae055431c885711ee1fcc3c4443f8b56154c0228a4d1a1a2724318867b2066055c139838d0f9e20ec29a87d1092625d40c4810723cd10e62d4815926a509a63128f3f0e8a0bec430883f21861af422d81d10bfa518c78090eb114a219c13442d18c4a3cfc0ee825305f61e6c3f082d110fe0e6c43090c3227607442fe88eb003613e221bc5490a661c243e542d18f360b421edc7071c7d0bbe1c2879903ae00d402782ef04a71e5417d81dd0e8a3cfc8c0839b1c92430c35e825285df0ad446a805d009e1e6402d85e503be16ac18081d708661e7437782ef0aa60f6c0228407153a077431287c30d461b7433588f714b22a545468a5f19fe1edc3dc8783085b15ac13b86b287b7013c02e803503ae1e6431181dd05ea0f4e14b8f3e85df1e6402782fb006a075c0ee8f3f0c4a037422c93f70465013e02e8627006a075c3cc837105de077417a8c831a7a106c21683fd103a0f4c21c82b5001e0f6c37d804f086d10e670b88e10952135a1e9c79903ae00d417a842d03ba320c69e83fd103a258c02e8035056a003c1e983da886f1e441e984cd2aea17dc979442d8f3200d44d4442785124f4406e8655117d0f9e29880dc85df01741b881df0b560c0401a81d70f320e141f38d3d085a106c2a9844d03ba320c17785bb07fb18ac9798d7c85df154c46c8627086620b430f877f07fa153c2c782ef0c2e139c2cc8e6d050e18b437288e123610bbe0ee855311b2189491d86a322761ad4177859b091e239c47093b487fb077436f880b0d46189448a8ce50c2d0f9e1b8803503ae0bd43cc43db80ba187c0ef85ab060220e43958cc287a71bec73e438d9db21d443a7822914e10e2631281f8846f084411b82688243189489d812087031a8c35386170c4a048666882e9115204821bec8e90a6202347df836485a3133c16280db05a10d9e3ca8f1c86571a8c32f422d845a1f2a17ad4e312160bd466e42598a921f2c457822d8a5601b20fcd13b274904ae34a862b1afa134495c405d8256075c3cc838505f653840ef838b03ae1e6449181dd052e4ec201ac1d703be1e6402e8339006a0e2c9d8403586561e640eb805d0672188c0ef85ab0602005c1c2822d05f620e40ee8f3f29c20dac8998067103a048c3038375006a257421c878501ba292c337856e806b075c1c28799045a20e402e81df0b560c0419582fb06723cfca70836b00ce207409186250c2e0dd4303913307f210f40ee86230c3e18c400b90c10832062c1c08553008a27244fa8a1d03f21b7c2c4886d160e31a402184330a121c0c26e876d0ed2088c448888d23ce198c2f4866f006a171c509849e83f31a8c36581e110f61e54219412385f65384899836b1e7e077430f8339002e1f5c83586dd0dc601b492e81bf0b2221b4475846d058209a492481f9003a048c12c86b50866166c373877b2125019e0ee862b09a623bc03681bf00cd0cae1c281d7045a01743cc82fb096e1cec0ee94e10c560dac269913321aa01b20ebc1df21da12ac2d5419b83ba0dc41b5832a80bb08b43ae812b03be16ac18088390fae1e641b8805d06d607741958cdd0c560dd439d90931e5e1e1206bc1dd03361c32057c0af221d017646588d511b2235c316855318ce01740eb869101ad066e1b5881f0ab6202a06bc165038e066c3ad80d70a66032a195ccdd10160f8c2ad806c845b077c116838b025620349d8422d8fae077c3cc85ab06020e242bc838d0f362034408881b101e1fec00b862303ae0ad40a283f92266062c1e988f7045a1a8c48688ef0dba456c40e83750cde0eac33086630a260d2c446832b26d508b63eb838d101a188c1c2879906fa16ac0ef83010712206c40787fb002e0bec2bc81d706f60ad40a283f907a623dc53780dd0aa6011454e89c92266062c0bb879b0c6224543e188270f3a20d441b86fb07b60f9c40e866f075608b481989db12ce3e9c37b83670ed61db444688a92092032a1b3c14514de088c1608367033a06ec0df804b04a6040430b422d906e09d413c87b1045a40821f3c79b0cb60192116c66f0cee1a2c4c289a11fbe08b41b343db8df60e343cc837d0b56077c1c4881b05f615e40eb814522661e6c2cb837500ca1b74475881d2ade0f6a1e9c38d101a188c2d5837d0f32077c1c485791036075c1c28301101e1fec00b82fb06f60ad453780dd0aa6011454e814522660fe40bb88110c622a4c5468a1319fe19ec819827504f209dc1e98915106a1ec44b3859711060dd403286dd103a) (ReplayFast.packedGroup 6 0x27c053870508c2118c08b92a50c090e6629580cb009f013c0b5886080e701cc63381950d410e5630e85ad0152225434a85db1c164484629895f01ca128c27c8d47018243621a8c23904d50c7e5cf8b93172e2e742d086a722c10bde34a89051d062b3215ec005073238da106c7310419062e0ca818b0bc2405c06542a1872a001210bc695002a16b4705861d11ea02a44468217101a242c0ca90eb212e46247fd859101d5085e2d6861d0152223434a85db071e128c38a40739d6a01ca071c5af032a062c07185e0802b085c17b8015179a1e5c2ea875706da40f447a82a10c5a100415e84330ef6093215ec217002a1e5c553889706da40f4150835105ee164c47d888d079a1d5c189869505790a863cb821706da40f42c983cd05ee1d4c55388fb111a1d5c2ea8313002a1a545e6891f17ba2f645f0878711fe2f7c15082bd83ce0af210bc797063e2a9c8908757079a0d1c3a9891f07fd005634a821700290ffe31485790aa6143430b43cd863e18742228942873f0e7ca15409186220f34655851d0a360242142d35718522f3c61b8b871772304c18486e9210d038e0658f8d0cc500664728285137a038c00c43538eea40141cf856d06a62fc21eec55718ad0c3600e909f02e2021c77f80e284fb14b41864217a07a108410b881709a209f420485e087b30204036436d954e43646a380e9268d0d663a58e0686a71dd4a1590ce86a31a5410780810c3a185c30f82f70af22f343c2840108422af42f0855f12021e5c46e82a10f3a1a9c2d084330ef6458a17bc69516b620ac315820f010240f2177c8910b5a03c43a582ed846a1742168c79d166610ca0e4c917116e2e941cb8b8a8353077431584d280ff06a403f402f970a07241cb802e85330224453411b91b61e8c00786310f6e046c3dc42558b76166c46d87a3001e18c44ab896723ae297c51584510f7216c433883ca835b18a44bc85528357012c15a40e18886235448a81ab153a09d452d83568097012c21987950f460a643c28255035a154c02584330d0a1a542dd859b19ba205434c866b001e18c416885910c3e1cec29c80e105ee185c43a86a70c12209c4bf8a0f0b8d0b463d182990f0a09540d68553009610cc66e881505361a542dd86990d0a19ac43e887305f2209c421862f0a72038431882ed0c2d0a66025843319ba205450d4255809610cc66e8815143606b41b1804b08661a1434a85bb0b36337440a866b11aa1e8c3c2895b141e09542d58431120622642be42558b76166c1b187a30f0a256c4dd896714ba154c0078631064e1e5401a8f9f04aa209c724819d0b61095640a82f710e906b666e88152969012e3a081970c5e20bc37786850d2a16ec2cd8cdd053619ac46a87a3001e18c40d6896713b629743db83570a3a44842a98443035609e4356804a843f1dec66141ad99ba2054a5a82ff0c3e20bc37786850d2a16ec2cd8cdd053619ac3d1800f0c62154c1b181ab06061a8c35385ab0c2e10c44818895112e313c12d8de70802087c39e917706a1065e21987a3001e06b430f81970cd61a1434a8cdd190616ec12d88150b36379c20091210531065e650825505fe0b446a38813085e076c17785ab1dca0d8c71081fb073a0bcc8bf8f2d2276065a177c30303790b4686594b70b560c0c2a9425584aa203426542558c3e10043bd88d5105e1e8c00786ef056a0b442dd873b212a47145958617147e1ad465794a104a90b4615a85970c3e10043bd81ad11aa20bc3d1800f0dde356444688dd049a26dc2ed8617096e3a3c26e80bb0e721c5215ac61f08021dec46a882f0f46003c37782872126185c25b873b0b5a52920d6c6ef11aa06b407985bb03ba204c34c906b07c2432ca5b86070c4a1a8c2d5861f0aa64d7430b406f91ba240448282bb0cbe198c65393c08097154c316800f0f7209dc3db86310b62146c03783ff2032012a0cbc06d24fe0d342fa8196852f1a0c2a8927b05f220040b7849083bf2274385870913c9075e2a491d112ca0d4a0dcc5490a561f4a02ec8990196197c0dc8e88809f059421b8c9302d900d617782d100ba185c02781df0b560c0401a81d70f320e140ee87451e7e187c1fc8297002e188c15a866b0aa21a1c34082b7055a2074304859906b238e45258a130dca2a4c47b800f0a921f4c63e939b0c9644342004359896e443439d42b580ba1e64027838503ae1d140ee82ef1e7e0a5c31185ab071a49742a98045149a28744fa8765006a187c168861710aa04940ef82b51f5246043f084330eea20e42738d130dce2ccc5b083591a1a1e742a4843709aa0db430386090dba16ec35c85e30556036a1b6c36d0d6217c215ac05d0f32013c1c281d70e8a07741778f3f052e188c2d5838d24ba154c0228a9d0eca005c21e8035104e0b8c48a80130d4606dc36e90550dbe1984303837510ce144c9cd82b50dca192c39b8400856b209c02e8799009e0e140eb874503ba0bbc79f82970c4616ac1c6925d0aa6011452680170c3e0b4430b81df0602259c52e83d9086620f415a805b0f6d0f662738f3106b21d621c6c6831e0215bc06e42ef8f32013c02e81d7070a0bbc31181dd07a61d12177c05d05de154c1c686e5009e017401a81d70f320e143a28f3f09f60f641ee80dd1ae21e121c6c05d05de154c3cc81d7009e0bec1c2838d08661e5479f839b01b9)) (q (ReplayFast.packedGroup 6 0x16c47cf85aa835700542dd880d0096240446e859b12160fe4890855311aa18bc3188ffb058e080c2d58db9137633fc4f68951079a3ae41e786f70dea056413a87b508921aac4b040d580aa18b400a85bb0f2e0354219835106c608fc30b843f0b3606aa11fc3630096166415a40d580aa1e1431688d5001e18a42b480150b7618bc31887970e820d442a9836301aa185c196859b140a256c4458967139226ec4f08a5d047e2a9c2d5803507f63e7c85a83cd14e616c40ac8835127108fe3c2862d11aa16ec2cd896714ba281454e88a90802003c314862f0c62225444b861f19861dd456190312276004c45184d90af20c94136823113d103561b1855311aa18a42cc8a0512b6222c4c689c9137627844da80d50eae16ac01a83fb070e37b47cf90b5079e44c47ef8277224a262206ac59906c6154c46a86310d4e06b40fe8835106e251c13a87b3079604e43388157158901563cb805501aa10fc1a3807791c22a9c3fe801522421bf46768901047e3ab403b8cdc868f1e5c02a8347087e235c06a88e1154e005448f8bd717ba2ea45ef8b910dce0e521a3c79701aa0b3e47087fd107a1c0c3e6823f925619cc53540d5859e1e5c06a83e900aa08fc21f835126ae362400a891f158e2f5c5f08347177e2f7c2cd8aa710320c2441786ef0082468c5c883f91116259c7998a9d13763e7c2aa83332262278452e82290e6616c206ac0d5059f247c5d440d5847e3a5402a843f06a24d5c6c48015059e00d48dd891f158e2f5c5f08bdd177e2e445ef859b12a220bc3bc8f33147e26ec8eb8e7f15e608a47cf86ab0d5a035221fc685084b16d41ffc6b500dd08fe1a88055047e1e5a131c615147508fe11f832d26ae0054131803523760ffc5d98bad176e2eac37494c087ff4d5c326891f17ae2f745c886e9072b531c5ea432d915223743ab86850b6a1ad40a38663071e0d2c19693d4871f3ab4497432da7321812170c6e929610ab66928d9d006a2eac5d98bad176e2e3426286e90f0e166c30a85cb0e420cb488940558f2e005417088e10ffa2a9c02a91210dfa33b44808ead19ba1a141568077856e35c43e9927d0a6901563cb82e111c22a9c1a891bb1b1200d400a891f1c0a06cc5638bd717ba2f644288ba9172201549dd838e80ab1e5c3fe88e1107a1c0c3e6827305ee015445b87870ba901562cc8a7d14f6349468c89d9140a31ac0cf80771f3e0f3c120840300a90bde342892a85c30e543cb82f722424d5c6c4880d002a247c3268e0517ae2f641a38ba917be1bbc184859905c220bc8eb86a70d090fa61638034872b1e5c17b823f901a1e3437d8e7b047e145a1c7c015123e38145eb8bdd17b221441a38ba917be0c242cc8aa70ef2281401a894486a344843cb419191ba1a1448289011a8e06442b786df0d720fa2186c16b0d72198a17bc015059e14fc2ea8035123e19345eb85b917ba2f645d48b910b321e1c374830118b50b3e3cb8263954e08fe48f8346845b2eac3c38bb281b316d435a85fa8033108418a88e519ba1a1488f8019061a036407342178af2033c1c990ac83cf36746928a0529e2331a0c7c0250cfa3eea060c70311c21a1406081e70d721adc91b818f002610940b2828f02761f5429980b083cf212442381e703ff1ae400940c18d0a1c0c0f392370181079e4248847002605ac330852b0f7e27ca0d9c8d91dc506be2cd84c7203d063e4708c6704590306342818f0a5614cc92c806d018205940e3418f9976098a0c5c6fb0f220c5c6e682e31471051e35a8685028716d432f40e7a9fa3b4c84f40c18eb608fa00ac0151a661e5a00ac7970baa1a54060880d21b235ec00a844b0c5206cc0a640158d2a1e5c40682e111ba35ec86c912126ae005448f8b91000a2f845df8347060606cc5ef87810dde1fac5ec81af01cd03063cb912126ae1a542ea801501823a540a185ab080218b42a984330ef61e7418182b50b2e062c86c8acd028e23744db824d03ce185a0c5c695002a16ac890855306060ad42cb84010ef6351c0c589b7049a185ca3485db031e039475886e30dba085c024801d10da21bc89d833d06a1050e0608e95002a1e5c89093570d2a1754867891f172200145df8303028643646bd8acd11ba0d1c3f58bd90c3a079e0d781fe8287247c5f080c117be20bc00a8b910f2e44845df830317ba00142ea90cf1d2a4d5c34a8d4705ee225c46e83470fd62f64705861d072a063c5bb8049071e1b8c30d801d10da21bc19e8ae4818300543cb912126ae1a54167862f0b5618b42a987850606110c3ca865b07fe4364566814703ce225446e80c122b2185c413814287ff1e5432d91210aa6110c6a3818b0152181c315861d0c2e0ffc35385a123ae38a416ac82709ba0b52054cd470d2a02a4a3485db111a063c75886e30946218c58d42cf802a1e5c89093570d2a175416790d91af62b340f3889511ba247c2938b9117ba2f845df83470f0e1ba418180c1087d0b3e00a879722424d5c34a85d51a8e247c2938b9117ba2f845df87870dd20c0c17b8895112e23741a387eb17b2187461783950a8e176c1c784a3059d0bde00a8b9122422efc18193570d2a441c17b80e31c1610fe3f58bd883171a5446e818b220d10c61828500885f28442fe44098c62003c31688290b610f3646f81570881029e5e79167186d027e04f8707115a) (ReplayFast.packedGroup 6 0x12dc70580c3185207641fb8c31116e29f46ce8d19249a0ea4106c7d721c5076634a85ad0c3a176c00288a903b2077487b41d99742001434a8ee5237600d42d6861d0bb6382c061875d00e622dc4858a7d07f232220e7c8a90a8e18742d68712837b1a540ad85ad0c3a001432090cb113206662b0808482b7053400286951dca056c0cc814d000a371c34a8ee526ae0fdc74a81bd006a46ec45b8a7d140a16843b141bd800a371c0a686951dca19042158899265624740b3cbb909e2059a0ccc14d000a1a54772819902b7056c01a91bb025624745dc8bcf18262e1c2268ab8825700146c38897025618ac10683728357461c71e4199829a001434a8ee51b8e064448e91bb006a4d5c6148c3717722f3c6098ba10dd2113435385a12482254479991d709ba29ec111882726be22da0c8c69d0009059e5dc8bcf089a0a120a6c0050d2a3b946e388dd0b5e26a46c391070576536c69e89cb0edd046ea8a87b8811f24b404740e18cba30c2047c97310ae041c12f4077811e41e45e1406f844622a4775402789d6255442d827710662804625401595e60cb2006c8e50842240a002c0150f2e0034002862f0b76009c47087fd00ee2a9c20085ab059e10cc37383510aa606cc18183fb00de03842cd888b138a1274829857881c322b434281470d6a16d44858a110cc64d64302406f91c22a9c2d5855308661b9c30b85991e8e287412482f6804f005400285bb0c5e00343cb862d0096009c303811b08661e7403783510aa6038435186a70dba185c12d8c4f03b2351c6bd406f802a16ec317806f0379046e0138005002a003408d83df04b5046e2dd81f10c2d009e002862d11aa1e5c025800f002a16ec3178631001a0d442a9802708661e74037861f021e10044068d7b0299043e2cd86ef0ef6087c2628de70e3a0c443388167147d03862cd862d0dde110c46a800f0c6203848eb89150ce20c3c1888a9d14b6046a037c62d08661bbc3ce88d50096003c46e87570b560c0c1fd806f028e1ad42da8513189e1edc2bc8ce314b901be18184330dde110c46a86170dda16644ed8a5d23ae42d43db86a302a2144c3304027800a0d442a987970c5a012c00a85bb001a22ac013859b00de0c9c1c7810f032210044068ffb1cf6066448582b705ba073c21a41918c3e18bc1fd8303098a0f7c10b410f800a18bc1fd8303002a16ec2cd844311aa1e5c00686170d4e043c200880d1cf612dc169882704aa245437b86f5153e2a7450989d913de172c1e781fd04ea0092087c3030c5e110c46a86e924820b548eb406f800a00343cb81ab0b55009e00287970c5a012c212802680a716d403740278f2e043c006400580a6001430a85d4800b1e5c006802700a601dc4708aa7032244840d9891f158e2f745ef8bbf172200143bc86e7294e0c0c53e85c51b3a349468c88811e8e081c7cf859912a61a2c5ec9393093a3afa0c8c797059e009a03bc7fd00ee093a09ecd190b822812048caf31cfe3e7c4a9868a80ab030c1284027802a247c5eb80270c2a2f52013c91f0f2e009c890880d049e00545eb859b001a01545ef8be10dde0b1c8d18a7b000a22dc3c08bd480ab448440680151ff61e3437d8e7b058e080c12184b70a2e226446e80550122247c5eb8be1177e2e442cd8303027a2f644518b77285e033c820413d972239ec25b82030d4e04f450e8edf09ba0cfa09ec59b1a4a34644f78f470b9636e40fe84030a0502463c6880d0df639ec28b88970c0e30bc29f4027801a1e5c00a81911d2a08fc1a8891f17ae2f845ee8bdf177e166c3bc8027172200148d18f4714f6293445b8e250c3217645bb4027802a2f5c55380270c0e214430c830716ed009e553888d112e0c4c1938bdf17c220bc00a8bd70b362f7456388d71d2a00ac5ec802717be2f74a538385154e2234189877917c200545eb8e9517aa1314669919911f623f4526813d08ea0f04aa140278ef220bc2cd8ac711ae29f453d80911b3a349452d8a051a2a47e43518af30622313c5bb826d0fca2f540938cc70ce2009a015c779105e235c35388cd09da13ac04894a7070a00ac07a91490ae6104c1878311153e092a048c8d714fa29ec52d8a051a2a47e448a844f08a20242183c3c5074218ea062c82f0ef2166c46b88b714fa2a0c6ce8d2514b628144408c991cfe0c941a383071b6203144d590a119550d1e19281af065b39fc34543258b3619c4a8842bd8cd6337412885c7053612fc01242b58a7e300c5ff8c0117f62fa43bc88fe847f1a1421287970eae064474a801506a24d5c48f8bd717ba2f7c5c88bbf000a2f644288779060622dc2cc910a83231e5c00681912242005411f891f17ae2f845ee80050b361ba48d18a7b04c62f5211fc797001a06ae5538795073d06463428425021f08f43ca868511ba24040c8886310de456406ac76d0e0a275a02ac385057a180c087882080a7005448f8bd6801b1e5c02a856900a623843fe800d120201dc342400d8c52238455385ab060200d43d180150b7618bc20082cf08661b9c890855303660fec17b859b1b7a259c44589e9001a45042aa899713b62714114867b079e09246dc8159020e417c4d8897680a701543148569002a16ec3188797001e18b402588d501aa203489083e91202154c1b1889511ba166c0d584330f3a1bbc0d6817312ce1ab44dd8a5d00a6))) (q (q (ReplayFast.packedGroup 6 0x109c298808c841b0e5c5c241fd96f60e5c5ca41d9818622d20cccdc70009054e3358662829f2eb45d98b8d16e62eac0678e00807716d432f866314224f3200cca110cbd005600a86070032052401d40a7814e001464188f905e9029e00283bd03ba361c44c80a70292225437186dd07c615dc239859520724bcc39e8261029e36420a4c0051b0e225c34a85db07c613440ec40ef915a00141d2913b08ba23048e98aff01de054c44e889f0bf23ce206bc695000a077406b83fd257103a602888990d2a00140cc90ca81c30d643a9403b923a00ea00cc23f002a247400c40518d2a55a40024019803200ee602861517e9006630380050d2a006444b888d0bb651a401d8bf507ba186c9b686e28077181c0028d29108207749798d3c80331a543038005220e240469e80d70ac216b46944015802a00ec074801901c2001470b8d8711ba223444c88cb132a4abc48e800511820e949e18ae7180a30dc6188ba100a2166c3778957131a281452f8d39132e2a740948c13077e092c5c380cf04da201c128820c82531a9c8a49143122903860028d871132029a00cc005002a385c01d8d8711ba22644ca80e90032166c05380352376247461880e114fa1df445b40a7800a10ac6fc403b800a00546c388990e4e04a400280151b0e237444688951196265470b80e9014e247419380351d362b9c6028bb9186e2f3c2cd803b0eea4b74050831d0186033c5c3862505d21e8494440a1889a1d0463589512166052437a86f70446028453c403b980a2fd461b8ae70e8222dc8898a7b0dea1bdc63590b304461e4401d92dd01432ac427980a1057e2492053c015123a029a094c005002a361c44c8727000a03a400a8e171b0e237400c80fd111a22544658995123a2b9c5dc8c13186e2f3c053844d0d4e0e2c09488b70eea064454f8915104e1da43b584dd04463b7c726828a8323396420990b31e223b7a094c38b0d4e11341808a7d14f634944ec89ef101255e468a8c6b033e0c940fe8915048206444fd883508061122053cba100ab21940418004802b00144b180148033247460240158fde247402a801901d200145738c05186e2354374824507ee4f0c61882171742092ca5380a714fa2a0c444859b0b3a367468c8a5b1102326446e86850d6a2bcc73f8953295e009400a8fe90251092e1cb8b870493077497883be842f0014060936311a60e742cd80c3040601444ab898d191e34e410b4245986e1ba446a8c0515ce23b41228ba10492029c2cb859b0d6a313c5c3875d17ea033c45b8a7d1b3a349468c8af31cfe39e40c2920884930e5c1ef8b86848b0014060936311a60e742cd80c3040601444ad875d147e283c10bc71f04a21f5c8654185830a19f202ac91d00aa4f0c74a83f7003203a45738c0518522ee46188c3711aa091401a8ba1294e0c0453e8a830b8a085c6ce8d1914b644b44408c99040e166c2ce8af310b252bc012868b11ba1a1435a8129080a0ea2122c0e9180a001421580c10b360ec4a3c4055923a03a45738c0518522ee461b88d500aa00d45d08301042e16743ae8bf5116e131453e8d9d1a4a34644408af31cfe254c4e68025002a06141d44217848a30a202ac6e901d23014002842b0182166c0068bcf0612256c507801f01060ec4574805521950036002800d1dc900660028963003203a410b891d27863a541fb800518524cec6098c31186e2354053838500a20a1c5fa421780320fdc10b80c1800a23743428640814f30145d08245186d006611f87ef0182092400c80e9123a00141c2805f180a4cec5d08c37014e1ba451f8a0f0eba2fd4262833084931fbc00c80e9123a301499d8ba1048a08fc61b424591aa1ba43ae8bf5116e1314121c1e714f908fe4b18004837b1f5c38d89fd121503f62cd8f04818303f400c80e9123a03020c8c1012291059e44383010e3a3e245ca415ba092197a060c0350eba22dc53d819f18d6345454189f714fa34646928d9d15ce30146148bb92676304c5d08bf50602131486f8e390b9642c40c180c90066030446b86a70482531c49f885708a60b3448a40c195ce23b4060867d179e081c201833281fb03a400c80350eba22dc53e8d9d01fa24746148c3717724cec46a82e08033001478c842b01d200641ce8313123a1d746028c29186e4cec5c78bf48033001478c842b01d2056c342800d123a4d5c3ae8c05185230dc99d816717ea1ba41d98cd2801b1a6c0028f19003200320adc0050106432a074c0050d2a03a46c3889702b618741d78afb08e60cea0adc00501d2361c44c815b029a371c3939137042d03a60ad80050d2a064470588ad00e603a40cdc61d0b5a176c1d783dd0db21b8c35d81dd1b324622074c61d1c1616b434a80052196234c0748561244d01ce00285471fe618742d68c2f0026091496788ad08f21a542ed8e0b075e01cc8328cfd0705064648e80051b8e06441fb81bd0299064648e8191029a00146e386951dca4d5c6148c37179e304c5d086e906061a9c2d0857301ea001434a8ee5179e0c0c6e39357186e30a4374895b14f6056c3ae88b7072e4afc5c38cfd0c56066a0c8c15b029a00146e386950c8210ac1a98191042f24740decc3718262fd447f8c3082b71a54002815b0b5a18742ed81bd09a20ebc0ecc473257106f60ad81bd123a001434a8ee5237600d42d6861d0bb6) (ReplayFast.packedGroup 6 0x154c18181b30802000c30b86270af21d4c11f800f0c5a1e1414980ef029a168435390930562046c2b984bb000101fe03f801500e616ac31483010006185c3ae823f001e18b43c288d501af03bc31580d681df10042dd873b280901fe00a862900e600d400285ab0802000c30b823f001e18b43c2829311aa00c403bc14d0d2a16843538ee5035900c646a86170af203fc18085bb0cca033c2cc8a051116463408d8a1d138a01fc226803100420cd414f827a801b1a9c2b94003801a01dc00180c7800a1e6c1904077800a10ac1d8840d1b562bb46858d4711320eec4854053800a0fe469e83330a7a08144a7404b9d2a18c420085ab0c3e16ec39d805b0c5a15e4219879d0ef62cac3e388d5019e470451f8a470b3e16742728cc9195e34e46d887b90f6e39e40f585410a1d000e0258005001a014c0018d590d2a187470585ad111a32842ed807701de37248a940778e2a128c6cc84d500d20a62029c00503ba0ce41de862521e241ac95c4003818e03bc001868500a5000e06380ef000a0e94456804b001a08fc0cb91931d2a012412d82fb00062e5423b8bff180630040fe8bc3294e0c0c53e8a8300ee367468c8c990b2e38946d884dd044617ec13386d304061c840de8cc48007001417d83a50182065c12d816705fe23040018013096616440fb847103621b7a001c005074a0bfc0e7859b11ae065c8c98e9500920bec413843b0006053c427830306220c3c5cd8abb17262e74262810f0fc61f941058a4d1b3a34941ad86710b8d082e2cd8e251b621384111885904ce1a2c10186711321073e00288e508360aa2001c59b000a0e940cb91931d2a22dc53e8a8314f6367464c8003039e30946138b9b1b62254411189291791073e0cb88b71506326453e8d9d0b36001417d802f039e031645b8a7d1a4a06bc53d859b11ae00144408951057a0314a5b8bca805f2e7c0178bf282cf166c46b91931d2a096c502895b13ea293453e8a3f141e22dc001814f02ce30945c08b9b25ea2fba0b3c85502ce073e5c98b9d198e36c41018223248d059e12d81af1cfe0c941cb878916f2289c2b3414f841a2e7a063c04b001a001411f819723263a5412d843f006a235c45b8a7d14f636746928d1518d6000c0e7859b018e28143eb8aad02ce053a0e7c8d7006a11dc60193f1175a30045bd8bc323763dcc1af8cf50985031e69280050b36281455691bb296e19ac12885c7098a031a0cbc005032e18b20c5c0130b2221e2060c1d508be123a054c00511ba26a440a8d470d1e36a2025c00d0f2a001402586950c3a16b405484da809700340e7800505f61e540538035059e22a4025825b01822b3c5ca847717fe300c5bd93f117d22eb418081b317861ba43c388b714fa29ec6ce8d19140a34546358e7f1ae6165c07d8f61216603d411183f504061c844a6871f122a1f5c0de86a325021b442ff40c1801a00140e7825b00960bec3ca80a7006a0b3c0608adb1766309c5c08aad17362fbc0679121179205a41288425089a235400680051152166c02886e5031640c489d40518f2a222c79989c500a1062e002800d02d2033c2cd85cb09721e5445486e50dee40c45618147002607540c540c1809600340e7800505f61e5405382cf018210fa0e7c00506720ef412940c184b603020cdc0dd0919062e067859b11ae00143ca844d02d2172c1928251098214141f0812f087603dc3b5885904461a2c859840304ea3f820b4c795141e286463589c521660146791822300a1051e2cd88b71bde29f4338866d1a323c8c71380e985460bf2060c03511ae166c06080e9028e2e4c0638bab06021c620a3c59b006a1e1c13184c514fa367469282ad10122bcc66b85c7298e19c41ad40e9976e2e7ca638bf281833f343748bf30f0e00be262802e8097001400682fb0f2a029c16784010b761cec3c2804a814f0e941ef80491bad012e002800d059e18b446a804b00b616ac01a8629060244742a9844d0142165c2cd83fe81431e544ab8f330107323c111872300a3080c1fa400d800a01442158083001a361c44c8df8810718742d680e8801b014403980151676100421980c111ae0a4c316800f001a154c2dd86310c3e087c0878363126e096a039c005076210ac041801f219622641dd4051802a189c00285ab00a21c3c6c38e17132a232c46e800f0c5a0a4c2a98303014e16ec2cd807308661bbc4b3888b04aa046c52e89c50d561ab413c827704ea102442b820b1fa501ce02880a7002a00144ca85531b0e237444688951c2e16ac0c5803500e60282053c61d029102862bc818b0c521e44181862d0c6216ec6a9825b0b36033c050831c80e700146c38625014d01460028963002a1004002800f0c5a0a4c46a8051028e16ec34a861d1c1616b403985db1dca035c0e78629096e154c351875d07ca2caa0a3c051002a1e14316800f080216ac313819b07be187c3ae85791b6a05a40a3419b802a18b446a8785001e10042d586270c520c0430f875d1b6a42540a3ca3f11ba051c65785131ef1014600a862d11aa003c20080050b56189c21980510b7609141d2805f0aa60c0c0cd4245802a01442dd84330c5a235400784010b56189c31483010337187c6da821f147e23740a38caf190d014600286950c3a382c2d68051111a066a120c6f70c19085e1d286fb0f22510451c408d8dfa)) (q (ReplayFast.packedGroup 6 0x18c42dd85ab0af2033c311800f012218a448d862f060200d43c2862d080200c4454861f0e761e5400f859f0b3a165c2cd86b5015227240418553013e19ac2a88e790536105c5078a19015a32bc4e282b900420fd442d8223135e0d7c4878cea81071e547ad90b301062702054c0cf1a4a34641dc8e78813f1aa417d87950cbe198c2e98d93029627c40b6401f802e416200ac001006e00040298031002a096c017801f006a245c000883d11522e2caab8bf9019e098c53e879511620f6c6928f8710e244ec66881c50b9e4a94471854902a500560008053005e007c01a8917002e00045778bbd187629a45c58301019e00542cd8bf90f0e098c53e8d9d1a4a34645798e7f1cf20614713401f800200c412d802f006e3cf40008053122e005c0008aef18762e2caab8bf9072e033c3c38263003e29f45e98d250b9607142cb86b50d52027a018c001012200d405486230b5616ec2bc86170c521d0c3178031107a0bec3ca8fa910f6257439d859103b602ac8b58552815710640cd4031802e0c042dd86170b3215e42008665001e18b43c28031140a46344898e2e8153000401b800100a6024448b803500021994aab8bf9282228c41314091800201cc32740778002193a039c2fb074a0304410405f8d5205ac2e990a30aa1015602482fb0f2a3762029c917185900be00093b0802f000400b402b82de123200fc6e9116e29f46ce8d19110202447a340158c32033c38c400581ba004c0ea848a800718b4219879d0dde0952000c001018e0004890801f0002001402a8049005e00d40018753047e00549ab91bb00562b4c6068baf18222f147d68b9717d62df42268787116e29f453d8d9d1a32281468a8c6b1cfe35cc8598f6101f6088c055805f1ee603f467a80531ab243640c48895111a10ec5708c0e80bf02ac4ec8d9d000a23746ac8edd15e622042ce860c805f00142158aa71b56103457682c903aa351c9a58ad4805700ac35385a1047e4d5c00080050006007c02a8753002a0bec8dd805f0f2a01cc714802f09ba088c3b68fb5104e10ec0ea91d7250210f42c98d3d091901ce8dd803500e64e045e4407380e61ba45d980d7170101ce5db80d7170900be8dd80350b421d4c0068a05005e37aa02fce952a020c8a02ac05f000900be4e48a7d216608b445b402b8152000200fc015000a000417d8003074a007c02a823f26ae01cc74a91930a7e02a407e82b5005630946078bcb17e21a9c017831f00ee0c0c0da8166805f034c002402b803e005411f800100e6000c00280a9056a03f429f91931d2a01549ab83a500564ca40da882f09fa034c017402b803e005411f800100e6000c00280a9056a03f429f91931d2a01549ab83a500562b4c6068c11178a2fac08787d7018a2e5c069c42b19a503164a880c5205228fc7db402b803e005411f800100e6000c00280a9056a03f429f91931d2a01549ab83a50d4e26cc5f98bc117de2b2c03b8aa7062622340154077856a03f474a82fb063e0c0c0b3817b23ad01ce00283a505f61e5463f800500e634f44098c9f120101ce624800480ab00141d2841b08ae33ea00fc005074a005400082fb0006356425e8cb51196225444c888d11ba4ad474a869501e6464c6508055063e007c6078bcb17e22e0c18183970fd50156002842b06d9007e17691931d2a0c7c11092470446007ca62882f295213f40a783030fd5007e3a9895914a632644cb8a83154222dc09480d2802b001400080030c2e0da4200862d0f0a235400a85bb0b32007c3148055086601cc39d85ab0602263469c90b10af2017e0ee83d30289015600186170b76000402a8004803f00542dd8001000a100417d83a500be10cc3298795068631fc00f810b1042007422f92490911017e00280030c2e000402ac3690c5a016c417807e802b000400283690c5a23543c280030c2e356444a888d11ca23742a985a10d4e0154314844d002a10cc3ca869d006a06b41188918802b1d0400a4055800a00046ac8899112a0da495a8196802b00040028369032d00060008003002a185c002805f0b76166411f862d0526235403b862901c210cc02a87910df600d46c38995111a23742a986a7089a245454f81f10321038646a8003002a185c00286ef1b0e265446e86a7035901de00a8001000a0e9403b84330f2250ac6c34077802a0014000896b0b5608fc149862d00be000c30b86ef00ee1a9c4ca85530606095203bc005000223746c3405f8002000c00a8617033218b430f805f086601dc02a86290b5600d4180814d0b421a9c4ca812b0aa615e43a980d7889a06aa03bc01508661bec3c88199000600141d28653042e22cc19f837918fe108c39a8049027e128c09b85de80bf0054313877f029a09340a44001802a06c431680d7000a01dc1d283550802000421986e707ee000c30b814d0b421a9c02f855301de16ac07089c681df18b446a800f0c4e10cc41683031e8e39b408d91d7149a13b413c827708a203ba0d8c19901ad03be4c5874680ef00540008433047e18b420080030c2e035c46a80150c4e20a437380770009035e00a80030c2e08fc00784010c4e0004219862d105216ec03fd1c50c3d003646b800c8003005403985ab000a01fc1d2805f0aa60c0c0d980030c2e1d74000823f001e1e1406b4001802a187c3ae80730b56001403f83a500be) (ReplayFast.packedGroup 6 0x3fca010c0010c9e0dc40488c35174a001c0108a4d19322a0c55094a7018a305c05180010d021ad482a80c717f1028e000801713b24dc461a86e717f24bd45c583c3028a06a479f8bbd07f2497421e830117a624541e8863d140900860008c3b01224dc43278371186a1b9c3bc8ba515de001c0f48b3f09ba034c01d80e101de028c54f8a9d1486269c0108e7f294e1ab45fc92f509fe2e2c38e83c3028a06a479f87e3177a0fe492e843d06021fb45e940ef8002187415f8c9b22763dd45de40a38ef22cfc11180d701c203bc4e48a7d01450386000877901c1028e0008779167e1b9c57787d117f24bd42708b8b078605140d48f3f177a0fe492e843d1db206245e9897b0146201a01dc61d0d021ad406c9055111a22b401d40ef80022cfc11180d700420386a4b8bf881af005c00086ad122a10f4228845517a62ef418d88ad1b9d008600080171b3a39fc68c86e715de1f4442b8bf909c210c4502897b00422d4c89887e303021e22069c001012251f461a401590c221cc43a85910029031e97a8b8a818b00043078bf8812300040298001018a001c1b8864f107a3cf43ca82fb1f52196c43d895d1002245c048859103b602ac5fc93e1182e1e1c30788b714f631ac9e58067877a019c79f40c5922e000453480c50f0e2fe2062c00106e2193c0398ba5000e03143eb80c7116e2fe430d8b8b03ba0ef4537836b00cd031e0008017174a2ef4180879514fa29ec6ce8a0518d61c7c2cb820307ea088c11d809f16be22a430e913b2aed03160008bbd06020bec3ca918110fa0d9c4138e49108a2fe432d914717a64f8406288b70c0e183c30d8c17171622a40fc40c5802e000453e8a7b140a345463589151ec21a8c07a85e7182e0c647f540b9a27602ea048c61d012102d6354830c814314cc3ea409f80022ef4464817b06bd025e36c90550dba13cc2c981db09aa41942f140918f2a16dc454883d1f0e22c41ed92a5227604542ff404b8f2a1f5c172883d230100ce04b80128063532489d40298d720f1a011c5910037076c055401585e6004a003c00106e2000401185bb000e00541c280350c3e096c304861700e2193a00ac001000e008c20080150e76193c00080170b76187c304861708661dec12d86070dce16ac31180291e7e051421e83f9027a272401880c31d22065419a810500362dac4e089bb016a323c4ad8b2f0b3618b435a8549085e19a2018d2891efe03d41b0862880530c0c1808553156a18a200fc3ef117e224c05c8ed4800f00040118401002a10cc37385bb0b56187c39d877b000e007c1c280350052165c2cc859b0c2e1ad44568c4f0af20e4c317804b05f615240608ff510c200c440087ff06ca3fcc8dc4031915a1ad443c8437022e1f12014c01721c1007e00084330ef61b9c311863110aa007c2cf859d006200cc102885b0122081c01486770f1d0246208867921b900ce7c28cc68063000400b88550c62188c00f859b0b32185c35a859d0b3e165c3bd86e7019e170c2bc83751eee18a4018871d0c9e323ca3181dd152a164436e88f70aa20fe420382f90336154a018c017019e03443f987f10f1200944b98881044e27245af835f034a041a00fc0170ef61b9c0198ddf00b2256c849801f13ea293433b8a3f0fe603246868cc7040a00da003c0010ef61b9c2dd8889060218a418185530c46001c6fb8d310fae003c101891b0c5e115c79f8030800f000418086290b76188c06180cf0af2001c8e58f7f0c2d018600b822e8053167c4a980290d16173c69694ba80b3104433c80d1211100de02c868b141621642c684bb09c2141a011c023000200da011c0010046014a027c16512ba013a011c02f002a018448b800123262fe4aab86150c9e008c45b81c9070a00d4038c1dd21ce0efa011c001186a1b9c30a8aef14fa2a0c6ce8d19006627dcaa08dfb0b36167c2ce8205040e1ad442c894b00e22e2c01194630b121442038c0010b362bbc0678933241215340c24061a32614fc48b800127722fe4aab8c35182e1b9c0198a1d149a37d44868b328067005c0f3403185f60e94060924710c208e40c54015800200c42dd85ab0802005401986250e760f7c31483010c9e0ef40918252806700c42dd861703e200040188623002a00cc30f873b1e7a00d431484a700021e542d58301107a188c0ee82fb077a3cfc0a28fdd07360dec43d80dd00e216242a98043008a27244fa835f0a12088c26e8060806700cc04880348067000400b80310f0a003c2dd86170b3216ac2008623002a1cec04886290602246c525862f0cde077417d83bd1e7e05141c6837b24ba02842a94031800200dc00080c50062005401988a9107a1e5445883db024100ce48b8001002e00bc04f8031002a049460b8c2d27723cf45de830117f2555c3c382631bfe29f45418d9d1a4a34648488a0513ee172c37580d1019200cc012820721360a9c3924031800200c4062c615122e2fe2018c015005e00c448b8001002e18944548c2d14d21e541ef810d177a2fe401e94c701531ad42da85fe813f020c1504031922e00040178a692772000401887c9010701cc01a40318002005c616955717f21e1c1218262802b000401888a9002a188c20085ab0b7615e40418703107a187c79e80350c521e541ed8a0910e2334411191a70aa602a44e490b28107096c0008017002a)))) (q (q (q (ReplayFast.packedGroup 6 0xc0c07d84c310ae169c25d8185033226ec779805284cb00242a981490b5601144e486291ec203d420380070c3a0bec219840103ba06a41de90551e7e23ac13486bb12ba01d212ec009029216ac0228a4d000e18742d682fb080210cc37383c3018a0e9461784dd10c21d5411192470146080c12e8a4880cf019c13282a98012025c30b80070d0216bc2d582fb0f2a01cc31482a30aa602d472490a91df621ec0858591055e0374863801285470c043ca82fb0292011422689c906be0d84646822301ea15e41fa862b0352538c875928884cb019c004879d0866025c30b862d000e16ac2008631018e154c0088579047218a418080ff04ca168c30f875305a21b0452a89110d5e27444ea4265801210cc30b878503f2187a11cc00700221a042d780b505f6025c22b83a5091208e46b782a3248d08e618d80b50d5208e411a8013148209f40b640c78012185c2d584010292011452682d10c3d025e003809701ad019e00386810b5e00242a480c704ca0a6430b8553008610cc41e8703001205242d580451392001c3ca8073161618a4a278066808700240a485ab0aa601145268a1d0c2e100400386e70086187c40084e716661d544868223054e18a434f806780ce15e2021c00908021b9c0a485ab008a293430b94cf143a27d44e483030c62001c17d861f09ce2ccc3aa8827121e243411188790b120a9c3148f610d3e275407a8579097618ac6c880430a150a9e17d83a51fe63d3c923837909120304151c11d24910a7e7dc8190853315241a24023907a0bec3ca8fa910f6008c4ae42658d020382015d22f05f2105c01540d98012185c2d084010dce001c00882fb0af21d4c30f91630326209c31484570121025e45480070c3a1a0435a80d9012e02a2063c61d0b5a1a0406b86b5018e152436e88a90cc609942ff4293863622b44c788c12a8501465218e1f0e3e1c743c78205097625ec218818a802f005c028411b802e046a013c017004d043e00b810e82c7005c0b141c3802e070a145c017130d03b600b80ec8227005c21c40018002044a144c0170d4901d600b8074839300040e44269800209a2143c0010ccd0a1600087c88507000440140b3802e02ca100c0170401064e00b819284db005c8434267802e20220b9c01702e5098e000831884c3005c8fc425f802e125a12ac00128f907a600081e8816f000405b42518002182a127c0170f05092e00b8dbc848b00042de4243802e475a0f6c01703d9071600081c4847f005c6ef42318002555a117c001277108b600b9578845700048dc421f800229a210bc01706ad083600095408417005c52541fd800235720fcc017050d07de00b86c483cf000442641cf802e1bb20dec017189506d60009370836700041b841b1802e19ea0d6c00127e906ae00093e0834b0004a0841a1802e44420cdc0172225066600b9092832f00048604195802e3e9a0c8c01712ad062e00b8966830b005c4ad4181802e28120bdc0171c5105be0008aee82cf005c3224165802e190a0a7c0011875053600b8914829700045de41498002188a09fc001174904f60008b8a826f0004604412b800230fa094c001186904960008bf88247000460b4115802e0f5a086c017079d042e0008822820f00046164105802e1ee2079c0170f6d03be00b88f681a700045e940c78b5a1524069804f01ba1afc06340538fe6102a004c0010012014a00fc01f07da421476b40e18d5216bc02780d307ce032a06bc6810c3a00ec35a86dd0db241540ed85911b3213e45a185e281a723a4069804f24ba22fc1f88289016201b4299868d0195034e35486890ffe0e62063c5310cd102e61d28ff31f4a1222048c8790466164c147925d1b1900c6307809c804318744ae869703b6106401886dc8013245c00440198c3a22b418d88c1017100460a281a924b900260008091000e2e9461a83710c9e0084008861d17f200245268a55193234644e88a8325ea2e2c1e181451e7e2ef41fc843d06023a1c19a80f501864a22004c001000e02440088019186a1b9c3bc800910762d8459f84dd045203145de40198b5a1a042a486b5003200ea004c001000e00445fc8091186a1de43738d0d0f4624745d280d713b2034c54f8e59134e031c97a8b3f171600241e1814503523cfc5de83f924ba10f47438bd303423ae206bc001002e18743738aef139229f497a8b8b078605140d48f3f177a0fe492e843d06023a1c5e9835f01ea089c94480c3066a26ec67f80d712b5034e0008017000e00445fc8091186a1de43738d0d0f4624745d28aef1a32276406980c713a22a1c97a8b8b078605140d48bbd07f24974180833317a6281410280d791063ae2069c779167e088c06b8008818f000468c8d9d000e00445fc8091186a1de43738d0d0c3a1e8c48e8ba5104e243c0638d13044600240518bbd060203ec7438b8b01ea051477492888147001c17d83a5078603149238a1104062a048288cc48013005c3e880a31a06002473983010455031e00084dd0e9a03149858bbc818b187445680bb22760a0c97840a38002005c68c8d9d0dce1de457787930fa2299c2188a0524a225ec10287f7198900460008091186a1b9c3bc8aef000e305c06980c5294e2a0c53d8c9918d6067c88d94cf1a263b7c486890f044616bc34085490be217ac07a88890b4627545de8011068a) (ReplayFast.packedGroup 6 0x94004807700861aa437e87fb009e0df406e8021156621843ad80b50d0602342a84043892a1e6c021925d0d0e206c05640298f02185445b4025805200940a486310b5610cc2dd85530606011450e8a4d153a01dc30f80570c2e166430484e721be016405b862d00b61e743778d07023606141618275141e233c03e8788816f16ec30b8599029216ac0228a1d0012187c304843303c21a8c86f89c9080e0c0c48880b70af217d450b866b0dba075405cc79b002902de2a485bb0c3e18242cc8631016e18a44ea86f109721e6c79f83ab041600540db8152816f0e9c047c79b05f6030400a4057829216ac2a98045153a272420383030b7610cc00485e500ae18b402d879d0dde023c0a680b70af2033c19a89c11376297c67f810501e6093c21640b78b6a1ad40ee86251eee1b74314855121661e6c17c8223077a15ea047c5b50d6a052420383030c62113c22684510c52313c2bc80cf066a201c4e089bb137e16742cf8a5f19fe2a4c144810501e603bc28a82790cf2183202bc5bb0b6a1ad42f280090b56154c30f8149008a29344be8407060610cc318870f10aa1e8c37e87fb0a9202dc05c808f0af2033c19a89bb138626fc67f8d39152606c4819815104e6198c3e6866b0aa2209c84485cf01de0a6c442859d0982015c3fa817914c604cc096897103ee141476c8108811f00243fd8625011d02e63fd86b5089a18a4028868708cd02de00487fb0c0e096c047cf770f3646041de8268804b00a4047853f122e05bc09f8129026e0494091822f01a609543c088b714fa2a0c53d8d251a3227647a389f7033e40947cf86f10de6078448880b9080619f401280b681733e7c181816f1b72063c14e810c811f01dc0178009011e00a448b8129026e049406981b5029e1bbc3c08615060622dc53e8a831a3232643a882230d6a1e6c17d80ab03ba18941de86dd0af61542055c049027a322c1354051915a15242da86b50532197c50885330c0a04640288116811f00242a480290f3647a2014c02900ed01e60948125024606d41d1814e80eb019463980338f360b12014c00901ae01d403c8553029216ac2198617008a272454e8681006600a4314862d0f86513c35190550af101e600480d7122e04a4092812304aa1e0430788b7150632647128029029d01d634080e10085019e34085af0b221adc8bf865f1036149431f405190c20aaa021c2fb092a4974380881b03b615bc05540298f36125434085af0dfa152400a8029118900ce17d879b092a1a041d2802303ba076c39f40238ade3fcc24740158ff60052010c04f156623a43e687cb04b210dc1478531083200ca006c00d08d61e6c3fd8021099e02c2010c79b0ff6383416280f0803f16b43108575162e54e2006c79b11d21bf43fd8ffd058a133c26888c502c2520a004c021001216ac2008149000e2154021874100ee01cc02886290aa60c04011801f002218b43c282a90c2e15e42d080ff04da0644006890f08aa114c52f861119621e2c28d807914ad010e010800908020dfc219402180ee00242d580070366019c01080430c2e014403a86290602154c2d084010292012c01180110c5a1e142bc826d053e06444878455040e081452f810504f6146c6584075836601cc01040518012010c30b80730c5200242d582a3000d010e00480430aa6007e003854701ba22a430e85ad0f2a01cc00885b700a2007c2ff86930d2e135483285de80a31e5417d913b017636ea021c009029216ac02289c91152001c30e85ad0f2a01cc3148f61216603d411185ff07ea44ec83e8d670679008600480210f3a100421986e70366019c00380430c2e1a9c2d080c70aa600440d3857880870024010879d0c5a003c20084330dce06cc03385ab029218c400380430aa600442bc80190c520c0403a866b245e0a6c30f805114ba2a4c418821701e603bc28c84110d1626ac8508c9d08aa068a028c9bf1de6014203ac0070c3a41dc06e80070c3a41dc00880090b56006431483010b5a0bec31684010292007c89d86bd01761b8c04781db00ea02e444680eb03dd02e605c8a2d021502e6157947f01720fb203ac075000d02ee2c98658811f18740088019003e44ec371832f08fa023c02940b982e202c2047c2fb07f2120492382031d26464200fd0770dba1b640ed81d50b26004c92e806d0502007a00cc01908ae0a4c277943480eb158492e405387da3fb48174043801205242d58045149a389426e8db104462a744e483030bca100437386310c3e525c270802b0c5211340298ed90f86044c356808e8057001c30e82fb078622b41d280490176491c89d86bb08ba3fbc05c82208043002421981b300ce052400382fb0042185c353802b002203644ae81db083212443a983a503260aca015c0670012185c2d086a70f46100437385ab029218c42a98303008a101c1258185031629344da8a3f151a26ec4ed94cf1996081c102802b0cd603bc0b381650fe205540ac89a309360a2c3458b6106ba187a015c009029216ac2a98045143a185c03380430c3e164424c809c804306cc17d80070c3a01d4010808b01ba02444309147005631e2045c08b107e08ca03ac009000e06cc30f82fb0866019c2d58401029218c42a9840704ba18a4029857903520ef4a718f3f04ca09a43b2913300e9014e02289c9216608a43738a4d1a1a)) (q (ReplayFast.packedGroup 6 0x53c0208db10602088c0a583a504dd000e2f292530c3a0bc43cd801105f6007c83b85b32ad6037400d80b109f23fb46cf9188800301dc0008553029216ac0228a1d0866000c04380210012075430f802d0c2e1a9c2d084e7026202742f985bb0c0e1d4c07a84d305f623ac019402d83aa1af401680430c4a518c08886dd0b260bec4758286805b1af40ea80870c3a0132000c077005e000c0ea808900420024387803d0606015c48b816f025204dc2cd81250f02016c01486150336048c53e86e50de61bbc35e8d25029e0c943fd802d027a228c31281110dba17f40008a11007213e2016c02914fa3464067802d0e220cd426080e880af075404389170252049402d812304c61af4026c4d30dba1a5c91782f90067206c3cd88c50dfa4292001c04d0aa601dc00480210b5605242038303086600cc2dd866f0f36000a021c5bb029215e412d908a8067002401085ab0c3e05240228a1d0866010c30b86a70b42139c04e85f30c0e01643a980f50d2e206c3cd80332512133c06d4043801200842d5807b0c3a16b40a48407060610cc81785db0b6641dc06184d109f214d419a8043138226ec4df862d001e1e7452f8a930dde2544079863701dd000e00a862d001e1e7400186ef14b101360108009122e04fc09480d3024a0c0c3c0807700b6048c02b8009009a01dc03dc79b003f187491782f90d2e206c00a887d10ea3c74852801f0daa4614171804921fe09aa00fd22f003e404c267887d1e3a1e843638d990bf901d634b8cbe809b0084026806f922e017e0948123024a016e3c0860f0136027202cc753093216443199054809b01dc01780210012245c09480d3024a0c0c3c0804d00af04dc0cd86ef0172053a026c129024a1e0418185ad0c3a40bc2ed85b320ee030c6cc84d10a6a004c02182f3029e0134024813d25ea29f45418d1919320cdc6d8879b2a7501362d680748087004c37e87fb10c250643e7888d051a1ef201ec91701a5008600480210086052401e805f094d00f602185ab02920024010878d0aa60c0c203806f033a187c01e866b0d021a1c2dd881b009a185c3048fbb0b32032406880770292154c20383030c62009402d862d01de2a4c5468a13032a062c67f807d048101362a88149008a2724454804d0da2246c43e82f90c5d00f603786b900860524010803d0af2015c0568021008600f42bc806f00ae002403b86b9004a016202bc6b9029216ac2a980451392101c18180090f1a1bec45485b5009a18742dd80cf12360cd431789bb004a01cc0ea8cff0dbe18a475c8593089a05441ea94770cc101362da8c2f01521074314403d80860084037807700121bec3c6803d00f6074c02686b9011205242d58553008a2724012809f0cfe18a42c990b3044602dc43180bb111a015a05dc6630cbe057c0db939b241601b205bc78d1dd61db4446815a815b246c31781d50ee101be0218553001200843c6806f0d0e206c854807680df00847248043029216ac02289c900121e3437d80ad0af201bc31488b9016e004a037d44f216601bc30b40b7829216ac02289c900121e3437d8ac30c2e513c18b8628815b010c30f80211c9205242d58045143a2724004878d0df600f4026861700f616ec2cc8609015a004c45c86292166088c7da8eeb09ba4124446832b0bd502b62c886b70cfe01da021c0090042010c02f807680f71e342d783aa80cf08eca9f405f815a019c03d80b703aa1ae422d816b00be0704058831b023d02de3c68e49016e076c05d407b815a1e3437d81dd016e01ec341827f0aa101ee0b586b9016a19fc3308891228e01ea05bc78d1c9202dc05dc81b10e621d42c98294816f1a1c20c856f0449025624a925d0289019e354906f0b5e1a04033925d016a03747248094815b1e3405686fb158616d435a88a90d5240c4009816b016a19a434385512736206ca9740ad8b6a22a435486810c3a3b242ed4043805e00840218076809b41bc2d786810c5601942ee8f9318e6039410a403d8b6a22a4312803c808700240128043122e05bc09180d3009a04dc0f38125015a04f4039814b035605a485381fd034a101420184c10cf902b648b800900860094069804d026e079c117808c813f07742b783a721ce07fc1d388ab03ba15bc01186df1fe6478c435889f113201ec32f408d824a034c1818009004a053c091816f0f1a1c3c0398145029606ac1fc8a0d011a272450e809f1ec2437c111810307ea080c6dc89bb19fe254437a86f7089102361818d1913b208b41338db9021a24d414e91ec809b048c004878d0df641bc34081250c1e013409e8073118a052c0ed944f0ade273c4cb80590d461ae47958e490026137475040598d0241bc37d88c503b615bc17d85af0f1a015c44680e30cc6197c246815f0696434a02bc6fb118a1e34818801302be198429b807b22b61292026c6810b5e1e340ee905500ca0fcc639856f0d723e4c27b81f31f69010e00480250f1a1bec45486b50b6a245c06980730296010c4dd8c6b1ec242cc07a82230c0a3bac24a83f509e651dc724821b0422238c2a8866080870024039814b0f1a010c09b86fb158616d445482fb2062004c1c481d5027a0914713820307f212340268340807b319401e80a880871ad4454868120aa187481785b701521b74a0e81db1c6500963c686750ff621fc0fa8f928043) (ReplayFast.packedGroup 6 0x41c09b877900ee06cc48e839d00e204f430c88b714fa36740168231249900b60008a83193227dc53e8d251b3a29ec1ce8071027a041c09486e702de00ac2cd81af04c206041888125038a083468680cd054a00da015c00d0fae041c09486e702de049410682a5004206d40f48b3f09c2078c0fb899904110086000839d0041009600081fb073a03043eb82e705c9008614b8050803f058c345401b800216b430e8a35185e006c7f9845d0d7641dc9c191530d26084c806401b800207ec1ce88ad0b5a187451a847905b201ac2b0915308fa44ea00ac0010c3a16b451a8019002a01dc0d983b107920bec00b8765248e0b7c160913b114a3e2a00cc0010432083c91783d8802f000417d83c9076218742d694d3081a33cc2c986930ac20d240ea907710f24614923401580ee000430e85ad185e22b418988c1010a44ec00986930b1e1b62008c0010762077c2a48011112604d4042852b23a1004600085490762077c17d88a1164e416c123853323a2242492340078a92001a006c327000300040d94009816a0a6400940078b6a095a000c001000e0a1400a84a6800f001c0418000800f000401a8385002a16ac0068579072618bc17d8007011e12543cd87a5103608ac0ed8ff31bd21242003c0150b5600040068579072618bc00486170866052401a84010c3e1d4c3bd80070c5a0b4447f8a4d047201144274007880200041c2803505f6030430b85ab0292218400380450aa6115c00887ff0121001e273877b000e000401a8a1d149a027468985af0d02088c14c82a6801b003403b4015805e00041cb82a1001a005a008c45701bd003617d8001006a3cfc0a281dd1fe637a42c8879b000e18ac9fb86e3226621e2004c00d00ee16ac0008035070a01c42bc82fb018200643cd808f092a0024008804904b616ecaa38f0f019e44ec009806d002a16442a8917e803316ac0008385006a01c42198149000e100400c884f0c3e01143bd8a4d003618b47128db109ba088c015401b800200d41c280710b56001c30f843308021dec37381490032213c0228a4d1a1a101c181809705f603043188861018a13745b08d7f1a26243c11180a3147e33fc0c281b1206607ac441400d805e00041c2800d006a01c41cb8017922e04f2008c79b13a6230a006c2a10505002611a865680071e04059400180ee007c0068003004200243878001002205242d585790b76185c20f8628802319940088917122204fc0918137027a052c18080ff019e38ec05e8ef50cda28744cb8d25150a06940e4825f0a0a011a000c001012a0022000c01f001a000c0108017000201da00bc6650036005c0a4401b8cca46ec00d40018002007c0108003001a002417d878d077a08dc79f843d028a0fe401291bb01fa1d0401681490c6216ac30f85530b76185c31483810c5a01143378609141a272450e8a9d065242cc26f814d0dee0b2c492402d8a7e245c09b808d027d007e03b80730001005e2a985ab0af2422c2dd400d80ee0024006817d001200040018073003e005c8dd80030ea6008400dc9170035007e837878d0df618ac32d8145176a2312008c011122e04fc180814a803706ac008400d801200040018021001a1d4c724906f0f1a1bec039865b05f6231443d869703b616440098633003608ec36e91bb1f6a175c2f08add087a004400bc5ab0aa6185c15186288023245c091813d1572052a006ce490f1a0034448809300ca44ba006ce490f1a1bec3b4800d0b0218ca006c62b03ba47cc477800d0b220ed487f4003800601da006c78d0df601d436e4003801200040108003001a004400b85bb0af2096c0a485ab211605f42a94017804200040178009001a05f4004800d0d7a07540ce800311521e3437d870f004a245c0b780d3024a04dc0a7801f103605dc016813d00e606ac0a580cf0c2a166c181846f002e05a437a86f70b92172c0a3866b0a0a456c097876b01ee088c42d90b31326273c0e58de4805b1af4043878d115218948f9812110c60f6a00fc009001a1e340018917024a04dc30a859b01a60c0c012814f02de1d04008813d019e007c4e48a9d00e63ea417d81ab0296209c743835f002e05a40a680f704461bd437b85c90c6a02ac49289bb04ee33fc08a401f819e349468c85cb23361c42008c0870f1a4b74090400d8f1a0dbc45486fb0019000e3c6836f11521bec001800da062004a001c61d0b5a22a43c686fb03aa1af436e85ff245e01d40dd90fe800301dc00184330b56052400080210012004430b86a7001a16ec337861f0e52033c04a8578801b0044000800902fa0032008c0030b5600040108009002216ec04a857904b6033c00a817d017100560a490f5141e32bc2cd84330c6218b4007879d0dde01840c280f3081e104418280988023002400085ad0c3a00441788015005a1a5c00f402d8c3a16b41788011205e41dc2ed801301ba1344179912700364c440294003800601da00ac61d0b5a1fec4748861002a14bc2328afb0a523d5200ac6fd10c222ba001c02f0042000c037400d892a003417d925d003e1a5c0ed8c710029007e24a881b00da086c397401585f61e6c24a80130066164478f917e80070004004817d0005004635e81d50c3a134c36e90c51f39000e00080210012245c09481250f02000c09b859b005229f45418c99012a01243cd82fb002a))) (q (q (ReplayFast.packedGroup 6 0x49ad800500e6210c77d405f8d52013409d805f0cc5025e0018047012b00fc04440938082000c02380630366022e02b82fb000a076c4ae808a80c723a422c828f00c50006073800081230a5c000408181020002047c40d00010236164800081130eb4000408783f60002042c0f90001020e1e4800080fb0c2c000406380c6000203dc15d000100fe01f800080f30214000407595d20002039c8b5000101c681f800080df44a4000406da9f60002035d27b000101a6796800080cf2c9c00040659d82000202bcdab000101461ce8000809f0c4c000400d801a0822026c3150001011e20a800080830ec4000402f8766000200fc01f00ed002600086a9062a50fc027802f0aa21d6c06580090a560b5a018c6b5028500be000804f0522071c38591710ffe06e200fc1b30002000c20a83b30e89000e0d98077006200bc00f8003070a00e448b80368073000417d879507923cfc3a2927b0b263bec64f8e49037e19fa018c001003e000c1c28795008a0bec01880490592019c138887b10fa44ec41e8e49032e21a4688403782960e4409e4031805e000c1c28058805f01dc00f8027808e0142011c001007e010200fc077000200340018385122e05bc09480d3009a04f41c8814b0282041c3bc86e7024a186c01181370462007c091822f04aa009c01886a7143a2a6c0d080ed1b3a19b4187835a804f00041178123026e0bec06081fb027a049430d81290282041c373877902de0054015814f036a01e4013916103f229343f286a306220c3c692867f0cd6049a015c86112ba21e200fc001028204a40928023026e08c417d80c103f6041c3738313027a034c0b78855115a230489d802f0aca00ac2cd8039029e06d408787e50fc600dc6bf8db109c2088c9238203041a264451f8671003d00de2cd86e7149a294c692818113f20714188830f019a00da01cc86110f21f5c4ae90751bcd00ae0008313115a23040178129004604dc0a08107027a034c01c805500a6283c50a814f1992323c0158b2a8047000417d80c103f60c4c00d80850246004c47f814f10c21ffc43c401380020c4c042869301f20bbc00d82fb0182008c366806515fe004c29286610cbe0ddc446805680cb04748ae9207283a156433040278dce01a435786b100ca29346bf8b3f0446491c101829f198a0c441878a3f195e009a032cd9d19220192034c6e71cca13b42758065143a293454e85ed167e26040a640659b3a296c0c0871d01e60c4418780ae809b000448b80d30252000c1c281250f0201940a583090282041c37383c9009a0164091822f04aa05ec48681f880cb000448b812900060e1406981250f020f24124801d009a04dc091822f04aa00c43538a1d1442367469289f7193240940f68001001a0494094816f0282041c11886e701da0d6a030c001003a005418982f305f2017c2a8806d0ee200d424180130a4a1984769834c80bf1adc0ff405d800249eca698dab0eca0b8c822401d80020bec0ee874500461a0c93d40178002016417d85ad0c3a28d400c8017248e1d940c682c1003a0754269817e80b3000431281dd1e7e1d1402c81bf08da49ec2c9920f20d500ee2da861d0d0200ec83b8d990bb5016600084850e89015600088ad06262304017913b0492006c00a80550cd61a0c0ec8e7880ab000400a82fb0046015429286611da646d402bd18308f6336202acaf50001014e00082970531010e000905b0a6622742a482fb1d4a02843e582db0ffe08aa017c001115a550c45d4003922e034c00181b300ee010c0228001001a048c092860f02de041c3c388b714fa29ec6928c6b00a2052c184802f1ec204f408083c9026e08bc11881811c72172c4cf818312d1014600083130f2a08f495a82fb030e0352021c91700ee06cc0698003008e052c0228125009a041c3c388b714fa29ec6ce8c6b2166088c0008125020e1e1c454879507620d0c50492ed0406053c024804304a1013600086150c3604dc1e4813c808f092402a40418f2a0bec0538040808b00043c686fb10ca073410e83eb076e206a021c001007e0ec412940418002061c05f40338002416c29980330852017201ec001076200e42a486630cbe3b4c0af852b116900e6000875b041e1dca01ac1d50d721dc2001c077036600040a080028067000429981d6802b00041ce806903b61a1c16c856f1fe5002e0a08000800701dc0008015122e04a4069810702461b9c3bc800b02962474095802f027a0f241178003024900be3098aab289d002e0008917020e04a43bc86e7002a048c069816f073a00bc09b822f03ce22dc53e8a8314f634944f78a5b0302326468a819f04c20c44a6781b303f600d4005885b125a280c49e80330d4e06bc0a6883b105e1f442908157027100ce000812902461b9ca67816f125a002c50181e7045e00e414b8033035900e60da814f119e09dc0de403589d613244869000805f000448b810702521de400a812303660f2409e8613116e29f45418d9d1932017c0948779005e01e2019c6a30cfd00be00085af0d020a647f9839d06263cb44ae82d9005b00042a485af0d1214ac4b281e5069d005600a802d122e04a40698137005e00a60148124805f00340a58309020e04a4373813702de29f453d8d9d030231ac859822712a62664092820d1bf60a948fa402d8002005448b812901a6) (ReplayFast.packedGroup 5 0x1603b800b00ee00042008005000e000c00080470866017c0a2862d001e00342dd866f0b36000400485ba801b000402686070c3a187c30b877b11fd001e0008003000a001c2dd866f0866100400686170d4e2a6c30f400d8006000402085bb0b3619bc200800d06c6016400085bb0c3e096c11f400d8006000417d85bb0802009412480098c3e096c6f340078002001400386170d4e1684041843308021b9c00487530401002600082fb0082013c0438085018201a430f802b0ef6093431640078036010400b4005800a001c00080090f3a003c31686a9008e16ec2008433028a0054000800308661004373861f0e7601243bd8b2f147e33246578db101e6088c289806d0aa200c2003c0010aa60044314844d06c600142dd843308021b9c003862d001e1e740098617039e166452e8a9f02e6046c12180f3147e09d413c82770d5e233c4cd89ff001a443c39140138002000c00c80070f3a003c316804100220d8c31480050b7610cc20086e700b21ad430f873b00921dec8e0808d03322cbc27284e10b3e28fc6648caf1b623b64079822310b601b450085510a3e45fca4440078002004400285bb0866100400386170002000c8e5861e800f1524020809100b216d435a803100a6198c003803d0a6642141bb806b00de455a008c001000a10cc008800f0f3a00042dd84010026005603f861680270004028801d0af216ec20086e70c3e1cec3bd8e3500a90046028801d010e0054048895d004200d4030802a800b0014000803b0c2e020c2198553002618a41b180110c5a1e7400f87c3153e0bac30f401f8002006431685790c2e03fc20084330d5e1ac430f875305a2070c52a85a30b4a27440c491e68023000401d801308d61a042d7843308021524033861f0ef60104008889d008600cc3ff805c8027020c0288012802300042a480410b5e18a42a9840100f21a2429587ff01960044016815107f228fc67f8eb88033000431840038292000603b800300ca245c00081070f0e0492000c0010006019403b400180ee06cc0498029122e006409b80370b36087c0018047003e04f430c8107008200040448075024a1f5c8d240378032000c3548000805306cc02d8917025206cc031814f036a006409b8107003e00dc0148a7d1506367464c8b3f0446010417d924704060942031c00300bf018c02380410115016e001804701490136026807d00f21a4c0404019836601dc04b807700be245c0948003008e007c026804100f6023c03484570032049401b805b04c5017e03b8003000b011c2d7868100be1aa403e808f02da09f406e40018006011c00f804d0f2a022402082fb032e)) (q (ReplayFast.packedGroup 3 0x2e00385bb001619bc39d9011001a284c54980ef07f200143ca804105f61d1402b804903aa0234724887a80130004001800d0012001c2dd800b0cde166c303825b005e1cec00780c30b9a284c54980ef07f21d12007c02f03a205d479f845900b10036001804b000900260048076801701dc005800d0092001c002879500820bec046807110f6154401a8e48801b002c002802f0071002e002800b00921ad43ca804105f60234038887d10f6154472481d522b5002e35a802f03ba1894a3186dd0b26154403582f929c100260138004800f01dc0038047012a0012003c077000a1e5417d8023007e460443e859300b9) (ReplayFast.packedGroup 1 0x1b300ee001402280770006000400580010012185c00381f10b75002600180010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460513 : (runProg 6 (evenMask 217) (s2460513,get4 s2460513 0) p2460513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2741 := (m.upC 52 1 [54, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  intro h58 h59 h63 h64 h84 h100 h112 h122 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2783,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3665,Z840,Z840⟩,⟨Z1485,Z4117,Z1485,Z1485⟩,Z2220⟩,⟨⟨(R u71 Z308 71),(R u57 Z2924 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1032,Z3861,Z1032,Z1032⟩,Z1625,(R u112 Z2356 112)⟩,⟨⟨Z490,(R (R Z3205 u122 122) u128 128),Z490,Z490⟩,⟨(R u57 Z1220 57),Z3949,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1803,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z650 6),Z3437,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1373,Z4025,Z1373,Z1373⟩,(R u71 Z2002 71),Z2655⟩⟩,⟨⟨⟨Z35,Z2803,Z35,Z35⟩,⟨Z896,Z3721,Z896,Z896⟩,⟨Z1514,Z4137,Z1514,Z1514⟩,Z2253⟩,⟨⟨Z368,(R (R u121 Z2945 121) u122 122),Z368,Z368⟩,⟨(R u6 Z1067 6),Z3884,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1661,Z2380⟩,⟨⟨Z525,(R u64 (R u63 Z3273 63) 64),Z525,Z525⟩,⟨(R u121 Z1260 121),Z3967,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1875 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z697 7),Z3498,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1404,Z4059,Z1404,Z1404⟩,(R u57 Z2076 57),(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2836,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3776,Z937,Z937⟩,⟨Z1537,Z4165,Z1537,Z1537⟩,Z2292⟩,⟨⟨Z417,(R (R Z3099 u122 122) u128 128),Z417,Z417⟩,⟨(R u7 Z1113 7),Z3910,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1704,Z2421⟩,⟨⟨Z564,Z3333,Z564,Z564⟩,⟨Z1301,Z3987,Z1301,Z1301⟩,(R u6 Z1914 6),Z2594⟩,⟨⟨Z735,Z3568,Z735,Z735⟩,⟨Z1420,(R Z4078 u100 100),Z1420,Z1420⟩,Z2121,Z2730⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2886,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u84 Z993 84),Z3809,(R u84 Z993 84),(R u84 Z993 84)⟩,Z1571,Z2324⟩,⟨⟨Z457,(R u121 Z3136 121),Z457,Z457⟩,⟨(R u71 Z1155 71),Z3928,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1749,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z612,Z3385,Z612,Z612⟩,⟨(R Z1345 u59 59),Z4005,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1951 70),Z2628⟩,⟨⟨Z792,Z3596,Z792,Z792⟩,⟨Z1460,Z4097,Z1460,Z1460⟩,(R Z2168 u122 122),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2787,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z866 u20 20),Z3690,(R Z866 u20 20),(R Z866 u20 20)⟩,⟨Z1492,Z4121,Z1492,Z1492⟩,Z2225⟩,⟨⟨(R u71 Z312 71),(R u57 Z2928 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z3866,Z1039,Z1039⟩,(R Z1635 u128 128),Z2360⟩,⟨⟨Z500,(R Z3209 u122 122),Z500,Z500⟩,⟨(R u57 Z1229 57),Z3953,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1821,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z664 70),Z3445,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1378,Z4029,Z1378,Z1378⟩,Z2011,Z2664⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2807,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z916,Z3735,Z916,Z916⟩,⟨Z1519,Z4149,Z1519,Z1519⟩,(R u112 Z2261 112)⟩,⟨⟨(R u1 Z379 1),(R u121 Z3039 121),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3896,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1676 65),Z2395⟩,⟨⟨Z534,Z3317,Z534,Z534⟩,⟨Z1271,Z3971,Z1271,Z1271⟩,Z1884,Z2570⟩,⟨⟨(R u7 Z706 7),Z3505,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1408,Z4064,Z1408,Z1408⟩,(R u57 Z2083 57),Z2704⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2845,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z978 84),Z3783,(R u84 Z978 84),(R u84 Z978 84)⟩,Z1545,Z2301⟩,⟨⟨Z431,(R (R Z3104 u122 122) u128 128),Z431,Z431⟩,⟨(R u7 Z1127 7),Z3914,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1716,(R u112 Z2465 112)⟩,⟨⟨Z576,Z3341,Z576,Z576⟩,⟨Z1312,(R Z3991 u100 100),Z1312,Z1312⟩,(R u6 Z1923 6),Z2604⟩,⟨⟨(R Z761 u48 48),Z3574,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1431,Z4083,Z1431,Z1431⟩,(R Z2140 u58 58),Z2742⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2892,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z999 84),Z3823,(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1584 u127 127),Z2328⟩,⟨⟨Z466,(R u121 Z3149 121),Z466,Z466⟩,⟨(R Z1186 u20 20),Z3932,(R Z1186 u20 20),(R Z1186 u20 20)⟩,Z1758,(R u57 Z2493 57)⟩,⟨⟨Z619,Z3412,Z619,Z619⟩,⟨Z1350,Z4009,Z1350,Z1350⟩,(R u7 Z1967 7),Z2641⟩,⟨⟨(R u1 Z802 1),Z3616,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1468,(R Z4102 u100 100),Z1468,Z1468⟩,Z2188,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z875 84),Z3708,(R u84 Z875 84),(R u84 Z875 84)⟩,⟨Z1500,Z4127,Z1500,Z1500⟩,Z2232⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2937 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1048,Z3875,Z1048,Z1048⟩,(R Z1639 u128 128),Z2365⟩,⟨⟨Z507,(R u64 (R u63 Z3221 63) 64),Z507,Z507⟩,⟨(R u57 Z1235 57),Z3957,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1825,Z2545⟩,⟨⟨(R u70 Z673 70),Z3470,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1385,Z4050,Z1385,Z1385⟩,(R u112 Z2045 112),(R u84 Z2677 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2818,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3743,Z924,Z924⟩,⟨Z1525,Z4154,Z1525,Z1525⟩,(R Z2273 u100 100)⟩,⟨⟨(R u65 Z396 65),Z3052,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3900,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1684 65),(R u63 Z2401 63)⟩,⟨⟨Z552,Z3321,Z552,Z552⟩,⟨Z1283,Z3975,Z1283,Z1283⟩,Z1892,Z2579⟩,⟨⟨(R u71 Z720 71),Z3522,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u84 Z1412 84),Z4068,(R u84 Z1412 84),(R u84 Z1412 84)⟩,(R u121 Z2098 121),Z2713⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2857 u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u84 Z983 84),Z3789,(R u84 Z983 84),(R u84 Z983 84)⟩,(R u63 Z1550 63),Z2307⟩,⟨⟨Z440,(R u57 Z3111 57),Z440,Z440⟩,⟨(R u71 Z1139 71),Z3918,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,(R u112 Z2472 112)⟩,⟨⟨Z580,Z3372,Z580,Z580⟩,⟨(R Z1320 u122 122),Z3995,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1938 70),(R Z2616 u59 59)⟩,⟨⟨Z771,Z3579,Z771,Z771⟩,⟨Z1451,Z4087,Z1451,Z1451⟩,Z2150,Z2750⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2904,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z1003 84),Z3837,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1590,Z2336⟩,⟨⟨Z472,(R u64 Z3172 64),Z472,Z472⟩,⟨(R u84 Z1196 84),Z3936,(R u84 Z1196 84),(R u84 Z1196 84)⟩,Z1784,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3422,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1359,Z4016,Z1359,Z1359⟩,Z1979,Z2645⟩,⟨⟨Z814,Z3641,Z814,Z814⟩,⟨Z1477,(R Z4107 u100 100),Z1477,Z1477⟩,(R Z2195 u59 59),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z882 84),Z3715,(R u84 Z882 84),(R u84 Z882 84)⟩,⟨Z1510,Z4133,Z1510,Z1510⟩,Z2239⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2941 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z3880,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1650 1),(R u112 Z2369 112)⟩,⟨⟨Z519,(R u64 (R u63 Z3266 63) 64),Z519,Z519⟩,⟨(R u121 Z1252 121),Z3961,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1860,Z2557⟩,⟨⟨(R u70 Z679 70),Z3488,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1394,Z4054,Z1394,Z1394⟩,(R u57 Z2067 57),Z2684⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u63 Z2823 63),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z929 84),Z3757,(R u84 Z929 84),(R u84 Z929 84)⟩,⟨Z1532,Z4159,Z1532,Z1532⟩,Z2283⟩,⟨⟨(R u65 Z408 65),Z3086,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1102 70),Z3904,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1695,(R u112 Z2412 112)⟩,⟨⟨Z556,Z3325,Z556,Z556⟩,⟨(R Z1294 u58 58),Z3983,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1902 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3546,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u84 Z1416 84),Z4073,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u121 Z2106 121),Z2722⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z2867 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z988 84),Z3801,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1562,Z2315⟩,⟨⟨Z450,(R u63 (R u57 Z3118 57) 63),Z450,Z450⟩,⟨(R u71 Z1148 71),Z3922,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1744,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z599,Z3378,Z599,Z599⟩,⟨Z1330,Z4001,Z1330,Z1330⟩,(R u70 Z1946 70),(R Z2620 u59 59)⟩,⟨⟨(R u112 Z778 112),Z3591,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1456,Z4092,Z1456,Z1456⟩,Z2161,Z2754⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2909 u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z3854,Z1022,Z1022⟩,Z1615,Z2348⟩,⟨⟨Z478,Z3192,Z478,Z478⟩,⟨Z1204,Z3943,Z1204,Z1204⟩,(R Z1795 u100 100),Z2511⟩,⟨⟨(R u6 Z635 6),Z3428,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1369,(R Z4020 u100 100),Z1369,Z1369⟩,(R u71 Z1994 71),Z2649⟩,⟨⟨(R u65 Z828 65),Z3658,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1481,(R Z4111 u100 100),Z1481,Z1481⟩,Z2214,Z2779⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2784,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3670,Z845,Z845⟩,⟨Z1486,Z4118,Z1486,Z1486⟩,Z2221⟩,⟨⟨(R u71 Z309 71),(R u57 Z2925 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1034,Z3862,Z1034,Z1034⟩,Z1627,(R u112 Z2357 112)⟩,⟨⟨Z493,(R (R Z3206 u122 122) u128 128),Z493,Z493⟩,⟨(R u57 Z1223 57),Z3950,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1813,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z651 6),Z3439,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1374,Z4026,Z1374,Z1374⟩,(R u71 Z2003 71),Z2658⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2804,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3722,Z898,Z898⟩,⟨Z1516,Z4138,Z1516,Z1516⟩,(R u112 Z2255 112)⟩,⟨⟨(R u1 Z370 1),(R u121 Z3027 121),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3887,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z526,(R u64 Z3277 64),Z526,Z526⟩,⟨(R u121 Z1261 121),Z3968,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1879,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z701 7),Z3500,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1405,Z4060,Z1405,Z1405⟩,(R u57 Z2078 57),Z2700⟩⟩,⟨⟨⟨Z141,Z2838,Z141,Z141⟩,⟨Z939,Z3778,Z939,Z939⟩,(R u63 Z1538 63),Z2297⟩,⟨⟨Z421,(R (R Z3100 u122 122) u128 128),Z421,Z421⟩,⟨(R u7 Z1122 7),Z3911,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1705,(R Z2434 u127 127)⟩,⟨⟨Z565,Z3335,Z565,Z565⟩,⟨Z1303,Z3988,Z1303,Z1303⟩,(R u6 Z1915 6),Z2597⟩,⟨⟨Z739,Z3569,Z739,Z739⟩,⟨(R u84 Z1421 84),Z4079,(R u84 Z1421 84),(R u84 Z1421 84)⟩,Z2124,Z2733⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2888,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z995 84),Z3810,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1572,Z2325⟩,⟨⟨Z459,(R u121 Z3137 121),Z459,Z459⟩,⟨(R u71 Z1156 71),Z3929,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1751,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z613,Z3386,Z613,Z613⟩,⟨(R Z1346 u59 59),Z4006,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1952,Z2630⟩,⟨⟨(R u1 Z795 1),Z3599,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1462,Z4098,Z1462,Z1462⟩,(R Z2169 u122 122),Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2788,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z868 u20 20),Z3696,(R Z868 u20 20),(R Z868 u20 20)⟩,⟨Z1493,Z4123,Z1493,Z1493⟩,Z2226⟩,⟨⟨(R u71 Z313 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3868,Z1041,Z1041⟩,(R Z1636 u128 128),Z2361⟩,⟨⟨Z503,(R (R Z3210 u122 122) u128 128),Z503,Z503⟩,⟨(R u57 Z1231 57),Z3954,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1822,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z667 70),Z3446,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1379,Z4030,Z1379,Z1379⟩,Z2017,(R Z2672 u20 20)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2808 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z919 u20 20),Z3737,(R Z919 u20 20),(R Z919 u20 20)⟩,⟨Z1520,Z4150,Z1520,Z1520⟩,(R u112 Z2262 112)⟩,⟨⟨(R u1 Z383 1),(R u121 Z3040 121),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z3897,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1679 65),(R u63 Z2396 63)⟩,⟨⟨Z537,Z3318,Z537,Z537⟩,⟨Z1274,Z3972,Z1274,Z1274⟩,Z1886,Z2571⟩,⟨⟨Z709,Z3517,Z709,Z709⟩,⟨(R u84 Z1409 84),(R Z4065 u100 100),(R u84 Z1409 84),(R u84 Z1409 84)⟩,Z2086,Z2706⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2853 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z979 84),Z3784,(R u84 Z979 84),(R u84 Z979 84)⟩,Z1546,Z2302⟩,⟨⟨Z433,Z3105,Z433,Z433⟩,⟨(R u7 Z1129 7),(R Z3915 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,(R u112 Z2466 112)⟩,⟨⟨Z577,Z3351,Z577,Z577⟩,⟨(R Z1317 u122 122),(R Z3992 u100 100),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1924 6),Z2607⟩,⟨⟨(R Z763 u48 48),Z3575,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1434,Z4084,Z1434,Z1434⟩,(R Z2141 u58 58),Z2747⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2895,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z1000 84),Z3830,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1585 u127 127),Z2329⟩,⟨⟨Z468,(R u121 Z3150 121),Z468,Z468⟩,⟨Z1191,Z3933,Z1191,Z1191⟩,Z1760,(R u57 Z2496 57)⟩,⟨⟨Z622,Z3413,Z622,Z622⟩,⟨Z1353,Z4010,Z1353,Z1353⟩,(R u7 Z1973 7),Z2642⟩,⟨⟨(R u1 Z804 1),Z3619,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1471,(R Z4103 u100 100),Z1471,Z1471⟩,(R Z2191 u59 59),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3710,Z876,Z876⟩,⟨Z1505,Z4128,Z1505,Z1505⟩,Z2233⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2938 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1051 u69 69),Z3876,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,(R u112 Z2366 112)⟩,⟨⟨Z510,(R u63 Z3231 63),Z510,Z510⟩,⟨(R u121 Z1246 121),Z3958,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1852,Z2548⟩,⟨⟨(R u70 Z674 70),Z3471,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1387,(R Z4051 u100 100),Z1387,Z1387⟩,(R u112 Z2051 112),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2819,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z925 84),Z3746,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1526,Z4155,Z1526,Z1526⟩,Z2276⟩,⟨⟨(R u65 Z399 65),(R u64 Z3070 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3901,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1685 65),(R Z2404 u48 48)⟩,⟨⟨Z553,Z3322,Z553,Z553⟩,⟨(R Z1291 u58 58),Z3976,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1895,Z2583⟩,⟨⟨(R u71 Z721 71),Z3524,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1413,Z4070,Z1413,Z1413⟩,(R u121 Z2100 121),Z2716⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2858 u127 127),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u84 Z984 84),Z3791,(R u84 Z984 84),(R u84 Z984 84)⟩,(R u63 Z1552 63),Z2309⟩,⟨⟨Z442,(R u57 Z3112 57),Z442,Z442⟩,⟨(R u71 Z1142 71),Z3919,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1741 u100 100),(R u112 Z2474 112)⟩,⟨⟨Z586,Z3373,Z586,Z586⟩,⟨(R Z1321 u122 122),Z3996,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),Z2617⟩,⟨⟨(R u112 Z772 112),Z3581,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1452,Z4088,Z1452,Z1452⟩,Z2154,Z2751⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2906 u128 128),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3839,Z1004,Z1004⟩,(R u64 Z1597 64),Z2337⟩,⟨⟨Z473,(R u64 Z3173 64),Z473,Z473⟩,⟨Z1198,Z3940,Z1198,Z1198⟩,Z1786,(R u57 Z2503 57)⟩,⟨⟨(R Z630 u69 69),Z3424,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1360,Z4017,Z1360,Z1360⟩,(R u71 Z1988 71),Z2646⟩,⟨⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1478,(R Z4108 u100 100),Z1478,Z1478⟩,(R Z2196 u59 59),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2800,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z884 84),Z3716,(R u84 Z884 84),(R u84 Z884 84)⟩,⟨Z1511,Z4134,Z1511,Z1511⟩,Z2243⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2942 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z3881,Z1057,Z1057⟩,(R u1 Z1653 1),(R u112 Z2371 112)⟩,⟨⟨Z521,(R u64 (R u63 Z3268 63) 64),Z521,Z521⟩,⟨(R u121 Z1255 121),Z3962,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1866,Z2560⟩,⟨⟨Z682,Z3489,Z682,Z682⟩,⟨(R Z1400 u20 20),Z4056,(R Z1400 u20 20),(R Z1400 u20 20)⟩,(R u57 Z2070 57),(R u84 Z2686 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u63 Z2824 63),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z931 84),Z3763,(R u84 Z931 84),(R u84 Z931 84)⟩,⟨Z1533,Z4160,Z1533,Z1533⟩,Z2287⟩,⟨⟨(R u65 Z409 65),Z3087,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1103 70),Z3907,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1696,(R u112 Z2413 112)⟩,⟨⟨Z558,Z3327,Z558,Z558⟩,⟨(R Z1295 u58 58),Z3984,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1904 u69 69),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3563,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1417,Z4074,Z1417,Z1417⟩,(R u121 Z2107 121),Z2726⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z2868 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z989 84),Z3803,(R u84 Z989 84),(R u84 Z989 84)⟩,Z1563,Z2317⟩,⟨⟨Z451,(R u57 Z3122 57),Z451,Z451⟩,⟨(R u71 Z1150 71),Z3925,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1745 u100 100),(R u112 Z2483 112)⟩,⟨⟨(R Z601 u5 5),Z3380,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1334,Z4002,Z1334,Z1334⟩,(R u70 Z1947 70),Z2625⟩,⟨⟨(R u112 Z781 112),Z3593,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1457,Z4093,Z1457,Z1457⟩,(R Z2164 u122 122),Z2755⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z2910 u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z3858,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1616,(R Z2351 u48 48)⟩,⟨⟨Z480,Z3193,Z480,Z480⟩,⟨(R u84 Z1207 84),Z3944,(R u84 Z1207 84),(R u84 Z1207 84)⟩,(R Z1796 u100 100),(R u121 Z2516 121)⟩,⟨⟨(R u6 Z638 6),Z3432,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1370,Z4021,Z1370,Z1370⟩,(R u71 Z1997 71),Z2650⟩,⟨⟨(R u65 Z830 65),Z3660,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1482,Z4113,Z1482,Z1482⟩,Z2217,Z2780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2785,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3683,Z854,Z854⟩,⟨Z1487,Z4119,Z1487,Z1487⟩,Z2222⟩,⟨⟨(R u71 Z310 71),(R u57 Z2926 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1035,Z3863,Z1035,Z1035⟩,Z1630,(R u112 Z2358 112)⟩,⟨⟨Z495,(R (R Z3207 u122 122) u128 128),Z495,Z495⟩,⟨(R u57 Z1225 57),Z3951,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1815,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z653 6),Z3441,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1375,Z4027,Z1375,Z1375⟩,(R u71 Z2004 71),Z2659⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2805,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z909,Z3724,Z909,Z909⟩,⟨Z1517,Z4147,Z1517,Z1517⟩,(R u112 Z2256 112)⟩,⟨⟨(R u1 Z373 1),(R u121 Z3028 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3888,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),Z2393⟩,⟨⟨Z527,(R u64 Z3279 64),Z527,Z527⟩,⟨Z1263,Z3969,Z1263,Z1263⟩,Z1880,(R Z2567 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3501,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u84 Z1406 84),Z4061,(R u84 Z1406 84),(R u84 Z1406 84)⟩,(R u57 Z2080 57),Z2701⟩⟩,⟨⟨⟨(R Z162 u20 20),Z2839,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z942,Z3780,Z942,Z942⟩,(R u63 Z1541 63),Z2299⟩,⟨⟨Z424,(R (R Z3101 u122 122) u128 128),Z424,Z424⟩,⟨(R u7 Z1124 7),Z3912,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1707,(R u112 Z2462 112)⟩,⟨⟨Z568,Z3337,Z568,Z568⟩,⟨Z1306,Z3989,Z1306,Z1306⟩,(R u6 Z1918 6),Z2598⟩,⟨⟨Z745,Z3570,Z745,Z745⟩,⟨Z1424,Z4080,Z1424,Z1424⟩,Z2126,Z2736⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2889,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z996 84),Z3816,(R u84 Z996 84),(R u84 Z996 84)⟩,(R Z1582 u127 127),Z2326⟩,⟨⟨Z460,(R u121 Z3138 121),Z460,Z460⟩,⟨Z1158,Z3930,Z1158,Z1158⟩,Z1752,Z2488⟩,⟨⟨Z616,Z3390,Z616,Z616⟩,⟨(R Z1347 u59 59),Z4007,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1958,Z2633⟩,⟨⟨(R u1 Z798 1),Z3613,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1465,Z4099,Z1465,Z1465⟩,Z2170,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2790,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z872 84),Z3706,(R u84 Z872 84),(R u84 Z872 84)⟩,⟨Z1494,Z4125,Z1494,Z1494⟩,Z2227⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2935 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1043,Z3873,Z1043,Z1043⟩,(R Z1637 u128 128),Z2362⟩,⟨⟨Z504,(R u64 (R u63 Z3219 63) 64),Z504,Z504⟩,⟨(R u57 Z1232 57),(R Z3955 u100 100),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1823,Z2537⟩,⟨⟨(R u70 Z668 70),Z3467,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1381,Z4048,Z1381,Z1381⟩,(R Z2035 u48 48),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2811 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z921 u20 20),Z3739,(R Z921 u20 20),(R Z921 u20 20)⟩,⟨Z1522,Z4151,Z1522,Z1522⟩,Z2265⟩,⟨⟨(R u1 Z386 1),(R u121 Z3041 121),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3898,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1681 65),(R u63 Z2398 63)⟩,⟨⟨Z550,Z3319,Z550,Z550⟩,⟨Z1277,Z3973,Z1277,Z1277⟩,Z1889,Z2573⟩,⟨⟨(R u71 Z714 71),Z3519,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u84 Z1410 84),Z4066,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u121 Z2093 121),Z2707⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2854 u127 127),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z981 84),Z3786,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u63 Z1547 63),Z2304⟩,⟨⟨Z434,(R u63 (R u57 Z3106 57) 63),Z434,Z434⟩,⟨(R u7 Z1130 7),(R Z3916 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,(R u112 Z2468 112)⟩,⟨⟨Z578,Z3352,Z578,Z578⟩,⟨(R Z1318 u122 122),Z3993,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1925 6),Z2613⟩,⟨⟨Z768,Z3577,Z768,Z768⟩,⟨Z1439,Z4085,Z1439,Z1439⟩,(R Z2142 u58 58),Z2748⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2897,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z1001 84),Z3833,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R Z1586 u127 127),Z2334⟩,⟨⟨Z469,Z3158,Z469,Z469⟩,⟨Z1193,Z3934,Z1193,Z1193⟩,Z1763,(R u57 Z2497 57)⟩,⟨⟨Z625,Z3415,Z625,Z625⟩,⟨Z1354,Z4011,Z1354,Z1354⟩,(R u7 Z1974 7),Z2643⟩,⟨⟨(R u1 Z806 1),Z3620,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1475,(R Z4104 u100 100),Z1475,Z1475⟩,(R Z2193 u59 59),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3712,Z878,Z878⟩,⟨Z1508,Z4129,Z1508,Z1508⟩,Z2237⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2939 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1053 u69 69),Z3877,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),(R u112 Z2367 112)⟩,⟨⟨Z513,(R u63 (R Z3237 u59 59) 63),Z513,Z513⟩,⟨(R u121 Z1249 121),Z3959,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1855,Z2551⟩,⟨⟨(R u70 Z676 70),Z3473,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1388,Z4052,Z1388,Z1388⟩,(R Z2060 u100 100),(R u84 Z2680 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u63 Z2820 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z926 84),Z3749,(R u84 Z926 84),(R u84 Z926 84)⟩,⟨Z1528,Z4156,Z1528,Z1528⟩,Z2280⟩,⟨⟨(R u65 Z403 65),(R u64 Z3071 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1099 70),Z3902,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1687,(R u112 Z2409 112)⟩,⟨⟨Z554,Z3323,Z554,Z554⟩,⟨(R Z1292 u58 58),Z3979,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1900 u69 69),Z2586⟩,⟨⟨(R u71 Z723 71),Z3539,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1414,Z4071,Z1414,Z1414⟩,(R u121 Z2102 121),Z2719⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2859,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u84 Z986 84),Z3792,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u63 Z1553 63),Z2311⟩,⟨⟨Z443,(R u63 (R u57 Z3116 57) 63),Z443,Z443⟩,⟨(R u71 Z1144 71),Z3920,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1742 u100 100),(R u112 Z2476 112)⟩,⟨⟨Z590,Z3375,Z590,Z590⟩,⟨Z1322,Z3997,Z1322,Z1322⟩,(R u70 Z1941 70),(R Z2618 u59 59)⟩,⟨⟨(R u112 Z775 112),Z3582,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1453,(R Z4090 u100 100),Z1453,Z1453⟩,Z2156,Z2752⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z2907 u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1013,Z3840,Z1013,Z1013⟩,Z1608,Z2339⟩,⟨⟨Z474,(R u64 Z3174 64),Z474,Z474⟩,⟨(R u84 Z1200 84),Z3941,(R u84 Z1200 84),(R u84 Z1200 84)⟩,Z1789,(R u57 Z2505 57)⟩,⟨⟨(R Z631 u69 69),Z3425,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1365,Z4018,Z1365,Z1365⟩,(R u71 Z1991 71),Z2647⟩,⟨⟨(R u65 Z824 65),Z3653,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1479,(R Z4109 u100 100),Z1479,Z1479⟩,Z2198,Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2801,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z886 84),Z3718,(R u84 Z886 84),(R u84 Z886 84)⟩,⟨Z1512,Z4135,Z1512,Z1512⟩,(R u112 Z2250 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u121 Z2943 121),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z3882,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),Z2372⟩,⟨⟨Z522,(R u64 (R u63 Z3269 63) 64),Z522,Z522⟩,⟨(R u121 Z1257 121),Z3965,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1869,(R Z2562 u58 58)⟩,⟨⟨Z686,Z3491,Z686,Z686⟩,⟨Z1402,Z4057,Z1402,Z1402⟩,(R u57 Z2072 57),(R u84 Z2688 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2833,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z933 84),Z3774,(R u84 Z933 84),(R u84 Z933 84)⟩,⟨Z1534,Z4162,Z1534,Z1534⟩,Z2289⟩,⟨⟨(R u65 Z411 65),Z3088,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z3908,Z1105,Z1105⟩,Z1699,(R u112 Z2415 112)⟩,⟨⟨Z560,Z3328,Z560,Z560⟩,⟨Z1296,Z3985,Z1296,Z1296⟩,Z1905,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3564,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u84 Z1418 84),Z4075,(R u84 Z1418 84),(R u84 Z1418 84)⟩,(R u121 Z2109 121),Z2728⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u64 Z2870 64),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z990 84),Z3805,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1565,Z2320⟩,⟨⟨Z453,(R u57 Z3123 57),Z453,Z453⟩,⟨(R u71 Z1152 71),Z3926,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1746,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R Z602 u5 5),Z3382,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1336,Z4003,Z1336,Z1336⟩,(R u70 Z1949 70),Z2626⟩,⟨⟨(R u112 Z784 112),Z3594,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1458,Z4095,Z1458,Z1458⟩,(R Z2166 u122 122),Z2756⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z2911 u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),Z3859,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1619,(R Z2353 u48 48)⟩,⟨⟨Z481,Z3194,Z481,Z481⟩,⟨Z1213,Z3947,Z1213,Z1213⟩,(R Z1797 u100 100),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z641 6),Z3433,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1371,Z4022,Z1371,Z1371⟩,(R u71 Z1999 71),Z2652⟩,⟨⟨(R u65 Z832 65),Z3661,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1483,Z4114,Z1483,Z1483⟩,Z2218,Z2781⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z3689,Z863,Z863⟩,⟨Z1488,Z4120,Z1488,Z1488⟩,Z2223⟩,⟨⟨(R u71 Z311 71),(R u57 Z2927 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z3864,Z1037,Z1037⟩,Z1634,(R u112 Z2359 112)⟩,⟨⟨Z496,(R Z3208 u128 128),Z496,Z496⟩,⟨(R u57 Z1226 57),Z3952,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1820,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z661 70),Z3443,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1376,Z4028,Z1376,Z1376⟩,Z2005,Z2661⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z913,Z3733,Z913,Z913⟩,⟨Z1518,Z4148,Z1518,Z1518⟩,Z2259⟩,⟨⟨(R u1 Z376 1),(R u121 Z3029 121),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z3895,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1675 65),(R u63 Z2394 63)⟩,⟨⟨Z533,(R u64 (R Z3290 u48 48) 64),Z533,Z533⟩,⟨Z1269,Z3970,Z1269,Z1269⟩,Z1883,Z2568⟩,⟨⟨(R u7 Z704 7),Z3503,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1407,Z4063,Z1407,Z1407⟩,(R u57 Z2081 57),Z2703⟩⟩,⟨⟨⟨(R Z164 u20 20),Z2844,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z950,Z3782,Z950,Z950⟩,(R u63 Z1544 63),Z2300⟩,⟨⟨Z425,(R Z3102 u122 122),Z425,Z425⟩,⟨(R u7 Z1126 7),Z3913,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1710,(R u112 Z2463 112)⟩,⟨⟨Z574,Z3339,Z574,Z574⟩,⟨Z1307,Z3990,Z1307,Z1307⟩,(R u6 Z1920 6),Z2601⟩,⟨⟨Z751,Z3572,Z751,Z751⟩,⟨Z1428,Z4081,Z1428,Z1428⟩,(R Z2138 u58 58),Z2741⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2891,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z998 84),Z3817,(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z1583 u127 127),Z2327⟩,⟨⟨Z463,(R u121 Z3148 121),Z463,Z463⟩,⟨Z1163,Z3931,Z1163,Z1163⟩,Z1754,(R u57 Z2490 57)⟩,⟨⟨Z618,Z3408,Z618,Z618⟩,⟨(R Z1348 u59 59),Z4008,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1965 7),Z2639⟩,⟨⟨(R u1 Z800 1),Z3615,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1466,Z4100,Z1466,Z1466⟩,Z2183,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2791,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z873 84),Z3707,(R u84 Z873 84),(R u84 Z873 84)⟩,⟨Z1499,Z4126,Z1499,Z1499⟩,Z2231⟩,⟨⟨Z315,(R u121 Z2936 121),Z315,Z315⟩,⟨Z1045,Z3874,Z1045,Z1045⟩,(R Z1638 u128 128),Z2363⟩,⟨⟨Z506,(R u64 (R u63 Z3220 63) 64),Z506,Z506⟩,⟨(R u57 Z1234 57),(R Z3956 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1824,Z2541⟩,⟨⟨(R u70 Z670 70),Z3469,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1382,Z4049,Z1382,Z1382⟩,(R u112 Z2039 112),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2817 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z922 u20 20),Z3741,(R Z922 u20 20),(R Z922 u20 20)⟩,⟨Z1523,Z4153,Z1523,Z1523⟩,(R u112 Z2268 112)⟩,⟨⟨Z391,(R Z3050 u127 127),Z391,Z391⟩,⟨(R u70 Z1093 70),Z3899,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1682 65),(R u63 Z2399 63)⟩,⟨⟨Z551,Z3320,Z551,Z551⟩,⟨Z1281,Z3974,Z1281,Z1281⟩,Z1890,Z2577⟩,⟨⟨(R u71 Z717 71),Z3521,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1411,Z4067,Z1411,Z1411⟩,(R u121 Z2096 121),Z2710⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2856 u127 127),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u84 Z982 84),Z3787,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u63 Z1549 63),Z2306⟩,⟨⟨Z437,(R u57 Z3110 57),Z437,Z437⟩,⟨Z1132,Z3917,Z1132,Z1132⟩,Z1727,(R u112 Z2470 112)⟩,⟨⟨Z579,Z3359,Z579,Z579⟩,⟨(R Z1319 u122 122),Z3994,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1935 70),(R Z2615 u59 59)⟩,⟨⟨(R u112 Z769 112),Z3578,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1450,Z4086,Z1450,Z1450⟩,(R Z2143 u58 58),Z2749⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2901,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z1002 84),Z3835,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1587,Z2335⟩,⟨⟨Z471,(R u64 Z3160 64),Z471,Z471⟩,⟨(R u84 Z1194 84),Z3935,(R u84 Z1194 84),(R u84 Z1194 84)⟩,Z1783,(R u57 Z2499 57)⟩,⟨⟨(R Z627 u69 69),Z3417,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1355,Z4012,Z1355,Z1355⟩,(R u7 Z1976 7),Z2644⟩,⟨⟨(R u1 Z811 1),Z3627,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1476,(R Z4106 u100 100),Z1476,Z1476⟩,(R Z2194 u59 59),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2796,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3713,Z880,Z880⟩,⟨Z1509,Z4130,Z1509,Z1509⟩,Z2238⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2940 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1054 u69 69),Z3879,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1649 1),(R u112 Z2368 112)⟩,⟨⟨Z516,(R u64 (R u63 Z3265 63) 64),Z516,Z516⟩,⟨(R u121 Z1251 121),Z3960,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1857,Z2554⟩,⟨⟨(R u70 Z677 70),Z3481,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1391,Z4053,Z1391,Z1391⟩,Z2064,(R u84 Z2682 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u63 Z2821 63),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z928 84),Z3756,(R u84 Z928 84),(R u84 Z928 84)⟩,⟨Z1531,Z4158,Z1531,Z1531⟩,Z2281⟩,⟨⟨(R u65 Z405 65),(R (R Z3076 u58 58) u59 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z3903,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1693,(R u112 Z2410 112)⟩,⟨⟨Z555,Z3324,Z555,Z555⟩,⟨(R Z1293 u58 58),Z3980,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1901 u69 69),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3545,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u84 Z1415 84),Z4072,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u121 Z2104 121),Z2721⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u64 Z2861 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z987 84),Z3793,(R u84 Z987 84),(R u84 Z987 84)⟩,Z1561,Z2313⟩,⟨⟨Z448,(R u63 (R u57 Z3117 57) 63),Z448,Z448⟩,⟨(R u71 Z1146 71),Z3921,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1743 u100 100),(R u112 Z2479 112)⟩,⟨⟨Z596,Z3376,Z596,Z596⟩,⟨Z1328,Z3998,Z1328,Z1328⟩,(R u70 Z1944 70),(R Z2619 u59 59)⟩,⟨⟨Z777,Z3589,Z777,Z777⟩,⟨Z1454,Z4091,Z1454,Z1454⟩,Z2158,Z2753⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2908,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3841,Z1019,Z1019⟩,Z1614,Z2346⟩,⟨⟨Z477,(R Z3183 u58 58),Z477,Z477⟩,⟨(R u84 Z1202 84),Z3942,(R u84 Z1202 84),(R u84 Z1202 84)⟩,(R Z1794 u100 100),(R u57 Z2506 57)⟩,⟨⟨Z633,Z3427,Z633,Z633⟩,⟨Z1366,Z4019,Z1366,Z1366⟩,(R u71 Z1993 71),Z2648⟩,⟨⟨(R u65 Z826 65),Z3656,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1480,(R Z4110 u100 100),Z1480,Z1480⟩,Z2201,Z2777⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2802,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3719,Z889,Z889⟩,⟨Z1513,Z4136,Z1513,Z1513⟩,Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z3883,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1659 1),Z2374⟩,⟨⟨Z524,(R u64 (R u63 Z3271 63) 64),Z524,Z524⟩,⟨(R u121 Z1258 121),Z3966,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z1874 u5 5),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3495,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u84 Z1403 84),Z4058,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R u57 Z2074 57),(R u84 Z2691 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3775,Z935,Z935⟩,⟨Z1535,Z4163,Z1535,Z1535⟩,Z2291⟩,⟨⟨(R u65 Z412 65),Z3098,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1110,Z3909,Z1110,Z1110⟩,Z1701,Z2419⟩,⟨⟨Z562,Z3331,Z562,Z562⟩,⟨Z1300,Z3986,Z1300,Z1300⟩,(R u6 Z1912 6),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z732 71),Z3566,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u84 Z1419 84),Z4077,(R u84 Z1419 84),(R u84 Z1419 84)⟩,Z2117,Z2729⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z2874 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z992 84),Z3806,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1566,Z2323⟩,⟨⟨Z454,(R u57 Z3124 57),Z454,Z454⟩,⟨(R u71 Z1153 71),Z3927,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1748,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z610,Z3384,Z610,Z610⟩,⟨(R Z1344 u59 59),Z4004,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1950 70),Z2627⟩,⟨⟨Z786,Z3595,Z786,Z786⟩,⟨Z1459,Z4096,Z1459,Z1459⟩,(R Z2167 u122 122),Z2757⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u57 Z2923 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1031,Z3860,Z1031,Z1031⟩,Z1621,(R Z2355 u48 48)⟩,⟨⟨Z484,Z3204,Z484,Z484⟩,⟨Z1216,Z3948,Z1216,Z1216⟩,Z1801,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z642 6),Z3436,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1372,Z4023,Z1372,Z1372⟩,(R u71 Z2000 71),Z2653⟩,⟨⟨(R u65 Z835 65),Z3663,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1484,Z4116,Z1484,Z1484⟩,Z2219,Z2782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460513 ok2460513)
