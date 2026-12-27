import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3424567) (lf 286739) (lf 286739)) (lf 7449468971) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 50031738707987) (lf 3457383) (lf 50031738707987) (lf 50031738707987)) (lf 1396180759832051734) (lf 1080987069898670280) (lf 9298240007368015970476)) (node (node (lf 53328528777241) (lf 125355600674856) (lf 53328528777241) (lf 53328528777241)) (lf 7084401006900703232156) (lf 68725718605901) (lf 1007715)) (node (node (lf 127005338443943) (lf 126458199326806) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 1585320401457250336) (lf 3260675))) (node (node (node (lf 385055) (lf 3522881) (lf 385055) (lf 385055)) (lf 35737416622121) (lf 15906480331) (lf 131407546245291)) (node (node (lf 2214830107) (lf 3539313) (lf 2214830107) (lf 2214830107)) (lf 94905178115550791936065562) (lf 52232641470487) (lf 69826438291503)) (node (node (lf 3422871587) (lf 131953475846196) (lf 3422871587) (lf 3422871587)) (lf 69823216705583) (lf 1135028616763637916) (lf 1040503)) (node (node (lf 11342766217) (lf 138553498501216) (lf 11342766217) (lf 11342766217)) (lf 47834058006599) (lf 6913024067) (lf 3326221))) (node (node (node (lf 14161240211) (lf 3490127) (lf 14161240211) (lf 14161240211)) (lf 1080961229026328744) (lf 7449731143) (lf 59930565189709)) (node (node (lf 14832378013) (lf 3506557) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 1843353) (lf 140203773452463)) (node (node (lf 55528894275619) (lf 1572928) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196232862) (lf 69825364451359) (lf 68726792364093)) (node (node (lf 129204361715875) (lf 139654889193596) (lf 129204361715875) (lf 129204361715875)) (lf 127008023109831) (lf 107598678076773038304280644) (lf 3162395))) (node (node (node (lf 5838725143) (lf 3342687) (lf 5838725143) (lf 5838725143)) (lf 1482805) (lf 62127843434569) (lf 132507057873069)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 121510733439179) (lf 132507192107217)) (node (node (lf 1026915284316102818) (lf 128656283091016) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 4765294659) (lf 140202699579599) (lf 14093884496544902529086)) (node (lf 11879686315) (lf 14027399365) (lf 61029808136231) (lf 3457321)))) (node (node (node (node (lf 1597603) (lf 3359035) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 1679437) (lf 57731139051561)) (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (lf 1581237) (lf 5839151171) (lf 62129856929895)) (node (node (lf 123705863954589) (lf 138549740404776) (lf 123705863954589) (lf 123705863954589)) (lf 4362592315) (lf 12839366271999406604316) (lf 811059)) (node (node (lf 126455515512999) (lf 139652339056726) (lf 126455515512999) (lf 126455515512999)) (lf 1459208065542299714) (lf 15101321377) (lf 3416479))) (node (node (node (lf 1695919) (lf 3211591) (lf 1695919) (lf 1695919)) (lf 62126769446957) (lf 14832738501) (lf 129207851638955)) (node (node (lf 4093911069) (lf 3473779) (lf 4093911069) (lf 4093911069)) (lf 105015911276715) (lf 12618104419007622332438) (lf 132507192090799)) (node (node (lf 11208532131) (lf 109963645616186) (lf 11208532131) (lf 11208532131)) (lf 96114251527134608856825886) (lf 53332690034767) (lf 8523849851)) (node (node (lf 58827831877675) (lf 131956697071716) (lf 58827831877675) (lf 58827831877675)) (lf 56630687883331) (lf 15504023779) (lf 3260687))) (node (node (node (lf 29139004497941) (lf 3408215) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 14027448519) (lf 68727060930661)) (node (node (lf 8117414157133615939732) (lf 3408255) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 52233044189259) (lf 9372026984762365821102)) (node (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 1441187619047702560) (lf 123710025195735) (lf 14020088513050138345532)) (node (lf 1053937981860438178) (lf 1035945575865450695) (lf 107598678076773038304034852) (lf 3522845))) (node (node (node (lf 117657945956498) (lf 3473761) (lf 117657945956498) (lf 117657945956498)) (lf 11363716796102272647188) (lf 62128917192781) (lf 139104127639757)) (node (node (lf 10671579287) (lf 128653061865496) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 122610245066907) (lf 132507124990128)) (node (node (lf 1368103) (lf 1753174) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 9371954918371161194654) (lf 115457101795695841518534718)) (node (lf 11879686309) (lf 58829979639883) (lf 108203214782563847118569510) (lf 3260715)))) (node (node (node (node (lf 145140367032329) (lf 3277117) (lf 145140367032329) (lf 145140367032329)) (lf 11745452199) (lf 5436448837) (lf 59930565173323)) (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (lf 1581209) (lf 14698602707) (lf 62129856897103)) (node (node (lf 1008894837821505688) (lf 109963242962996) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 4362592303) (lf 123709890977949) (lf 1859763)) (node (node (lf 57727649128485) (lf 128657491050586) (lf 57727649128485) (lf 57727649128485)) (lf 125907840344261) (lf 15101206689) (lf 3547567))) (node (node (node (lf 3422724115) (lf 3408201) (lf 3422724115) (lf 3422724115)) (lf 106114751783085) (lf 1695823) (lf 1062978719843958954)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 7010609527555859234970) (lf 14967038151) (lf 140203907735759)) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 69825498701911) (lf 8523833451)) (node (node (lf 10994736874783114616866) (lf 131956831289446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027736550504854511682) (lf 15772475619) (lf 3227925))) (node (node (node (lf 98966248267922) (lf 3539287) (lf 98966248267922) (lf 98966248267922)) (lf 417827) (lf 14966972619) (lf 68727060930605)) (node (node (lf 4228128799) (lf 3539327) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 104576584825608357357961290) (lf 62129856946225)) (node (node (lf 99517413499043) (lf 138551351017536) (lf 99517413499043) (lf 99517413499043)) (lf 12953575613) (lf 140202833862871) (lf 16980476124)) (node (lf 7315234859) (lf 12101532530700077023300) (lf 125909249589412) (lf 3522851))) (node (node (node (lf 13745439023113) (lf 3375461) (lf 13745439023113) (lf 13745439023113)) (lf 103915996995749) (lf 132505178595529) (lf 132507057823917)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 999920078253867162) (lf 974965)) (node (node (lf 56628003282983) (lf 1884262) (lf 56628003282983) (lf 56628003282983)) (lf 14161584323) (lf 1843297) (lf 17114579134)) (node (lf 15906218149) (lf 113813212455107) (lf 130857387704486) (lf 3211569)))) (node (node (node (node (lf 1417373) (lf 3408193) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 7315628109) (lf 109412288176133265261609002)) (node (node (lf 120409073868947) (lf 3408241) (lf 120409073868947) (lf 120409073868947)) (lf 34638710399019) (lf 14698569875) (lf 61030076833839)) (node (node (lf 2617548835) (lf 123157382692916) (lf 2617548835) (lf 2617548835)) (lf 69823350956063) (lf 139103322218653) (lf 8389566517)) (node (node (lf 10920940892388331913224) (lf 125359358771296) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 125358017413317) (lf 7181475939) (lf 3195149))) (node (node (node (lf 14161191059) (lf 3244363) (lf 14161191059) (lf 14161191059)) (lf 132503030833321) (lf 7449747535) (lf 68727060930667)) (node (node (lf 12684861595) (lf 3391869) (lf 12684861595) (lf 12684861595)) (lf 846779546229620890) (lf 1843415) (lf 131407411994799)) (node (node (lf 15235113123) (lf 131953878499386) (lf 15235113123) (lf 15235113123)) (lf 864796144299262110) (lf 52232909938767) (lf 8255266875)) (node (node (lf 102815948431523) (lf 138554169589866) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 15772442787) (lf 3408153))) (node (node (node (lf 2080579607) (lf 3490139) (lf 2080579607) (lf 2080579607)) (lf 12148170899) (lf 16040845519) (lf 110016824868412175078228012)) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (lf 68723839311901) (lf 104576584816600607743361050) (lf 13577312605488510992432)) (node (node (lf 125905692598437) (lf 119860189937736) (lf 125905692598437) (lf 125905692598437)) (lf 12953559201) (lf 140202699612375) (lf 139104060407996)) (node (lf 4094009381) (lf 13490512069) (lf 57731273482279) (lf 3211559))) (node (node (node (lf 1253525) (lf 3539301) (lf 1253525) (lf 1253525)) (lf 846776247694688404) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 35736342749209) (lf 1376296) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 1810525) (lf 958515)) (node (node (lf 6912598055) (lf 2080894) (lf 6912598055) (lf 6912598055)) (lf 15235342531) (lf 1585320401457348688) (lf 3187075)) (node (lf 3288719399) (lf 120410416439491) (lf 62129454243941) (lf 3473717))))) (node (node (node (node (node (lf 141841429446674) (lf 3473719) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 10404224882845128286226) (lf 3506535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396180759026647062) (lf 1080987069898653896) (lf 9298226494919463764140)) (node (node (lf 53330676293661) (lf 126455112319016) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401632412) (lf 68725718605853) (lf 1007699)) (node (node (lf 127005338427555) (lf 128657222615126) (lf 127005338427555) (lf 127005338427555)) (lf 55530236715075) (lf 1585320401323032608) (lf 3293443))) (node (node (node (lf 148439304618014) (lf 3547567) (lf 148439304618014) (lf 148439304618014)) (lf 62125695688745) (lf 14027432133) (lf 130307900334251)) (node (node (lf 1946378261) (lf 3359091) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 47834326425623) (lf 132507192090855)) (node (node (lf 6644097059) (lf 138550545711156) (lf 6644097059) (lf 6644097059)) (lf 69823216705567) (lf 1135030266232406172) (lf 7986798679)) (node (node (lf 11879653541) (lf 139653010145376) (lf 11879653541) (lf 11879653541)) (lf 56630151028807) (lf 6913024035) (lf 3162383))) (node (node (node (lf 7748434236364146507923) (lf 3178833) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080969475564880044) (lf 7449862223) (lf 59930565189677)) (node (node (lf 12684861589) (lf 3539325) (lf 12684861589) (lf 12684861589)) (lf 35738222026781) (lf 1646745) (lf 9372026984762366017742)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 69825364418639) (lf 14020088513050675347548)) (node (lf 129205167055019) (lf 963883583378350274) (lf 107598678076773038304280612) (lf 3195163))) (node (node (node (lf 10256777031044749778962) (lf 3375457) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11363464594523139899412) (lf 62128917192783) (lf 139104127639781)) (node (node (lf 10805829783) (lf 123155503644696) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 121510733439131) (lf 132507192107185)) (node (node (lf 1026919682362613922) (lf 131954818023496) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 5033730115) (lf 140202699579551) (lf 14093884496544902398014)) (node (lf 11611234469) (lf 936859236700815496) (lf 108203214782563847118798918) (lf 3522857)))) (node (node (node (node (lf 13020446866) (lf 3391803) (lf 13020446866) (lf 13020446866)) (lf 11879702695) (lf 5436448843) (lf 62129453998121)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 1482921) (lf 5839151123) (lf 69826572574827)) (node (node (lf 123708011454623) (lf 139649252048936) (lf 123708011454623) (lf 123708011454623)) (lf 35738356244527) (lf 12839492372788972978204) (lf 679987)) (node (node (lf 126455515504802) (lf 123159932829786) (lf 126455515504802) (lf 126455515504802)) (lf 1459221259950268482) (lf 123710025113761) (lf 3449251))) (node (node (node (lf 13825851550) (lf 3227975) (lf 13825851550) (lf 13825851550)) (lf 62126769446953) (lf 15906480325) (lf 1071986469458690250)) (node (node (lf 6241394717) (lf 3506547) (lf 6241394717) (lf 6241394717)) (lf 105015911276699) (lf 12618104422856248573974) (lf 140203907735783)) (node (node (lf 11476967587) (lf 1523770) (lf 11476967587) (lf 11476967587)) (lf 106115691405487) (lf 69825498701915) (lf 8389615723)) (node (node (lf 58827831894059) (lf 138553766936676) (lf 58827831894059) (lf 58827831894059)) (lf 56630687948871) (lf 15772459235) (lf 3326223))) (node (node (node (lf 1243008891927830546) (lf 3424599) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 3557187619) (lf 14966989007) (lf 62129722662989)) (node (node (lf 1302559) (lf 3441023) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 52233044189211) (lf 9372026984762097385646)) (node (node (lf 10773132750418941878306) (lf 126456722931776) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 11806208975238779502624) (lf 123710025195727) (lf 114852565098911132447113276)) (node (lf 1053944579064430763) (lf 1035945575865442498) (lf 130307497435301) (lf 3408159))) (node (node (node (lf 117658348617879) (lf 3490145) (lf 117658348617879) (lf 117658348617879)) (lf 11363716799950764670996) (lf 62128917192777) (lf 139104127639725)) (node (node (lf 12819095707) (lf 131951596797976) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 122610245001371) (lf 1085498367919390896)) (node (node (lf 2751782947) (lf 1785946) (lf 2751782947) (lf 2751782947)) (lf 6644392003) (lf 9371954918371161129118) (lf 140203773386943)) (node (lf 12685025453) (lf 58829979607107) (lf 108203214782563297027211302) (lf 3309867)))) (node (node (node (node (lf 11275534473) (lf 3277119) (lf 11275534473) (lf 11275534473)) (lf 12819226795) (lf 6241787981) (lf 59930565173291)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (lf 1384601) (lf 14430134467) (lf 62129856897071)) (node (node (lf 1008911880453079192) (lf 1474612) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 4362592287) (lf 139103053766861) (lf 1728691)) (node (node (lf 10920940892388331929636) (lf 131956025983066) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 112163609419970) (lf 1013431976714698912) (lf 3383707))) (node (node (node (lf 1812127763) (lf 3424585) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 5436465227) (lf 1071985919098699946)) (node (node (lf 85837127663781805736280084) (lf 3187075) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844221098) (lf 14967038103) (lf 140203907735727)) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (lf 140200686117023) (lf 53332690001951) (lf 8523833435)) (node (node (lf 10994736881380318609451) (lf 138553901154406) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 113812943986883) (lf 15504007363) (lf 3277077))) (node (node (node (lf 98966516727957) (lf 3359067) (lf 98966516727957) (lf 98966516727957)) (lf 417811) (lf 16040714443) (lf 68726792429645)) (node (node (lf 6375612447) (lf 92369177608216) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 104575551798932480008470554) (lf 62129856716849)) (node (node (lf 125905692565667) (lf 139650862661696) (lf 125905692565667) (lf 125905692565667)) (lf 12953575601) (lf 140202833862863) (lf 16980476092)) (node (lf 3288703013) (lf 12101532526851584983048) (lf 1062975421309026468) (lf 3178789))) (node (node (node (lf 1261025489527685140) (lf 3391845) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12685058213) (lf 132506252353743) (lf 139104396091597)) (node (node (lf 14966841503) (lf 102265856147496) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 999920078253801626) (lf 1007733)) (node (node (lf 6912548903) (lf 1917034) (lf 6912548903) (lf 6912548903)) (lf 15235326147) (lf 53332690051153) (lf 140203706269886)) (node (lf 15906349229) (lf 120410416455883) (lf 127008761233574) (lf 3375413)))) (node (node (node (node (lf 1679517) (lf 3440961) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 14027432139) (lf 109412288167125515646877738)) (node (node (lf 837756402579759250) (lf 3441009) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665770) (lf 981902380672499858) (lf 69826438324303)) (node (node (lf 2885984291) (lf 125356405981236) (lf 2885984291) (lf 2885984291)) (lf 4228341807) (lf 1135030266232520908) (lf 7852564533)) (node (node (lf 97318121824421) (lf 126458870415456) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 6778806339) (lf 3244301))) (node (node (node (lf 10403111059) (lf 3342667) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 5302214727) (lf 62129722712141)) (node (node (lf 14832345243) (lf 3416479) (lf 14832345243) (lf 14832345243)) (lf 855786745484361882) (lf 1761481) (lf 140203773485263)) (node (node (lf 8338730055520019054755) (lf 138550948364346) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1144019871287689390) (lf 69825364451415) (lf 8255135803)) (node (node (lf 129204227498147) (lf 139653681234026) (lf 129204227498147) (lf 129204227498147)) (lf 118211393151171) (lf 8634112179769926238370) (lf 3424537))) (node (node (node (lf 47830836387863) (lf 3277149) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 8781650092566125297862) (lf 132507057873125)) (node (node (lf 6375596055) (lf 109961363914776) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 104576584825607806998102042) (lf 13577312605488510795824)) (node (node (lf 125906229469349) (lf 123158724870216) (lf 125906229469349) (lf 125906229469349)) (lf 12953460897) (lf 122610245099679) (lf 2089087)) (node (lf 7315234853) (lf 110514274869385) (lf 57731273252903) (lf 3375401))) (node (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (lf 4228276263) (lf 1008921229322191048) (lf 9298240007368016167116)) (node (node (lf 53328528793625) (lf 117659019165736) (lf 53328528793625) (lf 53328528793625)) (lf 139101174472861) (lf 53332555817037) (lf 1007735)) (node (node (lf 10847144907794660253730) (lf 119861129461846) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 14161633475) (lf 12986944728738600452128) (lf 3195139)) (node (lf 4228259887) (lf 129206509461699) (lf 57731273498697) (lf 3522869))))) (node (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 1053962173398221003) (lf 62129454227529)) (node (node (lf 10404368998033204142098) (lf 3539303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396180759831953430) (lf 1728595) (lf 9298240007367613317292)) (node (node (lf 53330676293657) (lf 128654135607336) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808193998979228) (lf 68725987057741) (lf 1007667)) (node (node (lf 95668787273890) (lf 131955757547606) (lf 95668787273890) (lf 95668787273890)) (lf 55530505150531) (lf 123710025212065) (lf 3326211))) (node (node (node (lf 1433759) (lf 3178821) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 14832771277) (lf 130307900137643)) (node (node (lf 4093878299) (lf 3391859) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 12618104422856248672326) (lf 140203907735787)) (node (node (lf 6644129827) (lf 139650057355316) (lf 6644129827) (lf 6644129827)) (lf 8523341871) (lf 1826911) (lf 974951)) (node (node (lf 792726454291169416) (lf 126459138850916) (lf 792726454291169416) (lf 792726454291169416)) (lf 56630687899719) (lf 7181459523) (lf 3211535))) (node (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 100949364644900102929465414) (lf 68726792478797)) (node (node (lf 14832345237) (lf 3359103) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 123159665246360) (lf 9372026984762366017710)) (node (node (lf 55528357437477) (lf 119859653066816) (lf 55528357437477) (lf 55528357437477)) (lf 35738356162593) (lf 69825364418591) (lf 14020088513050675347516)) (node (lf 129205167022243) (lf 1035941177416278210) (lf 107598382910851810972958756) (lf 3244315))) (node (node (node (lf 118208171532435) (lf 3408225) (lf 118208171532435) (lf 118208171532435)) (lf 11363716799950764785700) (lf 53331750395977) (lf 130307900350669)) (node (node (lf 12819112095) (lf 125354526933016) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 121510733373595) (lf 132507057660081)) (node (node (lf 1026919682631049378) (lf 138551887888456) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 5033746499) (lf 9371954918371161194702) (lf 14093884496544365527102)) (node (lf 12684992683) (lf 1663051) (lf 108203214782563847118798886) (lf 3162411)))) (node (node (node (node (lf 40134926082057) (lf 3440955) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 5167996997) (lf 13282160193960214593576)) (node (node (lf 120407194837147) (lf 3457387) (lf 120407194837147) (lf 120407194837147)) (lf 1482905) (lf 6107586627) (lf 62129856929839)) (node (node (lf 123708011454621) (lf 102266661453876) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244511) (lf 123709890977997) (lf 111830139851395718072385586)) (node (node (lf 1384489) (lf 125358956118106) (lf 1384489) (lf 1384489)) (lf 125907571876035) (lf 15101305041) (lf 3482023))) (node (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (lf 11215908654132681343016) (lf 15906611405) (lf 1071986469458690218)) (node (node (lf 4093878293) (lf 3539315) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 14967038163) (lf 132507192058063)) (node (node (lf 12013838499) (lf 117660227125306) (lf 12013838499) (lf 12013838499)) (lf 106115691405471) (lf 53332690034719) (lf 8389615707)) (node (node (lf 58827831861283) (lf 139653278580836) (lf 58827831861283) (lf 58827831861283)) (lf 12027664488512367419458) (lf 15369789635) (lf 3178773))) (node (node (node (lf 99516339626131) (lf 3473751) (lf 99516339626131) (lf 99516339626131)) (lf 3557187603) (lf 16040730831) (lf 62129722662957)) (node (node (lf 2214846491) (lf 3473791) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 51133398278171) (lf 9372022478413690945710)) (node (node (lf 10773348923201055662114) (lf 128655746220096) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 1441187619047604256) (lf 140202833862875) (lf 14020088509751603462204)) (node (lf 3288703019) (lf 1646665) (lf 129757741859012) (lf 3440927))) (node (node (node (lf 1253401) (lf 3514795) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 12396644407632502292552) (lf 139104396091621)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 120410684874907) (lf 132507124760752)) (node (node (lf 56627600613411) (lf 1835104) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 9371954918370892693662) (lf 17114710238)) (node (lf 15906250925) (lf 12175256455500821782594) (lf 131407143297191) (lf 3522861)))) (node (node (node (node (lf 13423018121) (lf 3350935) (lf 13423018121) (lf 13423018121)) (lf 16040452267) (lf 6241755205) (lf 61030076801099)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 105565197238424) (lf 14430134419) (lf 69826572574767)) (node (node (lf 1008911880453062808) (lf 117659824472116) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 8523358271) (lf 139103053766813) (lf 15168323762)) (node (node (lf 10920940888539839889416) (lf 138553095848026) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125357748953282) (lf 1859683) (lf 3178761))) (node (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 5436465223) (lf 1941613)) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (lf 855787295844221082) (lf 14430036119) (lf 140203773485287)) (node (node (lf 15235080355) (lf 126456320278586) (lf 15235080355) (lf 15235080355)) (lf 140200551866543) (lf 69825498701903) (lf 8523833403)) (node (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 15504007331) (lf 3211543))) (node (node (node (lf 1237015) (lf 3391835) (lf 1237015) (lf 1237015)) (lf 12550840499) (lf 14966972615) (lf 68726792429613)) (node (node (lf 2080595991) (lf 98966247473176) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 104576584825608357357961242) (lf 62129454063665)) (node (node (lf 125906229436579) (lf 1638472) (lf 125906229436579) (lf 125906229436579)) (lf 106115691323553) (lf 140202833862815) (lf 16980345020)) (node (lf 4094042157) (lf 12101532530700077023240) (lf 129757741613220) (lf 3227941))) (node (node (node (lf 1261025489527685128) (lf 3424613) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12685058197) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 990912328639266970) (lf 958563)) (node (node (lf 56628003266595) (lf 1966192) (lf 56628003266595) (lf 56628003266595)) (lf 13624729795) (lf 53332690051105) (lf 140203706269886)) (node (lf 8707709976289488486564) (lf 120410282221763) (lf 130857387475110) (lf 3391797)))) (node (node (node (node (lf 1679533) (lf 3473729) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 13758980293) (lf 109412288176132714901618730)) (node (node (lf 981871590655615122) (lf 3457393) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665754) (lf 1761367) (lf 69826438324271)) (node (node (lf 6644080675) (lf 126455917625396) (lf 6644080675) (lf 6644080675)) (lf 4228341791) (lf 1008927827197264028) (lf 8523800679)) (node (node (lf 11342766245) (lf 128657893703776) (lf 11342766245) (lf 11342766245)) (lf 47833655337027) (lf 6778806307) (lf 3260685))) (node (node (node (lf 12013723795) (lf 3440975) (lf 12013723795) (lf 12013723795)) (lf 132504104607913) (lf 7449731147) (lf 62129722712109)) (node (node (lf 10805813397) (lf 3441021) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 1761433) (lf 140203773485231)) (node (node (lf 1351717) (lf 139650460008506) (lf 1351717) (lf 1351717)) (lf 1144019871287689374) (lf 52232909938719) (lf 2072701)) (node (node (lf 129205167038635) (lf 138554572243056) (lf 129205167038635) (lf 129205167038635)) (lf 127007486173379) (lf 1876069) (lf 3490073))) (node (node (node (lf 5838675991) (lf 3342685) (lf 5838675991) (lf 5838675991)) (lf 12550824083) (lf 1712209) (lf 139104396091627)) (node (node (lf 6375858207) (lf 1245208) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 122610379350219) (lf 13577312605488242360368)) (node (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (lf 869299194305052832) (lf 140202699612367) (lf 69826438225983)) (node (lf 7315365933) (lf 14027399367) (lf 61029808365607) (lf 3408169))) (node (node (node (lf 50031738724379) (lf 3408231) (lf 50031738724379) (lf 50031738724379)) (lf 4228177943) (lf 1080978823360118984) (lf 9298240007368016167084)) (node (node (lf 53330676293663) (lf 119858042454056) (lf 53330676293663) (lf 53330676293663)) (lf 139100905971885) (lf 68725987057755) (lf 974947)) (node (node (lf 96218610196643) (lf 123159664394326) (lf 96218610196643) (lf 96218610196643)) (lf 15235375299) (lf 1585320401457348640) (lf 3219847)) (node (lf 7449485359) (lf 129207314800843) (lf 57731273498665) (lf 3359031))))) (node (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 1053962173263995074) (lf 62129454227497)) (node (node (lf 10404369013426501148690) (lf 3211625) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512784544167936022) (lf 6107619411) (lf 1957999)) (node (node (lf 106113677910173) (lf 131952670539816) (lf 106113677910173) (lf 106113677910173)) (lf 1564735) (lf 68725987057693) (lf 811091)) (node (node (lf 126455112851618) (lf 138552827412566) (lf 126455112851618) (lf 126455112851618)) (lf 55530505183301) (lf 15101321425) (lf 3350935))) (node (node (node (lf 1695903) (lf 3342661) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 15906513101) (lf 131407411962059)) (node (node (lf 6241361947) (lf 3424627) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 12618104422856248672278) (lf 132507192090831)) (node (node (lf 87650737709102135901454371) (lf 105565599039546) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 8523341855) (lf 53332690034775) (lf 974935)) (node (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (lf 47834057990211) (lf 7181459491) (lf 3244303))) (node (node (node (lf 29138736029715) (lf 3359063) (lf 29138736029715) (lf 29138736029715)) (lf 434227) (lf 14027448523) (lf 68726792478765)) (node (node (lf 14832607389) (lf 3383707) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 1794139) (lf 8855513644349823500462)) (node (node (lf 55528894308389) (lf 123158187999296) (lf 55528894308389) (lf 55528894308389)) (lf 1441187619047702576) (lf 105784551419033653416149022) (lf 14020088513050675216444)) (node (lf 837765199746654370) (lf 1035945575462789314) (lf 107598678058756990325784612) (lf 3277083))) (node (node (node (lf 86871620378770) (lf 3440993) (lf 86871620378770) (lf 86871620378770)) (lf 11363716799950764785684) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 14966595743) (lf 126454038577176) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 122610245066955) (lf 132507124990160)) (node (node (lf 1026919682631073957) (lf 139651399532616) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5570617411) (lf 8265145767599913156766) (lf 14093884494345342271550)) (node (lf 15906218155) (lf 58829979623499) (lf 108203214755541699262988326) (lf 3195179)))) (node (node (node (node (lf 145140366901257) (lf 3522875) (lf 145140366901257) (lf 145140366901257)) (lf 16040468655) (lf 7315497035) (lf 1925227)) (node (node (lf 102814874558611) (lf 3539307) (lf 102814874558611) (lf 102814874558611)) (lf 1581225) (lf 6107586579) (lf 69826572574823)) (node (node (lf 864779649745649816) (lf 105565196386356) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823350956091) (lf 139103322218715) (lf 1859795)) (node (node (lf 26940786663461) (lf 126458467762266) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 15101304993) (lf 3514795))) (node (node (node (lf 1812111379) (lf 3375433) (lf 1812111379) (lf 1812111379)) (lf 11216124835161333678124) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 6241361941) (lf 3252619) (lf 6241361941) (lf 6241361941)) (lf 102816351084699) (lf 14430134471) (lf 132507192058031)) (node (node (lf 15235063971) (lf 119859250413626) (lf 15235063971) (lf 15235063971)) (lf 140200686117051) (lf 53332690001999) (lf 8389615675)) (node (node (lf 10994520702001000833058) (lf 128658296356966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027736546106405347394) (lf 15369789603) (lf 3195157))) (node (node (node (lf 85772108734610) (lf 3490135) (lf 85772108734610) (lf 85772108734610)) (lf 483379) (lf 13893198023) (lf 68727060930637)) (node (node (lf 2214846487) (lf 3506559) (lf 2214846487) (lf 2214846487)) (lf 68723570860061) (lf 52232909840411) (lf 1974385)) (node (node (lf 125905424130211) (lf 131954281152576) (lf 125905424130211) (lf 125905424130211)) (lf 1441187618913386528) (lf 123710025195679) (lf 139104127525053)) (node (lf 3020251173) (lf 44535120453701) (lf 129757741858980) (lf 3391779))) (node (node (node (lf 18143619768341) (lf 3539297) (lf 18143619768341) (lf 18143619768341)) (lf 12148170917) (lf 123709085573325) (lf 132507057823949)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 999920078253867210) (lf 132506990543024)) (node (node (lf 3154452519) (lf 1867876) (lf 3154452519) (lf 3154452519)) (lf 13624713411) (lf 9371950412022486253726) (lf 17114710206)) (node (lf 12684992677) (lf 12175328513094859710530) (lf 130857387704518) (lf 3178801)))) (node (node (node (node (lf 147339658756124) (lf 3375425) (lf 147339658756124) (lf 147339658756124)) (lf 12819226791) (lf 7315497029) (lf 109412288176133265261609034)) (node (node (lf 120409073901723) (lf 3375473) (lf 120409073901723) (lf 120409073901723)) (lf 1531963) (lf 14698569923) (lf 69826438324327)) (node (node (lf 1335331) (lf 119858847760436) (lf 1335331) (lf 1335331)) (lf 69823350956079) (lf 139103322218701) (lf 8389566565)) (node (node (lf 10920940892388331929608) (lf 139652607492186) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 125358017388738) (lf 6913040483) (lf 3178765))) (node (node (node (lf 10403094675) (lf 3490121) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 6376005711) (lf 62129722712165)) (node (node (lf 10537361557) (lf 3375485) (lf 10537361557) (lf 10537361557)) (lf 855787295844155546) (lf 999917328870719638) (lf 131407411994831)) (node (node (lf 12013887651) (lf 128655343566906) (lf 12013887651) (lf 12013887651)) (lf 140200551866527) (lf 69825498701855) (lf 8255266907)) (node (node (lf 129204361732267) (lf 131957099724906) (lf 129204361732267) (lf 129204361732267)) (lf 127007486189767) (lf 15772442819) (lf 3227927))) (node (node (node (lf 1677910035) (lf 3440987) (lf 1677910035) (lf 1677910035)) (lf 12148170915) (lf 16040714439) (lf 110016382146554406048989228)) (node (node (lf 6375596059) (lf 102264782405656) (lf 6375596059) (lf 6375596059)) (lf 68723839311917) (lf 104576584825608357357895706) (lf 13577312605488510992464)) (node (node (lf 99517413531813) (lf 117661166649416) (lf 99517413531813) (lf 99517413531813)) (lf 12953559217) (lf 122610245099727) (lf 139104060407996)) (node (lf 7315267629) (lf 12101532530700077006856) (lf 1892455) (lf 3309861))) (node (node (node (lf 1253527) (lf 3457381) (lf 1253527) (lf 1253527)) (lf 12148056213) (lf 132506252353741) (lf 139104127590605)) (node (node (lf 1318945) (lf 109962437656616) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 999919527894007962) (lf 958547)) (node (node (lf 6912532515) (lf 2064508) (lf 6912532515) (lf 6912532515)) (lf 14161600707) (lf 53332555735073) (lf 3162371)) (node (lf 3288719403) (lf 129207314784459) (lf 1071983720075411622) (lf 3424565)))) (node (node (node (node (lf 13691617436) (lf 3506497) (lf 13691617436) (lf 13691617436)) (lf 1450033) (lf 14832738507) (lf 131407546245323)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 94905178124558541550600218) (lf 52232641470535) (lf 69826438291535)) (node (node (lf 2886000675) (lf 128654940913716) (lf 2886000675) (lf 2886000675)) (lf 8523341883) (lf 1135030266232520860) (lf 8523800663)) (node (node (lf 11879653543) (lf 131956428636256) (lf 11879653543) (lf 11879653543)) (lf 56629748359235) (lf 7181492323) (lf 3293453))) (node (node (node (lf 12013756563) (lf 3457359) (lf 12013756563) (lf 12013756563)) (lf 864788446912544936) (lf 6375989319) (lf 68726792478821)) (node (node (lf 12684894365) (lf 3473789) (lf 12684894365) (lf 12684894365)) (lf 35738222026805) (lf 1843401) (lf 140203773452495)) (node (node (lf 29139809902627) (lf 109964048269376) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287591070) (lf 69825364451407) (lf 68727329366077)) (node (node (lf 102816082649251) (lf 139654083887216) (lf 102816082649251) (lf 102816082649251)) (lf 127008023044291) (lf 59930162274341) (lf 3522841))) (node (node (node (lf 5838659603) (lf 3318163) (lf 5838659603) (lf 5838659603)) (lf 837768498751226002) (lf 53331750412361) (lf 132507057873101)) (node (node (lf 86441664369572614550798358) (lf 117657945423896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 95507501207548606221221916) (lf 122610379350171) (lf 13577312604388730732592)) (node (node (lf 810742502202319010) (lf 126457259802696) (lf 810742502202319010) (lf 810742502202319010)) (lf 1597507) (lf 140202699612319) (lf 14093884496544902529118)) (node (lf 90673421238059478307651620) (lf 13490512009) (lf 56631493189671) (lf 3424553))) (node (node (node (lf 50031738740763) (lf 3424615) (lf 50031738740763) (lf 50031738740763)) (lf 1396180759832051750) (lf 1080987069898670284) (lf 8855504637150434525356)) (node (node (lf 35736342732825) (lf 123156577386536) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971869) (lf 53332555816989) (lf 974899)) (node (node (lf 127004935774371) (lf 125358687682646) (lf 127004935774371) (lf 127004935774371)) (lf 8338874188302428700867) (lf 12986944728738600452128) (lf 3227907)) (node (lf 3154468903) (lf 129207314768067) (lf 62129454243913) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18aa5b8c25505692dbe564874696db2b243af4b6b917221925b4c6890b3e178a5b3c24704c91ff63fe887b04fe179418386870edd2d965a5871496c71c6c0a38a2295832b043fe4b418e622d025b0c18f0db12d7e082857c96bb05cc2f24b5b88d615e23c4c1730e1a17943c488a496b30c5455f8b5784fe2d564658801916220025a9c8cb10ff22c443f4b518b6218aa5a7c84f10da20125a6c07900ee010a5a5c005000e16ea5a4c849117622925a2c72716892d1e1158196968b01742534b4384561b625a0c68b0ebd2cfe24c809a955f166431b868b155e170a550caa10b852cf628787549677100c27b4b3991a220861a487918f22208259bc40309e92cd634b85e2966714c43af4b31849e0a02597c46b0dad2cb623586de96571a5c2f24b29870e1702593c4890ef12c961848280964718fc3a24b218e72093c3864b1f81fe0124039477b916a1dea4f3c9e700452c761cd84a896370174141461d848e0a021f6c61d0c32103c1f64b1981fa0c4c1a64b178092099a58ac2bf069127860238a108f2f1e5c00b47798ef22782589c3a5094929a62488a6887d706a40d684d509a201f404083eb07ce2772588ca590b851d961878764961f0dbc20e83968f271ca43a388b70f2623144ea4a9d88ee2a72586c03d00cd296e17d8a5a9617109c21185cc96131abc0c185f0960f2c1c28b86770ea12c1e53387510ea6146452d4b058eda1dc41998a2c95af0f0456b4b03885a007c28c8682960310a41c94aff80120efc57ec5ef15f717cc357818492b72bec4ad84b912ad2bee25d84bf12f92be6214839695d72bac57c88f70c0e257257cc60b0c0a240257bc6af0dd92b86570890711ee00ac2ff86bf12052b8657b860b0c062b844d84af792c600ac30086bf12bd2bae57589a895e32bb433b867915e12bd62d485d095e72bb433a867315e327f400f8aef85f61d52576c7510ea60be44fe4aeb92c618244834ae995ce257c304890295cf17ec2fe88f681c7038c077835c93fb14544fe4ae588a6111c3764ae3876e17ba570c6bf005528d63578a3495bf08d43764add8e662afa56dc6ef15b3083c3734835913e20d256bc6ad0bdd2b5631a85cc95a70c7c54b4ad183de007a567c3150ec12b362ca81690be12b2e3a18ac994ae22da563c6a50ed92b1631a86da958714c455f4ac1918e21c255fc721062a1d8a55ec531152e2aee52684a4909722c44254ab9918e211a55bc22b0331204e52388708f531ea444a8812956b11bc217486185fe0bf44304ab3874a178a542c5ab0e2910de21b8a8490c319cc00f47ab90c21e1e01187870f552ac6165829c955f2a843af4aad90f6231c4174aab8fb60652554c71d0d3e1d7a553c09905752a96337801e95470bdc3aa47e38f221f8a3efc8b10fbd2a8652b8870953f271c3a34a9d8cde1bba540c6731501271e4e387f695371a3c54cc5970bc517262cb85e68b8b171437a85c8952f14c438f8762952b115c3764a938ac22a4635f876c951f0ee42f74a8d8ebe2a2e52b88628f731fd43dc4a5d8ede29743b84a89842e00aa543c7f510312a1621c875e8feb22ec3fa4a8394ae1d82439c8bb10e52a0633a801e94ff276c3ed47bd90da1ef253eca4710c529ee34b85ea94f31ff453bc8c7102d1f0645987c094eb0af41a44a738ec6110c3b04a71804602143d287c3916a1f0a3f0c3ff09e91e363f083470f1a2072537c2c50e8d29b63c687e094d71c343f988c7114529a62ab83fd09ed299e33c801e94cb1aac3b748b9917622e2531ca570fe51e263c4887c94c3156c25b4a5f87fe13da3fdc7910ff529762b186b30055296e17c801e94b3282c3fc4a57918e231252ac559096d09ae27e874684c7098c37c826a906f0a6c404c79310111e3e3c7883694a7198c3a94a518756129422185e2949f12943b48a4d909622c44654a4b877217ca415c8af105514e639184870a720eac25247e98f8e22543f44a4984920b2c1324a47918e21ea522c429003d288e2cb85c28f17107c511406f848e231446587930f161fcc40b880104ce0d240378280948707dc0d74a418ba2173c2158671003d28fe2e885cf08560e4a516c457145928f63608457005528ee0e286329473166431b8618946f05fc2f94a358d5a00aa519c5990c7e185a518c5990c7e274430b8a2f916e22264638888945b086c01549d18e322742515c1bf057528a621084f4944f17e438086fb045605cc0a385e5144b064c43d88c70fb5288e210875094431c4c15284f0943f06d415b4a1d866e0cd40154a1b8d621db250cc06100be284250bc27f0bca28564018a13913e2202508c17702f2272e4e58002941f0cdc2b18774941b02642784a0b8f1a21da504c05d0501281e0b9827e940b157c2ae802a940716c438a4a01893227fe24b800a93fb144c00f49fb85e227624fcc2f105de007a4fbc25b04ba002a4fac62d0c6607cc4f9c421003d27c604989d893df04f409d49ed87ee007a4f5c6bd13d31aec01549e78f4a279600b877d8efa1e624f1c6890bc927863bb800293bf16dc1ff863093bb000c00b877711661e5a4edc8c70ff927663358669003d275e12a82e105692756390831f0ec1274e32489d185aa1d124e7c7230bc50ece1d989cd87f20dfa4e5c0230ef622d43d249c98f4a008a4e3c78b117927161b9836f0c55270e24984950015) (ReplayFast.packedGroup 6 0x4ac159479f802e217c3cf4c4f8a76121c2524c4d8e260ad2625c72b189318e43a24c4789fa25aa622c5910ddd310e37484270dd9227644e889f10d13106123872700ba0a0c5a784aa987f22e44244c3d96822b245c34c3b821a0d7261cc7290e8930de2cb896e8ef71dec001477d802e1df43f84c358e162d12619c2e70ea530c62f88970985f18dc4b94c2d82560592615c13302620aca614c8c50db1309e3968c2589fa1d0a611c05d11b9308615b825b03911ea639281770b461792194c6910d26008c3d48328983f1a5c3af4c1d838a0aca60dc4590055306631c8972975f09745d74c178ab21dd260ac4910e29304e07080b502212dd6085809701e921ee5ba887a98230fec1bf4c0f890e25aa606c6d90e8a302e45c889898130e442e64aa585760acc05c89f48cfb19c4552467b8cf6007433e4b6580822d924f5c33713d5301e3958a38980b165c38e868f0bc9300e3038b429803093c18f829c97ff1c84393898897fb26d438f898094ef006c00c867e867b13bc0f980b90f16007a19dc33d004a0cea423c105168a0d2453b884697f722f443385070e8e02a42be4bf98a8a1d8a5bbcb7713a92f9602e84a897732ee43b04bdb8786112422b86ea979f145c28c801e9557006c00e830094bb11ac34485ff0c721b5a50bc42708f5278612788a5861209fa136cbf314ba2fcc25d826d0d6608343b6855117c914e6452870c84db2fcc50e84bb0056158c199876d09722f6c13684bd179e14e23fec59f142d14e65fc853917f60624389870f17e600ac2b18ac709760a544f0866d0cea26944ae89a71266239448081cb1386093c3928173001a167c301813b0ffa04f44638aaa97f71c3c145891b138619b40a785ce979f14e45e78be78516244a5e7cbf30056158c5638bf917ba12ec3b68687143a0c1c574892b12e223e4127872502e6285a4f0c7530dde0bf411f426d8ac61db40778ac717e628741838bf90976278425b839b078a0de438a8245179e09b43a94bcf8d0e19b41458bcf17ba2ba447c897110ef1c9443b4bcf934a25744d389010e4a167c301887782e62f3c2f1453997f22fcc25d82610a72156424887710eda2874359802b01de278229ccbf314ba2fe45f3887717e6287429c87530cda25ba5fccbf30d562eb43b7856317ef12c454485f497cf2fcc352876f143a2f9a43bcbf310ee18d43a98bf70a7121de5f9887717ef28145fac6b317c30cd43b748778e362fcc25d853917c212f425c87550ea610b423d828f17e221da5f9c561143521de5ee82610056032c2b187710eda03bc34389e1090a091c495894112d625544b888dd057e1cec39288770e192fc611a86b30dd92f8625d85390ea619b431a8be10d562eb43b784b117df17bc2fa85b517c7085c0c24be197aa2ba45f18beb0ee2286c123802b15d20ccc5f04be38d662f8c3b74beb8ac615840154be397aa0cc41238be317c32f8449582bf12812f8e5ea893312920afc1248be28a732f9c35986b10d4a14e45f585590922144c3b8802b01d603bc27b84b706ea100a5f5c539018e2fac00e84b90a392fae29c80c717ce1acc358826106022fac5f6c56300552fae35886b317d31dc4199802a8a732f9c39e87510cda14e25edc6e117b52f9e3b6876f0aa215842b18bd309760ce41068be58dd21bb4339847a8f731ee41334be392de2f8647c8ba712e12f6e23d84250ea12f4e198802a940b00ac50e85630ee114e65e9896f0a7228125d3c14717b62d8a590c0ef096d281635586a517ba0af413086b30d621a1c4b4897312e200ac3a880cb0ac618d4540877105e203bc25e84bb125623744aa82490e4a21dc590848513c32e9c25b4881800e00245d248778bf61c9445488a3113e231c43b88810fe617042f185e504ce0e0c1d189e08a731aac352896f17ba2f4c35986b10d0e25cc4b8802b0e461d4406586350ce62a0404f82f1017224ac1248739140a25ac2438538940b28145efc4f109e60dec2014bdd8b2e16644d74b498e4e2c845a48b448a731c3445488a5113e22ec44688490c2e186429c83e7035206ac4f347a391661e8a5edca5904c92f661b784029027178c40985c097af1c345a484a497a725dc5e98bd58e3625ba5e9c7510eaa21844894bd1849209925d5c72317552f3e50a827e979b091c5044bcb8e5618fc3a14b338e522cca5e4c7290e852f1e11586de978b17e42e04bc38d6a1db243ac8b110e92f0650087148f7722c43dd4bb997722332314c62909ed2efe1238bbb17352ef6394864915362de43a14833916220ca5ddc8bd10020a02403c823100d2ee650985e2976f1cc43b04bb58c520aea5d9c03f01352ec600383bf00ce12da5d7c03b05692eb6355876c975712942f18ba9942621325d3c3c5000e00241bc8ba584be1c525d1cb9910392e862fc871d15362d4c3b14b9f96a61d7a5cec00d03292e6e16a87190e8d2e6644f889c972f096438a4b95861e1d825c9c63717192e4602e8b45062a2d3c1404b8f800a002424d4b8d8b32170a5c5c281143209fa3d3c7a700452e26545857c90d721b44354b878e5618e43a14b3b800e026459d4b85945e18624efc71307fe277c15784f69707121c5a24b81820a2d145bd857c96ff18d42e74b7d8e5e0b2c3a34a6f8e5e29ba5bdcab910c52de652388b696ef1b5c462c8c516eb231c44b4b738d96)) (q (ReplayFast.packedGroup 6 0x25da683c86b0af134164b98b4112e933de3a887530f160eba1b4c97912d2244c1b4896a99870e0409e8af486d309244148cbb0876121c1b48ceb19ee2412414c5ab0cc61d443a985cd08520ebe063851c86d332ec21d8cc3079a0da441e88cf191d0da64b885a9090e092425284a7073633942f9868704321d7c46587d106d2061410c85a9022e04a402f85cf0ef6198c33688290d9210c41d74cc3852e341441e88cf098a0a446614d05890e12941cd89710b5233942f982191a070614680c009025228fa67fca4d0ebd33f6347897499f72a5c6418cf98f22234267bcc8f063e05cc5aa8cb899eb08ac1a34cf180b205a40b58cf099e70c7c140827f00b2015c0b48cf182de1dfc2f885f30f4e1a1c1cd83e908be1112677c8cb119223443fb880b0f22099c14e8c830692028401780cd010a012c3d887c499db0c7c1404ceb8b3e1a5c29c8ce991921d7a673c457078533962d485ee99c719b42e64ce18b521732111c2230db9337e191832113cd1df60ca877d03311e0602587810f651df60fc877d045d337604089dc99b71ec43cd4cd993b2296c3a9443d9082135421e84d0914f08ac45340038006209a66bc5970b3225c435a897299ab092429c443d894a129c21e80d50a72020c1258cd38efe1f12667c0cf0066028404148398e3e25a21f7c43b07de244a21ec5970b3a332a21dc7350e76265a1f7c249197625e44b788f912d225dc5318147128225ac2438ccf10e6210429c85970b3616742cc897319a213e426a84d100fe02043bd877f10720fbc252883d119e1d8c3af8321087a27221f7c43b19960fbc3048387081e1712668c7510eaa0bec4ec4ccf9192323a666c5391191332e21d83af1993000c4164cc7922e149c48a4cc592da25ac293896894c70c3c45a8a630ec5330e6608c92916b0afc45a4cc18e6a1ccc4974cbf8e6a324a65dccbb197a262c29d897c997b14ac298897a9977268c4c48527132d32e6127827e836f06dc3174cb786120b141a34cb591ea181c4a74aa5838a2a92659c46908c6279a658c05d095532be4d184fd132d32b610a8219027532ae0c185f699530714632862c994f31943154ca580521144651c633115a071a650c72f0e5624da64fc8eb11ce297446d4c9d81e201aa64dc1050afd3266396872b13212cae2cf871d1655324e6478c92992f26ec31f89ac992b1a2430b4c93957e249a648c5990b812ec65d889b70c7e26a2647c721063e1d8a646c46b001a0f52645c0250ad932262dc856984ae1c522b2c569004e1592643c72f0e5224f2635c5b30bdd2ec631c8649134d2e9e02e88e096471cb4397892e95ff07843164a9b85961cbc32488c7138e1d12251c4a3050529ee31588ad0d0922a609588a8918f051c52448bb8bf2240a45ac2491167051c13248b186120d1a457c3ff06fd22b631581e70c65229e39288a6915704141a748a983c6057a453c24f061205cc13f88a394f20d1a44fc145144522561238c6a90db17f45d3485f8b662bfa42cc493176121562fc8a9a90a71cac591484f8e3a29ea40ac209190d005e40a801680072054001478390be1e0a3c2c8950f091e0644a87808eff22bc3bf47d5915e1f523dbc8af0f6d1ec645787b08fcf22d43f347af916a1eba3f2c8b30fc91f4645887d08a7322ec29c41279176049a420c8bb10a9202e45d880a8f9f231c3e74823918e214a0efc82303bd1e8641187a08167208c059480f9046203a3dfc8230f7d1f2e43687ca907f21b442c483d90da213a222c89f08891c36456870c8fdb22ac38647d1914e1c323e7c8a30e191f36454870c888b20fc22247cb908211123e4c83d0889077e3f681de824f1f3c09347a18fa2049a06fc7cb01bd1e763e680de81671f2405940178f42005a3cdc79b002d1e163ce801680071e1400147838f06000a3c0c78100051dfe3bf8002947716e451d4b8b8e4a2e2a635c6f919110fae39c83ea977b17e45de4aaf8e622aba194c68f06512e463938b9096b31c845ac4ba78e362e9a409c597102529463918a5096cb00fc5b24b3b89322cea4e9c71713a528c63958a3098ab1c6462a4c578e42315a62dc71918b530b62d58c6a97cb1c9c5f24b338e3e2cca54dc71d15351d9639a876496471c5c5914ad38e6a2b4a53dc59f14f530162fc8c0496fb1c645be4b638bfa2d8a584c5b51611292638c8a4893ab1cd44ea4a378b6a28da5ecc72913a128ce3958a329487078c61641cd839a290a58ec41d17b11f4e142828102d21c2c58e85f48eef165c2d085a3000605343bb88b30fa5322638482510296170a643c1e1048532162d586650b9d320e08283489903031c2918c7f803a0c1263ec8c50ec131ee1fe862a98f3116422586ec98ef1ba422686ee98eb0f3c36b4c7387fa16c435b862a98e32d1446e4c6f940213ba636c36d0be531665458580911b227c4464c4182d20e6c2f9488b8c4a13d23fbc8b10fed1e9629d896a8f3322ec445469b8a623102011c72918b61a6c01187a5116a1e6462c86470c8a005a635c6650c5610742e64c6981760ad2633c0ed0569319632f8661003d318e0de82b298c30f0422d47a38f46008a62fc1e7039115462a8877098bb0f541eb838b86c20e2a62dc50705ba1d1a62cc7450e860b7416d8505002d0816103820504fd315e19385370ec5315602482dd04cd314e057826698a3) (ReplayFast.packedGroup 6 0x25021d0c32312ea25dc25f83a115d6366c68288cb10ea25cc5c1c96f12b7051c5c943a1991e2bc41d04445897225a21d0c8cb119223345cc88010fee364c39a82490ae212e426082c70742256c6cc898311be182c2d2868b063e0a0465c8b171aca015c0b589dc87430924260884b1002364c25f8735088a1a2c5c1831f050232e402f8061174e05bc0b585a50742272a5c1cd6711b511162228b8311d1323e39a8c8e960f1d7c5a0868f135d2bbe583851915dd366e66885191b3536066c08d749b3f282c3e64d9d828e0652190c73506421a543b04a678cee299a222cd9315e226421d0c46107420fa42224d9b99a2190417c8bce9b332bc44bd4d978d161d82007c7a30f2a003a6cac59f0a71211623680171089364e52982fb160d36462d48a8e9b1f042c1ae4d8d8e6a0c3c6ba8cf90ec5360640d8819102e1fdc4058a57058e2f4414e8d810535362e1d28d898bc61c1c2524d87859a0b3c3cb85050c9e1d0a167c507059e1d1a166c2cd0ca21d125b0cc050c922d845114d85820a0d322d1c173197105b62d1816d0bc9360e1878c8296d72dac2c1439d873a12926a3c79110dd04960928d469b0329cc3b0813f01ae08043f3c9c90d161f9a6bfc8b90ffd271e4e38b7c9afb271c1334d7b96fa2dac2bc4d7987362e82150c68b054227226bbc30f128135d615f8cf49ae70c3c3b14d5b9ab613ba6b8c65b0b9935be2e98d6d915218c26b0c4ff1ac135ae1878d69857e320a6b3c31f14113596233863b0dad358e2dc87149ac301f426a4d5f801a0f4a6aec0ed0085356e07684f49ab31604209857c87af202c40c43b1801a0f541d883d6859309241644c538cc61d62164c2c918a5355e20c89e48fcf1f9c0d84b1784920b2458b4d55834e18b2191c3231225354e166874503a20a6a44fc655113d33b61278cec9aa30c3c5c6c2c519050c8e4bc896d171a0a5c1918c87063e25ac6a7c4fd0a562df45648762971b2e344bc4cef81aa00cc0424cd98b2e17f42e34b8d971a25b241bc24905962df43a28419106e216c05380af053a099c3fb880c90b714243c2885a971b0c8c18f88f9052e321c12482cb171a316c45e88b70fee202466c4b8d898e09241658b8d0ec6232c46487f7100222e4405828116fa0a7406a85051a852e36263853119de2e344b44cef8a6a14dc12482cb1a9e22f445b87f71012295c133829d05361d840238cee9a9f14d429b824905962df43a28505106e27943cf89c91122353c3b088cb11921fdc4058d430539353e12482cb0d3a080434a829b0cae20343fb88c6906f092441b4cdb99b6012a6a6c8c110d615f2688c5051a21352e016848b094d352622f85809a8f184c0d84d45891600cc2534d4384920b1c1338785005e1f1c0424837858e074441b87f29a83284c3e64d3f8a862aec55443238646244a69ec9210d1e247269dc91f0d16248269cc7550ea619e44fe4323864625b269bc99f0d16267269ac5ab0b9d34ce2d48ce5077e28fa698c131038d34be18489529a5b1f3c43885c29a5712dc2ab802a9a530a74693c07b09e1348654089d91a413496347894a8fd302143f481b09a4726a434589a69a432534345894e9a3f16644c14d1d8a2a2bba163c2c702862f4268dca8704cd34662dc81bb0c5933ce15f80fd06910c8e191873512f133c6073835c99b3099c051829c85431f0c3f381b1054200bc0424aaf8b56199c2e94a63801a0f5a3d8c5a90b9d192e32584690dad105e0a3859716c61a8420b45c5828e1712191c32312ee25e412484c711f2298c29285370a6a14c44b48491067a144c4fe8aaf12de2bc433c8941061e0afc3d88cd90ec2206c40c87f71016099c14e829b005e028c677c20114e11ec615f82491196232446887f710161e44133829d068e320c1a4802f0142088402587b10f4d2abe53185250a6225a4248833d0a2a144c557881b119633644ec8a8112e625d434589d499b31d4c15e8a5b12820c3c6418b8d897a237219ec7550ea20cf42784aaf828e21d43fb8bd1116a0af44a087530eaa2bcc31a851512ea27643038b8d12e5298e12484c714c625bc5788941061e0afc677876294c7051c531894115e625d43038aaf12e61df666885130a2a3362320c9d90ea5169e2288b1c8b370da414e432392260c8c4b6443b8d4617ba1b4c80f11a10c8e4bc836911f225dc21d83230b3610ec64743238646166e295896a864725ac2cd832312de20a44b94323897a12ec46582491192169440088cd12de23744aa83230fa233ac2ca85a719e625c2191c8cf10d6232440588cb10fe20044668249091e0c8c4b885a9063e0a046788cb88b37298c320814711961fdc5e882bd0b361df43048d17897625522cdc8cb0fee2f4416382c9049209a4467886b0b3a166c25e84bb128225cc46e895519a2011c27c877f0af211943cd477d919621d42e186350ea519065318147119621d42cc84bd097623744aa8609001a2abc2e186410fee1f7c5e882c9058e1df268ac48f0efd105e2e389c9082e27921d8c3610761344e235868b0dad16962d28d09891a14e2191c48d091e167c34b82490c062cac2f1817102da0e8c3bf8d090ef21e9c191829d05920b1c3cb84fb1a2311942bc4d0f8ba217340f8815e9a1b2c2c23d48ab845622aa685c17316553426247848d00fe272a1f7c9b708d625821b4c3ef06d2))) (q (q (ReplayFast.packedGroup 6 0x1bcc31d83e70c2d34460c085f096531c5c3298b28913f1c5c44f40a99a2215e42be845f0152279a70fca931c32387601585631c370ccc3b84e198d820cc43b741fd8b5a16bc00540d38ec229cc06981fd1391224e00b88930cad385e123827e9c2b00e40284e138b461c9c13f828102e6017447345a3930224b439285a29c2308a44f34e0f818e02ec15b4e0d8e6614ec3af4e0b883a1002121c1eb0485382605c809a9c0f19245114e0583c6071a701c0bd06b9380606081109bff02ec04e4dfd84f20a2c0b04dfb8a6215e23a6c2d50e9937e6087859284970504125826880e7017403949c7938e29226fbc5b10d7236826fac6b50edd37ce3a287010b8537c637085929bdf0afc124886c9bdb121c29d84a69bd71ccc29d87629bd3121c29384a69bcf13bc6f2c4590c55378e35d855d0ee9034e06880d30ec5378638e83229bbf1c6411582d51819377645c88189bb71cbc3a24121824204641324dd9969e12a24eec02d13b91f4e393880110961f4a6ebc72b1b2937561158dd388d61b726e8c2d1028609926e7c2d104ca37360e9834694eb1e4453a4dcb903222e45cd4dc9838618ca6e3c21b067d37160e183350575370e16a8315048e232c46887f710021e44132827f031e370616a83469b7f1c9c123831300c20a0258ac309162936f63458bb69b771a1c6dcc5250ed936de10a82ba9b6b19243a64c078d16301a6d9c1850be1036e39083270502036c3b14db18e420c9c02c82809023201c14142df8f0a204416f4daf874a2f921c3c607070d1e26344859f0f1136b610782409b570c1c292877499e70c346794da9869a02a41a34da7844a081436c4da58a9a1dc26d1c52716b536860e1862c9b3f0c5413f4b958e6a2e526ccc7291735364e07980ed056d363611588b09b0320f45f24d67874a273e2cf89ce9a87051c303822b045a206c1a34ca38e4e282263ac32f0ee131565ad886710ca212c45c84a50e061d0a602c7cf116d2ef607583389777351c1a44b138e462c4a4e7c689139d2e0e3338665003d2d8600d80190d052ab639184a9148b2ea42f3495b955a0f521a2c17300ba1c8c1d28603001a2f94426885114da1efc403819700ea0d14142484587520eac4e5484385fa0bfc00f482d8ea61d4417e82ff1489204e3a987f18ea2173c0638ad08fcf201c386478788561d42236c2b503ca0aea233c2470bf2165c5b1886d02e621c416a8a4713b61794141832984fe0364194443b858a229a0d7c1ff023e06ba21bcb710572084c62f441582b6173a209c315048e2eec5ec44118c0e166434585c1081b300c1e7c87311310e1e38d85991b3e256a16bc7450e860b6416b8413108908b643a87f70b861c241324203881a0e220eacd9f0b81052e20f801e81bb16c421d40b18e52192438b85970bf21c74347814b0ec21d7c06e820303aa178c4098bbd10fa21fc20a88731172226c51187450dae02c40ec8797086e1e8a0eac68f0e3a1ca40a5876104061d7c2fc85970c921c5c0ea889b113221d445c8a230b821d0c3a28415016207641e741d58e521a3c38e814b0ebe10fc0ea8761040603742fc85970c921c5c36b87a30f0e210c416822d0b82282c45f8743082615cc236422d887e0d8420883ad0a6211b20a5c68f0bf2165c39486490e2e232c46488cd10ea21fc45c8b99144617046028b610e861d1436c81d9023210540fc80b113ca1e7c3f887d7045a2f640a541d58d1e1c742fc85970e52192438b81d50ebe232c4668875173231d42e041d583aa1a3c38e85f90b2e1ca432487171136226444b88751172295c51185c10e861d143b081d9070e02c410183cf93ca1f9a0eac68f0e3a17e42cb87290c921c5c36b86d908ce0f3c2e088711416295c45f87610e861d1410187e7016207544f242038d1e17e4324820303f6301443d86d8950703a403349e38b6620de2da800a8fcf10fc06e89c88b8f0a0410182828a83316c3828c548707011c126826684c70b543fb88750e2e098c1328049008e1c2412585c30b8e194c32a838313b90c862cf89e2859b1c4465142998d4617c20e7c29911f106c608d81cf03610a6614c8323059a25d418f83208a7f2a0c45b4501814e216a1cec13d16fd0c861658735049215c41ce8501117a22dc3fb880914ae2924163829b053a0c843b0813f01ae1f9a280c7350a0220da1cec7350a7e29cc5648836859b0b2c39a8249097212fc4ba831f0ec6232c46487f7109622e44058b7d0e8a0b3414d829d0c9e18e412482cb014e1e7c3f5879b1492099c09f802f036200846a1877f099a25a41ce89548a0701d43df88508a03150429f82cb0e6a09245be82cd09961404281829d13ca203c4e488d106410e8645b882309a10a8640788c2853323e439a824906460e8414c82a1137a254418782bf1b010a86292829712ea12e425f8b83054225a25c1c50f0ea21d5455581f3060202e405f84f30b26111c23e42a18e6a09242a285430a76251418782bf1aea206c40c88170fee202c52b8bd104ce0b1c14e83210ec204fc05182a08f5707cc180429992ee25d425f8d6715d6359c3d582990ff2282c5c142998532232c43a8b8285331a2c39a876112de051c4ad8bd110e20a644448a389acf12e44b4853b15e225aa5c9c60712b51eae6cd89728a8f1eac2a343a187422e4a682c6410a321d525c9c9751b1a) (ReplayFast.packedGroup 6 0x1fdc40088b90f2209fc1408b9b13a2373c1338121015e10644ee48c7966a29644634b9f829e1742595c697173e2caa796c22b1b0921863aa88610ea129ae6c18cf915b922d645a871b0b2e29aa673c5f119ce17ca0e0c1c100553cae2b387749e531b043b742e585ca0b8c00f4f278eaa1d441788a669e4b0f9c4f34f238e1e28ec31689fb03e639662108684970b1664429863f170937360ee8e5883b307646e6416b84a205ac6cf4f218e2e1c6448d426b898e2c8c13542df83ba0b7a6ffc2b9056603ac6ff4f1f85660ad40de8093003d3c763568f1b876e17d278cc4870a4e2c4a728c5991ca13c5e421875303e209e278ac719008e099a789c5250ee13c464df8315129d2ee637a86f10de61a3c2ff8bb89e1f1c640e74b698e4a2da450a82809e1b0f8c26180129e170bc417782a3003e27f41fb84f29e13302c36b403b88a6124427b8a5509de02ec01d4035806a019a633c0f318cd3c1e1d1845f07a93c1638885f318d63c0e10c81849e030c543b34eff8e0a1c0c2988b909dfb3bf44e0872d132d3bf6394873313293bee4de8729137d3bd67108efb0cc61d3c4ec866b0176031477a8255057207146fe4ef59dea24aa77dcef50ea60bb449541c78c6218ac10a81c69df301a407a47b58c563be431747af8f5e1ed277cc5b91def084c0e34ef58e7638844b58ef38a26145442186409c4338843a84ef18cda30244094e3d94262334441883d0d1e1c7c2988e3d16253bbe0b986030bcd12ae1d287231c6a2ea42554d5d8e221c3c0788d5c9ddb113c1ba84009dd70fdc00f8511011a13c2774c14f195903a63608774807703a401d4ee78c72247a772c0930571369e34b891e912b1e5c3cd87a30faa22546d34ee38dd21b9c11d8477179e296c3ab4ee181de010a143c31f049e0a1a5b6c72917921c845b64edf8dd2078411f4edd897639ca76dcb951592398a76cc53911921da276bc72b16da2f2a76ace631da72b246b94ed18d2e39da767c24f12193b3620f8402980b30143a14ecb927224cc479846712693b2600c8522807700ec04d4ec7921e2354486830917193b1632489749d8717ec2fc89629d83165c5e24ebf988e25b275ec447083611fa587cb0f09ee13bc05d84290a453aee39b8d4116d13ae606183049d6f158475ac6bb0ed93ace35e876e9d43086c3634bd386662f4a71dc219005510f638d843c88cf192423347898c021e226c3c72f1b0d350e38d8d42882318dc20841cf8eb6073a6e1c2611c7533ae38e8cea87e316dc1f84d618e42370a209c72108252e4e2fc8d60966b1c6c5c946c58e3a2cd2361c0b7003d147e36180290d89146e28d801b0a3d10f6243843c8f131c943c44e2d8c9238b26f9c7171be5362e3918d8a839f09840e74d538e5e354a6a7c72f1a9d38ee3ad832299d71cc46754d898e4636221f8c3f11c75282638f8a08845b1c6c1164d339b2234ca54dc71b153532fe14b8cbe9c6f1c7c7504e078b3238da6b9c7351ae5367e3908d9e979b1c9c5e6474d8e321d326dac7171b69358638b8e06859f1cbc1674ccb8e7635821b2c3651995169639b85a4994b11646524cb18e4e32c259ac59f16693a563978e94913f17f444f4bcb8e2e2f2a71ac5ff1acd38ce34b8e349bdb1abc6884deb8e3e37aa655c71f1bd9092e38d824a980316d465548b58e3622d21b1c7351801080e2dc8e3283a30d8c101412583a20492698c2111a6139ce2278e729c0b04ac7024a8380762a0a571cae300553ac635f8a3d151217ca757c2e70ea93ab638c8eab85aa2d9a636cc6d07253aa61b883929d4f096c38a4dc38e32370a6fdca8b1bf53a9629584fd0af13a8e09485f286f70dec2004ea18a622d02689c60b1a253a7e3948ac29d3b04f42e84e9b971e1c5274cc2c51b193a5e18a806f157d3a5638c82cb0e893a4e18a8e169d2304cc0c24e8f89462d12746c81111093a2e099818a9d1304ac0b04e8785da1d62742c1c50c5929562488a5496630c245984e838d4a3a06197876e9cff091c141459d8b3a04642e14a7f850629fc0ca45bf96de1d820ccc609001a0414115846b0b02219c43487df10662e640cc8a630b7e2cb273ec1d703ba0d3a6a4c5351a9139ee2cb85e49cf304a40b04e778e420c542cb85fd02e617944428a13100e23346cf87050ec131f63458c7d180539d627e8add15922f2256ec52b15b939ce1ba83c49ce3125438a4e6f8cba1d42736c84b11962b0a735c4870a762c4a708c2251c2139a632882290db1399e24b8714941b12645064e658c162ade0068ab695ab0e0456a4e638e5e0b143a24a09862a2822730c3ff09dd397e115834e9cbb0dc438a4e5b86f20f1272cc1d7068d395e1838c829cab15dc1a74e5381320ae2728c63f0b8501e603c80529c9f130c0294e4d9bba0d22725c105171139261b983969c8f026427a4e4596a61d82233c72508cd390e29c87ff141139062438ccd1bd538fe61581849c7b1c0c3af4e3b8cca0e3c315845706fd2c463048147162222d271cc2ed04aa0aca71bc6370c2d128e393870b094538d638e8bb691630c2412788b107ae0a6a719c1c50c6138c617482eb003d36265238ab91b1138be262801307c538b638b8c0c9c5716bc2e94e29885a031c00f4d15891a3452713ce230a322f3c5408e2585de1d4a711c7550ea20bc45404e2193b20bfc3aa463b8dea)) (q (ReplayFast.packedGroup 6 0x13ca82cc31512813e4e7c9802aa0af157c01550558406002a81ac62b20321b2a0e7c323206a073c49988f3121a249c345840c991700a464550539f323f02828c31f1255379e4e0893d1bce2492807d00f1381379e38c832296e740646f38b72a09f14942554ecb9d962432826c309129537be47c8941122619246f7504b8e4625a2824c279051a013a823c71309ea356c5d94ed39da629ba822ca6f15922e52821c68f1729410664387471fc224f44868d99124d40fe0b989e0a07b1d1c7f0890d1736249a813cfe1204e243281dc4910a9213ba81cc7351ae6216c3af500f9f8e2d4c80750378c722dda0e7c939039e248281ac937039e247a773cee7124134be697893c94c312445305033926a0c3c4a550318a9e13cc07085929bcf0ff46f34de5846207d2692c3fd1bc9216e692894e85930b2442d502f81722eca816c3fd0a9613ba815c981168a239a814c983168a23a27b4c8eb1ed22f920ebc6dd03ae1b5a455c8dd11f222ac4a0502785aa249a812ca131ddd408e49689430612168a810c97112d22c4c4aa501f8e2632b45004e038186380a80ec309129d30060158c010015017e02f8844a0370c244a050198c5608543185017812a002a80ac6491d29404e18a892686d30da414d41bb8b7206ec3184d19811a025400f8d1900153b3e1238ecea01b260c4ce900d152d404618f893aa01f24ec4d989b90d2e2752806c937061e2532805cc1306b93b1e7638918a0134024347868b135d40264d88697136d3fc67c08b791fe140168028924a00f152c22d5005936a259c4df89891376242c2cf83a50d12091c43b4c1b842608340fa49c586e60dbc24b86311f16271415684f701e6306a801c1bd0c613f760798fdca00327dc38a4d1f9a3e25fa7ffc98712462f344764fd384aa3f4a7fecf8b037a18b431883fd0d953fee079802a9ff3137431584590d953fde26e876b0c553f7e24b800707fe3f7a7fac95512da2d6c4ba4ff38a22007a5dcc95512ea25a44bc8971074a2ee27f7c9731fde25e27f8c921170e247a7f7ce3312e13fb606280c704f10d0601383409fd724b402e88d69f033e044904fe9937225944c389b31c6a26f25b4c05d16d13f9e10d876c9fcb25dc7f1c2c512813f8616582c5121d3f7e7eb84f69fbb009c0758b1d09ed0d0601483409fb71d4c4218ba49fb3125c27b4fd7817603ac04d4fd5941a002a7e9ce3104f13f46483894f1ac224827e7c0eb0016126427847b5843606dc3da4fcd96a638ca7e5ca0d1f5a13ba7e4c02b08a2391e24c8e469f833f044bc4fc7937226cc68589089f8b25cc62489749f8725dc38c89129f83244c0e7892a9f7f12dc25e8a829a7734ec4924fbd883a0dbc1c945a38b4623ea7ddc99f133626747d288fe9f7326ec31c89be895725cc4b4895512e2237425589749f6f250c49f894b1c6a253a7dac249057e0a72787c97712f2244c787892a9f67270438e89b29f6300a419c4faf8d2e1da27d6c36f00153c861918f211f59369e6d3891c9f5b26ac38d89229f570db41e14fa9940213d47d3c09900153e960b983209f471574637483990723e7a7d0cfa10e6a1cc449b4fa1927a1ce44dd4ca1994224ec39c89b897632ec43a24f9f864624aa7cec71d12e13e6e00d801d06053e663908725136912ae02e84aa9f2f12c41e14f8f97623e3c4d54e518e2e39427cac25b042e3e4e0df813a9f230cdc0154f8f937218dc4de4f8992e625044b7897512e223e43458e769ecb3d947c44f8d990e1cd449d4f738ec61d847b8868f1ee53e2e10d82130c593e267bc89c09ec33d844bb4f8781e603ac2794f858032072a7c1c24915613e0648e8915123e38d44884f7f8b3e17927bec99b126a252c48e8d6911cd3dee4b9859f12e13de6394873113713dde4d3869713493dd64e089870a6226827b1cf6312fd3dce4cd853113013dc64df89850a62267a7b7c5b50e293db64da894b1336260448189af11ce38dc67c8f2c9ed726fc4d88b2b136d327e64f88e89ed326c41d289629ecf2f744d3859f13493d96394872b13752ff64b4872317f93d8e29889989ec31c5c4b74f5f8e4e1c944c049d193a225027aec2f1003d108e1f084230725329e00f83f7194d3d6e12a862d0cbe3194772ce311dc93d6610b833e850f1c841434f5784ba0aea730c4971cc13d560b886990bc93d4e17e86750ea53a3e42487ff1d1d3d4612c800a9e9f16a456ac14f147d0f465cc88350dae2b541e84cdd8b5217c203ec07d19b93d362d48ae2966b18e46ef440d966a18dc2064f4b85963a54150c2a105393d263a8875505f6299a7a3c6b30edd3c6e35f8f1a9e8b1aac2f84f43877e002a7a0ce3b0be53cfe1df85f693df069c4f74f3d8dda1b9c0f6823e9e771f543cd4f3987fe071a79bc22b18193cd636a834e9e670b145c68819117209aa775c4490785355e2a78eea93db096412b800a85eb10b417a835d01820a4400f81e7056e0acc60980e104ba143c04e42f5885a07b400f80bb1c1e0ad4104825b048219740e442f385ea0bcc00f45dd89e213bc04989ec82431ca418a87210bba168409040d385aa1ca440d88bd119637041a48bd91736075c06980ab1aad3cc640087d10b422e2a797c70f0c6622b46984c638932002a52cc347150e09924eec2ef18c524be39c8737125d048616a8719048e1d8446588c911a2) (q (ReplayFast.packedGroup 6 0x259a7bbcf77135945fe4b9869712f145a64a0895522d223e201dc76d00761dc28bec6770a261d4201dc03b1d4113863c8870c837727f4270866b0375222644488968543093c39782c51cc60c241504e2d844a1a4c716517b88a6100a8bcc983194623a28bbc99d020a23a27d8c0090b5a2e92704c50f0eda45d47d88499167a1dc470491771d413ec63b6850f1f6145de22984f29f6313bc2298ea10ee11fa60138fb08137009c00383f9013613da0fbc309194503361a3834903ee03343f450f988ae114c87c5175804e0094363516f9706187c288916ea2e713dc0dd901698f71aec63d51719fe6355c277516f811a13ca01dc457007544267308ec91e730ffc73091091e712abe0ac8aaea2db05540054c958b3e3252456c3fd115945ae00d842d167d45a61d29167a07e28547775165866e458e00591238932448a86dc5ab21b5458620f84f6a2bf24ac85d8cb8a2bb25c485d9088a2071cbc8814d55858a1cbc45c880b1cc60a6c31a8d54a2731ce489c515b8d0e1dca030c0611089456676490d4a2af25c44b490b312a94556127829ca2a724ac4b789730c7e398c4a05151866a453e552800a9bb73f846ed46298e1e02643148e52a29b15643b648af892e22ba719c94714de24c20fcca1317321a4c73d81f90db12ce659c8e32a297276428a914993f61d52674c1bd1ca5335639a8ce90e6a33528a3c3171965222e049888b1dc93bce7798e20a28b071409d5043937a2544821893aa287235c46c8a6f11d945064ba80b112ed44fe32f90e4a25f0584097812b225d41b612d906ca27b096c15c4cf181e633c289dc213056944e612487ce967f13bc59f84f2a26f201c1424f1f98ca1aa40db4cdf85ca0cac1ae4b4b9696307e12e87148fdf1cc460f453785ca3c7a29ac5050ca62f22167c7290a6a14dc1678cdf0f2e1fbc3b04f39801216dc79c5135890a13c2899c93514de252a898c0931fe6440405f8592a1cb0fdc1014ee184ba4394770802aa25f3b941fb8630a25b16dc1ff90db1b424332895c09309ed3b9612a8ee5003d44a638784e12005446623b9118a24f124404c825d21ca29a415d855b038600aa552c5b904b62a92892c203183a0fdc172512384ba4392890c69f0756178a7aec2551c623c7a21ac4350bc5277678f89dd1eb9447e4218758a23b07ac11f4cdf859e337a457c5b7115d446e39485350a6e27244f2850705b21d1a0b8c1710d4239ea88cc65f07ee1434217511793fa1772744c3f7085d078e0f18e88893f14c447f4367887e127c1b383ac81c3038488ac0b5021d105e34f8416a22742147285111828e3942873c79911722f2c8738a3298a744440ae89fd18a544460f786630b56055442183f7038d443e4db899d07de1b5a886c0270a9e2f7a885c88d1199349e6938f82a1db16ac1ff90ed1cc2442627b80bb17053cde1628f36a20f12645cb510594022e5c00551038596092414d40ff81fe279a880c5dd09e61c4c31282b8a1ff43f477d8729136625443478f00a1fb1d8c3af8f110d1e418a2f3c3a52176179a87dc72b177d43e61bf800aa1ef157450d50f5805643ce15583f909ed43c60b98d0b048e28546cf4e5384ba394a877ce8702ba27f2876c3ff06fe18ac22b9034a1d7080c0e2813b07fa18b410c86caa1ab095404c90d5141943a624b84f109de024c1fa801ea1cf13e41f284eea1cb0264506846d056a13dc7f980c7083e148a1d9c3b30015438e1718c2b20d9438638982baa1bf383c2914da18d5236827f9c50d1fe5437673984b6a1b70ff4353862aa1b30b6c3a347ef8d421e8a117c7a30fde08ba86bc3f900553b2600e8ec8a1ab13dc20f8e3121a72dc415c90d184260722867c1ef0609433624b802b012e13da865ced112f1389671289fca1930c7c69750c791f626044c181731efd431638984e308d9430e4b6846b12a943065c38972a17f38c412a9048a17b402456750bb82e623e285cc9bb123e36644a650b788e6401a755c7f71d5542d67e9825503c64202859c597156542c62988982a15f25b45ad89549ed73e6448389b102e63daa856cb9b128142ae17282b6a15325d4853c8f912e625bc4a0840d12253e267c48978839f25e40e790a597aa244a851c9fd05de34e2850c92911ee257c81f893ea13f26844988ed3128d427610a82110bed426e1778a1ea133096c0dc82baa12f25b44558974a12b155c2ad802aa127116436450918a96423e2a7802a9f6f1a244b94c919f6e25322e2c5c51922247a2e2cc910b8a24127d9c93b1f660c8a846cf991f3d422e12a8714a1132c6c46e508786ba08dc01550859226420e0a388f8a10338c41594de585c6379283fc76320fa2d047884de5836a379283ecabf129941ee00582e318392ed631882af0e2913ae38884eb1769307612d8c1c854f0a9c318505f84b6417a83cc55f04ba02646e28fc8a0ef40243af5075862a2532839c097057541c6006805d14fd30a65a0868b185141be22a84590bed3e4e12d85b51f26060c015506d837204ea7b6cf6d136941ae12389129edb26c48318f6ca0d326d448589671312254c1a288eea0cf26fc48582470f1141961238386a0c70c544a550618f321862624c2d5189105f6389870f02f9397e4db894d1cbe241282fc1c5057505f6015817d1f25417627482ba9da325c447c89411da225ca82dc0970a9e) (ReplayFast.packedGroup 6 0x202c27c84851a4d2a6e54d877085930b244bb46538b3e1f3a250d0dd23250b2616784a1059237bc32984bf227224ac76dc28b17fa1b464b8918512d1194e6d2876d04361b447c283388593194c8b78fc3094224ac4a0897117fa15c42638fe112f2244c80d89750d1e1e4c0698edb08321fdc32882c8a2df128416786530da144562c9911509e51b4625f8da50eda086c8ce83390b5645bc2e685cf1f7a1b42329c4a10ca60b3a8c9c5ab0cb617342e78d6b9f7a35b2329cd6b17fa194c4b451859ef645a2329c4c1128224ac4bc89132036237402e86529ad73694563876d21ee1acc25f84c106720a540758ecb0e1e126424b8ad50015128625089768b3718d436b44a192e224ac2508bfd1ad6166a89cc5ab0cb617342e78fbd02ba05540e3459b990e25b44b4897912aa406c2cd86f7157943762d5865b0b9a173c7de8159029e071a2cdcc8712da25a44bc895520362af4242859a89434374250513382aa28fa86ec92b213f0a3440444a19ad60b3c7e184a09af73ef45dfd0190da3381431844a1922625a44aa83a512da2504495901b213e2b1c4ba90c30bfe128427c8e610b560924162872f147e04f45248a590ff21fdc1e888bd0da22742250c2490e461cbc81e8d7b177e22f429784a0a13f24ac404896912aa0e943918f7b052646126b5c4c3101224aa2cdc96d12d2472c27c859a99f325b44b4894112f2244c46e830f1ad633e454b5041804e45d43ba80eb1fba13c427b8ec9083e1a0420185ad0b99044e07281129f63464c1498809a03620227c2c7710eda1ac43598ac7051606247d8870f0e26126424b800b02aa29047c2813a9f6303ac7ee84f109ee107c20185ad0e2a09bc2e84ecb89e213dc20f840323723ec2404c96d12d2250446e8b8d14f207da167c2cf12ed194e1278652824b200412783630fa20a6c677812502f20a1a0fbc24f03ed0b3e1678f6112e225bc40484bf05120a3c1488ecf12aa2b9c3929071088920264958571097e12e426084c710112f4e6d28a9ba1ee2f4a404c72f12e225bc4a088dd203625544b48597058a093c2fd8ca30ffe21cc45c880b165229bc280cd530a020a72167c97710120b3c144828f1d9625bc4898975153623e2819c64912dd20264bb82cf101237be145919912e134a64a0901b171920261678971125625bc4b68941122625d46f7872f13a60a4c461901b23862372167c2cf0ee243dc5e98977059e1dc487b876d0d663d2c1838ac710120a2c4b88f6122a63d7c45e880122bd2026167877121ee1db43598f4b0d0e2b1c6508f61101234a27a5c491097600ac07580ef21ba13da404cf671ebe2022694cf6122a5202618388b7101222fc446892b1282244c4b98a331f6a44e41f2807b164b121427b4a3392de28cc4b94443a34225c2167c97112da467c4bb8d2909223c842218b25059e25e2694cf2108862ff44b88d2912d938ce3e880d29a5325dc6948b2585160a34558d1cf1255194e069880116490b3e6438f61125625bc4a0891304920c3c278807b15623d2c405880f0ca6195446488c3059e35ca694cf6112f2321c495896f12d225044898249058a0c3c2cb8a97119623243e8880b090a34a22cdc4f100f6321c4bc89412036093c74f82c50b35151e01b80b7009d110e27c8f611e42473425e8547233e110a2a3c935136626d44cd894b2066239c8998ddd1719110e27c91cd097a1274263892b1ec241044d089a3128e427c4718e33208a093c22188bd0d4220046d88546a0833d848e7828b12ee25e446e8941122641046ee8d6aa39f25dc4bc901b11ba25048af8a791aa147364958bfd12da3d848e5c97712f225a44a085311da54726495896f12d2165c8b44f219f320a241478f20a38f10b48e34ae995d225ba8e3c4250ddd3c86790892aa38b25dc495879312f1470e3c88d68a38314e439c8972a37f1db43a8861f09e545ce8b9870f0c6146f648d8637123d2d965b291b8a377246c4788c03121d46e6003849922f613da8dbc51313fa210c0f88752a36b02e405f8bdf09e6111c2c951b39a7245f442151b1967a143c68e8a5b0f16109c8188b3ea35f1a3c49589131282406c46e89d5057e01ba8abccf91ad538f6347895512d225b471e9156a35b0c8c49a51ab8e36244a8d4c50f167a1d444218421084e40c48b551a79ea627f44305195859624aa2d1cf5f218e28542d14b6992aa23744b983a516d12cd647d8943166a260a60ccc192329228e4518e169bc324346f089249a83350455944a189423cc2066c141019937be4ba8def125539ce24884f109de39cc7df51a5937a1a3c4e051a3885a1a128d0d14112f10876118821ca33f1c744bc45698b5e15a28cec7710eda1fa4750519ba0121a244dd4bb381762eca8ccd1931255441624c849722d9256e4ad85e2a1db16ac24890ec80d701ac02150eda1da32248824d8b90fe212c4b689690a62362a8cbc1e903d609e2784cf090e85465639788f91e6e25028c9c97511f210ee21d8940a3231dc43b689e986620ccc4f45141a28225ba89bcbe500ba44dc428518f907a1fb2838c8f92176421483888dca31b04a40054abd8e3a0e9455e518b917a30e28c4cf6112ee2504495897312de25e48bf91878c7e3b6a8c2c941125625548b388f8a30741444bc5181893a2ff47b38ab3142623347f74da79b4e249234bc9610d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x714791474f8e3a2caa17ac74f05e93c5e00e8f1696231c6c588443784aa10da0e7c71f039d3f6e38f91209fb31c8c8594b5d8e4a2d721d9ca01076505c62fe81709f9f007485a4fa58e4a3e927aac0f31f9d3d3e0048f4e9e2b167c7aa4ab38e462aca5c2c72b17093bbe3928eee9e0b0024782424d849a3c527ebc7211e013c7e00c8f1e8fdf1c743f74fc98d7a45427cbc5551c353e362eb919a9f0741e45064f7f9f9228327a5c725207d3bc63978f829dd316bc7744ced8e4233b2654c5b919513b76387901e9d9711547cb4e3d854a40ba714c75b1f19382e1b78e0a9bdf07cc714417593ca1e5c4e481750ef134d63318d348d3314cc07e857c82eb1a4c0ba85e4859f1a640bc8f7e839f14c43f741258cb6436a01dc125039e3bcc1678125039e1df4765803b1c7a12ec25e8def12ea35ec8528f99235e25c2765c77d0a1e46a459e87511556276405c80bf09e6164c25f83fd08f938f61678125039e00ec6f78ecb1af62ff44ba897112de3b0c71e4d7b8b56198c2e68d7b0b9d3b2e76581251de6073a765c4c31bde00ec09281cf0efa24ac39a8cf898a716ac3318c530b9d38be3878497147d382676e84b69bdf00ec4bc4dd791962004611c969128207dc46e4b3f884219fa368c96d12d2250446e89730a62392c71b41cf824a073c223c50f23522cf43a881f323622aac8da8300839f00ec7cc8125039e0cf42488b3f15e246cc22384c305261b4449544479f42111a59fc125067a1d443aa81f3092e12441678a770cfe1e2c2158427167e009c1e58c2315560a341458e2e98470a441478e2e839f00ec7d081250a2614544fe81cf15e234e48d98a6703de204c2ea85ad160212ec2618446839f0b3c01d8c23051a3e6485281cf1aa30a3c7e041cf9f320a4c0e74c23859e00ec611828b05123e22611c03b059e308c638c28f214a414a611c03b1f4225bc223897912560b3c8048491007625d47d090c913aa232c46488d110fe1e643c88f7d10aa0e6c7df84f707ca381c4b9444799f224aa167c03b024a0b3c737850f0c4e130c73791a70a1e189c25d8af3125643246c342cf824a2bcc8d382cf0a1e2cf43a88aab150202fc05c859308e62f7a211cd390cda35443a885ad13fa07bc0f585d508461bba167c125059e111c2618626888f2bcc3a8833d0eaa2a043398497017213cc5ef829322f600a42238f3c8c4f144c28a89fd15021d4c0f5847a859f049457991a7059e124425d833d052a144c28a89fd04722a0423dc6ef18ee11ea167c12500763e8449591a715e633e20f2c31f12f100ee09282cf00763bcc144919c80770494167803b0eda1dc410d830718461df419c80eb237e144c28a89fd0a1e3f7c32089d903ca45cc313881318e224ac6c3c96d12d2250448988dd1ad229e45e64c23824a0b3c01d87710eda38248ce8ea122ea2bc4576828f05222c141a8844d08a645ac00984c50eaa0f8c5b28fd71fb22be2167c1250eda1dc410d8af306720b3c072850f1be21d42167c12515e6469c563826d0eda1dc410d8307067203ac167870f090a35446118c718526130c6384d51a2fa19b44094c719ebe47244b84c239d9e3d7c2628ef11ece42944958b27050247043ff4b27984625a2167d0f7158e0cf427b8ecb0a2614545b28403150200241be8fda824b049425c82ce956307f438a42cf859e0494558828f15c30a247e1908c9563362c01d44a194de37746a842cf89420a2c09284bb156200ec1678ae113662f4c8074ae189422ac46f742cf824a124463882ce80771db401d87711d6e1af47a54ab1894204946c5828b051a25c44b68f99156112864bb84a1024a0b3c25e8d8709222c9c6eb44a1824a0b3c2508d8715c200ea250c2cf1b0e128409284bd1b1625dc6ebc97912e224ac4b6894111ba25cc7f0830f020a2ce26c5c76d0ee243dc3598f4a9b0f12ec0924c71a21239cc58090ec97a72f4c30185ff120d2f4e4b1860111ed2da64aa897512e611ac2ff9036964f16ac8848715147e04b40058491007e00f453483c5096d2b8624885ab22121c5451f812d04be00fc01e8a69078a2952569c4210b990a1e5fe892b12e225a44bc88dd20a2255447c90bb00ba0e94143913710061c1c81249e998e225a22a2c48b164d0b2634785ff1b15049616482890249150e21485cc824b3f0c16482cf024a25dc4b4854309823d7c2a28793990e25c44bc891312ea414446e868f179a2d543b045458a8613046d28e1b0eda0a3c19884bf15c227a41838ecf12ea2da44b845438a8a150c4b44545897e12822a1c92b09823d7c5e98979190e3b3c4b8891320a225cc8bf88dd05962f343ff88010fea202c6eb88cb0706292488184890ed2046c0d585430a8a272a092c977125625a44b8879321ba3d7c4bc8c871f86131c4b6891312ea41441658ad30d1e471446588c909f2141c45c880b1d2a361c1b187c10fca01ec89a8124a1bb1e4c16487710eda0a3c18389e90d0e3b3c7af8fc31942244c2d191951535168e4c0898511f618042d14a9b852245746bf8fc48f273d7c16482cf153643743c98970a1bb16ac32d85cd09423e144958fc30645349e69389789f0b08f41f086ee9a4f25b4489905111ba2b4c5aa8bcc8f2724ac4b482c915363d7c7e1879299ab086c3664793990e25b44bc891320a245fc7bd8b330a620b2c464879319aa) (ReplayFast.packedGroup 6 0x1e7c00b87eb112220ec32b859f0e9e1b147ed81af07520fb2057c0af12250406080857c815f1e04057896912e225b44b7897912ea1a3c29885f90b2e25047eb88cb100221fc42a8fdb0752091c18a8b8a815f25bc489848902220eac8a586350f0242944b4897112da25044ba89730bf21a24190881b10ce226c36c86d70452089486184c311ba2c9c123869909f21d5415e8c83062632cc05787b9163d1a6608286990afa32cc29282d31cae1dc21d5ce250ea10c8643f88010f7625a4391894112da25cc71a89cf064225541d583a9098623746df8a11020a011c039448992261e04221848912ed3e4601583371f0512263c090a5091138b61568a1d1f0600ac6e2ce2d04ba02646e24f83812e417c6dac0250abe45945e2c3ff219912260888971128225bc4ba82d509121cac4b982ad143a2f1445e8db509f23e0c716802b0abe025c7308f8a9c5b1af40e18fc90b6e0ffc3194bc592e2122439589730e0617e4324859710ea212c43f8bc5070238b2156c55d1bc60ff435d8a3b14023e8c27b8ec923460ab43174e2d92d225c43918111143a38b43ba91230d0e1af42f1802b0736025c4578f8ba0be002a716c5252042130c4f444898bf20b542cb89690e46274c71688bd10ea2e4c0a0848889173b248d1448990fe20041238dbf0fa2122424588450efe178c34887a68f0304443c08ba19c46144c28a89f915021d4a3c0c91317421e044bb4eb984ba319c2368eb900851e064bc896917fa42944b8896f0b2e250416a896d1a9a091c74f83151c6601bc28388cb0912122c3fb87809db71d8c3af83070d0e2a92719c729048e0c547194e678b6e399a769c24718093ace4b48971128225bc8bf8955062a17ec8c04d71804a025c27884f7083e32047648523057203147708d51080600240e44d5187fe07140054d4d92d225b44a0897712f23a7c5648d9897430444583cbf521ee415c5fa8f910ee111e6495891308f22e8401d8525160e15345fe9039119620042608c22974300ec2a684bf22723b6a583c03b0a9a25e223cc97108f2244a56dc72f0e6a270223cc03b0a9a2ff4292894112d225e44b78735061e11e48d389751de62c1c5d088cb074a200456d895488f300ec2a7854b005615344bc894117fa14947b089772312450476a86a90c6a140423c91c89a4f16ac6b8411181ce044450bc289122504464b8892b0222165c0738913142e25bc6298f7a822325c4088892a9a4b2d145a781f69a3b04146a64bd5849e463c5a2411181ce04444894a17a13e25da088c96d022225dc8d38a1712e92ace2fc8c0310f62d7250bd01b12820a3446e8c230516200447c881b1e5904464b4872305162024261916881cf00ec0738a17022224aa143c50f0cc61d42088c54d050e0444287875112e2165c7bd866312dd04462a68bfd0ae2149408841218242367a50bc971125600ec073854d0a4a285c559877d15e612fc55ec4c109552ace5fe8abd128225a44bc89750e6a0c3c34787691196200443f8adb12aa17fc5594adb8986308a55ec50f0eaa09843a881f30602027c15e8bfd084619747d08bd5049225044b4897912de45fc187876911961fdc40087d1194612242458780942f00ec073854d0a4a285c143c4bf09820a3c1434a1797fa15c4088c4c7022111e623c8ada8a0308d4374411184c23f0c124894112f225dc15f87351da60c3c76a8d730832232445c880b0a01039e01d80e712e224ac0888a1704c20a446934a1782221c1c3808261125625044b4896d12f233e418784c3157a2552088c55d0abe04447bd8a9b00551a763768a170dd104462af855d0b2e16544958f7b12de00ac35e869d12ee198c088469d80561a747d84793901225da34ecf8b1e8d039e073897082231dbc7fb875081cf00ec34e896902222ff48258525125625d44bc87350d1e1d7c46588c9059222e44aa8d1d0f2615b426180e69a3b09845788bd51aa11e4e39a82611f8645044bb82cb1d2a3f1431a85ab1a49039e4bc852512ea24ac12480f301ce1e4c578877d15da25bc4b986350bf241fc10f8c288f2709843c9897682233d7c2af855d2096044254dc3311d650446495802b04920cc43b7820f0d7a2a6c5788aed1a3a25bc31a907f0522044283fc35d20f30a3c15e886d11f12a6e4b98739049225a41308fc312ee0b2c1478a9aa09724ac14882612096349e6938968a09715742af802b20870cc47a3469da09624ac4b4869d20851e065b3826702821e027c5c65b1f15410e130901b1b0d288e003800904bd1a76261829322d1193632681491445105e2fe841680471a74011503f8e4640fa7b9c75b1ee53cce14b8f3298fb18dc63e4e418e66390269fc7231a7d1d3e398874e85eb0bd46194fd98bf63f620b8c71d02e13e963008fa49f1b1b3c7c645638d6a45342d88df515261db42b190429ea73d4c5e78860a0e31ad43b6854d0b62154c3b780f320872a242fb802b042618cc7c584211dd93cc63938f30882f1c6c20b503f8bf641c26a0c7231a81222e445801ea06f1d6c83f4ee181323b827b9cbfd1ee53aee2cf8eba98fb1cc463e502f8e4e44da812c71d20853cde3978f36a03f3d7c863500f803244c2720c71f1c8134fe1d58d3e96ef1cd45bb46278a1e189a716c5f91c593f86392916683f317e40fc4c498e5631227efc25521a53c8e12d90e29657)) (q (ReplayFast.packedGroup 6 0x3bcc716483b8aee0444007883b0e1e16dc2dc844310ab0bb442a8ce9001521564fe8e870cd2222a41dc5770222003c32c8443038a001412a82ed1c720a2c15c809313b241247fe912e8cb3044432c800e8f730fdc71846858d0a468c514465984aa1c547338c628aef04442bb8b070cb11a663378c088cb315dc088800f0cb21ee42d785ad0e1e044400791b303fa0a3434c801d1d92391c506845108051ee6088800f0aee19648d982550e2a126450081550f651e0600d87808f67173c2e8842b217e1e0600c86808cb346cc024464f8b5609540aa91448bcf399c00545778222003c8d982550aee193c32c85e70e1e16b42d781fd01321a64236867102ba3b241748f5518363dfa34cc25521aa026464e8fdf04ea010a2f3c2550da2179c00481551482006c7f682eb01263b945b881bf067e009c2018f868bcf1b442f386988da300640ae8a408d3338c400f80931fbd179e33785e70b991966146800e8ca30e9477745e7883a179a327c57717fa003c8d9828d05163db4306896d128225d44b988f912ee14c431c8601045630a2306c953138226fc4dd890b1f723e343008fa510f62d0a2bbc111001e46cc12a85ab0aee0494693865b1b42173c0aa815d0c1a3d74718801f138a0cfc633800b09320134770460d87ee179e1c784291f5115de007811104aa15cc2bb43f18b5619941fb9019206a2dcc7fc83f109ee026482a457794022a122b9c5ab04aa05540e290eb0cce199477245418b56198c87785ce801f003c4b4453393fa06f48018ffd0a5f139415b450b8bfe374a1a6c4f9068e0d3415e8577158a1d62283c5950fa101260248a1d0aba3ad2024cdc50091141623681c889130c44112834c83b711ac0ed43ed8c4e388a164c5311e01076e70886dc82ef27047ba8f0082430e9464640af848e048471940878abe0cdc3b8400f815e04444b8896d1282244c0ed800f1036226c45e88cb010e1a4434789790a8a0b244bb82d50e9a141c28283ed0c0205dc47c43ed92da141428382d502ee23e41158e55178d05de14988dd020a320c1a783131c21021e4a0896d03b6021c47c860116860b240bb8978859315141f6408792da244c0bb89790a8a3f0c4bb82d5189225cc6e2829311ba320c18380499bc61832007c111015e25c40ed89130fbe1fdc400884b10fe012434789790a8a3f0c0078601010e23e2007c11112e21a3c4bc854507da25dc34886930592250447c822b05aa25b44b887230912003c4aa8b2d1132228428588b90f221d342ba834e8a1725544b8872320421c1c2f3400f80da23e41e690bb1b7e003c0cb4489928223e411582d511ba22ac40c881d11722e643a687450a821b7c38187050ae6129c6e8805b19650b264b8868f12f2021e149868711ba021c1238dab1945021e46e8723048e32c42f0908880930444057897103b6250402482c9010d0ea614988dc859325b44b8897902ee23443c888cf10d60b244aa853112260934190c4c311b9093608285810daa0d3c1a682d105a60c648a341778a623f5a043c0af022225c402489791002250448980872176091c6cf4087815e04444b881db0fee01244bc82c912aa021c4b685311096244c26188dd02ee1bdc5a24177928225b446e81050e7a14c43dd85bd098e05dc19083a9049a1e7c00b889110ba1964285860f0da10ea61d48d58864339f4190881682ef250446e87bb02ee093602e8b1e82ef1cf44b685311282131c46e8105049a05dc168801710ba142c2be83a990c60c8652b8fd682ef25b44a0853111ba041412685db045205da126c4691ab2227436b4177831a25b429885bd02ed021e4bc894112da1b3c4898fc312ee0b545998729119222e45ec8fc50c6a16ac1904049928225b40ed8913052e131c2a28fc312ee0fb41d4852f0a66012430088f90526237408280870daa02cc28385051c2102ce5b5874c810f0b541a78819103a22e45cc874d0ae61b6a024c96d0a6614bc16a87f70092237414988f904562d0c2ed88990aea22e43a6404989120b54082824d0bb6089470889c90a0e150402487c31186021c05945db8db22e8c1a743a98a8a0fb44a0897705aa25b41d4860111f20a4c46e81050bb62304461886b0f223cd42c045db85aa1d14382884b10021c8c46e90890bb632c20bbc7850f661e7c3eb884b10021fdc391824716ce099c0a68d4b02ee2c6c02543a98a8a0fb44a0897710fe1c8c1d488f91bbe1c0485d85e487db25dc31a86390c9d0ea64b6854512ee0b541d483ed0206141c2be886511721d3462486350c9f25cc2d58dc518f63e42306cf8300550ea643f884b0e4608a43288e69181a225c38087031b1217942538a51075228622a2cd3922fa27e21f6c2d507da193c244c4690a0a1b5c605874c87db06342de879f0fae21fc3fb8b670f5205320edc913128225b44ba84231f8625dc583897903b6232c74f41db92ea2c1c211897705aa1fdc0ed917f0b56196c190c5cf027a2d9a0edc96d12ea2c1c4bc842312ee2ccc0ed8d6111f1076e4ba842312ee2c1c4bc8b33119222e46cc85050e52316c5ec87f70b7a0c841f682d503b50fb60c6887f109614c44f2879f0f2e221c448860d0cae0e94589884f02ee1512190c975084625dc58389791666232445c8d990a0a1ca462d8bd90f3221fc3fb853105aa16f414b84c70642076e0ed8b668643) (ReplayFast.packedGroup 6 0x156c44e89790e5225b44a088dd0056002c0828315157e070c4688a751ca5227644e800b00561a1c0e18e531c62197c1fb862e8d2f257c34b8e7711ed098e4bc82d904c625c44a0897311f22554489860321e12b9e3018d0a8cb326cc4a8890912ca180c32c426385b2062c0078b730a5e273c7ce897712e225044b788dd12aa244c8428ae7062a098c06942d9801e12ec4bc828b05b12ca67b08c390c5325cc31f896e884712447df84f687db0954733849119121c54314800a85b33e64211818b12e20fb4149896d1ec225044b788dd12aa25dc4898597062a17ec3948b1b01a629cc3b0826310ea1a840a48b2905b12e2e12d8d6296d7439c4bb442392f2003c25d84228fdf1fbc831876296373f0c46e897712260b54037442383160a4c211828b163623443c88b6b12d92c6e0c5800f16362dce24885ab1a4e196c7de8da1176a425427b4b6b92820c5446e897712260b546414b1b92820c547f747ef8fde41f2541d05122bd062e00784bb031529f6468879120a2250446e89131ad224aa0c5c96d0316273c01d852512f225044ba88dd218624ac0828c59191d273e25e800e89471874489424d87fe002a0c5c00f0922128c0c584bd097625e42218f99049a0a5412a85690e2a07f440a852521fe232c466887f1732290c4e78fbb12f2290c7e38f651ed6327c082897112e6430c5144a4397a626c4481860b12bd2056007849122b239ca32cc9b9124626cc8788908849b128c0c58f9912f23d9414586590a4a43fc46488b9128209344bb46598316003c25184bb08860a2c25e8e731d92320432c80052246434472946599ce6124432c8e0909ee024c00f842d085217542e6814f0b5a002a32cca8303fa019c38a802501de30821f7c4f71d9a13c2126cfc312260b547e2418b894609344bc8f89001e12ec4b8871d097a062c2928659119e21ac4a083ef12da25d446e90c3020a28a21f7c99d22ee0fbc2c0418b801e12ec25e8491169639cc27c85130a2a27f440a89f9009e0e6c0c548159ece402440a894112e23b0c2f18a7d14862b1618a8b1a948726748bb83ef0b05205680489a5129226a44ae83150bfe2b120c5c4bd097600547df84b700ce009407782b721323f3c5218815031606925abc4ef08b6144c2414b5392e62c6e7e686c4958b26944d3871d0d8a2d4c5db4ab38eb210bc4fc4a51a37a2482126c24d0b5e16b438891b30946003c25e800b214602642488a0d1c8e155c25984030086006c0294a298b022a2c3f746598cb2418c32c87ef20e909368d984a3001e124438a824504b609747cc897112da2504489897512f2002c4b9917f062a1cc45db8111119a233c46890bb173221ac3c88855115612f425d8e730c6a23748618525049a1b5a4e7c94b11ea25340b9874e915717343ac838f13f1215628a89fd14ce05642e744a3801e1244251825519122a1438a8e6710aa002c89380990c5229a42ad802b1b8e070c7298e3105d20fdc342862e8947128c44fc52f0885221e0f78166909f07c40b3482183e60c12299c42b073114be8a583aa8947003c2488a85048a3e642518fc312e22504489897512ee25e434782d5062a1ca40888761217601bc1d444eb8b562dcc2bb84f489470fc42d5866313f214cc3ac41258a5e400a007c00f12d104465ab8760809335f43a3400f80920a240074049824a04445838971024a2ff4024800f15e63d84147896d122625bc4bb88f912f2165c2fe87290a62091c148915d0ffe200c40088731426232c5fd889f16ba315c20b4125801e0a24024800f022204940e7829712e20a3c489896f12ea25dc23388f8839f0cbc0b6ceaf051e0bd2092c96d001e04940248971051e25bc4ba897312f242ec2fc85310e9d0496024800f02221df4716800f0efa110c024c00f051204440248b07001e01245788fc3022204940b6897112da244c4b989792176091c0e78531119633ac400887f0946213a193c291098905b6147800e824b16ac0928d270cb636842e7816d232622a434c838d05ca394c015800b065a44920b6c23d1f0a34343774049801e01241478f5f12e2244c4ba897311f2091c7d28291110a201c8ae405fa1761d3a024c00f15e20444024800f15e22ff44b8828f12da244c4ba897711f225e485d868f0c021ca41238b331042232c1938325100221fc73f816d00be17a21f8c4eb07e120865ab8f728aef024c5c143f194020fc2275c66521c9003e007896885b30c543948c57157e272488d89e51186040c16c8820801f04442bb84eb001e22ac4b78b072195003e2bb84eb1ece044400788871f1e22ac4b8894112de25d44b988f90d122aca4e2c94d22ee397a455c28b001d222e129877e910f095417687530eaa29dc4fe91b703ce394c824483b800a14544fe81512091183630689b48f7325044b7897512f225cc3b3cc7d11f11966804876689d70444007883b0bce2c1c27545e784aa16e40e288871eb61a9c0158097057244fc71844eb801e044412a86590bce18a4645883b0222003c12a8577234e19642f38f6109d6026445544eb8c52095463380f3057a13ac72384f9111518a604c870f0c521ee427b48ab867e3dfc15a84f9057a222a0bbc75f0e5205da44ec9b312a226ac4e08e771211222e4b6894112f225dc3948b6f1585221e35481c31eb505de0bb8950907720ec00781110aee))) (q (q (ReplayFast.packedGroup 6 0x40243b088cb119221fc45c8c911fd20fe65ec8f8087eb0ab424b83c70e2628342b9851f0836003c16c800b07ea024c27683f9056606e40df801f005611bc80343f98e1e0fe486788210b9d0fe60aa8e2e87eb13cc23682bb1f7a06fc095802b1c560fcc34042ad8fde13c404984ef141a106c007800b07f20fd423e82ad0b252b161d285ff158915ce00782d90b5615cc2888ff3170644a48018ffd0fde0ffc8b14573941a39842dd8573012613b45c190548ae7003c2dd871307e239841c985ab08360b642798ae1060e3d646e3833f0386280409d814f098215ca570c5ab057618942e645bb9cc228342dd4a758ba207c42e6441b801e0b6420d84428c4f22f445b887f14ae42f46484049848e012220dc00f05b2025c0138bfd075629d47b28ae1060e03945dc8979128240243b088cb119221fc45c8fe90c4e3e1c886841b0b252b8604b912300d203d42c7905b09e244347de83f50e26108400582bb025638aa53ac00f05b20eac01380250d96025c1f886c5072629d40c48a83060e15cc005849904ba2a122b9cbfd128225e42d5825b038a2e2c2b9862d057204ec2428fc30c6a0af409e8aaf0e5230e445e88b70fee295c3b08b671a792abe4c389b312ca23b41a2890895071b1404b91231f1529d636285ab147e2abc0a78ff31fa91b1601280271789189e27c850d0a223fcc5cd87471676013c7c082bd04aa057413c43c5812e416c278910d1f7a1c3c56943ab8982003a16cc50f167a0eac75782f113f2109c3c5859320b60ab6260810e801f003c25d800f00be15646c582d9001e017c2ac803b078a1b1415684911696189c25e8067229a115c52a4a0f928225cc4bb90fb12251b16007805f0ab200ec1e286271ce60b64248802b066a371460b8f8f1ece25bc343821512e2383c3928ec30a46107c211839b0bc621f443f889b16d6443a313c027141e0cdc7c191748a8b009c6b843c58ab21db42978771010e3a84516845308450b66007805f0ab200ec248854505b20f148a6845308ae108a1e2c55900560cd43b842d98fde009c6da904080bf003c25d818b05b20a3c579805f15c10b6602f818b05b20a2463842d980be0b647d0818b15e225e4804897112da25dc5b4892a85b3003c25d818b0efa017c790805f0316003c16c828f15ce464a16cc18b0efa017c5fd82891f323c3a02fc00f0976017a09cc87f16b9030e8bf897080bf003c0c58bfb16a60b6409c852500be0a4406185571f3225dc84a82370d3a0cac3438215078a0af480582b6878b3d944bc8a750ebd030e007818b17f60b6409c852500be0a442ad855709221fbc14484b300f2002c84a85ad065608dc6878d0d0dda0e3c10a8cdf182642aa03cc25d013200ac0218697018601e202fca4312f225c402f897286f32de436241398316189c5a9800f1ce63b2416c849105222a0c5a583790012096c38a8139078a0cb419580670056382425b844909ee28b40498523085a1b9a1e2c2b305760b946f78fbf084a0f1422b86e686f30a44248800b06f21c54572832d065643d2572c491001629a470080671c1212dc27b83bb1c7a421a541c00f052239cc2488a8306a60cb419591c70056148c572912a8c4f2d4c0078e731d920b645fd818b0922110c3f782f50c4e16b40058099224613dc195841f03920b94729462789221fbc38a825502be173a17ac42d0d010b6600784bb16a6062c007849116e60bd416c86271716002a313c55b0aae306c89342f5801e12443138b8b05ea197c896800a96e72d4c221800f16a612443f78b7307e22a1412e82f50ab6155c0c58c1b001e2d4c24887ef16e60fc4542825d05ea156c2ab818b05ca00ac0e1800b056e0ffc26f84ea85eb003c24882f51ce52d4e00784bb001e062c1488bfb04c60cb42488af10efa2d2c033832b16a60e6c6954b5383162bcc5fd8a4304c60c1c3be897116a625e2610c32d18370cac0154bfb851e062a541c00f09221fbc764912314d2019c70484b709ee002c049837906da148c53ec42d0b9929a60138025012e002c86681c9083e42aa313d12701320cb41958a6900550bd62918093049a13da131c2f51d5d03365e88dcf1f6a033414d418b84c600ec292818b0c4e469c53e8f9912f225c47148c93119620045414bb59262251c7a588fe974724ec4a88f4b12112b9e25d913894fb062c31391a704c600ec292829312f238a464988d10f2225b446e89771a5224aa313c00f04c600ec2ab8525031629f457384bb0c4e12443aa875115562a0405c84f50806001c004837d04be305253ecf991f8629f41498fb3235a379c1918c871bc225044798d61192529f64bc8e2912da29f46494ae7801e098c01d855b0aae062c73789fd09ba3c7c015426384c612ec0074a7595922ca24e7c2552092024c34b489d9da225ba40ac38d1a1d1fbe2d78ea68d2f44ec15c45bb83fa3a9c00543ed928223e46b0891285b316dc1ff90950d523722131c97903162e841f68f65001e0b641318f990922095438a88150b7614943f788cb10fe250444e86968b77003c24882550e2a2e847398ec906f216ec09c8ee5085a10944afc6ef0dce083c11f437986fa0de421146978d2e257240ac8150a4a1fbc465887f12aa22764b8897315ce23e240ac5af102a07f21f6c9cf001e0b64131849104aa062c5d08b731716399c1f685250aae) (ReplayFast.packedGroup 6 0x9c04b82310d9a1b142f383951eaa002c88c8ff31c6233a2118c2551e7a11dc71882b91dbe079c7f991010d05043e00780ab0756130412a8165043a389c8918235082608c4015847318ee1a9c0878b611fe6013c7e7441384aa310c3748e311eba1a0c5b081f120910eae0b283ab05290fc64a082d5122508e639485be846b08fc0f081eb056508c60138a830d99059614580ab001e389c26082310a96153c0158015043a05946e385010c6a25e44a0897712262c9c2094165846a153c2a58e270b0e1bb43778e3b0472069412d81f102c908c61458230878b3fcc8744231815608c411a8025001e130400a821d1c4e2ff41f88dc71eb2140462181a503e23fcc34183c50bb90fc60558231046a0094014800f0982005410e8e2707e2024c070847918ca20842218e3b1be206940f88ff288871bb42c683f505661c4c27783e512e225044b9917f0885137602e88d888f308d400784c1002a140437786870d5208e42c6871309de0f944a08973088725dc4b78a3112250fc61f8841b1fe637bc50f441b87ea438427843f1846a140437782150472163451082b68473009401482151c760aec15981a50126433a118c28b001e02ac26080151c4e08c419f802b08e6043c2888ff3047231dc0f381f11042069474582b2846302ac0078027012e08c407283f10d9a0fe42c986e70dda07b47f943f988ee163488643f1801e02ac10e8e2717fa0fc433083c522e10fc600780ab04621b1400780ab043a389c1f882390346067c7f99171141a416c7aa870f0e26354409d43f1801e025c5fe86ef0b1a13c41e2c48512f23d844bb8971128225bc48985971c6508c604b80270982389c8918a8300d21b3407a858f0b2240c488684210dcd087600780ab043a152c2a78231075600ac14a83c51b8e08341098a9d0dd219c477243c5878a024c2a3867d1f9e007c23b8ad915390f1612a8b71057638c41048a9c86e7083437642ad8012343a118c0ab001e0874145854f0a9600ac1188525098225e47138f6517fa250418a8b1b157d08c632d85ab1b410876055800f1c4e0874118802908e60cfc89182ad0982043c28685111fe611bc14a42ad88e6130408785111fe619f411c8c76821f164c070810f09e202fc6264231801e02ac10e8231055a13041b9802b078a14342888ff3167611ba1e2ca0d078a273c0aa815d07e10fd650681bf036a0fc6874800a878b38c417584771bf10dce2608294855b003c11884c1002a00ac11a8a9d055a14440498bde855b08d433e801f0a02056471d81a48463349c32d8fbd225a2c041c984770982445210ec00f1c4e009c012821d078a1b34288858d0cfa1b9a10ecd270d8a2a0c7de8b011f0d061e1b983928157003c05580e781ce285c23c40ab801e061c2a5854f015608742c2850d1fe600ac1188cde843b02ac7578443001e061c2928abd01560a2400780ab0b56061c148821d09ce0ffc800421d87e20b942d5854b1c8e13ac81a805109d22e0c08680c88157003c10e850f0886003c10e850f1fe6061c288850d09ba137c2a7854b0a4a16f4156897901560954718869700550ab62d581bd170618c210ec1870a4a087455e800e843b087444f41198e6225ca055cfc308363d945fe90ff07ea0ab446588d108323b9c3a087f710021e444a083151ac2385c5b38119069237340a680ab1e750abe3f98b66843b003c0c3854f0a4a0eac10e84aa855b41dc46588c910fe22e41fc421d843a2a145c584eb04ba093210ec497093213a4273800b1476371c82f4187801e0b640c3844283fb29d44f985cc830f15cc00782ad05b20a3c0c384f9043a0c1c1448a431eca2ff47e18977200a402429f81fc843b003c0c38ff30a22143427c82ad051e290c16c8573224611bc7e1897709820abc383897911f240240fe88bd10fe2d744b841fda18225d20c3c00f055a0a3c2b982d9030e0c1c196832b098207f4242828914863d947e1821d200907f650687ef09de435c0054187941a003c156828f0ae6147c16c857703fa061a2bbc00f0982121414482af9eca3f0c10e89b51376419c492421d92e24024521821d048e25a47bd8d4112a908767c0891111aa245444183a51b01061e50687ef0e2a13c42778fcb030e025c04982af15a6007c005821d21ad15ce00782d90886003c15685730aee0ff41f885bb0e26308429b45ad874a05cc81745779cc2283482a857709e515ce1f885ab0a223fcc5c181bd1ffa400c27290aa87f30fe4648446f82ba42fa1fac41b1eca2ff47e183f508de3c4483a8627170d106e4c389b3138226f44b28951158a26e21bccff30bb90ab600782d90886106c00782ad1fe60de419f85730e1e28040a98f948ae7003c156850d0ae6106c1bc833f00522cec7f987ef001616b438a82ab09ee3ef453a446fa0121d821fac8cb119221fc45c8c911fd22e6c7c04379801e0ab47f984f90ae60b6489190c50fde002c2d6871504aa0de40ac85cf0c6a25e47e18f6517fa25dc313874286f318345218fc31eca402432c8ff107ea418c788907506f223e459a8639074a377c49f43f58cb240247b28bfd08de1d847e886270c7242e21bcd0631e2241d41bc8b86855b003c16c85731eca106c5fe82ad0e1e12141fa83071772280419f8f9502aa053c52190052012196423787611fa2232c31c8801135e2534057891e88df)) (q (ReplayFast.packedGroup 6 0xd420dca831bee00aa1fac187224600d43d984810fe60ed44fb800b0e2a19443648edd08360fd404982b304e6433a3f9c5f30bde0864364448189020f0c1ba849709dd1206240818700761ecc33d9123006a1fcc24b871509e2095404b802b0c1a20860c085f28fe700d44fb800b072a1c5431386c908360fd476e809309da0acc2178ad08f67448c01a8a831cc2002c366c6cd15491d067a08c008d9b1ae40154187806a16440c346a99676278a353c035141a278a272c3b51e09061e0c381250076139428989f908861832338c68b12e5196669b89a2854f0c54088418789ca00ec01a8a0d054e061c38984970016194436483f51dba0acc1778e3902cd19462f88183026241cc01546278bee300409890728c1b42a42a0c97312ea1a2c4bc44e5806a16442a080350c1a27f48628715024a27dc1da84e50be6060486641258a2627e44fe851513b206f4092460d806a28340c38485092e002c51b817f073617c434385bb92822ffc2dd45bf97fe25fc2c289ac8b7725a44b689790b0b14c42c241878e2a13bc278818713ed0a9e2dd871313ba19a41fb8759054e13ca2ddc715222e288433587588a8300d42a085918b62278c59d85131419150601a854109f214544fe90c50e2a096c12e800b0ae61644272c9fd06ea13942f7909b0d91164601a90cd030217c4343894112ea2ffc4b4896d12f2430c6fd82c88b0b2aec1644577985e25ba2b9c9d913bd150650680e7092e13bc278818786ea025c0bec5f31c7617ba073c3c3146e002a01dc0350b5200ec24887ef0e2a09740058f430be617bc2118f050302114c1ff86c8807700d42d4803b2246039c0138029042614fc0be83b70986061c5718a3702521adc3d9829482fb1314280828d0526320471f40e7806a00ec89185a909d6130c073829504aa1c5424b852f1eba05f41c88a7c8a5f16a48b687b282fb3d741c8866516163a22073c03b006a448c27585a9051605f47648c810a5e0bd42e785cd029e039a297d123183a002c195c3b5071a22ba0bed123006a16a4195846f012e00ac0be81810fde13bc2f9851f86ea002a195d12315063984015832b001513ae01a85a9098a0a3414981570012125c6878715071e147a0abc5a9078613ac51f403b806a16a40ab80270052084c29f803b076e3d3422685410a5e3c345068391030e27e461545418b5221540bf8c6e807700a401d852f0a0114fe229844f0bdd14be28989f91c7d140650684ef092e463471742138be2115c2f94157806a055c29785a9042627f453a90c5071a4002109c46f0126299c2e68759072227e20abc0350b52055c29f85010a82084a29fc0350b52144c4fe90c50e2a29d428fc3931f563c12280c5a9141a11bc0498a670b9e17344558fab09d746342f9446f89e62f7c20e8ad28427198c69a8d6b0b99055e01a803b8b523d3c42a8a0d001643a433c88aa806b003c25f800f006a153401d8b07001e00d42a6803b05b211bc7b0876d0d0e369419b8c75097213042758a1d0d76114c2268f671f1e44544a0897709f214342888ff312ea2d9485f813d02ae2ba4280887510fe170c1094501913622f45a18b87120913ae7af854d0eda0cdc1838a1d0d76114c226911509f211e65938a0e88df003c01a854d0076369423784eb21ee2872237c035001e153401d8da5066e0cd463a876d051a00ac229844d222a11e428685111fe6126423744eb801e00d42a6803b05b2369419b8c750eda130450e86bb08a6113488a8ff308f21c4c24b8a0109c62c040a981b91c5608c415c447989ee02641558ab08827007428685dc806b003c25c803482a305440054035801e12fc01a43739b8e0dcc19f43c98b3e18621e3c60116850eae4e089ab137a25444848c7d137105f601280291402053c0be435b848e33321aac10f00150cae12d8ee9154908c63c08820830f039c1d9410f84ba2a9a073c38d001502ae4fb82b280a31a3c0884035801e039c0878289021e02ac0078035065a0cac118800f005611cc2a5805102ca31dc338867d1fe604346f8405188e6152c376823b06aa3fcc2c940358156003c08780350982061c1478050830f08dc0078a9d19be043433e8c44806b02ac007810f006a061c118c28f09820146489824700a108761238d40842725fc4ae89a50ca224020c3c00f051e464c36684730a96059454e8c7705ca30ec33e416584763fcc1ad8592806b02ac01a810e80a325a44b88955207e25ba01ac00f006a389c2609091224601440348b75005611cc37686e704763fcc34190e907e60f1a028d091150600ac23982310dcd00d600784c1051e464c01a847705ca05943748051047622a40af825b0565059623b82e50ce219f43728ff3021a024c70180c880a317540c385ce806b1bb4373823b0cde19f47f982e5021a024c0648593221a014401a8e150a9601e2087c0ab043a043c23c80ab021e0eac10e81650792084c1068412854738c41518def084213ca209cc430dd238c47728e530032104a1e4c00f088638c423b83c8888709545b882b3012602640f19048879325e401483c90dda1b9c10484431d6511e6354847889bf1ca43b18ac91871110e32f8c650732024c7ab844288f33acc4bc4443954a22bc005410f801e4244087441383e242fa1e3c3c7216d08c68078c64821f059410e80ab001e389c1d5810f067e) (q (ReplayFast.packedGroup 6 0x25c15a829106b23be20c3cba1224600d40c3800b092e0b247648a6902fa00ac1da82370d5e1a7208acba1224600d4171825b1612194401586a3012e11b415a81150036031c5ef4115860a0a34034811501e90b8e5d09123006a061c00584970592059c1ba90cd09ee1abc04985f10a46082c21684250dd50b2627784f1012e147c0be4187a246106c632800b0126280452f416797423b2401a85f30bde002c3578e3b092e072404b908b19020ada01dc035007605b489181670922061c01383c1096e12f40334187806a059c248849f006a00ec0b6816722460fd40c382e309222c3c20882c909e10b8e2489123006a106c24584ef1cc2187c8a74187892205b489187ef05923d0c27882e30fe5059e01a803b02da448c1fa818702ce1204306850104b6110c15a84e30e2917161db8f0c8887110c4bc450187ea00d4500800b161e0ef44e6448180523b24109848105ea173c2e681290852072486f44818d6e2a9467283bd00150fd64f1803482cf061c01d816d22460fd4280825b006a05b476482f5090219443648cad042a0acc17081668a030fd401a803b02da448c0c38ec905ea120427c800b092e422c3f983b512e625dc4b78bcb117a21d41478aeb222512062e785cd0fe60db421489f700160b9462843f5830e00d401d816d05c6122c20d42e382da106c3328b830a6e024c70787130c4a13da0c3c03b006a283475786a7030e0fd43138f6500160b8c33d853f09de13cc242809309020edc109840d146e30ac1c08bff05120af44bc8f8f1ec225cc280896f1652166445e87d110ea091c2e289210c0e23c2280c9ab137a2424832892289033abc33d89f712f20e542218c2b056606e400f842f089a11242fb444392ee0af459488b714ae25a44b689751c6e25ca206c21318560b94217844d089217ba171c627141a00d4109853f231a30ac28085d107220b920c3c03b141a00d40c38713092e103400584430ca21b2476e821505660b841718166888700d40c38497141a1034005803b1d5e1c4c29786510d0e1b2410a82b3057a25d44bc8fc312e625a44b6897716662b24625440d830e00ec7578a0d006a2a0c36689fe830f283401a84ef030e0ecc4fb8f6f0015059e147816687670dd43f9418780762834730907b0bb900ee01a803b030e12441d9840d2246122c58789e3090231cc221449f84b63dba240c035030e1244206912313c600ec58783b30916106c221cea708233b240058f4306fe107c2918e0f213a0722206c035030e0ecc248803b0a2627e420683c1096e12ec5d789e30cb11036289840d0b621aa2206c513024a305459d825b1e861fca1d9c491141a13c44f182c98e2a096c7a18fbe830f00d40c387110b6616d400580992246283423689fc830f061c0148027007600d422183b715c61134164840d22460ecc0048a3715f23c321d9ca01161e0eca206c2c9006a061c014802708862b8c35b8687042605a44fe90c50e2a09144bc8bff12e61cc415389408593061c01a8029004e110c571844d0d6e1a1c10981690a7e0edc01d8a0d0c4e13bc0058485185628dc15e8f0d07020e5c21582c91d0e25e44b48973128225bc7c78f6117fe0c541d584df12ea31f424f42c997fe4294164840d137e12044a9440d881a227c2cc87311156091c490890f082223c2455c1d50a7232d43ff8d9e913f26e448f440d913e22aa164cbff14a20b244df840d12a50b265288247115626e42cc87310c6e14e44c2899f129e232416449b9929a26dc83a8905134f08ac45148ab92923d8c4d3873116b1110e0c3803b006a110c27c860d0cb2448c7b08f651f1e25e44bb8bc912de22fc45b888d14ae22ac1de800b13ee3dbc27182bb034e2ffc81b8f71180e25ca455c03b0cb23d8401a860d12f225dc7c784f9179222fc5cc91230052009c455849721ae2c3c1bf48ab93ee002c38a8a3709c62bac15a82bb057a069c09885f70d0e2e148874659806a00a4013851313fa0e64862871504b609744fb90f9077a435c5ab460d98e604942454443830e00ec01a8a0d07ea189c4fb800b072a183438a867b090a26e42218eeb089e10bc71888aa888725e44bb867b1f1e3d9401a8a3715d6110c5ff82bd1c622ca41f9842f117e22dc22e8b9914ae40dc7b886d70cb21a2c85849b9807600d40c383f512f225dc33d8f650c4e0e54506800b13ee26e4775844f085e13cc049801f03720acc15e90cf165241b445b817f14ae2ffc81b90a90eba1ee24dccf6112ee25bc7c78f65006a28dc5ff90a91a76091c4e888bd0fa226be2cc89728c4f00a4013849721ae13ba306c035030e0fd4506803b13ee002c1ca860d1dd6113c559862705da22ae14584428c4f0e6c38a84850c4d227e123891a8c4f084c0b4817f18560af44bc8bff14ee18d408c90a91a76348431389851ee2129452690368c4f046444f862720ea350c482489f9ec6091c5ac460d941a002c01d8035146e183417684428c1b061c506803507ea002c51b803b0c19189e34590a889032494206c9bb121610344d643f5941a1adc730914e830f00d40c3912313c6061c891803b006a0fd4245848108361fcc1da89f700161c5432884e31b6e1b22240c03b030e0fd424584f922461204313889f0785189e27c80350c4e227e24b871504aa1ece6a689128c4f27dc00587150c4e138c51586c88903) (ReplayFast.packedGroup 6 0x6d615e8f611f1e3d945ff81b50f721d1445b8a57060a42a211cc48102b108ce338897482b300ec16c803501c6280484580e70052084c29f84ef09ee14347f98099001612e41de837f030a13e40b48fc31eca2ffc38a8293048a25dc25f839902b2173c31a8743117a200408ad08912d1039e22183fd0d6e22b45008ff309dd038e01d8035022a08e407180050012096c584802b012e0fbc24884bf09820fe407383c30be604c415c82bb06a2039414a85930a1a38c2071c0350076045411c8a010376002c16483c50a1a090c172823b046600ac19680e316e9090e01d8035022a08e450081bb00160f141648233219a0dd412142338466163457b4243806a0454500803b047206ec16484f909720b64845817d012e2ffc260858f00d203d4183847884731a8c06e816306f20f1424883b282c706f4330862c822b08e401a803b0922058c004811507661fca11cc48102c506d612189c082c7045401d82d9006a28043f9908b03763d0c00582c906da0dd47f990cd09ee06d453a867b047237941478162847300ec16c80350be21a1c27c8a01211608e41f8897684732ffc7e1897912ee416411c41b5836a0094845820b0302343c33d816303ea38f438a430597fe25e43ae90368547348c4d6424392a20c541d54115806a00ec16c8115060a071412d824309220aac196809705720af41ef86870822104c15190e51c61104e0048005097e0c1c01a80e71ec22ffc4bb89790e521d844648fd1117240cc61c4411806a1244004800507db12fc0ab43df892200242f783b3897e0f0a182ca830d99090e240811580760b6401a8a0108260de408a82ab2246106c005866707fe00ac35c8a7a822b28043628c1f001500ee01a8115174200ec38785b50b62278c04c8a0d037613dc764802907e610420ddc0990486283201dc035022a00ec1ef8009161206ec01386ad15ae2b8c2f78eeb067e0d4c37641bb837600d408a83df1612096c0048ba100760c1c155832d012e0ecc24883050a3e0f0c14585230a8a38c417482a308ea08fc1f685ed0dd50fb615e85f10d0e0fb22a2c25b000a0ae4095904900363fb45ef45238d3211bc0aa8523018a3f4a28fc25b0bde17cc343812902620ae415e82eb14820fb64bc8bff1eca1d8446488b9165225da182c3df007604545d0825b006a0aac19683b309222ffc242809703763d9400483070a3e0ae40d3812b026217cc2f883c30d0e0c144bc876107da25da182c5f10d0e17cc1cd8bff1eca15144bc848b0ec225cc18288c90c7e166483045458be217cc57a85cf07b61b8c0d2451f99022f7c280c01b18fd06ee1ef825b022a2e8401a803b060e179c35181c51952110c2f8862d01260aac0b4817f0c6a196c15c832d03760af4248897917fe3f0c4b489770e521d1426f88bd100214c470b8918891725242df899887bf00d408a8a0107be1ab429f85ef09ee0ef47d343df822a2e8401d803505560cb4077809721160ecc27b84f104ba13e4005837514c21eca171c19d15e9045601a811500520b8c38785b30b6a16c40058099141a13dc20f83df1d92104629181c9018e394a1efc11505c61c3c01a85b50b66002c04c84f7141a107c2d88029004e00ec4fc8e5318be30cc19f42e3822a00ec18382e307be10442458035088612442428029004e084c09482890a023f0c7b28bff12f225d44b9896f0b321a2c5db835b122514067b2849117fe121401a8e2f1e9a0a44343897912d21d84465884b12da14c44f4444387fa110a245c2e30903096c7b78034846b1664345823488871adc51d43df85c6096c38a84111d5e138c1ef4411807604541fac029004e0cfa1efc25b0a2627f44fc81b983720ae2171c03b022a28040c3871521e6002a08ac035022a1c3c2d883f50d4e0264121d161167506ee12d803521160ecc0158f93109e37da08ac03b0376096c0048115060e00d4155832d012e0ecc2488bff04863d941ac87f30be20f0c1ec817f025204c42618af505723d847c783ab057a1d144ba88b71186295c3c889c51b2e254c67a890a848700d41558097065a009412d8307038a0ae412182e31f0e37bc31842e3857a00d42488bff090a0fdc71883df16561a1c171839b0b750b8e2f98a3702d20b8c208876111962004835827e88231ca477d890912a2269c49143df801200140ab84c3052a28dc0bf814f07be06921d9d08b1ae106ee01d8c21022a00ec01a82ab03761fcc50080972116151427b837513ed06ee04b86c5001612640dd42ab82fa2a2451685f08377422c27884f71902107c1ff85230016031412e86971dc1045601a8591007600d408a825b1ede06ec1ac85f115120cb404b82aa86b3086c36442ab806a00ec08a825b182a3dbc0dd830702fe04c415c89f90a2611bc15542e3937e254c49289a712150aae5ff87b8846b1cc430b910b176d06ee12d8f0b037607143ac89f10571045608a81878932307a08ac00b092e1c5416482ab0a2a13dc2b983b2807700d401d8ba12246045424889e315ae127c0c382e2822b00ec5d09123006a278c08a802700521ab41098ae30bde0ef4224800b04b62a940bf813118560aec049823506ae1bb211ac2bd073608d45ed867d0e2a12144bc8f65060a2ca445b8a5712d225b45618940860b2ffc7ba89a1130e254473684a4822b2e848918035022a061c12d8b090056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x343c0af801d072504664c381f711d9043e29f837502f9026635c8632810f01e4043809881e3250447c895512de066446e409980f202642ae8035005603a63608be0813300d403c8099152200aa04cc33501d1025e35f83bd0bdd024e5488a1c80f300d401d80930b6616d42d88079012e03cc0c34079806a03c404985b50e1e00ec0878099051e0a2414889e30232155c2598078823315b464584c5030a3c7204cc10f01e200d404985b10b6a1c4401d89e3013206fc01486af191612c42fa8a8902c5043e01a80f10076043c0929090821f00d401d80f10b0e152c1b981190056043c1048af6823300d44f1809281e300d404985b10b6a16cc01d80f10aae12c408c40f1836a07b401a80930b6a00ec2b68c8b08aa116407885f483eb200430e41ed807606d40f68455096215b20f6c035012616c42da85b30e2200ec08c8029001602640dfc33f037506d601a80930b6216d42d9803b0a92152c25f83c30233046454483590be9046608c802b0bea002c0b1c211021d0466849821506a9024e01d803500d604645d080530126153c2ad809701e6058c3898a0118ce0aec82f865105220af417281a70d0e13144bb869912e62e144b741638076024c01a811900d60a3c0798097004a058c351905f1b65058e01a806b0126009401d854f0ab6025c079828f02c63a9c0c3c02503d9058e00481850be60ed419341258d5e08dc57b8c430b16337a08cc03b0126025c079811920be280401d806b012603cc04b811920be275c01a8125150a0974005816306da0a3c6874163851e3c12092c03b0126156c0358bff023203cc0b6809713ae153c013852502c6061c1cd83c306ea356c27c8ec9234618ac3438124830f00ec049806b01e6025c08c905f006a009407885f282c700ec049855b00d62ffc07980970232417c0b689d71f8614940b1800b04ba319c29b846d057a0fdc3428d5b0c5613e4343897712f2059e3948b6f0ebd04967e1816712ee1ca43af88c9117225d4092896e82cf26244d189bf1382259c4d6864918a9058e08c83ff0076024c01a806b01e6356c01283b50be60dfc21482e5051e38fa092c6491791046601d809301e600d408c8025004e1b2412d86508233024c01a802500d6009c36485f101e30a3c0c240e3830a41ba049c03b006a014c01582ab02b2024c389905c812700d424f80350076014c155802b02b2043c0b2817d00d6002c11c8375012616241ae409380d60b9428684f5054a1c52035c03b0a4a00d40358ba100a6024c004825b161200ac2a7855b012e03cc63382bb20be194415e81a7025604c434385f307360f0c0718485023238c434c8f6101e2122c4dd8b85138104667e1897901e32ffc7b28177119222e44bb8b290e8a18d43d840e3a11632042808b36812700d401d806b00a62e84500908b01c61a8c0b18ca7012603c42a781f481e30aac0da802a81c700d40358a0121162e8401d80e3004a153c04b80f1001604641ba8d5b1d9232040e48d92823300d401d806b01c6009404b80f30ab62ffc5d08a01211603c42a780530a4a17bc2f981670d0e05a40c284f507ca169c171897902ee232c46488010f3228cc4918e9312a1038e02982ab01c6002c0158159021d038e0298007005608e435781650b0e1bb2035c03b006a01ac071825b1ede13a40df802501e6417c364865081c7061c4ff80e3030e01ac01d824d012e03cc0058119024a1f8208cc0e3007601ac126855b17fe00d40c3800b004a149436487f30be20dd40c28d5b10aa144c4fc8d93034e25e408c903712de23243cc897512e61a2c51c424d806a00ec0c38715001608e40be850f06ea2cf471e84f481c701ac01d803501c61c4c274824d037e009407982bb20be04c436485f0837f00ac0df82ab0575093650080e3806a127c07140e78e4225e2071c06b007600d407180e70e2a097400582390ab613ac1da838d115e1fca11cc56d1e8605f2073c0e300d600ec01a80e7047215b40be82ab224e3d0a11cc0e701c6422c01d809703eb03c400583ff1ab613e42ad87b281e303c40798eb881cf038c035803b006a1fcc073802519160564155810f1e85039e7b2908b1f8601ac01d85250056156c04b80f312f22ffc81b88c91172039c0f6c9f70377141415d40e79f1e0dd44bb8d5b09f22f22071c035211601ac01d85490a9e05f4155908f036a05647b280e7021e002c1b685cd0c6a25dc2928bff01c506d635c81c30c66043c1264165841e082c2f84159842208542f840e7807615245ff8f8f1eca422c292897701c725e481b88c9117225045ec891280d700ec01a805388aa11642f7403b807600d407185b10b6a16cc388870f01ce056401384b900160264506851105121304029806a81cf00d407185b10e1e039c0acc1bb13c5039e01d82d9006a038c2da85b3004e00a4005833f2245038e01d803501c6039c35684730a7e1bb437381ed1fe6164c27984c102ca0382073c0350076038c07382d902b208e40fa81b48487246c4bf8bcd11c907d612d8009006a084c0948131097e38bc1ca867b05920d441a981f505723fcc0498243003d0b2610981290a7e3c8c7f9840c84870fcc55a41b5847212440ac825b0012001401a803b01c6039c014802705b2084c29f817f025204c419f82bb1856138c0da852f0462173a0dac67b097e0e540da8ab51c61) (ReplayFast.packedGroup 6 0x1d4c3a882ef179d16264bc90510f71159e49e892d1262243434d88d6869314fc20140ff868e0d2411080fe8abb0ccc155454d876a0e341f14543803e299c604450d8e221c4c1bf44818ace055c2b64479885a1472206c23f04120834159420f88de1734014820f081a1b9a237c5cd18ee1bbc206c3e11a190fe60b98a2516b90bde17b875287571d4c3a883998a2e210a1cac571093a265c65d84fd17010de616a822b1b960d1a166c71f062a2824069c80101a507f61cd8be4837f04cc3898711042617c435c861f1ab600aa0ccc1570c6604dc1668ef700520094795414b8b562e0c2e9815d02aa052c0e340d182d217d2067c0d1019e0a020abc1fd02ae153401a81bf08f2066401541fd806a055c0df854d08f22eb40439071088e36945de81fd02ae153401a8bad010e41c42238f8f1ec2369423c8bbd06f20e543b68687194212e44b48973128225bc3938599058a398c12783f9117a0f9459287d0872b021c495437982ae153401a808720e2111c4bb41fd8b5207f423784bf09ee14347f98497072629d217ac66115fe1ba2150c1550b9d08e629c8acd04fd06062cc894882af060401a8bc3030200d45d68239010e0de42d481fd02ae124438a84ef09ee0bd45d9415782ae00d41bc85a9010e08e46508181175a12041cc83ab03320bd43898a01081a150c27c897308de01ec4a08975125616a41ca86390542162c7e14543806a08e40c08bad06f2055c240839907560bd438985a9140210340cc80870a8618d42e7813d02aa25047e18ca1072a40f47738eab1179150e01a848106f2055c1cc83ab0332250401a823903022eb41bc815709020e641d582f50e2628042068087194214421cac987127626f41ca89090e4e093c184828d04563f0c49182bf11462964458816913dd14464bb892b12ea23e41628e991bba1d22206c5a902fe053c5cf85cf027610ac0f38680875716a45718a3d02f9055e0c08035175a0e6401a8379090200ac17a84970932055a17ac03504720de40fe85a9030213bc27b8ec905ea02342a1801e873306fc01a4379847200d40c08511073212441bc86ab1f1e1a1c25d80870aba00d40c08511073212441bc86ab04723e3c25d840c873314440cc8239010e162404382390a2206043b880350eda1aac7c78687075613e41cc8f86875700d40c0876d0d560eaa2c5c28d08d91626261846c872b24ec18483948ae725d460c89768abf3fb482443ab84721a1c7c783aa8abb13e46ad839987ca0e62206c6870757021c6508f6112ee25d44b7841b075625521bcc02706f200d21d5c6051e1108e601a81810eda1dc454886b50a2203ac11c85a91a7245f42378def102508e6288840d006a06043b686b515221dc45d68239092e12640058a370756144c57c847f1e1a00d40c0876d0d6a1dc42888bad0d0e066411c87130932125c005840d146e2bac0438973125625044ba896f083642a447c86370dae0e6445083e50f223e1c6c682bd107508e60c087710a2203ac0cc840d006a1db435a868715222eb40438481067a3f7411c84f713fa0f9475e82fd0ea618d41cc828b1e190e664b9892b12ea25bc20d89550e7218141cc8e068a2300d40c08a91090200aa206c087073606045828771006a1db435a8a3d0a2203ac20684851522125c1e184c30aad0eae3a8875507563e1a2acc943129a1c9c65185990fcd155e4b4892b164e308c3938dd88a8b20f4254453790163ed2164c2c916b914be80d85008a4741347be451f976a266a288c49101de03ac2068a5489671a4c259450582620612280c96d1282244c6b488dc89d7284c5ae44e98b9a29d417a44e3845218f436c44b382f239ea111c68d044512c62da817f0425122e03988dc8903060401a84798d821db20edcd6503b511d616089e488e71ce42cc8bd6830315742af8181005505f62d4817c8303060401a84731be9061e2d8818688e700d42d8855f0aba0aaa0c0c1811c3200d20c0c55d03021acc01a8f47042e08342fa869d07ba2bda236c793125506060c08974889f1c9c1c34181810e00d42ae855912e624ac0c0894112d225b4360901b051a237459387d31036110e7968355851623e20c0c94112d21b0448982bf06aa16a42f881690302406c47c8727134d0d56489894112de166431b835512aa406c2618d8686ab0f34588835511f1106e861897487671d541d98750882725a44ba89551ace25c204ac007012a00aa206c40d09ed02ce08280b2882316a453a440d889e0dd41f743f98e56185c5178bb080e7041403943f38b521c521f8c3b506fd0f7e73084ef09e20fdc0468c651a310e766ed839d1491054e2d781530b9d0f16533801f0eb207bc2e743b394ee1eaa1d5c1f3167d0e6644486d6812b02541f741fd8b5214fc58e85cd0f0207f21aac6c1030217c41aa85f4812f16cc04b43959342261c484893b11da08ac0fb8a791b090df6081834886f31dd407583ef09ee0dce1ba8c6a86b30f0c2f743558b660f0a182c5b30e29012616a804885c721d45c942d9917a22e44258e8f196107b676788bd11861fdc3c881ed1d8d0b2643d8dd4854b06d43858344849b328c53c8b8c84730ce43b580eb09ee0fbc003800906fa2e920f6c2d504c906fe2ae8a908243180409041b5874a1c8c0b9805d1d1a3bba0ccc55f1c35061e35c8d1082c70f0c0be4125947e)) (q (ReplayFast.packedGroup 6 0x2b1c06e8a030dce0f741bb8eca89171a0419d8089051219ec4a981570d561c9c02e848b128a37a42bc884908ba22e43738635184d19ee340833b011204142be848b90ca22e4433884b0e7a2d1465885d30e060e6c3a180dd0cf6055c24546818e7a1d6c0c0467d857a059a23ac2c308e919c64b6896b0a5625e2335d177129918f631e857c8a7f14fc47646619312250c4c386590e522a2c55f4395890e0e522b7c94711c607dc498453f8ade2542126c1e51346254c4e0898911de093449e435986e620dc29f83588bcf32bc4e0458f8ab23a7a2b7c9c11eea3bfc2ac8abe8a0723b448489a112a226544b28987020a174c006805d0a0515664658801109615ba1d8c5b30ab105ae00681050f762004419807502d60f5453183b100ae0d84664456f986a28222acc36d15f90cee27c803b067621840c0449b928223744bc892b14d625aa19dc4f902ae21842c543398302469c146803b051225044b688dd020a0cec4bc418183020ce44bc828912820a3446e803b0b16041419dc96b0a562e2456e43398512021c0f2818101123d84146892b12ee0ac44a08979049e206416288b9165216c43518d54856334a446e41bb92de2f2c4b94181807625b2070c8dd197624ac4b480699a4a250201dc289098212e4145803b001216cc57e839b00d2389c8d380e080d30a2c01d80090b662bf41ba80690d4617c40c281590c65038613a855680d30a2c01d80090b660384034897881c31aac2f88185042e19842c3877280d725e40ab827480d3022425c84c1051201a4043892b12ee3f8c4b9896f184635fc429406989721d6c5ff8f7901123d84070828b007600242d98afd0736001c260828904ea01ac03486870be206140b28c430dd22d8485f855680d7022426084b9051600ec00485b304ea1d6c5ff8f791ec20384003828900d61a1c2f88169030a059462186e90d062d840f990bf2092079412287e7017901ae3ad8f7900d5038601d828b001216cc57e83770cd501ae4a0831501d901a668f870900d2013c3b088cb100245e4504859911c901a683a83150301013e46c8559129100ee25f828b09720a24027803b00d216d4751406981120a2c14484b9097e013c01d80690d561a1c13b826f04e6078c06e84c102c22bf400e919703e21c3c8bd86ef1ea6161c2c68f6509de03b418382b303c901a62f785f50b6a061473c820b03e21ba2027c3c31dd600a4338403b851612e4260828901ba00ec57e87111ea6013c04380691eca01ac34386ad0d5e03840dd830701db2ffc4b48979164e25ac6558a4d0ec103862a380e104f20ac46f78df101da15ba035c5f5030a082c10b821118864202034c6ab17ea06142fa404f9ea60a2402786ab0eda1dbc2fa8555042e0ce2027c03b0512013c7f2892a809f24ac04484b9051603745ff828912f21304027807b1ec22bf4387859500d201ac2fa81850052082c57b858707de09d6607896880d73d84343894112ee25cc8c3896e80d307947d08bff049e1c343e88807119602f40b485f50d0e179a027c1e517fe1a040b485f50d0e25e47d08bff009e23242f3404f9172202c1b1867c8077037414584b909820224144800504ae16d403485ef0be61aac3568e3b02d201ac13a849b0a9e00ec19d804f04f20af47cd83490b1e01ec34281e59a5e0794809468597fe1a067b280bd0ffe22e440591550cfb24cc49d8853126d163e2a784f30b1e03d205eccb91fd60a12027c547009e02f407a449b800a095c25c849b1edd19ee64b89c0891726344ca863f13210c0e5d3897a856309e47e982e9056109d613a827905fa210c158c47712bd09d613a804f018a1d5a035c6ab0d0e12e4260808905121b840358e27234e2a0428c81090b2614944bc894112d22374495824f181e2e42035c6350b6a095c0028b6120920af40f9830300d63d945ff89791ec225dc61c88b714ae1d843af81770a7625a20bbc315128902262d48089001205540bb84bf147d05de04485a90012055431382b0808b25e433d80450a8e05dc29284f3197905de5ff817711961eec4a0848b12d119ee7e9846c8c4f12ec51f42b1851219ec67286ab011205543d8866d0cb63d942d485f30262189c337828d1482095c158467b8b5202240aa85d100120f6451f46718d5a3cf2158c97912da2ffc236806b1fa6022c2c58cbb008a0ac418387631196233c3dd886b1282122c32cc8df12fa2d7c4a140898b520224145865906ee0db457a866b84de1c522f6cbc912ed02262d4828b0bda196433584bf07b2338c044466b9dd60f0c3308637830a084a044c5a900160a2c32c828d0bda1b4414484c50d32007c1ec83b707ba349c57a82730cc200ac04486368cc3059457b46598b522bec6724651919e21ac2be89410c7b041446e46379fbe11b2313cce50d5a05f22f6c5a9001612545cb42b185d60ac2220c247057e17b20ebc825104e1e8c00b844103ad0b7e3948bc90e8e103c05282de83eb2afc18a81f51195183639090368bdb346c58a45e793aa404c3b045dd8e621ccc4c841b984b606e22e9c05d0e4e37a22dfc7550cd62f3a194c9b50c021c640b98f99048e1d0c78488bd10020ca44da8f9902e639fa2ddc82f15723c622d3c1470c0e19241164591873e0e8c4e54269848e21c443c89db0fc61fec73f819500e209a2080c4ff0201162e75f897685df) (ReplayFast.packedGroup 6 0x134e2a287ec886b382c229862c865311ac1944161838a16ac2e681611c16080a1cac395132d0ab610985f319ce3eac156441195ea10442d4828f15e21c5414484bb171e057a1d0c3a10e850e162fc8691086a1b5a19fc77b070a27920f8c24716c62b0450341e3849e1f9c65c41b78ec22b246ed41618e1e18b42298630806f0a2412a8161006e16c438a89c3038a134a0b0c2550052070c159821b03c609e419f8b8b0e2a05840f885b7003a06dc0438400867f1c3c24984910c5a18cc210840083c709542a38696806f0a2412a84d303c6071413c89c30e2a16dc0058037056a0cfc01586a70dcd0cfe0138eb7067d134e15982b900e603ac75b802a86b70d6c55f44398eda1dbc5fa8ffa80db1c7c0368947062a01743b0853f1196262c40080870add0b5e4288807109a29b45cc8849117208ac36f86d908721a1c2f88169168e0a0c00686f905ad12ce0b48b46886712942548527174d0e6671083991a09076e39284b280eb0974738407385720acc075833e8023021c27c851b02560a3c0ed82150bc609d40c68297122625044b5829312d21c9c123896d11ba2c9c5a281051092214442588410f7e201c43384c500e601d458f8dbf0b8e15ec1e6804700221e543e087a3010610cc26945e3897a09b44a0896d12d623744bc8e4b15b914765c78f6e87472a4c1d1421583b60a3c04384f9128225b44b5897510a6085414984c5215e218c52b8add12f2142e5498a1d07471dc47948bec842b021c0ed828f1282214c4ba84f912e208541d1895512d625b44b482751b462dec58943a3810e076c147894110a625ac4b684f9215e218c52b8add12f209f675b8a1d0ee21dbc35e8bea842b021c28d812b03b60a3c4a089711ef61f2c18386ad12ea214c4aa85ff12da244c27c83150e4a0c4c4bc87710ede11648ba86c70902085425e8e0f11ba42bc28e886710d210243dd887f173217942f1850b04fa0e8c58f8e1090a725b427c88708f971ab44b9897512d625b427c872510a60fa423187cb12aa21c626184bb10e223723e5c5ff07461f2c44185e290a7244c1d4896d09f2214c25d887192d209d45c048538e4a25b44aa90af0bfe219c434886f10022e643c8861d0a163594641805905a638420edc28f010e146c09584f90a4a244c4a0896d12d614a4295852d0a4e25e44b4876d0ee2287425d84bd04da2a4c75b8687060e255446e897512e225cc2ff883b10d221bc5cc879103b60b4c641484f9242235448c890f122220ee2358582906b14ac5b6482f85ca0ad2409c9b512a6242c7a5893c8ff7212c13a90208fc323e44b789710b2e17f42e147d392f225b44b5841b1d491ee60e2913c8f6713f41d08c268b43168468447ab8b6a060c65685f081c7038c01541f183e2058232fc5b108423bb432f47938a5625b23b9c9ad133214ac4c6474596461d123aec32d05651d267a185ef21f21fca373c0f31641197e30f85ee88ef197c23b86e68e730b94196835c853316c414c40e184ea1d6c0704731926a252c0fb88e683c30784120472b969e32aa125c129030905066f58a4d195502b60a0871b0002092c13280ad19b51c2e69886328e07208c45b461189fa1c1c37a8701117221045e4861109a1081e3af82070ec51b8623584fd1e111b467cb8a9b0d9b00ac2a98eb48a330cbc13142f185de299c28c82f10ea90f4e3058a6d106a2d1c62083d28d8b173c2e6819d085231b2360c5ab0cc61d442e6842910251afe13090a5057e0994842896e8d5b3edc4ba46a98fd21dbc22c87708d4f12ec72d469f91d226442438b80886f25ac4ba8b270e661a3c29f442d90964082176cec30bc904ae176808702550bb617687530eaa10b43498255000a1a64320801f086e1a6e01b8f168d3300640628dfc82570bb43a98755085a1a4c12a8dff03ce007c2af80c5025637f2349c25505da1d4c3aa8a5314ce19e405d8fed02aa3f7a346c7170c92309a2c1c1050b0517a62958d728b7f05cc70b453d95521a7c21f85e88a6f1cdc6ca430d8cc616ac6b741398b5217ca07cc2ef13f616fa06fc1730ec2044446587090271016e39d807f01f20c3429e805b0a6e037a342c2491169163e4018805173220f46018dbb094d14fe38f8cab0a7633fa152c2a50e0e0d121cec24705990cee298858e856315c429f898682d716a42eb892b12f21fdc24e839d06760a3425d828b12aa25dc4a089750562237440f8105083623e44358d490c1605aa1cec92b12f21c847e1839d05260c8a1cecfc3125625dc1588913103222e41ce468394ee11e219cc33b06711a062d48ce50bc33c0c2f945bb925a235c05e8eff1002232c54b41218b760482245ca9b1d6e38721eac22b0bfe11ac00681050b06219c43487df10662e645a383d50bc2142a116c719045a462a0ddcce5077e36442d48d33025206740924181807625b439e81bb0a4a2eb40c0424d927a093c12641bb8e7a0604245867b0676022414481570d0206ec4bd898d0ac62f2c4c841bb8512022419d867b0d021aac61386350dd206ec56385b11bea014c0b28ffa8d032304435857d020a250233dc28d11b9122e340828d05160cec144848b11de055c355872711c2121c33d88bd1182212c43584a50af20e6c22e85f51e7a082c376467b851a1a04477815711c21aac04488e50e7a0cec1448bcb184e450c474863504aa))) (q (q (ReplayFast.packedGroup 6 0x149c5c08d2509f23c9c49541c785163f0c4b880390526071c4b4826f0d5a12e4147827192aa25c44ba85ff006a25ac20d88dd128225b4082897504e220ec2c084f909fe13ec29685290ea21d547088635057a176a138c97510d221bc5cc87910dae14bc31a892b042a1d42137c971051625541498fc3122623740e38969006a25ac01c89730df21bc437984b9051e09b44b6894112f245fc2958105054e0c540fa8a2902f22ce402c845f08ca0b4416989e6838f23744aa8fc3007225cc37b849d074a2f944268a131c6a25d4336828f0aae0bbc26241219866250201cc56f1f860a2c2b78fc305c200e417989771ec20484044897511f22504718892b0b561be43788e991036205c4008a57114a05a42f886870d6a2e544bc416b86da1a02090c8f90ade3f0c170803905e62504718892b057a3d844b8812104e219040b5412192e223e42b78f610b561c54090856f1f860b8401c82f3128238c449582bd1ec23aa4693816b914e25d2090c4bf05c215bc7e180391c6224ac7b085ab0de609cc32085cf0c6a05aa01cc121038e12fc01c41c78ade0a347e1403992aa04842b78fc311ba09bc4ba8039038e0a2c83889790ade3d847e1825704b2002c12a892b0b5623e478286a506da3a720e3c9551f861be437a8971051623e40da8444807315bc7e18f6104de25d446e89550b56071c043908b12d610ec4bc803902aa270c4b486c70a761be437b8b90807315bc0e38fc31ec216ac84582790a8e00e43dc800b0d4e174221dc56f1f863d842d5908b051623e446e81210df21bd483886d112e2250421d82790a8e1ee40da89c312d110ee46e88f90c163d847e186f90de204f40aa8ab713861f6c4b489db22b9071e2b78fc3051623e4090826f12ea25dc49581c712f241c4368843b12e1071e137897512aa15bc7e1828b11f2237417086a5027a071c31746a592ee3f0c35286c785122502352c60b04560b14187878d156d18be2b78f610b561742137c56f1ec23f0c1708d270c820e4c1b8826f1509071e3538392824315bc7e18f610c5e05742d581550242196c69381c7051a022401a896b12e2056c4b690bb08fe270c54241218c5e15bc7e1826f0ade3f0c7b086a50de604840b5892a889b42ec23f41218ade3d847e1862f02b60b840ae801f051a004c4ba815512da16ac043896b0a36044c0058121089a25c485d847f0a9b270c845447f91ba1be43788969022a2d3c2e9444d8a9a0ed423f844d19c9048646e896d0ade3d842d581210e2a0ddc340412192aa021c4b588f90ade3d842d58fc312e20484845849312d11a9e2b786a71ec11a96170856f1f863d84317815d003e05542d589770c6a1cfc2e681c70d4a021c28d811300161a9e1b88a8482270a34026808f16e2032414481128d4b16ac0aa85cd051a25d40ad88f912561a941c9828912822024453897107721a02352c5ab06de2efa0e3c25504b23eb40e3462f8ade3d842d5864116fe18ba320c5ab0cb6173a317c9750c8218bc495464192da15bc7e182e10df21bc40438289051a09547e9858b128223742a3828b056a23e41838f2d1036207c400886b050220ec68b8b268c5f15bc7b08fc30de605ae144897712820b1414b897512da0a2c14688f90a22425c40488a7188e206c4b8815702d515be170855512de429409588431c4224ac3a986411a0a18d432e862f1fda1c442b7462f85c21554852813d05120b842aa90a510861d4c32e897512de3bcc7108d050c5e2554302841b0c6a250435288f9178e0a3444d88dd0fbe2ada352c2e10aaa19a614590a48c5f42941448941097625b427c896b214a1bdc4b485270c570a345c088dc8af725b437b84bb09860a244b488dd1282149c692456f92ea25b4144828b051a406c4a088f911ba181c1158f2d103620744008b9918463d2c6018b2d12e21a1c54789548aab16ac33187f114a5150e4bc894112560c3c146844311b90eae25e896885ef16c46bd8d350cc604ac4fc85cd0eb23ef40088d6c85c30b8417b86c121490c3633487510f1610a418642f785ee0d521b4cbbb10750bde1708669075625b417b8941025624ac2a1895506d200d44b589710dea3d2c3018fe1100620041d28a13119625a45ae8add0d0e25e43b68beb0f161ed43b7454385c219a42a185ab214a0bdc095892b12de0da44b886f90dea1bcc80d85550ffe200c4058a130ea2107c145875311f20af42fe8b5d05361a1c0d3862e8aab25047a583548a870b8400d801d0a864294145836905c2006c00e8543214a19a417b8941025624ac4b789710de223e42fe90bb1e96200c5098e7b0d0e15163c5862a85c33d8433285ab18123d841708c84883b155401543f9907a3c644b642e19ec23f0c0aa813d06d225c42d58665082a23e44aa8603006a25ac37a85cd083a0e3c0058c2d177e01d42a2868705c225a44a0856f07f225e411586a512e915be37b86f5074a14ec5d545459f863d840aa86650b5617341c7800b04b210741b48971082a23e430186f90dea30b45df80750e2a1a1c4b48041074a0ad4183887686d316c41b48fc31ec2199420a85cd0b9e0e4420e838f02aa002c5df901900ea092c67343698d8242943c5866905ee2504095892b0b62007400d86f90de21bcc0e38bbf0c6218ac00282572092069c34386b5057a25e418783690ec10f0e1e18eeb1529) (ReplayFast.packedGroup 6 0x28d435789e31aba02520f7c0c7003a471c28b842506ae257c008828b0601068e33681ef0ea21d4c06381eb06ae007c21484250baa068c4af41ef8cda1bbc3a887530b1a471c063847b003e0f840f785d4873f11d44e4439391f242145ce438b8bc217ba1b4c10506d10c360b9811085ff1a1c4fa42d78eaa11e43a9424b922a331c2988157124908ee02e8b45169e33b2107c30d0aa907a6099851c82972a944e14101801216bc89940d98ea20ebc3a9404d809a0bf417f8a67179e1d4202dc6930cc63884529882d018e052a026c7530eaa19e45e74039809a002a001c003007225d402d8fc301123d8202dc003007225d402d828f051242942d4866d0b9a173c06c846f041e08ec1ab824b02be1d5c2f9800908520f641c940d98b5219b42e78289051e3b8c25c84bf0d5e092c156405b800600e44ba805b0dee036401d84b9098242942d4866d0b9e04040ce8557073604e2080c4c100760a5206cc003007225d406c90a50b5219b4237820f0b9e07a40d1823e81b3000c01c897500b624ac14691a7067225ac136857b0989016e7138e230256004485285a90cda11bc6198753041e447202bc553083900e606c897902ae25ac02b894100061bcc0808913007212e425d850b074612f44b68955218624ac18388dd0a02041440c881f101621ac7da8581099620ea01cc0d912f2040400190a502ae015c01c805b03fa09be2d48d0f052a130c3408125077a3eaa0fecb8f0fdd016e0808fc3214a03644bc803905e225b44b4815712d6015c4a0829304de237201cc969000603644bc8101122642940ab896b00ae250401c89730dee24ac15f81fd11f20a4c46e85571846406c02d805d1a4a0e6c21f87ff100a200467287990f7a206c3438b1f068e18ec70841fd80ae2504080818d0456250448982bf000642942d486f1052a406c45184c302d20ab2080c0d912f2015c4a080390dee1bc4080828d09720a2c46e896911f201740fe8f6112de15dc095858f03a507f60018101051623e414688dd097e2554006860b0972015c4a086f70b5207f4495855718460e6c40185f314da12ca0fec0030b52040406c8979097225a414688dd00ba0a2c47c84bf12aa182c2b8815700ae250401c89730dee1bc4379812b211625dc5c7863905ae07f43404101851a0404495812b1ec2095400180d912f20fcc0ab858b12da25ac02b89410dee23740da89690447149c5c041b58b52270c24984bb2265040606c897902ae25ac02b828d020215ec4aa4101928225b446e810508d6040440e881f173221ac2c085250eda1a1c14581c711f1040646e89412036110a06cc10101b223443c880570eb606d425c896d0446429409585428447000c0da84b912da0364467886b00ae250401c82230526237468b81050b521d6c36783cd08d620ec7a7858109f2270c292852b12d6305427884ef007e3ef43a44223836a12e44b680d9119a2e6402b8941007225cc34588f90976075e4aa81c78c1637520dac10101b2232c4008057036a42940e382f10982074e611892a838f25a44b68531000606d485285a912260364465884b1002015c4a086f70de212941cd85f302d23a4a0dac96901b2232c400805712821be40da410181b2232c400805712821be47e1810112d206d61468a0911b9040601c897312ee18e47e180d9119a2e6425c84bb12da2554689835481b3015c4a0803912e61a2c37886f3159d015e01c89730de21bcc02b89790d1603644b481c7020238dc4b682891f862bc4178896b20a206d2080c2911196212c0e380d912d2015c4bc82891f862bc44b58b27195503660e3843b00ae25e400184b912da16a42de803912e61a2c37c86f115e20a3c25d829112d623e44aa90c311ba14ac3058b411196232446688cf100220cc3cc8b9907a221ac6d88a630c76088c08081d70715015e00181c70b52015c1d18a930ab9015e02b80d8838f0a2485240d9864e0a245778fc280af055c4b58003051e12fc261828912da42947e1847f0b5205a42f983d915ea343c0968410800700d44b8896b038e074c1fc896d000612ec261844c800703640e38971006a25ac4ba80390d5a074c1fc90c312aa23e4300803912e61be437a86f105220a2446e91ab122642ec006895b1f4a0e7c43e8883110a1e643c787e3100e18ec0ca828318ba04fc02b800287f30fe421dc2891f850fe61448aef2149074e06c8975038e23e44b8803912e61be4378894121763e94442887f100e226c0e9827f1e9625e4183892b07f2154408a828d214a0bc47e143f9928225c417989750456180435686dd0976106a179c7710ede45d40fdc4590901074e85d8d9e836b14ec3b440d9836a12e44b684bd11ba071c47c897105e625543018035007225cc37c86f50de203646858b5d12f21a1c1368fc30b160a244a0810503a6201450383070edd074e4358db90af903660e388f9036a12f446e897121760bcc4aa800d097225b430186cf0df21bc444188850f1e1f8c4038f07032e0654503828303f6074c18380d9045e0c246cf892b12f22fd45f58770836b0bcc4aa81c711f200d44b589710df21bd44b483a5036a3bbc46e888309820fe2179c1c7006a25ac4b884bf098612ec226896c838f071c33442e1918a2d020e3c1c7097e0a4c1458fc3038e0a3c4b68941006a25ac46e826f054f12ec4b4426f8dee)) (q (ReplayFast.packedGroup 6 0x2504489892b057e14bc5438bd0826f2fac849413584b23d0c1c5412f87d23c9206ccdf5178603cc354848081a30e945228b12818f1d4c55580d8818b25bc49588f912e2244c3428940817f34543cd409580063b3c073896b20a225b44b78973125614ac2cc8ed903c61a1c8bf81691861019e18f8ca280ab16644b7404f926e08ec4744043809e010c430809515021d5417d805500cb130c14a405580861d54430804f012a19740d18a8105f6388c31a897312de255447c85991282244c588892a809f0a4c0218e23012a2a043aa82fb10c2019c027865d0ce602e40328485017e0af402a40bf831613d42788451080616cc440406780ca010c71180950cba12e413a84470a9e00d42a58587146a2b7c0154065812a2a04021875505f6388c027865d052621840d1806509723e840018bff1d9e24ac033870d100e308a032c0951502010c3aa82fb1c46013c32e8fa1052621840c682bd013e068c4bc872100ca019e4d7896e80cb01942eb800303ca3b3c3e8870d101a201c4b6892b050209fc14e829b023e07fc0bd87d90f8633bc263849a80cb00d402ac49b12d9013e149804310c2388c04a8a810eaa02fc17d865d009e01546f8876c80ab015c2c38bf0809f1d6c136806b0006055c1e886a91d9e068c0f580770d563d9c7af870d100e074a021c0950cea19740d18b03009e1b8c021826d0ede1db403b8353041a120411f80110d51010e02780950cea27f40d1865d160601940218011047a0a4c06340438346025432e867513fa01940278a81017637bc31a8043025e01545fe8f6704ea03144cb89bb0e6e019a062cf6704ea1774033c96f00061f3450590850fc101561228ecf081a0d4c15a40438346025432e8675160627f40328275009e1b8c0018a81018a02ec19c8067047e0834105820902ca17d470785950e1e1c442d9883707360f44021805501a21bfc7cf40d180062ffc269896880cf32ec13a835305222ffc13183d112d225e4767800300ce2d144248851100e414411c406791ae2394474831f0b3211cc0f1839b01a1019604a804f0dca1b8c54080c1017619d44fe81a30cba19cc31a84bb025e019c147823706a6098c4bc80e7026e217c0328ecb0bea17bc09a8184826f244c82881c880cb217c2038c61005603d425a806513c617ba033c0950cea27f40d1865d160613e409b404f812a19d44fe81a30cba2c0c27c806705260044147804f018e04de33885e281c31e4c4b540c781c225e2027c0950cba19d44fe81a31606019c00883d1025e3b3c1478293000613e431a875b04da04dc03581eb00ee1a1c3558f671ebe14e438687cd0fa21ffc424880f111a215c4b680c70a4a092c3b883070502013c8bc83031fd6185c2678fb4818f0f444a0892b20522cc430c83eb060501de3b780f30ed9019e09781a3012a197433a8b0300ce09b409b80770986031c0f5c02b09021acc3b640c7950203046f7829506660d7203bc06704da01dc09780950cea068c32e8b031bde2a0431a84c5052209b47af81a31226031c0e4c97112de07c447c413798f2286a063c3071e8e2504184892b0176383c15a81370391019e04a865d034601dc09786751502030405d89fd160637bc3398635018e019c14881ee80cf25e414a835d03d60d0418384c51f32019c3b9896d0a56245c4c781f111f907ae66a869c80cf0d741838cdf0e7200ac63c81eb090a2d2c03384b7089228b437641eb8bba3e647b3825f048a0ae40d381eb0ed2091c6d341eb91921e6412381ea818f3e6432e81a31ece19d40018a81018227f45818def0ce612ec2618275197625e40098295018e17741ae8cdf0e720c1c01584710dda1a1c22b8ed907c609147248e5d15f1097e4bc85dd15d23d9c00185391192097c7bb87730ed1097e00187cd141642142e1425d87623b6203bc12f012a2a0406080bb0cea27f40d1865d160637bc31a8077052a0d74183825d097609b412f8687146a0cb41e8896d12f2039c001896b12de25cc47c908512aa14ac2cc860915421da212fc69d00520f0456b85f50b6a061212ec4c504ba1bb41ee8bee84bb09d418386870d5628d465d8bff065a3b3c1e8897900061da476c88cb1002090c2cc917880ef000c25e84c300ee09d41d787110e26091412f849f04ba0e2c005839b077a1a7434386ab146a32ec5ff856501ea0c1c4bc83b10bba3b621d8c701149e347a1d7c3af001216cc38a837707150ebe1e183af0e1e16d45a6800a875f1c545c7838a84bf1c4451183c319ce17bc10c8e90825f025433a89fd034619745818def150219cc144812b05160a3412f875b04da1aa403584c5025e1014388871304ae096400583af07620fc21d7c3d11ece0eba1e8c92f126e1cec4c843af9ebe0914001870d100e0c068ae902284bf0ce40f7c89d12f104be7f68699025e3a6a0f5c91f1b4e1862063cf6700063e8476787d10fda1c34465883d100e031c14881e50ec6204a063cfa1125640ac8148979063e3eba04ac3010ea21d4c06381ef003e210c52d89f903d61bbc3748c770b1a1a1c23d84bb09860f7406c81570316037435785f3012a097c38a8a01146e0a5212fc13304bd02560b481571f42126404a81e517fe14944bc876911960d5e40080bc86031d443a980c70e1e07bc00f884314b607ac37786e918ee163423d8e4f07ba03640ab818b01ba) (q (ReplayFast.packedGroup 6 0x10c14984c312ea043e5758577021d059600d829302ae2ffc03c800302ca2a8c7cf416582ae2ffc00d84c3008601e400181e5027609c40a791b30645053e49b89311272249c47989290d1636f446281c68277055c4bc41339002074a05bcdbd2019013e1eb834a8037013c00d8007006a1d4405b85a9236645f45338349029e0a5205bc7510eaa07cc00d8499067a013c021803502ae01e41d98b3f0cfe0a2c6ad842b084e04cc25d80b68267010c0ab804f00f20ecc14587510eaa07cc59f8635026640ec138413395d6043e495807b92ea25e420d823316ed013e00d8499008600d40ab807900062bc4576828f0c6a29dc3aa8aa3067a0af452d878b0856109c27a8d5b208e01ec38a804f207602e64bc87211f3d013e292828f016e2ffc4bc892b0b2a0a3c125804e816f171425f856c809f2bac00188f9063e0d8c406880b10ea200446482430ed2170c0a38d3a8037010c01a89e3021e055c03c801b15e22bb453b90470e2a125c00584850eaa296c2138c1505f20a3c5518887057a000c12587ab17fe3b3c0e5813b02d202dc3f9802b073640c42b381332306078c05c807b09e6149412e8bd7009e16641514133937624944df89ad070e242a05ccecf053a0d5c40640b7804e014c8b5401b806a278c087815700f2006c05b8a67208e0f143ac85cf0e2a441455540b7806a006c4f1810f02ae01e4001814f02ca00240bf80530426111c27784f302d204cc8c68491016e02e45ff81e504f225e4191896d0b76249a0bfc035021e006c0b2800913c605fc60a84bb025a28fa0bfc1570086043c01a89e30fe60e6c03c817f057613ba0bfc10f008600d44f1801b02ca00240bf81570fe60e6c03c84811ab60aee242855682ff00d481d83ec829f010c01a8157029e059650084f5017234e20a7c0090346053c258817f146e2e7c2f883db0d9205940d2401b8086055c03c83b30086006c14582ba8037006c53b911e8577043c01a815700f2411c15d800b092e0c1215dc10f006a055c03c90470b6a30540ab807917fe010c2c441e39a3e078c496410f821e1d42138cbff0b11043e021803502ae10840878373106e0d22136c3bf18d5043e22986c922f600944f1810e83eb1c840fa424b8496055c0438fa08127024c3b8425f845605cc30087050df6097a125c26d04962642136c73712e5097e0a38a2703261a1c3ed876f13b60c1c503424b8e6e25aa0adc2f102b5085e10b8188847b175c11c40df8e4a175c48788f1124a34f418a80de812b274c16a85a71179016e02d89791386124404a823d097225d4125868704661a3c4b8825f09f233442c5425f92d61ccc07084850e1e3fd4432884109a20f9451d8f2f0be1092e4b5873301c2106c4aa824b1fea218c52b87210ebd092e4ba800309f2162c66887550ea225cc52d86350cee25bc14790850c0a166436b83cf0b8508fe09e8a3e847b025425c805b092205844bc894111ba106c4b580e1020a16044318a5715b9058625c896c812b12e402d8491012a25b402189130b163bf44a088dd12f203844bb8d1d17350256248805b09720254249870f0c4e25e42578495231a17cc14789c3047a25544b880e1125642ec47c86030e9e25cc32d8160847b3e64147800306450256248828f0972121402d84af0e1e08fc04a823c81bb0c7c6a7409592f2010c77e80dd012908fe248896b0972010c4bb848500b625e4257858b1dfa125424989c30e261c3c11f897115ae03743a085f3065a04c461582bb057a01ec4b6852b16521c0c26a423f89220a3c4b584b90086016c77e89c312da175c57489790a5608fc46587df11ba255485d839312dd08fe4b889791f323b6c8bf875e847b3e640018f9e847740944d942398006414a02dc4b900b507fe6b48d7511a507be34183b280b707fc11d89710472016c50e8eb70ac21db434380430006124424989c3090a25d420d896b12263dec4b9824b0e4a091c39b87cf03d6225c03a85770dad016e0f781ff092208ec4b8848504720c1c0018ecf0fd2016c4a0896d11ba25ac489892b1ad21cec3928c3709c1016e02181ff0472016c75084ad0ed908ee242849103de07fc11c823d17e628742568ac7047625c211ec1ef03fe08e424889710b160c1c001848504be08fc43388bd1d6e08f450e8b232079097e489872510021fdc2c580031282091c30e8a0712ee0b545b3826704b22e6c01687d111861ddc3c881d884b31cb44b5424b8bfe2f4c76181a312b908fe2c58867117a213c11e8c99215908f64de895111da268441d89648477162c0018ecf07a225dc81e88b70e4a194c4b94239895a1dc211bc72d0dc108364ba894111f223741ea895483ff07bc0ff829484170ecc34180c683ff270c2578a3683df387c256877106660cc40158eb70eda1ac463a8491090a0f44767828f03d7000c4ba88f912e61e244b841c9808625d202dc07500b6083a0d1c5af15a901d60d1828b05260a3c03a8971008612e40bd813d1a6a12ec3568270834712e40adc0111e4d04de4b883c912e501d62d4815b00ea04dc0058f4f031705fc525413782b6142c25c80110b520a4c02183bf18d612ec41081370b520bdc331838f16162b4c2174137826e1b24013885882b716a414782930972056c51b89c309760a2c4408a3f027a05ea0adc5a905260ee41df8a3f02b604f425c817b8006) (ReplayFast.packedGroup 6 0x198c32d86350b560a2c38a8485051a004c0288e310182042474081770382270c28d858b0226002c1b8837707c611744b689690116084e293896a811725b42bc897510ce21a44258b992056250404588f8838316ac0aa864f154a3e540c441778cb6011402880c10cc6199471881090b561c5414580070ede1db410b85250c9e270c2c587fb10ce3fd2084c6bd0d7618840158337056503060ac8337066a1b32028c28d0b560a2c00386630c6a0a2402880c102021c5424289c31ebe000c2c5850316461d0c45e88011096147c85090230e620e9421940c180a20a2414685ab008a1c5414580070cce2e0c33286630cb618d425c86a908fa000c080837b02b23bdc060863309f21af43b58593021200aa0acc7710ede1af402b40c185121c5424283071dee04d455786330d0e2c8c06041359296250c46c88f50b5a24fa060ca43018204d449a88f3125a0d144944135858a1d2c45e880103ee408a060c8d711d63cdc4694051897e0142048c00312ee25ac49588dd12823ccc4b64051851a198c14484bb08d9011614485ab00a20a2c332828d1c62001c331865b0c6a02442a6804504ea04d425f906902ee030429d83151285030609a8f1112e21a3c7cc8efd018243f209acf991dfa25d407ac97912e21a3c3b080c1919a2e6447c83c71281022e3008bc6808b16ac02886651c620a24048854d051a001c5c186630cb618d4060808b060e01e465d8efd0b16011433089a312a60e54477408b80f232ec2b282551dfa18d45b882b3011e022c0e186250c42002c01583770006162c22d874308ba2304683896c81830a243328051051a198c2d58e310122153403c800719763e6412a8efd0cce2e0c31a80c116e20acc361808f0c4a3f4c00580030b1609d42e587430cc20dfc45e896d0736212c21940c180a20a24332828d0b5638c4048854d060e198c03c80070cb63bf431a804512f1024612a85ab038a055460e8f9500e50146331865b05160142036cf99138224ec4d989092022093c8d2830c80a325c47cc90bb00a1017e77e9183008b000c7b9858b159500f64d98ba316aa08ea003c157000e017c01e82890cce021c01e85ab220e02440ab8663000e05645c1866502fe1314126832b0016095c0aa8fed15ea0f6467286870c3e01144b4806d11c5024624885ab01220ffc79c83bf212a427404c40918b5630542b48f50811b3a54489403d82ae196c01e808712f2000c3908fc0807b18d43318087000e055c01a81c10b56199c10981591706061c015808d012213147a78491182a156c1228f3909ee13c4005861f09f2030401e85f101ea05a4183897712f2000c09a87428123198c0ab8007010e18d40e0896d097602445ff815913823dd4808876316aa3ffa048c97917fe25a4298809083830a4c32d80870381084e1fe86b70e16084a0e0c157097a25e44b480030e3e3f020accadb190e24ea028c92b12ea25e48c1897115b6093c0284091800624ac489897923060b2c26f40078cce3fcc5c185ab02b2001c24c809109e240b42a4854f006a12fc0b141598cce3fcc2d581c1001639841ff9091006a056404c41c1843e199c7f98087170616ac0468035037e1c5427681c10d6e3cbc109421f8cce3fcc2d5821f092200d412e84f30c3e12fc1ac425d8a9e152c27381c18056070404c421f8cce3fcc27a902d1aae187c015803503063372107c02b0d6e2b8a0f6c49d0ae2149c0f68f7083e7092c77a820e83db055c4c9419389fa20d206dc5fd02e61f743ff887d1192064c06d81710a7a08ba0f1c1730bfa3672069c0d31c2d01862cb8deb1c82232c1288253100221fc14280610b910736399835a8397091c0a387cf055d069612381471a5903662d886b51bea41c45e180d900ee0cd4071848108a228ea0bfc2930b52130c146826f1a020ab20a9ca9f04c9054600483bf0d01053e07982aa825b209441387e50f461de400b81cd0a5a123c66540798562268200ac293051e04b425d815700f20a2c09681e50006006c00a821f097225dc8a988c30f223b1c6e08940802b00540a7815700f20a2c09680030036069409e84b912ee454c0f68940829f055c03c828b03ca3b3c001801b02d225e44bb9153026b22f4400872104fd04b6145815700f2006c767894112ee25e44b488dd059a244a04dc5f1033e1bb200dc1cb0516026c021815700f205fc13881cb006a006c388810f84ae04d200dc10f003627f40e582fd02a200d47b7812d00520f040c2842308a617d2096c035182a278c2d9810f003627f40e582fd02a21a6c1f7410f8976006c04d817f025a143c27c804302ae01e4125852512f21834467886b12da15f4087894f020a23aa04dc01b0a26143c28a89fd008600d40ab80790b5219e42e68153029e280438a809b00a6078c3f984bb06da2c0204dca0102ae07cc1b6809b0fe507ce5008349001600fc27b41e39916424c6d941cb8276055c03c892b039605fc00d850f025a055c02184f9049635dc67c84bb083623744b685011a8e160a0e5c94102ff0a2400d850f051e055c03c8165800602e20a8c713092e12640a8855e829f16a442a412d8036143c261815700f2010c1488293051a079409684bd17fd04b60018323029e25e200dc01b0982006c261803502ae01e40b28491052605fc2d483f3051a288c51f812d024905fe0ab80790036))))) (q (q (q (ReplayFast.packedGroup 6 0x1560748057012641c402883070eb612e403581591d9e092c4b4800312e601540bec7271c85056626088dc81d3024c838805700a212e425f84c10b5203a40ac87e9052a060c4bb817d12e9060e2d486ab1e8a33940ce8fab15e905662d48331051e0b82074c0930b52015c02884bf0982010c57787e9052a0aac0a780e50182164c5e786790d890306585847c812712e40498968816b290c05a409380ae24ac0288307097212fc26080930ffe2124060828f184503063ad806b018223dc4698daf12050306495824f1c25024e4b8805712560144183875b097201ac00184bf0982030404989548183093c7af824b0a72167c16788e910a20174403828081270e9402b84b90eb601ac26086d10aad015e028875b097201ac25f84c101260cd419b805700561db434386b1030603044d489851362258c0ac8ba91fb10306060809303063d9c0748051066a015c3b6868704961d6c25c806b000612fc22289770256244c4b889550bfe08720c1c0e905e225da074c051066e0cd401580570eda1ac4060824b01261d6c25c806b097e13040ab84ab01d221f4441883d12d222e40ac89710f320b3c31c8c9512aa05647af8003074a12a418184c9170d05667b4898481d3014419b83350056015c3b686b112ea12fc04984b900a20cdc19a802b00ae1db435880c112e225cc4aa85ff0825014625c84bf09820564028809301d20b620bec92b02fa23e41479027000625cc6118d7f189505f60c6897305ca058e15682e1005200940c1816302fa0db468742e592de231c48942e19a060ab2167c9611b5e23a2028c2cf00a21b3c0ac84b9097e130416cd04f0ee104061458101071501464ba815912e60144532897080a311140ac824b097212fc260859f0e46175c495875b00d6000c12787ed107a3c4c02840e997ea03a2167cf2901d3015c3b84093812603a402b42cd968623140994023917a232c62b8022857713f424387b30c2a3012159ce4d0e8d0ac65fa8bf314090abe8218bf31c390a96049844b08710a8e38f8c4e850f18a40218976850b1aac740427985320bd469841bb837617c2111c487044509c600685a914da0f4c6618e6484df06643848b5c84b31a3c300825884bb3bfc56185310ab10966123831502e6066408888030e0213aa12bc31917f1093631c868b0a5608dc59786f105c103b677e80ec815f1c94057423d8e3238ca011c7190045072e38d81ca834b1c6c0d2423b8a4624d210fc72717a9085e3ad90fc80a3127402841538e32054a068c72301a108362cb838483f7010c17941118e4204420f8c33b0729076e2cb82ec80931c6402440dd8e4203720d1c0090345019e127806683831c940f841998e4a281a09ac5f90c9904ce38f8e0c821b17e40ed41078e4a0b3a07bc719189103d635a8b50813b0a1c00d408f8efa006a005c08f001500fe01f800a808301040054005800a027205ac00312e224ac356857280db001c331865b0c6a011403680b5002613044bc8971086e25a2009c6350cc6001c009804500da02d400186d1018213044bb90270e8a04cc45e40b5816a09644bb40b5851e162c001897712d625044b689690e86149c460886b01670a4c31e406d8cc625dc02282930c6a196c3318007002612e4036848b0976162c48988dd128225b420d80b280db000c2c58efd0e86230443584bb0fa5017e4fb8a84808b017c0228663000e004c32d8979122625c467e8f991dfa1d8446588010b7e23e202fc0f5068601147cc8663000e004c5c186650cb618d42d583070006017c086832300da0b9460e8d0f024a3ef41b681350332120c2c580030c6a03dc05a81072156070c310802b08b614942f688c110d615f44b64135826a2702086c05f060e03d40228013170604348c181998cce199432d85ab05ca30741ae8d0f048236b41048fbd0c6501b6001823d2359017e18380f5008a004c02f91830cca16ac1728c1d150a20544fb405f860e03d40228013000e1994331865b0c6a16ac25d8713171e343c1c6800b008212fc4bc882f1dfa017c03641359dfa26fc492890b12ce179c19489a281eb011407a905912f103d632d8663008a3e644ba80071dfa18d407a411380063f02045c9810c0223ea022c663000e01142c5865b026a044c25e848b0115044e09a80450026001c33386650cc6196c31a811303822a6c12082168227162c1938112826b011400386670cca198c32d86350b56130c25d820d1536090410b91910a4a066415e800312ee25c44b488dd217604d20ccca9b19e200ac0fd8ca508a22e3c0cc8714842f31d474082e519e207ea106c4c300260a520e0c9751486000c10681c1130d08364ba8a43128225b42c58977041a1d6c03580030a4e309c21688bc838325f44bd88fb12ae250c613822b0381083647e891712b208ac3a681c198162cb209ac2d90e8901467af902b094e2c4c02e88da808b130400980c11d9e056418386d10cc618d425c81348027198c31a80450026091412a805105161b44146815909720c1c09ac75b00d63d7c25f8135038222f4400830083832abc4aa80031cc625c446b88f3054a24b2028c28b051a198c003858b00260954022865b0c6a0144245811282ef0c247994113928225dc5918510821326f44cf893911d6253c80e8f331325022e4b8820d12d90146144846c802701140038b830cca) (ReplayFast.packedGroup 6 0x53a042c00912f200ec39e858b11722df2004c009006a22e4165873d052e3a5431a80850b7a405459489750b621a8c13c862c810b22e438c82cb1d2a18d401a87f512de16a42e7813d17a1008614785a90972058a004c021128222e439e80090b162df2004c0850fea0a3c524813d014e25bc2d48af5097e28fc004816a814f420c524408592d6021401087f50e3209241308297128225bc4b8871d014e03744b684b904ea14dc5248973027a1902053c75b051e08e2042c9710eb61cbc38c82490e3a165c29c88b916fa005413a4021901622e4397871904922f641878d990c6a440c77881a7004202142de8629014e25c401a871d0b2e03244b540a78b62060a042c8b917b2008436787190492202c1878d531b32106477880a70fea1e7c44886570c1e18a431a8a49027a1ec488186130fae046c0a6818d002e21747ce88b91b32202c1878ef1014e2f6420c872f0e3209246e185390ae21334284402191723664405830f1de2029c5ec841922061c641248d530fea1cbc16580e5005e1e7c3cb87d70fd61f044ba89d317a2046c0a68d99014e0c3c4ba80f71aea06c440b80210d2a295c04284cb0ec9039638c82668193133429c409d803a0064290407988c614a42bc4065a2921d42026c0090b7203ca020c1710d420c5c722403d800e0a24001803d009a01044bc84bb12ee12fc65d858b000625d44b98bff1879010600382890006010401ec087097624ac5ff803c8083001c14480390b56000c25d8bff007a24ac0fe8d0f07b21a0201ec4bf064500e60228038800f001c03240398b560272003c4c3009a000c4bc8007046600e404384bb125607944ea88cb1192234440088b90f2200f44a08119058a312c1a3822b120900f6475894f03ee261201cc00712f2013426184bf0466092c001858b12ee12ec5ff8cbb206e232445c816512ea2e1c4ce4007809a130c2d5803d034212fc25d80070a3601e4495908b03fa1a041da83d9007201042e685d1170609cc34b82b5019203941074079901201e2003c5ab000e0a845e040398b5609dc01c8b830b9d02de3d28968807b16ac02285cf0b9a05740aa816f0722007c1c683f5007a38c40058b70807b3e6402685ab008a00d477e8979125602dc01e81e502b218b40018687208a12fc75f416f806a382c81a40b7925600d477e8979034e00f40f28159016e25d20acc8f51296216c0ac40b79dfa0b1447c822b116102762e785cd11520e441c680f2809b12ec04e84bf197625e402681f30466092c05b897517fe40dc46688d117321e440b7896d128223e418a822b069905be25f80b7009a02740f9824b197625e45ff903711a21e444648841119620043fb816f12e907ce2d58d350cc622a42e684350c6105be13a8003128225cc47c891312d225ac18a82471c2e36fc11584d11ba205bc6d4812e82cb19443af40b7816e12fc04e804d12f2098c36081f309760c1c1198cbb17fe1da446582911002244c4b48bcd11b902de25f804d02c90276026800312f2027404384bb10710136095804d18a6006a026c289009a04ac0da828d097625e449581e50e6a25d45ff8dd7016d06d62d58d350cc62efc2e68e0b07220e340148e0501e503ae075868c834313944f640eb85c622f2002c0eb000903ce316863108a61002049c721062a03dc5648bb68117022c80f408d8466024c0da808d12d1025e1478940811b025c10e808d01e625b2046c73d011a1a1c31a8f8f19ca0f6467040f3846604ec04b80f30466092c4b589730a4e1c9c34380030576093c49589411d0225e2079c0f309860872079c541012e25d410e83cd036a0234119824b12da055c75f806b0006175c109869f170218e413688e0812f1a1c04681b5043a25dc15685410eda1dbc0798481005211540298f1b012e112c2da8185051e068435483e3042a1e1c1cb42ad843a023411986870b5233941db897905571db40a7876e84db149c3938c2705761ecc45e825304a2212c1b284a4843b15040da8687011a1db43b780f3090200a422a80530bea16d40c28293098906fe31c8c24836f11543b641b5811a08cc34389790eda1dbc03b8a9317ed068e12a817c8337455c2f44187845623e2046c6ad12e101ee2288632802b12e425e84bb002a01ea01fc7210645005675f80871256003c4bc84f9063e0a2c01f828f011a00542d481a315ae34340c3868713aa23443c88500830f023400a85a91bda2b5c015909519ba09b46999017033613cc375866f0691023624885b1030e1a8c56b909507be00aa01fcebf0516021c4958979063e1c844ba803f1d7e021c49589730c7236f4564808c807f3afc043892b063e1c8400784910e5213e400185b1030e305484a84f109de288c1fe83f7007e00ac7a781bf1a3225bc3438649051e06da03dc9790e423afc043892b001e255400188f906460ce44ba860b033a25cc31c807a833b16c40878c1483071a8c316417d836a0fca0acc24f02e60442080c4fd21b103a63b6876f066a2faa06fca150331015e48e88f10eb6248430080568183377474c4093807625e202bc0df12390156243817c80a3165c4b8403b89721304028830700ae24ac0499071049600ec3ad806b000625cc4b488dd12de1664127817c8077024c02a803b20e2015c02884bf097216a4026828902021fa4155814f01823eac07284e90b25)) (q (ReplayFast.packedGroup 6 0xdd431982a902da1dbc0bd40e993ee01344fd80650022276405d8221001603a479f81d0844308445f182b683a327dc0328011009a27ec4ec800b025607441ba8633055212f40b6829483a3091438989d9013e198c31a812b0086021c0e8825d01961b9c0b6822084bb1c4c2b5821883a3198c4fb8713009a27ec4ec800b03a212ec299425b877e12ec299850c844f1434261853280171c44005422192f203844b587330e42000c10b88cb119a21d44008b9912ea25b4489894112de25c40bc85f9026a33f465986d682f70d7c4bc896b02f641ac100417b8bde0e6c4b4905902f5080665d827512d625e4399872100a2085c4658801109625c44b48201094e34fc50c4219896e12f4586404d809a27ec4ec87b901760192026c087038a01343a842019b3e0a0c26e894283c31c444fb836f20050446243918f094d028629584870e6604cc467883f09a21354435853f0afa15e40508ccf081604420acc977008607840ac89a50c0224020a7c8b9029d07f60bb891283ef0e6c4b4817b82f637aa0efcc6905ad06ae4fc89fb0a89002e2db862300160ae20d4c97912d614ac7fa41459c220d3c24482d113cd013e02789c913ca190c0d48145044e077c447861a809f0c2c0d58221009e0a7a0c5c2d304cd05d62dc8e84806300c40ba40ef9c322a445f440d788c21a4436b40c9857e092440d88190fee202c133829b1f6a080406b802f014629c205ec5a9019207dc75880ef03160cdc1998307052600ec3ad806b02ae25ac4b487270aae0e6c09c8169017a201441e896d0ba623720c5c18b0772270c25b41f78b5217bc1db82aa83d30e046af41d58d5207da0e4c5b1211506ee39d81730c06066400687ff1006202c5368a13053a0a6c0cb8f1500fe06a4117417982f20c4413f41b982ee01720c4c03511ba038474b417b949a0a8a0bbc94102ab00ec4bc8261098212e40aa896882eb00b4140416380da00620a4c5a902c5004e1458013003316ac2a681c50c9e18b410c8188800b0064174800503710506469817711e904ee3938432826316a40dd40cd83d22f8a047c02f0146020a044c5b1071617bc2f9825b02621a1c35b8e3b0cfa1d72038c4bb006a022409d406782ae00e2023c91311ba0afc023896d12aa25d480d84ff06d1011e39d82971d9e000c4b6817b12aa25d480d896f020a052464183690b2e11040ea881b103213ec023807100b220cc43f85a11e0e05d202ec977097e019c047805d03922554489828b00760e644bc892b061e1c8406689730ece25ba066c4c111ba00ec4bc892b00860e6404689d511962334127828b00360d0c0fe8043011a00ec4bc892b061e12e42d1827111f50176047806712ee12fc02e803b12f224ac1a184c1008612e46bd808d17fe375c5ca405d80ce023c4bb896f1256017401d801b12d6000c4bc8249061e0d0c26084451c8237ac2cc88cb03fa23a202ec92b0972183c001803b12f20afc124830f0e6a0d0c26088dd12d2308c3ff8805100201743fa880b0f7a206c0a08b1f070603320e4c1c912ed023e0338977097e130401d8979008604ac07c82ef010e0bc4125808d000618d44b5891312ea0c54390876112e61c8418a88cb1002091c46887910fee373c4668b9910ea25bc46e895518fa08d40378db10c0a0fa41f382d31129019e4bb8067025641ac043826501f2092c178812b12de250412e891280cf12e44bb892b128209b401d808f12d613044bc8aef11ca25fc033805d0e5509b6144803b011e25e449587351226092412e8265897209d212ec0e71b3625cc0218975070e0a3c47c40e78076039a0fcc02f09a9075658a8a79166104b639285f90b2e14e43e68ebb0fda075443e8899111a07e41b0883f0f520834271812c8423084428241ed83da267a0c0c0030301087610e896c84b3266c10a8980847323fc10a88fa8467267410a8982843b25a410ac5310a4e084e4bc815712d507461dd8c10825b1cdc3448c950792192c36c812d03a1083e3a98a7705ad051e38e81470e2e091c132886d0fea195406d4209857a0bac17f8c0c840b25e41258efd01f23302101c7170a69034e3908d6101a61d840b4868719b9034e39080d283fb0174400884b141232ac4a240df81be3e920fbc03b03f6010c0f88ea100ed07ce2e3812e83db07b44c2413b921e04ec48a41f1890200ac7f3877083c3078430388ba83c3241c2fe89b083bb2b745aa8d9e836f136c26b8d1509fe1e6a0b2c7a9108a2a62088c7850f8d0406243805d03e205946f440a98e32091c46588c9119e200445c886b1b6204043a380a9064a08140bc811083631a3c5468b5a82cb212c0b241a7964e05020a7c003184d01464bc8cbb042e232c425827500061f44810897512f20a4c0038051029d06864a083150945060e1b58cd282e30b4c1be416f986e25c2042c085130105ae52389db04dd059642b88bd119613542688c8f05bd052e47c88dd12d22554301814a82bb04ac48941599352010c4d5415591ba0e74489414f934a252448082591235052e1d2817300ba2f9455688510e12204209dc25d11a9046e7288976809b080c20f804c8233052c84540f384120782052c72d09fa309c3a384d109aa077420780a511250396128888a80e70094039409b854a026a06ec6b50b6217bc0db82aa810b165c4bf4009801204ec04240c980a6) (ReplayFast.packedGroup 6 0x25d4741897901c2051c16e82db01b621cc45c87f50b4214e466c8203091e1e5c00b87e50ef2209c09380ad071206cc05482068033004c2eb8001051e16ac022802512f20064343868f0c5a05d44ba81bd0512057c320402580261c942eb8001051e021c144848b00ce09d4148814a8033002c4bb8001051e004c39285d7010e25ac396860f01c21d7c46588c9109622e4420802900020a3c00985d7008a00640438291004a00e402d87ee805303843ad85bd12da25ac001827520420294367803c804b000414780130bae01142d585cd0b9e270c00c8a8503c2057a009c00b12ee0004147896d010e162c4b5800312e200944bc872101c2004c04480290d0e1adc351819302ce308401e8635057a3074670836d1f56270c02f40298b6217c4616802784223bb43194013810e002c4bb800112e200944bc80e10e4225b44b5872d12de009c00981751db618d40a788c8802725c400080250025009e0018026804b1ad47404013801625dc4b8896f00020a3c0098025030a00a44b48087000a244c12390850b6225b44b5872d0b160a5c4bc815305b617c434380a0805316c4000800b12ee25b4043896b0006122c4e1897920023cfc013c6870d463b140c940138b62000414780870026122c4e1871520020efc12e82190052038a009c00b12ee16c4000828f010e25ac396858b000609d410e8013038637dc04c863507ca0e82009c5b10c6e00aa008c5b1038637dc32f8098800b0a24000c00b010e004401382b10002004c4b885b103921ad408c89c302ea28ec00281a31cb1004e01682bd0002004401385d700260a2c019402d801625dc0008011004e00bc009896f12e21c94043896b0e5a162c0018747117e2e641588975117a21fc324820d10ea3b044b680eb0bf204344a0802d04a2094c01b831304f61e9c2e4836101c900de3a388c30f220acc0ec80fd020600c619f89c8805f00442b18026805b021c4b5800b12ee1cb42c580030e8e230443588bf173222f443f88010002004401382b112ea12744a0896d0bae1c940bc8013005e25bc2cb86490bf21f44106848d091e1e9c50887b71056172414183ad1076018a000c00b12ee004401382b112ea12744a0896d010e25ac396858b00060a5c489824717360b5402488bd117e22dc46088c302a6200443f8b99104621ac3c880dd12e21c940bc802f00620c1c01b85250a521dd43d389c90d0e1f5441587c3011e00040168707091a345450887a90bd617fc1b3402d8fa2136408e836b0efd00063928801048e1cb4000848f005a1f4473f85970bb205cc734814c806f00dc24781f8806f013401b8c9b020a11a42318144806f00dc025404d8e4a040c051857f069e135423186d30daa1c1c2468a110bc900de3d680790f4500c64a08913094605c40188c8300961ebc031402f819e0c4c1594027801625dc4a0808712d61cb42c58003052e09d410e89690e4e009c489824717360b5402488bd116e054c40087d1104636fc08e84d509a200bc0c1808e804f002c043827512da25042c5821d0c5625a2008c00b12ee25044b6808712d61cb42c5800312f21c840708abf119222e45cd8913002225a4080867a8023002c4bb80870b1625ac396894112f2038455f88c911722e6c48980030e8e0af4467886b12da00440c08027016600ce1468036804f0a2c0b14011928225b44ba84bd11ba20ec68b400b809a021c4b5802704fa25e43998721001630cc0958043105201943a98011057a00cc10b875f0b621a1c0d540338006232c46887f70f2225d4019890f11ea252412388b280670c54019404d8a4a015c026897880af021c0704027804e13e40324033830e0d1a013c02700220192013c00b010e009c019897119ee03d2019c15d00ae021c13a896b00060a5c4bc8bff0066002c09040338e66091c55f81f5039a2d6446588c902461fdc42084d509a200cc06a836b0efe1f14047818b0105009e02b8087001630cc09589130ea60af40134057810e149465d804d8eda27ac3b84027808625d41238275009a20a44a0896f004e23e2026c7250bae25ac001897904021ccc2d088c9042d009e2cb872504be072a005c0430256019427c804d13f62764005807b0e2a270c33180110176088404381df0d2e0ae43108625004e3a0406c8971060e18d44b78913038223e2013c087060e25ac001897917fe32ec399802718421d8c0bd88c9010a17bc02b824712e2168410040858be20f2a013c96b12f21ccc65d8bff0aca0c1c4ba802707ea0a444b687631196233c400886b048606a42bc8ae308ba25c46bc845a80f7276403280bb0cc627ec021871300f6188415b821b13d6021404f802708b2115c10c409f8c3e27dc12d86ca810b021c4b5807b13b2019405d89fb0c420adc4f589790e66086c183861f0d0e27dc1af8245002213e404f86630c6a04ac021829704ea25d465d808517fe1da435b88cb119223344678c211002212c5cc886b237603a40fb822681d3210426a8bff0cb225b41218b5b1a8a10f2042c087197609d44b589790e661a1c02180031ebe1b2c2188ed90ed202144658f3112e101ee4fb835f048a27640328011009a27ec005812b0086021c074816d03a208043b7876d055201ec50e41d193ee098c1548c2107f618ca0b6c0e913ee01344fd80650022276405d8221001604ac02180870bee))) (q (q (ReplayFast.packedGroup 6 0x7e008800100860ac44bb89790c5239d200ec24712de00144b889550bf61c940008973010e25ac0018f6704960a5c0468975083615dc36b889b113221d443f87d10f32169409a81db0f52123c09b87830fd606ba008c01d051e021c00280010972004415884bb0045004625c801d010e25ac0028001049625cc4b888f912ea3e9443e88b9003e25dc28c84bb0021007e4ba896d000606fa00ec4b9003a12ec04380050002007c158802392f203844b9897111f2255485d86030e9d007e0028001011a25d45218012803b12ec25e808700060014000824b00ea0a2c4bb897312e2244c4aa89410e4a05dc16a858b12da06243a38979117e0ac45cc8a5d12e9005e0df8b791f49004e4b689711ef623e44a082c912a900460088978800b021c4b580030002092c4b980051282004c4bb805d008604ac4b6808d12ea244c123801712f21c8418a80e115ba077446588c9119a23440b487f70f322e643c88dcf02e2007400f896f0aee166411a8a39039a0f9c08f80be803f1c844b68075027209d44b4839b0b0900764ba808d128223e4854803d03ad005e000801312ee010c04680050256142c00b90a9003305fc14a4017802625dc28589690e4e01740438cc50256244c123800112e625ac001824b02b60a4c4b78b270b320442009c005128200044b9808712d6000c39e8013002e00ec4b6858b003202344ba8639046e255425d827512d208745c0832080331aac5d68bf508720a9479e86ed08aa067c2fa40178e7a00144a0800112e6021c4b58003049625e4390801712da162c0708add187a23244ba88b906722e6c4894017800a005a009c005128200044b9808712d6000c00c8913003e166431f801312f21c8411e8e7502c209d2009c01d000a250400c891305aa004c47c808700762eb453282b112da1494183829304ea25a442388dc803f007400c8913002623e439e80051282021c4b58001049625bc2d4815512da162c5cd88b714ae2b744bc86ab0135007600c8913048e004c47c873d000a25040008973010e02344ba80f7012622f445b88c112f21fdc435803b1d5a25b42c5813d003a25bc2d485cf0ba21e04118842b003e079c011895510760ea2011c0bd071a02aa00ec00112e6021c001824b0b3218144aa84bb04ea25a439387ce80330d54009c73d000a2504043896b031a004c489818112ea182c303895512de001c146803b11ba12ec4b6858b044625a2009c18d000a2504000897304960984009863f210a3ab43fb88bd13a1004e002894105aa091c39e8001010e092c4b785a9002625e401d896d0b162e6c0a988bf118604f40a1819117321e442e78b19069e0d1c31a8103060e0c44532808d12ea32cc36d4013862a034a002c00112e6021c4b5800304960a3c47c80050976255400989790e420064021833910be25dc4898247003a25b4070858b004618244b785a90262049434381170326059c3af86470c8a0b74464879b0c22345429c4023800a004c00c804312ee0074043858b12f2038425d829112da237419c8913051e217c390895511f200044b9896b0006092c011896f0b5204c40928a3f0d0e04a40c9875f0be618d4465839b19c220cc0f440238e423b5c88888750045007625c8004803300140098979097612e4008c95508360042009c32f074500464b6828f11f225d43058001011a25cc043896b04961c84070824d0ebe25dc4668c331732166a002c00112e6021c4b58003049609d44b48727000a0a2448982470022010c14284bf052225dc4bc896d198a23745938b45022218444244011851e00141448913048e25a4393808704ea23e4000897312d6000c1258975070e25bc148803d097e23740e7896d0ba625dc61f81be800b0a244aa89690e4e021c13a828f11f200044b9824b1226091c0a4896f0b3218241c381a5050e25d2000c087000200142d580130022006414784bf051212e417040198002005e043896b1282002e01d8979062a12e40054013802600044b88087007625e439084b9097e130413a814a8027001403685ab00020174147841503f90016000805d000a0a3c0bb8be6801713040d38968800b000402e896f11f2021c0028971001625d430386490b6200ec102800300261adc35c802b002e006412a8289128201cc1158208803300ac000805d11f2021c00589750c0e192401d8979040a03e44899085012a08b44a082bd1842042c6c9835d048212fc00e809d08fa164a00bc00100ba00144b880130d721adc015896f11f2021c00589750c0e192401d89790b62081407980172116244c8428095045a250415e8c211b1d005e043800100ba00144b8800b01e6071400986b90d6e00ac343896f11f225d43038649007625e44b589c312d20b340998941119623241448c21021621d445c908506ba0af46f94013800a25c42d88013042217c2009c087000a25c42d8862d0cbe18ca005c5b10d4611dc2f780270be1001600088f912de00ec4bc8721010e08144b58003217617f40028941062a01040308444800b000402e803b12f225bc05888f90bfa42ec3908087040a000c1a18289097e244c148908512aa091c0a388dd05ba0b6c006826903c629fc3ed8059148e105c73d4001810e25ac001860f052e002c4bb858b0e5a25b40008343051e23e40098725217600644b780050b2e244c842824708ce) (ReplayFast.packedGroup 6 0x25c425e80288057001c00e80010171008e01189408053001c0148913000612ec0008ecf0016009c495894106120afc4ba81ff10361fdc35f8b670b52054411f40298976001c0008ecf0016009c00e892b005625e40f2829312ea1c8439a8003122625044aa850111ba0afc40f81050052066c037886b1a9203245ca402b82ae0374015802d852600b2015c1570016001c00e800100ea082a011c00112560c2439d800b000e009c27e897512260de447c4015928225a446e82bf0029005e0038912802b1cd41878cfa801f01f401b400b801e002c0ab8043005a1c9c1d5400f8016010c4bb802702ae25ac27e8007000224ac48989410012271c3ff8819005a278465b8293031e23e2005c9790e4200744bc804312ee0004495800712262504004830f103223242808d73097a0872003c28d05160054011800b000e00ac00a80010169002e003802b002a009c0218a4312e22504000892b049e010c046830911f205cc0b5800b112e25840e389b6800f0a2c0078261004e001c021801712f201c40164017808600ca003c031001e000c0158015002e001c25d8010802f092c013801d000224ac4bb800702ae25ac0848141005e005c4a6400f801e00c600a8970801f003c018896a801f005400e800e80630a2c47c80011256406c000892b049e131c01580150332200c509802d1ece1cf4021808d02b22d72015c015000224ac1468003006a25ac39d824f005a00ac00d88dd203605bc02a82a680570a340138015006a00b402180011256093c4b5873b000600744b8894111ba25d44aa901b0e4a17fc0158369107620a415e82c10586219c434886312de05bc3a9887510022e643e78635166232e40bc848f01ae16742e08059006100ae27c8e210b15006e00081b4802b00ac00a801b00ea16a4087817c806f06dc27d84d6803700540218975005612f401580150086009c00e8001125612ec01c824b003625ac145803712f20e8c1078307057a210c204894101e214943b6803d11ba0da44aa403d92d614b429484ff12de132c264857511f2335c0278972806f00ac25d8037004d00e6145802b033a25ac25d80270ac625e401bc52b01e100a60828abf1196233c468880110d61e446d885811ab212246c18463073d00560148969051a0054019c157005900be4bb802709fa0074000892b021205040608a6e805b0074000892b2036024200ac977004e00044958979002a000c4a084a111b900ae4b48029893a0a340148275004e0854000892b00d22372014c027042a12740ab897906721c7c014802b12ea25e40018001125625dc0bf894112de192476a402b9de6006a014c15712f2009c10a8001125632fc4658801093a00040e94027803a25b2012c01d0002031a011c971008625dc00fc01d000224ac001894112da23e401a8c4714de22f44008f4a803b00740dc8be6803b00740dc8912803b12e447c805d00762ffc000892b12f20a34127896912820b1418780030e5e308c46e87ff100222e4405881b1196398c5378d5314e6095c20c80fe802300040ea400b8e4a1ff2002c24f01f6016418e807f050620043ce4001801623e40028971003e008c4bb8719003a091c00280111ebe00041258173010e09d47bd85390ffe0a4408a4023803a002c011801f048e00140088f5f0002092c021801b039e098c046896b12f232ec18389750ed2232c43f808b090e000c7bd8ed88017002c04b4023803e01740bb828f098200140088f5f010e09d44b884bf0295007e50b801d9282002e043896b002209d4001801f0b7a0014000824b12e625c4005873d008604ac02e808d12ea244c4b68577048e0074096400b8002007c2de89770c5200144b98023010e25ac0088bdd1ebe00944bc80c3016e3b5c005858a804b25dc008808704ea000c0028f5f0002092c01d828b0b163b4c4894023810e25ac00f85bd068600440118025007625a44b68955004e162c1118320804f0004021812b011a42a2012c001000a007c1a190ca8047007c1a180050002432c01d802512da00ec043896b003e16f4000801d0086008c4bb8f190c52053c424401d879a007c2de801c804b00444b44023800a25c200fc023000a007c4bc897100760044000897312de25d4012812b03f6244c183815b048e037c47c40258022055c01d8cc512da25a4000897304ea000c4b5824b12ee162c00b8b81075223e2011c005003e25e44b8801102ae09d401d896b0002010c2c5821d12d23dec4b6822311ba0a4c26188f92176255430180d0803f0d0c00280111ebe0004125875b062a007c4bb805d0086006c0958f73119620040d0802300a22c9a011c01f12ee04ac835401f862a007c46588010e7a0c543ad8011000a000c043897104ea02bc4898001000a030c0438011051a03b200fc75b000a00047f740118002004400f804312ee18a400282b112f2000c04380c312d6064c0b0401f8046007c00880050002009401d8f88804b021c4b58003003e0014000824b12ea00944bb897312e223e400b896c804b25d40118001011a007c008812b214d008e008800100461cf400d82e700ba083a011c01f0022001414b897712ea25c447c896f0512119c489401f89720a3c4a08011010e25ac001896d003e12ec00ec00112ea15dc046896d12de00144b8808712d6000c4aa85fb003a244c11b812b12ed)) (q (ReplayFast.packedGroup 5 0xd0c000892b00121f74418887d1132005c2458291051e25cc46e88f914ba180c0068f0721761c940838005032e06540a1822e802f00044958571000e25e438e8016803315c40098007000224ac37e8f7b091625e44148977002f0a3c0074013800224ac1248971000625ac005801f04ea25a46628b130e46212429b8539001225cc0b7882912ed00460b0896d122625c44b5803b12f225a4000892b00ba00244248e6b0017255400b8013098612ec0038289000224ac127803b0eb6000c035800b002225dc2929191051e0062008c75b00d6001c1448001125600ec0ab8003001625dc0218011041e0d443b7896912de23744b98cd71691004606e8010802f001c009803b02ae1d6c14884bb051201ac00589770036005a00cc0430076001c00f852503da08e411980ef0f12096200bc00700760a243ad806b001625dc7a484f900860004767828f02ae25ac001801f125625a446e8cc511f22c9c48981eb12e61c9c5a280ef0b522124428805309021fd4420880701962c5c16381f309a1002e000892b043a25a446e891300162d1200ac28f000d004e25d8bff0006001c000892b097e0a3c1448322802300d413a8003003e0004495896911ba05bc10f400f8e32370a005c0091091001e4a08025001e00044958309001620043938cb9002a25e40ab896b090e001c767801f0022000c3e885df12e100463938027042a212c252400f80320a4c00a8979000224ac184800b10021c9c65c816902ae25ac24380271096001c767801f02760e6c2f980030a0d002e013800b000e004c000892b003a00544bc815712ea25ac00b82bf06120064767801f101a206c42b829b19e605c458a834704520894354802503e2085424380770d0e004406e82930cd60fac09781ad196613ec0078e11074e1f22008c01512f20004013801712560afc0ab896b0016001c009801d12ea22f401489770d5207c403b86870612206c6b48025090e1c9c1a38225003e20347da808119e63b3c008802311ca08ec38d85970bf214e443e816480531c641354025802625a2011c293003100560138017000224ac00c80130526005200fc00112561cec39a82128033004c00380011256000c015875b02ae25ac035873b004625dc00c80111ebe031200cc02312ee004c0038019003d008e001802b02ae008c4b5401f800600ac0ab80130016001c00e8001004a03640f7401182ae004c00e88290021004e009802f0052175c01a80750059004e01780290bae00d425d800b003a290c00f8977105202344ba85d7002500be00584bd12ea250400e8007000224ac01485d7006a25ac25d87250016011c2ff89548053) (q (ReplayFast.packedGroup 4 0x44a002c0e70007000c0038001125600144bc828f007d00160008ecf000a001c14781570012002c1e6801f1c3e09d40a48975001a001c00280ef1c3e0a3c0ab85b10d6a37d403b80cd20de07c2006c91312de23e44b9844f12d10026004800b079a001c14884c5055e003a004c00500160f340038021008625dc00284c111ba002c00a88f9001a244c000892b00121f744b79085014e18240ca87f902d2282c14c811b12e5003e0218977122625e4003800112560a3c390800e800b00d44b580110ae2244c00980050a4a14ac2948979000e122c7bd8973000224ac124897100160d0c147829111f2237430180170d9e010c4bb90bb00120b2c39281bb10fa1794183915a802f25c44b989750ee20c1c06f4005802215c4489801312e2002c00380011256001400c89770012226400b848b12e629741578974802f244c4bb8011002e25c200cc571002625c40058007003e010c4ba8019091633444bc84f90e3a06c200cc04312ea15dc2b8800712e225bc000892b049241e41074005802215c4489801312e225ac00583cd000e006400d897700860a4414788290836023452188dd11f20034392895b11f225cc00583cd148602344ba8001125609244b8801f03d642ec5ae80df091e0014442831b0b2206b409f87a08037244c4b5800b000e) (ReplayFast.packedGroup 0 0xe0a240028001000600ec0048007051e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h60 h64 h91 h106 h116 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u27 := (R (R (R Z4066 u42 42) u91 91) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have u108 := (R (R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1375 92)
  have u44 := (R u108 Z2223 108)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3575,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1126 7),(R Z1900 u69 69),Z2654⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,(R (R u27 Z1345 27) u28 28),(R Z2062 u72 72),Z2803⟩,⟨⟨Z752,Z4041,Z752,Z752⟩,Z1528,Z2337,(R u57 Z2923 57)⟩,⟨⟨Z931,Z4126,Z931,Z931⟩,Z1693,(R (R Z2460 u44 44) u64 64),Z3323⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3619,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1168,(R u70 Z1941 70),Z2730⟩,⟨⟨(R u6 Z635 6),Z3832,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1453,Z2183,Z2824⟩,⟨⟨(R u1 Z806 1),Z4059,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1549,(R Z2380 u106 106),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u92 Z985 92),Z4145,(R u92 Z985 92),(R u92 Z985 92)⟩,Z1751,(R u57 Z2502 57),Z3380⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3686,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1212 u72 72),(R u7 Z1977 7),Z2759⟩,⟨⟨(R u70 Z674 70),Z3878,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,(R u124 (R u108 Z2268 108) 124),Z2850⟩,⟨⟨Z854,(R (R Z4091 u42 42) u106 106),Z854,Z854⟩,(R Z1586 u91 91),Z2398,Z3178⟩,⟨⟨Z1043,Z4167,Z1043,Z1043⟩,Z1789,Z2562,Z3441⟩⟩,⟨⟨⟨(R u27 Z493 27),Z3757,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1269,Z2017,Z2783⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2307,Z2888⟩,⟨⟨(R Z894 u66 66),Z4108,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1644 1),Z2425,(R Z3233 u64 64)⟩,⟨(R u70 Z1086 70),(R u108 Z1836 108),Z2613,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3589,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),Z1905,Z2663⟩,⟨⟨Z607,Z3801,Z607,Z607⟩,(R u124 (R u92 Z1414 92) 124),(R u57 Z2078 57),Z2807⟩,⟨⟨Z769,Z4046,Z769,Z769⟩,(R u27 Z1535 27),(R Z2351 u42 42),(R u57 Z2927 57)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4131,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R (R Z1715 u2 2) u42 42),(R u108 Z2468 108),Z3331⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3644,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1178,(R u70 Z1949 70),Z2745⟩,⟨⟨(R u6 Z647 6),Z3839,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1465,(R Z2194 u44 44),Z2836⟩,⟨⟨(R u65 Z821 65),Z4078,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1558,Z2384,(R u57 Z3106 57)⟩,⟨⟨Z1013,Z4149,Z1013,Z1013⟩,Z1760,(R u121 Z2516 121),Z3386⟩⟩,⟨⟨⟨Z433,Z3718,Z433,Z433⟩,(R u57 Z1223 57),(R u71 Z1991 71),Z2764⟩,⟨⟨Z682,Z3882,Z682,Z682⟩,Z1487,Z2278,Z2856⟩,⟨⟨Z863,Z4095,Z863,Z863⟩,(R (R Z1610 u28 28) u64 64),Z2409,(R Z3182 u64 64)⟩,⟨(R Z1053 u69 69),(R Z1797 u67 67),Z2567,Z3458⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u91 91),Z3761,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1293 u28 28),Z2025,Z2787⟩,⟨⟨(R u71 Z723 71),Z4027,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2315,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z898,(R (R Z4113 u42 42) u106 106),Z898,Z898⟩,(R u1 Z1656 1),Z2431,Z3237⟩,⟨(R u70 Z1095 70),Z1866,Z2619,Z3522⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3602,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2706⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,(R u124 (R u92 Z1420 92) 124),(R u121 Z2102 121),Z2812⟩,⟨⟨(R Z787 u72 72),Z4051,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u27 Z1539 27),Z2359,(R u121 Z2943 121)⟩,⟨⟨Z964,Z4135,Z964,Z964⟩,Z1731,(R u108 Z2479 108),Z3339⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3653,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1191,Z1958,(R Z2751 u125 125)⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1475,(R u108 Z2201 108),Z2840⟩,⟨⟨(R u65 Z830 65),Z4082,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,Z2388,(R u57 Z3116 57)⟩,⟨⟨(R Z1027 u5 5),Z4154,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1772 u3 3),(R u121 Z2525 121),Z3415⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3724,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1999 71),Z2768⟩,⟨⟨(R u7 Z694 7),Z3886,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2297,Z2863⟩,⟨⟨Z876,Z4100,Z876,Z876⟩,(R u92 Z1614 92),Z2414,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u6 Z1067 6),(R Z1820 u44 44),(R (R Z2591 u116 116) u122 122),Z3486⟩⟩,⟨⟨⟨Z529,Z3775,Z529,Z529⟩,Z1300,Z2043,Z2792⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,(R Z2325 u125 125),(R u57 Z2914 57)⟩,⟨⟨Z905,(R (R Z4117 u42 42) u106 106),Z905,Z905⟩,(R u65 Z1675 65),Z2435,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z1102 70),Z1879,(R (R Z2642 u116 116) u123 123),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3615,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z2722⟩,⟨⟨Z625,Z3827,Z625,Z625⟩,Z1430,(R u121 Z2109 121),Z2819⟩,⟨⟨(R u1 Z795 1),Z4055,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1544,Z2371,(R u57 Z2953 57)⟩,⟨⟨(R Z977 u28 28),Z4140,(R Z977 u28 28),(R Z977 u28 28)⟩,(R (R Z1745 u66 66) u106 106),(R u57 Z2493 57),Z3373⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3665,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1202,(R u7 Z1968 7),Z2755⟩,⟨⟨(R u70 Z667 70),Z3874,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1479 u125 125),(R u124 (R u108 Z2255 108) 124),Z2845⟩,⟨⟨(R u65 Z837 65),Z4086,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1581 u91 91),Z2393,(R u57 Z3123 57)⟩,⟨⟨Z1035,Z4160,Z1035,Z1035⟩,Z1780,(R u121 Z2532 121),Z3433⟩⟩,⟨⟨⟨(R u27 Z480 27),Z3739,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u121 Z1252 121),(R u71 Z2004 71),Z2778⟩,⟨⟨(R u7 Z703 7),Z4019,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1497,Z2301,(R Z2881 u64 64)⟩,⟨⟨Z884,Z4104,Z884,Z884⟩,(R u92 Z1625 92),Z2420,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u6 Z1074 6),(R u108 Z1827 108),Z2598,Z3500⟩⟩,⟨⟨⟨(R u108 (R u92 Z569 92) 108),Z3783,(R u108 (R u92 Z569 92) 108),(R u108 (R u92 Z569 92) 108)⟩,(R Z1320 u122 122),Z2054,Z2797⟩,⟨⟨Z745,(R (R Z4037 u42 42) u106 106),Z745,Z745⟩,Z1522,Z2329,(R u57 Z2918 57)⟩,⟨⟨(R u27 Z916 27),(R (R Z4122 u42 42) u106 106),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u65 Z1682 65),(R (R Z2456 u44 44) u64 64),Z3318⟩,⟨(R u7 Z1116 7),Z1889,Z2648,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3577,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R Z1901 u69 69),Z2657⟩,⟨⟨(R Z601 u5 5),Z3791,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1346 27) u28 28),(R Z2063 u72 72),Z2804⟩,⟨⟨Z755,Z4042,Z755,Z755⟩,Z1531,Z2339,(R u57 Z2924 57)⟩,⟨⟨Z937,Z4127,Z937,Z937⟩,Z1696,(R (R Z2461 u44 44) u64 64),Z3325⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3620,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1170,(R u70 Z1944 70),Z2733⟩,⟨⟨(R u6 Z638 6),Z3833,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,Z2185,Z2833⟩,⟨⟨(R u1 Z808 1),Z4061,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1550,(R Z2381 u106 106),(R u57 Z3013 57)⟩,⟨⟨(R u92 Z988 92),Z4146,(R u92 Z988 92),(R u92 Z988 92)⟩,Z1752,(R u57 Z2503 57),Z3382⟩⟩,⟨⟨⟨Z417,Z3689,Z417,Z417⟩,(R Z1213 u72 72),(R u7 Z1978 7),Z2760⟩,⟨⟨(R u70 Z676 70),Z3879,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1484,(R u124 (R u108 Z2269 108) 124),Z2853⟩,⟨⟨Z856,Z4092,Z856,Z856⟩,Z1587,Z2399,(R Z3179 u64 64)⟩,⟨Z1045,(R Z1794 u67 67),Z2563,Z3443⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3758,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1290 u28 28),Z2019,Z2784⟩,⟨⟨(R u71 Z717 71),Z4024,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2309,Z2889⟩,⟨⟨(R Z895 u66 66),Z4109,(R Z895 u66 66),(R Z895 u66 66)⟩,(R u1 Z1647 1),Z2427,(R Z3234 u64 64)⟩,⟨(R u70 Z1089 70),(R Z1848 u116 116),Z2615,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3591,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1142 71),(R u6 Z1909 6),Z2666⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,(R u124 (R u92 Z1416 92) 124),(R u57 Z2080 57),Z2808⟩,⟨⟨Z775,Z4047,Z775,Z775⟩,Z1536,(R Z2354 u42 42),(R u57 Z2928 57)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4132,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R (R Z1718 u2 2) u42 42),Z2470,Z3333⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3645,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1181,(R u70 Z1950 70),(R Z2747 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3840,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1466,(R Z2195 u44 44),Z2837⟩,⟨⟨(R u65 Z824 65),(R (R Z4079 u42 42) u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1562,Z2385,(R u57 Z3110 57)⟩,⟨⟨Z1019,Z4151,Z1019,Z1019⟩,Z1763,(R u121 Z2519 121),Z3390⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3719,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u57 Z1225 57),(R u71 Z1993 71),Z2765⟩,⟨⟨Z686,Z3883,Z686,Z686⟩,Z1488,Z2280,Z2857⟩,⟨⟨(R Z866 u2 2),Z4096,(R Z866 u2 2),(R Z866 u2 2)⟩,(R Z1611 u64 64),Z2410,Z3183⟩,⟨(R Z1054 u69 69),(R Z1798 u67 67),Z2586,Z3462⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u91 91),Z3762,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1295 u28 28),Z2028,Z2788⟩,⟨⟨(R u71 Z726 71),Z4028,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2317,(R Z2908 u116 116)⟩,⟨⟨(R u27 Z900 27),(R (R Z4114 u42 42) u106 106),(R u27 Z900 27),(R u27 Z900 27)⟩,(R u1 Z1659 1),Z2432,Z3257⟩,⟨(R u70 Z1097 70),Z1869,Z2620,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3610,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2707⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,(R u124 (R u92 Z1421 92) 124),(R u121 Z2104 121),Z2813⟩,⟨⟨(R Z790 u72 72),(R (R Z4052 u42 42) u106 106),(R Z790 u72 72),(R Z790 u72 72)⟩,(R u27 Z1540 27),Z2363,(R u121 Z2944 121)⟩,⟨⟨(R Z973 u28 28),Z4136,(R Z973 u28 28),(R Z973 u28 28)⟩,(R (R Z1741 u66 66) u106 106),(R Z2485 u128 128),Z3341⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3654,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,(R u7 Z1962 7),(R Z2752 u125 125)⟩,⟨⟨Z656,Z3866,Z656,Z656⟩,(R Z1476 u125 125),(R u108 Z2203 108),Z2841⟩,⟨⟨(R u65 Z832 65),Z4083,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1570,Z2389,(R u57 Z3117 57)⟩,⟨⟨(R Z1028 u5 5),Z4156,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1773,(R u121 Z2528 121),Z3417⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z3733,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2000 71),Z2770⟩,⟨⟨(R u7 Z695 7),Z4015,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2298,Z2869⟩,⟨⟨Z878,Z4101,Z878,Z878⟩,(R u92 Z1618 92),Z2416,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u6 Z1069 6),(R Z1823 u44 44),(R Z2592 u122 122),Z3488⟩⟩,⟨⟨⟨(R (R Z550 u28 28) u44 44),Z3776,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u92 Z1306 92),Z2045,Z2793⟩,⟨⟨(R u71 Z732 71),Z4034,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,(R Z2326 u125 125),(R u57 Z2915 57)⟩,⟨⟨(R u27 Z907 27),(R (R Z4118 u42 42) u106 106),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u65 Z1676 65),Z2437,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u70 Z1103 70),Z1880,(R (R Z2644 u116 116) u123 123),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3616,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),(R u70 Z1935 70),Z2725⟩,⟨⟨(R Z627 u69 69),Z3828,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1450,(R Z2112 u106 106),Z2820⟩,⟨⟨(R u1 Z798 1),Z4056,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u27 Z1545 27),(R Z2376 u106 106),(R u57 Z2955 57)⟩,⟨⟨Z978,Z4141,Z978,Z978⟩,Z1746,(R u57 Z2496 57),Z3375⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3670,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1204,(R u7 Z1971 7),Z2756⟩,⟨⟨(R u70 Z668 70),Z3875,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1480 u125 125),(R u124 (R u108 Z2257 108) 124),Z2846⟩,⟨⟨Z840,Z4088,Z840,Z840⟩,(R Z1582 u91 91),Z2394,(R u57 Z3124 57)⟩,⟨⟨Z1037,Z4161,Z1037,Z1037⟩,Z1783,Z2537,Z3434⟩⟩,⟨⟨⟨Z481,Z3746,Z481,Z481⟩,(R u121 Z1260 121),Z2005,Z2780⟩,⟨⟨(R u7 Z704 7),Z4020,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,Z2302,(R Z2883 u64 64)⟩,⟨⟨Z886,Z4105,Z886,Z886⟩,(R u92 Z1630 92),Z2421,Z3211⟩,⟨(R u6 Z1076 6),Z1829,Z2604,Z3508⟩⟩,⟨⟨⟨Z580,Z3784,Z580,Z580⟩,(R u27 Z1333 27),(R Z2059 u72 72),Z2800⟩,⟨⟨Z746,Z4038,Z746,Z746⟩,Z1523,Z2331,(R u57 Z2919 57)⟩,⟨⟨(R Z921 u3 3),Z4123,(R Z921 u3 3),(R Z921 u3 3)⟩,(R u65 Z1684 65),(R Z2457 u44 44),Z3319⟩,⟨(R u7 Z1118 7),Z1890,Z2650,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R Z1902 u69 69),Z2659⟩,⟨⟨(R Z602 u5 5),Z3792,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1347 27) u28 28),Z2064,Z2805⟩,⟨⟨Z758,Z4043,Z758,Z758⟩,Z1533,Z2343,(R u57 Z2925 57)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4128,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1699,Z2465,Z3327⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3632,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1172,(R u70 Z1946 70),Z2736⟩,⟨⟨(R u6 Z641 6),Z3835,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,(R Z2191 u44 44),Z2834⟩,⟨⟨(R u1 Z811 1),Z4062,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u27 Z1552 27),Z2382,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z1000 u116 116),Z4147,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1754,(R u57 Z2505 57),Z3384⟩⟩,⟨⟨⟨Z421,Z3696,Z421,Z421⟩,Z1216,Z1979,Z2761⟩,⟨⟨(R u70 Z677 70),Z3880,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,(R u108 (R Z2271 u106 106) 108),Z2854⟩,⟨⟨Z858,Z4093,Z858,Z858⟩,Z1595,Z2401,(R Z3180 u64 64)⟩,⟨Z1048,(R Z1795 u67 67),Z2564,Z3445⟩⟩,⟨⟨⟨Z513,Z3759,Z513,Z513⟩,(R Z1291 u28 28),Z2022,Z2785⟩,⟨⟨(R u71 Z720 71),Z4025,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2311,Z2901⟩,⟨⟨(R Z896 u66 66),Z4111,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1653 1),Z2429,(R Z3235 u64 64)⟩,⟨(R u70 Z1091 70),Z1852,Z2616,Z3517⟩⟩⟩,⟨⟨⟨⟨Z161,Z3593,Z161,Z161⟩,(R u71 Z1144 71),(R u6 Z1912 6),(R Z2673 u60 60)⟩,⟨⟨Z610,Z3806,Z610,Z610⟩,(R u124 (R u92 Z1417 92) 124),(R u57 Z2081 57),Z2810⟩,⟨⟨Z781,Z4049,Z781,Z781⟩,Z1537,Z2357,(R u57 Z2929 57)⟩,⟨⟨Z951,Z4133,Z951,Z951⟩,Z1722,(R u108 Z2472 108),Z3335⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1184 u8 8),(R u70 Z1951 70),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z650 6),Z3841,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,(R u108 Z2197 108),Z2838⟩,⟨⟨(R u65 Z826 65),Z4080,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1563,Z2386,(R u57 Z3111 57)⟩,⟨⟨Z1022,Z4152,Z1022,Z1022⟩,(R Z1768 u3 3),(R u121 Z2522 121),Z3412⟩⟩,⟨⟨⟨Z453,Z3721,Z453,Z453⟩,(R u57 Z1226 57),(R u71 Z1994 71),Z2766⟩,⟨⟨(R u7 Z688 7),Z3884,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,Z2283,Z2858⟩,⟨⟨(R Z868 u2 2),Z4097,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R Z1612 u28 28) u64 64),Z2411,(R Z3184 u64 64)⟩,⟨(R u6 Z1060 6),Z1799,(R (R Z2588 u116 116) u122 122),Z3463⟩⟩,⟨⟨⟨Z527,Z3763,Z527,Z527⟩,(R u92 Z1296 92),(R Z2033 u8 8),Z2790⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2320,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z902,(R (R Z4115 u42 42) u106 106),Z902,Z902⟩,(R u65 Z1670 65),Z2433,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z1099 70),(R Z1874 u5 5),Z2639,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3613,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1152 71),(R u6 Z1923 6),Z2712⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,(R u92 (R Z1422 u91 91) 92),(R u121 Z2106 121),Z2815⟩,⟨⟨(R Z791 u72 72),Z4053,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u27 Z1541 27),Z2365,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z975 u28 28),Z4138,(R Z975 u28 28),(R Z975 u28 28)⟩,(R (R Z1743 u66 66) u106 106),Z2488,Z3351⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3656,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,(R u7 Z1965 7),Z2753⟩,⟨⟨(R u70 Z661 70),Z3868,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1477 u125 125),(R u108 Z2205 108),Z2843⟩,⟨⟨(R u65 Z834 65),Z4084,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1575,Z2390,(R u57 Z3118 57)⟩,⟨⟨Z1032,Z4157,Z1032,Z1032⟩,Z1775,(R u121 Z2529 121),Z3424⟩⟩,⟨⟨⟨Z474,Z3735,Z474,Z474⟩,(R u121 Z1249 121),(R u71 Z2002 71),Z2771⟩,⟨⟨(R u7 Z697 7),Z4016,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1494,Z2299,Z2878⟩,⟨⟨Z880,(R (R Z4102 u42 42) u106 106),Z880,Z880⟩,Z1621,Z2418,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u6 Z1071 6),(R Z1824 u44 44),(R (R Z2593 u116 116) u122 122),Z3491⟩⟩,⟨⟨⟨(R (R Z552 u28 28) u44 44),Z3778,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u92 Z1307 92),Z2049,Z2794⟩,⟨⟨Z735,Z4035,Z735,Z735⟩,Z1519,(R Z2327 u125 125),(R u57 Z2916 57)⟩,⟨⟨Z911,(R (R Z4119 u42 42) u106 106),Z911,Z911⟩,(R u65 Z1679 65),Z2439,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1105,Z1883,(R (R Z2645 u116 116) u123 123),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3617,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,(R u70 Z1938 70),Z2726⟩,⟨⟨(R Z628 u69 69),Z3829,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1451,Z2170,Z2821⟩,⟨⟨(R u1 Z802 1),Z4057,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u27 Z1546 27),(R Z2377 u106 106),(R u57 Z3010 57)⟩,⟨⟨(R u92 Z979 92),Z4142,(R u92 Z979 92),(R u92 Z979 92)⟩,Z1748,(R u57 Z2497 57),Z3376⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3683,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1207,(R u7 Z1974 7),Z2757⟩,⟨⟨(R u70 Z670 70),Z3876,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,(R u124 (R u108 Z2259 108) 124),Z2847⟩,⟨⟨Z845,Z4089,Z845,Z845⟩,(R Z1583 u91 91),Z2395,Z3158⟩,⟨⟨Z1039,Z4163,Z1039,Z1039⟩,Z1784,Z2541,Z3437⟩⟩,⟨⟨⟨(R u27 Z484 27),Z3749,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u121 Z1261 121),Z2011,Z2781⟩,⟨⟨(R u7 Z706 7),(R (R Z4021 u42 42) u106 106),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,Z2304,(R Z2884 u64 64)⟩,⟨⟨Z889,Z4106,Z889,Z889⟩,(R Z1637 u128 128),Z2422,Z3231⟩,⟨(R u6 Z1077 6),(R u108 Z1830 108),Z2607,Z3509⟩⟩,⟨⟨⟨Z590,Z3786,Z590,Z590⟩,(R u27 Z1339 27),(R Z2060 u72 72),Z2801⟩,⟨⟨Z749,Z4039,Z749,Z749⟩,Z1525,Z2332,(R u57 Z2920 57)⟩,⟨⟨Z925,Z4124,Z925,Z925⟩,(R u65 Z1685 65),(R (R Z2458 u44 44) u64 64),Z3320⟩,⟨(R u7 Z1120 7),Z1892,Z2651,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R Z1903 u69 69),Z2660⟩,⟨⟨(R Z606 u5 5),Z3794,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u27 Z1348 27),(R u57 Z2076 57),Z2806⟩,⟨⟨Z768,Z4044,Z768,Z768⟩,Z1534,Z2345,(R u57 Z2926 57)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4130,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1705,(R u108 Z2466 108),Z3328⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3641,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1174,(R u70 Z1947 70),Z2738⟩,⟨⟨(R u6 Z642 6),Z3837,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,(R Z2193 u44 44),Z2835⟩,⟨⟨Z814,Z4077,Z814,Z814⟩,(R u27 Z1553 27),Z2383,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z1004,Z4148,Z1004,Z1004⟩,Z1757,(R u57 Z2506 57),Z3385⟩⟩,⟨⟨⟨Z424,Z3716,Z424,Z424⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1988 71),Z2762⟩,⟨⟨(R u70 Z679 70),Z3881,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,Z2276,Z2855⟩,⟨⟨Z860,Z4094,Z860,Z860⟩,(R (R Z1609 u28 28) u64 64),Z2404,(R Z3181 u64 64)⟩,⟨(R Z1051 u69 69),(R Z1796 u67 67),Z2565,Z3446⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u91 91),Z3760,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1292 u28 28),Z2023,Z2786⟩,⟨⟨(R u71 Z721 71),Z4026,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2313,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R Z897 u66 66),Z4112,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1655 1),Z2430,(R Z3236 u64 64)⟩,⟨(R u70 Z1093 70),Z1860,Z2618,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3596,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1146 71),(R u6 Z1915 6),Z2700⟩,⟨⟨Z612,Z3809,Z612,Z612⟩,(R u124 (R u92 Z1419 92) 124),(R u57 Z2083 57),Z2811⟩,⟨⟨(R Z786 u72 72),Z4050,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1538,Z2358,(R u121 Z2942 121)⟩,⟨⟨Z952,Z4134,Z952,Z952⟩,Z1725,(R u108 Z2474 108),Z3337⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3652,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1187 u8 8),Z1952,(R Z2750 u125 125)⟩,⟨⟨(R u6 Z651 6),Z3854,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1471,(R u108 Z2198 108),Z2839⟩,⟨⟨(R u65 Z828 65),Z4081,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1564,Z2387,(R u57 Z3112 57)⟩,⟨⟨(R Z1025 u5 5),Z4153,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1769 u3 3),(R u121 Z2523 121),Z3413⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3722,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1997 71),Z2767⟩,⟨⟨(R u7 Z691 7),Z3885,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1491,Z2291,Z2859⟩,⟨⟨Z875,Z4098,Z875,Z875⟩,(R (R Z1613 u28 28) u64 64),Z2412,Z3204⟩,⟨(R u6 Z1063 6),Z1800,(R (R Z2589 u116 116) u122 122),Z3479⟩⟩,⟨⟨⟨Z528,Z3764,Z528,Z528⟩,(R u92 Z1297 92),Z2039,Z2791⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,(R Z2323 u125 125),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R u27 Z903 27),(R (R Z4116 u42 42) u106 106),(R u27 Z903 27),(R u27 Z903 27)⟩,(R u65 Z1673 65),Z2434,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z1100 70),(R Z1875 u5 5),(R (R Z2641 u116 116) u123 123),Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3614,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2721⟩,⟨⟨Z622,Z3826,Z622,Z622⟩,Z1428,(R u121 Z2107 121),Z2817⟩,⟨⟨Z792,Z4054,Z792,Z792⟩,Z1543,Z2369,(R u57 Z2951 57)⟩,⟨⟨(R Z976 u28 28),Z4139,(R Z976 u28 28),(R Z976 u28 28)⟩,(R (R Z1744 u66 66) u106 106),(R u57 Z2490 57),Z3372⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3658,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,(R u7 Z1967 7),Z2754⟩,⟨⟨(R u70 Z664 70),Z3873,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1478 u125 125),(R Z2222 u123 123),Z2844⟩,⟨⟨(R u65 Z835 65),Z4085,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1576,Z2392,(R u57 Z3122 57)⟩,⟨⟨Z1034,Z4158,Z1034,Z1034⟩,Z1778,(R u121 Z2531 121),Z3425⟩⟩,⟨⟨⟨(R u27 Z477 27),Z3737,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1251 121),(R u71 Z2003 71),Z2776⟩,⟨⟨(R u7 Z701 7),Z4018,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1496,Z2300,(R Z2880 u64 64)⟩,⟨⟨Z882,Z4103,Z882,Z882⟩,(R u92 Z1624 92),Z2419,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u6 Z1073 6),(R Z1825 u44 44),Z2594,Z3495⟩⟩,⟨⟨⟨(R u108 (R u92 Z563 92) 108),Z3780,(R u108 (R u92 Z563 92) 108),(R u108 (R u92 Z563 92) 108)⟩,(R u92 Z1309 92),Z2051,Z2796⟩,⟨⟨Z739,Z4036,Z739,Z739⟩,Z1520,(R Z2328 u125 125),(R u57 Z2917 57)⟩,⟨⟨(R u27 Z913 27),(R (R Z4121 u42 42) u106 106),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u65 Z1681 65),Z2450,Z3317⟩,⟨(R u7 Z1113 7),Z1886,(R Z2646 u123 123),Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3618,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1163,(R u70 Z1940 70),Z2729⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1452,Z2181,Z2823⟩,⟨⟨(R u1 Z804 1),Z4058,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1547 27),(R Z2378 u106 106),(R u57 Z3011 57)⟩,⟨⟨(R u92 Z982 92),Z4143,(R u92 Z982 92),(R u92 Z982 92)⟩,Z1749,(R u57 Z2499 57),Z3378⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3684,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1210 u72 72),(R u7 Z1976 7),Z2758⟩,⟨⟨(R u70 Z673 70),Z3877,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1482,(R u124 (R u108 Z2266 108) 124),Z2849⟩,⟨⟨Z847,Z4090,Z847,Z847⟩,(R Z1585 u91 91),Z2396,Z3176⟩,⟨⟨Z1041,Z4164,Z1041,Z1041⟩,Z1786,Z2560,Z3439⟩⟩,⟨⟨⟨(R u27 Z490 27),Z3756,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1263 u91 91),Z2016,Z2782⟩,⟨⟨Z709,Z4022,Z709,Z709⟩,Z1502,Z2306,(R Z2885 u64 64)⟩,⟨⟨(R Z892 u66 66),Z4107,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1640,Z2424,(R Z3232 u64 64)⟩,⟨Z1079,(R u108 Z1834 108),Z2610,Z3510⟩⟩,⟨⟨⟨Z596,Z3787,Z596,Z596⟩,(R (R u27 Z1344 27) u28 28),(R Z2061 u72 72),Z2802⟩,⟨⟨Z751,Z4040,Z751,Z751⟩,Z1526,Z2333,(R u57 Z2922 57)⟩,⟨⟨Z928,Z4125,Z928,Z928⟩,Z1687,(R Z2459 u64 64),Z3321⟩,⟨(R u7 Z1122 7),Z1895,Z2653,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
