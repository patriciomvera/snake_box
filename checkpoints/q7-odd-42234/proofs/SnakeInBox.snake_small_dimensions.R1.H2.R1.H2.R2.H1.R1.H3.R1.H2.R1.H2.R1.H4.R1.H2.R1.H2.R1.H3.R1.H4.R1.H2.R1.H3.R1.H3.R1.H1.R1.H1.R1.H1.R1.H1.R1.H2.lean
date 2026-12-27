import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 1335443) (lf 11363464596172608667668) (lf 123709890977997) (lf 141304224555201)) (node (lf 101715631349897) (lf 9150449853405299277976) (lf 130307766132933) (lf 3391803)) (node (lf 123708011454621) (lf 1153027620231053472) (lf 139104396091597) (lf 100065759117336)) (node (lf 102816082665643) (lf 1531274456747122708) (lf 141303956299993) (lf 1572928))) (node (node (lf 1695919) (lf 1107989974287311014) (lf 8265136760400524181660) (lf 3547567)) (node (lf 120407194820755) (lf 68723839311925) (lf 16712016101) (lf 3490133)) (node (lf 55528894308389) (lf 127557309071496) (lf 132507192090831) (lf 105564391079976)) (node (lf 11611234469) (lf 6510288981) (lf 1040491) (lf 125358956118106))) (node (node (lf 117108525670547) (lf 66524816023605) (lf 123710025195679) (lf 3326223)) (node (lf 10805813397) (lf 106115691405487) (lf 131407411962059) (lf 3391845)) (node (lf 1026919682362613922) (lf 14027432133) (lf 13577312605488242360368) (lf 125356405981236)) (node (lf 12819226795) (lf 16711950553) (lf 8523604031) (lf 136354743648356))) (node (node (lf 87421443301523) (lf 136901614297257) (lf 9445746397716005191888) (lf 3424553)) (node (lf 14966579355) (lf 9371810785588751483038) (lf 59930565189677) (lf 3473785)) (node (lf 101716705222823) (lf 184724396580940) (lf 9445818463007429755056) (lf 138550679928886)) (node (lf 106114751783081) (lf 999920078253801626) (lf 1148553160883421374) (lf 139654620758136)))) (node (node (node (lf 17717067785) (lf 12148048020) (lf 139103053766869) (lf 9482770506747171700960)) (node (lf 7969822186296669536392) (lf 12752216234) (lf 1062977070778040484) (lf 3350935)) (node (lf 1008911880453079196) (lf 15369609413) (lf 9298240007368016167116) (lf 119856968712216)) (node (lf 129205167038635) (lf 121510599237829) (lf 141303956185273) (lf 138551351017536))) (node (node (lf 14161191059) (lf 1515577) (lf 9298167940976408625308) (lf 3227913)) (node (lf 981871590655615122) (lf 35738356244535) (lf 136905372803241) (lf 3490135)) (node (lf 95119098552483) (lf 120410416455883) (lf 140203773485263) (lf 1376296)) (node (lf 15906218149) (lf 6510288921) (lf 876603) (lf 138553095848026))) (node (node (lf 117110136316053) (lf 35737953443865) (lf 140202699612319) (lf 3277079)) (node (lf 1302559) (lf 106115691372703) (lf 1071986469458690250) (lf 3539301)) (node (lf 161631296618535) (lf 15906480325) (lf 141303419363537) (lf 136351522422836)) (node (lf 16040583343) (lf 1794139) (lf 141304358953151) (lf 1966192))) (node (node (lf 86871620378770) (lf 136902151184565) (lf 9445746397715736690848) (lf 3244331)) (node (lf 8191210140627843104918) (lf 11806208975238779568176) (lf 132507057873125) (lf 3219847)) (node (lf 128105521160357) (lf 15101206733) (lf 16510632146) (lf 119859250413626)) (node (lf 132503030833321) (lf 53332555817045) (lf 141304359002305) (lf 132503030833321)))) (node (node (node (lf 147339658756124) (lf 1396149973103861782) (lf 123709890928845) (lf 9482770504547611443392)) (node (lf 1270046982769180699) (lf 104466155389082) (lf 1908841) (lf 3522881)) (node (lf 11476967587) (lf 14564335813) (lf 9298226494919463764140) (lf 128653061865496)) (node (lf 129205167022243) (lf 990910679573217476) (lf 1153058410315186360) (lf 125358553464916))) (node (node (lf 945840594210685075) (lf 66524279136309) (lf 53332690034719) (lf 3260685)) (node (lf 4093911069) (lf 35738356211743) (lf 1925227) (lf 3318163)) (node (lf 125905692565667) (lf 119860593524939) (lf 1080995317913600174) (lf 138549740404776)) (node (lf 7449485359) (lf 66526426865689) (lf 1711436585126035516) (lf 128657893703776))) (node (node (lf 954862087519248530) (lf 106115288719541) (lf 1144037465621381278) (lf 3522841)) (node (lf 6375612447) (lf 105015911309487) (lf 1071985919098699946) (lf 3441009)) (node (lf 100617059360931) (lf 14966989007) (lf 132507057660081) (lf 105565330604086)) (node (lf 35737416605737) (lf 121510733439179) (lf 140204310388959) (lf 131957099724906))) (node (node (lf 1253401) (lf 106115288604825) (lf 15772442787) (lf 3391797)) (node (lf 53328528777241) (lf 106115691389105) (lf 139104127639781) (lf 3359103)) (node (lf 6789194545579406164104) (lf 1080987069898670284) (lf 139654621749430) (lf 128655343566906)) (node (lf 1080961229026328744) (lf 51133398294605) (lf 141304358904033) (lf 1080961229026328744)))) (node (node (node (lf 13691617436) (lf 135802505339063) (lf 139103322218653) (lf 3416479)) (node (lf 102814874558611) (lf 68723839311931) (lf 66528037642281) (lf 3342673)) (node (lf 15235113123) (lf 15637979273) (lf 62129856929839) (lf 139648178307096)) (node (lf 1417261) (lf 990909030104334484) (lf 1040509) (lf 136353669906516))) (node (node (lf 1243022086335823893) (lf 66524279136297) (lf 6376087583) (lf 3211535)) (node (lf 6241624093) (lf 69823216705591) (lf 131407546245291) (lf 3490145)) (node (lf 125906229469349) (lf 14027432139) (lf 62129856716849) (lf 105565196386356)) (node (lf 11879702695) (lf 123709622493337) (lf 17181941980) (lf 139653010145376))) (node (node (lf 2080579607) (lf 106115288719529) (lf 12986944728738600517664) (lf 3277089)) (node (lf 12819112095) (lf 140200551866527) (lf 62129722712141) (lf 3375481)) (node (lf 1384489) (lf 16040845519) (lf 9445818464107210014896) (lf 1490998)) (node (lf 11216124826914795126824) (lf 122610245001371) (lf 1153061708850118878) (lf 136355548954736))) (node (node (lf 119307280507029) (lf 7084382990303170461848) (lf 1603340847951945764) (lf 3359031)) (node (lf 123705863954589) (lf 141300197744801) (lf 139104127639725) (lf 3506559)) (node (lf 8560118009301034123400) (lf 119860996235410) (lf 206716306915384) (lf 139650460008506)) (node (lf 33538661720085) (lf 68725987057749) (lf 141304224751841) (lf 33538661720085))))) (node (node (node (node (lf 1327250) (lf 12349513892) (lf 139103322218715) (lf 141303956250817)) (node (lf 6789122479188201341064) (lf 1531963) (lf 128108474179749) (lf 3195197)) (node (lf 123708011454617) (lf 9445602264933327044768) (lf 139104396091565) (lf 102264782405656)) (node (lf 129204361732267) (lf 186922882998292) (lf 141303956299961) (lf 128655746220096))) (node (node (lf 13825851550) (lf 1107989974287310998) (lf 9298167940976811344028) (lf 3383707)) (node (lf 120409073901723) (lf 95509714830349899919622172) (lf 136904835899561) (lf 3539285)) (node (lf 55528894341157) (lf 127557845942408) (lf 132507192090799) (lf 116559507521576)) (node (lf 15906218155) (lf 8120901717) (lf 1040475) (lf 1785946))) (node (node (lf 117110136283283) (lf 31339638497305) (lf 140202833862863) (lf 3178773)) (node (lf 14832378013) (lf 106115691405471) (lf 131407411962027) (lf 3424613)) (node (lf 1026919682631049378) (lf 14832771277) (lf 13577312604388730732592) (lf 1474612)) (node (lf 16040452267) (lf 15101272217) (lf 1720444884026638398) (lf 138553766936676))) (node (node (lf 100615582834835) (lf 136901614297241) (lf 8302034753247350751392) (lf 3457321)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 68727060930661) (lf 3506553)) (node (lf 128104984289447) (lf 184725470322764) (lf 2023651) (lf 139650191573046)) (node (lf 132503030849705) (lf 990912328639266970) (lf 141304359002361) (lf 139654889193596)))) (node (node (node (lf 11342651529) (lf 101167217803412) (lf 121510733455517) (lf 9482770506747171700928)) (node (lf 7969822190145161576584) (lf 12752216218) (lf 1044961022799544484) (lf 3375425)) (node (lf 1008911880453079192) (lf 15369674949) (lf 9298240007368016167084) (lf 123155503644696)) (node (lf 102816082649251) (lf 121510599237781) (lf 141303956054201) (lf 139650862661696))) (node (node (lf 10403111059) (lf 35737953558581) (lf 1826911) (lf 3178765)) (node (lf 981886983818403986) (lf 35738356244527) (lf 16175145129) (lf 3539287)) (node (lf 99517145063587) (lf 129206509478091) (lf 140203773485231) (lf 128654135607336)) (node (lf 1062946280693907620) (lf 8120901657) (lf 745531) (lf 139652607492186))) (node (node (lf 117110136348821) (lf 66524816023593) (lf 1144037465621479630) (lf 3375385)) (node (lf 2214846491) (lf 140200686117047) (lf 1071986469458690218) (lf 3285391)) (node (lf 96218610196643) (lf 15906611405) (lf 132507191877809) (lf 138550545711156)) (node (lf 8781505959783715651750) (lf 1558297154291458074) (lf 141304358887647) (lf 2031736))) (node (node (lf 100065759912082) (lf 101716973658265) (lf 9445746396616225063072) (lf 3309867)) (node (lf 1318945) (lf 11806208975238779568160) (lf 139104396091627) (lf 3416479)) (node (lf 101716705222793) (lf 16174948557) (lf 17114800375) (lf 123157785346106)) (node (lf 132504104607917) (lf 53332555817037) (lf 141304358969585) (lf 132504104607917)))) (node (node (node (lf 1417373) (lf 11437260579666835849238) (lf 139103322218709) (lf 9482761497348356702400)) (node (lf 1270064574955225115) (lf 35738222026805) (lf 66528037642341) (lf 3547567)) (node (lf 15235063971) (lf 15638077637) (lf 9298240007367613317292) (lf 131951596797976)) (node (lf 837765199746654370) (lf 8117540287063797563540) (lf 1153058410315055288) (lf 1736788))) (node (node (lf 1220629) (lf 35737953558569) (lf 8523620447) (lf 3293453)) (node (lf 6241394717) (lf 69823350956087) (lf 7449976939) (lf 3375457)) (node (lf 125906229436579) (lf 128656686547147) (lf 1144046262788145326) (lf 139649252048936)) (node (lf 7449468967) (lf 66526963769369) (lf 141304224653533) (lf 131956428636256))) (node (node (lf 954862087519273109) (lf 101717107974313) (lf 1843297) (lf 3162395)) (node (lf 6375596055) (lf 105015911309471) (lf 1941613) (lf 3457393)) (node (lf 95668787273890) (lf 16040730831) (lf 141303419314385) (lf 116560447045686)) (node (lf 62126769446957) (lf 121510733439131) (lf 140204310388927) (lf 136355146301546))) (node (node (lf 84628054252200188107210772) (lf 136902151184553) (lf 128658163130530) (lf 3424565)) (node (lf 53330676293661) (lf 106115691389089) (lf 130307900350669) (lf 3383707)) (node (lf 8560118009301034123428) (lf 14698586323) (lf 2039929) (lf 131953878499386)) (node (lf 1080969475564880044) (lf 68725718605909) (lf 141304358904001) (lf 1080969475564880044)))) (node (node (node (lf 18119770142) (lf 105015642742935) (lf 139103053717709) (lf 3449251)) (node (lf 120407060603027) (lf 68723570860085) (lf 136905372803301) (lf 3375445)) (node (lf 1017906985415508131) (lf 15638143185) (lf 69826572574767) (lf 98967321215016)) (node (lf 3288703013) (lf 990910679573102740) (lf 1024107) (lf 138552693194836))) (node (node (lf 99516071190675) (lf 66524279136281) (lf 8523603999) (lf 3244303)) (node (lf 10805813403) (lf 69823216672815) (lf 130307900334283) (lf 3514795)) (node (lf 125906229502117) (lf 13758980293) (lf 13577312605488510992464) (lf 116560312827956)) (node (lf 12819243183) (lf 16711885013) (lf 140754468831452) (lf 1867876))) (node (node (lf 3691192343) (lf 106115288719513) (lf 12986944728738332016672) (lf 3227941)) (node (lf 14966595743) (lf 140200551833775) (lf 62129722712109) (lf 3408249)) (node (lf 89464347826477860678582308) (lf 1071978771065200842) (lf 8892402629997261095088) (lf 128655075131446)) (node (lf 97318524526761) (lf 120410684874907) (lf 1153061708850118846) (lf 138554572243056))) (node (node (lf 88520954912905) (lf 9150449853405433594024) (lf 195720049893412) (lf 3408183)) (node (lf 106113677910169) (lf 869299194036617376) (lf 139104396091621) (lf 3539327)) (node (lf 8560118009301034107016) (lf 1744981) (lf 1693419987324829752) (lf 116561118134336)) (node (lf 1387141674337476644) (lf 53332555767837) (lf 141304224751809) (lf 1387141674337476644))))) (node (node (node (node (lf 1122313) (lf 12349513876) (lf 123709890977949) (lf 141303956119745)) (node (lf 7969714099905612644488) (lf 11584834534455803985946) (lf 130307497435301) (lf 3277117)) (node (lf 864779649745649816) (lf 1153027619828400288) (lf 139104127590605) (lf 105563317338136)) (node (lf 102815948431523) (lf 121510330785941) (lf 136905775456441) (lf 131954281152576))) (node (node (lf 10134659219) (lf 1107986675685179542) (lf 9298167940976811278492) (lf 3178761)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 15638241449) (lf 3359063)) (node (lf 1315079681447624741) (lf 127557846040712) (lf 140203907735759) (lf 123156577386536)) (node (lf 11879686309) (lf 5973385241) (lf 1040443) (lf 128657491050586))) (node (node (lf 99516339658901) (lf 66524279119913) (lf 140202833862815) (lf 3195157)) (node (lf 14832345237) (lf 140200686117051) (lf 131407411765419) (lf 3457381)) (node (lf 1026919682631073957) (lf 15906513101) (lf 132507192107185) (lf 128654940913716)) (node (lf 12819226791) (lf 16711884953) (lf 141304358953199) (lf 139653278580836))) (node (node (lf 100615985504407) (lf 106115288703145) (lf 9445746397716005191840) (lf 3522857)) (node (lf 14966579351) (lf 9371806279240076607646) (lf 62129722662989) (lf 3539321)) (node (lf 101716168335497) (lf 15101206735) (lf 2023635) (lf 105565599039546)) (node (lf 132504104607919) (lf 999919527894007962) (lf 141304359002353) (lf 132504104607919)))) (node (node (node (lf 11275534473) (lf 1499191) (lf 139103053766861) (lf 9482770506747171569856)) (node (lf 7969822190145161560200) (lf 104466155389082) (lf 1062975421309026468) (lf 3408193)) (node (lf 1008911880453062808) (lf 125908377247941) (lf 8855504637150434525356) (lf 125354526933016)) (node (lf 129204361715875) (lf 119311307415701) (lf 136904835801273) (lf 119860995244116))) (node (node (lf 14161207443) (lf 31339772813353) (lf 6510338139) (lf 3195149)) (node (lf 1286173) (lf 35738356244511) (lf 16712016041) (lf 3391835)) (node (lf 125905424130211) (lf 129207314784459) (lf 1144046262788374734) (lf 131952670539816)) (node (lf 1433647) (lf 66526963769429) (lf 2072701) (lf 125359358771296))) (node (node (lf 810733705035423890) (lf 66524816023577) (lf 1008928926708908190) (lf 3424537)) (node (lf 2214846487) (lf 140200686117039) (lf 1071986469458493610) (lf 3342703)) (node (lf 100616656707747) (lf 8707854109071898132676) (lf 141303419347177) (lf 139650057355316)) (node (lf 1450033) (lf 122610379350219) (lf 141304358887615) (lf 2064508))) (node (node (lf 100066162573463) (lf 136901614280873) (lf 15772459235) (lf 3178801)) (node (lf 53328528793625) (lf 11806208975238511067168) (lf 132507057873101) (lf 3441021)) (node (lf 128105521225897) (lf 132506252353741) (lf 16712130743) (lf 125356808634426)) (node (lf 132504104607913) (lf 68725987057755) (lf 141304358969569) (lf 132504104607913)))) (node (node (node (lf 1679517) (lf 105015777091751) (lf 123709890928797) (lf 3219847)) (node (lf 102815008792731) (lf 35738222026797) (lf 62129454227497) (lf 3178833)) (node (lf 11476983971) (lf 15638143173) (lf 1957999) (lf 136349643374616)) (node (lf 1053937981860438178) (lf 990910679573217428) (lf 1121531562716496056) (lf 128657088397396))) (node (node (lf 46732801155093) (lf 35737953558553) (lf 6510338079) (lf 3326221)) (node (lf 4093878293) (lf 69823350956079) (lf 131407546245347) (lf 3408225)) (node (lf 99517413531813) (lf 128657491853515) (lf 1974385) (lf 100067638165556)) (node (lf 7449600047) (lf 15101272277) (lf 140754468831452) (lf 136354475212896))) (node (node (lf 1237015) (lf 101717107974297) (lf 53332555735073) (lf 3277083)) (node (lf 10805829787) (lf 140200551866551) (lf 62129722712165) (lf 3482023)) (node (lf 100067236446375) (lf 14966972619) (lf 141303419314353) (lf 123157516910646)) (node (lf 62126769446953) (lf 121510733373595) (lf 140204310257855) (lf 138554169589866))) (node (node (lf 84628054252200188107194376) (lf 136902151184537) (lf 195720318353509) (lf 3506485)) (node (lf 53330676293657) (lf 141300197744825) (lf 130307900350637) (lf 3441023)) (node (lf 8560081976655523119240) (lf 14295916691) (lf 206716307046488) (lf 136351925076026)) (node (lf 1080969475564880040) (lf 51133398294557) (lf 141304358772929) (lf 1080969475564880040)))) (node (node (node (lf 1433759) (lf 135802505322663) (lf 139103053717661) (lf 3482023)) (node (lf 120409073885339) (lf 35738221977645) (lf 16175145189) (lf 3391829)) (node (lf 1351717) (lf 127557846040772) (lf 1648386740300103726) (lf 100066832859176)) (node (lf 4094009381) (lf 188022797303830) (lf 1024091) (lf 139652204838996))) (node (node (lf 117108257235091) (lf 35737953542185) (lf 123710025195727) (lf 3260687)) (node (lf 10537361557) (lf 69823216672799) (lf 130307900334251) (lf 3539297)) (node (lf 810742502202319010) (lf 14832738507) (lf 13577312605488510992432) (lf 119858847760436)) (node (lf 16040468655) (lf 14564368537) (lf 16980476124) (lf 128658162139236))) (node (node (lf 3691241495) (lf 136902151184567) (lf 12986944727638820388896) (lf 3227943)) (node (lf 10671579287) (lf 140200551833759) (lf 68726792478821) (lf 3424633)) (node (lf 89464347826477860678565896) (lf 1712209) (lf 9445818464107209818288) (lf 131953610063926)) (node (lf 106114751783085) (lf 999920078253867210) (lf 1153061708849987774) (lf 139654083887216))) (node (node (lf 101715631349909) (lf 9150449853405433594008) (lf 195720318328868) (lf 3424567)) (node (lf 106113677893785) (lf 1153027620231119024) (lf 132507057823949) (lf 92369177608216)) (node (lf 1400875) (lf 186923151458389) (lf 1693419987324829752) (lf 123158187999296)) (node (lf 1387141674337476628) (lf 105181121517887267174711324) (lf 141304224686305) (lf 1387141674337476628))))) (node (node (node (node (lf 17716936713) (lf 101167217803412) (lf 121510733455565) (lf 141303419248833)) (node (lf 7969822190145161576596) (lf 105015911211163) (lf 1062977070778040516) (lf 3309885)) (node (lf 1008894837821505688) (lf 14295867589) (lf 139104127590573) (lf 116558433779736)) (node (lf 129204227498147) (lf 117112149942421) (lf 141303956185305) (lf 136352327729216))) (node (node (lf 10403094675) (lf 1107989974220062870) (lf 9298154428528259072156) (lf 3211529)) (node (lf 837756402579759250) (lf 1564735) (lf 16712081641) (lf 3424599)) (node (lf 1315106069726691365) (lf 1044953874766004360) (lf 140203907735727) (lf 125355600674856)) (node (lf 15906250925) (lf 8120967257) (lf 876635) (lf 131956025983066))) (node (node (lf 117108525703317) (lf 66524279119897) (lf 140202699612367) (lf 3227925)) (node (lf 990879889489084564) (lf 106115691372719) (lf 129207851638955) (lf 3506533)) (node (lf 1368103) (lf 14832738501) (lf 141303419363561) (lf 131953475846196)) (node (lf 16040452263) (lf 1117015867454554264) (lf 141304358953183) (lf 1917034))) (node (node (lf 100615985488019) (lf 106115288703129) (lf 9445746397716005126304) (lf 3162411)) (node (lf 14966841503) (lf 1581121) (lf 62129722662957) (lf 3187075)) (node (lf 128105521160359) (lf 16174948559) (lf 1859795) (lf 116560715481146)) (node (lf 106114751766697) (lf 1810525) (lf 141304359002337) (lf 106114751766697)))) (node (node (node (lf 630829) (lf 1396149973103861798) (lf 139103053766813) (lf 9482770506746634698944)) (node (lf 1269787) (lf 12550750362) (lf 1062977070777794724) (lf 3440961)) (node (lf 11208532131) (lf 125358554316997) (lf 9298240007368015970476) (lf 1245208)) (node (lf 129205167055019) (lf 121510330671253) (lf 1153058410315186392) (lf 123159530176596))) (node (node (lf 14161240211) (lf 31339772813337) (lf 69825498701915) (lf 3244301)) (node (lf 2214830101) (lf 35738356211759) (lf 1117024664621449384) (lf 3342685)) (node (lf 99517413499043) (lf 129207314800843) (lf 1144046262788374702) (lf 136350717116456)) (node (lf 3288719403) (lf 53332287332377) (lf 8389500989) (lf 1835104))) (node (node (lf 954848893111279762) (lf 66524279021593) (lf 1144037465621479582) (lf 3490073)) (node (lf 4228128799) (lf 140200686117023) (lf 1062978719843958954) (lf 3408241)) (node (lf 100617059377319) (lf 14027448523) (lf 141303419347121) (lf 102266795671606)) (node (lf 62126769446959) (lf 122610379350171) (lf 141304358756543) (lf 2080894))) (node (node (lf 100066162565266) (lf 136901614280857) (lf 15369789603) (lf 3309873)) (node (lf 53330676293663) (lf 11806208974138999439392) (lf 132507057873069) (lf 3539325)) (node (lf 128105521160329) (lf 16175079633) (lf 17114783927) (lf 1523770)) (node (lf 864788446912544936) (lf 53332555816989) (lf 141304358969537) (lf 864788446912544936)))) (node (node (node (lf 1679533) (lf 105015777091735) (lf 139103322218701) (lf 3350935)) (node (lf 120407194837147) (lf 35738222026781) (lf 66527500738601) (lf 3211601)) (node (lf 15235080355) (lf 14564237449) (lf 69826572574827) (lf 138548666662936)) (node (lf 1053944579064430763) (lf 972894631594852500) (lf 1153058409375531192) (lf 131955623329876))) (node (node (lf 46732801187861) (lf 66524816023607) (lf 8523604059) (lf 3162383)) (node (lf 6241361941) (lf 69823350956063) (lf 131407546245323) (lf 3440993)) (node (lf 125905692598437) (lf 6241787981) (lf 62129856946257) (lf 102266661453876)) (node (lf 11879702699) (lf 136904298930389) (lf 17181941996) (lf 138553498501216))) (node (node (lf 30238650343447) (lf 136901614297269) (lf 12986944728738600517712) (lf 3178785)) (node (lf 10805829783) (lf 140200551866543) (lf 68727060930667) (lf 3252619)) (node (lf 100067236438178) (lf 16040714443) (lf 9445818464107210014928) (lf 125356540198966)) (node (lf 11215908654132681343016) (lf 122610245066907) (lf 140203773386943) (lf 139653681234026))) (node (node (lf 88520954929301) (lf 136901614182553) (lf 1603340847951945764) (lf 3522869)) (node (lf 10625612834976808796184) (lf 141300197744817) (lf 139104127639757) (lf 3473791)) (node (lf 8560118005452542083208) (lf 14698569875) (lf 206716307046456) (lf 138550948364346)) (node (lf 1482805) (lf 53332555767885) (lf 141304224751857) (lf 1482805)))) (node (node (node (lf 1695903) (lf 855785096552431766) (lf 9298167940976811344076) (lf 3514795)) (node (lf 102815008776339) (lf 35738221977629) (lf 132506789388457) (lf 3424597)) (node (lf 29140078370853) (lf 118761216049288) (lf 140203907735787) (lf 102265856147496)) (node (lf 11879686315) (lf 1777753) (lf 1024059) (lf 123159932829786))) (node (node (lf 99516339626131) (lf 35737953542169) (lf 140202833862875) (lf 3293455)) (node (lf 14832345243) (lf 106115691405495) (lf 130307900137643) (lf 3375461)) (node (lf 1026915284316102818) (lf 15906480331) (lf 13577312605488510795824) (lf 123157382692916)) (node (lf 11745452199) (lf 136903762026649) (lf 2089087) (lf 131956697071716))) (node (node (lf 1252030385236410391) (lf 101717107875993) (lf 141302345441441) (lf 3375401)) (node (lf 12819095707) (lf 7084410014100092207262) (lf 59930565189709) (lf 3449251)) (node (lf 97318121824421) (lf 62128917192781) (lf 9445818464106941382832) (lf 136351656640566)) (node (lf 132503030849709) (lf 999920078253867162) (lf 1153061708313116862) (lf 138555109113976))) (node (node (lf 101715094446217) (lf 9150449853405433495704) (lf 128108474425541) (lf 3506487)) (node (lf 123705863938201) (lf 1153027620231119008) (lf 132507057823917) (lf 98966247473176)) (node (lf 1342130966160048171) (lf 1531274456747122708) (lf 141303956300009) (lf 125357211287616)) (node (lf 1387139475112755220) (lf 123709890978005) (lf 141304224686273) (lf 1387139475112755220))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d411f82ea93130cbc1ee4987865e133a4c2c32f0991260e1ac83510abd26063f2857492ff002c192497d865e0d6a4bdc00b01191b7e25f83e28ce71b7c3394979826e12224bbc0bb05fd25d62b585da92e713cc264833b090d25c605f828a92df0384145496d89da13bc00c496b83120a224b4c1a303291ac61ae845a836b06d40d9820e8c670044358863287db0fb43c64967831e0a224b2c80f0ae9165e25683c50b2d195e25685908c6f195c00dc6e70c6e006a0a1c1110285258e00580828c7f1ac431f801a92c30454144495f832a0a224aec00b078a022a4adc5750db61b0637586c108f525661e2859492af06841444955921215d234ac6950035254e0c8828892a304e4101491581aa02ec08348a188660e72285c309090d13fe27f88a08a13142400b850a805f00bc48a494f892a240a4a6c015002614324a5c4090b7125262bc8947908207ea4a2c41d083600624a1c417083200624a0c56b0bd6163a49fc3a106f924f61648065044524ee09684889273149c16b85da83c7078c293855e926f0ccc1f046498746235a31ec5e10bb20b14309405f8036017c31e86cb0c9124d6045808d004a01ba499c1d50a8524c61e885688d3f1b7c34f46c38dbe1b0a326c6df0c99131e26383e48dab044c23946d3898e0a42350c6d50da519d6350867503f924be02d8235120a0acc33f8210925b00041bc463b8c76006a495c58d060524a627d88f29133226422c461b81ea116430d857c8d7717a445d46b98d761ae247ac0a511e9249e26a8476924b138c23a492380b601ca311c0f50c462412490c5d10991247e02a839c923b14cc264491b854e14f428a85da9233010c10446a587661a9248bc27b009209fa48ac6dd0ad1244e090847a92230eb42ba490f89a611d2486c03503fd19f636f867c91ab0ec401a86a991aa15ea33fc6a90d7619fa36ec00108e51ace41485788d4b093407a857908b2186e30d86dc8c471a9431186b308b122562b6889492171a6c1ce4909873a241e45586d88d3b0e0430cc6190d39241602d839c9207075429e490186ee029a47fc2610449236646c857491fb09b42c848b5916a11da47dc84308ed23e620185b891ef14342de48f586660f92479c5e50b6d19c633886198c32238a348c4730ad11886310869091e3095c10148ef85520842379c5fd0b6919e626985bc8c9719e4379864a91db178c2da48eb89aa124c23a462d8c5a006a474c0ef05620bb2473c241052607ea472c3e906f918ae315801091c71b6c2bc48e1806a0e0246fc2470af1237626e847491b700d41c148d98db6186434e838291af0df434e86190db615d246ac6e30c3e0e02469c03503f9234619d830e919f0dcc1ef48cd8b7216dc20e888a9197232c20b85050b69232e44085b691930d2c00c84190a21231e1a3830e918b16dc28388be918716dc460c503117f16e440ec40f103922f629283670abd22ee16585dc91730f0c23448b7848215e245ac8430ae922ce185839a916316e42db8205018a2022457c26f0b2522b628f88608a7f134c29f46a78dbe1a9a455c6f30d491a0e3748682915311b42b448a7871e082243ec26510f9190613281ed05f5185e00d86170c8114e629c845a914b02941f248a38d3a1bac35a48a189fa0062332c6210cc9198636f8660913f0c2c243488b8a02222a44ec2bf0445226e16a828a91331bc43594897838a008a30dc61b0d6d225612b85929127223c346489184d2164a447c6eb0ce1223637586c09117140c00c465f902a197a327c6bb0c9d22261838390910f19e4379868a910b186c36e46538dce194a441c6dd0dbe1a3a43ac4ad10e9198e2b682570445187630e86629103141c00c487f858a0a2a43ec1ed060921ee1b983ff07bd19de310867690f31b6c375867103fd187e30f86a08ceb1aec33a48778dd61a7243ac26d0b2921ce36c86f18de61bc2438c6dd0dbe1b4232ec6d70cb921be12e859090db13c42db486b8776163a420c8410ce121a62b682570449219e2f485b690cb122c244834909fe0062431c19109a121862b585eb0bb1217e0c8800290bb0cfc0d1801890b721342f04859903e215e0c5829090ab0cfc1f1485388de000a428c0a30045213e0c0828c909b0b6416b802290970a24145818510930294001484788de15a2422c5250bca1762421c6c110831bac36d483f903e0f9241ec033070120ee1f3837c81d3043407448398fca0df241bc28b01ce0f7a41ac0a507bd20ce161828a90630d5401146c58c3a1b12417c05b04211a6e34d86a4905b0d2c264482b8b6e17142b448298db6209e30c869d06f920962248823888e008a34dc6230d3520861f1881f86ee000a40ec40d0031206e1968018903314ac31cc529004518b631c861580221854316481788e2000a40ac6f30cf1204e2498476902315ac2f185d8901f1b6c406c6190d8211d234ac6950c6d202e0c580028d2b1b9c34a480989f213dc00c4807865e111c1ee48058c72006a401c0330061200624985768fff000c09582068ffb01241cb47fb8f0215e411b87588fe71fcc3f647f984821d423f9c7ef0fe604e43fbc7510feb092c38e47f38fde08e411b81390e411fc618583908fdf08a410187ed8fd61d4412087348fd708c411b87388fd31f2c3dd84930f911f9e1d387ac8fcb1f941d183a70f1d1f963cc83a10f69) (q (ReplayFast.packedGroup 6 0x2230cc61907052c3605f828c96170ef40264b09877a0212583c33b06611bce20986f2960b06840c94b038a0616da580c0c106012bfe061810695fb02fc05449478462251c2bb4afb875a0df221dc205041209b409f42b788760adc2e14af98866115a57bc5e70b692bd615085b081a301641ce80d100e52bce3008a6c95e3129c1e0858e95df03740344aed8db622344754201853a048c10046b18d620c7a575c05908720e72562c153038e2b12574c0f500e52b9e1fc8a0095cb0a740e789ca95c70edc2f6859295c310b41ce4adf892e15d256ec3dd15b70d642644ad98a52111c2f04ad7837607ca56ac5e10a8e1772569c3a30af12b460e28152959f071c0a94a3d88da28f2566c3a5120927f614e89fc95970b5c1444ac9853a07ec0cdc19b05d12b1e0c78290958b06fc2654ac383920b8a509c18f05ae0a42158c22b0562284a507c29f141d2b062bc888305d52afe407857880af0af402b8210957b102455dc37307312ae615186858c621a1255bc2f308c92ad62b285d8956701741ce4ab188920f72508c2ad1421237e12388de955f0e8c1c04aad8bce176219bc33706f902ce05c82eb016602bc1c040b9817202d41c04aab887e1772554c6010b712a9e0c784ca954b125c09088fb91f615da302c60511212a8e13b85928dd30754374492f874a24ba06bc08d0112035c0844aa1874203d447088a308b12a7e16285ef0bb92a761d089050d36280254dc35507c526660d489989533093c2bc4a9789ea13cc00c4a9580920812549c34900312a460d1828e951f0a2c14781c112d11b3e4a7888d0d9d2a3616a82889517095c1104a8984ce080a543c4970aed104620a841100312a160f58300950707ac2ae4a818bfa1a6253fc5fd0b71237e1d8803511be210642081fc94fb0e8c1ce4a7b89261c9a53cc3a30ae91aae31a86aa91a708fc4694a7786e60ffc1ca4927892a04844934a75920a1c42539c4d50f8d29c62d087c68d5b1ab4537c4190b7129b62dc841913d9220628288808d33104c2dc401186c2004434c4a6b87e20df2534c3b507fe0dcc3f84479824211e2533c3f9127d092612480f505d92996314862e816f03cc05b845894c704843604a6186aa0cca52fc37308120e5252ec3730ad1296e250848894b30dcc4e84a578ada1d62510c23f144129562648a538b660f724fcc29313f129461088760949f26e41f14a4d8bf61e02525c3bb0fe129262748486948f09143944a2d87f628b232cc3770ad103de22c8457019a03dc1af8658948b0a4c4c546378c6e03da521c0bd004e0132520c8090b7928fe27885bc947b13c42464a3b8082031a51cc29901ea0baa51bc3f906f90fb61fc83ec946b030c0464a338766237a518c46d091927c612e89f0945f0c2c2474a2d806e0e02515c3ad0af128a61f385b893cb15b44f24a2794062802512c46d0911288e2d287ce94430a4c50b4a1b878a286a4f5c56d13d519d633a8380836706c40d9815a943f0eb42bc86db10ee287a1bfc80514060dfa50fc80514060df250ec7bf0a2e1ef250dc4a10b1d286620785b8942f00d44c5889303f9285623881870995284e02e821094230a4c07782ea941f00dc0fe447989ca11e2506c30b07311abe272835f0a750ff622c845b066e004435783fc941716e4504c40f13d9281e1aa8990940b0eec1ca4a0387f60fdc30a4a01875e23824ffc1d505d127f608f81fa93f7141c2db49f983aa08f4174486f8ada21ba4fbc9050eb927d626d861493e70e9c3d749f18ada164a4f4c3bf13d127be2dc841d13db20242db49eb84c6278a4f4c2750b25279e2b585dc93cb098c2c846598c6219624f1c3c50b2527861fb837c93bf16ac3d149dd885a1cf24edc78f085a1e324ecc3e911ad275e4eb824b04821c6a4ebc721048a1ce24eac9d50472091439a49d58e3608c438e46eb85261baa4e9c5a50b461da24e8c9d1086610dc3cf49d18f7210b43d549cf830613324e6c351064903b607689cb86be18b24e4c311062a156a4e3c9c70e3a093c38049c7847608e437e49c58386071c08d49c3832225b426549c192da13224dfc02106aa134436b8192937b167c2cd87709377125c30d49b781ca01b226ec9b70fae13743e249b981c2029a4dbc4750f89135e26b87d109ba1efa4dac3590a660074228444f88e215a2225c44f003e112a4d9c59f0b321de24d8c0e500d126be183831e933b269c4ce49ad892a12643e049ab8ad2044c10149a993521c7411a86fc93530924119870089af135c27187bc934f0e9c1d5870a934b0e5c062839093470dd42b449a18b3a167c3b4499f833e132a4cec7b507521c524cdc73f074e1d2209ec1110279263624c85769197010c10246eb847a04840fd46e9855208cc17446e78942165236bc4c903461342365c0f504920bba09ec1a102791ab630088ca8d270afc1454689836e2632008c689002118c636586308cb71b5c32d46478dae191a314c6d70c51191637486448ccf1b9c33346818dd61ab2328c6eb0d0118d63498650802318d4008462f8c5e0042318c631002126661a5801890c711c443148d5848e235247ac37711e9265e2ff88c292e711b44b9459784ee165a4aec27712b924f612d893c916f0e9c45b41438342050a4cac5fb0b6d264e13289508d7715bc35d499186760cca4c7c3ab120926360cf81f29317) (ReplayFast.packedGroup 6 0x311e446859b08ea1ef2305c60b0e9131160958b9115360c1c143809d040600640b681aa972304ac4688b9107c2159c143820302ce046a5d8c4470b9a2ec4621c3dd06e60c3c1a0835a97630b14309844705aa007c197834f11a20ed453b8463176201243e5860b187e31063ed87890faa1f0c1208b18987f166c3e3460b8e6a1d1c3a287410fd62c622bfc329000230f41ef8287013a16f4305857f094212b42b48113182930f61b9830f094216f43054c3b8882036423149c180320cb44e04c3989962ebc4b64c3781ba00ac0374c35893a227a163c1e1058e0c0a619c40f08061a4c15f80a305fa0c0412d810698630dcc54d899107c519c61cc839100660e7c33881fc985f15742ab81b7033e127c0f74c2d803a007c29848b986de22e2615c135041527fe12589fe919b179446646cf924e135436749a5829e089a026c397134a0132556c443155930a616e8067044d309e15082ea984b06ec2ae41d1833607440ae42c985920b1c0114c238cb618ba22fc3b30932117c1244b8f84a62e3a186c019061a0e42610c1a503e1117e441857c8107022404180bb0212117c2ec4c1f85aa178260dc34b0bf6306c18080c3003230760d1828898370d2c0d389710031306613982fd05fe079c0618018982f24e42ed852500453056010801f003202a41978c1303ea14240d54c138aaa15340d5481b90360f7a608c373119e206e1ee809d10352b0612680f5158122be1e288ae981f0ba444981fa981b098c130800c9817104c59e4c09895a0eec1308594980f094c1014c05980a1c1411b8700980b093411d875098071c441268782980316a42d3876897ff2c440a6800297fb0eec253894097f70a4c44d876e825b04b42454bf98bf627ba124c1d504912fde095820297eb06340114bf3825e08225f8c20917d60e145f7c8810b792fb614780df01512fae025820897d317942dc4be78406245c1044b1f8bfa2c7a5f2c7430f261ca45ac870e833706740cd4be38152006406f8be1830a0a225efc287176d2f76290852300452f6e01e8b5c97b31eec24b872895fb0a3c14480df15f92f5e27584cc97ab102c20380188fff0dd43ff4bd38256000a5e8c24d075615f25e7c25515292f362db8bcb835208225e4c44900452f1e2b3834906960e625e2c5630aca26625e1c1a904152ef60228267040925be1fc88d69163202426547a981ce25ba3d0c2b30b8515ee2bd87e30b3a1eaa2bdc5990b461ea220cc5b907ce28242db84f1101213e405f80c5083a10645de88b105160a3c10482290322047409f843b04a60994135857a8c37124c47d457b854e1ebc27584f109a61fa42bd84770f821dfc3d0870d085a186a2bdc6c50dc21afc40a87e50af61d7c4178714977b2ef43b74bc1925a113a5dcc4c9177213325dfc5630ba613225dec5b91412277a5ddc51f138213342ed8bb988e22ede0e08192976b17ec505499986161fc4243848b134a26625d9c1a900312e5606e8b94976303040824baf813a0a3a5d6c0e701be0f7a5d5c2dd05b6008a5d4c5250bb12e9e1678b7c974b038c018416b82d600325d1c43d00452e8619e833291df08ac4774b9f8eda048438f4b9d81c60b7a5cdc3e507ba02fc0534b99802610a25cbc77309c61db25cac02b014d2b9e39c87350dfe1cdc51cc235055228e23cfc7930e861ebc573870e87db0fb43c783f30f3d2e4e0c5828886730d3c19c8370972323441f283dd017e0d1c2144b8f829e0882574c035047e2ba25c6c261052204540a94b8b82fa13425c4c2db17092e1e29485d8970b14ac2ed4b83839214c25c0c22b0742016c01a80f5105e192c0394b7f86460c941a0830e96fb0b340114b7b801605ea4ddc24b13752d2611a8b488c370ecc30d452f845e20ba296c0bd0031108e29680210a5d107e20f801508452de62df8a2293770ecc4dd4b77848a2a9230dc24d0c3527f611e89fc88f3125423c4a9987562a624dfc359137d1b3623886cc95c715ac5714b0582222c12577c02b15dd2dd601e803096e715bc2b44b71806608125b7c13304052db611581fa96d70904150894896d315bc16a82208dd324b42b4429985321ba25b3c04916cb09ac1034b6384ca080a4f4c56b0bde27a25b0c3a715c12d7e088813e8d0b1a141524b5d877a0e525adc04904112d6613583bd009225ea5abc51f0be62d5616285da96a717a42dc4617878e0c7a28ec6170a392d4608e88b4912327a4448804c91430e844504b4f823a080a315c4e70c552d3627585b49697055c0b84b0f839e2c3a45dc56f117520d61bb883496930acc417491b92360ba25a3c1d505dd2d1633c8474968712644814b41902a20ba59fc49309aa22d259ec5e70b712cee052828e8d2f0a6c0fe43638d2e0d8a59cc0a507c505d60ab8174966f0aec28d85c2966b10cc3524b3380920e52598c2bf165e02f41454b2f84a20812596c56d09522cae13085909653089456882228d9b064426746178c2e1b32593c4930ae92c96136826f00192c8e04e80c69643003419048e1874a238258fc5b90832222c2db4b1d8d8611ea58dc36f076a118258ccaed10012c5e021804b01512a6e1b98a9b119d228e1d080371626228c1c04b15805a26c2107c22b041d2be61af83f715f12c4e07983fb08b12c462b28221044a038c0344b0f83a618b2513c03501ea080403a8a270c4e))) (q (ReplayFast.packedGroup 6 0x32665cf8736992f1d8c118874c992b0e54649c043000532464c883dc991f00ac0344c8d84d608122aac5550956322e0a081aa991315b42b44c87906a000a642c8d102c6320e40f884907c51fe63fc875f04561e1a3fcc7eb0ff13206223881f07b931fe2de8c6c98f731ec63ec5a50b421dc263dc7790b521f5a63cc11d02e12bde0138af698eb2a643ef496f803a008422841978f3624443db416382c6065c63b802318ea25ba527c77f05421d024b7ca4f032e16f40b18c7712dd293e0b1819718ee293c0114c7781ce037c4674c5d83aa1dfa26bc4d718ba1f0a527ca4f18eb11c46384a4f803a065c1b9800118622bdc170419782c6065c527846f0906213463a80230146039c1f089910322132c24e853298eb0714639c18b0235312e16c8022949f065c0b188d11896293a62ec7d509aa1f6a625c0e700460b5c62e4c3b980a15da527c6cd0b7a0f84051896f80460b5c4cd41978002065c2b3847f061e234400a8a4f07b9065e0b18313062a12446258483094a128424e8197132231c40118c3b01ce31c401180df07be1f9463985bd12dd27564ea857c92df25bc4d9c9b30b4a1dda639cc7100462eac16781550236131455a85bd0c2531c60e481c10995312e0b1830f11a2311400a80230392132463885bd189531c600080a707c2173c2da8c6c832f065c622c0e701be0f820cbc023112e070408d416382c6065c18a801f06e6000454d839515ef02f405342f994461dba172c12b02350b8618a8394842b15a408d856f02a9065e0b18021003e1244172846f0906065c197834f06aa296c18a821505c216f4622846105f2118a10ac21515ee31b64de87cc988f1ca43b7878113f21d0a5c8c0330f261f2c1d188d8842b16f410a49f18f5e1dbc3c08743148a1c3a421c7730f0a1d1c3d98a210e2508563e687e517221e4a0cbc2e5090611bc52d816305ca065c2378491042a10f41ac84c9188d086e1288202842b007c000849107c2029c05d83150626118c2de87e518dd065e172848308de058c010801f00020a9c2488447043a029c00980bd017616f452d8209062a0c6418984a5093a118c1ad8529032e046c0aa821b042a0b2c04588430fbe1f6c3db87310f121c5c4eb845e90871f9454c8c710f3f1b6c43b879e85cb058c010801f00020c3c4688015002e0c54053821d05ca0b8442183e106b22ee44f885fb189726cc6254c4f989e1e42421c163003e2344000830f002a029c10e801709220f8421e83591772311a10ec44707c1058e010816318da2a6c1b98287108611bc241849f0439210e0b184a7108530563dd891788f623743a281210e55210e6368c1506aa058c48b843d108531464ea857690871b3424888429887099c54a4c1582c631b454d85bd122e02741438373000212441ee8329065e0d3c00c83150956210c2308607182a047409787cb13ae310c2bb48438b7a137663487e10fc631442ba884309b9310e36d888d08f61eea48bca9b013a0dcc00f844718860ca41a78315063212ac48b85f108c1245e16a8019058a04241ca8917126a290c097820298db058c24e8c6c98e3275c2be4c6f98d225be3f087e30f3a25bc3dc4c6d82c623443668c4318b531ae37286210b421ebc3c1874513161c42634c5990f99310e22385251885319e3e587290f7615fe090895a82c716f40b1857f06aa1b344cd4bf784da2fda632c26d040515fe2bf83730b7a058c1ee832f1337266c3e64c6388661eba62fc7dd08661eca2bfc57f0942317a630ca710f9d317e0b188d118bb1b3462dc99b0b7a312a62cc6c318af11d43dd421d8236055410e8568933716642cd87d68aff266c1858163092215fc1aa843d0d9a311e2de8c448aff058c24885bd062a0c4c5d8832f0afe31163e687e5153215d436d88770b321ee4533879c97631b34211835a9337058c6238a9b17620f641a78315133615fe230846305f215fa4cdc163188e2a6c1438bb107b20ca404e8019065e16f424884af188a04a40d581e70f96266c620874a9763311c54d85bd013a0a1c1b981630d9a0f7421e83070032312c24884af025206ac0b681e704061f2c4cdcbb10aea15dc4cd8c5584821e025d8c6db111a2ec23f3c7e70f8131463dc83a70fc1311e0b188d10d9a314421e85bd18961f94623849117232e44629c3f90f5d31460b188d10d9a108c6214c4f87f21eb2626c203041209ac0274c4b8fc616843ea4c478f3a16843ca4bb18b3213725c8c8d71533166c3e941638b7a058c25084470b7a058c2b582c500022a6454d8373050e02741ee856906520d5c08985d9095a305254cc5bd11a21b34441cc3f0f991c6e38d870707521e3a38dc3a1074a1c2a0b1c1630616058c241846f088e0b54010871b094a055408d828707c20f7c1ab8ab48e37120c2378447058a0b5401082a70922184c18a8313094a0c24231815501d6046c0c28019018203fc104871b0f9a1f2c4eb85770dc61b943278621184e1dec3828751076200d4491471b8e6a1ce437f87490e8e1c6c11c81d505da220c54c4163888e0b1416a801f054e12445d884af06320c4c0b1831508c22e446234163888e2a6c1b98307050e02741ee801906ae04a42ec81ab0ac6058c08d4c4780020c3c46880150d9a0424028806f010a1f943058c49188e31043ef4c4789ae311a624c67b0db615d43af852f0e29) (q (ReplayFast.packedGroup 6 0x4bc2c2869089bb23ac3ca42178312133a0b4cba70616058c5d383ff13aa102426e84ab0c122f541c7831508f6124418c821705860afc0f3899b031206ac0b4828f060a30dc0448afe842f10241ff8bd508160dcc10b899b177e11c449282e301c6028c4f84925854e266c00e81c9139e000c08483d500620154036897b0452332c36d86d9111a2054492859914a124963e287dd124a1f8a10bc40907fe102c1f382a705a60424666821715821f2c3d785990f122cd438b4ac1933a1ee43f0878b0fc61d34560871889bb2e9c18584dc8c1b0b8c2aac0e7196513762578ba70616058c5d3840917aa0e3c23d849109ba0b0416182bf03d633243e6860d03121554645460d8f96305462844dd82c60c4c4ea8ba717aa10241c783ff06e611ec248860d184a13742b882e301c6028c0738cb30ad211c44f844dd85a613740c4802317ba0cbc2664ccd97aa332610481a1188304bc66449d5974e0c2c4ea4a998e961d84297871693ab058c5d383ff08f60b1420582d902120b5416b8bd508120e3c18a849106320c4c62081a113aa2a640d081351999275625589d5199b0814147827f186e2c22620c2d505b20b1416b84910412275454ccc4112fb008c223852912f9275624884ab0f9a09ec046899d1532062428f89d50999310630587f918ea203626b8c410aee166c36d880d0f792a6654c8575182b1b6c4468c14974f058c2488ba6995306140014bbf98e2062426584cf065e14ca5d3c3e70f9626a632487928b9b0a1c1f2447b88f612840b185cd07fe26a22e6c1630b9a0f9c2488cd90c9232a24fcc3cd09920d6429949a98b9a11ec0b1830b09220f9c66f45cd99ae11ec23f8163135212842e649a9879a175c26445cd99ae11ec241847f02c60d1c1f384910b9a10141ff840300320c5418c8313094a26a41bb83d1099e061c00149a998e226a45b989f901c60364167827b01161f345d38cd107462eae2cf8766974f090c2cf8cdc93f331c416f8569177e0cbc5d349a996e626a416f82f3040526a606c85690b9211a22e6c47b0616335c23d847f18e2120c0b1834707ce124418a8319094a12742e689f907a213242948bab174e26a24fccc71068e0f9c5b989a9059e334c21480bf07ca2756197802293530a9c13d82df173a036404589a90fca333434789d50ece1c8c3cb877b13f21cea4eac9a9199a1a3c421882913aa1dd466d872e8b9b33ac2b483d119c2132421485cd10d933ae2e48ce1141210a2674ca230ef1339e3dc879d0e9a1e2c550871899cb101400c4ce38f3624fc3db429b8b361d12121c7750e920a6c1214cb5996a0822121c7990e5e1c543a48035048619d2670c0c50411335e23d830b19ad081e129820699af11ec241847f02c6124466b4cdf8fca32a45118cdd91ae1d9a66dc78713f21d22179c2f305ea11a266cc76716f21e72667cccf0f99335e52d83e718da100c3f287cb11ae1e4a669c5e91189117e126845e996b013c12a8202990b1e6c32487de93af0eac1d18706930f07040dd81aa88f732140b1847b079a32d417c80e7104511ee0b188c7081211ec4d94555830e008c238898688f7058c64288c7071e0c4c18c831508f6275c16782cd0aa9275e1b989d719a615ac66c81c919ad268e4d1800299b315ac5ea840b07fe0dcc50a85d90b12336407180df13e1336608482df011a32d4001806d07aa00c2669cbd508120ffc1b9861319a607242e98cd785be037c1f284c113463356227800295830a845604cd3942a17642b18bbf18e20f545ce89f18062000a4ebc2dd05b6155631c897d004511ee0b18c8506260c6418a83470a3e0c3c1ff838f08122f544be8a1508f617cc541447b8a3e218425582a709222eac23d82df173a0364042827f0006232c2aa89a993ae26a43c34555999a1a3c4f8447b8a3e12440e081bb18e2157423880030aaa232c114847b0f99333e2cf876e88f7082408e8ccf08f61b14370857719a3167c3ba4ccf8b3e1db2666c885199715dc3e54c2583923092663c8cb000532160b18c85197f10246364cb3803e037c4c883e4993f04d40d54c85918e058a63bc79111ae1f0262ccc590dd926fe05f80df014d058e64f8c7708fe31c44df8163198e039c6594c77990a31dc4df8cc7199632c465f4ccb937e058c0e08cc99676000a663c163190e26fa642cc85137d330e2538532977313242668567050e0f8a4dfcc9f177211fc63881631986039c4df8022998b039c0114cc3993e2ee423f8c7102c633066248cb9800626261bb89890045312606f800306ee0f7a5dccc4902c6327c5dc8c7706e6008c65c8a9a997f058c0014cbd900e008a65dc37307be32e657b82e09893058c64f8bb918ee0dcc65a832d00060c541ca8af7119e31242de89b393661de42cf87e2994b1d5c11d870c9893010c1b98bdb03760704153849105b6173c21f85b5194a04740a084ad133a32e43e0874908f622346244cb992b61db42cf87c2977323446228cb50046207c1ee8359061e005c5dc4cb58392273c5dc4c9f82c631fc65a8c9f196f32cc6434cb5804226446414cb3800632c6011835516730ddc59c4caf8eea167c3ef4cad96f21dba655c47f0ad12ade17a8ab699531dd45bc87e0994f275c2bb4ca58082328e0d580189943263c3814c9f803e26446224217810a085c0464c9d80420b7a64dc81f0ad1) (ReplayFast.packedGroup 6 0x1c6c3e6861f0b361f524e2c4a103e5215e2b3828b12c20f5c5d88c72901b17744ba8447138a14c20f9c5bd06e630f4468837701f234940b180f903e6266c1bb856515aa000c1eb8857104907ce1b98c3d06320c54468831306ee237407c8163092212bc0f98d25133507ce1b988d106ee34942b28373061e005c00a8243103e0dcc2b28d2118de008422385dd18ea135c0f987e512ca313a0f9c4630bea04140f9896102e208a412f880d0c1534860a18288987b0c5461e4c778f020acc3ac4c6f8ace31da61ec3730b7a03e40b184910612127461e837700061f946378d2107ae0a2a690c5651a4e18f261ec3770006127418480f902c634ac61e843d08820f5c42b8022987b0c4c07c816308c6118461e81011a4134ae2b2843f0bc2349e69383e1013a34825a3c7d10f062d1c3954d2799a20f6c68fc1910521237607c816311ba347c1c78bd512af255c1044d1f862a347a690cbe10031347e46e80f902c60dcc1ca804300960c1c00c8ca90511237607c816311ba231c14580a51a3d31de011814b18e5237607c81631a422ce4693830f002a2374001828902222aaa121c0a30892090a5c9cb930045313e3f287c3189e31da46ec0f902c634842de8b391a4e349424887bb0f961e4c53c86db111a2372694c03311b131ce63980229383147c4e04d2781f2058c6908b391a3d349636680029a47132468585329a3f120c18482090512347c1454d21867623442418289051608240528d1f995214b268ec37318b20e5268dcd13165103e607c82f89a330dcc62c8c31132224f600f8af6923b342c49e891c81f3333c07c85e30b6d1bae3dd87290f021bac3a14d1184ae081267cc44f192533763c08cab85521d62651c59f0f99317625080f898a70df43c94bab8f262cd662987cc95570824101826f009d26a62b585ed155503e607c8b3509221f2c20483e713512cd607c8b3517560c2c24887e5195e0f9c66e859f18b92eae07c84910f960ffc5d54c5d8c921e6a617c2390eb12eae1f387cd172b19245d540f98b7a03e251bc3b916651f563ea87b1146e1e5256ecb790ee52b6e0158002956330bc26549d78b4a16643bb49d5808e0e5249ec32f15b907760ee81aa92430cbc56d490988661daa46dc74d04821e2a07cc9b30b7a03e23fdc3df07c6111c4c844c5920a1c3a121c5e119a20f820cbc78f0e7e236c38540f9966a120c0b18197003a11243fd8909124215941b983770bba178400182430bea0c5418984a50612118c0fa84c501f2328a1d2c9d70f320e9438a479f8f022d1c3944243803a2cd4241847f09221f9430984a50612131408d8155043624f43cf82430fbd1316262818707c2255604b80188f3f15d436d8877043624f43cf8cf89243058c0cb8449166a1fec484801d090611fc55883df067602841fc8003098a242e25282149213112400e801f13220f742b28c5c8ff7112400f816315aa159455883df0676264428f83f8832f2cd418581968ba3008c04d8cef0031065e59a848308fe058c0cb843f0ff615941bb85e10ba224241f083570045242605380bb062a0c4c23147fb832e10fc59a848308fe0f7c57b831506320c4c25289d508c617d405d8105172a02242b4856f041209ea0cbc163032e15943fd8ad9004614ac665881e8ff71f942488c750aea1b6c43b87cd0f2628dc3d745d1938a207a0cbcb3508fe058c24887e518da201c1848cab0ade2484688842b0b8e17441ec8ccb0996000c0118cef036e00643fd8b010062015448587df1212065a485c05508561f944aa87b50f32242c51b4955885601544aa4d1188fe201c18483df1a221714683cccb1a0e345e04d8002995732ac59a47fb8fca1f343e587fb0db621dc5d58a371a2b167c3b54d11900e058c2ef8c238a56008a490c92107b91e7e3cf8574824b308c0924ca19a221d4a62ec5310bc1263e62e8726908321042bb492f931e1f843cc875f0f0e24bc38a498f931e1b6461d498f915632842d28763131e1c62650cca10e9d344e01280029a230aa43bd4b35966a333a687c27f040934362d0875a9a1713240e184ce9a1316943b64d078032341667780229a072f54680c3cd004633fe29589ce99fb1d5c3a0823103f933ee665800299f31e6c3a588db0e2d33de132820499eb04a408d4cf3961202241388108972f16c42cf8b9699e3167c3b94cef8a56060c2654ced8142000a647c023029f053c110822704be323a675c5e119a20f7266fc1350405336e0f082fc99af1fe43054cd186ae26425d1c441174533365828208999711c45fa84ca998711c40c384ce87f3025c05083f8996703740508227022a000a645cba700310fe61fc801898b30f7457383e287f3285400142438f6a1e641fc8242984b2bdc1044c15872a2e9e0208002962b1594113822104aa2c5259ac9250b792b9e0708af68fd71fac3fc873491bb1f3446e87c693ab0c541898460924b1024463460983ca157228bc2a90efd11ee573873e82d31f2428b87c682c705a40b1847f0906296a0b1c60902c60d1c0b484a708f60c3c1b98bd5062606244928bbf08e22754560c3d5051d294616982d10045275626681c919860d64452c8a50005249616b82d912f918260b484a102c60d1c0b484a708f60f9c248830f06e60e3c2048bd509ae18244cd82c50f9a316414d859b15ea1e0a304c209040a)))) (q (q (ReplayFast.packedGroup 6 0x2d3c30885b8969f1b14691849f0a8e12bc52085bd169e32b25d1c04714ed2d3e26980ff002a0f0c0058491013a33c421e8441169e08a45a8c80f0aed2d3e49a802305a23502549c78104821d0a362c5471a46100c3088a0883b713e434481db1162133c1ab8532874b1f2c691849f0a8e12bc24883a504ca24bc54986c50b7a253410184d3023a04d445a801906921a52549cd23074a24bc24f8547095e099424886c50b7a134c40484f905c21f945a788b48dbf027436f8bae8d8b0994362492f8c0223e21d2cd230a8e0e943088a0b14e11b1666f881c874b348c24f8547095e12441d283b5146e29dc542804b00a20c1c6b3850d026a243c60386c50dc230ea1d2cd230806127c2a384af09222a4c1d2892f0b7a134c4a688b5023a32b46268001014a2a3a497c49f0922151c2578d2315260e942018d670b7a134c5d18b510922301c497842b02cf16f4101820902ce00fc05e800307c211c425f811a9747100c00a85bd002602746a08baf19e207045d14a9384d60f0c0058d65080616f41018135152604d400c8369063d359e2018a409acb0f0c135804501fe25ea5e1cbc317a92ffe1bb8bfe9ac71c0c2cf87168a8f151c3e74d61877a2cca6afc13f022604446a34d5d92da35326adc1c1051524061ee890107c135660c082889aaf25b429189ce9aab0b041804d5386e60e426a8c189051d34ee149824105d10db61b68d3a993f13bc64f4d4d88e22a2c6a64d4f8006353601185231995352e094818703551b3619686cc9a93031400c4ba590562e940114d47975e0cb42674baf975e00622a3c4ab0a8d327e0f48189193d151e2a387ca9a8b254c001421f82a6087a608cbd51821151e538854718d22f5e2048b4d89d616f2170cbd506e631cc02582e08ff7001c0ae434d89da0cb41b58307080e0d322a3ca71093e12443c98c69169a1ebc1d685a50ede1fec27585bd083220742a3818915822f5a6a1c32d06d60d321e9c96d07a535061458289013a34f269dc4ed00a234ea080c36f0c0e04042778a82820300640808c4e96630afc5988d3f851234f60c480189a7713b41968401069934e640e881a969b100c2fe8b4c9a6f0cb41a64a8586e60ed4542490f8922243c0284d3583422d7a45cc103117134ce20485bc9a63035405d810496370ffc58d424b8496093437e449f893e1f3a697c0431575127e24f82f89a5b04ec6624d2b8272301a24fcd23093e13c45384d27877a1ff2031c06300051a561cf87e50ffa26721b0c69506c11ff61b987fc98e70dcc0258c72946f0dcc1ff8a36890312040284d2398d21f3a690c85f051d33c61f08ce5897e0a3a658cbd5119d316e65888349753111c5d4494785160f3c56a449f80a2251c630846d091a2e64462849f18b6331640e8a3e98b711b45df8c5b147d127e236849f0a8e04f42654c85903a16f25ccc5bd02762072518c7a90045251e4cd846d093a28c4490894718e233124a3c921128d28c64cd846d093a28c41bb8d25065e0f6c40f81911a3e132c63885329463014424e899b146211b45cc8d2500060cb419781910262132c40d80190a6631c45864b99814a20ac41a83e5177e31c4196832f00322e640114c838d9a064408d832f0996071c2994c7397aa0e62637c0a508fd319e415885298bb04f41444c4f972a119a5d8c0510919119e233831b08c92e6607180c500612a9e2918aa6972b10046724a8b865e14842644a8587fe0e4252dc001014a010c23f813b041120ae052828a8907005c5cc447f85160a3c0e0819487a72a0c00c416390a6123407cc13300050146028834701f20c3c0b18c5c86272a1400c41dd972a32120b1c48308fe296c0288163189e20744b5816300a20c4c14583d503b90c4e1e9828a83bb0774627831300a2207423f8bb1068e058c415828906b606045454c4f88fe03e4028834702c612446278c6718e610a2633c40518b60062627c3e7190a166c63341dd890611fc52d849d090611fc5d88051068e058c637881d081e100c462861103ba0c4c62d8423189e2a2e47a8a8a98df01441a3816318de0064639c09d0515313e627835a98df058c028847f18b6266a545c02301462a2c0014c678fa619243ca4c5b989e085a425c849051503e60288bd502c6212c07c4c4f87aa0a2a61eccf10fb52f8639187950f221dec367873a976301440b180f917270f3c1454a8b830a0a424e2c56d151507760ee801891232c0444848ed8502088a28bc5170ed91fde39d81210e4507760c081dc84731fdc11b82390e411f562b585eb12710c563ea8c8680a3058c07c831500a22714641816301f223b402849c58d9a0f6468f46d387b21b4a4a3cd2311db0f6414548dd889202945098cb080a30c5402880f902c625ac40d485783de1572406c1210e511fee6338742862b0c5462d46098a4e17cc304431581f201443fd80a3062a058c3ea844717251f565f0833b87ba0f7c19d809d00310c5607c8c87140e320a0f9c7d30f7a1d14395875b0242251a028c0f906e6271446880510d9a207a0a2c9270e3901461b981f3138a129c0288377000623741878017095a0514468831301f2058c42b824381460a2a028c1f306e6271425684a706320c541878017002a159407c88dd02c6090c47689a9028a0dcc1bb80510aca159c24884d7000620342c485ef0f76042423a808d0d8e) (q (ReplayFast.packedGroup 6 0x1dbc65e87e50ade178416e82db054e17641f3881d0b661ac40cc80230ade1b6c328832f00060f94266802b004e023c0be828515aa0a5c3bd873911aa1c14005825f01050a5e37286210db621dc14982970e7e1cec4f083810c5e1854323803901ea1a9412682ed086a073c4024ad58f0a0a4c3a3410186e610241ef810107ba025c1968ab590120fe2545c25500d12a0e1f28cc319d926162948984938312dc04b83e0934f0cbc36b482d865a20b24cfc1e705f5260629382cd0bbd212e16c884a92fb11b454540d581aa008a020c49d0081251e19e83e492630f7c5d083e4923f233c55d80df15ed23ce41282d71a8a2e4c46e487d89d623ca020c0410f95215e16780228d9b0b542b78c168083010407b86c597d2207428188f283e71e0c15081f28083010444146718ade307a304c77f0f5a1d5c1e9870c8bab1e243db876107a61c5a2aec6eb0edd153616d85da8a8f0b7401144ed8f061ec4388875b07a703d4491439389222602170c293048219c2020c0f700821534170896d013a284c28f8825156a33941f2431b85ae3512170c04109d6333a0eec56f1711040665d81408083010427680f70a3e01042f9887d05c20dcc0288101100e008c304831b072105061b983df15ee0e62080c0f70be6151c28f887d08162f541e983671a0221f45be85de8083175407b810105c21b140ee86cd089210fc22380510956008c6a6814106e6000c1c9804110ad0e4e28f855d130e176a0eec0f70d8a151c28f82e106e604045eb85d90bbe158c2b78c7109960b7c5ce81dd07f20ffc5ea8a1500062dd44d384ab1261010604d80410726031c1de810a8d9b11242238d028d8b03dc2f281010baa12ac2f887cd0d9a0e9c68a45d585c20dcc07b86c517aa206c46e88070892353a170c4ab05c1151e00a801710ad131e2b380a5098e2cea170c10101ee124417084ed0a3e17cc43e8547177217cc42b851f10fa35342b185650ade132c6288bb70326345c36c85df03ca000c455842b087e2c0401887e5123d151e28f85f310fa2a0c1b385470ac63412276c0f70a3e0b145ab856309920cb46a042e1820203dc17085d509da333a498c7cd0d9b167c64c873716d61d92358c471126213222eac5e5103a16ea276c10105c203dc28f84ed16a202742ea897d0d62111c4a380f712fa1ac422484470b9e1b34148497d9a9a0b6468f46cd831e008a2eac5630aca2a2c55385d489db03dc28f84ed0d9a2ea44a3c84d0bb51b3607b84ed0a3e25f400a832d0d9a2704266856706da251a4bec0f709da006404e897d15aa1ac416c8d4c92fb173c6a046b181ee2b54426832f107d13b628f856315161324426833d1a810b8607b88f301ee0b8428f8a150282120c276855d175217642ed8449130e008a2aec51f002e158c54584cb19de0774358802289db03dc17084830a3e28540a080171826060c276882519822b52276c51f0ac615942e38a8b07be0fe401142e18a3e10fc2f8836f0bb215742b1899e82030404276896d09de0b82276c4ab09d9154e0098c7289db014408080f70a3e0d345428d270aa6004c27685f310fa07ac541810706ce2df4180455385c20062276c0f70202014428f8a1509da24e42a985d9175225f249ccd2f0005154e2a980f70a3e2854028893915b22b544bec4491a0124e669380f715a2000c465827f18520b6c4be44ed8ac615bc26581a117cd040607b810109da2d7c5ca8939199d2ee62ed8ba916f92e561628d4096bf12ac07b893902022d7c667430f861e0c7a5afc4ed09de25b404e8baf11362d7c1018209008a09fa42bc9c110ae006243ec2cf0d6311242ef454796fa176a080c7930a8e04022eac02308920f7a0eec5650baa15bc35883de8203124407b810112722cd40ee45478a8e03dc43e8015002602746a08baf14260b640c88cb696a3014428f89c10032158c1968d371772154c2ed487d8a8e01446a180190d8b03dc28f8a150749151e08080f71272147c2a384830be62d445ca80c310fa1b1426584c9079a177c5db82cf1a992e5624189c110ae10a25a8c2c51726177a49cc5e51415215e2b1832d1775151e2a38cce8d8b11c409f8ce08a8f03dc08084ab0906357c2a38ce10906147c4e084290ac60dac49c88568a8f12ac08084831abe03dc28f8ce1138210a42b1856708e20cb4266818f06da2b645e48ad486db173c5ef83e4820303dc28f843f0be20db455a86c50202151a362c96d09de101462780bb07bd151e2f8851f087e17642b78563156a177c63884cb0d62151c1ef46b187f20a1c16f4547972a067c1b7855c81ef03dc3e7449f808e2d3a1d2c2c7000503de24f87bb01ee1f2a123ca19101103de2a383a501ee134c3a1870f048e12445a8454781ee0e9469184910e8616f438783e7081223543c9446786720dc41a984c8858f062459d40f78f96127c2a384af1a461b1453882c70f5e1f2413882e700e21244233839f077a15d43c98c630db61b64371887711561ae41ce80f700aa16f440480fd1a52258a233c2c70f5e09c4005849118c627cc2ba86db0db21b8c44688ab0d72243c1ce8055011603ac35840f787ce102440e8793033210cc4508aaf08b202bc07b42c784e2002c201860102060f0c233843d088224d4163802296bb0ef41c84171829a05c2362ca710d8a1f2a5a7c37316b91b163628d230a8e) (ReplayFast.packedGroup 6 0x8f455245d181421742558c4e9156102ae00080aa87270e4c14b4ad798362652513c9430b711ab630086ac847f08fc51346df8dbe006256ac0a517492ad61de8cf28ba326142e841978e36065a558c46d156102ae5f180aa829f00740a74aaf81be32ca451c3fb114529161d08af887270e4c4624a25871e3462510c0e7189128661d78ae8942f0ee45d1449f8816127a504c0131aad237646e883493ef0dd45ed49c386ea2dd24e0c471138526062f9898087b711bc1ed49bf8812354a3fcc1f70ff125f62b68c0892b309c45bd48d1806e0fec55748c389e22892353c43501de1162262c4e912f9119e3ac86f50d4e13120edc46d09e234b4244418384ee0f142ca8563030613c424481371989060e13b83c50b2a15b42b1800b0b2e2ed4461840d081e20742d981db1a96119c0c1832711a2133a39dc56d0e75018e0318b2891870f142ca856507ba0ce446148a180b622824a8c71b0e26317c4fb4925898a1d62480c5bd11a70cfc28646678cce0be239dc26312b11aa62fb85b68cd717dc4624667999e178c333866b199e178c4f388110cce15ac0158591181a234c5c18353064223144088357118e1aa2333cccf0bc620444f381c90cce2ed439d48f98f9216343b748f1948a221c2974667999e00ac2b585e311a616444f388110cce2e0c462827304ea0d4c00685b9124a0c82469c655199d1a365b7813902f605dc0f081568ceb09b44a842ad8b321f3a155c293074203d401a823f1442234c33a82ad0556223c34682ef100a074c50148d59a162c1426748cf910e02be11a80ae9187234418e4893840a210e01380bd009d18c613b85948b0f20f4102442992da10a41a18560820f0314102402b8056333c0838373129610242c38395119e0e4405e805110123462083c02b020e0be4667822d8bc62312083c02b199e0be42f188f9005612b4667802b05f220442f189e7039218c4083822d0cce1cee16f80df1412178c40885b5096e0f822c6cc4711261baa116c2f9199e00ac2f189e70c62204439d81070cd62e0c1ab86a90ad6103442189bf045a1d0c5fd8780845b333c01582f9102214542f1873b0c62041c4f5866b13ce0a9c2c68be10e521d0c3d787810e1e08b450b48bb8e8213543a24843805e1faa2c6c8430f2d041e31882f9199e00ac2f189e7102215ac4ca8a1914160b3c5c1835706a61aa440e81a7020e163413a800d118e0c7a083c593060a0f1408347eb86ee0b941f2473b999e00ac17c85e30caa282c40889e717060d5c35486d70cda23c433346a98bc6279c2da894d0d511b5e40e81a90b6d1ac62fc88f88d533114480466d932a17ec134866c8d1306a4101466d8b72080c0d4881c8cab17dc461422d845a08f43ac86550f0119ae2b589e70bb22e2416e86388307050c0c18689169519a61a585128ccf15ac4f385d902ce2e0a32dc37307fe0edc1c846558bde22ea087c56d0ca2095c457810e8ca315b4323410f86ee080c588810f0005191e12b844f1a363442318c4a70055185e1d186a8805700ac3e545c599da0f7a1edc507026212321c9c81d0b6604ec24642e586ae0cca14bc55317dd0a163d880f50e21076601d8002828310240a041cd81760422015c02b02fd06be3c182370eb505fe3b785a90f8d05f63b587650e9e0f4c381416f929a16f20b3c01f1939049e2b7810185b6178207bc2dd0bc100ae6678041005612bc07b8cd308da13c4240848d023a34b42488ca70ede1e0436d888f052d00ae2528ccf01ee00ac049c403167900ae07b8ccf005614a429580930192008c2de89c1101103261bb881d07a213e46618002812700ac667809307ba12dc2de409381ee00ac2958529199e207427c8a0b0b8a024c01140af855220ba049c56909822a0a015cccf01ee00ac047c5e9141500ae07b8ccf02020104248802b0aca0ddc2f08093011e16f440480030256059a047c7e5015e1fac04982a70ede16f40478808815f024c15385bd09a6202427c8ad70aea1b6c44683770ede023c1148bff001631543a0800308ee053463c408f8f0215d436d86e50c4219443a1856705260bac42080eb0066031c04783db17160a12049c567103a0f4436b402b999e00ac0808392805703dc6678101008205640158093015e0f7c40383dd0b7a202425d84bf012e026c001802302960b92057ca0b01ee207420685b3026a014450a80af003e0dc40018209040600ec0b78616815f04d405785e10ac633bc4d38022815f261c16f40938dca188436d8651111e223407b8ccf020212443b787eb015e158c5058a55065e0cb404983df0192025c55a40c9811e12c4064873900461cd40d682a9024d032604784b119ba1e041498d3b024e06bc14240938fca1fac1e483e7103a16cc677802301921e0404988d7194102be3f286db111e1fac1e484b10ede1b943108651111a17642f082a702fe0b7c0648bad103a16cc3c080938db6223c14b811d0e861b9431081990db6194443b8d3b052607341758841035602bc0be828501261954318879313c21eba0bfc2a7035a191c1ef808f0f02049e14b8743033634ec14982eb10820a14057817f0cd619a433386330cb619b409381d909ca11d2323c81d0b66261c08e8781052f239c3a1402b81ee333c0808041092215bc2f082db05ba00ac2278cb9103a020e09a8c06805715bc2f082dd05b6))) (q (ReplayFast.packedGroup 6 0xc20aac523031e30e2087c1810ae6071c087856b02aa2e1211fc023109a16c20aac5e31415043e2b981c701a205542b1856708e207143078003014a195c08784c7051625bc3d482e2845b34d459d41c5874a20742de84f70dbd05560c08573038e03441168191047e183c244811b18ca043c0aa81c5051112262b981c701a20604116823f0c1e0644095812f021e357c5d78669067e218c4da83e101462b0c4a9423f832200041448bf7051e02744048aab177e357a116c573038e0344211822d047e080c104826f10860a3c1458189031e0b8c00f8003144214cc01f882d003108fe2b981c7047e15cc0e3826d026a000c1bb80a509120db449087a908a11226289866910a90db6052837710360f941968d49040908b6505822d0406160c64d422d845a08fe09f81a9177e25aa116c135103a16f427b881f0dbd06062b981c701a208b42b5818109361f542f58ba9047e0db423784839096008a1b6c4fd098a138c00c83330266008c670809d08920f8211fc5eb0936250411f851f06222ac20c0c22d0ae6071c1b6848908de15cc0e380d10302214c637801709062ce45308834891315cc0e380d1045a0db40c0856b0ad20ddc64d81330942122424583491556004c287436d8ad60db227ec01302762192271c019013a11fa262c4fd0a15108e2b68c9a845b31842b981c701a211b4116849b098a08fc2748aa7091204cc09d83090032000c1bb803f15a908b60688573038e19d40c0822d0846138c2b287590a6e3504153853f0a8208a43d7860d0ef61e5c391870704922d04345460d87422cd43c087cf0e1e10cc31145418406081409d8baf003200fc42f453f84de146a29bc46d09e60cb4685891d13f20f940528d248a37080c102813b008a0062271c81f1151108e23681330322320c27a824789e62eba116c46d04ae15b432c8b6f00050606462822d048e108c27185b3081e20745cc8aab04060ddc0528b3b0b120a2c0c0860d091d138e2de88810a0a141c04e8baf05162a3c0c582e301ce007c49b4423848e095c5b782031732220404e8a8e848f11b40ed40d18ae6071c06887930e86091c11687cd0ad630fc1b6c46d06360ad416c8023088e14a44d3832f0bb21344431881f06d90ad618d8ad90b62008a123c7810ae6071c3e7824718d21454335816908da13c426581891909091e3e787af18d21f3c33587c9048e295c15a842308da13c445486591a4a0f461e885bc848f10cc4518247056608ac37a86f70df21bec34f86730cfa1a8435c862105622914564862d039e115449f42b594ae0ad4538445587ce0bb422a853f0b790ad623684f11152132c0c8881e84c3134c1f385bc848f10cc3d0423f893619b211ecba90046080622482d90bb903463a187bb01a21e020c1c3fb01e303c422c40d18f262dd411f84e3048e1ebc0c18729092a0754090823d0f9e10cc45183a104c21a3c35b8a45056a146c29b84770d7e1b1c36488ab0c3e193c332867702ba1504003803501a208041bf45418e5208f4312862700361854077829d0f3d14de27385370c5a03bc22d42b58dea1b4424a81d508660adc2e1854112060ad427389ca84c312540908b1c83071ebc3e784330ae6071c2d087c703061c3c55086ab00b60f9c02a875914ae09843678223038a053400182d318b51aae1d08a190d560e72367c56d11fd091e5ba87c8830712b44ae8182847f1eec3a184e30bc616dc12384d316ea08fc3c0464d8dba196211fc7af0f26178c2b583a1047e1a3c35b86d10f921f1c3268729047a075436784951266246c28c835f053a0a7c2dc862d07ce1a9a326c5e31656165c3ac870f17022cf4153842b13cd08fe1d085e30d861a7c32686730f921f1c4938729047e2e362cb870e89c71d0c69184e30f992e2e16c85b089c715ac5ba8573038e138c5c2859b0f792e165c28a67909a16c4509c02306370c6c0528a128b63028c68f884a89c72dd43c987af0f022eac3e482a109c6299c2d84b89878a18c62568630970b111c56c832f0a52218c40f8c8107ca120c334828709992dd632a8b7496fb0cbc290886300052dee2b68223171a089a5bac7cd055a15cc0e38ae98ad61f542f58ba9179217ac3ea8c4b13cd071e0e387ca83732dbc0dc41db89e234b45d881da949320741ef41b982f605dc0dc81568c9703d411a80af0c96248a4e2c3cd103a16cc67f466d88da29220e3cae9038e1dbc3a1866d1945071e574876f14461e4c3d787430f021dbc333842b0ad6111c224802316ea0b6c4e281c70bb6178c65145878d3e161a5bac56b07421d0c3ac867f0b3e1c3c3e685e3115d2dae16d8b8e8caf09b432b467f920a19fc0574a678dda1a7c53349cd8ad60b6c4e64651971e1942574cae90f952d5e04d80c695d32ba45ab843f05f12d5e574876f1446111c22480230ad62d5c2f782cd0bb614ac0bf4b5f8b521dba5abc76f1446112422380230ad61dbc3c087930f5e167c3e68b570bc61f24155870f14361dbc3c082ab0e1e167c3e685e3004607dc2d487c703ba1d6415485970b192d5e2b58793139a0a9c16d875917022c443874b2b8ada2caa5a8c2cd17092d2e2b582cd139b17ac29385da92bb0f1400584ad139a114407280db12b92cf65148a9c965712b45954b11894e0f144a04af9868a0dc2574c6670f9525660f3813712b12ad60058ab4954b) (q (ReplayFast.packedGroup 6 0x25f41dd856b06e6165402883910b1a173c5c98c6c8b1b00ac3388c8916d2045c56745858b3e1cda241c2d50636113c56c8482853301fc2f187cd053215ac1b98c3f0636113c42580230a830dcc2238537865e2292060c1090182030c1ca4299853216c4015856b077e165413b807f037a17ac2eb85370b1a1e0214cc07f0bc61f340de878100fe17b414c87ae8a6f0eec2d8802b00fe17ac2f681bd0ad60dcc525830b0b0a26642038397003e059c236885315ee1fac2f0429980fe17b42d8802b0ad60eec2ca82290532150429b8cab0edd14de29b860c853301fc2f585e3037a0a62306c74f0e061cdc29fc05b01ea14fa2d8c07f0bd6178c2f681bd0ad6111c2d887cd0382175c1df86310b1a12842c2458d8f921dbc3ac82a90b19175e1df8373166601241378bc3077e09bc3fe80510b2916c60de807f0bda178c21587810b621ddc3db87610e2e0ea433f45b18ede14de3d7870f0a6e1d622c2c3730776292c185840706e20c722a0c3bb10e914de4678a3885331f343c087c90e1e1ca43b78759119e0a6203fc56b0b0a01fa100c7770f121edc3b0871711e21d2a0e0c59f0ec901fe2b5807f0382077410085dd15b22f22100c56b03ba0b7410086390bb1080616e8822838315ac03f81c1056a0c6c100848110461762240c529109907062b581c1076e10fc015858e838301fc2b584810ad606f40e08bfd054e09cc47c41c180fe15ac24081c1164a278c00644818bba176c56c8449184507061b9807f0ad6113c5fe81bd02ce0eec2c7802b0892175c16f81c1192a2f5420383cd06e2133418f81a9114d10a62a0878080ff06f42b5837300fe00842238ba913ce17641ab83dd07ca2f5429b8429050e15a42d8860309020efc551448194860eec240460384da337a2d8c94b0a1207d436a81aa8a6f01fc223856b0a6d14fe1088887184d01fe29f8bfd00fd150638787af0ede192c3ac453f86e60ffc32d843f192101fe2b5853f12960efc240859300fe163c1b98a1b0a1216c2240c58f06e6297c1cb84810a8114fe2b583730ad214fc4a5856b0b0a0dcc00688530a120eec11e85b180a20c7c1a183908a7f15ac29f86588b0b0eec256858e8a7f15ac29f448186e6163c2408396837b17bc2b581bd088e2a7c29bc02b10d506f60de85b10a6e17bc2b5802316a214fe36e8273894221aa0dec5370bde15ac1b981bd088e2a7c2c241bd8c1a183c3018bfd0a6e27a42f7856b00460b3413985db001a06f41dd823d112214fa307c5ef1295183640b85b08c070ffc1db843f13522adc57145b18ad629722c2c5d906ae2e6a29fc3730a7e12042a0c50900a114fe1cc839715fe24aa139c5ef059a09ca29bc5ef08920b3c4f345338ece1d3c566870286870d0c1b8452f8eae14bc38645238e9a1d8c297871889df062427784ca8a4328743e244c5814a131441a450f830a0a3a285c81f114913164a388f481d309d456a406b80d603a2202c4f90b7900fe262803f087e199c4d482d90ad617b42ec8a9f0d620f042c785930942129c42683650a5211842348509080a01440828081063d10a61f280a5085113f6113815182a2000a271c1c30511131e21e844104ea008a262c03f0d62348a254c93b0005126e1138aef0521122e41a880a84e709cc66d446788da062454b84ce8853211c0014423891606a424343a1814620ac68f800286db0054009851286a31d2c3b08717045f08bc48642759ab60a3a11ec32506460d041b84053818a014a116c8bb0e8d057e63b806681a3103c40e888112f100fe01f815f0c0615cc0e3822d0ad60342116c03f02be265c691415f807e15cc0e3822d02be220c16285ef15ae16e20afc22d13361ebc3c9803f0ae6071c2fd85b9132a20740d38c33045a1f3c1d085fb0b7210cc11e827515ae0a9c233815e847b0e842fd85b907ce0bf418282a701d610cc44c815e845b00fc2b981c7045a15ac16282b4845b00fc5da8d2283030cbc41040d1969608f201fc0d10ae6071c57480d10caa00fc4cd410f8f060a145a340d18ae6071c068803f0302043c44185e30b6e16e44a6881d0dae068c59d8aaa821f00fc4cd810f01a20d4411687ce86a30004207881d025e2aaa116c181021e03442b981c717ee1ebc01f87bb000216f4269894d155604740978111175e0a241a48345054e057c37a86c308ee124418e83c51641043e01f899b007e0604239810e82bf10cc03341558b421ec2087c573038e034401f800306ee029459d856908fe2a3c0d085b70b06080a033c1690b8500fe2b981c7021e019c01f856b063617ac4568ba91791019e238819102aa30e4290802301460a3a01fc573038e00fc00184c712de15cc0e380d1007e158c2b380670c8e000c26287a9098d019e01f856701a2043c2b981c7193e000c052806712de063c1f2832d175d019e2b981c701a2043c01f8067000613142b981c701a2043c001826d193e0db2033c5670ac615cc0e3800300ce0b44328406798ca019c01180a50ace0cbc1f2835117ba12a41368b3b040a12f4689855b02be21a2033c2d300ce198a01fc0d1021e19540c08573038e108c0aa84e300060ddc05284c5045a15a400f849b007e080c2c18585058e0a2c0f784291441138e2b981c701a2043c0aa842304da327c001836d098b0294171828a86db1ea41b6449b86ee2b52244c03b00c2) (ReplayFast.packedGroup 6 0x5042a98a40828300cc307814f0ade05020a7c2e10f6a1dd43c3875f0c961c520a0c569020b12ec2de40bb8e7e1bfc39a81c10e7101fe2eb8a0a80a30dcc03f83ff087e0ed443d8a6905320f7428481411322014400f836508c2118c19285f50176041403d8a7682832a1403fc04d0f960504185807f02c60c1c6368a25081219d20a0c07f18da058c693807f029e01341b9840907be16140a08abd0d2a00cc0b085630ade0e4c60287e90afa1b8c327817d0b5213b20b1c04d00fe058c3ba85a90fa5058e03f8c6d02c60c2c03f8a25029e01341b9840907be161452f83dd169e0e7c4c88901003e004c05387e9005e15d42b786d919ae182c40a85170f922c643e3416380fe32fc0a7813082c330b406f85e082630dcc5ae861e80ff0a5c03f8a5b02c22f5424181310ca105860a7807f052e0c2c52d837307ba0f7c55d8161002e04c419941618a5a0cfc0b1407f809a1f2c14b814f00fe05ac284816117aa0e3c6644161860e01341b983dd190e0cec245833306ae0614097863d051206ac1018563058a05840fa416b852e01fc0fb814f009a0dcc1bd840907be16142de8d61067624540d485b10cb62f9c3f7803302b226743f4866c80ff0a5c69383d30a120b945ea816b0006029403f416b8846061409782890356080c10482c503ea05ac1c5816d0645108e16b8d5885cb0f4c284804d029e0a5c693837307ba34bc19c8423002e000c1728185025e18f410181ab0ac6199c0b0c16119e9122e2458aca88470dcc1ef80a307ba2aec697852d065219421e9c04d029e0a5c3f48d2706e607dc1bd840907be16142de8abd0b620f7448a8c0511a606a434a80330afa2f9c371815907a50a5e14b842306e615bc16a8c670ad1108e0a782970616135c5ea837308460e5c32a8131014a00f41f28339063a0c7c252800c8847053c14b830b09ae2f5403681310ca901b61de800100d904c6010830b06e6214c0018423026206144854655829e0dcc26284830ca10a5e02682970f95135e1b983df106a027432a448385b2090a14bc2970812220a23ec59b09d90a5e1b9814f07be02741ee8339106a013432a8c87067626446688185004219c43f482970c7a142426b856300a211f4241839f12fe267223ec4d718a2085436d811d111a11f43dd4297809a0dcc1ee883507be027432a8cd10fd219c42c287ed0b7a15dc269847a838303d411a8922829f070465f814e8383053c22484470382008a0a7c14f0cee0a5c667814f0cee0c2c6978656852f0c2c14b46778cee333c0a7837306162aec3f883bd148609d4412467786e6053c1858abb0fe20ef452183e3088e19dc19942e18e861e04170876e8cef14142de46758b7a196c286414f829e01343e546138ade0b6c2ed8b2f0c25053e22484470046053c2048c6d03830b5c0e0414f8892111c0a7802282df124c4b2414f809a0dcc0a78d6102de34bc02183071862026c00c865b09ae26743f484828cb72f2c2de44fd916a1eea0b7c16f0cb6333a0b7c65b1296171c27e816f186113f61b9804d029e252c2e387e90b9e3584224865b0b0a042c4d88abb18b213f46b08339006626740fb837b0cea05643334675980a19b62be866b8dc60f4e32783d28ccb124c297c80f1001053e32d804d0cca27dc4ce866b186231b4577804d0b0a14bc2b782db0446053c140452f8632182c36d86d9111a205428b86790fd211d228bc7570a2e14ba335c44706e62aec62c8333067e31fa334c74709261d02332c65b0cca30c44dc894d18fd199622386650cb60dcc55d833318b1199e2578b208ccb005418386548cb71124223802305ae20ac32bc4470892194232ac37307222c2c55d43d38f5e2f943ac83d30f0119460c5800289df13bc6084639942a00841978003099a18c60218ccc8c4f0f741ef832d012e25b41fc46258ac6216a2a0c529065e218c2a0461f86e60f7c5218aba880b1024202460f8bd227ba306c4cd033e156a2ebc5c7081211241b9831b18b633522d8c37308120f741ef809d0b1a2a322cac2d50b2916be5498578869f029426287eb07ca0d3c2ad819f16751656338828b0a4e1494428458d90ba16f20c5c02303162134144416f805e05bc4dc45858bd2252a241c57508f71b6c4468c56879f07cc23d859f0b5e2e7c4a44319980a15e2150c789015e1d8214dc5d9059a184a14cc5e7129507ce2cf87650eda1c7c552873680ff010c03f411982320a6a0e0cbd5037b0f3c42741198b3607ca08bc0a3126103063e18a4f19f9023607982ea80ff08240d0828e80db0dcc052884b00da20d41c5803080d70b64051806a809b0a6403f85eb0bc617b40de856b06e60eec4be8119022e120c323804d0452098c2c48c0d047a201c56c83e7054e30f404687890e621f0c3bb874b03aa04841498c0e811b1d0c0e082a1172e1bbc310859f05d61dac07a8702809b01fc2f1856b0bda17ac14c811906e625f408b8647089e120c1dd81bd0b2a163422485cf0182023402680510006196425d8d1d07ce30f43e685850382014426982a115ea1bb437786c30c42243c3d6898f0e1a1b2c393404d872e01340128222811b16c418c8003007a02322d8c37309370e5c239c03d000504661dd86e709420c2c6068322822f0a6403f85e306e616c41318c6d0ad60b5464484730232045c24d45b180fe17ac2f185090532))))) (q (q (q (ReplayFast.packedGroup 6 0x2f54053838f1992053a053c02f17aa102c035804d00a2010405384ff0285029e0358d27005e2f54082804d00a20104053856f0182149c292802305ba17742a4831d06420e2c0068135040d03062b78051024e178416e80230c9a0d9c6938bd5000605ac09783210716081c00640a7809a014446680a700d6349c4ce81650281029e0358d27005e2f54082804d00a2010446685950906108c01185250846008c1b380a704122f2c0d2855a814f2674019838b064e003466f8229014e0c6463a40a78dc6193c23e85d4805f01ac082804d00a201041b983dd07be3584060830b1322007c0108101144a0e5418b80a719d600bc16f800316e6044c10440a7944a0c1c028804d0ade343c4c88021003e029c04d800302563092053c019014e04d40f4800102e90406026837300d6358408283dd0182267466883df122a07dc1bd8c87067619c4097820904062f9c019810081830dcc08283df00a2233406085270a4a214463640c180a2233463681050ce201ac55d803306e60e441cf855307be358448a83dd03ee0134028804106f603041b38329064200640068cdf0203056411487cb0cd615e2060c37307be028c245802280d704140268051008223341b9806b06160c1c06089810be6035608083dd07ca2f540f588bd004603542aa8300820317cc668899106ce22f42ab81eb0a2103060a7806b020a01441b980c119a2149c292885107c903060358307009a01444668105008219c4060840b17aa0e3c24181310202267408c82a7029631d208cc671009a120c5ea830b00a22334415828b07aa0464011836706b5046613e800302520462098c67100a20dcc61b806f15220d3a060c1050ce201ac185804d00a22334020837307ba0f7c4c880a3013a0d9c61b80c1133a04c4153814b0f6a1d243ef87870e2a1d7c3fc853e82970c6436c8815187e2a62098c373062903061de8101064a00cc00587cd18ea1fb45ec85770db622344478917018101ae0a7814b020a014403585f3058a177c292806d8906008a035c14b020a0134028804102fa04c4205859500da062c292806b0045062e0268051020a04c40be814b0906072a036c05106e601b40c541cb97aa0104011836703962c8208cc7cb17b204643e641cb86ce07a42ad81a315820d6a0bec48302f9062e0b584c482fb0144026804102960ef4011816b86ce0c720a5c051119a052c636410182120ef4080416586321b6440a8d63137a0a820a5c13108462f52098c131020b111c08284490046052c0a740a185b602820a7c051119a31b20a5c0a505ae0a2a0a1c13b091d05064de87de8253077c255814b025205ca082c00300a223340828c6c8237021c584800b04f5041622484470315040655a827b010d02860b188ec80ff05cc0a181ca80a301fc21f887b076a01440138a7680a301441b9807f087e0ffc534829910f6201c28b8023003a14ac0a7817c80ff01441b9814106160c1c080807f023605940fa802b042a04140b5801f014214241ef8489071208f41c9800c82d7008c4c485290c722f52082c14106160c1c080811b00a201fc0b28215009a14ac082856302d5085624b851282cb00041b984090b8a0f4a08dc141020201fc2028051060e135c1b980231716000c284802b08e2061c09782030412046c10a838d02ca08f2202c051060e101426b830b06e6007418d852b0006332c28981a9184a08241c783de880b01341b984090b0a16f46b088090006012c1728209040a04ac13f407f820205041838051009a0dcc223844900fe010c011852b07a6184c20289f7136e00c41ec809b0032273c24bc1a9123110165ea83cd1796273a1e9c0430812183c2de89f702162d5c40441058ba233bc658410180a204040fa8cce82030414202800102820c1c1858051009a0dcc20483df0b0a171446e89f701362624404852b0ba216d42b18100852f125c396410580a2111c22480230636333c0288447080a1124011831b02820134204860f13ee04142d8830b0fd226741e94105809a1f2c20284470892008c026805102820c2c3f4840913ee2674307831b0aea1b6c447855d00a2101422384490046102414b82db0ade0dcc647810507c516d63f4899d07a616c63da87490eea1c543af8787055223c2202c05100fe101426bc3730a820a6a202c05109ae101428bcb8b199d14264aa8cb089af10140288a13199d10161b9807f081216141ef8141060e0c2c028804d031a027424f87e9133a135c3e583d38aea1b6440a870f0e861d643c0876f00b623ba0c6c405003101fe028807f11e6333a03fc04d00a20504224844706e6183c03f83d309ae308c20483730a120e540c6880919f514264ce84ed806610a20c6c38d0319135e2b78cd4831b008c0858003031a11c426883d9018d0f4e20480510892111c24f88090b6a172c67d4393826a2462150c2a10eed0a5e2b786588283050414b8409199d0b962b7844e8537007c1978b9a852f01440fac54114cd05ae14d85e0828305040288373100e0f741ef832d067205ac2a98d2f003205f4428800308e204bc0c3802b042a046c1908165040505f600e831b014d05ae0a08130829f0054009851319f504b6252812c8283053c0a08cce82c70b6c4d240bb8fda02ec0be86970ba9053e2248447142601420a0c051009a0dcc20489bf157a0e7c1de807f18b2) (q (ReplayFast.packedGroup 6 0x205408580a70f5e223c28a85190e861d6415888d10c76197425980590e5203442f082a702370524107405993fa0162068c5650ac61294068883507be0466254809d1101042e01287e50a6a1fa403041058926014202fc2a9036a017a060c0c10fb20a5c3df40c1935a29ec397402b804a00fc015409b8976294a015c09b0056333a04dc02b0636220a035c4351565010611b87f48057026c0178041005605fc04787808083149c02085e5018201aa015c02f013600ac082810b003a0084295846d09e225cc6658cef1a0e207c524410b813605fa082c7c9035a00943f280a7013600bc0e387e9020a14ac09387af0aea1b643728621102a1b6c43b876f0eb2278411b82a90422017402fc05f100904163e480250fca026c0e387e900fd04061108a8b044d026e017809a818306ec46085588143177c2f085630aca295204dc48b08462072035c5270bca177a02fc0b3161e185414a82e8806307543fd402f8892111c011802f004a00fa017c02f063600c40478cce806300c4035802e806300bc43e8781005e00943f280a7014211b43f4847100060c6c0e385750db222ac2b3803105b610ac2b18a7d00aa088c0b184af0ede017c12a83c7001a2dfa018c781004a00bc18d81c70aea1b6445586e50c421b6c4478025085606b4017831b038e1dbc53e87af00aa030450589c50856249401d803101362902060ca7d0fda1d643a182a900ba0402050c02f01421fa42788cef1989028605380250fca04143c0802f01820284012842b0636071c02fc7af0aea1b644558a7d041a1b9431081ad0f922a4c3a182ab1422017a082c02f06361dba060c781004a00bc18d81c70ede1ebc2ba86e30d7210ac58986d9115629f436d86e50c42223c0d68759046e0aa402e80c102032b2450f40a185b615bc050865902a1028658a8b72805f00bc441403d8b521dca017c7c7005e2d7c2f482cd007a16e2017c0a1005e333a06ac56f0a9900be362802e814300bc44182d7007a2fa2017c025007e00ba02cc9cb126500be3e580a1005e00943f2842b00b21f2424884990f021ca406a856f16d5035609c8759046e15e436c88ab124a09ac00581b880b31f2401780250fca10ac05380d514f21b64455839d00aa1b9431086e30d721b8430e81ad0ade0b6c111822702c608a412a81470f5e1e04387872916261a9407a805903aa056c1fb879f033a18b206ac0a7004a1f94215802f035a1d6453c86e30d7207dc3d787811626030653c86d911560e7402e8905100a191405dc03911b102863e387c90f761fa401287e500a100be3e5817f004a10ac05087e505ae00bc3c987430f5e1e0445b86db0db221dc4558c3f14fa1f3446285c700aa211c0018383014a200a053c0250f2502863f287e90f9201fe3e380618f7601465768574809b1ec43d6873f124e1c9201ec1bd103900be1eb8858804b0144012843f0be22c6a012c051005e147c026804101aa102c5ea896d004a17cc03f402581aa2f54028802f0a3e102c4b68a15014200941a68373007a0184085800307f2010c01880e30bc2158c31884ca80c30144017851f009a010406a8bd5081625b408280a1047d00f606a8bd500a200bc28f840b12da28540508025009a01041a688cd0202042c00183f9195e01842f082a701b20b745ce87ed007a267410083190176358c02d80a6807b0ef401e811a80c3158c2b7889f0996055c3f68b05033e0304372862100c2267413e8173079e1f32030c0611385042e017804d00a2010405080d50a3e2f54205896d004604161b3832f0c190406028851f0a82189427740d581420094028802f0a3e0dcc4038627004503064f9857881771b6440a82110ec2029e2cf874e81430144466802f00d70c6c6674025805e111c224806b004901fe0f5855880d701440268041004601442f9834d0a3e0dcc0f282cd00fe157c2058b0115760c441ca40258892111c011802f00a201ac0178025009a0144020834d0a3e0dcc6b080a103ba01fc0258553072a0c440f18d0e814311241b980251ac2042c0178051069a147c2e3844f0142000c0218395018225b400c81df139102861b9844f127100960178051104a0094035cbd5079a2822012c051009a0104017834d0a3e009403f849f00a200bc28f834d009a0104012807f03ba01ac2248447133a042c060800308e22fd426883d909da031a03fc96d0032077c2ac4025809a1f2c2248051005e029c06a810b119a01ac05d85c70b9e0c2c02680410a3e0dcc01280c1000611c4172807e804b0134028802f0892029c06a899d00d6147c1b9896d1a9a2724001839500660094050842881ab27dc24f8d5d000502ee1a6854f03be353400c8003093e042c06040a780a200bc0538bd5079a2824412407f84fa26742d786db0dc6223c32780bb0066031c1ec84d11a1606fc269807f03e61f32060c09b1475029e035804d06e60b843e5406b91e600be02888cd009a0dcc0208105005e26042f9806b06160c1c06a406b820a014401785f3130201ac0268041119a349c4ce80a707ce2f540f588bd00460b3c18082fd01d608a4132800d06420d7463a85790dc61ae422e87ae814f0414028802f0be601ac6938553009a01041b983dd07be2454053891f06260dac19f8561064207b400640a79a4e01442f982c50c82177c180800d0a960c82017c06b005e) (ReplayFast.packedGroup 6 0x27b400c8a8f004e2f320b5c013018a10ea0b2c5b70b720d2c0a78afd0346251400c802f018a044421d403b84de081401d8203152a00fc022815702c70444001415b840608144658d350096055e5f6828882a309b45fb8cdf040a024c021804b09ee2a3c054801d01be257a0a7c5b70b7221b44408507017e3384099847e8297179c2db414986d226ba0a3c4130729050e1da84130fe105060098189116103260648ad2826308dc5154127806601241c0879c823700fc4e84119850a1e0a08ac28f0512037c561410b84ea0b8a080c5a10b461e9202dc05b07522b8207bc4e50c5503c61f780f081130c1c1cd407781ca02e2037c3830f3901960328077077a022401d806e819f11643d740cd885a1e8a044c271040901960328271008a03f44b1407780ca002c13880890076012403b806f80de000a05cc44d000e114203cc34b084101de138804501fa25ea032c065095a124403c8b91165e01dc03cc04919ed01de03c8271001602e449a8077040903264838a7c8173019403c8271001603ec4bd80450066038c06480e5095a129405c84910f261f9446c87ca81730da418f88c708c501be0958c4c80cb01e4138800b00de019407d868d16b22dfa037c079017209c4005803b00dd03264cf801880f309c403c82048177008400e81e102f2225c17d40b984e2002c4bd8325064603f41a08c2b003101be001806f025605340bb40b387da1f32058c35306b211a2053c133014b0dd400140a189420eec5e2409b83de06dc0dd8288812f17e42db4093840a080c0258bb2811f10242098769085e1daa01bc03701622102036c0cf019a084201eca71007901662d087d0807b001c3e7402b81de14e44744025846a1c52003c059000e10fc012803d004214a4047802b0bb100f602c8a67007a333a012c05900da0094047c32f0a52001c21f88630a1500963b7859f004901fe295812680db016400385e714ce333a035c56f05aa177202fc721049e1c1202cc7c70b361f3401ec093000d009600385e70f99001e012803f000d00be6708aaa800f009401e8007038d00ae19785630aca269c268829b0002064a003c03d199e001c02c802b08da13c44c2402b800e00f402c887d004a1f943f48793011e1dbc3c085750db621dc3728621005e00ac02f8529065e0284153808f10fa1ebc3e48a930e8627840598a1100d5017e294808f065e02840b3856f0bb2007c02f856701360f942668af71999017e1978529003e269c268881d160a309410e405980b200ac2a3805e80d72c3c69d405f800e016402f802f0ade1774015802300d6159c23884c101361714541881c80d715bc03584b707a22dca035c06b07ca03241f0406b812e2abc40484ce80bf00bc015856f00d9016600380250fca0164669846d03b61fb42bc86db10ee1e4c1be83e7147d0166003808f000e21f43f480250fca00f405387590aea1b6c3d786d9115601ac3728621102a1b8435087af0f021dbc3e4875919ba08dc43b80b313c2017c0a3403d800e00bc02c803d0ac615942e9807f065e1734268403d807a001c017807f0a520cbc31e8863103e0f940528b7c80ff016416c807e80b3001c02c85630aca02e42948807105a350205cc007074201fe015802280b30ad4003403d800e00f4294802b189600bc01580230146347c40f8003058e34e201ec02f000e00f42b28a0b1a7217244b5403d805e001c01585d90906008c1978863103e320469c85b303121332003c883000e016403f8997007a1f4203fc0250fca001c66985350fd2016403f81c680b317a416285b7183a22fa003c7cb00b2001c0bf406d81ee008a003c0250056001c2b782d50a6a00bc3388c2d02021f9429a802b005e19c429883570a2a0b5401287930f5e1e04549874315a601b405d86db10ee02e2080c289051602740528101196a0454068c1a1032902e601287930a6a12643f480b90e5102ee56986db10ee234437086a10252098432440b9894a0462036cad30dc61ae436c88ab05aa15bc21a86a714fa0f9c02a8c8100c3258411340078f96001c02cc6c50f91001e3e38b5f0a6a00943f28059000e1fa424c87930f5e1fcc3c087590e522b4c09c86e30412080c327803304d60704387400780b200943f280610f021fcc012857d0db61b8436c88ab0f261ebc37286210d4221dc0fb82830b5a1d64035800700da02cc09484d909b61a1458782e880db0a9c098828b015a03cc05c80a50f3e04e462640078afa1b64455806b0dca1884370861d0db621dc0fb82830b5a1464402863b0c8a1a0c314865d00da0a9c05980bb029227fc22f82a5000e074205dc57d0db621dc372862101661b6440a821300b602ea036c28b013a220441d85bc80c300943f2806080b31e043f6802f004a1f942bc86e10db2205408580a70f5e22ac36d88770dca1884350888f0056016424884990e861d64394806b00da034408d8119054e2b2450f81cf0285046606885e106ae20ec41a83e110a6046208dc02f0a2a14642f0863b054e197408d40598fda00943f285790dc21b6405387af11561b6c43b86a100b205042bc86db10ee1b9431086e10d421b644558759016601ac09484d9028f2c3c0a1c45506f905063ac8131145a1d0a098c06b055e201409484d913e904a629e853b066e2c3a02cc02f004a1f943f685790db621dc37086a10db2))) (q (ReplayFast.packedGroup 6 0x874148402b800e1f8c3a5842b015a0eb407782410ec208c42bc86db0db21b8c372888f0de2205435c8621166e091c1f383f704d20a743d08a0300562012134c283015a1e24134819d157109a63a5876104620d440ff80330509091e22c845700da272c14e819d045e18da120c09d03220902077c42b013a0644077876104831a4c1238789030209041f3829881df0eb400387e3015a08c407788df0af21e2438b86db0db21b8c44786f1102a1ae40fe8b3700660a141f3845900da18da123c09d023628c2077c24114561b9431086d90de21b6c44782b3166e0bac56480ef143d03a654b809d03222a5c04e8c870536000c062837701d1086654b809d09ea091c0c884bf107e13d454b809d09e6064413a80070f52008c40f8219030222a4598810704d215c2123c46d048e351a10cc46d000e207c49088a909e62a5c6a086df018a081410c803a8537207c29b429987461aca10ac45304290a5e5a9834b0b6d0a5615d81b50b8506ee0dd8c20850b03f4591427d808e290213dc2c505fd035e02480d684ef001c69141e3807a078a137c5a10f9d09863c185a10f1507be4a5803e83c71f1c2d387a283b716e40e1c9fb128905ae16a806b0bb60d6429881c31519034e069879c8137129c04d4113857220ba04dc5f70b721aa428184eb04c217dc46489450226151404d856b0bb617640bc859105e206ec05c81ef00e62cb4049409b8d52140c4a2881d04c213ac464816b04c21aa427585031192207408985510a8a222c05f850118f6112c145809b04ea0b0c011833506b5044e35484eb0a0620744a282611192044c0b5c07302d505e62ed80e70bb1044e13781130bee164413086a909d6140c464817903b62c440f180230172149c43041e389d6222c06180bf03c609e444d817e83c70b3c18041db930621120bcc6a904de044c0f184eb04c217dc2c785910a06251444580c3078a003413c8c7b1aaa05e4011836703b5078e35484eb04c2044c2fb8503128a207446483e710de27943a189d103c61e4a089c6a90a06251440e82610226222a0b5cc010ee216ac3d2411399c205ac08986e884df1aa4281881d09d615ac136c1010f9d098627d86a884af15ac2f78b54849f040c3038304847f07941668302837f06fc0a941bd869606f2076c45901da115a04cc099000501e62dc80790b6d08f62b585e3143508d60228a34843b039c05c4215842a10b43d34215800e317a109c4a311f904fe2f3813e8423011412a820483db110c0f6420f925a211a106c9e70bb6080661681f586b202e20f9c56b0bda163a0f8c2ff060a06ec0f841ed888a008a0f4cb0706ae132a01dc01f0075074626584d1067e0cc208dc2d1158d034e1f487aa80e700fc20f80730bc6074401783e713a2034c673811b03d207ae2d1878c83d327440f1c7af0f020786550870e8237168c39e40d381a600fc20f80730bc617dc0e8811a839b0a3c14480df05c5046e13b84ad00160f1408d801f00420b8c49a81cd0515046e1a1832481a715b45c44073823601cc595875480e7046c069807303a200fc20f802f07ce165c59587010ea22a8439a411b8b2e034c039803f083e00bc1f3811b0e86077e54e870e83bb25342db41db918e0c8208dc73f0e16238434d8acc81a701cc0e8877b0f1e0f9c2cb8b2b0e0e1c6c311875280e700fc4ed842b03a200fc20f802f07ce046c2b585d90bba072415382d9004621143d789dd171a0ebc2568591045200d450087810d4621dc07a86350c421ad43e4807301a6262c22e82ed053e2b920e8c03f083e26542fd834b1832072e16281c78f4607162d187ce837b0a2c60e80bf003106961db8c15034906460c8828e83730dd40018567025b0c2c09641ad87561c4a0d2c4110619067e1618288832b0b0c0114193915625420c5cb27194a15e2021c2050406010c5e9417d87e6209a0bcc2c30601059e3c884930f2d05960cf81f082c70ee40a3415b875a235a0abc3a708b105460118443170d04fe2db8a6f110103e626784cb06ae0cc2049c1670bb60d642ee404f928a0e145f9403b80420b8a017c1650bf2178c04989d1005e00ec526804f0f721eac38c80f5075203e43ce83e90c4611643b186b704ae161a07cc3a906ea010c10282570b161d8c1ca83e70c45024e0178001007e0dcc0ba8835167234bc0e28a06809f168c3d1402f82ca17dc01d802f0b7a024c07c813f040a0544027413f82ca03e4049803f005e16f42fb85e30bf600ec1368257027e08245558151908634844a6413f835234d409f8289051e04540ab811301be00544a682e309a2008419840f981f200bc2de850709e2024c01f81650076210c23f8b6f0b060de442340f981f20822049c02f0b7a05940a888810a0a012c04982090b1612141cd415182c600bc2de81650bee05e41dd8151003214340258191087505460b2803b06920d144df8151001a056c2c4832682f3059401785bd0bee178c2fd85f905120a3c06f8179040a024c58b834906e626fc2c089ab000505e614780df04ae2c942c4858b05c6008457c832482e70e441ca83490a59058e01785bd02ca17dc2f185fb0bf200ec00b80130346180c0498289051e055c00682570b12162c05182e3004208f2017c17515fa00bc6548944805f058c01741658b7205cc0b28175881200fa0b9c5b70b720d2c0a7800102d6) (q (ReplayFast.packedGroup 6 0x106c4a28409030e07a20c6c245024221e4543417d8ace0e5206bc00b04d608d406b417990ee20f20b7c08704ba227415f82ab0d2503860f1816f0af502e616a89cd0d9a03940708b7a803b008400e80b882eb021c1064165894a107444082ce809f013c05241518b66275440441278b7a06ac4a2411787360e5c4a283db0149040e024826b0ffe358207dc7c9092a1ca2074c49d145d039e1de839a81c706e450640d382562d8a067c3ab0e1d03261d5870c803f028c0648cb1000e0a2c161801f031207e2064c0e70485007e1b9801f0f52045a059c5e9058a06f2046c29f0119021e043856b038d021e01f83bb016600f42b587cf18d232b401f8087031902ce2b284071111021e2b2817502a101e611280e3044101be268835503a101160328267008a001c621806f010e17a409380790b6e03f416d406f85ae0114621800700ca099c2b9806f0fca15e405981030be6001c133887f058a09ec4bb80fb00020762059c5730fca15e437186b90db621dc00380b301d2032406982c50512059417d80eb019d05960db8164819315cc3f28007016603244ed40e98b3e03a2081c9a101d31b6c43b80b319c501be621806504ce040c1e185f5047e001c0f880e905b60bfc152898703da1192022cc4300de0b5c13387cf008a05e45b885730fca1862064cb710d39011616b806f01921f3c032899703ca1b6c43b804502020f9c40e817d03d616943b341eb8ae620e20beca8903123102080cbbd1481011616b80c9132e01bc2b987e504ce09bc3e887951512081408e8033008a1a7417183e70f7a16f4269861a819301bc16b85730192310c3f281010f56049c0be88e2820315ec2ff8100824f17fc5de80788203106408040d38ed21d9c472876a819301bc16b80651886099c2b981e50fca1b6c43b857b040a00cc02280c9024e0f9c0694127948209b2069c69d03d503263dc80d3024d01be03780878c020b7a037c57b125e26cc081806f0786032403282d7146e0b84497824f00460d9423183e704ce146c043803317b2185c3c940878416021c69a8c37051d093e15189b2819324bc1338103019226ca037c43d0882008c037803d15e61f8c2d287770582259a037c2d70b3201ba0f2cad30aee1c8c24c879681930b0414481b705f501be2b98267087a110401181e5085628dc1e1810300ca1ccc3ce824f07461b6c064887700aa021c019806e85bf0194133810305bd0b8e4408b9885af30bc16b42e186d21004231423f8bea040c11f88b885bf2c7c16ec5b705b70c140d381f083b3076410242d780ca1ca2167ca2f026e2512166c46f0935000e16c828b12a6000a163c491090e1fa20fcc01d003e07240e6400994ca002203ac1f900e906f62db81bd0b710ad60d18172856704e410d42b196ce04ac05242ab92ee032a139c8c31a5a09ca154c019082222220a8c09d02a1093e3f0898d0fb908fe11f81ec83cb0794127417d8f3a05f43f142a5802e004c21342a3814620ca150c49311ad0a6e2ba88710a850a66025888084f3029c18580970732012c44085ba806318cc31786870c5200c415141e988e203e209ec46d118613c409e848703d2133a139c46d118613c446a8487160e0c240108b0501f107ce06f80008393294414441a5807e15ea0bcc5990f35046e1b9856d1912113c643884902360f8c54d802314421b4a0b7c5f914d905460a8827507be20c41f14151814620da06ec969051902c6521828a812f251409d8209128a0e3c1ed8c9281030f0404084a103e502060b7808103da14ac0f1409389a616da040c16f078217b42b58081034a164c57885dd05e60d945c14081800e02044ef876e810309cc0b781c902f2024c1e080dd0bda15ac578859302a20b5404b8b8304f20d9405884610102105c187417982f205440f142738bda279a0b7c1e30bda29b42b585ed02de05e600389a10f9905be2ed85d905ae07b206acaad02f2035401140978bda1a62049c02f0bda0f042b58605112a024c04b809b03da176451384f90a6103761e084ad03e5035e13580d681972b6c06e80008123032c04840e381c601a2050c0a104e500ae2d287730b7e31ec4e989d7081205bc3b585bd15e61d94269802b10121db450b84930e060934297416f93a6275c2d287730b7e31ec14c8d3309a600ac0b7876c853310241cf83b314be09f438140a7814e2fc2091c4e70246204a142c75709261d72134c473072907062f1897482c303840b0418387520702054c0030515027e1d781828007027c00140298052000a013c0270005000600080a880d300040344247876200d446c407f8042007405c807e8483011c20a88b280bb10e402e8a7c843b13c401582198f4606ee2ce87cc81b3036406341a58bde15ac5a885d90bba14a442b41518ad617b40d282d905ae05420d2c5ed0ad6279c2ed852b03d900b6016800281df026414540e9860a06ec17f402b800e13c44d984f5152e0274015803f06e62f540778191034900ae0748a97013a131c003802b043216643f0421981de00ac10c80e9152e1e4c003821d0482166464b4241813a001c349859911b5087604e8191000e0a2c073821d0302114210ec00707ce1f942bc86db10ee166449f87b881df03a454b809d09ea03ba015c21909e213a40748a97013a13d43ed87b70fbe00ac3cd80ef86e62f541f18a9b097e) (ReplayFast.packedGroup 6 0x7c06040df803e343a06cc01f058d034600f86668197007c3f340b9803e09fa058c01f050102a600f872e8137007c3c34099803e184204ac01f0fa5024e00f875e810f007c3ec4081803e1f92039c01f0f3101be00f874880d7007c38a4069803e15c2030c01f0f81014e00f84ae807f007c3f44025803e30143af80250f0d00f643e80308077007c3e5403184ee086200fc01f0ede16ac2d2820a805f0444068401f803e078a014c05b0e09007e01480e1034a007c3c94029803e05ac00f803f00520f9c0c6402d8ef60fa43be4029807600a44ca802f0136007c01687590062007c0b7403b803e00fc043842b13a220442f184810bb900a600f80290b72026c017880907ce00b405f828f097205bc12b881108561d64018c7930e861ebc01881de805317ec2f1802d005212e408a4029807a20240d585fb0bc600b4014803b01dd00a62d98809007a021c029818f004602542b4828b00520362029c01f007e074201ec01f007e021c5e0401f803e00f44a980a4807b00f400f80870ad2130c144403d803e0a2c01e801f12a602940c48099004e0064029834707760e5a029c087003e254c4d1802700dd00f600f8953007a009c148403d80a600f41a5833d099900f600f8053161a00f2029c01f12a60294502403d9a7e007e0168087003e0a1c06f80531092009c4d1809900c200f4037806b00d2202420d803b046901ae00f828700a6021c01389a3005a037c030803d00de0264424806b00760204212832b178e1332037c3bb02f901ae3e6884d0559018600f80531092072a029c087089e0184162837300a5018600f8287010e113c1b9847103e6005407c80df005a00f40e8806f007622b4034821d06d9007e00f87a300c206ec034c5e313dd018600f81c680a72fe42bd403d90322b0a00fc08706e6113c00f80d7030235445ea401f803e001c085802d810e00b40298373007a046c22783a517a900f601e805380a601a403081c7010e0b54546889b017e032c0df822680d301840e380b905aa021c4a9889b02c202fc0004061838e0184110802d038e021c030809305aa020405281210c8e0eec0584061838e0b540308073038e00b404380a501260b5404086630446098c058858b00d6176c05481f480c3071c16a808700c2071c05c82d512c22da41318069185a03943384121814a0efc13440f794e61eea039cadb0515014e4be802d82d600b401f87a301ee0712016c03f0b5a0384090802f0f46014c016873b03b207044e887af0f260fa43c081e10e8500b60398087007e2f040f4815300a604f439d800d03ae07542b482d300460d4c1928321005a231c594858b0b7107a616884e283af12d403980530e760034043803f178204f40a981d505a6008c1a98321118e16f20eac087044e021c029873b15de0a2468f84c3005a15a2029c03f0f46014c2f181c480a707542388567005e27ac2dc805303ae2b6c14581d9807e07643d141d78b7227c405f89ec83ab01cc01f87a3010e15a449681d5165216242dc81d703b30b540e241d7844e2b140a98809031e2c320eac03f125a00b209ec02f00e600fc043820f10da04f4454846d09e21624562802d044906ae25e8099051d063604981c680e705ac2d680e100e6024c0b7c03f038d05ae11f87cc824317ec0b740f78136021c2f1816a816f25140d5408d853e02340fe85c1016d02d60908b77031a07ec05a80f683870e6410484850b7906de30a836282bb12640ae41b58ade095416a82111136032c11141b3809232320cdc5e9058a16e42db8c1d128906562f481c316a5040e20e81b6802311dc0cd801081ab15bc06a40d785820652032c065077a035c081412d88de04b20d5c0a507220e541838c8a82eb029464a40fb877a06aa050c13303b1017e125805e8127178c2dc403180e202843dd87810f9202043d780870f2606943e685e30b2e27ac39480fb115e1d640ea874304560484018868f0da223a40ba8093129d05d62df81e3096214740da865f036500c63a187290f7604843c086c30cc219cc23c86eb16da27f4507803081431e040508793034a1f340ba823d0e1d05d604087af075e03d400381a50f9a178c43687a307d21f2404381e902ea116455082a70d7a1d0c310821304921ca2050c1d70bc602820ebc1ef0f99055e2168156836316ac3b7400f801e1abc272835f07d60a6c22b845d036210c407a81d70c7e19ba121c7af07521c3a058c0b1072a0e5c1a38971084908fe0d28792845f048411741a5834a07be003859d0f4502e62f580b900d506962d6837b034905be0f7816e81c31f3404086b101c108d619884cc84430b544a9420d842a1eca105c7cf03db001c3d141e98f5e033421987ce819b1ebc00380cc837b1e1411b875c815702ac4f984130b7902f63e287d716321f72055c9f31816104c1cf80ab150a0e44052826d075627cc6058809008e02f438c8191037902ae4f981ed0bfa134c0f480ab1012011c0648665035902ae1a489f303da17f40f4894d03d614340bf84730a1e00f405541ed8d3227ca0f5c0c9035a2c641d5871083d327cc0f4814313e6302c2b38373070e12341d58881008e1c242d1871883d327cc6058413028602942de83ab0222220402380bd0e320a3c0decb790e0506e608b83850b7906de20d8945081202ac28741ab861630d42b382cc830f)))) (q (q (ReplayFast.packedGroup 6 0x11cc014820d002a042c0d481a706ca05f4231807d00f60c940b8805280430e44183804f148600a200ac5bd056a0722006cc0b082600341dc80150bfa0dbc23580ff11161bca00ac0150f9e010c034800c802b078c3e7800d004200540218069882601a2035c9ef02a216f2034c27d02c500861dc81430616045444081b8802b00341dc84130042168c00a40218042010e2d181488043001400683b903e6104c0b180a90722011c10685bd0156068c2398579039a042c36c80210de226440fa815e801b104c53f800503e6003404d80930f9e01bc03583b508262d2433d888f0b42168c04a8149028e00cc02781d703f900a61068a910b7900361da8029001a050c18584f1037100363e780430db2168c006404f948629040c88013016d003640a8029076a104c0028149028e290c0df81bb02d60604011827500560032014c3b5000a00a42d180498b4e1f5a021c3191876032424981ac8053104c0a48391028e290c08d401791d61e0a006c78b0e3200343b140158292010c1ca400d815e1de2002c03b002a005c0068049179e0ef409082090366047469a804f119a302c014841d003e07b44f980050b56256c3b64005803e27cc2be86e10c3a000c1478109186e02144ad80050f7e1c9c4c7815c809f01a4014400d802e27bc0148413128a106c02780970b66021c041800d011223342b78053021a068405380d107120c92053c371067214a42664089807600a42098097010e251404181a507ce02e2043c029128a037c00b8187005101960018819028100a600b8a41009616f427584d3147e00ec00a8209023a00fc47d87ba802f00ec00b81ed119a039c605802900ca2d6c08e801f13e6256c030c5a70f7900a600b80e7119a0184014820504a6007c104811d010e302c01d824309f90186014801701ce233409a80890b7a01841cc408984060292030c30701be1432014c01701ce03dc4a2838f071600a44668083001a03c2014c0171816090c01980e7119a07b401d8015011222ac3ac803f0afa1b6c371888d0c9e032c3d78029014e11d426a806081ef005c2de84d31816039c466803b002a090c01f847b0af9029e0c187108113090c36c8318802f005c034c1c50349005e00b80bd1ac1005e0348945034a0f9c00b80a7011200ec09a80830173168c07b4069802e029c1218089007616f403c84d300d20824102811d04a604f2034c14d0412081405c812b00d21a420a6c0a5029a2faa09ecbd909f9046e0df8a070375029e20983b5014e05d41cd8bf3060e2c7c47b410b830a143c08d8000802f005c0bf40f78f721e2c3e287190e6610b44dd40f180a60c8a00bc0170432012c03cc0790b79005e00b8413076a0714021c14901ee03c41c8401788260ed40ba804b0b7a2c7c10780170086003409e810b0a1904f60c2850f02360724698800106ca077a00bc0150076104c2de820f163e0ed40ba804b002e04f405ec1c50291005e00b81850a1e046c0e680010042052419981bd007e10ac0f580bd0afa21cc0af4187928a13e40c38c92826b251406fc209026a037a10cc1031925083e14c8120811309e404480988087094c02140a7814e050a101c209029b081409580b8821b33e410440e7812e04840258bee811313ec04b85bc80f316e44458098802b00ec0448079029a005408681f706f6017c0ac8be5049a1e02044c14d0836012418380e680f30534209807900920ee40444079829a005c00a803b041e08a402f80790279053601d820f04522f3c10282030096006409a805e80f3159405282b1029a01e2107c0250366010602082390135083628689450b79019e2d1820d0866083c015821300cd085e0df885d0519084e0d28149148202740f4835501ae0a2a108c09d0515083e2d181a5029216f426981bb0b7e170c2d0802b013a220452085210fa2124c4f98964841b06942df80990b71082e04e89c1036907ee0da828e8357062410b80d703560a320fcc3fb07ee2ae20c7c18f0a56132a0fac42b037907ce3ac8743046200ea0f7c09d037507a604e81be825b06942de40e380620594071812d174e2fba0f1c7cf0b4202520eac16f03a907860da81ba83bf05f423141d982de16f20ebc2930edd04e61028209027202e20eac161037906de0d781b683a308141018843005d028612d80a10435072e0c281b4825f02fc000812f036f063400c402f851e09d4017410f85120a2c42182050412094c69a40f7837a2b9c0df40f1940e264449e81ba81530ef4444408781ee1f22030c71300c20b9c5e886e30d7202a2030c095010e135403040a993e61f443d987bf0f0a083438984e109be03d407881b708b501060208093046602a2065c02501950306060810e8243029c09041c78bd20a5a0e1c01308cd07061e4842080030f2400041bf87c61e8a0dec3dd0f4506ee1ef87a2836b21243d141af881e1e8a0d5c3d50f45027604e87a28147028c3d141a588121e8a0c6c40d0f45060622087a282fb10f43d1416f88061e8a0b5c32f0f45059e19687a282c3207c3d1414986e61e8a065c0cb0c11033e0678924827b0ed41544121812e070a003c0070369046e0cf81f8822b0ef41204111894a2562085c3b502910326064806081f306f404340cf819e00ea06ac5e701a903be142809280e7059c03940e58cd201ba070c1af012903066018094803f) (q (ReplayFast.packedGroup 6 0x1c38d81f30af21b8c35c86d9102a1bc436d888f10ee0a0c3c987af086607cc01c875d0e8e1c4c14a803511be015c486819d06fd00e60f9800305ce16b42d0875b0e221d1414a88df121a027c0ce81f901d900b601180070e3600ac3d7843303e615e401686d88057168c015402f921214ca016c8ab0b4a14ca015c02b004f009c520804302c100ae00181af031a202400c818903ce352c0fd4027800616f452081e902d612fc06b82888047001c4f98022804b1c4c1d987b2804700ac001802304ca034c6634023800e07cc2bc86d90de222ac00b87af0b42019c3ad85c114e9005e00185a3034a052410981ef148100563ae87b30ee60ae403340118006099c16e40099326000a003c7cf0b46000c0b78aa8800b2bcc001c03b0006001c004800501022a4c0f687930af21b6c43b88e50f5d001e004801100d20022000c5e7163e077400040038076000c0048005000e0204008c5e714d9001e0018009000a02042f38b1f027e0774000817e8007004400180090ade001c2bc822916de34ac031805e802300240f6804f00fa005a001c00903da013c0038011027e000c139849113b21eba001c00903da013c003801109e204fc23681f7050616f40c7806500061fcc1f38819004615e434e84c906561b6c371803300321a0435c8139015a01c401c86430ca61ebc216845901220f2a008c781002e0054008882900dd005e0048007027e1eba008c007001204fc0134007800e002400b8025007a00ba003c011000e00240f680050b561d9a00bc0170012009e0f680050f260fa43d74011802e0024012803d03da00140138025001200f40278011005a0a843c2402d809e0024012803d002200b44148054805b005c3d74011809e00940048017007a12c40f685bf000a0f9c1f4802d07ea0fc42de87b30eaa134c24985750dca188436c88ab0dc21a8436d8877111a124c02e8129161e150c28e8237055e0042012c025000e05fa017c8290081001e004800505aa001c0874025801200942f2817f0b7216dc4458ce1017e00ba012c017001207b40028025004f1dfc3d6879100fa0152012c005001207b400b80250926009c02889d90f610146002800903da005c0828024804f001400b800903da009424985750db6223426e40258f661e143cb807b0eb9005e00485e714da00240a584d3163e001401280d50f76145401380410db61b8444688770d42014400b84930a7a07b453581f71686074c475872b10260474092820707ea20f2028c1ed0b4e1f42020c03f0ae9009e3ca879700e60142012c00903da018400a8b1f004e1acc07c80e1008200942498b3f0aea047436d817916c9009e00485e7145100060a585e703da16e44a181a317960a2414782d90002009a00ac00903da00142d38794801307143e7800918c232b427580150b7a0a3c0d7818d1a7901f61f4882880f70fa4414813080f31e541d687b080eb1fdc4ad406f82621d62035c5b9160606da004cc61001202643e785a300a50156488813101dd014e2dc81af13d900a62d08744801f16e42db81af1101002658f87cf18c200242d1800e80131f3c65680290b4605bc0ec8009148212e404e828e801305bc0ec8a4109f2027400482750f5205f4011404f800a1e4a023c5a10f7900a601d8029038a0762014c7cf000a1e043e484d302d200fc2298793074629e436d86e10db221dc35086f10a7614f415b8337039e0d82004c16f0052059c00c8009008702740c8402990c60752007c4f103b100361088880801305840f0400580761e04002800f0e862a4c0048029061624a400684f108da28f406c811d0aee1b6c44788e70edd00360048005001a2a4c00781ed0e8600a449480e3061627cc2bc86db0dca223c310876f052607f40198117077a169c0604029801e0024021802900062062021c069001d00a62368141128a28fa007c7810012003400784fb005203ec2de83e719d2288c047876b0d4a1c0a014c009001e13ec002800d152600a461a80fb01d2158c23789f30af21b6440a85bd128a05940d080b118ba0a3c1538ad115b6168c11285228053002400784fb0259003e00680090132076a004c02903da16ac3b7803b0f76001400480a5001a00a454988cd007e27cc0818679157d002601d87bb0052233401f8005001a27cc5498579009e1d0c3d781ed0db222ac5b0805500de011c2b782d5044e01fc227822302a6056412f85790dca188437186b90c9e1b6445586e10d421b6c44687810e1e010c09180f515d6003c587800905de01d44ad404780de00a4466803f000a00344f98a930af21b6c36c88ab03da011c3a187af0dc61ae44f78b6100aa033c1de815100d6298c36083e7128a014c394406f805201a60f685a70f8d013e027802880a704740ab84570312002c075835d024e022c0b68324809f23343e44047801a0334014404381e60fbc0ab40298f9e32b43e780430f9e00ec2d1800d034a011c029800515260dec2d689f3005215e436d86e30dca223c35c862100d2013c03782a70b4231ac130808d02320a741fe4047877a0e54023807880df0694108807880d300143a14053834a27bc5a68098809f00343d74029834a10ac0dd809d00f1005610580a317b900366058a81017a0014006801505f100863a0822d01ca11d200ac413076a0e441838147028616f4010806b008e) (ReplayFast.packedGroup 5 0x5c00685a318fa005600186930046027444085bd039606da006c02b0012005c2d18021001a288c66c87370e061c7c24c8246801b12944618137036e28fa004c00700121d743898025047600342bc81930db1003600b80e70012001c00b87b30e261d1c51986d90de2005403382a70052069400685bc80531c4c3a38a330db222ac02d875c8013005c0158009005e168c63e8003029e074417a828b001a210c2de8957036d0026003802b0e3600244e385790dc61ae436c88150de21b6c4478a23005e00d42198028806b001c0158038805f00ac004800714461c6c4e385790db222ac00b800309e2168c51f81b7005e00b623681ab02d6070a015cc61002e168c0d28a3e8013005c004800713e600b401a8039086600aa01cc9f303e615e436d8877032d00d60718016805707cc2bc86e30d721b6440a86f10db6223c2d2802980721e4a011c003057e0a2200bca710b4a005c3b785a30043000c15f869312a606d200bccad0f920084023801700060114010801703e6001c40086db111a1b6437887af0926168c011879302b60f9c5a24023800e06940a480670b7a0a9c4a68217077a30740b940218f7600ac00b8021000604045448d35033e0a3c09785a303f50086003802b0f5e168c01a87930e860eb4249880d12b5007e02280028037001c3d74017802e2b7400b8d090036005c2d2874e8037008c4e3800710021b6445580170082008c4e3800710021b6445586f1002e006c03382b90e060ecc48489048037205438581130ed5005e0118007002e1d7438980250e5a1efc0038adf0f661b6445582151209005e00b8d0d002e011c00b8023138e001c40086d91156006c2d087950f622284388401b8046271c00388010db21bc400d80170f5e019c15382891a6a0824025801f085610bc52c81a50b1a06f200fc6d91156168438883b314e9006e3e48023003e314436d888d002e006c3ab875b028a1cd200dc023003e314400b801b0f26011c36d888d00421b6c44785a10e5608bc388401b8046001c00f8c510db6223400b804d0db21bc444789c700ce011c15e82bb0052168400d80b50e55005e00b804f008610dc0284043802e001c011804f003e1c6c2ba86db111e10cc021404f802e10dc01a4017802e168c02780518006014c01381af031a00640c4896b051e0bd4449404f800e005c38d8023003e15d436c88ab0db62234028804f159a1c3437f857f0df901463ab873512261c72027c0750f21010e3d687550f1e1c2c39f822f0e4900d60d28026804700d456e8007004600d438d818b0db222ac020c5a5005d00d6001803504ca008c01581d0806b00b463e802d0046))) (q (ReplayFast.packedGroup 4 0x2d4c1328106800b001c3a18003000a1ab40068a4713e615e436d8877032a2d4c1f387af15f61e4a006c007000a000c5a986ad001a06544f981f307ce15e436d887718a5003600186bb0ade17a416585db0402000c2f4825905961aec2b785db1032036c17f40058016001c006800500d100363d7800d000e1ebc01f81ed13b21e4a005c0070006183c0cd817e80131b64455805a800f1f3c00180170012001c0508009003e001e00385a3002e00546564007803a01640f9802b0016006c00386f5110a26342bc83ad0e45001e00e8c7d003600ac003800b003a168c00783e7036e02040cc85a103e615e437186b90db220543ad87450e561e5424c843308ae116414a806d006e272a007c003003600ac003800b144600740f985a30012005c17385ad0b7a22042d080fd013a1d14395879500f2031c24c898d00661b6c420888f03fe047c0fc869c8017007463e85a30012000c00b8111036e002c252802104e200740f9802b001e1e4c2de83ad110215e407e809d0db602ec063888f006616843a281ff023a05ec0bb82f712c20372010c01d000e055200ec0170b460be42788003004e00b40db400d875a1e4a004c7c90012005c0038003005600341598b2f0436094442181330276168c0b081b7037e06ec1aa8077003a0b2410f400d8012) (q (ReplayFast.packedGroup 2 0x140248009807a1f3a002c0050001001e00085a3000b000c2ff806a800300ec001800703da17a400280090d5a29b400081b0801300340018007000a071c5a985e903da002c0e08013018a030c0f88b2f002208a43ac87af0e1e00240f2400d8006001c00281c710ce09940068689003100360018007000a) (ReplayFast.packedGroup 0 0x188001000e00240018005016605fa002c001000e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h61 h64 h89 h94 h115 h122 h125
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u100 := (R (R (R Z4107 u36 36) u51 51) u115 115)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z1295 u58 58),Z2357,Z3306⟩,⟨Z570,Z1427,Z2579,Z3591⟩,⟨Z781,(R Z1637 u94 94),Z2793,Z4017⟩,⟨Z1032,(R (R Z2140 u41 41) u58 58),Z3084,(R (R Z4096 u51 51) u115 115)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1370 u89 89),Z2377,Z3339⟩,⟨Z619,Z1494,(R u100 Z2687 100),Z3713⟩,⟨Z860,(R u100 (R Z1848 u99 99) 100),Z2835,Z4035⟩,⟨(R u70 Z1089 70),(R u43 Z2224 43),(R u61 (R u57 Z3116 57) 61),Z4133⟩⟩,⟨⟨Z454,Z1388,Z2412,Z3390⟩,⟨(R u70 Z670 70),Z1562,Z2738,Z3776⟩,⟨(R Z895 u66 66),(R u70 Z1944 70),(R Z2884 u64 64),Z4056⟩,⟨(R u71 Z1150 71),(R u100 Z2266 100),(R u61 Z3227 61),Z4150⟩⟩,⟨⟨Z501,Z1410,Z2482,Z3510⟩,⟨(R u71 Z727 71),Z1584,Z2760,Z3862⟩,⟨Z982,(R (R (R Z2033 u8 8) u36 36) u39 39),Z2911,Z4075⟩,⟨Z1194,(R Z2326 u125 125),(R Z3263 u125 125),Z4166⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R Z1320 u89 89) u94 94) u122 122),Z2361,Z3311⟩,⟨Z577,(R (R (R Z1476 u89 89) u94 94) u125 125),(R Z2589 u122 122),Z3613⟩,⟨(R Z789 u72 72),(R u100 Z1731 100),Z2800,Z4023⟩,⟨Z1039,Z2154,Z3096,Z4100⟩⟩,⟨⟨(R u65 Z403 65),Z1375,Z2381,Z3353⟩,⟨(R Z628 u69 69),Z1535,Z2691,Z3722⟩,⟨Z872,Z1880,Z2846,(R (R Z4042 u51 51) u115 115)⟩,⟨(R u70 Z1102 70),(R u43 Z2230 43),(R u61 (R u57 Z3123 57) 61),Z4138⟩⟩,⟨⟨Z463,Z1392,Z2424,Z3427⟩,⟨Z686,Z1566,(R Z2747 u125 125),Z3783⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R u70 Z1950 70),Z2893,Z4060⟩,⟨(R u71 Z1156 71),Z2276,Z3244,(R (R Z4154 u51 51) u115 115)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1414,Z2486,Z3521⟩,⟨Z735,(R Z1609 u64 64),Z2780,Z3868⟩,⟨Z992,(R u100 Z2048 100),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4081⟩,⟨Z1202,Z2330,Z3294,Z1202⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1345 u25 25) u59 59),Z2366,Z3315⟩,⟨(R (R Z601 u5 5) u9 9),(R (R Z1480 u89 89) u125 125),Z2647,Z3619⟩,⟨(R u65 Z824 65),(R u100 Z1836 100),Z2804,Z4027⟩,⟨Z1048,(R Z2164 u122 122),(R Z3100 u122 122),Z4116⟩⟩,⟨⟨(R Z417 u89 89),Z1379,Z2386,Z3376⟩,⟨(R u6 Z647 6),Z1540,Z2700,Z3756⟩,⟨Z878,(R (R Z1900 u69 69) u97 97),(R Z2855 u115 115),Z4046⟩,⟨(R u7 Z1120 7),Z2239,(R (R Z3184 u58 58) u64 64),Z4142⟩⟩,⟨⟨(R Z472 u66 66),Z1402,(R Z2433 u107 107),Z3439⟩,⟨(R u7 Z695 7),Z1571,(R Z2752 u125 125),Z3828⟩,⟨Z935,(R u71 Z1993 71),Z2901,Z4064⟩,⟨Z1174,Z2307,Z3254,Z4158⟩⟩,⟨⟨Z527,Z1418,(R u121 Z2532 121),Z3564⟩,⟨Z752,Z1618,Z2784,Z3880⟩,⟨Z998,(R Z2061 u72 72),(R (R Z3050 u107 107) u115 115),Z4085⟩,⟨(R Z1212 u72 72),Z2334,Z3298,(R Z1212 u72 72)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1355,Z2371,Z3331⟩,⟨Z612,Z1485,Z2665,Z3696⟩,⟨(R u65 Z837 65),(R u100 Z1841 100),Z2810,Z4031⟩,⟨Z1057,(R Z2168 u122 122),(R u61 (R u57 Z3106 57) 61),Z4120⟩⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z1384,(R u43 Z2395 43),Z3384⟩,⟨(R u6 Z653 6),Z1547,Z2730,Z3762⟩,⟨Z886,(R u70 Z1935 70),Z2869,Z4050⟩,⟨(R u71 Z1142 71),Z2262,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4146⟩⟩,⟨⟨(R u43 Z481 43),Z1406,(R Z2458 u64 64),Z3472⟩,⟨(R u71 Z720 71),Z1576,Z2756,Z3858⟩,⟨Z951,(R u71 Z2004 71),Z2907,(R (R Z4071 u51 51) u115 115)⟩,⟨(R Z1186 u8 8),Z2317,(R Z3258 u125 125),Z4162⟩⟩,⟨⟨Z557,Z1422,(R (R Z2564 u34 34) u49 49),Z3572⟩,⟨Z769,Z1623,Z2788,Z3885⟩,⟨Z1002,(R (R Z2112 u97 97) u107 107),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4089⟩,⟨Z1286,Z2341,Z3302,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R Z1317 u89 89) u94 94) u122 122),Z2358,Z3308⟩,⟨Z574,Z1428,Z2583,Z3599⟩,⟨Z784,Z1638,Z2794,Z4018⟩,⟨Z1034,(R (R (R Z2141 u34 34) u41 41) u58 58),Z3085,Z4097⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1371 u89 89),Z2378,Z3341⟩,⟨Z622,Z1505,Z2688,Z3715⟩,⟨Z863,(R u100 (R Z1849 u99 99) 100),Z2836,Z4037⟩,⟨(R u70 Z1093 70),(R u43 Z2226 43),(R u61 (R u57 Z3117 57) 61),(R (R Z4134 u51 51) u115 115)⟩⟩,⟨⟨Z457,Z1389,Z2416,Z3412⟩,⟨(R u70 Z674 70),Z1563,Z2739,Z3778⟩,⟨(R Z896 u66 66),(R u70 Z1946 70),(R Z2885 u64 64),(R (R Z4057 u51 51) u115 115)⟩,⟨(R u71 Z1152 71),(R u100 Z2267 100),(R (R Z3236 u59 59) u64 64),Z4151⟩⟩,⟨⟨Z503,Z1411,Z2483,Z3512⟩,⟨(R u71 Z729 71),Z1585,Z2764,Z3863⟩,⟨Z984,(R (R (R Z2034 u8 8) u36 36) u39 39),(R u121 Z2936 121),Z4076⟩,⟨Z1196,(R Z2327 u125 125),Z3291,Z4167⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z1321 u94 94) u122 122),Z2362,Z3312⟩,⟨Z578,(R (R (R Z1477 u89 89) u94 94) u125 125),(R Z2591 u122 122),Z3614⟩,⟨(R Z790 u72 72),(R u100 Z1733 100),Z2801,Z4024⟩,⟨Z1041,Z2156,Z3097,Z4101⟩⟩,⟨⟨(R u65 Z405 65),Z1376,Z2382,Z3372⟩,⟨(R Z631 u69 69),Z1536,(R u100 Z2692 100),Z3724⟩,⟨Z873,Z1881,Z2847,Z4043⟩,⟨(R Z1105 u94 94),(R u43 Z2233 43),(R u61 (R u57 Z3124 57) 61),Z4139⟩⟩,⟨⟨Z466,Z1393,(R Z2429 u107 107),Z3432⟩,⟨(R u7 Z688 7),Z1567,(R Z2748 u125 125),Z3823⟩,⟨Z925,(R u70 Z1951 70),Z2895,Z4061⟩,⟨Z1158,(R (R Z2298 u37 37) u41 41),Z3245,(R (R Z4155 u51 51) u115 115)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1415,Z2487,Z3524⟩,⟨Z739,(R Z1610 u64 64),Z2781,Z3875⟩,⟨Z994,(R u100 Z2049 100),(R u121 Z3026 121),Z4082⟩,⟨Z1204,Z2331,Z3295,Z1204⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1347 u59 59),Z2367,Z3316⟩,⟨(R (R Z602 u5 5) u9 9),Z1482,Z2658,Z3620⟩,⟨(R u65 Z828 65),(R u100 Z1837 100),Z2805,Z4028⟩,⟨(R Z1051 u69 69),Z2165,(R Z3101 u122 122),(R (R Z4117 u51 51) u115 115)⟩⟩,⟨⟨Z421,Z1380,(R u43 Z2388 43),Z3378⟩,⟨(R u6 Z648 6),Z1541,(R u61 Z2702 61),Z3758⟩,⟨Z880,(R (R Z1901 u69 69) u97 97),(R Z2857 u115 115),Z4047⟩,⟨(R u7 Z1129 7),Z2242,Z3198,Z4143⟩⟩,⟨⟨(R Z473 u66 66),Z1403,Z2435,Z3441⟩,⟨(R u7 Z704 7),Z1572,Z2753,Z3829⟩,⟨(R (R Z947 u67 67) u115 115),(R u71 Z1994 71),Z2902,Z4066⟩,⟨Z1178,Z2309,Z3255,Z4159⟩⟩,⟨⟨Z550,Z1419,(R (R Z2537 u97 97) u115 115),Z3566⟩,⟨Z755,Z1619,Z2785,Z3881⟩,⟨Z999,(R u121 Z2096 121),Z3052,Z4086⟩,⟨(R Z1213 u72 72),Z2335,Z3299,(R Z1213 u72 72)⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u39 39),Z1365,Z2372,Z3333⟩,⟨Z613,Z1488,Z2684,Z3707⟩,⟨(R Z840 u89 89),(R u100 Z1842 100),Z2815,Z4032⟩,⟨(R u6 Z1069 6),(R Z2169 u122 122),(R u61 (R u57 Z3110 57) 61),Z4121⟩⟩,⟨⟨Z450,Z1385,(R u43 Z2401 43),Z3385⟩,⟨(R u70 Z661 70),Z1552,Z2732,Z3763⟩,⟨Z889,(R u70 Z1938 70),(R Z2880 u64 64),Z4052⟩,⟨(R u71 Z1144 71),(R u100 Z2263 100),(R (R Z3208 u94 94) u125 125),(R (R Z4147 u51 51) u115 115)⟩⟩,⟨⟨(R u43 Z484 43),Z1407,(R Z2460 u64 64),Z3491⟩,⟨(R u71 Z721 71),Z1578,Z2757,Z3859⟩,⟨Z973,(R Z2005 u99 99),Z2908,Z4072⟩,⟨Z1190,Z2320,(R Z3259 u125 125),Z4163⟩⟩,⟨⟨Z564,Z1423,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3574⟩,⟨Z771,(R Z1634 u94 94),Z2790,Z3886⟩,⟨Z1003,Z2117,(R (R Z3076 u58 58) u59 59),Z4091⟩,⟨(R (R Z1291 u25 25) u58 58),Z2342,Z3303,(R (R Z1291 u25 25) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z1318 u89 89) u94 94) u122 122),Z2359,Z3309⟩,⟨Z575,(R Z1449 u25 25),Z2586,Z3602⟩,⟨(R Z786 u72 72),(R Z1639 u94 94),Z2796,Z4019⟩,⟨Z1035,Z2150,Z3087,Z4098⟩⟩,⟨⟨(R u65 Z396 65),(R Z1372 u89 89),Z2379,Z3351⟩,⟨Z625,Z1506,(R u100 Z2689 100),Z3716⟩,⟨(R (R Z866 u2 2) u17 17),(R u100 (R Z1850 u99 99) 100),Z2840,Z4040⟩,⟨(R u70 Z1095 70),(R u43 Z2227 43),(R u61 (R u57 Z3118 57) 61),Z4135⟩⟩,⟨⟨Z459,Z1390,Z2418,Z3413⟩,⟨(R u70 Z677 70),Z1564,Z2742,Z3780⟩,⟨(R Z897 u66 66),(R u70 Z1947 70),Z2889,Z4058⟩,⟨(R u71 Z1153 71),(R u100 Z2269 100),Z3242,Z4152⟩⟩,⟨⟨Z506,Z1412,Z2484,Z3515⟩,⟨(R u71 Z730 71),Z1586,Z2765,Z3864⟩,⟨Z985,(R u100 Z2042 100),(R u121 Z2937 121),Z4077⟩,⟨Z1198,(R Z2328 u125 125),Z3292,Z1198⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1322,Z2363,Z3313⟩,⟨Z579,(R (R Z1478 u94 94) u125 125),(R Z2592 u122 122),Z3615⟩,⟨(R Z791 u72 72),Z1736,Z2802,Z4025⟩,⟨Z1043,Z2158,Z3098,Z4114⟩⟩,⟨⟨(R u65 Z409 65),Z1377,(R u43 Z2383 43),Z3373⟩,⟨Z633,Z1537,(R u100 Z2693 100),Z3735⟩,⟨Z875,Z1886,(R Z2853 u115 115),Z4044⟩,⟨Z1110,Z2235,Z3158,Z4140⟩⟩,⟨⟨(R Z468 u66 66),Z1394,(R Z2430 u107 107),Z3434⟩,⟨(R u7 Z691 7),Z1569,(R Z2750 u125 125),Z3825⟩,⟨Z926,Z1952,Z2896,Z4062⟩,⟨Z1163,Z2304,Z3246,(R (R Z4156 u51 51) u115 115)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1416,(R u121 Z2519 121),Z3545⟩,⟨Z746,(R Z1612 u64 64),Z2782,Z3876⟩,⟨Z995,Z2051,(R u121 Z3029 121),Z4083⟩,⟨Z1207,Z2332,Z3296,Z1207⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1353,Z2368,Z3320⟩,⟨Z609,Z1483,Z2660,Z3689⟩,⟨(R u65 Z830 65),(R u100 Z1839 100),Z2806,Z4029⟩,⟨(R Z1053 u69 69),(R Z2166 u122 122),(R Z3102 u122 122),Z4118⟩⟩,⟨⟨Z437,Z1381,(R u43 Z2389 43),Z3380⟩,⟨(R u6 Z650 6),Z1543,Z2727,Z3759⟩,⟨Z882,(R (R Z1903 u69 69) u97 97),Z2859,Z4048⟩,⟨(R u7 Z1130 7),(R u100 Z2260 100),(R (R Z3205 u122 122) u125 125),Z4144⟩⟩,⟨⟨Z474,Z1404,Z2450,Z3446⟩,⟨(R u71 Z714 71),Z1573,Z2754,Z3830⟩,⟨(R (R Z949 u67 67) u115 115),(R u71 Z1999 71),Z2903,Z4069⟩,⟨Z1181,Z2311,Z3256,Z4160⟩⟩,⟨⟨Z553,Z1420,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3569⟩,⟨Z758,Z1620,Z2786,Z3883⟩,⟨Z1000,(R u121 Z2100 121),(R (R (R Z3073 u58 58) u59 59) u64 64),Z4087⟩,⟨(R Z1214 u72 72),Z2336,Z3300,(R Z1214 u72 72)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1366,Z2374,Z3335⟩,⟨Z616,Z1492,(R u100 Z2685 100),Z3708⟩,⟨Z845,(R u100 (R Z1846 u99 99) 100),(R (R Z2832 u39 39) u51 51),Z4033⟩,⟨(R u6 Z1074 6),(R (R u43 (R Z2193 u41 41) 43) u59 59),(R u61 (R u57 Z3111 57) 61),Z4122⟩⟩,⟨⟨Z451,Z1386,Z2410,Z3386⟩,⟨(R u70 Z664 70),Z1553,Z2733,Z3764⟩,⟨(R Z892 u66 66),(R u70 Z1940 70),(R Z2881 u64 64),Z4054⟩,⟨(R u71 Z1146 71),(R u100 Z2264 100),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4148⟩⟩,⟨⟨(R u43 Z493 43),Z1408,(R Z2461 u64 64),Z3501⟩,⟨(R u71 Z723 71),Z1579,Z2758,Z3860⟩,⟨Z977,Z2011,Z2909,Z4073⟩,⟨Z1191,(R Z2323 u125 125),(R Z3260 u125 125),Z4164⟩⟩,⟨⟨Z565,Z1424,(R (R (R Z2566 u34 34) u49 49) u58 58),Z3575⟩,⟨Z777,(R Z1635 u94 94),Z2791,Z4015⟩,⟨Z1004,(R (R (R Z2138 u34 34) u41 41) u58 58),(R (R Z3078 u58 58) u64 64),Z4094⟩,⟨(R (R Z1292 u25 25) u58 58),Z2354,Z3304,(R (R Z1292 u25 25) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R Z1319 u89 89) u122 122),Z2360,Z3310⟩,⟨Z576,Z1468,(R Z2588 u122 122),Z3603⟩,⟨(R Z787 u72 72),(R u100 Z1730 100),Z2797,Z4021⟩,⟨Z1037,Z2152,Z3095,Z4099⟩⟩,⟨⟨(R u65 Z399 65),(R Z1374 u89 89),Z2380,Z3352⟩,⟨(R Z627 u69 69),Z1534,(R u100 Z2690 100),Z3719⟩,⟨(R (R Z868 u2 2) u17 17),(R u100 Z1851 100),Z2841,Z4041⟩,⟨(R u70 Z1099 70),(R u43 Z2229 43),(R u61 (R u57 Z3122 57) 61),Z4136⟩⟩,⟨⟨Z460,Z1391,Z2422,Z3415⟩,⟨(R Z682 u94 94),Z1565,Z2745,Z3782⟩,⟨Z898,(R u70 Z1949 70),Z2890,Z4059⟩,⟨(R u71 Z1155 71),(R Z2272 u107 107),Z3243,(R (R Z4153 u51 51) u115 115)⟩⟩,⟨⟨Z512,Z1413,Z2485,Z3517⟩,⟨(R u71 Z732 71),Z1587,Z2766,Z3866⟩,⟨Z986,(R u100 Z2043 100),(R u121 Z2942 121),Z4079⟩,⟨Z1200,Z2329,Z3293,Z1200⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R Z1344 u25 25) u59 59),Z2365,Z3314⟩,⟨Z580,(R (R (R Z1479 u89 89) u94 94) u125 125),(R Z2593 u122 122),Z3616⟩,⟨(R u65 Z821 65),(R (R Z1744 u66 66) u97 97),Z2803,(R (R Z4026 u51 51) u115 115)⟩,⟨Z1045,Z2161,(R Z3099 u122 122),Z4115⟩⟩,⟨⟨(R u65 Z412 65),Z1378,Z2385,Z3375⟩,⟨(R u6 Z644 6),Z1539,(R Z2695 u115 115),Z3749⟩,⟨Z876,Z1892,(R Z2854 u115 115),Z4045⟩,⟨(R u7 Z1113 7),Z2236,(R u61 Z3167 61),(R (R Z4141 u51 51) u115 115)⟩⟩,⟨⟨(R Z469 u66 66),Z1395,(R Z2431 u107 107),Z3437⟩,⟨(R u7 Z694 7),Z1570,(R Z2751 u125 125),Z3827⟩,⟨Z929,(R u71 Z1988 71),Z2900,Z4063⟩,⟨Z1172,Z2306,Z3247,(R (R Z4157 u51 51) u115 115)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1417,(R u121 Z2523 121),Z3550⟩,⟨Z749,(R Z1613 u64 64),Z2783,Z3879⟩,⟨Z997,(R u100 Z2054 100),(R u121 Z3038 121),(R (R Z4084 u51 51) u115 115)⟩,⟨(R Z1210 u72 72),Z2333,Z3297,(R Z1210 u72 72)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1354,Z2369,Z3328⟩,⟨Z610,Z1484,Z2662,Z3690⟩,⟨(R u65 Z834 65),(R u100 Z1840 100),Z2808,Z4030⟩,⟨(R Z1054 u69 69),(R Z2167 u122 122),(R Z3104 u122 122),Z4119⟩⟩,⟨⟨Z440,Z1382,(R u43 Z2394 43),Z3382⟩,⟨(R u6 Z651 6),Z1544,Z2729,Z3760⟩,⟨Z884,(R u6 Z1920 6),Z2862,Z4049⟩,⟨(R u71 Z1139 71),Z2261,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4145⟩⟩,⟨⟨Z480,Z1405,(R Z2456 u64 64),Z3469⟩,⟨(R u71 Z717 71),Z1575,Z2755,Z3854⟩,⟨(R (R Z950 u67 67) u115 115),(R u71 Z2000 71),Z2906,Z4070⟩,⟨(R Z1184 u8 8),Z2315,Z3257,Z4161⟩⟩,⟨⟨Z554,Z1421,(R (R Z2563 u49 49) u58 58),Z3570⟩,⟨(R Z760 u8 8),Z1622,Z2787,Z3884⟩,⟨Z1001,(R u121 Z2109 121),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4088⟩,⟨Z1269,Z2340,Z3301,Z1269⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z1369 u89 89),Z2376,Z3337⟩,⟨Z618,Z1493,Z2686,Z3710⟩,⟨Z856,(R u100 (R Z1847 u99 99) 100),Z2834,Z4034⟩,⟨(R u70 Z1086 70),Z2223,(R u61 (R u57 Z3112 57) 61),Z4132⟩⟩,⟨⟨Z453,Z1387,Z2411,Z3388⟩,⟨(R u70 Z668 70),Z1561,Z2736,Z3775⟩,⟨(R Z894 u66 66),(R u70 Z1941 70),(R Z2883 u64 64),Z4055⟩,⟨(R u71 Z1148 71),Z2265,Z3211,Z4149⟩⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z1409,Z2480,Z3508⟩,⟨(R u71 Z726 71),Z1581,Z2759,Z3861⟩,⟨Z978,Z2025,Z2910,Z4074⟩,⟨Z1193,(R Z2325 u125 125),(R Z3261 u125 125),Z4165⟩⟩,⟨⟨Z567,Z1426,Z2570,Z3578⟩,⟨Z778,(R Z1636 u94 94),Z2792,Z4016⟩,⟨(R (R Z1027 u5 5) u17 17),(R (R Z2139 u34 34) u41 41),Z3083,Z4095⟩,⟨(R (R Z1293 u25 25) u58 58),Z2356,Z3305,(R (R Z1293 u25 25) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
