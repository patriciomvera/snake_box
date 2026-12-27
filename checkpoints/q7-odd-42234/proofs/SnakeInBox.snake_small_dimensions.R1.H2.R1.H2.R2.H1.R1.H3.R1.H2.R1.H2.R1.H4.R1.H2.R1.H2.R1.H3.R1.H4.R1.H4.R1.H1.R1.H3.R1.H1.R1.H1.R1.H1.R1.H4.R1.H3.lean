import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 66524279136281) (lf 53332690001951) (lf 3342691)) (node (lf 46732801187861) (lf 106115691405495) (lf 16712016103) (lf 14630469637)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 132507192107217) (lf 17046839422)) (node (lf 1053944579064422562) (lf 120960776315028) (lf 3383707) (lf 138551351017536))) (node (node (lf 1122437) (lf 136902151184565) (lf 6778806339) (lf 3285391)) (node (lf 30238247673875) (lf 869299194305118384) (lf 59930564976683) (lf 1187975)) (node (lf 11208532131) (lf 1053962173398221003) (lf 16711876792) (lf 102266661453876)) (node (lf 16040452263) (lf 122060220711062) (lf 3522851) (lf 126458065109076))) (node (node (lf 1417361) (lf 11584834533905444192282) (lf 129757943210148) (lf 3219847)) (node (lf 7896026205551489900678) (lf 97926681079912863791333380) (lf 139104127639781) (lf 1106016)) (node (lf 56628540203047) (lf 14027448519) (lf 8389501021) (lf 116560447045686)) (node (lf 1482805) (lf 51133398278171) (lf 3440955) (lf 16107913306))) (node (node (lf 1695903) (lf 139101174472885) (lf 1071984270166769830) (lf 10200743941)) (node (lf 50031738724379) (lf 56629748359235) (lf 69826438324327) (lf 13422960712)) (node (lf 15637815463) (lf 5704933443) (lf 8523620417) (lf 126456320278586)) (node (lf 31339772698647) (lf 68725718605901) (lf 3473749) (lf 139653278580836)))) (node (node (node (lf 1204359) (lf 106115288719541) (lf 69825364451407) (lf 3457381)) (node (lf 99516339626131) (lf 140200686117047) (lf 16175145189) (lf 15301640197)) (node (lf 12819095703) (lf 114912455614661) (lf 1085498367650955440) (lf 109961363914776)) (node (lf 15906218149) (lf 1540282755446358086) (lf 3260685) (lf 13422559304))) (node (node (lf 73735) (lf 12953526425) (lf 6913024035) (lf 3424627)) (node (lf 47832446984211) (lf 869298094524989600) (lf 13355938164155175485482) (lf 12214255623)) (node (lf 55528894341157) (lf 14027432139) (lf 2089213) (lf 117659824472116)) (node (lf 132504104607919) (lf 136903762043081) (lf 3375413) (lf 139652204838996))) (node (node (lf 1417373) (lf 68723839311931) (lf 1892455) (lf 3441021)) (node (lf 10330428896601853558792) (lf 125908377182403) (lf 132507057823949) (lf 1966087)) (node (lf 15503515811) (lf 14966972619) (lf 139104060407996) (lf 126456051843126)) (node (lf 11363464596172608782372) (lf 12765570287955625000986) (lf 3309887) (lf 15301640288))) (node (node (lf 1319057) (lf 9298010295745849426076) (lf 66527500755045) (lf 12214255621)) (node (lf 102814874558611) (lf 56630687948871) (lf 69826438324271) (lf 786449)) (node (lf 15637880997) (lf 5839151123) (lf 8120967233) (lf 138550948364346)) (node (lf 105015642742935) (lf 53332555767837) (lf 3408215) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 12953526455) (lf 1004422578034032798) (lf 3424615)) (node (lf 117108525703317) (lf 140200551833775) (lf 136905372803273) (lf 1966085)) (node (lf 106113677910173) (lf 7969930299079227113608) (lf 679987) (lf 125354526933016)) (node (lf 7449468967) (lf 1540282755446259734) (lf 3244303) (lf 16107765832))) (node (node (lf 1122439) (lf 1531963) (lf 1876069) (lf 3252619)) (node (lf 118207768879251) (lf 111063963566275) (lf 59930565189709) (lf 13422362631)) (node (lf 125905692565667) (lf 15906513101) (lf 2089195) (lf 126455917625396)) (node (lf 16174817457) (lf 119311307448473) (lf 3522869) (lf 126458199326806))) (node (node (lf 9961593105864873607174) (lf 68723570810925) (lf 13208364209916567371814) (lf 3359103)) (node (lf 119307280507029) (lf 125908377247941) (lf 139104127590605) (lf 16912449543)) (node (lf 127005338427555) (lf 16040845519) (lf 17114718399) (lf 138550679928886)) (node (lf 11363464596172608667668) (lf 1810525) (lf 3342661) (lf 16643981408))) (node (node (lf 1812111379) (lf 69823350956087) (lf 132506789404901) (lf 12885426181)) (node (lf 14832345243) (lf 118211393167559) (lf 132507192058063) (lf 15704662122)) (node (lf 1044936279761125512) (lf 51132995625029) (lf 3219847) (lf 117660629778496)) (node (lf 855785096552431766) (lf 995415378645057692) (lf 3539287) (lf 138554169589866)))) (node (node (node (lf 73733) (lf 16711622839) (lf 6510338129) (lf 3359083)) (node (lf 7822122132367603810436) (lf 106115691421857) (lf 1925227) (lf 16912449541)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 206716307046456) (lf 136349643374616)) (node (lf 16040468655) (lf 122060287959238) (lf 3408153) (lf 117661971955796))) (node (node (lf 13490135177) (lf 32439015923739) (lf 13134568226422340206628) (lf 3473785)) (node (lf 100615985488019) (lf 55531042021443) (lf 68726792429645) (lf 14362402902)) (node (lf 15369412773) (lf 1695823) (lf 1925307) (lf 138550545711156)) (node (lf 3557187603) (lf 1117012018962432152) (lf 3506487) (lf 139652339056726))) (node (node (lf 1302663) (lf 106115557187741) (lf 131407277777095) (lf 3506559)) (node (lf 6789122479188201341064) (lf 8412670172896167501956) (lf 8855504637150434525356) (lf 12080783412)) (node (lf 11879637157) (lf 941365585509941392) (lf 8523849825) (lf 116560715481146)) (node (lf 101167217803412) (lf 53332555816989) (lf 3490125) (lf 128658162139236))) (node (node (lf 29138736029715) (lf 69823216705583) (lf 136905372803303) (lf 14227767301)) (node (lf 12684861589) (lf 127008023044291) (lf 140203773452495) (lf 16644186232)) (node (lf 58827831894059) (lf 12544200348022960848916) (lf 3449251) (lf 126456722931776)) (node (lf 31339772813337) (lf 53332690034767) (lf 3490139) (lf 17047617662))))) (node (node (node (node (lf 1204357) (lf 35737953542169) (lf 52232909938767) (lf 3375461)) (node (lf 83417800140907063963435012) (lf 140200686117051) (lf 15638257865) (lf 14630821978)) (node (lf 12819112095) (lf 1646665) (lf 1085498367919587504) (lf 98966247473176)) (node (lf 7315365933) (lf 118761551593620) (lf 3178765) (lf 139650862661696))) (node (node (lf 1220741) (lf 12416622745) (lf 6778806307) (lf 3482023)) (node (lf 30238650343447) (lf 869299194305118368) (lf 13355938164705535475786) (lf 10200743943)) (node (lf 93469629776035) (lf 1679437) (lf 136904768684216) (lf 105565196386356)) (node (lf 16040583343) (lf 119311441764553) (lf 3227941) (lf 16107864148))) (node (node (lf 1679505) (lf 855787295844155546) (lf 127558718357668) (lf 3375485)) (node (lf 7896026205551422750854) (lf 112713432342723) (lf 139104127639757) (lf 15301640199)) (node (lf 10846928735012479320070) (lf 14966989007) (lf 1711436585126035516) (lf 117659958689846)) (node (lf 31339638579237) (lf 52232909905947) (lf 3506491) (lf 136354072559706))) (node (node (lf 1695919) (lf 139101174472877) (lf 127558852591782) (lf 10201636888)) (node (lf 50031738740763) (lf 56630151028807) (lf 61030076833871) (lf 14228267092)) (node (lf 15637880999) (lf 5704933395) (lf 8389599329) (lf 128655343566906)) (node (lf 11437260579666835947558) (lf 68725718605853) (lf 3490133) (lf 128658296356966)))) (node (node (node (lf 1335431) (lf 12416639157) (lf 140202699579599) (lf 3506533)) (node (lf 117108525670547) (lf 140200686117039) (lf 136904835899593) (lf 15301910628)) (node (lf 14966579351) (lf 119311039013063) (lf 1085497268139327664) (lf 116558433779736)) (node (lf 15906349229) (lf 12617996332616565440534) (lf 3326221) (lf 125357748158536))) (node (node (lf 188423) (lf 16711688377) (lf 7181459523) (lf 3473779)) (node (lf 47832447049751) (lf 6644392003) (lf 15906726059) (lf 12482723847)) (node (lf 10773132750418740527108) (lf 15906480331) (lf 2072811) (lf 119858847760436)) (node (lf 12953460909) (lf 119311441666201) (lf 3391797) (lf 119861129461846))) (node (node (lf 1679517) (lf 33539064504349) (lf 57731273482311) (lf 3473789)) (node (lf 10330428900450345598984) (lf 117111747322053) (lf 132507057823917) (lf 1966215)) (node (lf 12282355879) (lf 16040714443) (lf 2089087) (lf 128655075131446)) (node (lf 11363464596172608782356) (lf 12765570287955624935450) (lf 3350935) (lf 15435874400))) (node (node (lf 1450129) (lf 1564735) (lf 57731273498697) (lf 12214902838)) (node (lf 1286173) (lf 113812943986883) (lf 132507192090855) (lf 1187936)) (node (lf 828759099600830600) (lf 6107586627) (lf 3162371) (lf 139650460008506)) (node (lf 104465954168998) (lf 121510733455517) (lf 3424599) (lf 139653412798566)))) (node (node (node (lf 1597603) (lf 106115288719513) (lf 1144036915530088606) (lf 3457383)) (node (lf 117110136316053) (lf 140200551833759) (lf 16712081641) (lf 1966213)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 203416228479026) (lf 126454038577176)) (node (lf 7449600047) (lf 12617996332616565440534) (lf 3293455) (lf 136352864600136))) (node (node (lf 1237127) (lf 33539064487963) (lf 59930162520101) (lf 3375481)) (node (lf 100615985504407) (lf 1613893) (lf 59930565189677) (lf 14227767303)) (node (lf 125906229436579) (lf 14832738501) (lf 2089179) (lf 128654940913716)) (node (lf 3691421747) (lf 136903762026649) (lf 3359031) (lf 16107880534))) (node (node (lf 1302673) (lf 68723570810909) (lf 13208337187768711561254) (lf 3383707)) (node (lf 119307817394327) (lf 7822338331541218279556) (lf 139104127590573) (lf 16912539772)) (node (lf 127005875298467) (lf 114912858317001) (lf 17114587327) (lf 139650191573046)) (node (lf 103915996881045) (lf 53332555817045) (lf 3408201) (lf 16912449632))) (node (node (lf 10134659219) (lf 34638576148527) (lf 136904835916005) (lf 12885991488)) (node (lf 10805813397) (lf 127007486189767) (lf 132507192058031) (lf 1966097)) (node (lf 1044936280432230536) (lf 1531274456545771588) (lf 3227907) (lf 119859653066816)) (node (lf 104465886920854) (lf 1135028616763637916) (lf 3359067) (lf 139653681234026)))) (node (node (node (lf 172037) (lf 136901614297241) (lf 6510223393) (lf 3391851)) (node (lf 7822230220957683957892) (lf 106115691389089) (lf 61030211084387) (lf 16912523388)) (node (lf 6644080675) (lf 58829979623499) (lf 136904835801273) (lf 138548666662936)) (node (lf 11745452199) (lf 122060287959190) (lf 3473689) (lf 119860995244116))) (node (node (lf 7379382255801213173892) (lf 11584834534455804051498) (lf 13134550210374361710628) (lf 3506553)) (node (lf 118209782145171) (lf 55530505183301) (lf 68726792429613) (lf 14630469639)) (node (lf 8412526040113556504708) (lf 7449731147) (lf 1794235) (lf 139650057355316)) (node (lf 3959873587) (lf 1117012018828214424) (lf 3522871) (lf 14630518874))) (node (node (lf 1433735) (lf 139101174472891) (lf 131407143297191) (lf 1089543)) (node (lf 7969822186296669536392) (lf 1630279) (lf 9298240007368015970476) (lf 12483436602)) (node (lf 12416508069) (lf 1080978823360118928) (lf 8523849793) (lf 117660227125306)) (node (lf 103366241058964) (lf 51133398294605) (lf 3375445) (lf 16107995236))) (node (node (lf 46732801122323) (lf 69823216705567) (lf 132506789404873) (lf 14228168788)) (node (lf 14832345237) (lf 127008023109831) (lf 140203773452463) (lf 16912449553)) (node (lf 58827831861283) (lf 1531274456545656852) (lf 3482023) (lf 128655746220096)) (node (lf 66524279136309) (lf 69825498701915) (lf 3539291) (lf 138555109113976))))) (node (node (node (node (lf 1335429) (lf 66524816023605) (lf 69825364451415) (lf 3391845)) (node (lf 99516071190675) (lf 106115691372719) (lf 136905372803301) (lf 786437)) (node (lf 14966595743) (lf 12101532526851584983048) (lf 8892402629997261095088) (lf 100065759117336)) (node (lf 11879686309) (lf 120960574849172) (lf 3195149) (lf 116561655005256))) (node (node (lf 1351813) (lf 16711622837) (lf 7181492323) (lf 3359091)) (node (lf 47830836387863) (lf 869299194305052832) (lf 13355938164705535475754) (lf 12080021511)) (node (lf 1351717) (lf 6241755211) (lf 136904768684216) (lf 109963242962996)) (node (lf 12953460911) (lf 136903762043093) (lf 3227943) (lf 136353669906516))) (node (node (lf 1286277) (lf 1548349) (lf 129757741613220) (lf 3391869)) (node (lf 1253401) (lf 117111478853827) (lf 139104127639725) (lf 15435874311)) (node (lf 11745419427) (lf 16040730831) (lf 16980484317) (lf 12214599734)) (node (lf 31339638579221) (lf 50033349713947) (lf 3522875) (lf 138553095848026))) (node (node (lf 927837191354318982) (lf 139101174472861) (lf 130857387475110) (lf 12080021509)) (node (lf 50031738707987) (lf 56630687899719) (lf 61030076833839) (lf 14362484822)) (node (lf 12416589989) (lf 6107619411) (lf 8389599297) (lf 16107651130)) (node (lf 11437260579666835947542) (lf 53332555767885) (lf 3539285) (lf 16108011622)))) (node (node (node (lf 1597575) (lf 101717107974297) (lf 140202699579551) (lf 3359079)) (node (lf 117110136283283) (lf 140200686117023) (lf 16712016101) (lf 15435874309)) (node (lf 14966841503) (lf 128107668906183) (lf 811091) (lf 119856968712216)) (node (lf 8707709976289488486564) (lf 1540282755446358038) (lf 3162383) (lf 126457259802696))) (node (node (lf 319495) (lf 136902151184537) (lf 7181459491) (lf 3506547)) (node (lf 87421443301523) (lf 97322144410151951708749891) (lf 1941613) (lf 12885426183)) (node (lf 12148056227) (lf 14027432133) (lf 2072795) (lf 12080382004)) (node (lf 16174686381) (lf 136903762043033) (lf 3424565) (lf 14362083414))) (node (node (lf 1679533) (lf 68723570860085) (lf 57731273252903) (lf 3506557)) (node (lf 10330428900450345582600) (lf 125907840344261) (lf 139104396091597) (lf 16643981319)) (node (lf 15503581351) (lf 14966972615) (lf 1720444884026638398) (lf 16107618358)) (node (lf 11363446580124630417428) (lf 12765570287405265141786) (lf 3547567) (lf 15704342624))) (node (node (lf 1712273) (lf 35738356244535) (lf 66527500755017) (lf 12482723845)) (node (lf 1946378261) (lf 118210990497987) (lf 140203907735787) (lf 15302008932)) (node (lf 1044936280432230564) (lf 6107586579) (lf 3187075) (lf 109964048269376)) (node (lf 104465954168982) (lf 139103053717709) (lf 3473751) (lf 16108044394)))) (node (node (node (lf 873787397950718084) (lf 136902151184567) (lf 1144036915530023070) (lf 3506535)) (node (lf 117110136348821) (lf 9371806279240076607646) (lf 16175145161) (lf 16643981317)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 2039929) (lf 128653061865496)) (node (lf 11879702695) (lf 122610110881943) (lf 3178773) (lf 138551887888456))) (node (node (lf 1368199) (lf 34638576115755) (lf 57731139018789) (lf 3408249)) (node (lf 118208171548823) (lf 55530236715075) (lf 68726792478797) (lf 14228185172)) (node (lf 12148121765) (lf 15906480325) (lf 2089147) (lf 16107601972)) (node (lf 3959857203) (lf 136903761928345) (lf 3408183) (lf 136353804124246))) (node (node (lf 1433745) (lf 95509714830349899919622172) (lf 13208364209916567142438) (lf 3408255)) (node (lf 101715631349909) (lf 8412634141899923931268) (lf 9298240007368016167116) (lf 17046683655)) (node (lf 127005875364007) (lf 132505178595529) (lf 140203706269886) (lf 105565599039546)) (node (lf 103366442524836) (lf 53332555817037) (lf 3457353) (lf 17046683744))) (node (node (lf 84672462880915) (lf 34638576148511) (lf 128108608659657) (lf 13422362629)) (node (lf 12684894365) (lf 127008023060679) (lf 140203907735759) (lf 1966225)) (node (lf 1044936280432214152) (lf 1531274456545771540) (lf 3326211) (lf 12885688384)) (node (lf 1515577) (lf 1826911) (lf 3391835) (lf 16644964472)))) (node (node (node (lf 303109) (lf 12953526453) (lf 6913040483) (lf 3441003)) (node (lf 7822230220957885309060) (lf 106115691323553) (lf 61030211084363) (lf 17046683653)) (node (lf 3422871587) (lf 58829979639883) (lf 16712007896) (lf 139648178307096)) (node (lf 16040452267) (lf 118761685827734) (lf 3490073) (lf 14227865684))) (node (node (lf 9887797121271134814212) (lf 11584834534455804051482) (lf 13134568224772871192612) (lf 3539321)) (node (lf 118209782210711) (lf 55531042054213) (lf 132507057873125) (lf 14630838362)) (node (lf 1368103) (lf 6375989319) (lf 1144052859522465978) (lf 102266795671606)) (node (lf 3959840803) (lf 1794139) (lf 3359035) (lf 125358956118106))) (node (node (lf 1695879) (lf 106115557138605) (lf 130857454854342) (lf 1089553)) (node (lf 7969822190145161576584) (lf 43435608825923) (lf 9298226494919463764140) (lf 12885426193)) (node (lf 11208532105) (lf 5839167571) (lf 8523817057) (lf 12483035194)) (node (lf 846777897163456660) (lf 68725718605909) (lf 3391829) (lf 136354743648356))) (node (node (lf 29139004497941) (lf 69823216672799) (lf 16175145191) (lf 14362001413)) (node (lf 14832607389) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 16912621692)) (node (lf 10994736874783114616866) (lf 119311307415701) (lf 3514795) (lf 16107700288)) (node (lf 35737953558553) (lf 53332690034719) (lf 3318163) (lf 139654620758136))))) (node (node (node (node (lf 1597573) (lf 66524279119897) (lf 52232909938719) (lf 3424613)) (node (lf 117108257235091) (lf 106115691372703) (lf 132506789388489) (lf 1089632)) (node (lf 12819095707) (lf 12101532530700077006856) (lf 1085498367919390896) (lf 105563317338136)) (node (lf 12684992677) (lf 1761367) (lf 3244301) (lf 117661166649416))) (node (node (lf 1613957) (lf 136901614280857) (lf 6913024067) (lf 3391859)) (node (lf 47832447000599) (lf 869299194036617376) (lf 13355929156955920744490) (lf 12080701492)) (node (lf 55528894275619) (lf 100344827939109294114947140) (lf 136904768684216) (lf 116560312827956)) (node (lf 16174686383) (lf 119311441764505) (lf 3162411) (lf 138552693194836))) (node (node (lf 1679493) (lf 35738222026805) (lf 1062977070777794724) (lf 3416479)) (node (lf 10330428900450345598996) (lf 125907571876035) (lf 139104396091621) (lf 15704342535)) (node (lf 12282290339) (lf 13893198023) (lf 16980353213) (lf 125356540198966)) (node (lf 31339638464533) (lf 12765570287955625001034) (lf 3277117) (lf 139652607492186))) (node (node (lf 1187977) (lf 9298023808194401632412) (lf 1908841) (lf 12080685108)) (node (lf 87421711769747) (lf 56630687883331) (lf 69826438324303) (lf 14630920282)) (node (lf 15637815461) (lf 5839151171) (lf 8389402689) (lf 136351925076026)) (node (lf 11437233557518980268054) (lf 68725987057749) (lf 3359063) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 136901614297269) (lf 1144036915530088654) (lf 3408231)) (node (lf 99516339658901) (lf 105015911309471) (lf 15638241481) (lf 15436128358)) (node (lf 53330676293657) (lf 119311039013061) (lf 811059) (lf 10201333784)) (node (lf 4228243499) (lf 1540278906820018198) (lf 3211535) (lf 128656283091016))) (node (node (lf 581639) (lf 16711622809) (lf 106993846205060452603936802) (lf 3539315)) (node (lf 100615582834835) (lf 13356277955) (lf 68726792478821) (lf 12886007872)) (node (lf 15369281699) (lf 14832771277) (lf 2072763) (lf 125356405981236)) (node (lf 132504104607917) (lf 136903762026697) (lf 3506485) (lf 125358687682646))) (node (node (lf 918828892453732484) (lf 68723839311925) (lf 13208364209916567371846) (lf 3539325)) (node (lf 88520954929301) (lf 125908377215173) (lf 139104396091565) (lf 16644104312)) (node (lf 15503646887) (lf 16040714439) (lf 17114718431) (lf 136351656640566)) (node (lf 11363464594523139899412) (lf 999920078253801626) (lf 3424579) (lf 1966176))) (node (node (lf 1543675923) (lf 69823350956091) (lf 66527500738633) (lf 12483338298)) (node (lf 6241361941) (lf 127007083520195) (lf 140203907735783) (lf 15436226662)) (node (lf 1044931881714614408) (lf 1744981) (lf 3195139) (lf 116561118134336)) (node (lf 101167352037526) (lf 139103053717661) (lf 3490135) (lf 136355146301546)))) (node (node (node (lf 1089541) (lf 12416639129) (lf 1144036915261587614) (lf 3539303)) (node (lf 6641530511650192507012) (lf 1581121) (lf 16712016073) (lf 16644087928)) (node (lf 725166411895472272) (lf 8560262142083443769480) (lf 8121032761) (lf 16107372568)) (node (lf 12819243183) (lf 122609976533143) (lf 3375385) (lf 139651399532616))) (node (node (lf 1630343) (lf 34638576050203) (lf 13134568226422340206660) (lf 3449251)) (node (lf 118209782161559) (lf 55530505150531) (lf 68726792478765) (lf 14362001415)) (node (lf 15369347237) (lf 15906611405) (lf 1925339) (lf 136351522422836)) (node (lf 3557187619) (lf 977398781112287384) (lf 3424567) (lf 138552827412566))) (node (node (lf 1695889) (lf 106115557187757) (lf 13208364209366475784230) (lf 3441023)) (node (lf 119307817394325) (lf 8412670172895966150788) (lf 9298240007368016167084) (lf 17046757502)) (node (lf 8486322024707295297670) (lf 132505178579145) (lf 8523849849) (lf 109963645616186)) (node (lf 103366442524820) (lf 68725987057755) (lf 3490121) (lf 126459138850916))) (node (node (lf 1220629) (lf 69823216705591) (lf 15638257893) (lf 13422862408)) (node (lf 14832378013) (lf 127007486173379) (lf 140203907735727) (lf 16643981329)) (node (lf 58827831877675) (lf 1531270608053633044) (lf 3416479) (lf 125357211287616)) (node (lf 35737953558581) (lf 53332690034775) (lf 3440987) (lf 16913399932)))) (node (node (node (lf 565253) (lf 106115288703129) (lf 7181475939) (lf 3457387)) (node (lf 1237015) (lf 7121298999747529801888) (lf 61030211084331) (lf 17046741118)) (node (lf 87650737709102135901454371) (lf 58829979607107) (lf 16712007864) (lf 100067638165556)) (node (lf 12819226791) (lf 999917878962077846) (lf 3522841) (lf 125358553464916))) (node (node (lf 1286289) (lf 11584825526706189451290) (lf 129757943210180) (lf 3187075)) (node (lf 6715326495144419672198) (lf 55531042086981) (lf 139104396091627) (lf 786439)) (node (lf 56628540137507) (lf 14027448523) (lf 2072701) (lf 105565330604086)) (node (lf 3959840787) (lf 51133398278219) (lf 3391803) (lf 128657491050586))) (node (node (lf 1433759) (lf 106115557138589) (lf 130857454854310) (lf 1187973)) (node (lf 7969822190145161560200) (lf 47833655337027) (lf 1957999) (lf 12886089792)) (node (lf 12416589991) (lf 6107603027) (lf 8523817025) (lf 125356808634426)) (node (lf 1499191) (lf 51133398294557) (lf 3424597) (lf 138553766936676))) (node (node (lf 46732801155093) (lf 96114251527134608588390430) (lf 136904835915977) (lf 14362386518)) (node (lf 1302559) (lf 8486430125394151096454) (lf 9372022478413690945710) (lf 17046683665)) (node (lf 1053937981860438178) (lf 120960776315076) (lf 3547567) (lf 136352327729216)) (node (lf 66524816023607) (lf 69825498701911) (lf 3514795) (lf 139654889193596))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be41d783a50dc21b941b283f70a521bd428d84790a8a142a28dc70100da01ac37782e5071217b42f786230bfe184c32c851b1226141c24284bf0dda1bc420e88f28a371c04036806b00d2015402b84df09fe153425f856104d6142c36f851b054d248e1b283f7120524862ae86f8923f0d94481491d842a0a9a48dc5590dd52466249851c922f10942274915816e19f2489c06d00d61422488c3a90a45243e03f81cc921b195c2dbc6370b6d242e32b86118c6e1842464c07f11921462484c5ef0bfe16e2483c5e90c8e189a482c35d05ca0af41c4881706e517762ee88f89207029c1c648ff91fe072a480c35d06e523fe2e985a891fb13fc28348fb91c21be247cc35d06e923de31a851891eb11a4403c513100e1462479c46708f223cc377415382a61192472c8e50dd523ce17284e1089d22de45b854291e3138422848ef84120aa215dc2bb086d23b61b3856a91d714cc38048e9814e09b40f248e785660e12472c55d11c714a438048e18ac61baa46fc36106c6205246ec41f09620afc21b48db88f2147a2d9c5b30ca6165a320c1bb0a2515be320856e8b0b161402848d9814e0e3a46bc1b303c92356112817491a701f40e548d1813e0e822c1c5830079233e27786f4919b0d74433c07f06e915b643384368ad715b42b548cb85ca0e22464c63b10d20dd2463c07f0395219615e843710ca0dca462c17702f60f241e380e101ca0c7c18d88148b1f02dc2c748a98422227e0a7817290e30994438489386620cb421f487789e6054422f4873842207aa332c2fb0cc921be279850889bb0104021806d09ba142a436c1b3036a1cf429a875290af14a429687fd07f61f0a428c10102120a9241ec4f506aa1422346c26103ad1a26179845c8d0313bc22e467d874e0e7233cc47b08bd19c60d8847d0a1519b60d882a08cd305140b8466589e21172306c13d08c9182642d86348bd7089c290457b90b60dea066c695019a19842f5867d045e147c290857b0766224a2f5c0cd0cc20eb429080cd045e19822f3c6370bd5177640b83888ba7194c2f3457b8bc215ec30485d28bab183430145d38d22119c23c84850b7b1a3442886888b3704e42ccc4890881106e172844e819b033434a841b10e515f610e8878883703344544307843a21da066c86d01990746126823c819b0c1c0538669013e21bc42b801b003203342cd857b0baa20f433281d10836091c336457786ca0fdc1e4441b849e0742183c86d0cfa227c34283a50cf20ea433a88c50ce2007c00d80190b321a0420d837b0bba178c2bb857d0ba616bc18384670a3e16f410a82210cd206cc3324599803e006c00c8598913f227c4518670913f027c44f867c918b007c00d8019021e166606685990aee17741bd868187ce0f4c3408698913f006c00c889f0af6166c42b80cc913f1474233839d05b6007c00c85d5060a227c33a48c3855e0bfa460c4c9009d22fe3288602917b219c41b4851803e007442848bb859e10fa45cc4cd0a15229626688a4909f0a2443d45798af216b2336c84f0cd922de2bc85de916b10742294893912619e2459c28103d922560a7845e907b007c00c883d041e147c2338497112a19d2458c2f508b9074600e801b003203340e885ab0b3122be0cf806490db07d443644098812139c2a6487390e61a72456c2210a4116ae32385aa8b7b007400d85bc915322a434a48ab88da1462454c55d0d09229e1d488988c0b191c30248a5899e013a451c22b0a4116762ff859c9143124428e489f8a3a1244348489d89c2115a44dc2cb06fd226624b851c912f125c42c46818a5a1a02449c01f0036224a44ac30505ca053c346489386ba0dda448c5130b52194c31244d389a6013a447c48110b921ce342856310e519163238644911b0e94290488b841e1482444c215051207b2443c14f03dd22161d2851c9107119c28f488188e6148a43fc48110fb089428f486d90da147a43dc20903d921e60d882a690ef06c415445b189be117a2bfc57f0b6121d611581b102e521ce294869890e3098c027486f8ce2211c436c4930d2121ae1bb88698afa178a21dc43b10cf0ddc432c6090c461782431c1cd10c3178c42fc5ff0b5d2176115851e90b7191c2ee4859844a148a42bc10f0d091946329865090ab04e40ea485385c6113a428c41d0875213e29786988b4b18c42d24847842a147a2dec8470a3d16062c085bc909b007400d81cc90970854290483f85ea20fa424c2cf0631211e11081cd0cc9175e2be85d6908b0ea428e48438442147a420c4250a2520fe1d1839c907b083c0f7483b88f2147241cc1b5049a0722306c6530c1920de15e843a906b107421c483384ba013a418c35f0a2520be1d2839a905b110c22083350996013a414c34f105120ae0a4848108c5186632986189053068c0324827883e12a2412c0ab0152207a411c70f00fe1cb2410c6230c25207e09f81411017202c000481d8af6182240dc0a703c9206615e8372902f179c2c085da9027000409488128b1f0eac1ce45858b1e15c601e85710b0915ae2b58000902b0004409c03d0ad618fc2c148118ca616ca262c4c50986013a407c2f50731203615e8788901701442b786410b1d20262c780508af315e432448078c4a194c3194805842e0372401c0b707390816102873e900307fc39f82050e3d07fe0fd81ff0e45) (ReplayFast.packedGroup 6 0x3ba469c1b50496234a4e7c27b04f220224c7c1bb131d273619483588db31b64004800d001617d23cdc3e70f350aae19d82ab1015272e00585fc80df01bc1b4838c939313843f349c7859e111a2d7c5af0b3a03224e2c2cf06fd073e04081ce80f70d8c03d83748c570ed43154525892214924e1c41f0e650c1615e8304938311ec45849b187fe26c24dfc4e10f9926f624887f693770d743dc49b98f0609b43a949b7883e162c301843892fb0eb44be48f1875223c233fc67f0d9e198a4dac68b098e1a4a4d9c4850a3d26c61ae838c935f0d742c94105820a0a924d6c00d001200d24d5c471088126a6275845c90c701fc431886686c30d841b1856a8d9f0eb4367481986be0f4c40c49a786da15ca4d2c3a7134702dc1cd49a18856267e1b585f2933b0e9c1bf499b824a11024ccc89306b1265e05b81ec932b0db41b580e31015264e03f83d306e926461728790931f09dc0f2498d869e0bf24c5c9030e99262629587ec930f11cc22e4985890a11024c1c34106b1260613d82790b0925fe1d9897d8436148240ac0e5102924f61d986ce925f0ebc478c47f0a39215e29587f28f7f1f243d783f70f791b9e373800d0012002c2e546d7858200042e846d3836a17ca367c22d0a411b2e2e68619118a1292360c5290e711af639583f70e511ae635c86bd0f7610143d646bd87f60ffc3d546b98faa1ee41fb87c68d6b215c3e846af8376078a353c7d107ae1f0a350c343069a0c5a34dc09504be075a341c0a70721199e082811682a30544232465f88f611721a4c34d06920ac2022c047008a0fcc49740c182160302329c42511e1191e3e683d70f7d18fe13782770e7d18de20f843688271fb425787da881f104c030840e8c630e0c07d837e8c5f02ec0f6462d806e00d4232462b88fe148a00ac693002918a633f862a8c4b19ec31446218ce61892300c69b0c4117fe34386008bfb1a5c2ff45f98d3e17f22fac6670bf1172e34185f480cb197c2e54031804200c201dc0210075003600680648017002c03240098012019200ac6cb002918ae35c80148c531ad400a46258d5e0052310c6d30029180636080148bff1b3c00a45fd8dae00522fcc6a7002917d635e80148b971a8400a405b80b6005202cc059002900de01b8014806b00d400a40318062005202ec05d002900ce0198014807b172c01e40018b960002028c5fd00a115d631085748ae718c42b945a38c62168a2d3c63f0b4d164e31b8592855b18dc15645f38c8e24f22f7c6470be916fe32385be8b17194c2c545cd8ca617ca08fc5cd023d17162e685c48b3f17342cf43278bfe0c9a2ecc5ff0bf1173e2ff85ee8a2718bc28945a18c5a144a2c9c6290a25162e31285128b1318ac289442f8c0210ba193c5d9064d0ab62e782ac823f168408f40518b26014201ec58b0079161e2c3803c8aeb162401e40018aea00022b9c573000125ee20f88308bab10742ea486588d62192412c02b1049207e016881e9193081c46444dd80d6137244ec4251139251e117895c928b084c4a3412b803a04aa0a1c02d02850b0600f82c08107006c04148c380da2512414c03711850c0601b830085fb00dc17e42ff806e0bfa1acc06d06b10d6e036835a812f008c04b40998046026204dc023013500ee018803a822f01a408b42d3806e20a205fc033017d030601980c0818700cc0614027804e0b4a04ec0230139055e01a815685af009c16b42d5804e0b5216cc02705b104ee012813a92f31234291497780720372420c3530621189e3238627108125d6115895492e70454154497186a20d0c284496f8a060d14285496d83f2206a4b5c5630f39188e11589528c3f188c30f415d82ba0c4a4b3c03901bd16b631b85ac8c37191c30d495192ae1e944a8855712cd25a61b2879892cf14bc3d3458d8b1a014248bc2e5122d094e0c9819103c501f603e8253039503be07781ca92cb0d941c4450d8a1a10da3cdc3d70f350cc628183310a11255e11589568adf15bc000496380ee072a4aec49712b9258624b851e92bf00e406c495d876a148a4adc13f08521142488c4971221256624b852292af1e8c4aac4930a3d254e246851e92a314d43d448c186ca1e6a26bc2cd087d132e26588c089ab135402684d6929f053c0f5494d837609dc11e494b8096012426c494987de0fb40274947850e02cc0f6494586620d62432c41d10c9250e0dd894184da078a49fc49310f924f63138512927704bc22048af806a22ba0d3c1a709ee142249cc023004e0e0a49bc35f103124d61d488a0926706d40d9873c920f0e941c04831857a20c421b881d0c551f8e20e841f0fc5190632089071205163631f858c8bab113c2ea84369263144c4838388925f008c0138384925b06d40e44849875e21222efc6370bbd181e31b86068087010c29680430dfa1bac475c55911d5203e1d1880e8b7717342dd48fd84520a7a472c2e50a8b0e24227851b904217b2021c51b0df22394021451b8086238c021851b0a9614ac2a286f500da01ac02a8057107623f2021c03f00860fca424c48b00da019c424492b890e22ea494c4850a15217e09c84770885178e2f1885f0395249e1598372924b029c0fe890304e224240f24913883e10e2479c1e5104a078a2c8c59100a11966238843e8c270a242aa451b8dce00fc02183f107e61bac036806b11ca)) (q (ReplayFast.packedGroup 6 0x1234221406780fe07e40e5403f8dd6137437688e10df22124370805700aa014c03386d9091a00fc377891b110a14cc29a85310dca1b9c36d86f105ca0d941fb81b51419019e26e86ed091a01ac033882a8087088c0ec403f89ba1bb43758a2310b200441648a1b008620b401f48599236288c26e86ed08ee015c44082fd10b1220626e86ed08ee221447d4859919e1172415c13911a90df609c8065843a075201fc4dd0dda015c021803f070a0b2403282fd105500fe26e86ed007e21641d9837d10be025a42cc4dd0dda11dc01f888110b208bc04b4a278766289611785229447137437686eb1092286a4d3c5590e0116c609e85b09237246c38048e3890a147236fc5670dbd01a637c86eb11c6158c37e404180d601a4020803f134e0aa2286c85b0c0a1432510c14703d5287e007809a9243088c1d8809312cd137637588e30dfa158c37c86f509261372471c92111c513764908701086201b4035850909da137250dc5630df114362868372943306cc0f34a0b851221ca33cc4ef0cf124863758a0b1241285604f888692db06cc4b64a118022025a505c6f500aa014c50586df12361bf42a5806b00d208ac15382a904b622cc14a4a0b8ac21baa504c41d08a128060ba8173024204ea341c3ff1036242434149ff88e6147a4fbc211129d058e0f9816303d927ae2578438936b0d9447249ad8be616d440d49a7854e0a0c1344949856610fa06ec0df01ba01cc061494181260e0249cc31713ee0c62492c1b10a0522ce24988a58432147a431c1d903aa03e4431487183b20754220844301f20cd4431c18b009d20ce0d1829500c213f2416c3a506fd204e19b80fd009d1b3e1b589a68d3f0d7c403469788fa053422f42bb89720aea349c1b10a151a3e2ab85650f051a2e3c0876912821d422b6c2bd0ad9000e00188328d0f000c4f544d18006134233fc0031359016e001805a80b3000c02c4033800600ca02ec00300b900d60018034806f000c01b462d800618b233dc0031291132e00184ca8cef000c4524673800621c22fec0031059013e001804e898b000c26242b9866a0b52063c0c700290a6e130829b05710cf6294852f05290afe07b8116818f08740018059006a00cc02d81b104c214bc06382a0857303cc0eb40c78a5207bc14a404786ba249200bc2bf0572204a003c38f067a0e32002c0a7018d000e00380050006005c2fe80470d0d19be28c86098c120dda023c66f008d005e00b8007000a000c10c8a08808f000c00280070c02011c33985670d0d011e34380170006001400386010ac61a5c02386928cdf15745084047842a011a293c4930a4d19ae23e88948cc70b9432ec36507ee0e2232dc0bd03e518a61b284050719189608780c68beb0d941fb838c8bc70f9c48045cb86ba0e3a2d9c213016e22ca222c35f07ba0dd221ac3a707050aae23e845e802f005c33982ab0d3e158434342ab802e1a1c3398007000a000c13ec5290ace1802129c4810a45073603f85e31199028606485b303cd005e00b86970d2608ac023c49314290116273858c804b09f405181e4802f282c00b8007000a000c29786008047168428985f310d215fc31a8377039a10d428c402184aa15d42e34017808a005c34f8003000a001c2fe855d0d0d005e0018005000e172c300866f008a1a7c3358a1b0bea1a1c4da802103f2008c31480170c4a0e9449c401783f20fec13b81bb0cba196c00b83d306be219c43185db0ca220442e6858b0a9a07941e3811b04a6028c05082aa8043011434f8003000a001c2e586010d0e26d41fd8047004a198c33f822d00420ed41d986770cf60f4c28f86cf0d1e111434549b58006001400385cb13fe1802367c3ff0d1e26d2011c66f04ee06ec1ff8a008043008c0108003045a1b3c06f80db0226030a505c0450aae1a7a2e5c0450d3e156434340458cd6001c00280030a5201142fe86010ac61a1a022c003000a001c50c85350bea19bc29981b31416000c00380050b9628642fa8601008a19ec50e8663045a2826504851e943b0d7c50e4a0b83ea07ec34b8a0b0a3d287603f89f09433008c0128a189437008c012826103b5286611081d8942f052c14281f0942b00840128a13836205d2508c5290d3d283e117852091ff0d7403f88ff12051a3e0038005000624143474a0d884a24c2347c68f08f20052505c007000a000c504c4930029281e2c58642940b0d7440bc903102e219a501c4250a89280600380050006029c0f285b90b9e240c1b289ff8a5a172a489c129122527f604981d693f70e3c28dc51b08a527e62dd851293270d7c4c949f7855e0c024fac1390881143e30385ad0872143c0e445ff8dd6002c00485fe9027049c40949f3884606dc2f949f1849a0f740e5886106e90b7e1b382df071d01e603c81b9039520ce34d883293df00e418a49ed8596276a4f5c00b001a00ca4f4c4eb08bd279e1ce834d105127961a788288cc30b4432c45af86be0f22066c073012d006e0d785068033006c00c80cd109a16bc33048c790d21682269c203118d134626884d2885f00bc015838e839f06d412581ce8003000421749e38a5a1f024f0c52d0f8d277e1af837293bb01dc1c249db87460dfa4ecc3a70701111622084450916009a4ebc35d071127461ec89d093ab1fbc20f87dc93a70d3420a49d181c20f22077c1b50496) (q (ReplayFast.packedGroup 6 0x844336408186f60dcc04088de955f00bc0168452955b0bb401b4aab811a0e12554c0af00651d0639381fb0e812a9e12681b504752a963ca82e50f6d2a8e27a855491f7002447d4aa186fe0e1404983b88a8b13842a2463f8c7e26e2542c9451509106e20e841a953f00dc019839e953b14b452a47ff94de1ffc3ea85670f05157e2af87fd0efe15843e8455f953a157c2ae8774953b1f542b487829537029c50c4a9986ba232a54bc34306a2141a51ec7350f661e8c51e874d140a1c5a54ac777095e1dea549ca650fed28f63d18a3d0fed29ce5398a930e410bfe1a682fe948307ec39a49b993721daa4ddca410ff9082e4dd87a8831f082c0ea417d847e08f40c7817c9527093c3aa44ed89da1552548c5630c012a3e0dd89308b471e843cc88cb0f0904ae2d1812a951b06ec3a74a8b80e600ca0ecc21d03b12a260fd82070e091cf609a81d484e31d54138873c950f1edc3f488cb0f291bf649986fc950b1a1c0f6490b92161532541c7e509c21fb2540c74703f61cba53eca7d0fa61fec2b4878094ff1edc39c875112da1c6a53eca7b0efe159c3e84a7b8ac615943ba4a798ff21f3c53bc5610ef9076e0ed81d5041a026253ac425036a231a535c06114d529ce12682490e4529c612e81d694df29b43e985610f0129b62ad85590ee929ae031829494d313842a64a678ea607ec39d42fd855e0bf2532c77d0ace1f3a102c32d06b107fe0ff874f03ee1dfa0ffc1ff0409298e3fc87f514c315743e74a5f8fea1fdc2ab87f8832f065c0d1850694bb104c3fb4a5b85260a4400541d1836a074252cc42508a1295e3d1835d0f65295652287f694a70974528c20903a9293e299852d1497292c524ca4f14921fea527c5570aba1f4a526c21f13f9292e3fe87ff0ac61f524e4c9c90fdd29262ac87d094071fe43d983ff0f9d26463d987f90fca1fb44c884e1140526464c887e4948f1f8c3ec84250fad29163fc8a438ab21f3a520c7b507fe1f4251fc1ab031922fe45f8436947b0f9c3e74a3b83aa076c1118098947323ac3fb4027865a009a51bc81f03c51a0623c8680946b012c026826884e709cc13a88089467081c45545f9801617e250bc1b108fa05ca416c2a1054a084c08b468f8d1e1dfc2ad87fc902b24041b9835f0f550ca619482b08c5b04b441645c98666097213fc1bf0b15077609a81dc80a301442e4827e8aa7024c21a41f388ee117a0aac0e1102902ee206840b0aa6153c05d862c82a31f3c1eb87c0817705540f980bb072e0542467c3a3119d025e1c18631012d119651880bb0522154450b8464945b06940b541f1816607c2155c4ef05551b8603f87550dc21e0236dc2f9006d02ee51881f301761b6c516803294630a4c32d4a2f88ee118a516c2f908c928ae108888693ef053c108847d0dd627da2fcc009001a17e2514c28709ba0824142868703dd168e2d185869447103405e845b0741287627785549437082c4a74a1785f20bec0048036941b082c44349f187420bec316490f84be045a36dc4f909f61a1a010ca05014e243c36d83e707d20f94312812900410116274804484bb097c12e804e93d70e941cc49e1892e0ebc10c852291430ebc45049cd829e282a0f5c29102aa07aa4e5c47f0a3d04be0978442931b117c4c6846284af096412b804e8cff11d433f49c586361612409c7d107a61f0a01fc03f1025218e01f886290e300fc43844d1807e1342005c03f0015002601f8008801b00fc006467b807e19ea265c03f099519de01f86768ce700fc33945fd807e17f201dc03f00750b4e01f82d2809f00fc02744c5807e13120c1c469025220d40c181c88cf313bc33c845d05e613724d3c41d08d210da001c093000524a629489e09237107c4f54913830e04ea47fc217132d23ee01f800d1395099e01f867b09b503f601f813910e1000e01f89fd03b2000c0c380fd04cd23ce1cc83a1075602fa375c03f03de118c375845e91d71fd42b187ce91c301cc05f48d5807e0b3c4e2843f088618c419b8189009d149e1158526817702ec0f948cf85e20e62457c4950dc92206100871e8b4f169c2c14859892a142a19fc33f139921260a58872905b05240b8482b84ee1e6e2f986550a99175615e82e508d61752380c35d10c91bf639081bb0e3d1a1e01f80090d0d1be62b387788deb1e6c3ce83dd0f751bc619f832906b51bbe05a839a8c4b01fc10186248a270d74498851305d20b9c2dd88f28c0300fc005800d00121802376c30105af0c5418b832d05ad1bae08482d28dcf00e40ba46e5807205ca371c1a100db00fc03646e186be1b8236dc1b30db500762598912802f007400b46e1836a27c236fc1b514391b6e0fc88fe8cc31324330469789e61a5a36cc211142d1a2618a83410631188601f800b00120034310467f8d1218b601f8009001a002c31644dd807e22ba036c00b0cfd01ae2cf85e480d306ec0f3405784120a240f540558376189a029c20f0a3d00fe01f806909ba1bb4036806b12521bd2020c85b120100fe37a84dd0dda12b426386fd008200fc26e86ed11c21be437a84851085010636f86ea807f1bac01f86df03ea14fc375855900821c0201fc03f0db61bac29a89a6807f238437c805700aa014c36c803f0dc61bac1f3824d0a8619242ef85ad0dc20d7c47586e68dc320e409286eb07ce137437683730566) (ReplayFast.packedGroup 6 0x1bb2061c00f01a208a4089896700720d140598b1f0212074c151400f868a034411480390186259c5b1889702661a1c17886a105d60d3c5b0800f015e1a340ab8173053a1554525413381a22d8c1a28229007206943738173025a052c18080b105da0e5c59840c3868a034411480390126021404780cf02662a2c44a831505d60bb434380c3034a2cba099c013025a04cc334800b16c20bc416b489595160b0c12e804f03562d9a1a2c0d1045200e4241814d15961a1c1798b63062e02141a288951162030a565c483045200e431680d1015a0424089805912ce0bbc0478317062a0cb412e8acb009d05360a681a502e52dce1798b7186a60c4a5b5c1b11471034611480d103ae2dac11480d3076a09845b78a39036220f4457857d051a13725b7c49514712db6114868c96d703441da82290d1a292a5b4c6f507a61f125b3cb6502e60a7c0f4815696cb018c02f81a502e6137414f4b63845200e44b38317062a045419681dd84ba0774027430182ae018c02f830096c300cc061812d028e05c2180c3010022030a4a7c94f029e1baa5afc43f12de142c1878998849f0d7c3e341cd8406093c1ee81cc94c329843fc445785b604f422b4b5d88ee088a56fc7a915be1f825adcb490f492d6639f87770e0e06ec5a949f588ee27d2561c11315852d5e56a87b496a71dc43bd8b5310352d563d687450f9a1dd438787c9037623a45a9c41f13f12d462e7838e969f11c422e4b4d8dce04840ab4a4194821d322e5c02f0056172c35b4b4b8fea1f6c237879096931e4c15e87dc901b1e7440687c884af17f409b804e83170a84153825704ba062c5a3c0f504d12d0e3e5846d0f112cd65a1878d08de1f5a599c6410e312a6e20f864095331ed4547874e88c3120c2304a898f961e743c48a990f5928de3e485630fbd035615280d5054127be15f82a492ef0ec44f748018f6e1c6c39c8751040e2a6a0ffc1ff10021cda097c48f025d220654488810e05246e23a8b34922f08a44bb482596661fda308c7f1083e1f7a200c2ef05610da62138a3686cf144411e40ab88d606ec21282e5049a150c32486070bce18442c9891708a60d9c1b484e3104a1004235891b0156049c27284e310152d160d6813502e904c60988440968711a4236878a95232a442ff4223844603f247ec11311f92d063f787dd095e1fea230c14d08c12cfe1d98a0e91330ebc44c4877829e0864375894e844f089c315474790ee002a1a8c5e9071106661a6835108b906560cc819508bd066e0cd819d08bd116e22d850485a70d2c26e82d308bd118e39781b30e8d0d2e23186e308b90d1e1a5834708b92cf622f834f08c51b9624b822f0dc92cee21284a49673062409d4b37807605d2033c1b300cd2cd62218189087d2c4e1178978953b14cc589897515392cce3b2824d0e692c9e0d48285164d2cc601b803307412cbe0a58172965b124c512435b862e0c54196835a89a71d743ce87750e1e1cb412384d29643125c51240fb891a0894590409d81f60272595c21912a52ca603f80a085b30cd416c4b27854e0a84592c0f5022d2c8e4638866804306cc1ae89030bd217c42d5859f004117761ae85dc89b7012c02484da95f7123457d4b21827204cc58fc17502e206540ab4961844a2582484c7110e8e1656481890911d1020e2ca8082963b1e0c269871c92db24244b64b1b8a12230e46185028a4b08b41da852496331c744818752962f08bc4a94b15892e2292589c52d0ffd2c0658087b896231c3c2b0871c95ef124c57b4b0f89222af61da851c80f701ec55e4a3786ce0b9c49848b9835604dc373441b86ae22e2055c46b083502a60f280ab015228da010c1f9004119e623d867886f706ac1bd4b0d899e006a585c4690a31099e19b82668c7f08c431f4af9852e2be20ffc1c103fd2c26104868c807f062c01f46e784521b9a52cc4e5028229624c5ca570f661c5c501898a960f0cac26c4b05826e1102581c50b12de0d62580c7710ac21eb257fc72d0e46158439d4afd83962acc2d448ed826604e40ba8171034a055a438c36911d904ce099887095f704e4112887095f32bcc0fe8702808704e40214af7845e147a57ac79d0ace1dba474c1bb03fa23a2579c1f703f21c1a512c3ad14492bc6009813a95df107415e8aea95db0cdc197850a95d7231c1b94ae98ac21d52573c7770ac21f22572c7a90f3a15843b7440188020e42571c24d0a852b86322854295932b2438d4adf857a1e5a56ec54b14a92b6e2e785a0917b0af40eb81d500ee049445e4ad9824200d256bc79d0ab21ea22b4c5690ef12b563db85630f592b4e3a885630e892b463b485630eb92b3e3e585630fd12b36145828d11f526be4d787b494e30874538460185160a343004acb83560a7a564c7a70f6e233439c4ac789ee0a2c2aa4ac5958a1e2a002c7810fa61d443db80050e352b163eb879f15321eba002c10f00092b0e11482a6958302c40194abf848a096c0e581b50ed52af620e8835002e10da2e4c553156e17245264a2d828a28b246bc1fb11ad2aee07980f503ad212614288489573152415481150ced2ade1d8894084ff0d8413f856a956b09ac3cd4105821a0412559c1b50b152ac610085188bff00342ff457b946601fc2bd863486f7087409a816a84df09ac13782770efe0dec3a748df8eba06d4396437b8ce6)))) (q (q (ReplayFast.packedGroup 6 0x152c0238b108617152c35c80c308f2236c0fa830d06161dd4023874488b7102c20682f508c2002220bc20d132d104653e85290abd02561bf83810596025402740b18cca02c41cc43df89de27021cfc77106ca2d4a095c35f12f622f415e85890b2612c4259824515d620742e0823b07be20dc08c812a800725042a9833300050e5e3c185330ee50dee015802d14321aa21adc22910f10d5e2948752869f10142a2427d8f5e1ddc484875e83b30cd41bf4031857a1c22006c41d11e900262ff800911f600342ae85f8802b04e40ec400d801223ec2948a90801728cc03f86088013002c004800d002a002c0068009006218842ff856104fa17e2036c94915d500c6005800d001200c40368345892621d217cc5350ed10b5e345876903761d42058c2f9073602d405887470065065616b819509e6230a1a1c39702160d2a175c7530f721c74175878286530c7427184a2862f05e411d4041808217a218ac7750e8a1c3c474875c86271eb43db83d70f550c462b08772861f2d543ae430d861609c41868ae90ed50c36186873f0f061dc45ac81bb13520b6c341430d8d722c042ca85610ea50c2e38e870f0ac21c1a180c7ad06ba1e72171c41f118d082e105853301870b8c061879884e326e431f827085ff1e5415e87de85d716543b542e381862302170c47910f90b5e0ca886e85ab052c50542cd8ac21cfa05fc73d009d025e1d28899110a148459f848d0902089410c8097017e279c41740bf874a02fc030810b105227aa05fc8e1017e0e0400883ed05a9025e1c1809700e6004441782ff07390b0e1bb807f15ee1c7214fc783053b25d43fc416582ca147a0eec4c71255076e17082e3101506ae40987a4834f1bd43e287d307a61e9a0cfc1fb036611bc34f41578902147a0a6c53114a904d6240887681b30e1c06c885b006e17aa06cc5e90436251c3c886630fca28542fa40c78a5e1d9201bc3bd076a0ecc3c887a3057a0f4c40a4035809e134426b4013807208a40a681b1142e1b9c03681130026061c15440138072003c0d88229142e1b9c0a480130226013c56182a9021203e406c4013809601341ab813b059a132c22d8312801f08a401c800f03b6004c241814d0c5a04d402780370362285c37380c700da044c06c8085006a0bbc56c40c786ae2dcc27883350a0900de01b83b51472076c09a804f002608a401c84830c5a00dc0cf81a716da021406382ef05860c4a09ac01309060a7a009c037015a004c114868d01ae098411481d501bb059c1544013815a067c13081db006e0ec41da8229007203740d581a5009e2db404280d70026031c0ab8a63051a0a8a06ec0ad04521a340ed86e7026a013c0968229007205cc0568261006e021406b8ad916ca03740ab41a784c20c3c18586f103ae0ac404280c6833f09840ed8037076208a40d884950a5a19dc55c8693065e0fc20abc2c3001a0bac5b840ad806e0ed400780ad061a0c2c51c81b11496213c0d380d481bb056406e8156815b00dc0ee80d703b6067c0568063076a2dbc5b580d50dce074c47741dd83b6067c0568063006e0ed4007822912be2dbc5b580d510f60a640eb41db801e08a4047811512bd067e00780390452044c06c805f006e0ed45b78b6b0dce03540e980dd850e23f206ac22900722d340b940ad806e0ed41148039015a021400481dd034a2dbc0b986e314720d5c2828335062502b601b83b516de00e411481db006e0ed451c8035845200e45a2804f045200e40d88357115e0c4c1618034806f003c114803901b6037448b8085022602b40cf829d03b60c0401b80d5006e0a740078917022600e411480db0126120c5ae814d001a0b5a06ac32912720c541ad832d168a013a01bc0ad0652003c48b80390452036c042829d0226076c01b82ef001a1b640d28b1f02e6074c26e80d486030e7c1768a9e853f04d40d586e6853b251c056800f007208a406d808516de28e4114803903620d540b986e7062e04841758034833f02b401c819f06521a820cfc00f122e044c01c822901b6021406881db155a003c48b8113033d076e0968a2d0015067e1ce80d1882214cc20b40ad807208a400780db010a024c06e8013018e098448b8113015a0bac00681a501a222bc0cf866c81a3003c01c822901b6021404980dd0026031c48b811305d600340d280d1051613743728a6281a3003c48b80390452036c042809301ba004c063811305d600340d2826101a902b601c8229001e036c042809301ba004c0638261053a013c09a837b0356294c373848302ae067c06a400f81a202b42e480b1016e02d406e834f002600cc17688f301a20d140078497149e02b42e480dd069e02c4009803305da14a405a80b700721054031834302ae0c441bd82c3009d0376114808f015f04544b340ad801e03441148039015a02bc06e8301011e033c1a782610026076c545813502ce013c14f82c314520bac420434f801e0ca624b8b6e860302b40078497092a2c2451c40dd81a20372056c0d1015a03760498383156e0ccc53840ad801e125c24a80d1045200e405680dd019e1a3451c40ad801e125c24a80d1045202b40898967011e042451c8261053e059c51d429d85860ca4188413381862da41ba40c386be0d743d54013825a098451d400f868a03441148039001e018405a80b3022623b449080c30026) (ReplayFast.packedGroup 6 0x188c5494523806e1c5a28dc3e710cd13f63178a2100b1134e1c383f709a6280a26cc05b13e900de01b8947167e283c1d687b309b21e4454e87c10f9e0fdc3d187e507a6241431187da89b31f3c53b87f90a522a4a1a7c365084a0d3a269c5330f81131611683b30a45094e116895c81b3038c2c24037806e1fe456e84c5043627fc3ed83890f660bac12980d913c5094e262821b0c5627fc1c482eb0fb61e444bf87a3057a295c39a852f0eca06d42958252898b1d34262877d006e134c3fc44c5806e1fe456e822d13fe1f6c1c4893d14ae1e8c4e58791057a1f3c297852b0eca06ec129c7ed0a5a107c26287c0806f00dc29487f6806f29941168253127a1e8c1c487cf0a661f0429f822d13fe1f6c1da80370f22178415e881d0a621fb452e88830c6d134e2b087ce834b1e8c0d2871709a6120424687e5153a1f6c20e87c113260d7c43482c30eca0a3e2978a54834b2c843d18a9d0f820d7c1e983ad16261f6c0d285db10d20e243f2841d0b160b0c0d987650e9a23fc40189a3051e274a269c51f0ff208ac53b44c38f9626fc3ea44278e1e07e43a2413b967204ec0268b02835706ac382871f04061cfa1cfc3b3045e094a188c45f02be142215fc2a90542040c15f4157845e055a17dc76f0e0e1c8c370877282a7296c17d815283572be4579872281f7123451280fb044a06aa175c0190f9d0b8e18e89c48033124c00c42c3836a1682138c2e50a36232a023caef0e4900c647083828033109c294852d0a5e14ac28f851d03ea00641d283b30d722174459893f0586011c13886fd0d7209f40188707073e1dca018cb010dfa130c2b0870f0eba00c4175427d8f5e09f41b287bc858714ac297852912521f843dc87f30ed61c743a98365153500c658083650621006657b893f003214ac297852d0a52109c42e88b30dfa0b0c57382e30e161c3438a870f00620d7c20f84c587a62baa171c2e315ca0d7c188c3110f750b8e5738aff0dfa13143ba877b0ede1dcc1718992898b1bf426c858b0b52158426942c38e761dac1278783048e0b0a187c81d106d0bae17580a70b6a16e42f985cf083e18a43de42eb84ee206a00cc51d0a3e07d4295852f0a5a14a421383a901861ae400c820f044209c417584c50ac20c3a00cc52f0a5a14a4213851d07522174459801889e7018402f84fe89b3107c261407580ea0162161c73b0f522b7c58e886105851356394872d0d7a1c8c2ca8702898b2d643aa442993861cba00cc0c30d7210a400c82ea81731dac0da873a806702e4019424f849e1ea2261c77b0ac21f32255c27714d1109e2138485098e059422044298e761c0c391872b0e421ca438f84050b29109e263848516be1472206c05f164d06a60d4828b054d047621485f3023a114a018c0310e15009e1848026877712f44c243b987ee16521c4c48114490d2e2ec85c2866b0d34085800886572d442d041f1842e07c217bc20703f21ff44598752856f15bc15b857085a706ec4fc86ae85631eec2ac87c684bb0d941af87b7110a1e9a0eac1bb15dd06ae488803a834b1e4449b87da83331dc4391873f140a1c1a0c7c4250f9901ee302885b00f504ce39687ad102e1c3a097c40d001104b64c987348117022c02c412b8bce177c0618a890266168a091cabb022d03de213899e81bb0a341458008817f0b3c0974099873a0d0c1cc408983320d2a042c78907f61e5a039c44507ba22da032c073010a14ac032408584c208740d88677060e03dc55c4065843a01cc130852900ca053c5068a1b1612063c06780dd0dd5019602d80bf00ca11dc10e807304c21a340ea8077010a0624096805909b22c1c19a852d05620b6c36d86b914c206ac3da85dd0f490196044826100c90226130821d0a5e04aa039c26100b6087425680990d1a07540448073098a19dc51585290a5e048c095c12b04ba0a840d2815908be2cf427e425d820629ac169412b85520a8c0ac883308bd0266130821d03ae098402d809901e614ac095830708ee252a095c261043a14ac0eb80fd0132252c55d8306824714b405f8139024a098410e84670906059c150826b02561f6c09186350c0a10e420f87ec8257070437b86950fba1d3c3f787c30f4a1d9c3c9841f037604aa0a4c74d04021c5a046c3a107360bd41dd405b843a12b402e833506560cdc42f8aab00b6133429484c304c20754096805908020ac417b86db011a05244218aa082930b6c10e826103aa04944fe8467090214bc29681490fc21f1c3a9876b0fe61ee41b281bb136d05263d987c106ca10141c485cf0c761fd4091c74d15621c5a02dc05d066a0cdc555885f043a016c0a4812d0246074c25584d483a711f40d8816c80b7016c02e833510be0cac10e8059080213cc04981d3007602fc12e847d142502fe2408842811b28a450d405b80ba0cd442f821d03ae0754046812d00b202fc23e848104b9016602c805a817f210c02e833510be08744fe832b08020cdc1bf81d7011a075409682b10db602fc12ec4d50a62297a05fc21d11b60ee202ec21d0d36097405f405b80ba016c00444f3843a075c538803f066a0e1226bc52b14950c360a7847d13d10c2e3d283dd0f850bce27984f100110b36179865e8033030c2a582711266145435c827d16022b941858019008f0b343a2401995e6006402386ad0dba1de420e8512808f)) (q (ReplayFast.packedGroup 6 0x191412680010a6605441eb85430ac614fc53e88eb038208c425a84b701b22b340d882a7054203d40c3826881b303bc00087dd0a66054447581b5067213d406c826b0aaa102c1a687b5169e0ac206cc0010d2a1b3436e85bf154e07440bc80e101b10c4e322824d000214cc0a883d70a8612b407785630fba166447542b185621f9a0bec0010ac605f417ec5310fdd05f6322824d000214cc0a883d70a8616ac41c8125095a03bc2b187dd0a7e29f4475817d06be1e94164c4890362111c4b7850b05a20b3c1ac424f84260a24563855509ea2a120bec5ab1072049412681b50c8a0004299815107ae150c25680ef0ac61f7447589ab0c4e1f9a077c533000203bc0a8c7c30ac61eea077c4310c8a093407783d7053d03be00085330b561914302824d0fa203bc2a18151025224b428b801d0a62191a0a8c645049a03bc2a183e107c61a1435f85330dba186c0da85870a62191c20f85f3077e1b3c08dc17b094d03be218824e814b093414f4001814a0004322824d053e2a740a88975036a09342d580ef00ee072c0fa895481df06d412685ab023602941e882c901de22841c2817d08f2236c34082fd06230d04188417d8a7e2a740da824d0b56046c1e882c9062605f40008a470be60d9416fc7bb0ace1dca077c53f014a2a740da824d0b56046c1e882c9062605f4323854100021b7430d81c109be13bc52384a3094a22cc59f832502f605dc0d5884d01de17cc2c183650d7621c2164c3a5120e1d5429042b186ca189a0bec5310149046e0be811b056224643fc42b1953a0004322824d0a7e0ac208dca9d000205f4322885b049a14fc08d82b1834e0a7e2a1824f8a62104a08dc7c70f52093c1ee886706e61c741da8ade8003000429980a582fa1f542b3829e800f0b44581400180021eec2b386230ee500061588b2b0b5614fc0da8427034e0f5c1d283af07661afc34287450f5a1c3c3c4836503f217cc41c812500021f2c21286470a8a1102000c365036a17cc2d581f91072046c092824d00f2029c15883af074a10c436e85bf089211cc22182c9131a04f450c85b90b9e001c05282df062e0002213c645049a150c25685ab091a254c0fa899b107110864598a6485631474158848514c90ac6115897882fb05f42ad85ab049a290c2ac87750a4e24b424988b3098a109a0beca9d02f9073e29f87fe82fb152c322824d0a7e069c15885430ab22b5c52286bf0d0a0d7c0be835f07ba1f24322824d0a8612b442d8485124e10fa0bec4af097212ec36e85bf0b5609340da86d313e61084219815502fa073c2d3475583ea258a36ec7550dba159c37447558eaa1bdc4ba86f28a4f04942938493045606c41d983af166d1d6e23e89248eab158c37447478a661aea39ec2c514220e0a395c53f14951c8603b8abe8847108c0de858a825b04b43e746918e2e1df43a688e90f6514e629c83768adb04cc3ce449b8ffe006453c44978442098415082a902060a6c08b40418082275a22dc07f0ad9031e22d880e8157031c05587f90a521fdc24b884714c9125e05587ed018e1fe424b849b0a521fdc39a85230e9a07e429987c10a4614d41bb88850dbe1e8a24dc5290fee14cc3e087cf07ae148c3d98a9307ee0d9429a8377104a211c3a689230c8217a424d8ae0892f031c3fc80ab0a521fdc245c84314c906961af8626818f06943d98a430fee14b43e0840506ca148c245874d014e0e342f885bb0156147c0fa898f018d06962a580ab0f9e125c0d28735108629da24bc0ab1109122e45280ab8156120454143958a461f043e787b30e6a1d344b6892281571fe429480aa8653122c3ed40ab89022a0c24b87ed0ff21e443f285330f8202ac549842508ce137c42582890aaa0fd40b18a0b072a04f43d9836504e102ae3a68a930fca125c3c88a830ff21f3c3fb85330f820f5c3f684250de61a4436484670a6a0ddc0dd848d045629743ed88310f460ca42908735074a02ac3d9470587ee1902381c915134a0d341428996872f0fdc1ff83968de3031400c8522825b1f0409685228ddb165438d415b88e613bc155898702b60bf422146eb883a0af443582c28dcb00643f246e192ea1db236dc531148d1af60dd897a8d731f642098700880f24fc37e40a586ca101c052838c8323114c0c8844e8d430e9448c468d810e036a176c2ed058a25da097c40b025d1a2e1b288068d0f14d41bb4683836622440334609876620ea209c4130c1118861aa8008882714fc2098621168113fe281896f09fd104e209856712ea2a52334c6630c4e17a2222c58b0bb6111231fc28d143918b610b862c873b0e741cc80b5011118ee19783588c5f0bcc282462d816e221a304c6090f91188651b85630c1312bc3e64285850a0a1c00445dd835a21622e4c21b0c550dde2e486090bba1d52035c37700d60322304c9750ec917e63ab86630eb5110624684408bd706c4144884f0bc215f4080890e8bc30a2410882a08a1b18d415e850c8bbb1da42b3875c8b9300643b245c387462352163c2c708010c5e0dd85730ade16441398316806700cc04d80748b8308444a743298a661f0429182250a421f3c1d287b309a609be1b2864081d3006413740e7884a0ca202cc0e900b1026e0738058810f021c02c40118022026a2d1c039100916163e287d307ee1eda0a6c4c1097a05322a2c4c1097a) (q (ReplayFast.packedGroup 6 0xd5e0e080010b190c160e08574807b070401e422d8382161a113c1c10ae108560e0858283fb00040e088c483ef070440f41658eea0e5c3b8414d8a52126a090c5230f660ee43e741198e8a1cfc2b3874d00321d42087c7cb0ad21f9a065ca8d0ecd032610e80fc8143033c0eb406b821a1bba017c53515a100b62ae8356805319842388673160615240d7867a800300a436a800108661b32015c48305ea0eac1ce40298d7e000422986cc80031afc00085d30142032435b400180521ab42ed81190d8a01ac358847f0d7e000429988430d761a9449786b313261a8c116862a800300a435681190d8a01ac358847f0002210c352400181421adc35f86d507fe00a435681190d8a01ac358847f005e000435989d70be216ec28f884703ea0dea014c59700d61ac405086b702321b14016802b02421aa435f80290d46089c35281b303ee079c2dc85cf019300ac01783910bea0ffc0644029805200ac08781fd0195048608c86c50d7e04840a686b30b2e01ac35881190d8a00ac31285c90d45053603589e10d6101ae035800181421adc08c86c5005200ac01786c900321b4435f84b50daa14cc46d86bb0c1207d41b284b70d460e2c2f485f10b3e032c08786ad044214d435280010d5501ae35f86b300d61b0c15e80a10d6e0d74015802f0d92006436885e30bb6174c1c589b1096e0322035c06b162e1a8a064c7470da901ae03581f502320854362406b81421adc359806b0d8612f41ae8029005601fc06485970ba610ba035c0a10d6e1acc1ae81190d8a00a401582bd00d601fc090c6a505c21b22050c0a1029a1a8c08c86c5005a00a4015887f090204d435288850d5206ac0b286b28143046436288f1029a00ec05081210d91085646d86c8829b04641c486c48143053405082150d5a1afc2b3839281431aa40a681f502321b142398afb0d4a06cc1bd85b90b3a14740a681f502321b14239802d005200ac1d283ad0d7e1acc35180a1019601fc0878464829b04644ff86c48233110408c86b7029a0c14361846b114e1ac2182c1190d6e11040a68467110a1acc01680290056147c28e81f5075a1a8c5958afb0d521a940b2c1b316510536220802d005e0c14212841d0d8e1b0c0a684bb08aa137c3648485077605942814305898a2abc25d86c30c2e16ec30a85d70882046435b8029005e145c44689110d660c14358451783ea08641bd44c5955e12ec36186150bae046435b8441005200bc35288a7044a1ac444683050d6512ee22084bb097b2bec35244bb8c2e16ec22084bb06f607d44a944bb96561102257c2130512265a220c4410d99114e29485630da1111e2058aa28867157435f4427843a215409cc4890272097c2fe4393895e1b4208cc4330d760d94015802f023212dc1c985e910b61afc22984270d8611ac36486b1003224fc45089470da21a94359851b0d45109e21986bb06ca00ac0178119096e0e4c2f885bb084e111a232c6a510861ab2223c51f03ea2cac43e837b0d49046621986bb06ca10bc22986cd08d21b0c36484650daa12ec3688447099217a408c86a5031a14d435541198272218c10e8118888f12ec368845308d21b0c23686b10d92119436a84330d76109c22388bb0d65111e1c385cb07ba17a442d89010566111c09c86a50aca23340c686ad0d461aac49281b105060c9427a8ac30dc512ee23285290da912e64e381370cf5119621986bb06ca00b4015802f080a0e4c2f68821113a1b1c25a86cd0aae119225ac6bf0d9200642ac86d088a710cc35d8365005a00ac01784b50da212dc1c985ed1042114c21286c70a621b542ac86be896f0fdc35f44b588821b34257c0190d91119629586d088831afc2ae85630daa14a436844338a661b54016802f086617b4410889d0a6e1b1a219c5330daa1afc1ff802b005e0e42213c02d005600bc23384330d8622d430a85cf084e1aec29986d50d7e0ffc1c8443388661b3424286c88867145452786bb084f0d94233802d005600bc4fd841d0d86122436443e3892a24921f0cb1b06e70d0428443458eea07464ba87ce8383074437b86dd038107ce27781f2864b06c411488ae86270634164c63516150aae2378518853b053c155429391262c0a0e8c1d10dd214a42b186fa83a3074437f429184c22942134c2c506fd07462ae86e883831bec00c86f282770a7424d4121845606c42498345127e05d4090813a831b01e4000872a823304643664187854228d40c54153883a1eba08cc5650d5903be148829302a627c40f4846481b306b40c64079800203643e880ef0f921a1435f853302a214fc53e88eb0dba16fc2d58645049a06d424481b100f209ac146828905162a9c0e88ad30bfe038c07281fb067225bc41c84ad097a04642a1864713420c5a03cc53f000229f447581b101de03643e484890b561f440c3853302a21b7430d85bf0c8a09340da81c104d2072c03b82b1095a12f426485430c8e062c1e881a7134208a4108870f15a601e416485550a1225c41ac82fd859e0e12164c6850d7e137c27784f509ee1f2c2ff80e7167603fc0bd8316856306c4244892512de0b2427b85ff0f3a2b0c4114269836212240fa8207054e1c3c08a85fc830f093429f81c10462049449681fb040e2b4c38781b1026e0a242f08b4706b50366000856301b20bf20bec48912490366189817d03ea) (ReplayFast.packedGroup 6 0x1dc205dcb17014304cc1f3802f00de0dbc2b381990a7e25d451e40838902020c170848a8107055c041802f00de04cc1f3888f0ace0662041c18f11e214fc447815f152501be041821b00de236c01b408380de063c04180bb014203bc2aa40a189f213ec0048a23146101be0b0806f01070dbc10b8b15076d01be10b818f04360ed4050806f048a06143b682890546034c444406f842e0ed4050867502c21e1c3c680c5005e063c29982df06be04cc1f3836f0a7e08bc29a878b06ee107412385e913ae0b9c14f86490c8604ac2c985cd084601bc0da89d104fe020a050c217076a0584017818f02660f9c1b78233014208bc56285e9048f191414f40a18466063c122821b0a6a0ddc1268249045e1ddc3978289109e0284151423382c200bc0c7853305be0d7c09983e7086224dc2ed85df0b9a19241e4853506ee0a7c11986db0b1508be10d89b3006d085e459884b14c9083e101877c82c325f40c78421108e0a240b18873017a05842f08b251239080e2b38132839f159c17d41cd8e4a01fc384418f86f604ce3e781cf126a063c3ea836f153a1bd416f802f0f5a073c2488b0f0a3e1c3c10187750266083c29a872d11be0732099c36f06021d1449f813284070c04101418f86de2a7437a8301005e073c248818f14da080e4218847042d063e29f818e839f1f3c4ba853f0eea091c39681cf0e1e1ffc101853305be1b7c34341cf962e0dbc3e781cf165a14cc37a87890f9208bc0ab87ca848f24fc3e7422f8f5a00bc48242178ada1d120f7c3d315dd079e18f831b02ee11920f0c397077215320d3c35f08b5063e2928a6e830f1e9c0d3893682cb0ebc4ac4067869a07bc08684dc800b05943ff818710fa1ce403388990f4e14cc0d382df04ba251c38d88670bca167c03f851f114e2c540fa822b0009061e4de80678a6a0ddc29982df00ce1edc1b285850fee124c42e88b30a3e1e043a8822f0dd9019e3fb815f0fd214cc16f85310a6a1fc42128187110a09740d387a700ce22cc17f840715d5061e24987f682bf11e427788db0cca117c0af8b1a82cb25d43fb4067891a061c512871b02ca1e9c29986230f021f4c16f8afb0e72264c2f2857f0fee22cc29a875106ee091c03341878a660b7c0b287a706be069c2c2818f150e17a442d87f7127e2c5c5644165891a07840c3853305be07843db83650b0a123451386230f022a1c2f885bb16562bec3a8816514fd07862468884831f12340c3c15b0fed0616124868682cb09b434340a987fe0fdc09d853305bd00be29f802f0152059453287ff0ace14d43d684930ace29941bb851f10fa1cb40c685b51166052e1178314815300bc14b80a9027615641a240a9805e02a44ba87b2815300bc299829705be0fdc1a2402f8a7e0fd425d88eb16ae29f452585630a661eec0178497015213bc50e863f0cf202be0d8847d07c21172054c3f5049e2b4c29987bb06ca2b1c56780af015207ec396800f084e06c43c487bf02e60b9420e800909ea15541418ad10376052c06dc32b0c1e078445a40a987ea2b1c0578acf049e2b4c29987bb08061a1428c80db04d60a0c05481bb15a105ce1468ac2815f05cc06e80ae82e7119c5a181b1107902a631a863301ee204405440db87ea2b1c2aa84f5015f0024089835a805f0d942b1853f005e2b4c1448535143a036c5688acf015e1cb446f80791566081c12686350b52072c0e48b0b024a06c410887c9030e0ac2057c0c50bd500be05781bb005d02be0538201158e02bc06d826b051a206c00485b90b7613d42e7863d071e146416d8467089611743e540db943a13b40c78ace815f029c10089ad0be60cac13585b50c6a28740f38519089a2b3a043c0871582036a048c091015d05c61f7867682970d942f940af845202ba0a3c039042e051c004814b02e2013c1658319065e0dfa059c0b30b45051e01c821706a6013c34482c502e2051c554868c82e305c40c2817286a70b2c1a9831886f7156409d42df8f8200644ba82df0f89077629880aa821f1b94087414386f616940a1402983ba00a228ec673147d0d0e4e0880f107e11ec278834288b3260c22c8b0c8053131c0144517890e170a269c17902ee0b8a1c5c17b0715134626987ce892f1c341fb870e85231e242b3876c83db04040f641678522059c24b403d807a174225cc48f07de134425c44d389a61eca26ac17b02a90c4626a871e81270984032854907da0172021c0930085056e46d84ef02b60c445a745138fde1ccc0fd874a898b14bc52541c183de07b409e81c0897b032c2c544bb8fa21ed44dd83f70a661f0a25bc9d105c512d61e683cb07760f6411644859206148a239c39106f5114e00c853f0fca1074229415382a61ec20e0c26b038111961c5821488ab1e4400c879488a71f6c00c87de862f0d5c10a41c192162822000c00103820c5a171c1c100020b8a03dc001038201ea15bc1c100020ada0edc0010382076a010c1c1004102a60e080a88883000436b427f800209fa028c1c100020142040c1c100020202139c1c1000209ca0aac00103820552022c00103820112219c1c10002144a217c00103821b2a1ddc0010d9d005e00081c1002d0d860008360877300040e089ce873b07040008980872f00042b74393800207044ca4391800215ca1c5c0010ad50e2600081c110110dee00081c10b21))))) (q (q (q (ReplayFast.packedGroup 6 0xdc01787990e161c9c0a589028187030c311805281872c540ad80c302af223c02940c3914e014c0ae815704a6114c54e80c300de0ddc08c81bb0be617a44c5415d803205720b2c5590009056e0298975045605943c8414b831a17a2087c2e506ca24c2077c1550299014e24d852915260064002803715ea22cc00c8005021e11e424d8885005e18244508531029614cc05983d700a601bc53981190dfa056c13e84130a8619240c780ee821f126c0878019000a014c0a5806f06ee14cc05988a112320e941d988b305221be4101836505ca08bc188410f80320762029c053127e078c49f849b015714a40ab4053844a25840cc80530936254c49f887d0a6602cc52380ab15261e44233810f0f6613444da41858a6602ca0afc7b306ca26420a6c4b507aa0f2a09ac52d0165014e0a680528243129426984a280a7014c0a5812104361dc2090ca930242057c24d412191e2001401b8053125e1e62029c13500a6001401b818480a70e1c09a8219018602cc037837700321bc402983b711161df4090811880a7006403782190166052c2918377015211fc0298217023104d609a82198a66126a09ac135033314c424d4135873e04d457d8198842f0d942ca877c833301bc0a580a9070e09f408c80b306ca0ddc0cc82170ef62a6c3834199823202cc1b2814b015212141c3806f06ee17c42dd86908297052c17580048297052c01b879d074a24643e7414b8f9e124c28f87cf003200143d6806f06ee08641128199029508be29980b306ca01bc1bb8019000a00bc0c6835084371ecc10bc0190ace0012101c1a5012f0e9445180970d422a4a0d2c7ad0f6600644ba80ef00090666396818d0b6901be0d28217033214bc002806f12ea080a0d2c217034a086c49f8722843725d40d240d781ae048a10bc2970a6a126a107c5290009080e29a8a5483c7025c54941d9800a00dc57a41cf814e05da0d5ca450009069629a828e8337247c3d64199911e14bc29a87fe831f179c1b289230b26107c38a418585c21e8a0bfc33703b105de1b28adb0719058600c839482bb001401b8ad6825b04b43d14157800a00dc3d1415186ee1d9a0a3c13b0ff904e618f831b08c9022e33d808a82130bc400440c183720e4205fc6331022234446b40b385be05443e287bb05be1f0c2ae89288137103409740918c1a078a045c269027101660d8821d054100fe1d88091028e044c059403388ea22ec01984c111aa0ebc5258531006711d445d82cf123600cc13382fd017e00fc02584db011614b40b08400807f11d446a82cf123600cc1d78035147100ce23a88bb099600fc46a82cf098e198405f83b10b86246c0ab869702ee01640ae82ef0116026c01982fd00ea0fac0608109143a14f20aec475059e110c45d8b4f145e14040ae40598a760584200808b00b201d4084824282ef0bcc33f4161868e0c8201fc0f9007e0bf20abc19b02fd04e61bf83810596022c027413383620a84183892502060bca08cc11912ea1d32056c499084a27545a787e6811f14cc3e184110fa21a541358acd05060a2419c8767019614a429887fb0fde1a9c056808f048a04cc3ee8b410a86190c32685810b9a08f411d80e101c603940bb817902f60d5c1c482e30726085415b83c708320c9a099c0ad0a5228e429887ef011e104429987fb0d4e1544141828901961d3c3b38acd067209ac3e1813909122494256812a815b14c43f7852914721544208828d051610944ea87e70cfe02ba047c529147215442088acd011e1f9c16680ae811f14c42948a390aa2104414187670512032c3a78acd06720a34135808f015a05f45a040ad88220a243a785330a521fec35385310fde28e43e182830ece032c5668339051a09ac09581570266087c52681d70f4a01dc222408f889214cc29487fb0d4e14c43f787c3095a04ac0ab8133043e29340eb87a500ee023c2d084cb10d20de40568b5a82af14cc3e186a702560d7c3d28a4d0265054e1e284a682670874091830682571a5439b824d0a86192432185930b020dac1b6823d154e038c0bd800081f705e418b40bb834a1e92052c5430d1e14cc18540a1831a23da041c31b07b60f1a03cc22912e501be01b876f0efa228429f87ff006e1dbc03783a50ee21db43bc87750a660b7c33185e900f21a1a037c9190ef9011e399807f0e2900460088ac0806f14fc02380a1006e01bc1d488ad152501be0378083006e011c07d80a10f2204cc037874d01061f940c7853305be0d7c1f387db15de21940dd8539082500de0508047010601bc0c7853f005e02941bb853305be0d7c1b787e50f661d3401b87171526190442188ad083a0ca41db40a58a6a063a050c93f008f011c3118047014201bc0c7853302660dbc29f820f11c614d41d681ab039d011e023808300de063c36d80a50a6a24ca052c18f0a660b7c1af813307ce164c3248535014a0dda023c0a1010601bc0c7853305be0d7c09983e70e621cbc39a8535126a1bf402340a1817602840378083031e14cc16f835f02660f9c01b820302561d0c3d7872902a61dc40d9858b0a4a176c49b87868257080c0508037017601bc041802f031e14cc16f835f02660f9c095815702c2198c48285e908c6189c29886b882c30d7c1f387490fae06cc15e8aeb0a621f8a0abc9470dc104ae398872f161e241439240ef8ace) (ReplayFast.packedGroup 6 0x6041a580e0806314bc0a88135033212b41228261027600c426f875a81c308fc11d80e1073900c60da8147096612c420f818f02c609dc4fb8164803710c410b8097028608e42978151026a06640b38137028e12cc258841f0322063c256811d04ce055400d824504c219cc09d81b5006205940b1826b04f209ec0b482c30b26176430e89d105c612a411b83cc82d312cc258841f031e0d940ab82af02be11ac0b4860f141204f443941698bde186c0b483c5078203ba0b4c5ef0b7e08fc250817b0299058e2a6879b0caa0dac2df823d09aa08ea018c4ab04ee19543cd81790b7e26841b68215071608ea00dc14704ce059c2a4867b07da06bc018806100be13cc27f801b092a0d62018c5490cf606bc1f7852f02a204d40cc841f0062018c0b181690422056a15cc36502ad05a652689a5042604ec0ab82a1036a0d9455a4163867a0a941508229022d00c62a4867b035e0fb41f7852f02a204d40cc841f0012058c018815706ca05a40b2819d819620aa0b4c285105900c61d1839b0732002442483e30bba1b8c18483250061058e0d78b0306b2141c0cb866d033a05a415c41558862085c04b8143047204d409b84ad02aa152433d81af152e041417541558862085c04b8143047204d409b82cf028e099c08e852f02a206640b38191031e12b41228673055e057c18582eb021613cc086892502c6059425582770cae19540bc8154861706c454b43018762226a16ec3bb04590ab629781508473064409b81470ac205ba113c5ef0b7e0fec27384e9093e12740c083d9044e0e2407183cd0a2209020d6c511078a0902077c4a9078e05ec1b580ee8303139c274849d0796038c070831682f317bc2df89d101c20d9a0aac61b0bde16fc259841f02aa14440df81bd027212a411c83cc82ab12c4259822d044e107c11d823d094205e40bd80e302aa0eec1c482b505ba0ab209bc4310a52085a098c5ef02620c7c1e341318bde17cc2d781bd02a9026e25786130412026a06cc4ad13e9020e21284e310a501c624481ad0262140c038813701b101c60ce8180803f10b4215885b0bde23e448080830b5e01c400f42fd8e5a04ec2b186c085f70a2456386130012137c05e865b08ae0e82056c15702ca0544119836505a501060a1815706ca10140c883d31202010457585db05b6194405684df0a99019e05b880300ce268a178c1b515f904ce23e8132859b11ec16642ef877a0fca175c3bd08290b861de83f085bf0ef419042cf877a103a062c46b018904ce10e8132859b013422c42cb860215b20cac0630329061e1de818680070e9c00140b1874e02c2162c80102c1095e244825681070d7c04142b9809a1472009c4830025007e00f8440856f120c2e042b1891e22e2157c3ed13d908ae298822a853f2d0c0c84291946e0462147cad302c90a36568815085172b3c08e427f95aa055a13eca81023109c63a0814284db299c0a34027855e009a134c2f30cd502ce1e780b2814b24ac16783b10c62132a002c0050149099e00289c8811f0014047412b800a04aa056c005015902ee00280ba84bb001428941ff800a07fa129c0050989091e00284ba8487001425e40cb800a032a046c005011908ce00289d4845f0014208422b800a135a112c005169508860028a98843700145ad4219800a2d2210bc0051681083e00289ae8407001456641e3800a157a0eec005149507660028a6283a3001453e41ab800a29220d2c00511d5066600286b4832300143e8418f800a1a520b7c0050efd059e00287ee82cb00143a74161800a1fea0afc0050f25055e00287b4828700143d2413b800a1cda096c0050e31047600287e6823300143ee40e582de08a401d40db87020e141d182b8818b10741b2868b05ca17cc06d40c3800a1d3c3da8b330ecd02ae00287b50f261e9438087dc8153001429980b30f6a0d9425d87fb0d4e0f1a04bc0050fe901be0028a3880a713dc0044037800a1a543b387ef01ca038409c401987622352002c157000a030c3f24005800a030c2914005800a00dc1b28a9d01650016029809704420064002888d034900de0618053012e0064110888d0f650016062806f06ee001409d803704ee04640548053012e059c42140a981862952002c097000a107457d80c30fb5001605582e500a6025c1c38529000a00bc46585ed104217a442184670a6602cc2f780a907ae0f1c08e806f06ee0f2407188e5151e09c40c8833b028502a60298097070e14a4002802f1086119c05580c30c461f2420e81dd11c900de06187cf0a96030c05580a91196179c52a89890cae29a200cc0530c4604b401b800500321f6c04b8053025a00dc00288430a5a02cc1af80ab08ce098411088bd083e00644c4415d848a056e15f8548812f014c447805312ea025c299852d0355030e4ba8052812f030c04b812d92ae014a04bc515025a051c294809700a600144ba815a825b04b40b2806f06ee057408c8277012e05820aec0b3025a0fec2a5809701560c0c029815d003214ac423846702bd05760b2812c82b704b405987e5015601bc1bb87b30cc6052c39a412d83a2014a061c037000a14ac01b800500320dbc059835f00de0ddc3f2812d0e6a29d43f640ab82b602ac3c2803708a902ae0558b15023102ae0ad80c302ba1244055415d957a21142a5820b00a6210c107806f06ee)) (q (ReplayFast.packedGroup 6 0x152413080270a5614bc0a8813b048a04d4014823301be26741c2815700ee0d9417840df809619dc196867081770fb402586770a92098418081350a5e14a4295855d0e7602e43f987970176058c07687eb00521f84237841f01bd03b6130873b08da109406fc5190d1618d43dc85ab0e42276205dc5290a561fcc09a82130e061ee41b289f70cd21faa059c16b02da125401d4071822606c42858b0306b60cbc08681070165009e0138031830a02ea013c1ff01be03b4018816902c6009c0ff803101da037c03881610a560974077802d027606cc0888163004e091c0ff803101da037c03881610a560974077815706ca00b409d81b30eb6011426f84ef02a220ac13640ef82c214ac0d88233084a12240be811d0cb201b44b78079040901c60b1802703fe00c4076802d027606cc06f804f04da15640c8404f836214c40b980530912125423e82330221009e0ff80df036200b40b1813b0366063c0768031009e057c01381850a6205cc29a825d000e014c0a8852908ce122423e816104fa08cc08e818d049a183c04180710a8604ac32486430c9e09d42c9858101c20db41b5800080e306141eb8190804f058c013826d032214ac2ac8160804f07fc07680df009e04fc013804503b9009e0ff803101da037c09f875b00e200b4136816302a209dc0fa81ff006203b406f813f032211f412e804f036204ec0d9875b0a162c0c1ad82a909be0bcc19f832d146a0cbc0868107133a14fc0598271004e0fec1af80ee827f09b4027813f0282037c0ff816302c205440d880ed006207d40c082a90542044c0ba418182c606440b0825d023a09b41338007005a063c122813502f309dc21283fb095619542df861b02f22534071812082eb0a6453582950a9218ec0cb413f82c604fc13681418a7e06aa027c1ff01be03b40b480308023125415880a5009e045400840b5822602d2031c3e907ca095418285c680c3256c228844f0282076a009c01300c2018a0b4c07907c5058e01681fb05fa1cec0acc55d0e5903b6018802d03fe037c01e815903f60bf4076873a82b307d401880df02b207fa01ec1b1007905660d88159007a07720acc529011e062c150853514690446072811c81f300e424a8a01031205d2018c02d110200c409d40df9482025a04cc4cb022a09641514011875600e404c80b501be002400880f916c903b62ab8738816b02d404cc3ab122d014e0d8892512de014a048c55d0e8900b63a28165005a1d442b18164806b099401a4011943e004203cc325092a06c40d080d509e2004a031c4950362018c1aa862f01a901c608982f280db06c4349803d899a19dc3398078806307e40964007800e025a00dc19102860f4c1af811d031e055c123820f15d60da42fb858b01ca16bc2ed830306ea0b04076803c800f00c40a3800702ce006c0488071013212b408c811d084a121c0c8818502860f4c0c2835f00d9043e1e9835f1645026604c801b023212b424481b1087e142c1968b02800f026400d8119095a001a072c24702be043c0ab4007925612240d88007087d02660188147032214a40b0856702dd01c600d81190062051c256809708e226ac0f984ef087e2d3c04c834100e102660ac850480e30c244cc4031812e006c08c803108ee01c42a580910322059c256822f036207742ac817d0a1625bc01382f31332224c0aa826b006a19cc08882a4808306c407281d2804f06c408c847702c21d6c338843f16be13c409a82b3004e02640204031895a006c08c809100e200c40b140bb826a0772018c167023a1094133854b028606441af83fb07a602ec3cd85e903b20774117842703621224297813b09fe05445918277025a059401886d882c704d40d54071835614bc038822f003604642a584ad03b2152433982d1091210fa038c22f003604642a584ad0cf6098c03881d882ab11dc582413f8a5e058209bc1b5026714d40a84131836a0ab2048c131012204ea098c1b502a2047e29a82528123025c00d8119095a166a00dc431042e006c156404584b61d6c338854909e218ea00dc431042e06642568167096212cc2188217012e04dc00d8045012103be20f879a8123051c259841f0322024424e80ef0b2617dc09a83d3078d03be1af8134812306440c780910269038620f817b024e04fc08f409186be0f4c2c9879b0bee09e413d84b7078d01161188167028e107c0c78511019606d409d804504ce08bc13082090a92066409a83d1026219542a6826b0cd900c604f80b70061011611781b50276098409940319362055a00dc1370862025c10b8167095a050c11c852f02a2006c01885490cf606bc02280cb036a04ec526820902b5011621880970472050c10b84ad02ce04dc00d80310a9219ec0d783d10a5e054409a8199028e12cc258841f0322063c022813b149a056c0fa820902ca09dc048854d0cae19542df85ef0c3603bc2c984a10359024613b81af095a137c11385030b6a0b3404840458862025c10b8239095a059c09b801b006215241e881430a5e054409a8199028e12cc258818f01c2092c10a815509ce127c0c08045073a17ec07185c5048105562a4867b035e0fb42978151026a06640b38147083e11f40748b030f360d0c15c40e1895a15241f683d10a5e054409a8199028e12cc258841f031e03840a3818f01d2058a070c4e7093e) (q (ReplayFast.packedGroup 6 0x1043a98211008e056c15f82a9095a19dc07988e7086d011e0b582450ce60724191812705b9010623486350c0a007431e810901c212c4232402582d606c401e83a704520244012806702d60e9c012806b026a14bc2948a6b05d605d41cc82a91052151c4ce402582d60a8415386730a8e26744ec832d019e141c4f2867c802f005c0b58189001614bc295802b03620094024816b0422157459a816b03621f2439687cb0f9a1e2438788df1466081c31a86390c0a16ac4108653027a02cc0928835039212b40ae4025802e062400581350a5e14ac0158529004e1bf40208085095a05c433b89db01d60acc2ae8a470f921a143e587cd09861c3c3a2875d134e180c30c8811004a0482020c55d166a009c28c863310221bf4261870f0e8a0094023401782d60624005852f0a5206c400b803d074e08a402580910ce60aa4336811300ce05d200bc16b0312002c295802b04ce047429481b1002e0104024c049092a0a144b888ce808305ac0c48529001614ac015811d04ce005c1088199000e046452381b102be11ac0e080bd0082056c154866d057e133c33b80f303d2036c57880b2808305ac1328547022e0334153838504d60acc45f854c802f04b409d852f02a206d40cc8167004e059402084ab121a0092005c02b031214a40b5800b007a14ac5238091002e1f540a387e10f2e1ea456f87eb166a01b42d980b9026a01ee1af81ee80db1fcc39d869d028e009c3a98519036618d4302885b003a20dc46e812701020fa40a083610be5005e03d808d02d60624005803d012201ec01580170b6604d459a855d00d9005e09a855d002d01ee015852b001605ac0c4803d0122001c0b3819100f60472048c0b502d101ee0a1811902be086c23586370c1621a440c813480db1f24031c35f0e5a1f2c3c488df0eba1074375869f0b12071c18740178f921cb43e587890e8a10740cf400b80560624294816b052e14fc005852b148e0214256867701d601b43f987d5028e1a7439d87e10f521c743f5820700fe11a458586350c6618142d5807b002e269c00e81cb06e22acc031406d80da04d2042c16b0362125420d867307c613fc2a484f3034627ba036c52b00da02340158a4706be14bc2ae80718f921cb446f870f1046081c01140178372005a036c02b0a56291c09d8143032204b4098810e801700ac0c4852902d601c40a3873b0fc21e5c3d48adf0e3a1fac59a8a33001615ec103807f083a18d41b183d100d901c609a852b005602142978071011b15743ce4085948e046409d815f0286001c096811d08d6069a038c15906be2cd40c181810aba1d743c488230dd501b630285ab002e2afc2a4402b82d606240d8852908fa00ac1a186970cca02bc00484df01fe01b4058810d158501b623e816b0b82009c29786fd026a065c0d88041008e1a7439d87e10f2e1fcc38e876b08de107c28c86350b56186c4698121095a19c45818aed065a152412280b6808f009c37e81a1033a011c0ac80910aba1a143ae808b0e1e09dc28c86350c6618142d585bf0c3617cc328801d11a610242a68121078612c407d8240808f107c0ce4041804e04d4297818f0276051c003816704660594096819902a209dc2a686570caa16b430d88d3024100ae0c4847d02d606c4020802b05ea106c339804505e614242308620808b2144082808c808314a402080450f3a15743d44045808205ac0c481b108fa066c01381970a52011c01e806d008a1d6c19f86fd09be0bcc0388ac304d6021439d87e10f2e1fcc3a9841f033d02160d0835f033a107c2f9879b0c6a0aac042419d8aba1f32023c16b036211f40cd81970a5204d41af819d0e761f843cb8753008e067a0cec19d034315743e4419d86be011c0ac802701220d7c0d9819f039a008a020c16b031206c423e819b004e065c29481190276051c0a1821b000e08cc0b281b3033a00f403680450eb60cfc0a882f304ee01041af8070833b05ac0c481b108fa066c0b281b30322050c096810f0269011e214841f0f1e11bc15e804683370844316803b113d010623e858905a6207409e843d024a01020cbc16b09d612fc3ad41898a5207620c0c7c90f3e060438841838f961e84389818187a62322084c41d036618d431c863d0c0a16ac2df85ef0c3617cc4d0882101c2060c073836d14b20e5c1c9827301be053411e824b027102de2d589dd039502d605b858f016a1b64084404982d608441d184fd1442012439e41798e8a066c387416d86be25a206fc3f901bd01563e687450f9601543ae416b8a52078a0a0c8dd0281044623484e1080a0d3c17482e702222c2c0fa81c1013e18a40bb85e7037a06fc32b81e0822318d4319861b0be61944211854d04f209ec0884163882e08340334141803a085200bc4ad0cee10e421b80eb002d03f60fa80fd004d04fe2fc8760818306dc060408b8f9211bc3c440498092022a088c1bf046a209c18f831d08e5041e1fb83fb0f7103be237879681bf0ff41c440478e2a011c103866e81771264003818f0946079c252409782ca06740a8404b8322025c05d80df009603b64fb811c809704d405d83ed01be084c381852f02a2012c33b854904c204ec0da83010a56059c21280e481bf14ac05d8167000e14bc0a88529028e063c1f6804b0cee1524122813502ca037c08e826702f1037e1f6804b0cee) (ReplayFast.packedGroup 6 0x1c6a032c00b0f4d018e00587e880a3002c3e9404b80161e52020c00b0f6d00fe00587de807b002c3b44013802600ee005829080730e8c0d8803904520c9401f82ed0075004e00580130516002c03782c90016012417e8535051a06d4025841d030a005c2d585f306ca09fc585804101d6092c469803d0395010600581d1030a107417e81b50be60d9413f836d0a621fc407b87d30d3218e40208821051e0a2422382fb05aa04ba025c00b00920bf429a83130519011e1bf838307a201dc022403d8e3601dc21a89d906660bba01dc0d5028a021a009c00b002614c40ee40138016005c024818505fa01bc0e884ef0a6a0a3402789f70026031c147827f006a158c0c6802f0bd205e201ac00b06ca18443e987050e3500960058024805713bc3ad4029846604dc2c5402384a204a42874017802e1e8c00b87db0016005c011853114ba14d40c2835f05fa1d943f681b5083e162c321802107ba2b8a011c00b002e2952010c00b0fed005e00581d10016008401381df002e05840a1819107ce04ec0c782970092152c0c285310a6a0d7c00381670466054412685430c92190c2ef85810b9a146c09684af048e02a40fe842f07920cec55380e303260142010c00b03a2005c0a181190042057c024803d009e0472010c0170286002c0b0819107ce04ec08c8021023a1074024818506be04dc0118b23025a00a40b44023801614c409b8007030a058429a8151049a1b7c2a1812d0c9212bc10740218016058409d8049030a14d40a886df025a004e15b80290025005e005804b00160a44011822f004e005c01a8021166a01240c285350ac6018a010c021005600ea01ac00b0046005c013822f008e081c3ca82ff0fa61c6c237802b0fd21074024803500f60612015c14f04d20a1c0f84023802e011c02481850a620d7c117804f004600aa027c4ef015d005e005804b0016005c117802703ea011c103849503620adc02481850a6214d4144835f148e178451089130dce1c6c2b18070802f002c00b804b92d61e9a00bc00b0522002c0e88047002e002c02481850a620d7c52380230be60b2414540238a6a012a00bc47b008e01240c2853109de14d41af804b0046005c2b1804f0e1d008e011804f80522492025c00b036a0a32024c00b03b9011e00582fd03b901160e585790a8500f60058161030a14c41af83dd000e219201ac5110386071421d4029836208a407c40258c662acc17c401786be1b7c3af8763083e005a011c00b0fbe184438d8769040e01fc0da8022804306c423e88a8802f01fc011400d86d60db41cb83930272037c0a6400b801a05ac0c4800b098e1224349893b0a5606c44b7817d026a00a401a841b004a19cc16f85290a92021425c82e1013a0bcc16380f110a201d2006c16b0312002c26384890d2606c44b78211050a0a844498672801700340c4800b002e00d401085290f7100d6294804a804314a4010402b948e2cd4403402582d600f40b440218016008400b80270312003409a852b06ca05ac3f087d50ea61fcc39d81070366107c2d085f30b9e18d458c8519007a05a407740218312003400b81350a560d94005816b028e091c119813b02ca14bc0d980c3007a013a00bc00d001614a43dc800d001606240b581b1042214a40a387e1008e1fac23481350faa041c1b2852b148e005c13088ef004a016414d87a9050a19dc024896f092a1e5a00bc189008a0d9402387eb028e05ac0d880b90e7617cc0bb89310c6a027c17285190db21e5c10384950e3a00f427f400d8a5e005c005802b0312152c010804b004e005c005813503421bf4006852b02d600d40ce841f08fa10141b285f3126217a431a82db0a3211742ae808b00f205e2025c16b04c208741838059053614bc0818677009605d2006c135002e002c010852f001a0d94015400d804e1bf400681a0809705ac0d88495083605a4339815a809305ac13088bc808f27dc0b5404582d6084412d82810cd900860b581890a5627dc09a852f002e002c01080358aba1f2a010c021005715743d64021948e06740d083650aba1a14088875c802f14ac08c8233002e00ac022811d02ca002c0ab814306ba06240b5818f0322091c01a84df0eb600f4032812d0276190401040358016091c0ab814306ba00d2022c00b02ae050c1ae852b02ce138412380358a5e025a015c017028606240b5852b04660464076816b0422002c0ab835d031214ac0b38007036213842ea815f048e125420d86730cda0aa41358281050a1e6c0a8896f036a19dc14d813a802f06240b5852b0466002c0ab852f026a05441b28405005605940658277002e047423e8093004e025c2d880ac802f112400b402b82d6062429781510a5608cc10889f7004a04ec0da8016804b05ac0d88261149a0174266815a802f06240b5852b04ce04740058157026a10141b2852f02a206c43cd80e501d2125420d400b82d606240d88529002e002c26384890a561a4c0148091004a0212014c4c7052500960c4801700161224263816b0d2606c44b7817d00520bcc0aa8999006a011200bc52902d6098410e8059060e14bc14d81030cee075c09180d7001e058c0ba400b831214a40b581b10056002c295852f026a291c012801710ae1f540a3869d0e761f8438e87eb01721dac17b84690a3218d430285ab0be603dc00e88d306da)))) (q (q (ReplayFast.packedGroup 6 0xbc01b8225006606141128413139a1fb43c887db0f461af43a640378092007c0278000806701240c2822b0826007c3ab87590ebe14641ee850c805f01bc02480010057002c02d802a80530174005400d87ba003200fc1a5045e002c01480490a6206142a583030002003c1ef80330416158c046802d010a00bc3e6879d0e1e05e432083dd0bd2107c00f40338016000402483df0052003c29881850066158c01d808d005a1f34387841f010a00bc13740298002009e024847b045e008e00584ef0412213c30981eb02160cd4044401786be0752000c06f045e002c0008063009200f400b804b084e0144236853100e2109401e8075030a00fc28c86350c7218cc42d88211022174c05780830cc6010400c801b00da019c0dd862713420db4011826b004b002c10e869b0afa045c333805f0051008e0dd86af03ca028c0fb40178016109c031801d007e2c2c31a800b0a6201c40c281b10bd6005c0368087006a06ec02c857d0082189c12f811702020d7c333839b0746019200ec00f0015000653d800b084e08bc045800108d2158c3e440018116000402488f7001614c420981850c0a00ec2b189a70f3a20341af800f0bd60152000c0010089006e005821f00050066005828900ae213c04d80bd088e1b8a000c563000211a43e440018a32002c0248013036208742b18531082618d43198811011a00040058605009214c40c2803b00aa1d144d3883506ca1abc1598125010a04f42a980b28003002c02485310826291c04686350c0a16f432280130ac606141358059048a150c30d85bf00aa1f343a2836d06d60efc07382750236000200bc4951079004e005884f051217ac2be801100ba034c0bf400b80de08bc0058027009214d40fa828903621784153808101ea027400881ed022d00460d884af049e05cc54b80d08017002c117400d87ae1e72005c04905fa003400b80110026055c0358185048e002c2778535169e054416d802280170614035819107ae055c1b28531000e059c09b816508620474212862701ca164c2f484870bee1924491800b0a8604b418d82510032006a009c011002e012417e8531030a0034218801302da0074020806500da01c402881b307a60fdc5028067004a018c2778535169e00f416d8a8f0cba17a400f8303009d009602083f700da01d421289310866027c1358489036208a40b480790662027200ec01100920bf40c2800d003a13bc29a8b4f05b60214017808d0047052c4b2401d8022004c00b800d0092061429882fd0072007401b895107ba158c016802f05950076029801c802700440248185001a004c020805107ee00940118062804b012417e801700da06cc0c2801100820d942988071001a10943138025126216d428c809f089a029404940138092003400980238066013a009c00d0092061429882fd002200e400b80230026014c0568425008d014e1418489036208a40b9809900a5008e02481850a62004401c80170046047c01b40478ac60214016802f0e1e06cc0e740378ac6022c042808d005a00bc387842504dd008e052800c8023005c02482fd0a6206142a5853510da008c008806b02ce001c0a88143049a0f7403080368023008c00b80490a960bf44368531030a0034030804700ca01c4028806306be0f4c2128aeb004a2c8c15988ab00ce12240d88229087e012c41e84c9002101861ef804e808f012429882fd0a6a008c01c8017030a011c046824d008a10942b1802d0f3a1c3c1af8682808f012417e8535002e007400640458ac61f2a01cc5630f99007624481b1045205cc02984cb022a06a406a801c8047005c024854b05fa21b429a8531030a003428b8023032201ac0b3800702a20f5c126803708e219940ca8203025e287201bc06b0a86190c2c0864b0c3e05440b2818f023a1094073824302560db41b58273072e05ec0a9823e804700340248517002e0bf42988185004601d403680710096013c24481b100c610942368519004a0db401b840b0a9e2c6a01bc639104211b4563802904d603742a88373017d00a622385550012137c07f8060804700340248517004611c43328195025e18fc0044023801a012428b82fd0a6a00762b1808d053e028200bc049051214d400681b104220a84153808101ea095a009c0130a32158c14f40138c6a18cc0c685d3027e1d72006c0130276005c024806f0a6208cc003822f032201ac0c283d702320074006815706ca00a43218543049a14d4046400d88ce14c409b8167000e0644035818507ae063c29a80b102a20474126846b0a86057c324864b0c8600e42d685930c3e1734096883906da039c03e800c803b14c409b823302ce001c0c8806b030a0f5c08c802302ae0d942c485a1103a176421c801d001615dc0938535006d008e2988137000e0614035818f0a6a054412680450a8601dc32486070b5a008c21b82b3086a011c09683a300fa02a40af40b18686013a006c129024e003427280ba8153181c15d8439086e08b409382b5077603042c9400b801602a2057c00b030d02b60058ace813f002c55240038016000a04ec00b0315025e00586108127002c16240918016085a046c00b0519022e005828a810f002c3004085801609fa040c00b146901be005806e80ff002c16b407580161a62038c00b0fe101b6005875080d7002c0b040678016) (q (ReplayFast.packedGroup 4 0x3e000806a80170164005400d884e002a004c5eb0015000e04a800a8003047c1178001002a01bc005800f000600240248185009e109c006803d007e0194031806d009601440dd807a801b01240c2808d001a022c2b1803b005a1e7400b87888007002c00480010006010c213814880070124001802b00dd000e00480010006004200ac0090023008c2b180148007002c0048049030a00040fa800f0006004401e803f00c60104036802100950046005800103ea0124001800f001206140458563005a023401d808500421e22001c003001500260058049001217ac03740098016012400081f5051228844278aa900de002c16a89450012003c00984270022093c16c8348804701b41008066804306ec06240158e8a08043874001802a00840058049030a0054017804106ca000401e84ef0046012c027803503e611c45a7813d05b60a74036807f0b72173c46c822300cd00d62988185007e025c237868b03760a740364023845e002c23d802300da003c03380a70a6206140288035124607cc2f8813d0b7601a2017c015004208bc000801f80c2012200aca7b0016007c0008037005e07640c287a300720114122807300ee0052022c37d001500e606c800a805f0004017801e8067002c23880c8805f1364005401f94f60124115801f0002) (ReplayFast.packedGroup 3 0x9c00140118002000c1868090801b012414e8002801708bc001802b009100264fb8003845e00340078001009206140c883d7000614c4003811d001602ac123815706ca059c2128535003a0024061400b8002000c1238049030a055c1b2811d0a62059c21285350026032c061801d01c9000e0008049030a000c0a1835f0029000e0008011001e047408c800302be11ac024818503220f5c29a801b003205942988167084a001c00a836d011e002c012824515c2183a00ac001001e01240c2819107ae14d400c811d0a62059c21280070486190c0478543048a002a001c3a303621254014804d15da000a008c001031d))) (q (ReplayFast.packedGroup 2 0xc41af8009002205bc00985310a6a001c11981510196092450380048027078c008c00f00020024008800b028600c41ee835f0006091c02484ef0a6214d411981510196088457582db0cbe0862008c01f0005002600780010016050c01883dd001205bc00880130436277c2ef8649000a092409981e28027) (q (ReplayFast.packedGroup 1 0x3c00080030016001c238800902de004401c81f30a6a04f40a88249000a19242db800d02ca03f44a1401183c600260018033000f003c000800b0286) (ReplayFast.packedGroup 0 0xde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h44 h56 h58 h59 h64 h84 h112 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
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
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1385,Z2389,Z3774⟩,⟨Z440,Z1561,(R u84 Z2682 84),Z3921⟩,⟨(R u71 Z717 71),Z1798,Z2888,Z4014⟩,⟨(R Z1056 u69 69),(R (R Z2166 u105 105) u122 122),Z3341,Z4100⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1414,(R u57 Z2496 57),Z3823⟩,⟨Z477,(R Z1635 u128 128),Z2710,Z3942⟩,⟨(R u65 Z821 65),(R Z1902 u69 69),(R (R (R Z3101 u122 122) u123 123) u128 128),Z4049⟩,⟨(R u71 Z1155 71),(R (R Z2222 u105 105) u123 123),Z3486,Z4117⟩⟩,⟨⟨(R u70 Z272 70),(R Z1454 u61 61),(R (R Z2589 u113 113) u122 122),Z3868⟩,⟨Z525,Z1716,Z2784,(R Z3964 u112 112)⟩,⟨Z916,(R u71 Z1991 71),(R u64 Z3172 64),Z4066⟩,⟨Z1269,Z2283,Z3593,(R Z4136 u56 56)⟩⟩,⟨⟨(R u71 Z312 71),Z1520,(R Z2643 u113 113),Z3903⟩,⟨Z590,Z1749,Z2817,Z3992⟩,⟨(R u84 Z984 84),(R u57 Z2072 57),(R u64 Z3274 64),Z4084⟩,⟨Z1330,Z2337,Z3712,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1402,Z2396,Z3780⟩,⟨Z453,Z1567,(R u84 Z2686 84),Z3925⟩,⟨(R u71 Z729 71),Z1826,(R Z2910 u128 128),Z4020⟩,⟨(R u70 Z1102 70),(R (R Z2191 u44 44) u59 59),Z3376,(R Z4105 u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u84 Z1418 84),(R u57 Z2503 57),Z3837⟩,⟨Z490,(R Z1639 u128 128),(R Z2726 u61 61),Z3949⟩,⟨Z863,(R u70 Z1935 70),(R u125 (R u121 Z3132 121) 125),Z4053⟩,⟨Z1198,Z2257,Z3563,Z4122⟩⟩,⟨⟨(R u70 Z277 70),Z1485,Z2594,Z3876⟩,⟨(R Z551 u44 44),Z1727,Z2791,(R Z3971 u56 56)⟩,⟨(R u84 Z928 84),(R u71 Z1999 71),(R (R Z3210 u122 122) u128 128),Z4071⟩,⟨(R Z1291 u58 58),(R Z2299 u61 61),Z3611,(R Z4140 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1532,Z2649,Z3909⟩,⟨Z612,Z1763,Z2821,(R Z3999 u112 112)⟩,⟨(R u84 Z992 84),(R u57 Z2080 57),(R u64 Z3283 64),Z4088⟩,⟨Z1365,Z2342,Z3718,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u84 Z1406 84),(R Z2430 u112 112),Z3787⟩,⟨Z460,Z1578,Z2690,(R Z3931 u56 56)⟩,⟨Z768,Z1847,(R u57 Z2928 57),Z4025⟩,⟨(R u7 Z1129 7),(R (R Z2195 u44 44) u59 59),Z3385,(R Z4109 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1428,Z2541,Z3854⟩,⟨Z504,(R (R Z1687 u105 105) u113 113),Z2759,Z3955⟩,⟨Z878,(R u70 Z1947 70),(R u125 (R u121 Z3142 121) 125),Z4057⟩,⟨(R u84 Z1207 84),Z2264,Z3570,Z4126⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1499,(R Z2616 u59 59),Z3880⟩,⟨Z557,Z1736,Z2796,Z3975⟩,⟨Z937,(R u71 Z2004 71),(R u125 Z3252 125),Z4075⟩,⟨(R Z1295 u58 58),Z2329,Z3641,(R Z4144 u112 112)⟩⟩,⟨⟨(R u1 Z373 1),Z1541,Z2674,Z3913⟩,⟨(R u70 Z668 70),Z1777,Z2838,Z4006⟩,⟨(R u84 Z1001 84),Z2122,Z3320,Z4092⟩,⟨(R Z1373 u123 123),(R Z2377 u112 112),Z3724,Z4160⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u84 Z1410 84),(R u64 Z2443 64),Z3801⟩,⟨Z469,Z1616,Z2700,Z3935⟩,⟨(R u1 Z798 1),Z1851,(R (R (R Z3076 u44 44) u58 58) u59 59),Z4029⟩,⟨(R u71 Z1146 71),(R (R Z2217 u105 105) u123 123),Z3433,Z4113⟩⟩,⟨⟨(R u84 Z187 84),Z1445,(R Z2563 u58 58),Z3862⟩,⟨Z512,Z1701,Z2770,Z3960⟩,⟨(R u84 Z886 84),Z1958,(R u125 (R u121 Z3149 121) 125),Z4061⟩,⟨(R u57 Z1226 57),(R Z2274 u112 112),Z3578,Z4131⟩⟩,⟨⟨(R u71 Z308 71),Z1510,Z2626,Z3885⟩,⟨Z574,Z1745,Z2802,Z3984⟩,⟨(R u84 Z978 84),(R Z2059 u112 112),(R u64 Z3267 64),Z4079⟩,⟨(R (R Z1319 u89 89) u122 122),Z2333,Z3677,Z4148⟩⟩,⟨⟨Z424,Z1549,Z2678,Z3917⟩,⟨(R u70 Z676 70),Z1786,Z2849,Z4010⟩,⟨Z1019,(R Z2142 u58 58),Z3333,Z4096⟩,⟨Z1378,Z2384,Z3739,(R Z4164 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1387,Z2393,Z3775⟩,⟨Z442,Z1564,(R u84 Z2683 84),Z3922⟩,⟨(R u71 Z720 71),Z1799,(R Z2907 u128 128),Z4016⟩,⟨(R u6 Z1077 6),(R (R Z2167 u105 105) u122 122),Z3372,Z4101⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u84 Z1415 84),(R u57 Z2497 57),Z3830⟩,⟨Z480,(R Z1636 u128 128),(R Z2721 u61 61),Z3943⟩,⟨(R (R Z840 u89 89) u113 113),Z1905,(R (R Z3102 u122 122) u123 123),Z4050⟩,⟨(R u71 Z1156 71),Z2251,Z3491,(R Z4119 u56 56)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1475 u89 89),(R (R Z2591 u113 113) u122 122),Z3873⟩,⟨Z526,Z1720,Z2787,Z3965⟩,⟨(R Z919 u20 20),(R u71 Z1993 71),(R (R Z3183 u58 58) u61 61),Z4067⟩,⟨Z1271,Z2289,Z3595,Z4137⟩⟩,⟨⟨(R u71 Z313 71),Z1522,(R (R Z2644 u113 113) u123 123),Z3904⟩,⟨Z596,Z1752,Z2818,Z3994⟩,⟨(R u84 Z986 84),(R u57 Z2074 57),(R u64 Z3276 64),Z4085⟩,⟨(R Z1344 u59 59),Z2339,Z3713,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1403 84),Z2425,Z3782⟩,⟨Z454,Z1569,Z2687,Z3926⟩,⟨(R u71 Z730 71),Z1830,(R Z2911 u128 128),Z4021⟩,⟨(R u70 Z1103 70),(R Z2192 u44 44),Z3380,Z4106⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1419 84),(R u57 Z2505 57),Z3839⟩,⟨Z493,(R u1 Z1659 1),(R u125 Z2735 125),Z3951⟩,⟨(R Z866 u20 20),(R u70 Z1941 70),(R u125 (R u121 Z3136 121) 125),Z4054⟩,⟨(R u84 Z1200 84),Z2258,Z3564,Z4123⟩⟩,⟨⟨(R u70 Z278 70),Z1487,Z2597,Z3877⟩,⟨(R Z552 u44 44),Z1730,Z2792,(R Z3972 u56 56)⟩,⟨(R u84 Z929 84),(R u71 Z2000 71),Z3211,Z4072⟩,⟨(R Z1292 u58 58),(R Z2300 u61 61),Z3613,(R Z4141 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1534,Z2650,Z3910⟩,⟨Z633,Z1773,Z2833,(R Z4000 u112 112)⟩,⟨(R u84 Z998 84),(R u57 Z2081 57),Z3317,Z4089⟩,⟨(R (R Z1370 u89 89) u123 123),Z2362,Z3719,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1407,(R Z2431 u112 112),Z3789⟩,⟨Z463,Z1579,(R u84 Z2691 84),(R Z3932 u56 56)⟩,⟨Z771,Z1848,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4026⟩,⟨(R u7 Z1130 7),(R Z2196 u59 59),Z3388,Z4110⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1434,Z2548,Z3858⟩,⟨Z506,Z1693,Z2760,Z3957⟩,⟨Z880,(R u70 Z1949 70),(R u125 (R u121 Z3143 121) 125),Z4058⟩,⟨(R u57 Z1220 57),Z2265,Z3572,(R Z4128 u56 56)⟩⟩,⟨⟨(R u71 Z301 71),Z1500,(R Z2618 u59 59),Z3881⟩,⟨Z560,Z1741,Z2797,Z3976⟩,⟨Z939,Z2038,(R u125 Z3253 125),Z4076⟩,⟨Z1312,Z2330,Z3653,(R Z4145 u112 112)⟩⟩,⟨⟨(R u65 Z396 65),Z1545,Z2675,Z3914⟩,⟨(R u70 Z670 70),Z1778,Z2839,(R Z4007 u56 56)⟩,⟨(R u84 Z1002 84),(R (R Z2138 u44 44) u58 58),Z3321,Z4093⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2379 u112 112),Z3733,Z4161⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1411,(R u64 Z2455 64),Z3803⟩,⟨Z472,Z1619,Z2701,Z3936⟩,⟨(R u1 Z802 1),Z1860,Z3098,Z4030⟩,⟨(R u71 Z1148 71),(R (R Z2219 u105 105) u123 123),Z3436,Z4114⟩⟩,⟨⟨Z189,(R Z1450 u61 61),(R Z2565 u58 58),Z3863⟩,⟨Z516,Z1705,Z2771,Z3961⟩,⟨Z896,(R u7 Z1974 7),(R u125 (R u121 Z3150 121) 125),Z4062⟩,⟨(R u57 Z1229 57),(R Z2275 u112 112),Z3579,(R Z4132 u112 112)⟩⟩,⟨⟨(R u71 Z309 71),Z1511,Z2639,Z3897⟩,⟨Z577,Z1746,Z2803,Z3988⟩,⟨(R u84 Z979 84),(R Z2061 u112 112),(R u64 Z3268 64),Z4080⟩,⟨(R (R Z1320 u89 89) u122 122),Z2334,Z3707,(R Z4149 u56 56)⟩⟩,⟨⟨Z431,Z1550,Z2679,Z3918⟩,⟨(R u70 Z677 70),Z1789,Z2850,Z4011⟩,⟨Z1022,(R (R Z2143 u44 44) u58 58),Z3335,Z4097⟩,⟨Z1379,Z2385,Z3741,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1388,Z2394,Z3776⟩,⟨Z450,Z1565,Z2684,(R Z3923 u112 112)⟩,⟨(R u71 Z721 71),(R Z1823 u44 44),Z2908,Z4017⟩,⟨(R u70 Z1095 70),(R (R Z2168 u105 105) u122 122),Z3373,Z4102⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u84 Z1416 84),(R u57 Z2499 57),Z3833⟩,⟨Z481,(R Z1637 u128 128),(R Z2722 u61 61),Z3947⟩,⟨Z845,(R u6 Z1914 6),(R (R Z3103 u123 123) u128 128),Z4051⟩,⟨(R u84 Z1194 84),Z2252,Z3501,Z4120⟩⟩,⟨⟨(R u70 Z274 70),Z1481,(R (R Z2592 u113 113) u122 122),Z3874⟩,⟨Z527,Z1721,Z2788,Z3967⟩,⟨(R u84 Z925 84),(R u71 Z1994 71),(R u125 Z3192 125),(R Z4069 u112 112)⟩,⟨Z1272,Z2294,Z3596,Z4138⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1523,(R (R Z2646 u113 113) u123 123),Z3907⟩,⟨Z599,Z1754,Z2819,Z3996⟩,⟨(R u84 Z988 84),(R u57 Z2076 57),(R u64 Z3277 64),(R Z4086 u56 56)⟩,⟨(R Z1345 u59 59),Z2340,Z3715,(R Z4154 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1404,Z2427,Z3784⟩,⟨Z457,Z1570,(R u84 Z2688 84),Z3927⟩,⟨(R u71 Z732 71),Z1833,(R u57 Z2926 57),Z4023⟩,⟨Z1105,(R (R Z2193 u44 44) u59 59),Z3382,Z4107⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1420,(R u57 Z2506 57),Z3840⟩,⟨Z501,Z1661,Z2753,Z3953⟩,⟨(R u84 Z873 84),(R u70 Z1944 70),(R u125 (R u121 Z3137 121) 125),(R Z4055 u112 112)⟩,⟨(R u84 Z1202 84),Z2259,Z3566,(R Z4124 u112 112)⟩⟩,⟨⟨(R u70 Z279 70),Z1488,Z2604,Z3878⟩,⟨(R Z553 u44 44),Z1731,Z2793,Z3973⟩,⟨(R u84 Z931 84),(R u71 Z2002 71),(R (R Z3237 u59 59) u61 61),(R Z4073 u56 56)⟩,⟨(R Z1293 u58 58),(R Z2302 u61 61),Z3620,(R Z4142 u112 112)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1535,Z2655,Z3911⟩,⟨(R u6 Z638 6),Z1774,Z2834,Z4002⟩,⟨(R u84 Z999 84),(R u57 Z2083 57),Z3318,Z4090⟩,⟨(R (R Z1371 u89 89) u123 123),Z2372,Z3721,(R Z4158 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1408,(R Z2432 u112 112),Z3791⟩,⟨Z466,Z1586,(R u84 Z2692 84),Z3933⟩,⟨Z777,Z1849,Z3052,Z4027⟩,⟨(R u71 Z1142 71),Z2203,Z3412,Z4111⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1439,Z2557,Z3859⟩,⟨Z507,Z1696,Z2761,Z3958⟩,⟨(R u84 Z882 84),(R u70 Z1950 70),(R u125 (R u121 Z3144 121) 125),(R Z4059 u56 56)⟩,⟨(R u57 Z1223 57),Z2269,Z3574,Z4129⟩⟩,⟨⟨(R u71 Z302 71),Z1505,(R Z2619 u59 59),Z3882⟩,⟨Z565,Z1742,Z2800,Z3977⟩,⟨Z942,Z2043,(R (R Z3262 u123 123) u128 128),Z4077⟩,⟨(R (R Z1317 u89 89) u122 122),Z2331,Z3656,(R Z4146 u112 112)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1546,Z2676,Z3915⟩,⟨(R u70 Z673 70),Z1780,Z2840,(R Z4008 u56 56)⟩,⟨(R u84 Z1003 84),(R (R Z2140 u44 44) u58 58),Z3327,(R Z4094 u112 112)⟩,⟨Z1375,Z2382,Z3735,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u84 Z1412 84),(R u57 Z2490 57),Z3805⟩,⟨Z473,Z1621,Z2703,Z3937⟩,⟨(R u1 Z806 1),Z1866,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4031⟩,⟨(R u71 Z1152 71),(R (R Z2220 u105 105) u123 123),Z3437,(R Z4115 u112 112)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1451 u61 61),(R Z2566 u58 58),Z3864⟩,⟨Z519,Z1707,Z2780,Z3962⟩,⟨Z898,(R u7 Z1976 7),(R u125 Z3155 125),Z4063⟩,⟨(R u57 Z1234 57),Z2276,Z3589,Z4133⟩⟩,⟨⟨(R u71 Z310 71),Z1518,(R (R Z2641 u113 113) u123 123),Z3901⟩,⟨Z578,Z1747,Z2804,Z3989⟩,⟨(R u84 Z980 84),(R u57 Z2067 57),(R u64 Z3270 64),(R Z4082 u112 112)⟩,⟨(R Z1321 u122 122),Z2335,Z3708,Z4150⟩⟩,⟨⟨Z433,Z1553,(R u84 Z2680 84),Z3919⟩,⟨(R u70 Z679 70),Z1794,Z2856,Z4012⟩,⟨(R Z1027 u5 5),Z2158,Z3337,(R Z4098 u56 56)⟩,⟨Z1381,Z2386,Z3756,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1391,Z2395,Z3778⟩,⟨Z451,Z1566,Z2685,(R Z3924 u112 112)⟩,⟨(R u71 Z726 71),(R Z1825 u44 44),(R Z2909 u128 128),Z4019⟩,⟨(R u70 Z1100 70),Z2170,Z3375,Z4103⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1417,(R u57 Z2502 57),Z3835⟩,⟨Z484,(R Z1638 u128 128),(R Z2725 u61 61),Z3948⟩,⟨Z854,Z1926,(R (R Z3104 u122 122) u128 128),Z4052⟩,⟨(R u84 Z1196 84),Z2253,Z3517,Z4121⟩⟩,⟨⟨(R u70 Z276 70),Z1482,(R Z2593 u122 122),Z3875⟩,⟨(R Z550 u44 44),Z1722,Z2790,Z3969⟩,⟨(R u84 Z926 84),(R u71 Z1997 71),(R u125 Z3194 125),Z4070⟩,⟨Z1283,(R Z2297 u61 61),Z3602,Z4139⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1531,Z2647,Z3908⟩,⟨Z607,Z1760,Z2820,Z3998⟩,⟨(R u84 Z990 84),(R u57 Z2078 57),(R u64 Z3280 64),Z4087⟩,⟨(R Z1346 u59 59),Z2341,Z3716,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1405,(R Z2429 u112 112),Z3786⟩,⟨Z459,Z1572,(R u84 Z2689 84),Z3928⟩,⟨Z758,Z1836,(R u57 Z2927 57),(R Z4024 u112 112)⟩,⟨(R u7 Z1124 7),(R (R Z2194 u44 44) u59 59),Z3384,Z4108⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u84 Z1421 84),Z2511,Z3841⟩,⟨Z503,(R u65 Z1670 65),Z2758,Z3954⟩,⟨(R u84 Z875 84),(R u70 Z1946 70),(R u125 (R u121 Z3138 121) 125),Z4056⟩,⟨Z1204,Z2263,Z3569,Z4125⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1494,(R Z2615 u59 59),Z3879⟩,⟨Z554,Z1733,Z2794,Z3974⟩,⟨(R u84 Z933 84),(R u71 Z2003 71),(R u125 Z3251 125),Z4074⟩,⟨(R Z1294 u58 58),(R Z2324 u105 105),Z3625,(R (R Z4143 u56 56) u112 112)⟩⟩,⟨⟨(R u1 Z370 1),Z1538,Z2661,Z3912⟩,⟨(R u6 Z651 6),Z1775,Z2837,Z4004⟩,⟨(R u84 Z1000 84),Z2117,Z3319,Z4091⟩,⟨(R (R Z1372 u89 89) u123 123),Z2374,Z3722,Z4159⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1409 84),(R Z2433 u112 112),Z3792⟩,⟨Z468,Z1587,(R u84 Z2693 84),Z3934⟩,⟨(R Z787 u112 112),Z1850,(R u64 Z3070 64),(R Z4028 u56 56)⟩,⟨(R u71 Z1144 71),Z2214,Z3432,Z4112⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1442,(R Z2562 u58 58),Z3861⟩,⟨Z510,Z1699,Z2762,Z3959⟩,⟨(R u84 Z884 84),(R u70 Z1951 70),(R u125 (R u121 Z3148 121) 125),Z4060⟩,⟨(R u57 Z1225 57),(R Z2271 u112 112),Z3575,Z4130⟩⟩,⟨⟨(R u71 Z303 71),Z1509,(R Z2620 u59 59),Z3883⟩,⟨Z566,Z1744,Z2801,Z3978⟩,⟨Z950,Z2049,(R u64 Z3265 64),Z4078⟩,⟨(R (R Z1318 u89 89) u122 122),Z2332,Z3658,Z4147⟩⟩,⟨⟨Z421,Z1547,(R u84 Z2677 84),Z3916⟩,⟨(R u70 Z674 70),Z1784,Z2841,Z4009⟩,⟨Z1013,(R (R Z2141 u44 44) u58 58),Z3331,Z4095⟩,⟨Z1376,Z2383,Z3737,(R Z4163 u56 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1413,(R u57 Z2493 57),Z3806⟩,⟨Z474,Z1634,Z2704,Z3938⟩,⟨Z814,Z1869,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4048⟩,⟨(R u71 Z1153 71),(R Z2221 u123 123),Z3439,Z4116⟩⟩,⟨⟨(R u70 Z271 70),(R Z1453 u61 61),(R (R Z2588 u113 113) u122 122),Z3866⟩,⟨Z521,Z1710,Z2781,(R Z3963 u112 112)⟩,⟨Z913,(R u71 Z1988 71),Z3158,Z4064⟩,⟨(R u57 Z1235 57),Z2281,Z3591,Z4135⟩⟩,⟨⟨(R u71 Z311 71),Z1519,(R (R Z2642 u113 113) u123 123),Z3902⟩,⟨Z579,Z1748,Z2806,Z3990⟩,⟨(R u84 Z982 84),(R u57 Z2070 57),(R u64 Z3271 64),Z4083⟩,⟨Z1322,Z2336,Z3710,Z4151⟩⟩,⟨⟨Z437,Z1559,Z2681,Z3920⟩,⟨Z686,Z1795,Z2858,Z4013⟩,⟨(R Z1053 u69 69),(R (R Z2164 u105 105) u122 122),Z3339,Z4099⟩,⟨Z1382,Z2388,Z3763,Z4167⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
