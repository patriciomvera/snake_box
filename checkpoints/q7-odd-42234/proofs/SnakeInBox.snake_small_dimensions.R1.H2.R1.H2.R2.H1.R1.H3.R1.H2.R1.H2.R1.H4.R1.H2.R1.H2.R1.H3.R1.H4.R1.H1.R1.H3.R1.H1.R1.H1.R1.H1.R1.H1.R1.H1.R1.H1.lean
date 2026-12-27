import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1821957 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826572574827) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 3244369) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 53332555817037)) (node (node (lf 117108525703317) (lf 1085498367919390896) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417261) (lf 3506547) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 140202833862815)) (node (node (lf 50031738740763) (lf 140203773386943) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 1695823) (lf 13134550210374361710628)) (node (node (lf 53328528777241) (lf 3178789) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107974313) (lf 138553766936676) (lf 101717107974313) (lf 101717107974313)) (lf 990910679573102740) (lf 1925227))) (node (node (node (lf 1417373) (lf 132507192090855) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 3440987) (lf 26940786663461) (lf 26940786663461)) (lf 1144019321196232862) (lf 123709890978005)) (node (node (lf 10256632915856673923090) (lf 8523800679) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12685025453) (lf 3441023) (lf 12685025453) (lf 12685025453)) (lf 12101460473105837752328) (lf 53332689952801)) (node (node (lf 1286173) (lf 3326211) (lf 1286173) (lf 1286173)) (node (lf 33538661834773) (lf 126456320278586) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 1062977070777794724)) (node (node (lf 6644097059) (lf 3260715) (lf 6644097059) (lf 6644097059)) (lf 33539064487963) (lf 122060287959238) (lf 129207851638955))) (node (node (node (lf 5570207763) (lf 9372026984762366017742) (lf 5570207763) (lf 5570207763)) (node (lf 101716705222823) (lf 3342691) (lf 101716705222823) (lf 101716705222823)) (lf 15235375299) (lf 9298167940976811344076)) (node (node (lf 963870386419859607) (lf 8523833451) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7449600047) (lf 131951596797976) (lf 7449600047) (lf 7449600047)) (lf 120410282221763) (lf 1013431976714764496)) (node (node (lf 10805813397) (lf 3211535) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571364) (lf 119860995244116) (lf 846777897163571364) (lf 846777897163571364)) (lf 132505178595533) (lf 131407277777095)) (node (node (lf 55528088969251) (lf 3473719) (lf 55528088969251) (lf 55528088969251)) (lf 102816351084699) (lf 123709622509781) (lf 68727060930661))) (node (node (node (lf 46730922074131) (lf 111225898279995991999184944) (lf 46730922074131) (lf 46730922074131)) (node (lf 58827831861283) (lf 3457387) (lf 58827831861283) (lf 58827831861283)) (lf 116561924366530) (lf 52232909938767)) (node (node (lf 101715631349911) (lf 16980476124) (lf 101715631349911) (lf 101715631349911)) (node (lf 1369155862660497452) (lf 139649252048936) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 7315529805) (lf 106993846205060452603936802)) (node (node (lf 6375596055) (lf 3375385) (lf 6375596055) (lf 6375596055)) (node (lf 105015777091751) (lf 123159932829786) (lf 105015777091751) (lf 105015777091751)) (lf 51132995624981) (lf 7047274537)) (node (node (lf 125906229502117) (lf 3162439) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 104576584825608357357961290) (lf 139104127639725)))) (node (node (node (node (lf 1597587) (lf 62129856897103) (lf 1597587) (lf 1597587)) (node (lf 127005338443943) (lf 3424597) (lf 127005338443943) (lf 127005338443943)) (lf 11732412989545260630046) (lf 68725718605909)) (node (node (lf 954848893111279762) (lf 974947) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7315234859) (lf 3187075) (lf 7315234859) (lf 7315234859)) (lf 126458200121538) (lf 140202699612367)) (node (node (lf 102815008792731) (lf 140203706269886) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405043) (lf 125356540198966) (lf 12282405043) (lf 12282405043)) (lf 7449747535) (lf 128108474425541)) (node (node (lf 123705863954585) (lf 3162407) (lf 123705863954585) (lf 123705863954585)) (node (lf 12416639145) (lf 138553901154406) (lf 12416639145) (lf 12416639145)) (lf 52232641470487) (lf 61030076801067))) (node (node (node (lf 385055) (lf 140203907735783) (lf 385055) (lf 385055)) (node (lf 57727649128485) (lf 3277151) (lf 57727649128485) (lf 57727649128485)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 100615582834835) (lf 7986798647) (lf 100615582834835) (lf 100615582834835)) (node (lf 15906349229) (lf 92369177608216) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 106390194929471084095537232)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (node (lf 11363446580124630417428) (lf 139650460008506) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 61029808365639)) (node (node (lf 11208532131) (lf 3244337) (lf 11208532131) (lf 11208532131)) (lf 94905178124558541550600218) (lf 122060220711062) (lf 1062978719843958954))) (node (node (node (lf 3422773267) (lf 9372026984762097385646) (lf 3422773267) (lf 3422773267)) (node (lf 128104447385737) (lf 3457381) (lf 128104447385737) (lf 128104447385737)) (lf 6778560579) (lf 9298154428528259072156)) (node (node (lf 18143619768329) (lf 8255266875) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040468655) (lf 100066832859176) (lf 16040468655) (lf 16040468655)) (lf 129206509461699) (lf 1013431976446263456)) (node (node (lf 14832345237) (lf 3326223) (lf 14832345237) (lf 14832345237)) (node (lf 846777897163456660) (lf 128657088397396) (lf 846777897163456660) (lf 846777897163456660)) (lf 131955422773452) (lf 131407143297191)) (node (node (lf 55528894308389) (lf 3391803) (lf 55528894308389) (lf 55528894308389)) (lf 846779546229620890) (lf 123709622509721) (lf 68727060930605))) (node (node (node (lf 29139004497941) (lf 111225898279994892218925104) (lf 29139004497941) (lf 29139004497941)) (node (lf 129204361732267) (lf 3309935) (lf 129204361732267) (lf 129204361732267)) (lf 125358554316997) (lf 69825364451359)) (node (node (lf 119307280490633) (lf 139104060407996) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030833321) (lf 116560312827956) (lf 132503030833321) (lf 132503030833321)) (lf 100344827939109294114947140) (lf 15369789603)) (node (node (lf 10805829783) (lf 3522841) (lf 10805829783) (lf 10805829783)) (node (lf 100617327796375) (lf 131956025983066) (lf 100617327796375) (lf 100617327796375)) (lf 12544200349672429731860) (lf 7584161833)) (node (node (lf 1026919682631049378) (lf 3408201) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139100906021021) (lf 104576584825607806998102042) (lf 139104396091597)))) (node (node (node (node (lf 2751668233) (lf 69826438324327) (lf 2751668233) (lf 2751668233)) (node (lf 127005875298467) (lf 3359063) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 68725987057749)) (node (node (lf 1237015) (lf 1007699) (lf 1237015) (lf 1237015)) (node (lf 4094009381) (lf 3416479) (lf 4094009381) (lf 4094009381)) (lf 7047012421) (lf 9371954918371161194702)) (node (node (lf 120409073885339) (lf 70927023743073) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550856883) (lf 138550679928886) (lf 12550856883) (lf 12550856883)) (lf 6375989319) (lf 130307766132933)) (node (node (lf 123156108132504) (lf 3375401) (lf 123156108132504) (lf 123156108132504)) (node (lf 12416622745) (lf 139653681234026) (lf 12416622745) (lf 12416622745)) (lf 103367511432038939215151174) (lf 131407546245347))) (node (node (node (lf 1433759) (lf 140203907735727) (lf 1433759) (lf 1433759)) (node (lf 89464347826477860678582308) (lf 3408225) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570617411) (lf 139103053766813)) (node (node (lf 118209782161559) (lf 1900728) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719399) (lf 1245208) (lf 3288719399) (lf 3288719399)) (lf 50033081278531) (lf 106390194929469984315408416)) (node (node (lf 4093878293) (lf 3227913) (lf 4093878293) (lf 4093878293)) (node (lf 101716973740197) (lf 1835104) (lf 101716973740197) (lf 101716973740197)) (lf 6510223439) (lf 108203214782563847118798918)) (node (node (lf 11476983971) (lf 3391797) (lf 11476983971) (lf 11476983971)) (lf 105016045559979) (lf 48934106603545) (lf 68727060930667))) (node (node (node (lf 10403094675) (lf 70926084202605) (lf 10403094675) (lf 10403094675)) (node (lf 8560118005452542083208) (lf 3408231) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6778626117) (lf 53332690034767)) (node (node (lf 84626873552489231146975240) (lf 70926889492541) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (lf 1053955576194228418) (lf 7181475939)) (node (node (lf 2214846491) (lf 3195157) (lf 2214846491) (lf 2214846491)) (node (lf 93696104730989123407855654) (lf 119861129461846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5704933443) (lf 1071984270166769830)) (node (node (lf 99517145063587) (lf 3178813) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504349) (lf 14564368537) (lf 132507057873125))) (node (node (node (lf 10182836931263069331474) (lf 132507192074449) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 102816082649251) (lf 3441009) (lf 102816082649251) (lf 102816082649251)) (lf 5839118407) (lf 123710025195735)) (node (node (lf 7969822190145161576596) (lf 69826975227999) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 131953275011240) (lf 125356405981236) (lf 131953275011240) (lf 131953275011240)) (lf 15906480331) (lf 15772442819)) (node (node (lf 12819095707) (lf 3277083) (lf 12819095707) (lf 12819095707)) (node (lf 828762948696850582) (lf 126458870415456) (lf 828762948696850582) (lf 828762948696850582)) (lf 121510599237829) (lf 16175145191)) (node (node (lf 56627600613411) (lf 3162443) (lf 56627600613411) (lf 56627600613411)) (lf 1135011022429913260) (lf 122610245001371) (lf 9298240007368016167116)))) (node (node (node (node (lf 368669) (lf 69826438324271) (lf 368669) (lf 368669)) (node (lf 1035927981128999074) (lf 3490135) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 140200551833759) (lf 68725718556749)) (node (node (lf 47830836387863) (lf 679987) (lf 47830836387863) (lf 47830836387863)) (node (lf 11611234469) (lf 3539325) (lf 11611234469) (lf 11611234469)) (lf 7047094341) (lf 9371954918370892693662)) (node (node (lf 120409073868947) (lf 3195139) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 117660227125306) (lf 12550824083) (lf 12550824083)) (lf 14027448523) (lf 1062977070778040516)) (node (node (lf 2885984291) (lf 3522857) (lf 2885984291) (lf 2885984291)) (lf 34638710399027) (lf 103367511432038389123694614) (lf 130307900137643))) (node (node (node (lf 1204243) (lf 140203773485263) (lf 1204243) (lf 1204243)) (node (lf 89464347826477860678565896) (lf 3514795) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624713411) (lf 139103322218701)) (node (node (lf 118209782210711) (lf 8523849851) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243499) (lf 123155503644696) (lf 4228243499) (lf 4228243499)) (lf 12175328513094859710530) (lf 123710025179297)) (node (node (lf 10805813403) (lf 3260685) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447589) (lf 1966192) (lf 103916265447589) (lf 103916265447589)) (lf 7583965261) (lf 108203214782563297027211302)) (node (node (lf 15235113123) (lf 3522869) (lf 15235113123) (lf 15235113123)) (lf 103916399583387) (lf 6510288981) (lf 59930565189709))) (node (node (node (lf 12013756563) (lf 62129722695761) (lf 12013756563) (lf 12013756563)) (node (lf 32438747504683) (lf 3539303) (lf 32438747504683) (lf 32438747504683)) (lf 117111747289283) (lf 69825498701911)) (node (node (lf 84628054252200188107194376) (lf 14020102025499227422780) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1450033) (lf 126455112319016) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 6913024067)) (node (node (lf 2080595991) (lf 3211543) (lf 2080595991) (lf 2080595991)) (node (lf 93696104730988573316399126) (lf 128657222615126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 5839151123) (lf 7047274597)) (node (node (lf 125906229436579) (lf 3350935) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810925) (lf 52233044189259) (lf 139104127639781))) (node (node (node (lf 99516339626131) (lf 132506789224625) (lf 99516339626131) (lf 99516339626131)) (node (lf 837765199746654370) (lf 3359091) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 1269787) (lf 115457138711704186634616894) (lf 1269787) (lf 1269787)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 14832738501) (lf 59930162520133)) (node (node (lf 14966841503) (lf 3211553) (lf 14966841503) (lf 14966841503)) (node (lf 31339772813353) (lf 139653010145376) (lf 31339772813353) (lf 31339772813353)) (lf 120960776315076) (lf 132506789388457)) (node (node (lf 56628540203047) (lf 3342667) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 120960977551514) (lf 9298226494919463764140))))) (node (node (node (node (node (lf 548883) (lf 62129856929871) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 3342673) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705567) (lf 68725987057755)) (node (node (lf 117110136316053) (lf 1085498367650955440) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703019) (lf 3539315) (lf 3288703019) (lf 3288703019)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 50031738707987) (lf 17114710238) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (lf 5436465227) (lf 13134568224772871192612)) (node (node (lf 1297054836638056472) (lf 3195173) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 101717107974297) (lf 139653278580836) (lf 101717107974297) (lf 101717107974297)) (lf 1761367) (lf 59930565173323))) (node (node (node (lf 1679517) (lf 140203907735787) (lf 1679517) (lf 1679517)) (node (lf 31338833174565) (lf 3490139) (lf 31338833174565) (lf 31338833174565)) (lf 1144019320927797406) (lf 123709890977997)) (node (node (lf 10256777031044749778962) (lf 8523800663) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15906250925) (lf 3473791) (lf 15906250925) (lf 15906250925)) (lf 12101532535097922191368) (lf 70925010329633)) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 29140480991253) (lf 128655343566906) (lf 29140480991253) (lf 29140480991253)) (lf 14966972619) (lf 1892455)) (node (node (lf 3422904355) (lf 3309867) (lf 3422904355) (lf 3422904355)) (lf 34638576115739) (lf 122060287959190) (lf 1071986469458690250))) (node (node (node (lf 1812127763) (lf 9372026984762366017710) (lf 1812127763) (lf 1812127763)) (node (lf 128104447402121) (lf 3375461) (lf 128104447402121) (lf 128104447402121)) (lf 1017924579749298371) (lf 8265136760400524181660)) (node (node (lf 963870386419851410) (lf 8523833435) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 12684894365) (lf 3244303) (lf 12684894365) (lf 12684894365)) (node (lf 846777897163571348) (lf 123159530176596) (lf 846777897163571348) (lf 846777897163571348)) (lf 132506252353743) (lf 131407277777063)) (node (node (lf 55528894275619) (lf 3506487) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844221098) (lf 14564384981) (lf 62129722662989))) (node (node (node (lf 29139004465171) (lf 111225344864161882050265136) (lf 29139004465171) (lf 29139004465171)) (node (lf 10994520702001000833058) (lf 3309933) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125358017388738) (lf 69825364451415)) (node (node (lf 119307280507017) (lf 16980476092) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524526761) (lf 100067638165556) (lf 97318524526761) (lf 97318524526761)) (lf 6241755205) (lf 15504023779)) (node (node (lf 6375858207) (lf 3408153) (lf 6375858207) (lf 6375858207)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (lf 46734814781461) (lf 7584161893)) (node (node (lf 810742502202319010) (lf 3211591) (lf 810742502202319010) (lf 810742502202319010)) (lf 103916399665309) (lf 104576584825608357357961242) (lf 139104396091621)))) (node (node (node (node (lf 1597603) (lf 62129856897071) (lf 1597603) (lf 1597603)) (node (lf 127005875314855) (lf 3473749) (lf 127005875314855) (lf 127005875314855)) (lf 11732696719070832476190) (lf 68725718605901)) (node (node (lf 954862087250813074) (lf 974931) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3288703013) (lf 3219847) (lf 3288703013) (lf 3288703013)) (lf 126458200178887) (lf 140202699612319)) (node (node (lf 120407194837147) (lf 140203706269886) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 126456051843126) (lf 12550840499) (lf 12550840499)) (lf 5302214727) (lf 128108474425509)) (node (node (lf 123705863938201) (lf 3211559) (lf 123705863938201) (lf 123705863938201)) (node (lf 12416639129) (lf 139653412798566) (lf 12416639129) (lf 12416639129)) (lf 47834326425623) (lf 109412288176133265261609034))) (node (node (node (lf 647199) (lf 132507192058063) (lf 647199) (lf 647199)) (node (lf 57728185999397) (lf 3318163) (lf 57728185999397) (lf 57728185999397)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 118207768879251) (lf 7986667575) (lf 118207768879251) (lf 118207768879251)) (node (lf 8707709976289488486564) (lf 98966247473176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50032947060803) (lf 106390194929471084095537184)) (node (node (lf 2214830101) (lf 3514795) (lf 2214830101) (lf 2214830101)) (node (lf 11363464594523139899412) (lf 1736788) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 61029808365607)) (node (node (lf 11476967587) (lf 3309873) (lf 11476967587) (lf 11476967587)) (lf 94905178115550791936065562) (lf 1777753) (lf 1071985919098699946))) (node (node (node (lf 5570256915) (lf 9372022478413690945710) (lf 5570256915) (lf 5570256915)) (node (lf 6789194545579406164104) (lf 3506533) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412128323) (lf 9298167940976408625308)) (node (node (lf 31338296188951) (lf 8255135803) (lf 31338296188951) (lf 31338296188951)) (node (lf 11745452199) (lf 102265856147496) (lf 11745452199) (lf 11745452199)) (lf 129207314800843) (lf 1013430876934635680)) (node (node (lf 14832607389) (lf 3490067) (lf 14832607389) (lf 14832607389)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (lf 131956429430988) (lf 1071984270166999238)) (node (node (lf 55528894341157) (lf 3440955) (lf 55528894341157) (lf 55528894341157)) (lf 855786745484361882) (lf 14564384921) (lf 68726792429645))) (node (node (node (lf 46731190542357) (lf 132507192107241) (lf 46731190542357) (lf 46731190542357)) (node (lf 102815948431523) (lf 3342703) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 69825364418639)) (node (node (lf 119309428007061) (lf 2089087) (lf 119309428007061) (lf 119309428007061)) (node (lf 97318457409704) (lf 117659824472116) (lf 97318457409704) (lf 97318457409704)) (lf 14027432139) (lf 15772475619)) (node (node (lf 12819112095) (lf 3162395) (lf 12819112095) (lf 12819112095)) (node (lf 105015642742935) (lf 138553095848026) (lf 105015642742935) (lf 105015642742935)) (lf 12544182333624451366932) (lf 132506789404901)) (node (node (lf 1026919682631073957) (lf 3424585) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100905971885) (lf 122610379350219) (lf 139104396091565)))) (node (node (node (node (lf 145138219417609) (lf 61030076833871) (lf 145138219417609) (lf 145138219417609)) (node (lf 127005875364007) (lf 3408215) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 53332555767837)) (node (node (lf 30238247673875) (lf 1007667) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234853) (lf 3441021) (lf 7315234853) (lf 7315234853)) (lf 4765294601) (lf 8265145767599913156766)) (node (node (lf 102815008776339) (lf 70926889525345) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388643) (lf 139650191573046) (lf 12282388643) (lf 12282388643)) (lf 7449731143) (lf 130307766132901)) (node (node (lf 123156108116120) (lf 3408169) (lf 123156108116120) (lf 123156108116120)) (node (lf 12416524441) (lf 138554572243056) (lf 12416524441) (lf 12416524441)) (lf 103367511432038939215151126) (lf 131407546245323))) (node (node (node (lf 1695903) (lf 140203773485287) (lf 1695903) (lf 1695903)) (node (lf 89464347790445215167578120) (lf 3440993) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644359235) (lf 123709890928845)) (node (node (lf 100615985488019) (lf 1769656) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228259887) (lf 116558433779736) (lf 4228259887) (lf 4228259887)) (lf 58829979639883) (lf 123710025212121)) (node (node (lf 6241361941) (lf 3178765) (lf 6241361941) (lf 6241361941)) (node (lf 101716973740181) (lf 1867876) (lf 101716973740181) (lf 101716973740181)) (lf 7583965263) (lf 108203214782563847118798886)) (node (node (lf 12013854883) (lf 3424565) (lf 12013854883) (lf 12013854883)) (lf 105016045559963) (lf 6510288983) (lf 62129722712141))) (node (node (node (lf 12013707411) (lf 62129856946257) (lf 12013707411) (lf 12013707411)) (node (lf 8560118009301034123400) (lf 3424615) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6778691653) (lf 69825498701915)) (node (node (lf 84628054252200188107210772) (lf 68726792364093) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040452263) (lf 119858042454056) (lf 16040452263) (lf 16040452263)) (lf 1053962173398221003) (lf 6778806339)) (node (node (lf 2214846487) (lf 3227925) (lf 2214846487) (lf 2214846487)) (node (lf 93696104730989123407855638) (lf 123159664394326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5704933395) (lf 1071983720075411622)) (node (node (lf 125905424130211) (lf 3277117) (lf 125905424130211) (lf 125905424130211)) (lf 68723570860085) (lf 15101272217) (lf 139104396091627))) (node (node (node (lf 10182981046451145187346) (lf 132507192074417) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129204361715875) (lf 3457393) (lf 129204361715875) (lf 129204361715875)) (lf 6912860231) (lf 123710025195727)) (node (node (lf 7969822186296669536392) (lf 69826438225983) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466419) (lf 126455917625396) (lf 1466419) (lf 1466419)) (lf 14027432133) (lf 15772442787)) (node (node (lf 14966579355) (lf 3490077) (lf 14966579355) (lf 14966579355)) (node (lf 855785096552431766) (lf 128657893703776) (lf 855785096552431766) (lf 855785096552431766)) (lf 121510599237781) (lf 132506789404841)) (node (node (lf 56628003282983) (lf 3195211) (lf 56628003282983) (lf 56628003282983)) (lf 1135011022429913244) (lf 122060556427466) (lf 9298240007368016167084)))) (node (node (node (node (lf 630813) (lf 69826438291535) (lf 630813) (lf 630813)) (node (lf 1035927981531660455) (lf 3539287) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 860289795624386718) (lf 68725718556701)) (node (node (lf 47832447000599) (lf 13651140118577370775602) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992683) (lf 3359103) (lf 12684992683) (lf 12684992683)) (lf 5436383241) (lf 9371950412022486253726)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6863008549520194945170) (lf 119859250413626) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14027448519) (lf 1062977070778040484)) (node (node (lf 6644080675) (lf 3162411) (lf 6644080675) (lf 6644080675)) (lf 34638710399019) (lf 122610110881991) (lf 131407411962059))) (node (node (node (lf 1543675923) (lf 140203773485231) (lf 1543675923) (lf 1543675923)) (node (lf 97318121824421) (lf 3162467) (lf 97318121824421) (lf 97318121824421)) (lf 15235326147) (lf 139103322218653)) (node (node (lf 819742003801809042) (lf 8389615723) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 7449468971) (lf 125354526933016) (lf 7449468971) (lf 7449468971)) (lf 113813212455107) (lf 123709890961617)) (node (node (lf 10537361557) (lf 3293453) (lf 10537361557) (lf 10537361557)) (node (lf 103916265447573) (lf 2064508) (lf 103916265447573) (lf 103916265447573)) (lf 62128917192781) (lf 131407277777123)) (node (node (lf 8338730055520019054755) (lf 3359031) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911276715) (lf 53332287332377) (lf 59930565189677))) (node (node (node (lf 801725406134829203) (lf 70926084186161) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 58827831877675) (lf 3359083) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 53332690001951)) (node (node (lf 88520954929301) (lf 14020088513050138345532) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695688745) (lf 128654135607336) (lf 62125695688745) (lf 62125695688745)) (lf 7315497035) (lf 6913024035)) (node (node (lf 4228112411) (lf 3227927) (lf 4228112411) (lf 4228112411)) (node (lf 105015777091763) (lf 131955757547606) (lf 105015777091763) (lf 105015777091763)) (lf 6107586627) (lf 57731273498665)) (node (node (lf 99517413531813) (lf 3547567) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810909) (lf 52233044189211) (lf 130307900350669))) (node (node (node (lf 117108525670547) (lf 1085498367919587536) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053937981860438178) (lf 3391859) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027736550504854511682) (lf 140202833862871)) (node (node (lf 50029859676187) (lf 115457138711704186097745982) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 15906480325) (lf 59930162520101)) (node (node (lf 8191210140627843104918) (lf 3277089) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772813337) (lf 126459138850916) (lf 31339772813337) (lf 31339772813337)) (lf 120960776315028) (lf 15638241449)) (node (node (lf 10846928735012546469922) (lf 3457357) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 34638576148527) (lf 122060489179290) (lf 9298240007367613317292))))) (node (node (node (node (node (lf 141841429446674) (lf 62129856929839) (lf 141841429446674) (lf 141841429446674)) (node (lf 127004935774371) (lf 3375445) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672815) (lf 53332555816989)) (node (node (lf 117110136348821) (lf 1085497268139327664) (lf 117110136348821) (lf 117110136348821)) (node (lf 3020251173) (lf 3252619) (lf 3020251173) (lf 3020251173)) (lf 117661570228418) (lf 140202699612375)) (node (node (lf 10404224882845128286226) (lf 17114710206) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 119858981978166) (lf 3959840787) (lf 3959840787)) (lf 5436465223) (lf 13134568226422339960868)) (node (node (lf 1297089471455674396) (lf 3227941) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 12416639157) (lf 128658296356966) (lf 12416639157) (lf 12416639157)) (lf 52232775721043) (lf 59930565173291))) (node (node (node (lf 1679533) (lf 132507192090831) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 3277149) (lf 22542605918217) (lf 22542605918217)) (lf 9371806279240076607646) (lf 139103322218715)) (node (node (lf 10256777044239291965458) (lf 8523800631) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12684992677) (lf 3506559) (lf 12684992677) (lf 12684992677)) (lf 12101532535098593296392) (lf 70925010313297)) (node (node (lf 1946378261) (lf 3416479) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608782372) (lf 131953878499386) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 61029942616163)) (node (node (lf 6644129827) (lf 3178801) (lf 6644129827) (lf 6644129827)) (lf 94905178124558541550665770) (lf 118761685827734) (lf 1071986469458690218))) (node (node (node (lf 3422740499) (lf 8855513644349823500462) (lf 3422740499) (lf 3422740499)) (node (lf 101716705222821) (lf 3391845) (lf 101716705222821) (lf 101716705222821)) (lf 1613893) (lf 9298167940976811344028)) (node (node (lf 1253401) (lf 8523833403) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 1013431976714764448)) (node (node (lf 14832378013) (lf 3260687) (lf 14832378013) (lf 14832378013)) (node (lf 828761849185206420) (lf 125358553464916) (lf 828761849185206420) (lf 828761849185206420)) (lf 132506252353741) (lf 128108608413863)) (node (node (lf 29140078370853) (lf 3522871) (lf 29140078370853) (lf 29140078370853)) (lf 855787295844221082) (lf 119311441764505) (lf 62129722662957))) (node (node (node (lf 46731190509587) (lf 111225898279995991998988336) (lf 46731190509587) (lf 46731190509587)) (node (lf 10994736874783114616866) (lf 3342701) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125358554259650) (lf 52232909938719)) (node (node (lf 119309428007063) (lf 16980345020) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849709) (lf 102266661453876) (lf 132503030849709) (lf 132503030849709)) (lf 7315497029) (lf 15772459235)) (node (node (lf 86441664369572614550798358) (lf 3424537) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 101717107859607) (lf 126458467762266) (lf 101717107859607) (lf 101717107859607)) (lf 51133264076821) (lf 62129454227497)) (node (node (lf 1026915284316102818) (lf 3227975) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139100906021045) (lf 104576584825608357357895706) (lf 132507057823949)))) (node (node (node (node (lf 13020446866) (lf 69826572574799) (lf 13020446866) (lf 13020446866)) (node (lf 100617059360931) (lf 3490133) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 68725718605853)) (node (node (lf 954862087519248530) (lf 974899) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4094042157) (lf 3375485) (lf 4094042157) (lf 4094042157)) (lf 5436399685) (lf 140202699579599)) (node (node (lf 102814874558611) (lf 70927023841393) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 128655075131446) (lf 12148170915) (lf 12148170915)) (lf 6375989323) (lf 130307497681093)) (node (node (lf 88521290514584) (lf 3227943) (lf 88521290514584) (lf 88521290514584)) (node (lf 101716973658265) (lf 131957099724906) (lf 101716973658265) (lf 101716973658265)) (lf 52232641372183) (lf 109412288176133265261609002))) (node (node (node (lf 647215) (lf 132507192058031) (lf 647215) (lf 647215)) (node (lf 57728186064937) (lf 3342687) (lf 57728186064937) (lf 57728186064937)) (lf 6644342851) (lf 121510733455517)) (node (node (lf 100615985504407) (lf 15638143161) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433647) (lf 100065759117336) (lf 1433647) (lf 1433647)) (lf 58829040083011) (lf 106390194929471084095471648)) (node (node (lf 4093911069) (lf 3547567) (lf 4093911069) (lf 4093911069)) (node (lf 11363464596172608667668) (lf 1753174) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 56631493189671)) (node (node (lf 12013838499) (lf 3277107) (lf 12013838499) (lf 12013838499)) (lf 94905178124557991190806554) (lf 53332287348821) (lf 1941613))) (node (node (node (lf 82814444134824463330082835) (lf 1974385) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118009301034123428) (lf 3539301) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 1826911)) (node (node (lf 18143619751945) (lf 2072701) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 1376296) (lf 12819226795) (lf 12819226795)) (lf 129207314768067) (lf 1859683)) (node (node (lf 8117414157133615939732) (lf 3522835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638441930775) (lf 138552693194836) (lf 34638441930775) (lf 34638441930775)) (lf 5839167571) (lf 1071984270166999206)) (node (node (lf 10773132750418941878306) (lf 3506491) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 1548349) (lf 15101272277) (lf 68726792429613))) (node (node (node (lf 46732801155093) (lf 132507192107217) (lf 46732801155093) (lf 46732801155093)) (node (lf 129204227498147) (lf 3375473) (lf 129204227498147) (lf 129204227498147)) (lf 5839052867) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 70927023726687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 131953275027628) (lf 119858847760436) (lf 131953275027628) (lf 131953275027628)) (lf 13758980293) (lf 15504007363)) (node (node (lf 14966595743) (lf 3195163) (lf 14966595743) (lf 14966595743)) (node (lf 855785096552530086) (lf 139652607492186) (lf 855785096552530086) (lf 855785096552530086)) (lf 12544200348022960848916) (lf 15638257893)) (node (node (lf 1368103) (lf 3457353) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 122610379350171) (lf 139104127590605)))) (node (node (node (node (lf 1245321) (lf 61030076833839) (lf 1245321) (lf 1245321)) (node (lf 819750800968704162) (lf 3424599) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200551866527) (lf 68725987057741)) (node (node (lf 47830433718291) (lf 811091) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315365933) (lf 3473789) (lf 7315365933) (lf 7315365933)) (lf 5973352519) (lf 9371954918371161194654)) (node (node (lf 120407194820755) (lf 3162371) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388627) (lf 1523770) (lf 12282388627) (lf 12282388627)) (lf 7449862223) (lf 128108474179749)) (node (node (lf 1335331) (lf 3424553) (lf 1335331) (lf 1335331)) (node (lf 833265998702641304) (lf 139654083887216) (lf 833265998702641304) (lf 833265998702641304)) (lf 103367511405016791359471638) (lf 131407546245291))) (node (node (node (lf 1695919) (lf 131407411994831) (lf 1695919) (lf 1695919)) (node (lf 89464347826474012186542088) (lf 3473761) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644392003) (lf 139103322218709)) (node (node (lf 118208171532435) (lf 15571026104) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449485359) (lf 117657945423896) (lf 7449485359) (lf 7449485359)) (lf 58829979607107) (lf 123710025212065)) (node (node (lf 6241624093) (lf 3195149) (lf 6241624093) (lf 6241624093)) (node (lf 103915996995749) (lf 1884262) (lf 103915996995749) (lf 103915996995749)) (lf 62128917192783) (lf 108203214755541699262988326)) (node (node (lf 15235080355) (lf 3473717) (lf 15235080355) (lf 15235080355)) (lf 103916399648939) (lf 53332287348761) (lf 62129722712109))) (node (node (node (lf 10403111059) (lf 62129856946225) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034107016) (lf 3457383) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 53332690034719)) (node (node (lf 84628054252196339615170568) (lf 14020102025499227553884) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 16040583343) (lf 123156577386536) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 6778806307)) (node (node (lf 4228128799) (lf 3277077) (lf 4228128799) (lf 4228128799)) (node (lf 93696104703966975552176150) (lf 125358687682646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6107619411) (lf 1908841)) (node (node (lf 99517413499043) (lf 3244351) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860077) (lf 1008925627905638552) (lf 132507057873101))) (node (node (node (lf 99516071190675) (lf 132507191877809) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167055019) (lf 3482023) (lf 129205167055019) (lf 129205167055019)) (lf 6912925767) (lf 140202833862875)) (node (node (lf 7969822190145161576584) (lf 115457138711704186634747998) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (lf 14832771277) (lf 8634112179769926238370)) (node (node (lf 12819095703) (lf 3440927) (lf 12819095703) (lf 12819095703)) (node (lf 855784546461073558) (lf 131956428636256) (lf 855784546461073558) (lf 855784546461073558)) (lf 119311307415701) (lf 15638257833)) (node (node (lf 56628540153895) (lf 3244363) (lf 56628540153895) (lf 56628540153895)) (lf 1135011022429847708) (lf 122060556427418) (lf 8855504637150434525356)))) (node (node (node (node (lf 630829) (lf 69826438291503) (lf 630829) (lf 630829)) (node (lf 1035927981531652258) (lf 3359067) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1144019321196298414) (lf 105180088500219139439820828)) (node (node (lf 47832446984211) (lf 1859763) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906218155) (lf 3383707) (lf 15906218155) (lf 15906218155)) (lf 5973352457) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3227907) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 123157785346106) (lf 1482805) (lf 1482805)) (lf 14966989007) (lf 1044961022799544484)) (node (node (lf 2886000675) (lf 3195179) (lf 2886000675) (lf 2886000675)) (lf 34638710399003) (lf 122610110881943) (lf 131407411962027))) (node (node (node (lf 1812111379) (lf 140203773452495) (lf 1812111379) (lf 1812111379)) (node (lf 101716168335525) (lf 3195235) (lf 101716168335525) (lf 101716168335525)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 963857191877664914) (lf 8389615707) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243495) (lf 126454038577176) (lf 4228243495) (lf 4228243495)) (lf 120410416455883) (lf 123709890961569)) (node (node (lf 12684861595) (lf 3326221) (lf 12684861595) (lf 12684861595)) (node (lf 101716973625493) (lf 2080894) (lf 101716973625493) (lf 101716973625493)) (lf 7584096337) (lf 128108608643271)) (node (node (lf 1351717) (lf 3408183) (lf 1351717) (lf 1351717)) (lf 105015911276699) (lf 5973385241) (lf 68726792478797))) (node (node (node (lf 1220629) (lf 62129722499121) (lf 1220629) (lf 1220629)) (node (lf 32438747488291) (lf 3391851) (lf 32438747488291) (lf 32438747488291)) (lf 125908377182403) (lf 69825498701903)) (node (node (lf 101715094462613) (lf 14020102025498287898684) (lf 101715094462613) (lf 101715094462613)) (node (lf 62125695672361) (lf 131952670539816) (lf 62125695672361) (lf 62125695672361)) (lf 5436448837) (lf 7181459523)) (node (node (lf 6375596059) (lf 3277079) (lf 6375596059) (lf 6375596059)) (node (lf 101717107957927) (lf 138552827412566) (lf 101717107957927) (lf 101717107957927)) (lf 6107586579) (lf 7584161895)) (node (node (lf 125905692598437) (lf 3178821) (lf 125905692598437) (lf 125905692598437)) (lf 11658617006051033448476) (lf 51133398278219) (lf 130307900350637))) (node (node (node (lf 117110136283283) (lf 1085498367919587504) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053944578930204834) (lf 3424627) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 32437539397651) (lf 115457138711701987074490430) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (lf 15906611405) (lf 13134568226422340206660)) (node (node (lf 1318945) (lf 3359011) (lf 1318945) (lf 1318945)) (node (lf 31339772715033) (lf 128658162139236) (lf 31339772715033) (lf 31339772715033)) (lf 118761551593620) (lf 16175145129)) (node (node (lf 10847144907794660253730) (lf 3457359) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 34638576148511) (lf 1810525) (lf 1957999))))) (node (node (node (node (node (lf 1335443) (lf 69826572574823) (lf 1335443) (lf 1335443)) (node (lf 100617059377319) (lf 3391829) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672799) (lf 51133398294605)) (node (node (lf 810733705035423890) (lf 1007735) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4094009387) (lf 3449251) (lf 4094009387) (lf 4094009387)) (lf 126457663250626) (lf 122610245099679)) (node (node (lf 10404368998033204142098) (lf 17114579134) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 92484965266054652776169490) (lf 123157516910646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6376005711) (lf 130307766132963)) (node (node (lf 88521357631641) (lf 3309861) (lf 88521357631641) (lf 88521357631641)) (node (lf 101717107875993) (lf 131956831289446) (lf 101717107875993) (lf 101717107875993)) (lf 52232641470535) (lf 61030076801099))) (node (node (node (lf 13691617436) (lf 132507192090799) (lf 13691617436) (lf 13691617436)) (node (lf 31339370061861) (lf 3342685) (lf 31339370061861) (lf 31339370061861)) (lf 1597507) (lf 123709890977949)) (node (node (lf 87421443301523) (lf 7986798679) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218149) (lf 3539327) (lf 15906218149) (lf 15906218149)) (lf 12101532535098593280008) (lf 53332555735073)) (node (node (lf 4093878299) (lf 3449251) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608782356) (lf 138550948364346) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 61029942616135)) (node (node (lf 87650737709102135901454371) (lf 3211569) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 94905178124558541550665754) (lf 999917878962077846) (lf 1071986469458493610))) (node (node (node (lf 5570224147) (lf 9372026984762365821102) (lf 5570224147) (lf 5570224147)) (node (lf 128105521160357) (lf 3424613) (lf 128105521160357) (lf 128105521160357)) (lf 5704818755) (lf 9298167940976811278492)) (node (node (lf 13745439023113) (lf 8255266907) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 120410416439491) (lf 1013431976714698912)) (node (node (lf 12684861589) (lf 3293455) (lf 12684861589) (lf 12684861589)) (node (lf 846776247694688404) (lf 126458065109076) (lf 846776247694688404) (lf 846776247694688404)) (lf 123159329751244) (lf 131407143526599)) (node (node (lf 55528357437477) (lf 3359035) (lf 55528357437477) (lf 55528357437477)) (lf 855787295844155546) (lf 15101272279) (lf 68727060930637))) (node (node (node (lf 46732801122323) (lf 111225898279995991730552880) (lf 46732801122323) (lf 46732801122323)) (node (lf 102816082665643) (lf 3285391) (lf 102816082665643) (lf 102816082665643)) (lf 1026937276964839618) (lf 69825364451407)) (node (node (lf 101715631349909) (lf 139104060407996) (lf 101715631349909) (lf 101715631349909)) (node (lf 132503030849705) (lf 1474612) (lf 132503030849705) (lf 132503030849705)) (lf 7315628109) (lf 15369789635)) (node (node (lf 10805829787) (lf 3490073) (lf 10805829787) (lf 10805829787)) (node (lf 105015642841239) (lf 128657491050586) (lf 105015642841239) (lf 105015642841239)) (lf 12544200349672429731908) (lf 7047258153)) (node (node (lf 1026919682362613922) (lf 3375433) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139100906021037) (lf 104576584816600607743361050) (lf 132507057823917)))) (node (node (node (node (lf 1122313) (lf 69826572574767) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 3539285) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 53332555767885)) (node (node (lf 954862087519273109) (lf 1007715) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7315267629) (lf 3391869) (lf 7315267629) (lf 7315267629)) (lf 5973270597) (lf 140202699579551)) (node (node (lf 120407060603027) (lf 70927023841377) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 131953610063926) (lf 12148170899) (lf 12148170899)) (lf 7449731147) (lf 125909316706469)) (node (node (lf 123156108132508) (lf 3309863) (lf 123156108132508) (lf 123156108132508)) (node (lf 12416622761) (lf 138554169589866) (lf 12416622761) (lf 12416622761)) (lf 65426780905495) (lf 109412288176132714901618730))) (node (node (node (lf 148439304618014) (lf 140203907735759) (lf 148439304618014) (lf 148439304618014)) (node (lf 89462576903014139050622984) (lf 3375457) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 118208171548823) (lf 1900760) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719403) (lf 102264782405656) (lf 3288719403) (lf 3288719403)) (lf 58829979623499) (lf 106390194929471083827036192)) (node (node (lf 6241394717) (lf 3383707) (lf 6241394717) (lf 6241394717)) (node (lf 103916265447603) (lf 1785946) (lf 103916265447603) (lf 103916265447603)) (lf 1712209) (lf 65427854647335)) (node (node (lf 15235063971) (lf 3375413) (lf 15235063971) (lf 15235063971)) (lf 105016045559987) (lf 5973401685) (lf 62129722712165))) (node (node (node (lf 10134659219) (lf 62129856946281) (lf 10134659219) (lf 10134659219)) (node (lf 8560081976655523119240) (lf 3359079) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5704884293) (lf 53332690034775)) (node (node (lf 48929945329673) (lf 70926889492573) (lf 48929945329673) (lf 48929945329673)) (node (lf 16040452267) (lf 116559507521576) (lf 16040452267) (lf 16040452267)) (lf 981897982156300482) (lf 6913040483)) (node (node (lf 1302559) (lf 3178773) (lf 1302559) (lf 1302559)) (node (lf 34638307680295) (lf 139652204838996) (lf 34638307680295) (lf 34638307680295)) (lf 6107603027) (lf 1044962122311188646)) (node (node (lf 10773348923201055662114) (lf 3522875) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 33539064504365) (lf 123709622493337) (lf 110016382146554406048989228))) (node (node (node (lf 46732801187861) (lf 132507192107185) (lf 46732801187861) (lf 46732801187861)) (node (lf 129205167038635) (lf 3408241) (lf 129205167038635) (lf 129205167038635)) (lf 6912794691) (lf 105784551419033653416149022)) (node (node (lf 7969714099905612644488) (lf 70927023726655) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 131953275027624) (lf 123157382692916) (lf 131953275027624) (lf 131953275027624)) (lf 14832738507) (lf 15504007331)) (node (node (lf 10671579287) (lf 3244315) (lf 10671579287) (lf 10671579287)) (node (lf 855785096552530070) (lf 125359358771296) (lf 855785096552530070) (lf 855785096552530070)) (lf 12544200349672429617172) (lf 128108608659625)) (node (node (lf 25841275035683) (lf 3490121) (lf 25841275035683) (lf 25841275035683)) (lf 851282596235411612) (lf 121510733373595) (lf 139104127590573)))) (node (node (node (node (lf 1376393) (lf 69826438324303) (lf 1376393) (lf 1376393)) (node (lf 1035923583082487970) (lf 3473751) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200551833775) (lf 68725987057693)) (node (node (lf 30238650343447) (lf 811059) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686315) (lf 3506557) (lf 11879686315) (lf 11879686315)) (lf 5973352517) (lf 9371954918371161129118)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 116560715481146) (lf 12550824099) (lf 12550824099)) (lf 100949364644900102929465414) (lf 130307497435301)) (node (node (lf 2617548835) (lf 3457321) (lf 2617548835) (lf 2617548835)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (lf 103367511432038939215052822) (lf 130307900334251))) (node (node (node (lf 13825851550) (lf 131407411994799) (lf 13825851550) (lf 13825851550)) (node (lf 89464347826477860678582280) (lf 3490145) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13356277955) (lf 123709890928797)) (node (node (lf 118209782145171) (lf 15571026104) (lf 118209782145171) (lf 118209782145171)) (node (lf 3154468903) (lf 119856968712216) (lf 3154468903) (lf 3154468903)) (lf 12175256455500821782594) (lf 123710025179345)) (node (node (lf 85837127663781805736280084) (lf 3244301) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99517816152213) (lf 1917034) (lf 99517816152213) (lf 99517816152213)) (lf 6510223437) (lf 108203214782563847118569510)) (node (node (lf 12013887651) (lf 3506485) (lf 12013887651) (lf 12013887651)) (lf 103916399648923) (lf 5973401625) (lf 68726792478821))) (node (node (node (lf 12013723795) (lf 70926084202545) (lf 12013723795) (lf 12013723795)) (node (lf 1400875) (lf 3506535) (lf 1400875) (lf 1400875)) (lf 11953940565911115702338) (lf 53332690001999)) (node (node (lf 84628054252200188107210760) (lf 14020102025499227553852) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448843) (lf 7181492323)) (node (node (lf 6375612447) (lf 3162391) (lf 6375612447) (lf 6375612447)) (node (lf 93696104730989123407757334) (lf 126458199326806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5839151171) (lf 62129454243941)) (node (node (lf 125905692565667) (lf 3277119) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860061) (lf 1794139) (lf 132507057873069))) (node (node (node (lf 117108257235091) (lf 132507057856721) (lf 117108257235091) (lf 117108257235091)) (node (lf 129205167022243) (lf 3506545) (lf 129205167022243) (lf 129205167022243)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 7969822190145161560200) (lf 115457138711704186634747966) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (lf 15906513101) (lf 1876069)) (node (node (lf 14966579351) (lf 3178785) (lf 14966579351) (lf 14966579351)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (lf 121510330671253) (lf 16175145189)) (node (node (lf 56628540137507) (lf 3260747) (lf 56628540137507) (lf 56628540137507)) (lf 1135011022027194524) (lf 999920078253801626) (lf 9298240007368015970476)))) (node (node (node (node (lf 147339658756124) (lf 110620845065368920025317422) (lf 147339658756124) (lf 147339658756124)) (node (lf 1384489) (lf 3391835) (lf 1384489) (lf 1384489)) (lf 1144019321196298398) (lf 105181121531399715726917660)) (node (node (lf 47832447049751) (lf 1851570) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879686309) (lf 3408255) (lf 11879686309) (lf 11879686309)) (lf 12101532535098593296452) (lf 53332690051105)) (node (node (lf 981886983818403986) (lf 3260675) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538661834789) (lf 125356808634426) (lf 33538661834789) (lf 33538661834789)) (lf 16040730831) (lf 1062975421309026468)) (node (node (lf 3422871587) (lf 3244331) (lf 3422871587) (lf 3422871587)) (lf 33539064487979) (lf 122609976533143) (lf 131407411765419))) (node (node (node (lf 3422724115) (lf 140203773452463) (lf 3422724115) (lf 3422724115)) (node (lf 128104447402149) (lf 3228003) (lf 128104447402149) (lf 128104447402149)) (lf 15235342531) (lf 139103053717661)) (node (node (lf 963870386017198226) (lf 8389615675) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 7449468967) (lf 128653061865496) (lf 7449468967) (lf 7449468967)) (lf 129206509478091) (lf 123709890896033)) (node (node (lf 14832345243) (lf 3162383) (lf 14832345243) (lf 14832345243)) (node (lf 103915996881045) (lf 117661971955796) (lf 103915996881045) (lf 103915996881045)) (lf 12396716473473078771788) (lf 128108608643239)) (node (node (lf 29139809902627) (lf 3424567) (lf 29139809902627) (lf 29139809902627)) (lf 105015911211163) (lf 6510288921) (lf 68726792478765))) (node (node (node (lf 29138736029715) (lf 111225898279995991999184976) (lf 29138736029715) (lf 29138736029715)) (node (lf 58827831894059) (lf 3441003) (lf 58827831894059) (lf 58827831894059)) (lf 125908377247941) (lf 69825498701855)) (node (node (lf 119307280507029) (lf 139104127525053) (lf 119307280507029) (lf 119307280507029)) (node (lf 1369121227842879528) (lf 138549740404776) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 6241787981) (lf 7181459491)) (node (node (lf 4228112407) (lf 3293463) (lf 4228112407) (lf 4228112407)) (node (lf 101717107957911) (lf 139652339056726) (lf 101717107957911) (lf 101717107957911)) (lf 1744981) (lf 62129454243881)) (node (node (lf 125906229469349) (lf 3227973) (lf 125906229469349) (lf 125906229469349)) (lf 11658900734477227884572) (lf 51133398278171) (lf 139104127639757))) (node (node (node (lf 99516339658901) (lf 8892402629997261095088) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944579064422562) (lf 3473779) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 140202833862863)) (node (node (lf 50031738724379) (lf 115457101795695841518534718) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405347) (lf 1490998) (lf 3691405347) (lf 3691405347)) (lf 8707854109071898132676) (lf 13134568226422340206628)) (node (node (lf 53328528793625) (lf 3457315) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339638497305) (lf 131956697071716) (lf 31339638497305) (lf 31339638497305)) (lf 120960574849172) (lf 1080992019110461608)) (node (node (lf 10847144912193109418018) (lf 3178833) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823216705591) (lf 53332555817045) (lf 62129856929895))))))
set_option maxRecDepth 524288 in
private def p1821957 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x14f442f4d9388ea1cd26c8c8110e65363e22886fc9b1b112423684a29b171edc46d4d898f6e235a6c3c1f50e6936163098d838aa2154c5df4d818da21ee422a86fc9aff1dc4458496193762a744b04d7d91920bf444d4be98b2a124c06a49199516246248dc91b089a2fa25e7cbcf005d35ee04d83549af311d429e885f14da2a744538bb69aef1e3c3c684db096d35d60348326995301b46544d7380be3012499c933003d35c632686c69adf15346b6c06d0ad135ae22986fc922f31f437e4915922e24526b4c4750b21359e03683269acb114c6b1c6fd18f6159a6b0c02f103e251c5158a6893e3096c13085e30bc203fc08184b5095e2efa233ca8913e10fce21c84ed08cd0fc61f9802107e1357e47288e30c7e32e26aec8b911b22a344978a9b175933962a28ce49ab7015c05d4d598416094a6abc4f709e61c626aac82d041e1d326a9cc17099d34a62418d289aa313f4013863b0ff1353e27c84609a9b12046a4874b0b5220b44158d4b817200da6a4c00b0902351e3a58d458e9e20b410a4d4396de171c5aa4d4189f2119a699cd331a7f1da43b18ad69a7b20b44414d3b96aa1d5c5ab4d159a2a2b7401b875d107a2b6268ac7690ec234545c34d398ece2e0a699cd3316fd34de371871c9a6b0dfc00880d89a671d9c56e4d318eb21d9c56c4be38c622f8a68ac83d006d26c668a89b09a5f17142d24d2d85ce220a695c2c910f527b653a89ec9a5320ac3a54d278f5a1c62692c3ff19a9348e15280269a430e444594d1f872222c268ec1ed06e1346e46a8d1998d22a3268bc8231205345654889929a272a745214d118cb23354687cc530b2134365438a149a172f9c2c84d09953a2842683cc4514851026017840913af251453389d69a030fb41f58d009a0b11d43984d038dca227a4abc957151225da284c5070a1134063f48026929328b4491c02f1246252267fc3d3074d33f667588f499f7293c54e89e699f322743d24cf79976129a67aca07152228c2679c437090d33c6450881b11e933be1c288b499db04641e549998fca009a496c92d13312656543899499d731a45214ce985a21082673cc7d188133963f2888499731fa465c4ce3924e26ca670c9271411337e4038cdd8d9e1cc266dc6cf0e693366105874c99af0c4420883c499ab196445188f899a714a44414cd18d1a333e41e8902999b23d46348a2e999732fc4b14c85920a32144834cc985a200da663c6030d5533163b888ae99870e144594cc18d5e142628488f493a327441ef4cbf952226c265ec6710b4532ee4f48a459522291265cc7eb004d32de5dc899092cf28e44b34cb590221ce24b5ca8912d532ce47c851511ed32c60178107128225b6545896c995f13342fc4cad980e1cd2655c45f004d32a62a6856a994f0c241c2836e932f26d411a89299252265a652c89b194726bc54e8a7899431a0c26585fa993f1fbc0134c9d90522412547ca91151d326e2e188b49933170c4594c918b8e324264bc351192b2ee44d74925924a2942649c64d0b45324633d85a2991f1a1c2d44c8d8ffa1d32645c4cd0bf5322631085f4990f0ca44dcc92d137132163478c83906200da640c30907020dc263fc56b125724ac5064c7d8ad631ee5248a75141531e61948c77941a31d651c89b698e727a4638ca91140d31be63489e698db0e3c45a4c6b97ea26d2634ca9d1535319e44e834098cb1a142d44c638c062362630c4730e612636542898c98bf0e944e3c92f138d31763b688ae98b724ac4f74c598fb2238a62bc4790b2214543984c558b2223fc629ca15150e2a82628c02f08f6313e4a189e5950a2792330c8a70aaa198423c8590989b1064625c417006d3126184838506e126864b88a671341311e17b83d30649311654e8a4e988713e40134c4188a61c0261fc6cf0dfd30f60a5864709de13f43d44c3b8ba622ca61cc8c70a9e226a60bc4ef182d30de2e185a284c70abc1314c358e3a1c6c27d87e7004d30ce38e871b09f61182618c529184130be41f8c2d8a5200da615c2770f5530a636887af0f19309e10287750e9d309641087aa98471b443db878a94b72a7452d4c2185aa00da60fc4f1053a009a60ec7ff16e1306e27885f898332a744c84c1789e2238260ac3b70be9304e13383c6982310542098036981f1ba444f4c0d905e240a605c09f013a3012604c9c1180f29d452a4c0583ee07e45d3cba70009300e02e8568980306f438f4bff882a1a3c4854bfd82960f125fdc3c502f217d25fcc1190be92fde291803697eb24a45244bf381360d4a5f8c1f506a12f9e5f38a1097df1a2c5f6c689006d2fae375889e97d324640024be7925e28125f2c71f0e321dec0f14bbd800a072c5de4be38c5e009a5f0c3e917692f7e1f483e7004d2f7618b8bdb863200325ecc7a50f560aa45ebc4f1004d2f56262802697a720ec5e8c839006d2f3e4a08bcd803e2f2e48d893497931ffc3994915922a00125e3c6f1099a1ea25e2c6f300192f0e0338bc180de2efe0028bbd803e2454544893297772a2448a4bb9953a26ea5dbca4f0e612ed63f087df004d2ece2658bb18d1217ca5d7c89d173d2eb645283ff11ed2eae45387309753131c2214ba7805e24645458940974b25040174927924e2a4a5d1c43b08721e8a5d0c0b10b492e7e105874e973b11742be4b9b810615f25ccc13b004d) (ReplayFast.packedGroup 6 0x3a8452a4ead8832241a6bec6850bea04f40134ca385ee0bd47564a5594aa16ac4118829079a3aec6be8b7b16c62aec5be88a900da1b5c61c8ca3064d35f641483cd08a635f45b28b71157a153c2ff806d141a159a75dca5510522c246be8b0a9897240c482867b0d1a1a3c75d88b1115e172c625838908360b1c760c87d11061fa42a34c4b863a312c1ca4ebb920a240c346868f0cf61a143aa87710eee1df475a8c4b079a106c16388810f5a237c3e98ea31d363aec75fc2f705ea2bf275dcb331d623ae475d8ebd86f22bfa75cceb915913aee7558dd7168d3ae67588ad915a62b6c56788a91d6f114c61c86fd17ea29fa75ac8770a8e13d44704ead9d5a3a6601b8c111d313ab657e8ea1806e106474cc68f120d35f6470886b11620ddc43787ad1052208c75883cd0eb2114c6eb86fd1486292454e8a75136a0c9c192806d037a2aa400a8389049e2ab40f688a9137529564148ea11d5a238443588af0b862d5c414882f10623a8474c8ead11c221ac45785c319720fa458c82f7006e053c2e88ab510462d6445883770f5a3ac41e687fd1d6a1d647558ad107122c0c4548a551af93aae0e48eab1be93ad67508e991d5a238475187e910d61eb441488231d620f3444c857b0afe32e41f485c3088a0c7445884630012002c21d8759113e1bf418d8a49071229d456889b503920ddc1924eb382ea16a2756c829063a20c44178b3f006e23843478cb9120e0fa4754c41902ea394672885a89ae700240058e4e94ab1d644548a7f14f229d454e8a4914aa26bc37e87310e660c9c22484731ae53a8641488231d323ac4418882f0ffa3aa45a48b47006e229c470814f0f5a21ac65c88af02420fa409e85ab162e0bdc4648ea1168215547564ea99052208c7548eb18d9e1b445c24eaf827a17e2754c8e11d463aa42bf4dcb915635f46e58a109d5b226c53f8a7b14ea2a445308a130f161e3433084af04b63aba754c7fd105223843f4886b0f5a0f342228cb907d23ab44538ea89d5f097c5e7493f951224fa756c445063a2c8445882f706ee118c004800b0876227c18d838915b234c40e486fd1d5731ac1924ea988ea1d647524ea788721342752c7311a0e1bf2751c14719713a66418882310522dec5be8b450dae23844358cb9115e0fa409e85ab0b86173458f8b5516de232417b88a708ea3a6474f855516c63a865f785f49d3f226c6e585909d33193432785f516c53a5e47088e51d2e3a6465c8e9d828e3a6e2e1857a9d3334045754e979a022ba274ac02f01422514533895c9d270bdc1924e918ace31ec3804e55914e3952747ce530b213a3660483509d171d5c229849f18e6159a744c2f517e53a1e45d87b711a93a1645c8d9c9d0722e446a4e818eae1bf273fca97125636ba5dbca9d176d39f63e084531cf72354670856694132a1c5044e799066240a2c6c58d094939de188889e9ceb244c3b188d5124e1bfa523ca87148d259654389649cd739ac5514e738f4217ea6f9c6cf0eb637ca738c8b90f82337c70c88d49cdf2a1c4f54e6d937e0d4a4e2c9db138939ae60387309b4b002402a8da49cd3230447b4e678f420f2a732c0590235398e3718e5e9cc3002424080bb0b51397e184889e9cbb1b3c3e08d6a9cb701541e24e5983920ca272bc829120539562c887311ca7301c50b4e51890e0024005843f1c9f0c6c44f4e4d8b663782725cdd911e939263b6874c9c8f2a8c4338e4594ea29ca721c4751c8314f424f4e3f861e227a63ac6e303be1dbc38e4a0d941a31d41934e3d8f5e38da71dc80708ea38e668788f49c6f1b4437f4e3586a6302c1a84943928600ba719c7fd110128de51c8a369c6322ec3d888d49c5f002408c8da49c5b13345e383c10bf538ae22e87190e82110a714ce1f0d55389e3d6871a9c4b0ed43d44e23879a2362710c8bf07a6236270fcd09145d2eee0028bbb12ed306644d8235183229e270ec80711e9386e6ec87369c3331145464e1790be2a6e54d8e15953a29b2709c8490f45384618583c49c1f020c07b4e0d9a322362705cd1911e938265478a309c0f0e2c07a4e058ffe380e36b87309bf301746fc49bb9376293c1a88e018e660fe46ffc7fd120937f603e83469bf702c46974df9888a15f26fbcdcd113d37d60e48c3e9a27344c4dd4df383921c026f8c79d079537be2e58d209b6f23046db4ded844221826f5c7ad0df937a66228a04989f313c0174de780da0ca26f2c1f50e65378e2dc8de18a7a1aa26efc1f511361ccc492c92514f537761a88ddb954226fe54389be9bb32a84529ca8714a5375e0e4832518d631026eacaa51256159a6e9c6eb0f45374650c8a391385373e07580e500b5373600380090de9372e5098a9114f53726453854d08ea114c2c88be70acd342e6858dae9b8f07241964a11915628426e2c39101ed284604d8592925f24bc0488a109b872814455809b125e284650885929b7336e41934dc188a6159a6dfc91311a936f62a685669b770e246ac4db99a1226ba6dbc80111e933f636887af1002244467e86fe9b6b1ff44814db387120dc26d8c38f116136be2a685689b5b08443a94dab84221d3a6d4c62511c9369e26885f29b4b13442fd4da38dea227a6d0c4d10bf1367e40887309b3b196447a4d9b8a9a18442b48ce111b5366629e891310d1249e4938a469b2f0e1418483409b2b)) (q (ReplayFast.packedGroup 6 0x308e45d8c2284c70a0c1314ea789da3a9a7b1c77b11693d860a5864b1ebf00941fb4f5d899617ca7adc4830ea53d6626587a29eaf14ac28e88829eab21f428f88849ea7123442f4f5189961bac41a87a29e9f10dc3a74a6194ea298279dcc691b6d29763cc85f893672a1c4d949419522297249ac8b91e7a205c0178941151624d479d87bf0f7a007a7a6c7db0f4613b438c4f4b82e60f127a4c05f01a53d1e3ea87d7004d3d1613783c2927f24fc0174f43853a09ea7a0c67b120d380e23a8e029e7f1294253842908ad3cf630b83db11b13cee46b88d507b60f6430a801e9e73101c79bc65f11f13cd603483db064d3cce09983269277007c515893a9e63198c2aa85909e5f225437e4f2d91763cae3d888d69e53180c5a04f2790fa13dc4414e17921a14f470b8e8494e729cc53a8a349e4b0bd4455809b06f60d546e885969e4727b42524f21951e284a4f5ca8713d61292777ceef10bd3c7e6db8f1d9a3238c278dc09106a93c6645c88d69e2f1b3c5a24919923200125e5c2df003e2f2c4d34cf999f20f0a4efca8513bd3c5602e8326942b2a1c50a85929e271ebc5a44f1180a204ec0464f0f836606c41e14f0d95362182785c8bd1e13180c46a4f0781362aca782c29907853c0e1e3831704f507de45481f70db61cca4ebc809101600bc4eb840a9e03204447a4eff84ee0f0a72dc3191cb53bf6342890a9df707b41254ef39de61cc277cc77b1161385642f8a4f9c2a293a77bc4c908853bd62aa8b409de722542ca4ef190c23bbe46b8eed951e29ba4ccc3cb078604f45ec47f38fce26623f8c7f1004a1fca775c8bb1851278654489e09dd31b3c45088070e653b9e105836c9dcb0bf41ff83a69dc72eb457f4ee19dc222944558b5e9dc32c0c4518b129dbf2e2c4518b569dbb08441ba4edb804600843fa4ed98c56239476bc5f50be60aa409e8c17004d107e0ba8179186d107620f803108393b1e5498a330c2e236409686aa9d83101c33688f89d77385c5d64dab8dde36aa75cc09b0b6e165275ac893112e39ac47b4ea9890a146c294887e9d3b0b3c13d4e978c7e18f40134e518c7218ec0134d65804600941f74d6382f21082642c53d0ffe1d743d8885e989716b46de4c39868a0d040a3808894ab13dc2a34a498d9e35924ddc77d1b610cd67668c851d9a0cd441882c7120619ec760877d066a0b1c41889030cf63b347608eb511021f4c3d6875514aa292476a8a071d6226ec5798b6516e232e41f688e51abe17f45a3845313df153c4f749bb9d9a3b54524833510620b1c20b89030cf63b045038eb511021f4c75887ad0eaa26ec44588a915c62c1c65c83ed11ca357c2fe8b0108a627be2dc8d6293773b3476a8a4914aa0cd441882c7082e240c33d8ec1140e3ad444087d31d621eb43aa89bb15c62c345828b0719720fb44728d5f0bfa2c042a785b91d6e0bcc4f749bb9d9a3b545248a5518220cd441882c7120619ec7608a071d6a22043e9875518722c745728acb197226ec1f682f3113223946af85fd162e16e44f74c399d9a3b5452a833510620b1c20b89030cf63b045038eb511020bf44dd8c3894f729ec44d4c398fa61eb47548cb91abe052c74e49bb93760ddc1be88b30b962ac24ddc1f51daa0cd41638831120619ec7668ec11d6a22043e98eb10f5a1d54524858313762a745218d6b1d2e237c6af8b2a866b3b3419a8036940f1ddc59949ef9d62237c3f4864302920d1c0de892588a63a4219ac68f12061ff40ba8c371a2e10647668c1107f2295476a8e510b4616a42d585cb08d633cc243843f113e0bcc62588e3066a0cbc65188b10eaa1df459988e10bfa3ac475c89ef15922b4c56d8acf11521cc44928c3893df2ac459584530022128c4f489ef152228e45038a570ace222c3984eb9968e2d9455e8ad90a9e114c0088e8d8ace31cc2514c4b8ffa1eb43f1886b11620ddc1c78e8d1d6234c47548ebb18962d1c75c8abc9d772c045568eb988a6004437e8cbb0945312e4548c4a9d5334c475c4e8d96122dec5be8ad711521b5c3b08c4b83ea3a343984a559d9a1a1448389031a2e20c401b817102ea17d42fd85a90c5e3aea524ced51d9a0c745248685120e240c60888311d5200da524cecd190a3b546258a491d9a30447638a550b56170c2e588e511c617f43f18b7b16c62df458f8b451576153c36b82f700da15a45028a9d14f230e44548c4d16113b5676688291cae33143b889050d1e3b4e2cd8cc90ea1312e76687d31046238c4828c11189529267668a490b863b4c7634a499d9a29243d688e31da62952524cecd14923b4e74c8ed190623b3e209890494933b1c52a85ab0b9623942fe8a489d9b1a346064a49965629243ac8b3494933ac422986fd149229d450585670ade153c0368ab69d970b9c41888829d931a3c34680369d8f295447187e30fa61eb447285fd198a22bc3aa877d10d6240c48286850cf61a343478d5f006e105c75f8b331d623ae40e486ff149229d45058b2f16563b0c5984ec5962e2c7458d8ec38b7235f62a78dc094ab312c418882f104629546be86850c5e241c01b817102ea17ec2d48ebb887a13426beca550296312c41788311afa009401b868f120e05d46488c370c8535f652a814b063a0fba651c7770e412956625882f1062328c47082a90fc61fa443588b1115e0ddc2e585c71afa) (ReplayFast.packedGroup 6 0x16447ffc48d0d513f5e7ff854d1fae2bec57788f90bfe3fdc5504fd79fae23e45bc895715c13f5e2a68aa1153e28247eb90158bfe37027ebcb7715aa07247eb4ff9920e3fe2809c9db14b627c43c64ff99f923fe4762cb1d162e2ca458f8b1b163217fc8098c711d89404e58b8b1d0b5a228c58d854f1f9a17fc5098a31153e16442c986a90d5623e447a850502a60b0449c89712022178c5108a091d8940460a98043024604127fcd00b1ff1403e5a788a3167d40365c188a316a9402e59688a3167940261c588b09ff3401c7fc8ae6a00f23144658b6c9ff33fe459550058a1612e43b3845109b61c127fccff91665400e2c885930a1612343548a2f18d223e47c48e9588023a527fccb2f1ff22b32800c313042d3fe67fc8b2d1fff16b45984ffd9f123fee50c8a9e9ff33f24596895716613fc660b844309f613e44704fd785ee29146388cbf14321b4c36a8fd706ee22c43aa8fe988a6159c38285fd0f5a23827ebc2f706523a4c0378067079a0f3c48e88e5126e17f47f449578a9e17fc7f88a131462164c35486ab02a63f5c1bc837f12ae178c5108ff7941237024abc15301fe040c0c1895701413f5e0e4854f1fee1b4c36a8dc1140a283c4ed89b90bc6178474980ff0206135c7eb4ff78392153c17b897d12fe226c510892b1372178c2f08daf1d2603fc26b806d079e3fd60c18ff3924225ea7f8c5ff0a9e3fba4fbc183097227dc4bd4fef98e237027f6c2f718e232fc50c83291d261b4c36a806f00ce0f3c48a89331fd7183c7f4c4550acd3f9e25c8fe5923a27d27f1caef1fc32bb43278aea9fbf2d0c5a0864f167d3f7636786d11fb6193c5b8883316e53f6e5ac883316ad3f463698fd09fb32ae47e98ab69faf0f3c5df4fd592ee060a7e9c54f0bfe1aa43558509127225ec0c181230256178c2b48a0914413f4636a8ba69f9f3e847e6c8c511862c6a7e5c8c51f413f267e48fcb16c2198c5a94fcb8ca619645a84fc996f22d7c3278b6c9f8f0bf41a84fc584d21e9a7e1c57d086e16927e0c68f006d3efe566876516713ef613b89989f7714ec29a8bce9f73026c2cb4fb7961a1edc5844fb5859e0b4c0dd4fb3841e1d4a7d8cf470f453ebe01a85231f5b1eac53c82789f5722fc45d8b229f53149c29184429f4f2b046428abc9f4b05dc0604d918dae22846c84fa396e6180c5b34fa19f3a2c527cfc3ff15fd3e767c48afe9f233e447cdcb910f6e2e0a7cccf89161e36dc5864f9797222e545c58f958ffe1e2a7c9c17302353e465c88f8b17053e3e7588f8d8f6e1bf27c5c6d10df93db67b68b8d0f6e2dfa7c4c8a507fe23e27c3c53d002212927c2cb8315c22e2c58986cf1152361a7c1c6910a561a5c018817710921d042d24f818a5621247bfc0310d313df63798695861a227a348c69500661a427bdc8bf11722ca27bcc6f1113d3dde0bb80bc9eeb224444985931ba20d527b9c17701853dc6376874a983b30745b94f6f86860d2418681e49edb1ec43e08b7c9ed72adc04d8b049ed3002c0db84cf0f553d9e75586470af13d9622e800c9d5715f40a48578950f18a45434e85816e0dba738c8bd117e2c6a6e4c2970f49366e04180f09b1310e422c8cb4950b001c1878a849a9b22fc71088d50f822bc26a4c3d3117e1f045488ce311ad337e011811a8b17162c1aa4cb58f4629e43fd4a75835629d254ecaab07162b8a548c1c9188d2a2e3ab8ad895132c241c58aba950f17ac3168a79004d2a1603e8a83868a0d0c15281e49503133426285eb08c615e253fc313062a003253ec6e508ba29ee266844294f31e8c14e87aa94eb0a640f14a67838e30fa520c90d1ce128fe3ad8eaa947b1bb46a64a3b8b5a366a51cc6ed1a9128ae2d78dc89447243c7424a1f8eae337a50ec8bb1b1127664508cb4803f276400f400593b20012017ca2b005d257e515895e9273299c49c492194ce248248fca67123d27de53389f6928f2a144a3491d950a24724c2ca851309256e542895a92a72a144a94931950a24c2370ca8b0dc127ce54589f2933b2a2c4ce49839516260a4a8ca8b12a12536544894c93372a244cd4989951226224beca8712f928665488a7a93fb2a4450f49c9952227224baca9d12e9251654e894493b72a7450e404d93b601324e7c9db139d25a64ed8968826f28e409b493d947224f24fdca39144526b651c8a188a2f29d428b44e994ea13a20d3ca75034d226e541889a92ff2a0444d497d94fa226a4baca79113525ce53f889a8dc328f4370494d94761b824a5ca410dc1251e51f86e08a2f27f428b44e993f613a2183c9ad060d069e4bf81a6928b25f40d3416592ea059209bc973026d01364a6804c927b252c026402f928e00ba49cc945005d007e49e801e926f24dc00f49219272007a002c9210009247e48f8004923b24740024c2b8de630aa71ac8a91c6927c646489f09ce31d5c7384eb78da23ada67ec8c119f9275e40389d69c2f228c70b4ef3914e3bca6ebc7671bad39d63e08e749c571bb47154ea58d9e3a92524c7591491315e4538c569d6b223475a4df780b237da72ec75d1cb93ce64528f389d8322947604c85922632127a6c6e51e993ae64558eb89d0b228c7424cdf9142337a692c8c51a4932d636b8cb49dd31d5c7744edd86263b726fac75b1be935563778d54984b1bac6124bad918a2eb2613c6ef184d))) (q (q (ReplayFast.packedGroup 6 0x37e45288a6f1b3e2d946628b690f5e41fe29e880110bd33f667e907d8eaa3ffe2e188ae99fb2ccc0e48cfd1ffe2a7c80388f51022170c59c8cc516693ffe5998fff06ee32627ffc1c90da20bdc2e18df8891f123c7ff4df9948a32fc3808df9065141ee2e290798162168a83bc6dd0ab628620d3cc0705ee1b5c50c855d0ab641d439988151286247413081bf034d41d60f981f1174d41ce30090718a6e1aa2837c44520db1c7438c82a703c541ae6ab8546a0d302c41b75067847208dc0cb81fea0ab140c59d9055167a419659790638ca62cc26a9c7d91aa63a5c4705055a0aa2b9a82fc1f51b2141565988b3d20aa170c457900720be416a830c55d0ab604045d3505f959a40f42df905da00a2bfa82dc76d1669415659e82f70b8622bc3b68777200e29a45508aa5136628dc82a85fd16621ddc354853d1671416629e8b8c9aa71fbc37288e3054a0a6c38f87a50f5211742928d52a0af12e42338932a0ab170c4598377115e3f4e74d857900ba1c4419383cd11d129a681588f48a07140c5348fd31675405e2d6854d202d414e67a8566a0a31b943ec87a3209f2384826c8e3182e411a7e9cb3d1fa62cb2822c91f020225ec0c14ccd900e33346f14fd39f92401c7e98ae7207e4114597504b8ad60ca422281bd1a6d411617b90491f92401c2aa904520622cda824c6e50fb22384471871909f2411e0a58642a08b3f241cb9045135a2a9445788b10baa0e2c7e750458aaa16442358b350dc6409c3a788af11620b4c2ea838b042a40e600581a918653f4e3bb903f1fa62ba45778aed20722bdc2a685ff20871644820ce1f1c9940fe2d985af16853f4e3b687771fa62d045b48b650a9a38ea801cc5311e93f4e3b687770aaa3f4c5ba8e3b16e13f4e2aa8777200635a450989ad18e22a9447a88071fa62d2c03685ff0ad13f4e4d68d09154a28bc47c88f5080610044038fd31695400e2aa876d0eee2d1c5c385ff1bc628cc5188a091a1a27f42b485670bc6178403680670202400a534c50314d22cea81ecf8907fe0de481dc1f5207529a659e8a6915cd40ee6ed8fc6a0731db423a8af2a06f11d472a4a6994d22cc281ac7770e3529a653485b3165929a67e48b2d200e29a4597503387fe0d4a534ca69159940c636b881114323c8e54f88f494d329a43668f22a05f14a4242502d9b6e2ce2812ca11161d3c8e2aa8f2316721f8c3bb8719204a33142b888e0a04b1ddc3f18719088a2cd423a87610b22285c4d689ed154a127c47a852f0ffa21ea791c5551e462a845518aa51a1a391451b85910b2611ac3b4853d08e211d472686af166a18143008153204e1ff443382db05ba2f3a791c8f911ea3e7c3fe8807166a1db481388b108d60e2c2c88ab1142e1da429e80111e4529a62aa82f70abe3a7c50c897512fe11ac5098a31153e26bc4fd859311f223d453487fd037a409c812902b966a40a64038b38a04b11d481250278dc61db43a550258fc61ddc811c71b0dc62cd2810c45d0885253e37187188a072ccc3488397129e140a80fc40308022f3a4a7cfc9165a2cbc4a7901d8b662cc2802c8b307162ac24a7c94f16613fe648e899f04c93f9e5588fe58ba23f7e1c588b2929f253c5734ec582062efa4a7cacd200e253c76282f70aaa3f9c0e48fdf0da21b54369855515422a7c5238d0d13fa16442f185e102063f948024ec585ee15547628fe794322a7c7efc8f916793b162fe8b3b167a1b5436981c905ee155466a8aa1153e26cc68689c90b2623941e6832b1d260e9c01d837906fe040448c89590141253e0e482f70aaa157c803894f12ea25fc50c8e9f145e26bc4d689fb153e164c59e8a6982be100447a8513127224fc4aa897b14d2178c35580ff1d8929a617b86050c0224cc1e7832b1d2600ec1bf8072929f2cec36a86d303920bdc2aa855f200e29a465f89fd1fbe178c07f8103073a0cac749837f00e624544a74fdf8bfa072447283cd1d260ddc1bf88b30ba22ac2762c39d03060dfc7494a698da21b3c2aa9007142628c454f85910b26057c76286a90a0a2cf420088f5005e3934534881e9d8b155450985930b22401c302846b153e28c42388b3d0daa1b4c36786cd080223d43fe8b3502be1d2c3b88b3912722e9429e897b12321abc04a81828a073fe41fc8ec50a062c527eec419006d140e2818fdf1fc63f6c7ee4fe396de2d543278b629fbb3f8c17b89571fce2d445a989030a9e17fc7ee901b92ea28146e04fe79662193c59745038a063f6e4658b2e8a07140c59589578b5e2cb2281c957168a2dbc5788b5516c6240c2ff82f70a9a407463889fd143215a42b385e1086a019c26c8fe70b22342451786a90a063f6a7f3c5ff0ace13642b48067086a406c7eb850b146a39147f387fd16f6395c4198b7f16fa1e0c248885ea03b153417b85ff142628c42c886a9203625d45028fd6a03717fc354850508663f5c50289db0bc6178408184d71fb73f6c7f3c6db0dae3f9a7edcb7b1cae378c5bf4fd7891a159a4abcb2b12ae2d445758b531206153c17b85ff1b8228144ba86cf0da23f6a4abcb2f16622b9c2ff854d05ee255c481901b12fe24ac7eb501b8d9e1b4456c883315b53f5e2a68dc09d8b3f5c762501985ee2862762cfc91d893f5e5958fc9165a401c597854d1fae2dbc5c185ff0b5a23e480bcaa1154a28246868a370ace) (ReplayFast.packedGroup 6 0xe9c07c8fbf0ffa2ce44008807166e2cd4849c6eb0f493efe44085470a3217ea4adcacd0d5a1ff44ad903d154242d4011863111ca04f47df909316653efe47283cd1d2626bc68489b517ea2b343d682f7147e2cd47df8b2d0b5a15342c8897508d61b343a5875521913efe3d68ed70bf21a0c85c8fbf2193114c38250b98fa61dc466284d10b363dc285accb9176a408a81eca4713663a4c1e690b511c9256e3fe839711c623841e685fd0c623a4c1f789af136e0a041508c69125628dc7d088f9080610044ad8ab1217a0e2c59688b11896114c814495b8b761aac35481810a5e3eec4408b388d5b1ab40e281bf0392256c32690b9207a1fbc5f18ed6a07b3b5c3188cb9207942e60e481bd0ffa0e5c47188e10c620fbc1508b33205242e438d8b390dc6430e4038b34a1731ddc43e495b85ee0e5c7d08b33205222c41c58ab112b6424e3ec87e3205b40b459b495b91c623841e685fd12b540a659990150eee40a24adc5bb00da0c9c4db892b146e421c2b786ab0d5241140c084dd12651ab64ad84030cbe1ab281ecbb5202f2dfc4008b7c92b7405c326865d0cb2256a80bc1c91666405c3ec87e320472cdc4008b38a02f072459981bd05ee405c57f9089207a408a846cacd211a193432f865d0cb2430c85c9092a18f1b445ac50c588a615ba849c8f708022eb417b8ee3165a24e485e895d1dae16ec03685fd0652424c4db855312ce029400880d4a1732a8452389b32171430e84686590cba197c3268acd039206fc0e290c311ee100417b8ee316662cb44a18ba51fb23b5c5f187ef11c60f3485e806d064e26dc49590870aa2154c48e50c3959a423432c865d0cbe19344adcaa1136642a454f89c9148e07140df82f70bae256c2008943174a3b5c85a88e3079a0c9c03390a5216224724adcaa1148e256c85a8ed692b72a844d990a9153e27244df82f70bae238c1e68327074e019c036810712de256c0518353165a42ee55890bb15fd423656688f51542291c4d990c1211a42e420188f50d5b06fc0e48aa11366430485482f7154a28dc54f89c9148e2ccc86190b50fb21f8c4728b3716720f348588327074e019c0a8891d126e183c29d86aca1872a7c4e48aa1137e0bdc4719017079a2bfc1d3815906a543061e781c51d254236566908d080223d455089b32152291c17b8f9f218242e674983cd217143065518e4503922ccc80b87ad0fc62ce47dd822990be08a44325017954226cc47188e1079a17f4193901700da42fe59690bd956242ee2e59004a11b175c56688f515422a7c4e489b321520bdc85d83cd1d260c9c1d381c900ce01b4083897112d625dc0c18aa5146e248430786ab0b56423285dcacd11ea2a8452390b991ca42d447150b79fea1aaa85ac7ad0c622f8c5da8cb90fde2cdc59c8b330da207243b286fea1671ddc45850b18aa21b744be50af9c8a282a856c54d0b2542ae04d8aa8a1530bdc1e8806f064d429e1938125074d1e3e3c684db0f1d42964b6899d04ca0eac01e8106a1471b943ee871ea1430044253509f8dc61dac38d509d8f8614ec42f509b83921c12840c39d167642045954cb1857632c276bc8e51dae238284cce371691425e5da88e2a1030e5c76cc62b11ca23841548ed921021f643f68027027a051c2fc857f212b148c753509193ca0e9a840c62b11ca23841548ed92102051c0138c170bf201447c95081855218ac2bf84fb08c6009c21c8eae873b0e7457350518db21b6c5d34ff790421d2a1cec39d16613fb64008bac93cb273c553450396e2201c5ba439d967a2794281839d15993f66309860f1799158e19488950ac61c021cecb3b200e3fb48408b2f200e23d43fe88f90802100c17b83971656153c2ff8ff7073a42342d585cb15763f648288a3314622afc4be89fd0f0e17821cec5ff0a9e0bdc1bf806d210e281450789db1372178c1ce83269fef072484885ab0b96424c7ec8ff71465424e1bf8c78a12322cc1bb8c79211f40147e74c7980da31e48434feda1023fb459750458aa2154c48a4fed954a28dc5508a091fda4114595854f0bfe421c84685ab0b961aa455f8abb0a7a41243bb8ac0a11b22bc8029089a02a40f457f505b9bc62b02822caa11412416c2d58a9f05ee41dc5528a3713fa2cac2a785ff12fa178c84386ab0dbe03fc081904497772eec0c1505b85ee22bc595854f2062405682d8b329fdb2a845048fed06ee0dfc45985ab0b962acc2a790149fdb072455089b31d260f347f6876721113fb654f8b2b112a16e47f6508b8a7a16fc35450899542291c37f87ad11c5421e2dd8d6ca10b01b455449e593ca2cc282ac64d012230da4f2c9e515cd33f62ae891c93cb2cf482a850319fa27945665083966e41f647188e50c7e2ed24f2cb33210241f44f250818ca62cba4f2d00721022cec8038b3503920bdc2c185c31ffe33144598b390a7a420c4f48a9f11f223d420184011f3e203480285bf0022250c25284a713ca10a6214847aa1070ddc2e18cbf1bf20ca4366805d1d3615f431e8463001610dc7e185a102ee3e0c34b8753006a0d9410a508196761b3c39181c905ee170c45983771bf2264c54f88f911ea33c4534840308023e7c4039005166e00443e9893f047223844d28e9705020b8267ecacd167a415428182f719fa19343298b630da207242e18fff0b4222cc3aa846b06ee)) (q (ReplayFast.packedGroup 6 0x165c2c9843112393f9e79e8a93151a26cc4e390a69e933cf46718f3498bf197432f82f707a6298c5498a8d1366271c6348327074e0e9447b805f1961298e32e865f05ee0f4c71088d70c2a12b45e6893b174a298c62f88f715422a7c4d989c922120e9a62fc2f707a6206415d880f074a1f3c4e589b3152112b617b8c5e814b029456640a18b8a12b2023c5970b22011c05040a5a17e0e5c1ce8f7b014a2cac1bf8cc19fce3e7a4d5c92711ad262601d85590b251e2649c878912aa00040394537838a0caa256c0b106de34bc18983150af210dc00640a5814a16fc2d58988814b175c052853707a60bdc4d9832700be3cd474981bf2182100420189ab152a2a3454b8a61138e31a451b84ad11ea273488489330756266c88b893e939b185483844ad8802100c17b83d30cba23cc4a18ba5123a2f3485284ad0f7a1b743c549ab87a60bdc4d9832700be3cd402e8a9121823a4c20084031c42235c30a9109126624ec889893f14c619744d583ab139e2a9c47a8935101a1f3a4d5c9b31e6a1854499899b0bfa06fc064897d0aae1a7e5958e9b165914de4d983d305ee0c9c1ff85d70d3e2a5c51b85370c2e04ac355864d0cb244643c28989a00a3e7a3c2c5c30ba22ad229bc69f152e28dc5468c691366430420084030a6e197449785090c2a3fd435745379366430449c8ba512f62f340c186150a6e1ac234fc3d313663a4c0df82f7064e430420084031c423cf446b8615221224cc5e68921133625e44aa818300e6010449f897d0cba03241d589cd139e28dc5538cc081931e1413240a58bae272c5198a93154244544da89af136e2fd449489672206388430a83d311ae3cf42eb80a511ea1ff468483d311ae1eb471086150bfa3cf420083ff0806175c49a869f0a0214246788513101a1abc59580c9161a2c3c58586eb0ee21e8c43d84c50a8d032647a87fd08020ffc20183f907a626240e287cd051e26ac596859701220324117823903da1d541ba8b35113a1d324d5d0291ffd262617b8933127624dc4b589891356298c17087cf03923d2459685970b2202540648557020e08bc48e819d07553d262e18fff0af21d54222823122161c0234fc401080624e45d289712239029620083ff08060bdc32e86590d3e24e45d2897112ba2f3414483ab020e02947a451038bae44544da8929135e2a4c71086150bfa0f4c46b8f3d1542272c2008403220a446c88188f5223b388430a83d311ae3cf4200840305ee2f3449a81c505121f3414783ab020e012c000800312ea1b84392872b0461446e200840305ee0f4c326865d174a2f3414490cb075544665808ab321ea2cfa88aca932229445e40b82648f1324e45d28955214a01cc020803d12fa1e241d551159542272c71086151e7a100420182f707a63a4c8609109037e2f3449d83ab174a268c32e8265126a23d2889ce93218244460df8bbea21f15640218592a21b11742bc510b834207fa884c2f721820c9c490803d220f25c40835103954228cc4bc9103174944165508a3312e225ac49c89770cba440e28481830d5d42fe85f8b3ca1f3055435550bf873a0e5c7bd90bf21f22cc2880c2f715262a344d9897d138e0e9c1d281a50f12099400c81c5020e43fe033832aa1e70bdc1e990fb19662a8454f89b3151e272485490c11c420e9c30c90f321fb25ac49950fb85ee0f4c49c893f12e243ec71088d70c32186c4998c5fa1820a2462f89aea1f70bdc5498a8d1366271c87983a6a1f316e43088e21151a31a447c865d0cbe23dc1e982f7138e0e9415d83a7152626cc50485d721de24e45d28971020e01bc19585690332435a87bc06f065543d62e59078a1e70bdc854832700ce041a878c32b0ad206fc86b50ef8aa6019c2b450bf872e0e747bd90bf166143b66038972a1d717544594d0f8cd6343c67850bf959a18447108a8d18d22a4c85f837f1f3e2ac487581c90b7228245238fe8a1d742e48048b2d2052288a85fc6111c422a5c51b8a8d18d22a4c4d98a090802100c17b83d31d2642a48608327037e019c03690eb0b5a42fc7cf50eb889624be32e892e889724fc2258ba4873b0e7457350e98da22bd2873caf510022bda872c5fd079a2392871c8e511c61fbc5f1444b9266112c48c491ba1c225d438083031235438636a86d31231437e32c90ac873b0e7459850dd983a2dd286dc81116e543665ba880116e50e761ce8b3aa1af15442a98918814b010c05246a7936e259c49589b513da2fd403685bb0022114c7f48d350d4e129a86ac4450e394206372871a9d2b06c413c4c9388063a52356c9bd153e0d4c47c809119250e76840839d0d5a434e4628b3c8d5b1ab459e50d18a9a2d7a867ca0d1b5d43364ba8a430dfd42e62e58fdea11b1a0c01b503d890600da7f4c4530ece159c44a8c409f7f0ad415f8230889715442258566925f142435446ad959a1ab41bb837906fe24ba4adca311bc524be57f8ab1217a40144588b2d0b56005c3aa86590a9a256c5198aa111ea40a40e484531f7e17f447288e10f5a42d438281470286290c49780ec9f7f28ac6f18b350ee22ce24adc54d0eaa291c5048d0d0b2211d480a81c91fd11ab6566908d0d5a0bdc4ad864d11e63efc81e89cb217223941e683a7219703e42fa50b98c6242d27dfc3970ffa0bdc47188e1079a35943188e9307de26bc150829b138e) (q (ReplayFast.packedGroup 6 0x26cc4b28aa3118a0bdc45788b30eaa0ddc8609005202a40a40089179231a2cb47e98b2b1ace01b42de83cd1a6a03548718c5902a62cbc59b90770a9e069c259919a9fa718d47e9518d94a634342db918ca373231447a9029115d46de31984629c7b072471e51b598ee15aa8d9c8f51b6e201c5c251b18cfa19e401b51af873623da8d6c1c905ee43048548329179a019c8cc90e1215f2fd44b94a298b7a2e943b490c12152450c51490af0f6546ae46284012353203c47b4c9f8fda327a8d3cc5b136d4696227849ea34718d42bd51a18a9e0bdc03381031279467e36b8a18a33b189433886c4a33717a42f0810301fe181c5df50f785ee0f4487b519988aa1f0c84d5197953e36da8cac7af0df9252e002894aa32741e457f4a2992722e94514866f0a9e2f3422786070acd1636262854881af35d400890c1118a19b4335919311ee203c49c8ba512f6450c0c285390b1a035a8c9c8f3203e14e442f84e521414646036856aa31f16cc8c6c47523171cc444a8590a3131dc445a44298b7e10a28bec80f05b645f230ad1830c2e24cc30a87c711a9185e30b83d711b1440e1899102a27f14f42df908b139a1abc30b913ea30f115c4ef8936a30b28cc76389cd1265460e1ea91818f92235a6f6cee90f8237b461f5067927e250c4d2898d20ce0b8414783d511ad45fe11b823505160b828bece4711ed45ee0fa8fc6a2f31b6c0f88732a2ef10e48bac4ed08c545ce85f857ea2e311b42c8516f88ea127a8b6c12b093d45ae07c83aaa2bb11b48ae51698b8a15ea8b3c62b0af503260d280c8a2cb186430d901f0ed2455a87fc1c921fe43824b7c93b13460f4c17b896ea2c70f4c46289af137231a454c88f51c42235c40686190c361f2480f51018dca15ec2bc889f00ee0c4c7b242bb951a31a447b802f85ee2a344e383a505760e9c54989b3005e24e45d289a312e244042a990d7020e06fc87b516188c21c7a671cce31c41359e1bf8d66a2a3338c193496f988e25bc8a8515f80ba15f2735c81b08e639ac678515d8aae16428adcb351e022cda000c001007a14dc1325159844e219a8abc2dd0f9221828aac7551169454e7108e090d5104ae68489e68033006417b812b02460cac8a8c3ab037e09928a7c76d116945360f68ee8a29715342c851498a7a201c42f5147954a28dc6f14e078162172c7035145a26200328a1c37f1aea43045e651418ffa20043a686eb166d44fe0bf8bcea27b3e4c2fc513b8a7a219a29bc2f7079e14da838c8c5156241c477151399d3642fc2fa5117a22e17ca89bc7d10e3144d638f913394ea1ea2898c315113d44be29e911ca2431814890512d8d561aa40a981830a763fca895c05d1cb144a62938696a24f16cc29e8e4d025e1aba3d9c5390f66217a892c31322471bcc44f512181fe178a88fc4b90bd144763b490a0a22b227c88a85f2a2370044251511982e6016a88bc1730bf1445618a8313221f1334006510b84261d4a882c4452141440e106836ca17f04ec0288086a14f04ec2bf44298022129421484a6a11f2ed44734f3385ee3cca838d07b165932c617b8327074e0e94033815d196140ce3ec88e69e670f447994fd99fb22e927f3cba5133a09926bac2f707a235d27eac3d511ae0a241d24f49880610045d24ccb8a6211c425240a5814a2b9a660c7cd14cd317e17e903289c323e4200840311b22354354892f07aa13845e74a6395262a344ed85e30bc2040c1d1850f1fa225f24fbc4eb0a8d02960528b3c873b12ac2f040a5959a332c0528397073a3dec1bc837f13ee298c5b08b0715723f947a48b4311f218246604a63872e3dec62f8b05156e3f547a48f2914c5330668c8e2093ef2cc4665837f06ee02941ce8cc113ed3f565828fe5156d27de1cb8f7b1e5238845498a8d152e276c6348a37165e194c47a8b2b0ca6282420182f70a9e25f42f085e30a1e1e1c21a80ff13ee16ac45949f78ace1aac35484dd13ed3d2685c8fc89e5318447944ccb959a332c598404193920102665c0a5072e0e747bd8ccb18be2cba665cccb13722a647108f358c062cba665c40108060bdc1e98e9321820c9c0df8b2f0c06194c7108a8d152e276c6348a371e6a3d2402f85bf19953cd67108a97146e2a3463483971e6a16ac8474f35925e1aac49f812b1fa9332e329892f0d522e945e6891909ae156c2f04c5f8c06194c531ce211a3223e24bbc183127e25da512c1590086041a052c0a5167926c6367875b0e0125be0ad9108808300f402083ab14320ae406440a5814a2cc2256c2f707a6388446b84e7095a18740948133074e0c9c4d989ca88630bdc1e98e2111ae139c218861d025e04cc79a8ccb01b1187630e8921144910c60e290c1051e26c411c40a5a17e0e74052843115991e164da89ed093d10c617b83d3072e3dec595896f06ee0dfc53188f915422a7c4d98d0d13920e9c1d28a8f0bae0bdc1e983971ef6388479e88d70c2a0a2445985ab0f0a24dc490895312e210c2531c6590f0a22ca4b7cb2b0bae0bdc1e98fe714c62a4c54689b3138e31a419383a711f200f432f810712de254c62f807294c73f9c17b83d31c42235c2fe8615095a298c47c8aa1153e25944d989c9064e0e9c02e803d0af616ac49b910912a605640a8907100e5298e5318fe785ee0f4c7f350718022035a218d10f00e6041c1958159037e) (ReplayFast.packedGroup 6 0x23d42c8856b0806100439485130922419a000c3d3118a0bdc59c804111f22a8454f8a091366294c54789c91c42235c8c183a5074e1eb43e387c10f6204a4490893b179a24cc11189711346033c3048001045609948228029101e0adc4be81070006019c4a6875f0e6e45f424684950ad508ae4d981bf034a0cac2b0897c800300ac0168001020d033e094893314a6231417b869d019e18743af880722f208aa111c9b305ee0f4c1938c47037e06f40948995118a248449d89551346099401482db056e442430485df12f625f436682230eaa004411b42238e362cca020cb3904460e744628a8d18d223d440682f707a62a4c4d98a470802100c5d2804103921d943e090ff0dfd010611188c5151a31a447a8807019e01021cec8c5151a31a447a880d100e36dc020837f08020ffc20183d3019e1f045498a470eca072437f86d3112a426c4d982f706562a344ed89c7152a39145d2839d12a227cc531897b09c6447a1ceca470eca072437f86d5213626cc17b832b132a2e944a190e1131a018c0ff878905ba21a424d8232844701041bb840107a6231417b8e2111ae460c3e387c10f62088c306912b127624cc40689a311ea45540678aa1153e294c4e4917904ca0eac115c1030bbe245436c897c844723141e988d70f821ec43e391831c42010420084030456186c8cc9163124224ec4b889a3118a203447a8aa31c8a2a7c4e48aa114a60ddc17b9155019e45e413283ab020e019c1958223044e1cdc282886684570ddc46282f70d3a1874099812922aa033c40388f515422a7c4d98a5313920cac8bc83ab04563f9a067c377019d08ae113822304560ddc462880d11ea2a845518a531c8a219c2828737019f405445a40418802100c1e988c505ee01045498a8d1366271c4ed8c69188e0c9c86088f51b6e06fc4068ba5133a09941d58125007a2f3485289190c1641841ce4041918a0f4c46b87b10f8e38842fe918307fe100417b82bb203e248449b893b101a25544c689a311ea2a8454f8aa3132a26cc68689c9188e0c9c4b781bf00ba0104304891d00e6156c258897d08661b6428b81ff10b2217411b80cf018e165434f484f87a6388446288d723061ec415d87c7080246648b1880d12de279447a42bb8802100c46282f71e6604a44da89af1252271c63483ab11ea203442a884f1fce06fc0ce823084bb0aec2a683d3118a0bdc71088d72306186c30c87c10f62248449b8bcd12e22e948d58aa1153e34344be89c9074a0e9c12e8107144a000c2ca8475128d4716037901ea38719a433383d3118a0bdc71091830bb6182c30683a7179a273c5d28aa7235542461e988c505ee43cc8849091235543ee1e988c505ee271c63483a7235632cc0ae90faa2b3407c87b822b22b147067a482f7203e01bc2d790f0803725b417b801b09ba15b403390a5020e06941d5422d90be08b443251bd8f82217a649ca25215928562a6853715422a7c6868a8f0b2211c48d64537a2c615341ff88c511ea36dc403880d0a6e46b40338a93192628528d6c8c51c42460c8cc45379e920f4c46282f70a6e0cac0df81c9233238845498a0912fa15b421686e0a333186c30c901ea257182c306901ea0772a344ed85e09fa73884736c9cf153125ee08180ff00e5036e06d8acc92b324ac4bf41a78c6a160436586c50a3a13cc2a441858a9a2b3a06dc0a5034e2cec326839701b6171c0c2891ba37e2cb20c2c62511c223946b282a907de04f40a185f70d8e14642a440db9672193446282f7072e46f48df8a2912b226d44d789b717ea276c63491ab165e2cb40c286670cd22ccc5d281c90eca38f44f98b3701b62cac2a79199123625d400191a102061b3c25c8091166a179c2d384830bfa1b0447087df0a91036e31a91a3186e39b406d86c4830b31741cb864d237a46fc5148959135e31a48d589b712ce24ac462869d165e2cb459a86670cd2201c49c8ee312f63f7c8028e6d1656153c03685bd1a6a06142b44e6d8c6a468c61b86c5009e05040434a2986ee22ca4acd1bf165e199c3348a291fa62cac2a782f7118a2ccc0e48765235a0ca44ac8ba51e9201b403380a3235640145508e6d15fd3f4e17b8b332256468a514c6690cce1a747e98b2b0a9e31744628b35100e28a48028f9f15fe40ec7714a29900e0bdc4628d67079a316459b86d7145225f455091aa9fa70bdc5968fd31ffd46fe3318b2ea37b189436288e111ca050c8ddc2a907dd46e674d857d0c66466e21b8462a2fb23145d28f4922f94636310857a830b04bc0c250778eca38f24a4c9490cdd069e0528b3b118a2ce40d385ab0ba617342e38ab116562cb41bf806d0a9a1da485a8aa111f223d483b880d16663d2422991b5235942d6008854d00da0dfc17b8a0912ca26cc4be856b01aa0ca46ba90c1089e10b404a9110a0ef23d46db87fd100e2cdc59a86e50fb2409c3d1843d0a4212120d3cb39118a0e5c0d38b3303921d9483b90051f422bfc5508379148e26cc71e8e93166e0f34844d0970c76239283bcb39034e2ccc3b281c9118a0bdc1cb837f20ee2a8452389b31c7a3a4c19483cd00da420c595507786fe1d940e488f51b6e004483b8b2b00da114c19489b517ea24a484d8855047141de31a908311c2359485a81430d8a1b2c28e8548834f1bdc0d388c5211222ba0d3c6f723722a7c4fe8aa114a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0412e88f515422a8c5238e451ea61bf212ec49d100e22843ab86cf121a22e43e08a7114de29b45238a8f18d230fc37e88d511ae23dc1488451026a126c5e6825c893b201c45087570d9e243445c87c110be218429c848d0dfa290c5fa8c69152a23dc46a88d70936097409a828d1799126e4038757121a1f0415e82b31dd2293c430449191522ee44ba835306a21b6404980971809112e1e9860908670c9c63b8568886305bc05d439d8dda0aee377800c84bb1444119c163174908b61a982bd06a908ae2ab846d0b2908a6105838904a1089e02f82fb064d07fe2bd857d029632aa0dfc6d71791069644e8fac825f199c678412990421d3206dc5a50a4e33ca06bc4450af101063d687d3213100be3318b54805b153c2f1402b80022b3200ec199050a099200dc80d08e238e200cc19b039d000606d80a50d3a000459c8019003a174c2e685c705ee0f4c2d588c500360dfc5598ab5008219b4331825c80370bdc1e985ab118a006c020802b15262a344d989c718d2359c1d388f7156a0574331802e80570f4c17b8e2101ae182430c861b135e359c55a866d2121007600e837700560f4c46282f7005a07243b287c111ae2a4c5468a471366271c63486ff074e46ac659815d21fe2e92016c01d06ee0de401583d3118a0bdc0168a93152a2a3450489951c8a271c63483a5074e46ac47b8cb302ba2004403802f174a250c2ed854f133a26344be81a50dc209940ff842d038a1f2416e85670ed208cc24e8868805b00741bc837706fe00ac32683d3118a0bdc71088d72306470c30c861b0f6224845e6893312e200b4336866b0a9a2e9440791ab15422a7c529897d13920e941d3822b056e041c001894d0ebe033e23a8736805b2ac48c98b2c80570f4c46282f70d3a00b454f91ab11ee32cc01581c90eca1f0446b8a93151a291c4d989c70dfe0cac1d283a7034a1b4c0ae803d174d00b61e988c505ee2a3c4e48e2111ae460c8e183a70f8e04a430e402ba05222d200ec01d07a6231417b802b019e007406b89af0059035e710860921f500b600e8e210c3623146a4861907a6235c3d6860905ee311c19381bd0ac24244462815d074e272c4e7897d154e1b3447b8b3320521c6a015c8c5005600b433390f280c706f4713401d87a6231417b869d003a018c067ca93151a26cc4e38c69188e43041d283a7235623dc0df815d10023f9a031c8c5238612b200ec8c50cce32cc68c84ac80332ce400083d305ee1a7447980190b56174c2e685c700c60dfc5598041235a3d243b48a93152a2a3450489b31c8a31a48b29157003a43c43e391c480c70bdc1e985ab0036010403189b9153246b2031c40108060f4c17b90a9188e0c9c86081bf00ce46648d68ce1089501062d5866b0a22141c55a87690022359c8d384a4803723145598b3f0cc61da4008843115262a545468965136639bc7228c6901ad00660008b390082033c5498a4700321d943e08453213500661e980cf152626cc5468c69138e2a547228a97025e1004462801d0f8e1f243d880630036199c7a4901f133a01bc00c80ff026d006e34e812f019e2a4c54a8e45151a271c634801d0f921f1c4d9837f11e61934113866b00364562113cab11f3e41e459640638c9a17f43048062803b0f4c4d988f3118a08b42848f490a721da47789157044e43dc5e6401b880610044918a2d12860bdc1e989b311e645947a48a09118a19bc2a6897d003a137400d856d21621b7c033891c803b0f4c8b2876922ae470200dc01d0035033e1e988c511ae1f04067412f91e610044628d49019e2a4c54a8a8d136639144e38c692152311c860812f04521f1c3d8901f0cce25ba097c8c50a1214e480f40cf8c9a0f4c4628e2111ae17f430487b100c72ccc7cf8b37165e1b9488a40419672000402088f307a6231417b80cf03921d943e088d71de22a4c54a8a8d05ba291c4d98e4518d21bfc84d832b045a142426e8f49179a018c87040cf86fe0ddc479864d07a6231417b8ab1165645540978a93151a26cc63490710cc62cbc8c6862100ba0cac11380cf1de104be59583d3118a388446b85fd019f1ec45998f9f22022cda020c00111e62ce432683d3118a0bdc34e8d491656033c5498a95151a26cc7228c69188e0c9c0df805d231a010459786670cc63d2483891430f8e017c48c84ab0ab625f4216853909d101068608c4711e63ccc02087c709be08a2067cb2b080219341e988c505ee1a7471088d7230617f43e387b1008204847998133025e04a44d789b7138e259c1d580cf0cd63d244ce8265032a06944ba85850b1215ec2bc80d3156201dc7b28b32819f2cb474d8c37009e021c83d8f9e80831874333901e80030f4c46282f7000216ac2e985cd0b8e010406788f915422a7c4d98d0d151e272471088d723060e941d387c70f6204a4490897105760dfc5598ab50c12324a15dc2f707a604a449d89a3126e311c19381bf007a09940149109123a18242ef9171167d033e067837f1566285455a40cf85ee0f4c0678a93151a26cc6348b2b1ace14dc55a40cf918a0f4c46b87b10f8e460c7108d490576033c7108609109d088e4b48a1a819f23145598937203e1da400889df101a14cc47a8c6f1e7d01061e988c505ee2b045a58b5b06fe359c036854d216a00444da89af136e25d45498aa11252342449588f91f12) (ReplayFast.packedGroup 6 0xf5c4994f53988a34248c585910b2e206c44a85570ab23d4a8c5cc451a12462a93dc111029935be2d88d6ea4f327ec55252778b6e40da93ac7af1ad549ce374871ea4e3170c2bc526f89fa052c0134cfd8ab633f2936d2690c76394465c926b87ce238a934c8e511c20fa465c5267976a0fb44725265948e26cc2b08700a4c708243a64d8f8f96363a930c9cd0d521aac298812d179d404e4639012a4bf1b9c374800ca4bb0c3492dc30f001948f600f8a650f9d38e671c85f4a35b0bd445591ac8a7714ec307923ca4b3051c043525795ee2bac3ae84751caa49563ff8af4a4a7241c7bb8374a2f745ec455835106a607d404d8abca2f72d5c58c88a922f549460a5813f078d1e261bc8788a49f13ec231524d9186198c47a524b89da133a924c2a105d9491e09e811a987f1f0461f5245853209e2921c13f023908ce2838232a4831bac3a9523f86860d1c1c781e4a47b196435444ad88aa1134256523b831a1b1a7dfc6cf246e48d46b88fbea47316542888592a46b30fc53392349f7f41d45d28231051e2f326b8c1f31f7e1cca069c5931ae2034a91bc1c7246b07045df523383860be4194523180da31f2671cce3188d48be3758837222948b64198904a45705bc05e522990da1b1a63ec76708a631f485a52278d0e168a912c75b08ea114c88d521d80224872911c0b906e90cb61ed80690659487e2aa921ea16b072485a8897188148860488d1ca43f198c2c9521d88de128a90dc5cd11654866461866311f1485e2aa864f0b2548563088dbca1bf228c86f42298eea08a2909c54d143148462f9852b0f45483e41c920d8d12242a905c15502ae23e2904c2c705d917262e48cbca40f394c2ca520591420292901c2d1042d48061698216a3ff22fc46b51fd917623628fdc3010aa628624d4c98d13511416282853e90bb217425351f9888e2efa6b8c17d1ae147de1f28346a3eb17f436051f39176467a8f8c5b1142147be30488bd11b147b62a786090ad147ae3b9874ca3d309d41e551e784ea1eaa8f2c2d50845478e13a84130795478613d83c8a223071488851df8cd611c42c851dd82fa03ba8edc8011cd147660b480c2a3af1dd445a51d5889a24728e9c8c70dae25fa5f4c54d0b6201b44a68327135e26dc684896717d147463be8394941b01b42d88a0d1add473e45988af0ef60e52862c5bd2189370e2a785b11ade198c6e146a780da1a9a8e6c1c91ce9258606a896106a921660fa8858a39707d48e4c4751e4942d60e487672169471e8a888d6a38b08543a951c3914a101c1a9816111f14706165827aa3030f648c051b581f20f128d6c6cf1d3d469e30c88d4a33327141aa517d8a9e45f287cc65b21f1464e04f859287bb24844e983dca32311d475c45db8eca176a8bec06d089545c66048fc6a2cb1ffc8b1c6d71bbd3cde46284031e6d45663278e4c89bf137426f8dbc826b04d40988daea2ab070c48e401b8cd6006a895c675120d447e29e86b0a22b09d43d246f9951e23546388a190df2159a884c17902e60f1a880c67f181943fe048817d01d943ee229853d175a3aec55087c5148e294c4be870103ee26068228981039938ce36781f511523f1c4de89c1148a24a44f68c070dfa08dc25387330f5a0b642978e32a1e71b4c36a89148d4f07243538328a1e3094412a82c505d942d62298c41065222548da50b18b9642961c988b28447088c06a509988ea00443aa806d0b6215344da89af136e27b4684892b12ce12946b485691a6a14bc32685fd02fa1b1a848c97f135a3ae25d5c4750dae2eaa6dcc54d0b6201b46dc8a10a0e322ac5f9506781ee03cc0b4818e9fef15346b48e1f1bc53f9e22981c91d213eb64898e4d146628c46868a8f0b22224446a4f538e6a026483a4f3f92ea2a32799c5ad0a9a28445f390869de3063c0b38ded0be938f636b8e549c73148c2fc4e3782e2106a713c193031a1ae40b589069bdb05b40c74d69914e35a25d5c7ff1755324e2e0857a8397072c71b4c778fba1f6c0134c6f81060d0a621c02300421fe25e4c8a70b2a2ef67298734954f229c23a876100221cd4540ccfb0949298e23a85b700223ae409584a4948311dc23c8ba6945b0fac1f68026942b238c47083eb07da310a4f2c8e311c21c6c0a58d2293af0f9c1f489d693bf271444d49d79d2e009c27d88e092f73b6431588e511c20f9c1f4896f89f6009a4a8c54d0b6246424a6c54d0b6201b4506856a928f15544be485994a21cca42ac13f0791213e1e2829b07951e2617a87570d9e37d40fa8a43188a2ee4399835506a2057c4eb46e19c220f241668f428d3f077c38d466f8d9a035c37e45df948a29ba2edc6d1215e38f22c2ca4713661bfc2b0c897064914e68c68621217e17d454085f8834f18d447088e50552069c01384f70a6f1b04365816d0319069e0a18147034d14ce20883c28a2f114c2a78509a15e1bf2274c4ef004d12c617c897c895b070c5de449d8dd63fda24dc3d90f9a235a148c6d505f2286212ec90d11721f0436787571142201c24e88f711ea058c24d825d0e623a945208a5114a6138c5228a8f14e230fc46b885f026a0a444998509127d12ae1c2836c893b201c3ab86cf121a22e43e08aa1153e2a8c5238a53151e391461f86fd1dd237b446a88d710c20a4427182b1026a2f2a12ec80711421d5c367890d1172)) (q (ReplayFast.packedGroup 6 0x286454f88fe8a6b22ec7058e86826f244c3088e87152a29847758c23151a276c7228a93148e2a5c3db86d111764aac6c086ff10be21842268199050a14d41578fbb174a26744f990d71232098c25b810300ca44841eb86a1026d4e5e0d18264a72b19cc01b4d6198d2276c47c88f50bc20b042878d60a72720fc01b539188a616bc2a686cf1ad24e245094f8d8da23e329c7c4cb271b1334242538b88a616bc451854d0d9e11d43ac9389142629446b488ed0e614e265228c710dfa233c2b353879e5e27a29c2c45308ea4e0e3ac8ea4a70315342d78a48a6ff2b9417e8ae2a6fb13bc268537b8b5a193c3545379966a2cc459c8b3316562cb436786110f824dde2a693759e7e23529b9cb1f03922b2a9b8c17508354dbe010864aa6db1f0459c536b964a1f0458f536980aa046a9b3c907265a240a9b2cb3926c71f0459953618ec6114c2dc8e40a6bf2bdc5748e5d15e5495657b925515e53ca67948b430c122d825e0c55103862f0283ac65b20e94d761f985fb0be604fc27c864aa6b7231c9acd0ed1c094d5e103836ca6ab051c1fb535387120f2c0d882169c6b15342d68e9f113611e423b89c51c694d3620b934ca6a31a349a7c83912054d3641d8904a69716b42a6875708ea114c29e916d1ad14d2616a884481a70bd42a6809b00da16c41bd9071137a270c6388967135a15a42fe80d2a68f4b345c35345858e094a996c17518614c660e48c78a60f0b4c01b52ed8172168a6dfcf291b7d3f5e44a8fd68f131f043c452ad8eb24ab28b2c75f22c9185645f86148003087c00052af8eb24aba966c913260d1a9e1bf86a68897153c225402b91d600aa818c31d25993e3e450903089771bc425d4db985ea36e2744c7811f1d3a1648892ec9b3f0dec7444c3f8eae30fa0e5c7bb0395210e4508d9e90830c547424645908200d442146418c82008c32252ad8d9e4ab2958c7632561459645491648c2b244c30a400191d6000273dc8bb1cf54c1e3b19306a16b1d9c85a46a78ece1a9a8c7c8a7231d112e17b844a80570c740154fd5917e3f52966c8eb014940c646090309f3323147cc52998ffe4b328c5c8a7231512ee25d9298a44b16c4912517d85ee45f2553c5b7154d36e61bd8db89b1310ec6c44f7591563dd27b4c89d1ed13f2e1cb8fca9dc7231477152ed91464cb2949c6d125254b5e45192d69d1322ac74451df9146477a30bc8bf0c2d460e45f9182a243232c8904ccb8b66332a533c75b14cd3ebe2958fae9f7322ac7dc4d9f8dae367a947c8bf263133063ad8cc097571d745d552758da249d2945c811251d48664519218a43f228c90f412f918604ba7d9c6ef1f653e264628f889dcb231477252418de64a2a8d1c833248114ce2e091a285130c4429940c985120322810c6e720413a561658e94a5471484976470d8e1a4a8a922c1ab248910c602a8430a687229c59a5341907a30bc664874ea4570154915533f92d2283a99ec2fd23e54cee3088c4aa673001c0ec8c389e9f3d3c2305337862e227a99ac6530c061aa2999cd1f0ba94cc60d4874ea65f22b4077532d8cb236da995c31108220db2994c59718a63352993c30901620e0c1b85325800e021a4cbc011132e379a7ecc80b1fb14c8e1848c392596001c901507f8ed241fa990cbcd04654c7e4878e82a38f22fc1e991c6a63b01b41bd8326a637020c1c6c38d06894c661e988d6a62f06cc10a458b8b16284298ad19914b14abe36792aea6270de40e4909b18d63a4a988c1b304394c3e0d581e4a61b0f94473530b80ba0d22797cc71148a3cba101c20306d93cbe7978566a6130bd41aa530788a618449555305888a1bf265bc355196e08d2981c009010d4c066ec88fca5ff383447b52fd8c223a0a97dce091d054be645186590a9a18442c88f211d054bde3678732a5eb0c2425550df8b5a437a979c7b70da2287437f83cd25e306f41a052ef83520792976c43d090d4bae3e988e097e7229432c85b517e637447dc52e98aaa198c6b44d8988ba3622779c4751de54b9e003811aa5cb186c46c52e38c32113c2b352e1871622d2800c36f20020dca96fc05d01d94b763b688b0a5b711d47a989e6a5b3024465352d7813219b42c952d595422a7c5048a8f0ace4b4e46a8d27888a349a968c5070a2a217a967c4cd0be52e7e3b78b9ea59b1d7436b9276a5970d140278c38a59305fc35552c7887e121a962c11907914b0e3db86fea58303ac04752ab8f824aac37e4e7b8f6239ea95fca530e614af66038aa3144540de2a69036a577184471852758ec649d295cc75d1b294ade08c85f8a56b32143088a6f25672a3c71852b18a7a114c42f85df0df94abe30885b9255b114c52486fd11224aae5fa8a9511a94aa621d84628f1322a43c452a786f228fa952ca4514254a8e21d924ea54328644de8bf29ff715547fd9218a53f3c3c10a529d80ae227a48fc89111e90c1e48f8306a537020c2bd52998fb6116c3d1852908854a5e3be9295871222c2949c7af0f15162e45588990b15361e44788871b0d45d65d19174a5232bf4594905f1645480e1b8920306dd4a3e4508e68a51b05246a7800901114a2e13b87a8a5070d141a0814725054a261858341250f0f841f18026a50b0c34374834506821c6c38e814709f64a0e1548026a50305e401b51a9856646a293fc77518d949f646a88d90f8e) (ReplayFast.packedGroup 6 0x2d4c59f85bb156954565a98b3f16b62d64a89c6111cf55446a8888ab11522d5aa88cb03114e2c2aa87cb0f161a2c2c6428b06aa1b3db45228a8f2a16223c45d86fd16f9542e46a8b2b2a131844598550789e61182a82c30b217d540e0888147079141469e386c2892312444ba840520a1540627e87a2a9ff009c2628fb0a9fb0c2c3d287d51e8e4efe94393bea9f705d40b783caa9f30b4421154f782de015406153a9914a4ea2a7ac62d1d3553ce3d794f18da21422a77cb890c122d92a76c4750a9a127c62d897ea9d703dc7b18016a9d30c641e554e787f60ff45d254e592822942a71c6e329c316942d18527258d537e0f988150e65537627984f90d954d6636b935897833104877856f1782159aa6dc3eb0fd6238a8fbc30b23ed162e50989bd0b15536671c8ea70bf1535e31590e311c21f6464f813d028e535671c85f91d4e15faa69c88110f60b0c14b877905d553466de85670a9e2d429ccc1d12731533e1828974a99b20cc48554cba4ba227aa64c05d01ed531e44e8344a98b01b457154c38dc61dbca60c1d31865349e72289ed10be349c24f54bf81061712762c6e30ede1d3207fc0ff1d8952f61688214a977222c6e054b99112072437f54a382e60c441e589d1053609eaa50c68f0d1a52dc10994a3113a0c4ca5054a384260dd4a51859f1f6552de18a803704264f3a736c3d3251e39b41d354b58bfe421aa59c831120952c62be8eab010d52be2bf80df0af152b62fe8578a95719fc48154a9a7ea15eca3e8086a3d720a48f5444b80da2c542258b3aa94f120400654a581724e4aa51d223279e4e4c1ce94a1a9360032911c4192445527e1c3801701dd5276206840f006d2e7e3718b9ea93712043a95499816e0e72a4bc2c71101525629581791841524e05b85a8a92320dc41a8036a91f20ac4168036a91b220c43d82a305d526164c28936a9171a3c05c87490b51522626693e8a90f0c241c09462a90b084c81e85a8a19717f4865450589461414253548384a6094414f82eca9030c241c09356a8ff009c22f8578a8fb008c0a085490d8551ee376800ca8f330e4a3bc08900420792a3ac51b090951ce2e793f50af551c6109841706d94e4e41e9392a8df0784941871ea8db104448540fd8cee03f2a35c1b3035a093aa34c30d001946962a688a31d3d137e26f91a4a8cf3b44482882f006d519646f834300fe32e2a31c20b06e1179e30485e692df3a6c938814712dd2f562fa85f302222f52a30c77f1a3d517e2e185a09e8b0f9c7a2545d8c6a2392a2dc8c9118e2c6aa2ccc9f0e22051c2c04d019abe340447188e126f718f451650538bfe114c829937aa8af41dc6358a90a8ab0eb41d48303060a0f5c1ea8bbe9c9720447258d90a8a71f6c3b690270e9a4f440d887aaa8a307441a0544f91ca3404470502f8e9a40bc3a7439f95422a7c4a0897d073e1e32139c273006d5136349890aa89712143a95449907e2412a23c8e511c20fa464f5445895e2f3aa21c3e71d2d510608e802702e20f9ca1fc26b078539062298e40a87b14ac01b543b904a209c01b4c638bae39c46315439852a0f72921c3c9078605c492154378aa2154c602543587860f1413794338222009aa18c7d30f4d50be4548ee109022e2aa16c62d0c52009aa15c5550c9e35a22e2c5c50af950a60419427828a15ea961c6d12585509615281e8a84728b447182a7068d50863268906a83f1edc956541d920a4c1c1ba541b89f613f42bf541983be1a7c38e941789f64a0aa0ac59f1f49504e4548c4517724f5c44b8354a8232c1c0fa8b70a81f1b1436484f50a91503633d8f411206105461885a0a8170a94a04c14b07e9501e15482a7069150163088e86a8072ed43d25401921e4bf2996c3710e9e4cb43a653ff9dda217a9fec5250bf631942f993fb827e4da27a5c5a31ae3013c05d49d182f23d2a146c37903ea22a43ad86cf03921c045218a4d188a2ee449689b925ee1cd41a883551ae208c419283290a26057c1468131127e27429fcc89d0e9e3dc49fbc2d3042945b68b68594a7eb18cc31b8026a7e70c540038c49070a013c54153f18b6635a29f7c8a111fa376497b53019142201c9808ee8a7db18a42fc53eba7d62e5c45e8b6ca7d722e44618b6aa7d31ea43d182cf04f14f963d193e50f4d4f9e4118fb10f4e24149f2c6f327c70b3413c53e186120e141a153df964a232c5b453dd8c5e18c45169096a4cf499c47053db82920d0a48fcc071546295c4d68807114616cc4888659123e35a29ecc6591c754f5e0fa87610e694f5623a85b7114e2eac9e9ce530b2d446644e817722314f46290843d099d03f626280270c4e042c2fa40658eea1d32026cbcd1232019407e804ca79f02dc1ba4fb583a63ed29e6c31700194f2e00480bca79320fc485536982de4da29e3c14103194f163d88af4a78305e49e053c38c123a0a9e0c1710be94efe08883c8a77b204457a53bb933624ca05ac0b500194ee65498a091b794ede01b8d5500194ed60ba805aa7671eb4297887aa763083c01b53af8c224eb632c8a2aa5f7220c43e852f0f5a4bec35453ab8a3227da9d4c3ff05fa0d629d3c54d0b5e39f29d2c5490d814e8e45c8e83114a382a9d0c25d15ed4e7e43e939d852e0baa9cdc889110e24343b192aaa733081412853838b8e16827ddc45327053606109874c8d43))) (q (q (ReplayFast.packedGroup 6 0x581c3be87712a4e330c59d8b332ac6290c6348b3d11fe582e59b960990222cd2b03c6b71101581634c8e9b2c075604a6c5601806a57fe75385f2abfb10dc24255fb80aa02f2afccb8f10222e22abec3f328a253640b895f10c9a1a2448086750d0a3324af9803702e256041fc84450eaa0b1c20b88812afa10dc21d87530af61744afb95baaa33546459c55f79eda3ac4aeecb392bea1bf45218b2d166e577459a55f596122df45bd8b5527aa2aeaabec0f9088a1d5400680590af637dc4568775150657d459d8ae72a3255f2afad5cb15ce3afc59d8b151eda39b2af9c4f30a8d57c68bb85f2abdf153472a55ed98d2342447c889116622304af5cb8527e22d628e2c775238957a62dc8b52abcf17e4af2c1190019578e1de889eaba707d40df43f3aba60fcca2885f92bc304641de800d0876227aaefcb91172a563c5af8b8b148657766228baaaba7574c1f9959108420fccaedcbb1006d54ce5c08b8f0da254caa8ac88b11465452aeccb83169e2e445cb8b9516f21b4496655d788ea4692aead5d5118a230459155d5965223245c8558180a25602ae9c3f319bf337c2fc55d1939e226aae7cb2b2b9b153459655cb9f562c9c4648b8eab9315348b24cdf8062337aae3d531172e2e4c4888b76aacf3ac4ad588f915422a7c5238a8f232a3db4ab3519597022e3c8ca8b92ab8b3db446b55b5806200d4ada85a50d31570e01880352b6a167434c55c1814a2c52ad6c88d11422d1c56c8b7b15e62dc43538abcab572e0c5a78b9717163e6c9578b78ab1f3e445cb4cdf88ca11a40048cdeaa6b13cc234551b804600941fa5451aa364f0401b95352b1e56b4a28558f8dd21c54ad55451aa6a546c9e08037082653641d988e71d4e17cc3268317072e103416382d500160fe4222954528a2548cac795bf967656cead28b3caa47564c758952b0eaa56cc3be95b917022e5c5c78b9311f21ebca9155bd948e1bf2adccf6d167a23e45508a470dfa2ccaad9d5932a56554459e88f92b422a845239562ab27565c58988a917155146aa2800b2b1e51443bf558f910213cc2315535aa3654d49e08037059a0b54664800b07f2564c37487150f4a06ecad98ea705e60c3418994d90be616acac780f9027a193447395b71f661ddc3bd85d10b861734add8ae72b7254648e555bb971e2e245ae8b9315864f5458855b99f562b9c8e58b370f6239b458a51cb970e2b745878ac123962d6a9eac09b27a956de2cd8484ab6b0d8c45955b3800e5364ac0857aab63228459a55a39eda568c5c055af948629146348a6f11f222945868b07161e41fc5644cf78b7e33daac9d5932b5b1bccacd55938062002c00394d90236008c2315535aa36002cac995350dd21c54ad58037022e05e42fb8ea7098a1182ad5c31705a256a613881baab4f105401b55a5921a2ce2ad1cb8f0f5e2e4aad0cad716f62df4584928b2b33376482f552baa565662acfcf7b118a2c9aacec8f911ee5524403954aab370b5416687a4ab33556c5cb559791422294585559585fa2bfaac9c00b08c2008c276958fab1e56460bc81710bed563e003811b0bf15636019958b806a1082ac4c0a5164d560609d811aaa3700cca8d80352b021082ac3d5270eaa1ddc3bd95412a6202945948b1916422c8c58e8b2508ea247c421558595e62bac5778afb15ee247cabb5583aa4e2d7c6c98b8aab031a242f98525120555fe17b8cfeaafb2e345928b7f17262b7458787b72af70f4c98955799756293e5278c84aaef2bcc5758bab15e955d63a981b3113d55ce07980f502820232ab8c6d70e6555be5a5854d16b555b65a486d7168d5046a088ad4aad72c642a68b16aacf1bf446a951daa3a2d12a8dc317181e546c0058463004a13b42799566a8272b845c88b9717062d7c5c58b13158a11d474481f501360df4a098a42aacf17cc2959566aad3291c52995632ac1559e3be80352acb0bac44055639d62557aab0cb7d16aa2dec23a8842aabf1c047448af503922b6aa93d5271dbe2d7aaadc8b911822e3aaa9cb7d10222deaa8dc317181e0c5caa28e390766239ca8d84452aa6193434185230ce64904aad555d83ea392aaadc7552a5a5502a28c38f28a15506aa08b92aa5b3ac47b6952b2aaa54b42ef8edf23662a845238a530dfa2df4aaccb5517562deaaabc38f0681177e5bc8b9117163e442ef8c84aaab3db45ca8b87171a2dfc5ad95391dbe20447525553801617cc25e8462aaa32e045c48adf16222be4146c2f50519553e5cb8b5d0cb22ddaaa6d54b04ba547ea8f8b54aa972dc432c8b568f132b845c18b8b15f61e245895549972a2d6c32c8b74aa8f0bbc15555458dde227aaa1c47516b154dea9b8b5eaa832e5c5ae8b8f16ee2e2448f8baaaa7f2e545c38b8d2a72204471e553d972a2e1c7258b8caa773e9c55f553988ea2e1aa9bcb9517222e2c94c8ac48437086c0dd55358016119276fc8a11dbd54ce5c98b9716ba2e3c5c08b770f5e1bf46758e849d633ac45be86d716f554c6a968b95121e2dd2a96c90d2a5954be5bc8b4f0b5a2d7aa96c91316f154a6a948b5eaa5722e445d8b90aa532de499d8b4eaa4f229c76f55258dd24cdaa91cceb0df954864008e16aa3f19645b7551d8c222dbaa8dc317181e1a2418b85f3113e12f4954551992262cc2a8bd5172a322acc2da8b42aa3316b42d88ab8aa2f) (ReplayFast.packedGroup 6 0x1174a28965b2b1619cc31386250d6600dc01382cd058e0aac1f88cc30839562e0bc958aacb71dec3bb95d50c9a1bdc2fe83f90ce2596c20e85cb1cbe5a7cb51cb3d16625a864888b38ad3f59c4b1188f9154a28dcb4f8b431696422c559569f96725a060528de3163959c659e88a1202959a63138026abe705e43418cc9006e0b543a95451ac520d6c22e843700160024b0e817907e6193438a870909f217f422287550d0a19d44808689113e313466480372be60c6c3a99497142a5444ae5864b0292052c1a4877b072258cca8b95bb2a3210942a68dbd140a282c5048d0913da2a4c2c8911b11aa1ec4a9c442596a62d645ab92b516b50d6eb0e817907e658a438a87092d0218842bb85710c560d6c3b694510d32561c21283852c215146341889f090e51442d2435b87e65a042b885770c5a58a4310961d0e121a143bd88b3002e227c1ad81791bda59c2b1cd69b2c722352b0ec3f32cd25872b4ecb17169e00ac574569196925a445a7569b9c425a6657b8e3115e95a5e3fe8752ad2b16bc6de5693868e0d041c18088ad234a2c5a3568f8292052c1a3442580661092b46c3812c2158761f996810c5a58a438496632cf6227c732961d0bf55a2e7188b22ad132c6404d8aaead0f55dc57b5685971e2d745c48bab17255a0e16a8902ad0358a438a870907e613e48b0567f83760032b3ec3832c2159ee53f889eacf338fc006567387a62b9ab35c05b001958a61f996610c4259ccb3581792b160fcc27c919b2cc215c42d29673255258a2a4bc2d5292d59de59d9675921e2cc2212c035084959ce1f996610ae2188427c966b02f2240434286892bfa3324af9803711660b1c20b888108c60024005843b113e1d4c18d838f0efd59c644f96711c7e015cb375671801a030c186966f81de0e52b36c6cd0ea63ac2b35c3f32cce59a600484391765599e1f984f908c559966e68bb3976617eab31c03302e23a9c2fd566187e6597e27c8468ab17562c34c565b8b4a58a644f945186ce10729f2ca2d1c9d3d7617e8508976704fc0b8811a87e751441f98bb32c521c24acd8f5d08ba4f04b2d95b29ebb4f945d983f32c323d72b2ed287068d58a65d993e52c520fcab2dd653001958a68bb8f5c8f131e245ca55b397f200329f2d45107e62ecc8a2cbf9259e00327aed4950f4e0efc2fc4bb3a7820fcc5d987092b3651448a2959b1eb945d60bc91459f5e00da7aecf5d006d2ece8a293c108420fcc9e09145176600da8a2c3f305aa45d416a8fc527c90fcea2883f3228a56cc22e95dbabca5362ad9d45107e61c548a295b32c521c24b0c95db2cb339dc21156579bb24a2ab2acbf92c2e17caad9c035059a0b1c75392b70bf200341d9811108b656cab29c0370a464ada6fec30f1bf9446e56d8b8516b2446c55f5627ab8e589aae1d56f0a9a570ab28cb8f16222e2482f8adeac9f23643088b491e562d2ab26d5c717222e5c5a78b9517164ad45bc4e6d85ee39b2b25c5a90b42172c218564995f658dc9475647869256042fc529196424a4456556458a9614b2b21d63d169d58fe5938b9700562be2873d0e715f55866276843908c1580659088071649544e5ba8b7116e62c1cae98ad4a28b58a41f987092c32107421080351d4e451447385f9027a44c408d5145ac32514420e83f30e12544c22e9144ab670aac0135513ac021934b149619084200d4168841d07e61c541fc84450eaa1ddc3b6877b19e6544cb1f8b3b2b66549c59596432a4e5754ada88f92c822a842a68d0d0b2211d459a5643ac7a16bcb20cb1900562baab1fcc49070a5844b1d80df198558f62d78b5eab871ec45ac55b597222e545af8b8b08ea153436b87ff1ca9544e168841d0ce2571cae195b5189216aca89511b88ea446ab1dc30925960dc2b00d6292c325804210563996461ec4592563797221ec45ca561987e61c24a28961908ba536444f805900195866b1483f30e2a1c24a2896190c9a1a2448086750d0a23847538cc92bfa1d4c3bb889f0bf20164ac08f93027a313418d8349072256ecb1ad6312c672d2459f8b01168e2acc9ea8b4aac63546459b8b352c5f2ce4b16d2b5166158ae5968b3517562ce2b14c0331d4e5642a89d5132c4f5624b11962500562c5c5918b21164a4ad458e562595ee2bcc5778af5256a2ba2b11c0a51651544eae395132c432e5c4508b88aa27222cad88b4f17222de4a898b94ac3f2cdc9458b34ac3b3a9cb0dc035083558661f9870928a2578644f85f50be60164b0b43f387e65144af094d8ac2f10e400643f391c20fca2efcb970bbe2e52b0ac889114a1bf45845613a94e1692b08c30906894dce9b98ae4ac0b1c14b01cb7d15ae2dbc83f8b7e99ef580c4518b5515a22d745ad8b5916a62ad40088f6d1f1614f467b560396be2de45628b9515c2563c29e85b3197732ec85055b9ab7217da9ded3bd15e556e6ac0857aaafb11d475243f3aafa0fcc9e083f908421074b0096052b721734b01857aac1f01f400655b9806a1a64adc877f0b8658361c488b2ac0f02dc00655b9ab8e1934ae584450eaa3a6c2e188b319861dd402e837716762cf4b038b332b7202943688b22ac0f3db4444888d2c0e583437e8b1f238e2bc2b06ca4318d223ec4008b36ac0f2c948e38af6ac0b0fcc9e0957d0842580432682c705aa00d420e95cb07f211143aa96050ce2)) (q (ReplayFast.packedGroup 6 0x2ce4ba883f114fe005caa3831b00b2015c2fd864d0d161a246f6803701de09a4bb75547802e001c0db826d05560bbc01882c90186063c48580ef0c9a5dba906c5eb12165b9441d879f2a8d1e16bb587090eee1dec44f835b225651a422287550f0a16ac2e885c3115a483448389051cca17e488b864d0d12043cafd9307001a0dcc0db8ae723961ea4bb753d596322abc57e93d516455dbe59a8aff165a2ac49ea8b368f0b5d442bd8b1516762ce43c28b34a41b241c482920d0d161a24bb6c83b006d1e16b39805d16620bcc53f8ae7165a2b3457f84750a7a16cc1bc8785064d51a671f9468aed75d8c23257698a9a16b4748576796625d963088b3aaec71c246a796190e2a458401197619cca227ab8bd5e9164e2c745908b17164a5c5c58c575faa322ceaaf4d03f2bd22cfabaed70b168d5c36b868b5caeb72e4c3088b74ae175c2c5c45759868e0d041c880889ccb17e488b8e64aeaf3dec46c57559ef65d4eba788d8aea35aac77e8529090d390e5c48b5d1726390c5bb574face62c52ba6d5cb2d0a5b2646a96c9166d5d2e33885f2ae93231453456d3aca23764b6957479bb22eb2b9acb2917222e2c5708b1321a20bf40fa86d72e6a25caba2c30920d24c8aba1c5cf25355d065c78b5916e648545a4573f8b465cf62938486ae5b4a3c57955e1861a57827cccf992e5a2c8ab9dcb2500562bdab9ccb2300562bd2b9bc05500194f169e28af6ac9359245945735980e560ab99cb27163a184458b572f82ee5cbab98ca2316395cbe0b785f6a1a343445a75707ae0e23d2b96cdb716495caea6987a4a423132c908567f84e659fab94c65916315c9e184838106815c9609e8e64ae47132c33985f2acff1e94983967eae432cac59d8b31242a2cb2aa1cb8520b2550c24f571f8bea17e43448ea6ae3b2d5c5088abcae372d645088abeae332b0458795391d710a3e433828f10bd0eae5a18b5315de32a455c42b987560e9c15c8264ae2f14f423a921518e6127a8b7cb07160614f48b757159ad22c2a8b7d16f16155c4e04d8ab8ae232d1c59f93f116855c3e5f390acae1b2d4c3088b3ea41b3a9cb72920cae1718445b856e7968a5b9c5a657098f460b3c3d45707ae0e201c5878f8916495c1e5908f8916155c163d3803504f15c0e41d8fc4ae032d745a68af919522b0ab7fc03110915bf65928e2115ed09a641d82690f495bee08a800cadf31f049474387870e00dab7bc6fd2deb249c9474387840e0db41ba83872bf55bce33885a0ade32c2412e8b0eaddf2cd4b76cb3316765bae12e8b3899d733acb5f56e9a51e2bbab73cb4b04ba2d1ab6cd5f129b25b642bd56e58a4a3a9a9cac67727295b8eaf894d90af61a2cac056e18b4a5b7e027800c84db1bcc13687a89b3b2cf45968b312b3e36725e2c5a5113e02dc5e256dd8be65b642fc537f9d7e4dfab6dc36d001a083401b56d982e65602b6bcb8916ba5b446828dd911fd5b563418687108200dc881800cada32c9c1ff8b10ad7f5afc1ff96d0a3b303dc54291d901e5563e5c18b91172e563c4938e86ada72c9c5c48b8f162220445d656d1ada22c7ab5fd6bf16115b467c68b22ad7f2c347db8f8a8e032c7c59193730da21c02b5dc5f70d86059cadc5667a2ee118c27c85f2abc718846a05523a96600daa1ecb3307e73a1c59b435b8eaa0fcc27c835b2cce10e421d943d2cc6548c38a845d0eee1db43bd8e772bc65afcb5d8422ad875b0c403880117095b0e5c3881117195afeac985fd07f22f8c013952b0222189c2fd964d2b8e193447c96bd9542294ca898aa5146e2cacb30cde31671548e1ad9667287a598c21d843708720fcc27c84452cc218842bb85710c5650b473b96bd2bc6108cae38e7705aa0b443a9877f2a46091c4595523872e0fe4b2e96cb2a460ecc32685faad7b0d6cb33843b07e6598473b942d287a598c21b84392d7a108c3be82c7113e5acc1d756bd88265afcb6189030a3e00dab5cc6730a59578eb6195e2accf0d6c1f984f92d9a5af4b3387090e2a1db43bd9161285a5ae4b5456cf881a00dab5ec3f309f25b341ad96670e121c543bd9161285a598cb5c8e772d7a108a846d08d28bd5af61f984f92cce1c2438a91612d7a50b2b5cc41305de5ae2b59c30b2d655b363bb8462ad970b3416382aaad931ec459c51e1881a0c448f056c78bf604fc325543d887610e43d4959b17460efc2fd817928795b1637e8bf5148a2a54537886117263a1c5c656c388262fb2af1d5e30bf55b0613787a8ad7f104c20a80370d1220bc29656bd8e2a1c241ad96bb858e5ae61d7889ead6f2d6432c8b72acc705e4b3156b597ba227a863d0c716a95ace18b81e6ad632274379966aad5f00dca1d84cb0f4d5ab65ae8af91622367c56156ab8d0a1682b2ec30b2cb95aa6acd826f0f4a1ea42658848acb72c343d88b0eac532f8c8bac3e721c50ebe1dd83af05550d6e1f996290e120d6cacd965b22ea59ec20e51c9963a2bf45658b2915ca2c8458c8aaf03ea19642d991c8a2eb002c8ba9450ad4f59045af56a58bd61e8c2958848ad3f15c46a7565b86b658a4384959b0e2a0fcc27c965b28a21dec8b080170aee15c444f8a7f2b16106c9b8816b01de473ab2dc5eb12021e8ab0ec34106920c3c044558b913e3df492d5451801213345d9435bac521c5438483f309f258740bc835b086e) (q (ReplayFast.packedGroup 6 0x2c046bd8ab2abdf11d42d795eeaf5b1ebcbd5c6d110024ac2bd4cae903922b3abd3d28707855b6e2a68d68acff2bc457c978915e956d613396db055550fe28e852b110150ce5298d04a423445c9089709006d3c16b2195b484371d0cb3f943f1e0a17cc2fa96552866305475383b92a8a0a9401a96670e121dec10d4f0591c23c12723cb9116e641645c696c31c8e23d2bd2cb5516fe2e0cab0891f16dd5e5e5c28b9116b22dcc5c696c3123e3412782c743287e59fc84a85f9076e044478295c91ebe118a8cad52b1d625e5cb61919511ea58844508b852f122dea8cacaa1153e291c54795c523295e8e5868b591b722afa10dce77043550feb3f874306b65e8cb2a9433062e50fabd1d0952bce0c5c1e1979b8372227abccd59316e62de4a088e4aacff1d0cbcd979917f217cc2fa8bd5182a045c15284cb001a1bccb3f579986b61d0cbcc95e706b61d0cbcc8e672f432f6c44f579b8e860d6c77f979b2b655e7e1e087a8af370d6c3a18eff2f36579abcec7a90782227abcdc5f117b60f12bccd2410be2548a733c89d0be2399a77fc3171dfd548e18b9522af2f2e0c5c89789172d5e565c4956316f55e4eb6188f4a86717cc2fa84ed28655e161bc8011013632dabbecdb710023c32ad4c5270a561d4a9d8c3170dde4ec4ad4575185ea2c3c83b8ac8ae875b0c7055701ad0a37a4b8053d9970e24345c5511b971a4f645b94c73abd2446c639974099f7390c67d9684ac5f1ddc37b90152c5e2caab97d56d0dae2e1cb978b88adb708fc16b55ebaeb62d2aaaed7151605548e13b83ca9e0b1d0c1ad830b2f0a548c27c8577285a4a1c782965caa475e143a1830b2efa548c2ba88ad22ee0d1444f92b7035e0032a91c7432f0a0c2c2bd807d2f265e142bd807d25361d0cbbe830b06b645dc231966727da5574a91800caabb1a0c24396db08621692a91c4450e865e14986977d2e864a6c1ad857b2cce19348bb9523248257ac3be952b00fa0c2c3aa95272f02329ca09977b03720f0c1e6967716662cb4ba8978915be2e24aae8b10aea32dcc55f85bf25b72e1455f8adb25b6446aaf5c77f071e22caa91c64d222e15ec03e929b06165d44344889f2db60034986830b0eaa49040dc9523078656ecad183cd2ebe57d43378a4317ea342454a95c5143a2244af58b30abeb57d45bf5793aa8a0032ba1d7850b9a463404297430e865df4231979189e614dabc7cb332f1b1edc59b5785af0a1192bc5cb310c222d22bc4ce89124e2872bc3c1170cee17dabc2c7432efb0c2cae4577b8616227abb5cb87168e2e14b97d70b1cf55b6e65383852e5e5b6aad4d5a9006d578e3458036aa9b49040064d418f465c2442447439a823e9c134976b2bc655343b8877522ee118c27c977d2efe17442e188ad2b8e1d0c77095c08e8745dc01184f91cca0094ae3835b088a1d541b6873f0e863a543d296f599ee5702b0ad77b114a58545888ae32dea2bf2bbed17708c613e4bbf88ad2ef958165508a9f1546291c5478e452c0a06f41a083cd11ad5e0e83f8b7caf035cbc05e57059f162cdaaa6d5e32ed63e9c134954d2d9a45dc011802509f25dfc2e185f30bf2445c7c98699000e37dc01a88252f013dfe01a8f7ea52359dca9392911b3a2cdc7d088112a955536af1976b1f4e09a48bb84630046009427c9704aa5b177caa095552a9a54b2b82d77f0b8617cc2fc91171f023e4c34c80072e0a37dabc0c2790f4d5dfeb6e857aaefb008c27c8e652a360d0c2ba88b2a5235b4c5508a4714a64a4459b8e892b415dee7cc97391542291c3808f8b00562bc2bbcc21306d9578ebb585cd231a3e9caf19777a2ee5b72a34cb8316522e5c5ca8ae115f651a45895763adbe480aad0cb0907fe56827d3cfa729ae5d8abbac1f515995dbe7378a532a26550c4218d912ede54e45ad576f9cde45bc0fa847515a156d6ada8b4e9f4f1c2413497631f4e532cbb7577380562bdc5798ac715562b8c0fa880706fa0ffc6ee8bacaedf1ddc31095c70ef61db4b3d959315ce588c0158b14adcb572cac995c72a822cf4b618d9d153e2a3cb6451cb96b62bdc56085b723953e9e7d3877b0eda1ddc13495bf2dca5dbabb8d6d3172d5dbeac98b3d2bc22c52b7bd6dd29b23a9c0199580adcb1c24b3d5051ab622cf228cc0330a324142b4fc0dd116557860158ae69f4f5d8c3b687770e1209a47d38e132bc156e62a480330a3a56e2af0c71529b2445cb6e95c92e4a15ec45683489c275c249088e129f4f09a438487150eee1db4bb18e5f0ef61d54951958b1d4e00cc29185192bc2517c7d38575115a0d127d3d5932b7e15ec94d8085031a1b0caa088b306ee2cf4b618d9d15422a8c4df8a531c8a2cb4a8992912a1e2cdc7cf82fd20e23e9aae4c709113d55ee7be800caa8f2e245c98adf171e2d745a695c916211cee84c83d31acd09a61ad8d4104d21db48bb8463004613e4732889f0e7624126a0ced911c2238c27c8d4117c60a943849160a8d31f04abd426996760d6c134954728d244ac2228b15166a2ce4baf875515ce2ccc36787c12ded57ee49386fcaa8f241c641c9050d161a246415469a2ee118c3bf802309f2546c1c78e652dba0d0a9eac309070a584444f81af150548367be960e8f0b2c849ea8b2484d35dac384889f0ef61ddc38a835b225651a41f887852d3e18b42bb942d241a) (ReplayFast.packedGroup 6 0x337e2e8929a87e71734362439991ce17e488b889f076e491a171c3f3043610e421d921100120d6c17183990d121a2c01b8cdf2e3e3e4c01186850d161a24895864d088a1d5423496e30b5617444568f77120a51249838cfb06e657da66fc68b2e3e0024923912b08721a14326843b001611143aa871508ba1db4ae495e919f6337c72f95191dd71d543b697172bd233ecb1283d32c5e33aeae5964f16e6572cb648f2b2bd5337e18d9647072258d21ccc2e307e6193410d84390876484421b800b00120d6c1cc803500623bac66f86992c4e33aa7c6c089150533ae222875508d2008c7328f8d0eea5dbcae395cb2bb25904ac9956719d65e4a7c6d5c72b965764b2080250046568c3aa877f03ca546cbac91952f9e570410988890ea61ff447d8b371f1a290c5fa8a5b152a1e34baa95c507365ccab20d5a32f562e4ab13c4450eaa1c543b6877b2b0e58541c29744ac2b5934ae395932da63e645508aa314a63914a898b371672321459a55878eda59343bd95c72c4e5ecc44588a116e22d1c2dc976a99bf3bac1cc84392b0e337ab02ceb12fad561e77595bf0ce219343aa876d1e0a572caacd7d32a672a84a86ca532b693bae21c800908ba3baca865469916642941c480baa32b568cb0a94689dd711742e696d88733572c32684450eaa4e54ae3950f2ab25774ac395332a2a1dd4aec95e91d625b0ca9397d32aaa4654b8b97972ace2a7c1cc839b12823bacbdb55158eaa561cae3800b00125c2c22295332b46571cae584692bb257a4a908023004a5454184838503ca5a4cb0283cd11ae2a4c5238a092e8236dc7c58b7eabbb1a0c3438036ab0f002c3bd876d042e571cb8592f52b0d55669ca843900121174a865521ab46571caac9623014a5904b9c973b2a422c72aacc889201a1bf45fa8a952c92228c58c928f15d5550e343908caa1f14ac423550d888a1d542fc91172dba5b647c9924729ea174445680212fc2571c7b796f49c8f19dc01b42e387e65f54baf82e2870f2dbc4898b7e85c75f5410d84390bf2044488b83f3087648441ad84450eaa391c3448685006e0b8caee96510eea57a467d950f2a1a0c441c3550faef65892a86d5112bd233eca8689e914de543c17a9559166222ecaa15559abd233eca868a511d62568cbec950b1526291c50486fd2ab25d02b28d5dd28921dfab17ca9314125c82aeec71508b6572401383b707820aac16489049e7f5cbc79f42e38c9a10ec21b84450eaa117422c95a31cee227c01383b707825f1c171877505563ac412388b30ba25772b15cc452b6b58ac59b4e47afaa086c21c85f902220fcc326843b24220d6cbe895b51c8e58bc3ba965106225dbe1c49356aca354acaec95a316722cd4bd5825d2edd58be326843b2a5611143aa95d92b4654ac73b889f06165f3c599902d2f7e22945fa8b11152a542a723d52b0876002c3aa876d0ef6572473b86452c9a08641e0959305ae40b416c8aa11c8e294cb179650afa310e488b864d088a1d5401b852b0d065f74bef97d12fc31dd4a9657d18c9a10e488b80370a561a0cbee97df087611143aa97d0afbf10ec3bd8e772e155f7621d8437001611143aa845d1cee4714a9657db960e184458057ab971e2d345c097ab16ed5dbe5be951d161220049d1570b887610dc00591c52c9a3b84a9597d315422a9451b875514a6544c22295e92ede2e1c5a3970b1bc55f561f9835b225656fcbea57d9971a55bca788b7eafab086c21c91170ce600dc21d921106b644aca9586710bf204441f9864d088a1d54ada97d50ef61dd4ad18eb12a4e3c14bc98aa12faf291c52986fd2ac15f5621c91170ce600dc89586710bf20444326843b088a1d54be597d0afa7549cbc957d18c9a39dc770889f06165f3c8168b3caf9f568c5508a472f9b2cccbdfd7bf1f162bd2be5c43b00161d543b6845b1cee1914a938f050432009c81696c304ce2a8455182d714a6391416c968516722184be4c7b1166d56d621d8437088a1d5422e8459004e5f1c3ba82e30c8a56d41e69194af8f099c3bf889f076e5acc15597c185920b143a957bf9f16426c56d513d95b62d6457a8b49157e15342d7923087e72384bdf835b07e6320caaf43f3843610e41f9877700125f04234802322791c068ad80a51542291c38057c186b6086c004843908764844bdf83f30ee21df43bb864d088a1d54be085d10b863ddc64197c5ab962cf49488ca72f315f0610d8439087648441f987772db15ece593962101495e6659e95cb1dbe5ecc59d43f391c2086c21c91172f8e5efc1f9955facee2cf21f9c7772f82086c21c91172f8e10ec90897bf0ee21df432684451cee0e5c595977b0eaa2ccca958eb12aa22cd4aaf979917ea184454a83f2af83086c21c85f902221164013843b1cee445cbe392112f7e1df43bb8437088a5f1459e96772f815f1e3448ed1006d5f16846889f05ca099cbe1c3b72d660aaabe0c3970ee21df43bb864d0eaa5decbdad5972ab65ed2bdfc8e1043610e421d86770ce600dcb84835b0ce244ac3b887772a4e11143aa8b3d16762ccc59b8b2d166a1edc408957caf7b2ccc5958b2d27222cd2bddc5af0b7a2ad2bdccb450b7a2aeabdbcb4516aa575c5bd57b5aaa25eceab48aa122b55ec64088b36af5f1b445c74f8d96663e3459d564398d234248ad8b5f17164344b218d689af7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54b4a1685df04de2f1a7b9c21b285a00041ad845d0e860a6c08c800d062e572279fc52d006d1c06000821b09f21ddc8cd945f0efa4aa48bb86210c5650b42bb862d0ae217f41ad84450eaa17ec79f952b1ee64da459e9291194e582c3804f73802e0e5c73b811729ee557c0c780ef27a63dcca0953d3acba0c2c14c97a69ee72ccc59695512ad25ed454986591d0e2dca79fc77722ee000410d84f92336517c95496cd0c4218aca16875517465b043fe952719f62a845298b2d166a2ccc71ec6cf1a0933eeaaf8d9c8e03557ca9397b31ef65d4c68c8d9c8bbf50b42ef889d0de6579442745dfad8217bcb2342e38f6e2cca14dc5fb05c6213c18c96168003086c27c829b084a177c3428000884b1db42344001843613e414d84690bbe1a24345835b0436000448293070ffa44ac27c829b06ba17b432687550e121c548b095e90012002c01b883b2ebe2f8c3188a1511c6589c6f68b2b011a4f942128b370e0202445968b351907229c67d470186e622b4a4f8b2d15622cd42a69298884b10945ad45df843613e414d835d00025a8c31295be86bb1ddc234429b84361884315800106b60a6c641975e8537086c310862b2abe0002134c29b0f51000613480010d0e1a0c34286710e02086c2f685eb0c9a13e42fe835b088a1d5423486f70e121db43bd95c9006e350471e8be32c4e57541ae8e5f2ce2588cbc98aa5146e177cb9d435d967a57541ae4eebab262b745c38b0f03ea54f271ec77b0eda1d5471e95871cbe585271ed52b2c9a17f43aa831106bb564cb5e979284d3086c315857100021a1c34287010bd6193427c85fd088a1d54b27919b08c64aa4aa185a50012227cb8482690eea0d726e2cad72f062dba1d5cadd17262dfc5928af7158207241bf8ce286bb22cc1af80bb0722563cbe7902d16662294587939b162109a6a34877e80031c0410d864d09f217f41ad8445000244ac344868b06ba2f8c318862b1bda2854471890507ce0a6c3fe930704d22f1c004800b087658bc04683ab27c9366e50b8c072b690eaeaf48755165a10946398dc5114e366c0488373115a527c4538e0314a2295c6388a371c9a0eaa6e2cb71168e378c67a8dbc9b3757a42128c731b3633ec5a34d9bae1e36f267dce0308ea4f4a639cb73170a3fdc5a44425971a2e1cab795391c790d7610d84f906ba11a410d84f906b60004895835d0c96052c0a4868b0d121c042f5864d0bfa11143aa87090e2a1db43bd95c922c2002400580372e12366c2128e5f1dd51096ae595e919f60bcca88831b06920e44b1984252d9231cc2a68f3e9b374944167890486bb000434495fd0d160d6c8958701043617b432684f90bfa11143aa964f06ba1dd491692a92b4600dc44f883f0ea60b2c6cd95cb16665c145258bf5146e2a5446a96509b37568c18583c7079a5f345258bf5146e2a5446e965086bb1c04000964f043650b42bb862d0ae21a2c344835b225617b42f5864d0bfa11143aa8dc504d20024005843b006e227c3bf97032a2a0e3c0ed968d06923dcc6f683cd1b360d72a8ad60d06353716427889d2d82213c18c83111ee6193422287550efe00dc13383c7079a37b41ae839301e10d76ad18eb12b7657d4afd88dc8003086c27c80010c5611a410d80010c4a2f8cb24843b1efe18ac380864d0eaa1db4a9396a51e0a5b0c1ae95d52a6623d22efd6812d390d7610d96290003086c27c8dc508d254547bf821b09f237148cd87010bfa11143aa85710aee50b4b24800b0876177c3ba889f002e5bd4a8791c50ea65f749ea836906ba5484079958f15be2c9c57c8cf700015bd6a8a821b285a59242ef87750ae23714380864d0bfa11143aa8ba3178e1ff413788b306ee35246618ee12dc72cf46ce8a9f154a2a3c51b96e2aca359445bb56e3ab3e2cc49b5965196ba39345c9536b96663e069b688d49a933e045ca8b9717062bec5708d4916513e067c0900d11462d6c9cd8b5c9f030294b9d8b31164e2c649b58e168bbf545410d942d1b8a1c0432685fd088a1d54a938f812ca23ac4aa085df2f2e5b0c29a967faf4a2deab24c21b0bda0d6cb245651843617ac5d187a704de1d0aa8acdc5043613e431084689b8b1c0410d85eb0c9a13e41ad87090eda1dec6e28f811efe1e8cb2784612fbe5452b27c21b0bda0d6c22e942d2c931d0cb23c2e317b6213a6e2c76d0e121c0410d85eb0c9a13e42fe835b0eaa188431386730cee11846a080371e0a54acbe98aa1153e294c547974d0ef65f2a380c21b0bda17ac32684f90bfa0d6c22287550eee1df43b896cd23364aa42348017001215c43168577285a18ac3108c832c8e1a1c8468fc3113e5c24b24870127aa02ec6f68dc48e0354acbd9958f2eaa1c0454988a1148e5e52b24d52b072e39dc133830b2aa20f1c1e68b3311b25e24b3f8a9315b62c341bc81c924c9591e10d877709f211a4310862b285a15dcb6680090efa4aa43b885ed0c9a0d6c22287552c8e5924bcc93d51ee65f12b24c64d0bfa0e5c73b884f06165ed4ac7564784361ddc27c84690c4218aca1696cd0ee219343aa8ba3178e1ff413795271b3a2a846868a53165a2cc48c78b34ac6b0b3c1658752ac5f1a243459449006d589e1f38c12abef28dc72642e3862e09ac1e5421b8436002421c843b07320b8c2f955678eaa1dfca908ca72389465658e92b5162d) (ReplayFast.packedGroup 6 0x463c2cb97570d5620740a99260808f11d445c86cf1cd623d447c8f891e6e2074bd58939142628c44ae89cd0d56011c0c0901e84070c4c10157ab948a2a3c6c79106a8ab081c01b52e59b1e22549715107a20e5f125e0c5452f550eb60e589270935057622986cf0b724e5c30892af0f9a0eb4ab48a93151a291c5048a53138e05721d6c4530d9e2a8454f8a471412294c4e4815d9882159c45c89810aa2065c0cc92f711e61454a2a815d07590af622986cf0cba197c2dc93970c224abc15e87cd1526291c5048bc0857b22e4367849b25ca24cc49f881d2fda294454f92f7057a23dabf6c453148a31c45e04d838ade159c0378d82afbf1f5cbef55699172197432f86172f8a24ccab488f6a20f1f341ea8f18875b22642a98981032e066497b88f3103a0eb41d28939024e441a985c1bd2615522600586f129115fae2298b2aafd31bc42668a78afcf580c5ea57e582861b1a920c4c5248159261fc83caa76b0c64b2493b5006d5f8e37884cd2b1244542ef57e1822217ea9dfc30b277e009abc1c5452f055f7e1f082e904de076c15557dd8f6e22e4367905f14a2291454791fb1d125dbc743844d0c3648d2becc84f2d795f5e08c83192c9232841e586872fab09d401b4fbd8de60c5c7de57d18632592297eccc10f9a4bf29cbc7cb2ede4bf649392fc875329144e48cc112762f344d18ba502ba0ea49cb83a6af9b50b45ea57cb86164a1ca1a57c7945a239abe2c617203d5ed61eb901eaf571f54000978294f71bc453d579983e6207497b579589ce1bf2bc1c7d5098a188c27f52e587b64b9213fc755088a37ac13f530f85324c3abb7c4550f961bf2979ca45151e4bcabb5c167027304e40c6564f83924b0ab0bc941151e3a1cb278c22873f2a7c1cf9616a8df0094a37576396422044591574580fa15faba0d7412e895d362239074ae8b07845f19032ae830a943ec86e503b228b426293e8ae772e345b9905910bd5ce65928bad161d5cbe33b85f4ae432984551571f8c361864499570f8dca1334b3f92cf2e1717ec09f8c7687372a3c4a0839b1e555c16054800cae070c2438f83450dce1ba4bb152838e261f6c941570180fe0d22b34c6d90e614b46968851114e2294c4214c01997e2a3c9478c470f5a3002501c0852cd113764918a0309b91e3e1e982f70749137625184a509ba14fa1cdc3d507ae0e6c3c7901eadeb0c2472f86e70dd21c2cbb194c6adc71c4413f56cd94d25b1e45c8b3aad8b391464256bda85a17d2b5cc4d1256d5ade221800cad671a246065693ac522382b40c3e717c557b663495ed2a964a2cb5b52c586324b12b3fc4cd08861e8cb38c5291a81346e68d88f6acd350b42bf5001861604648008bf8aca317d42f981110982009ab27c5fd095217cab24c11917f2213c1e285fb285a580c0a5964789de192ab0bca8f1e55086e53a821b03c544564139114ac2b101449f56038c4659a2afdd2a30b51562626588250f45561e1ec88d8aad3207449f556783c25972aaac6292cb9551e427942caa8724fc4d282e0aa43204472a5469898e00da9b7c02526dd40062fd84ef250e352670883c9059a09ea67dc2a507ed0d6e2fd811904d6099c006847d0bbd086e15283c6800300041ad8907043533de59b86d11665086e13f8775002e086c27c84250c5a1db48bb80010bf640049b485770ae2118c004811b02ce03bc01880332552002c8cd945f0c4218ac3b885fd06b611143aa95c719ee2e8c3fe88b306ee33ec77093d51a9133eeae396e32a92553c7bd8cfb153e2a3c9b188d499ef1dc4ae387750eda1d544238cf7238a559c9ea9588a00309fc10d84f9084a1db4954889f22ee00042fd846300161884315942d0aee466c3ba87710bfa0d6c22287552f3a39dcbe393d32d660edc1e095a3238a177c15587fd107a0b64a9595c72b1e3e9c46a8b8f17021b44b624fa795262a545238e452f7e580a2efc037022e17ea13fc5df043613e413f84688c8b5bbc59e427f80020d6c483821b28d218942ef86451f4e000421b8631087217ec9b485a909f20d743bd8009023600c4177800b00662f8c38a870906b61114b518d4104fe0aac1e68a2d2a4e5614ae493e520020bcc1bb838b2a4154f632c8b3eaa430294b4e8b19129a2abaa34c6451f4e10e42ef8001043613e41ad946922565b1aa34c21b09f200042ef87150c8a3e9c21c843706ba54843bd800b00121c242fe87550bf604fc9b4811b004e00cc0188d41042e09fcaea95bf05de0aac1f88c49167a51a4b69552d9f3e2c5aa90d3832d8d54565169692aa1b3e7c59e549f95a22d5c5ac8b0303ea55c2322c00106b6241c32251758a7a2d0a322c7770e2a1c242ef8001043613e41ad84450ef64584b0c8009086e39dc2fd813f022e009cb6086bf22ea04fc013864b270653dc32246bfa50e0c2cbac4645aa5619140058219001217f404686bf0a5a00dc13382d705420f0c179949f2a8d1afe00b85fd0d761afc077949f169a5c042d78b5ca93f56fca959469ad92504ea868a92a5232b3c0fa8b009ee7150cb5c45df80020d6c48385de8e872944ada470183b60d122efc001043613e47b9919b28be188438096a30c5618b42fe84450eaa177c3a18009087210ec2fd811b00663504758952b2a825554955967e8bbf000410d84f91ee6466ca2f86210e0218ac1ad84450eaa)) (q (ReplayFast.packedGroup 6 0x1e34a0085ab0b96067456a8b1d0a7e2ae23dcd5cb0f7257a475887bb17062d54c5f951f206d1eeea9384530f7627fc5ac8b732f164eb24ffc7b710225814abe8a932e1a4c7c5a947bbaa5231ec7c847b9aa4e3ac45a18b3f162e2d145a798bd0cb2288c4878e6b153e5eacb4845898b1218842e686c10af221dc0004589966a1ddcc5d877d0eaa175c2c487b90b8e4e0c661846b167a2cac59d8eb10f76322459947bb9142290c622960b0e611ee634e8eb12a4e2cac4ff8b5d172e2e3c5c0854d0b5e11d4afc84531d4a1cc43dc87bb14a204ce63881331b7927fe5998b2b13fe2cda7c2ca931e3127fe59684531d12290c622847510862cf22c4c77731761df43aa8589270611ac5958b3b16662cdc22995930f6e3a247528a43102231147c245898b1227fa644c4532ac527feac98b5d16b22cfc5aa98c108a6527c6838e888a7f4284a6784d713fe14fa1f9c0090175059e3108c890b9a0fcc0b3857aad7f2f242ca81ed14260db41798a188b13549c75895cb0b125cd4bb196d11a0a29446038a452d7e54b42a68453318625ca099c1330ad563162e38cbd2427168495193fa8b13160ca938eb12b965cd4bb18d050b1229445938b4d24262c422c4cd0514a2296460389c5154623dc47f85890a9a4e2c50c98c396120bf458f4589962e2c0494882fd06b216244b957638b06549cc5e97631022153423a8adb315e2c32c60cb5f10222d62b48c5832a4e3ac46828a51180e291455188f72d22114c7c858bfaaa62e0ac5ecb4910222d3ac5dc77d0eee1d5448398472d66240c3fe8831006e10640b895110bf612a459a98bd16ba62eca4f58bd96763ac468298bb94a22504c5ccb3718462cca7dbcb2b05fa2c445848fb708a655f2c5bc54d165562d64b98c071a0962ce17e86cf0a9a25cc44d8509180e115422687310e6607dc23c81f9181601345d258ab8c563b5a3f6c9033156241a30fc7ed0c5e2382099c1330c3d62c623a9358b15f0bf4c56d0ed27ad62ae9fe9348a7f717cc9fd85fab1530bdc9ac58a794a61cdac52d6fb0be912b603784acb147296c53653778c224ddac50c7ef03ae1c7ac4fcb2b15ce379c558589d8a4a1342c4dcb5920e22afac4cc1df2d19625e00586e71c9d625648186250be614949a48906ac3700ccb0d579580660024263811b0bf526864d08106ac732c1c5808ae3210e2ab2271c4e32f29432eb65841a99ff0bdc54789c92c72432c67f58938a521494b5b5891806600c4422588f85520d1ac45cc770f26189cc45426d8bf609b4b7d4f5990723d62c46d60301fa17cac45c10b0bed622636b97faa7fb14a49fe587d8bfa57acbae978b0be61ec4c3e4da580aa36942fd84ef0be9621e372889f14fe6216967936f2e15620eb8587dd2146620614c8bc6ae171334967970b291161fe0ee90a2b0fb12a47ca587babd65c34bae8bab2f153e5636b8f94b0f318b4a168c7721460a643d2568bad365a2cb7e5877899629e2c37d86f120d61d6483987385aa3f72c38c4cb196961be16a983f18624ff401b586d82d605d407a586b970e2dec590975d0f8222fc46a521385fa484ac2cd56f30b22c3aa80c4c52a01617eaf8985e9cdb22fc736586989fa17cac1ac4152e575f4400655898dca56229f3c6e510461f449f398352e55059e0b39580b0cf04f41fa586589de17eac31cb1725223f1c580478f917e1e3ac30c5f50afe05c4ac0585f8bea56042bf585d8dca566c3d292450e3d4afe95f8a92b01b132cc065431859a50c42f592eaa54f0bf41e992a6b0b73d1cac457fb91925feac2cc2fd1431615e208946694cf1eec53355478bda551ac2ad36f20015e2ebc58b8eb0a72dec5a296db16a961465908b192ad635a2c27cb471c7a2cfac26c033006a20bc20d8908b097240cc24c86b11c1611e3429845b0525acc4838831307e00dac21c2fd074d610620b8904b07f1a14c1ec17502e260eeafd85fab07350f4a8e978b16565014598583788263ef400651fface647fac1acd170d12151a9f3c023004a4f9a908c6f1099a4842c19cb8118822d32c18cc4715cd60be44f8e73823239cc962582d8f4a22741e54a038042280ac15c6ab166160a63428902a7cf4f9c0135827815600329f3c4c527cd60966038e4510164bdc1588860895b019c25658238c56239447083e5145a13ec2789821adba15fac0fcbb50c6260765f088e4b03715347915819a17e15eac0bd0bf29b1605644c8de6b02709bc9624f23918a3c8c80cc8c520313fe615b8ff884970a94150824ab02302048c64a5d822229749df561d83b65872b94d7291661603e1849079264e41a4341868719914f769ee9266b01b29e4be6580ba80e50b2c04c25d16e9289e42082030019187e00f8a270c3d601e13b81bab00b05040a18342b0072d2c12e8b4cb0032d6c12e8b5c93ef22044fb87a6a99f4114a678914a4831f5492056478bf60524b2357ff862e0f22bf2c8772fca32e22b1c2f511821b3c0e4837920be158c52857fd859a0f12bfdc2f712e95fe65028d6eafef27141ab57f584ce0f0abf9c62b1abe4bac4708cb91d4604f4a6a57f18a9a2c02bf7cf47104e3f122b1ca45197e158c50c57c5800e0222780cdcd1b0b0c6444f49cd85ee070cbf68d85143125764608f0092732c6417b8aea808f11d42fe942d0502011c5508a9f154a34345298a8f146e) (ReplayFast.packedGroup 6 0xe6e36b96c32bd25c34c3d8c8314a2301c335839b15464a2ab98d5272f2e2d6444a911aaa7f57a45ad956f2a9254fab5fc6e52d7d5c5e58c956b15962bf4557847503ea3ae47298736ae2b0c3499c570f826e011c37296e32d7f5c3cac555818dca1c7cb3f81d92cf143ee3728e5e826f011c09b96d72d7e2e5cb108b9317022d34403937921f6568c7dd846b2706571cb2050fb843e2e04367804717265b5c5cb88072b3e2c9cb10831d0eaa5604c628b112b8e2ddc17e90faad7f04dcb5f96d7808e308648387ed120660fc9a88c20ad235b7c541568dac9a571c12e9803255e2dd2ac0cf7d0612227c378800d292602dc9518487189217ec019823f2b025a32b32c29f05420d1a09bc137167504ce2a688a708a616bc71e957d14a21f143e18132826f04dc02396912cca5afe7c08b32accb44ac48193490a4a586c184889f2cca17caaefcb4f08a6577ab48cb33026e011c3aa86cf26f20e3c7c0912b1876240c3fe883b10723f74a889569165656863e084532afa2cb2ab4d511164a2d6cab7953915822c3c45f8eb930b2284aa94c0471671533e65380912d7d4ffe2298f5ca6f3011c3bf4fd9a7fe23527c0c0471672390e12e8b3c82a72ddc5ae85ad0a9a229c3678b9308a611d429e934b1c863a2c32b865b13d2279c5228c4518821bf471e82931fb104de59d80470eaa3e04ae595a326f22c945918b19162e55ac58f8b1d2e661ffc09b88a70b5a244c46a865b15262a5c6868a370b26054c35553799666011c7c095a31d62572c3aa975f30722a4c52386ff037a4de41c283092c220d0402e83cd2a522cac59894cf165954a65ad8b4b14762dd242ccadd161e616442c4f81808e1d54ab48f81162e2c7c22997169f032ccc1c7975f2a523e049bc552996b62d4c59f87c1255d3e06baf88bf165654a4baf95eb16ea114c7c08ce1189555a658a80470b125d7c9bcd511117e56549bc55299662533e30885ad1f022a4c5238a09187e36bc0de805d2c214c2e47595c72bd24c2c5bf8b4516de5474a8f8ff716a94c2e475980130060974bad954914553c765bf8b7d16de54745aa8f1d1d0927fe12e8e3317190ea61bf894c82cf2e2c5b8890f0149011e59a80471a2e2cf459d80471a2e1ddc1d4816724262cccacf877d0eee1d5458a955f1142005c052858923b22cb456684751f3e2ac42db89ff15fe0df45f98b30a3b3020c1c885d123b1484e2e18ea4a3eb37e452849ff88ea1b3c450889905fa343c58386591a225c54bd58a1287531ddc4ff98c50752441e5998b2b27162cb239dc2f70e750ea63bb83a91665426684c8d6691a73ae404d837d2fee286a1d4c04713fe631468b959f220e2c544508b2b0d9e345c3c0875508a62cb42a685af07524dfc469897d29da174c549852f23ea5d521d4c6cf11421e043be875508ea15342d78d0f244a484c1d48acca44b174c7ef5107962a1ddc3be804713fe63142c48755165a1b3c68b959f114211d459598b711e632a45648aa921230bf48484d8f935a25fa654c5af08a62ac43dd8afe91e7174c69048d38d9e22843be875508ea441c46984530a9a343c9098975075228146548ac691a72b3c580929115d25ea4bc28ab28753153422986cf11421d5491289e913ce29146388c451a12363c37e8dbd1c7a5e646b4861b11a623cc1d4521395562aa417b81c912ea450e5218c40a20f16bc2db8ab29f23114c3dd4ce788a6339c179897514862814620930b0ad5339e2298343068201740de8ce69edf06a400649ffacea281c4ff8f531661344645084751a213d4e59593af1659319e56a8b5316862c1c23a854d315d06160c28ad093ff1ddc45080471a2e1df475288ad2b823df42c489ff254617ec2f9813f26de3d1c1fa81e518ce4fa2752d2130b4516261c2858899bf4bf436793971142114c2dc82bd2fda31047488e6b1462294454f8a4711321aacbcc88f91d8e1a9c0aa897693ff3df49ae85a92c9629ec9fd85f52dbe13149b7864b02963dba270d56909c116267be830927aa227c90186f12dbd14fe59b88111b39011e59a853f0b1262ec3bb8eb12b961df43aa8047164e2e5c5c7962117022b7c5bb95f913fe553c5ae96d708ea16cc6828fe52316320c6038ac3135e279c0488aa3002223fc2518ccb07f23d242288ca722862be24ffcb970b8630dca2f88b3012211ac1bb884314b2271462f8b111986557c0524047b176011c59e47b99a0a585c52840478eaa1ddc3be98bb0b1214fc3dc8eb12b9622844ff8ea516462d645b985b30cb2243c7358047014a337c4878b590cb216cc23a8adb11422afc96d8f5308a2290c5468cc1220e185c66a89331542343452985972f32026449f4ea58eaa16243bb877d317614fc3dc8eb113fe2284408955f1b3a2a84a198b2c9d13228458c8d05180e2a8cb984e3390220c24b0b8a51153e364494581ed07f212aa4ffd45f08d62cdc45087b71022210c7528a51088a2a3c93885fd263e2cc23dccb8316fa2c7c5b788a1121e56840528cc30b86547cab08dd912b914fe2c498bb0eee1d5429f8b7b16e22e2c5c28b471712243c3db8453280a249c7c5453f8b122cec3bb98bb2abe56ac5958eb12b961df442687550f722ccc450853f166d1eee00883ff06fa38ca29fc4530f6e20447448fbb1486292c5fa846b08e611bc6228a5b18b62a542d08d911846))) (q (q (ReplayFast.packedGroup 6 0x47fc29e8a951c8a36d442f41fb87120d2c3e0962d0eaa229c0fd8b1d0a7a36d470a8e3c83f7229c3e086cf043e22fc8ff8a93152a291c5299825187e3bec17b81c312fa155c2ac8919131607ec6c94efb9526291c61f81bd152a39145298e6f114e1f043678aef0b6614f46cc8475094a0b6439a800f1df53e06aef80471f022e4c5c08b9716ba1b3c23a8a1f14a2247c5228b7704fe319a7c0d5df008e1d54b168f8116fe2e0c5aa951f24262dbc511891f154234348c7562d8c42319cc2f9177222d577e0238f2b18423cac02387550bae577c5c98b81169a2d740a9869d1b6a04caaefd5df166557ae04d8be8abbf577ca888f2b009a011c3aa95eb165656866da95a0abd736d4b1655df9e56013402387550bae57acaef869d232b44ac8ca8902a15f1f0436788bf165a229c2a68ae7159a0bdc85751958ffa465420c84172d1a2dfc5a28b1f15e22d5445f847505ee229c2a6935917a22df2b46c7fd16565a34b165385914e4e12b46c7fd2b42595e4538b2cac5b1b3c5928b5b2ade2bdc45f88a71c7a0bdc87655eb8fda241c9a693511fb9577e59d8b332ebe2cac59c8b150f8247fc45f8a93165a229c367854d12fa55ee17b8ae6a6f3571c9bc964d2bd6590412e951ca15f42bc6fa557988a61422a9fc5f50be64a8cb255493a59e17cc44f92a30de6524c00654ad91422cf2a37d5df170550ce5c98b8116ba4b440995379ab8e568cb2696411d065a3454a8b7f16de5b145be535f85a20872968cb93100e2e5a909cb7f100e2e0a08dc5fb14f2016408d91af80665bfa8cacb9317022d340998b5c9e57011c59d89ff96721c067218b3287eb4d7c578413789fa1fea026c04d0e025b8c1fa87b907ea1c04b718137009a011ca1681e121461c2a383ca532866527a1fac04d0e025b8c6338a03026e011c90989ff07ea22b4a5696e487eb011c380804d2dc6280c90989ff0eaa04dc3bd8c672b8e572c1fa87072b261a5479597450afe17cc254800d0dce227c19b871f1b3a2cdc3d68a9f12823e52795c04d0e025b8ca168e890ae622ca34ac6e90d293a260f094c7280e1c7a4ffd6e318ee56023dcd861120d1c06023804d026e4de43dc838f1e561c2c7be838f2dae280c38089ff00191ee69bc838f026e013402387552b263a243f8800118ce3264ae38eb12f4a5e5caa091952d861ee4c005195972a2d7c38387b89d130e3c0238e891e5745dcb3380010be611643fd8577280d3a26909838f140627fcabd8701ae8a0c3c03e8701285927fe53d979509151c2e79589068e0f5b0c3ff8b9087eb55247754137809a0e1418481372dc61dec50184ab28de50b401392712e8a15e42e883f506820764901800d09825e02255c70b0e0e5c0a09bc309070a013402381372dae227c1cf87f11b9a000450189ff0dea06d40d78c490956584420c8083017927fe184889f2f2a110462693fb194d0e7e4838903269a20e47ee4137826e1fc40008c670eaa0e7c4ff954098cf18842e68578873f571c1cf89ff8b86330a1cfceb12a4e5e94bcb89ff172a2d7c3ff87b8826f0c241c28f7d0b123de4b33800d2e8a01f4a1681db2c21013659d804d026e011c1cf8c670fda3a248958f2b9206586c9a44e898ef6011c3aa894895032a045a44c67809a04dcb7186e51d126314481883918cd3ad623a854d03ea234a744c1370dca6214ac54e03965a11d42a68ff7316a195c36c859518161cda633c48b14f6562a4a4d75f12922cdcb168a81968655e459f4949aebe57a4ae58b2516b62e345a5956f15ba57aca9c8b75114e1b5cb648a9314123434529897d242a35a462b8735060a5d32026cb3b009a5c3c09b877b008e1d541cf84df967a564cb6184df270656fc23584b7166e38146038aa310b33b8c58a44dfab26571cb6184b72b96137c8ca87b12d86216495a8b072e8e544a42ccb0122ea3aea26fc4b716462b6c5a4978b16e62c346ae85b920b20ffc17e8bad03ea0f5c5508aa3154a26fc5298e45146e0d647e3873710ce378c358816106fa11cc16d8976896f2e3456e8b0f2b325ce21cfc1370ef60e14b7a439b95021cc2026cb3b2a4e5c3cae581370ef65b8c02387550bae01341cd97352a4e2c54b61839f121a1a74be484b716b2527c6ec8948896f3cac59b439f964a2e3436b88588737549cae5964d2b8e57a4a9f96c32e621b5c3d88e8918ce3cac95a8b3e809b2cf4ae595270736380cb618385009a243434e84df16322cfc5688b590dae25245508a9f15460e7c52989411c8a154c2a8884322f23e543d9891d08e627d425b494991ea23dc8d592d10806252226fc90d070a11d426f8b23162e55ac36b85af26b2533c1fc8eb489bf11d4486965701223cac5a485af09bd3cae48686d7175629446038a8f12822a8c79591af0f19137e4868b490a9a006c2ca8a13142e34346388a8f13da2a8426f91831e325ed447b5657acae2cda026c90d2d860c243d687c90f621f1cb818b2315b62d245ac81d92b8611d42d7801b240602442ca8a17143634346038aa122f2341447b88970db201347a44e03ad860c241c28b5b171a2d2cab795390b5e380c52b89ad0b2a02449129339a672480a1cdd5272b965934ae395e92a7e5cc4b2b80910dae5b0cae5839b1d11595e6248ca703da0fe4b2b81be87371ec4b6195e9073638c47ec8a930a7a34345298ef316a5) (ReplayFast.packedGroup 6 0x229caf48de92a522c745068b52aa5354a45968a0d85ee15345068abf119262d2a94cb19159654a45574de9abd22b3c59f9175156611d46f44a9d95e62b1c5758aef153a229ca94c4750a7a37a6008839a976701340079583176618946d488e105525f941f79895027a5b125d9c04d001e240c48382d50ffa23343aa85d72c3a1df46108bb30e16106c0b896c50bfa2cd4a888de9166657a459595292dcb5b945964de996ea2d6c5a58b7f08a638f46f48c4aadcb1534745c4750a7a3a2a5d9c04d1dae013448384190efa240c31796e5269258b42928bb2adcb0b545e856d795e62ba4578938115d55876b0e877ead8b240c47087930bed5aee59b8ae7166a2c54b46c2f711922ccc5968acd114e176ab37caf10f5e2bd2b16cdf72b715876ac1804d001e240c48382d5066a345c6068017309618bc3188c4d08364dc40b581712b720234aef88ad2cdd577e45980ed0ba956e6004989d0bf5560e007804d120e240c6c993dd269214942f9862f2a2a28b4ac197270e15560e026800f1b264f744818907269214942f9951528c21c2c1c29322aa2b18bc5f18a2d054e238a007c04d001e54543128da911c2327caa5c13d0be95456026800f0ef61ddcb7187071d4a22b48718cff1dae2f8c46f82a524e61c7c44e86e7001a501cb5195932b81501e05b92028e0f1ddcb51877b2a4e5704af487770ef65b8c3aa8bb722da2cf459a96c32baa549cb5197310dae1c1c550902d1dc65ca28b6c7d92b0133fe871861f14592edeb718cfe801f01340078bb70c4a36a447097e5055235941f787f51a3b04f40a185f70d8e132c2a44bb79a3a003c0268bb7280e1df4a9f8ea50bfa2f8c2d588ad0b9645b459c5407976e34740078ea50b962ccc9bf8b2b24262cc29f7cafb15c21a9c5625213959a2b9c3538ab0976f34740078755176e1df459a937f26e657a49f78b1f17062d145b78b55161223141ff891124254fbeac9909916794dce5928b95170e2d2c5bf88c50d9e501a5dbcbb71669347602693ef26e60e24a8a800f009a347487a8ea50b563b5c2fe8be322db2ccc42696a3167a2cd45958b31002a201c367845325621eb4471824b03da3ba45288c710ade2b9c720c06d156134765999373071254540078b352bd2549c3aa86cf21322ca457d8b5f21a22d3c5bc82f708ea114c29e8e411d1653b48b689e70bfa57540488c45259e560c53f8d1caa5304cc5a95515a6e61df459c540796ea16e45ca8b5b2a9254e48d25373966a2edc00798c521ff2ccc5958b152af62cc45668ae70d4e42f2795c9590acd3af636780a51e562c5c5659373163a2abc22986a711323a425dbc04d0efe2edc6d486252fca23825dbc04d2a4e003c3aa8ed7166617f4af486cf1d7a2cac5db8efb95f62b848688fe6976f1b3c2298b2d1b7a28ac23a8a0511da2eda75ed623014a2c6458b93ad1639003e026875522de3beca038ebd071e5454af48f8116422d1c5c58b7b16e22c2c5ab88c52a9624441ff84530a7a153466a8aa1154a28247378d0d146e15ac253971d21be1abc02e800f21fd3e0610f8d93063a4f747c054079df601346c98755164a2e1c5bf8ebd0d9e5454a03516f8c4a36a44708a2d09e261a27c0d7a52d46564c59e880722de2c647c08b1ca2df201c36795e9118a3b8c5508a53309e1ccc7378a4708a631048b786fd0526065c17e898112f954561c7804d2a7e3a94317863117c6172c516961ca80f364c58782fd172a2314ac9956f16b662d49ee96c2a7df189476b52138a9a34428b8c4c50be542664038b2d16623e0648f8e3c9df73af4184804d113e4f7476b8dcd0c5e18c45f181db2a293af60268d930efd1cee15394070e760d02701cb3d16662cb457f8acd20563e7c32c81f527dd364ea6d8be3289d33fe3bd83850956397a4a4d5b92d751cee0298088809b013459a41fb87f24b62026cb3b009a07ecb71873b18ce011c7c08cff2b965d7c4a44a4f95ee2bbcb438a4f15e933fe02381fb1f0233fc02696e30e76319c3bd8ae72a32241c58a8acd30c217f4a1690a3037a3af46714cff967607ecb71873b18ce011c7c0975f009a3becae58949962a2b9c610894907f2241a4a4ccff0e851cee02381fb1f0230843bd804d0eaa252489583f912061ff439d95111b262c9c56f8b5d15f22c4423a837903ea45c439b4d93808e07ec7c08c21009a1dec4a4873b0e163084a88912b12060b543fe877b2dc61d5441c8d93006e5c5c0b585d3281d364e3bd912b120620e457386e526fe0b541fc841b311605ac38f940f14ea174c3d484c50a922cac6c98ad11592034c5544d9387a62cb484c8ab08e77489459d89030ffa1cec1cf95cb15ce2cb44538b150eaa2cac17b8e03030a2b446c98ada9c070f4c17b8b2d0eaa153484c847526b22afa4a4cb3b008e3e044a4804d26fe2ce45739519162a22fc61095e916622cac3088e211526343452987552a22240c3fe8e0315fd252659d804703f61dec7c08c210eaa2524c4381fa9f0301340fd877b008e2c54adf8b3d11425782795cae5240a2bea77dc6e5310659ea6c9c6d731691cee57b8b2516b62d2c56e873b158107ee02381fb18423caa0fdcb3b166654a4aef8f81008e01340fd9511165a58b4a8c8b150f821d548ff8a9314a636d471e41fbaa521f04aef8f812c5a011c3bf804d0eaa5d7c0fd8b1916a6)) (q (ReplayFast.packedGroup 6 0x1844baa8a8d18d22a4c504854d242a111438c87d10a7e2e44c448afa9fe71b943e887190e3658640ee81d327d1045600781151a4f22bc80485d4822b045458a4a63a66622ba08acb2b2ad2045459880c52ebe57a45968611117e544459c8aff08ea3fdc29e875d05fa195c32d8a6314662a4c35888d50c2e460c0c187c71fe5298e2a68a091a1a294c4be8daf0b2a1b6436d803b1816246439b880b17490456598800f022a1754636956916562ce45968ab115fe2b342a6853d0eba298a08acb15165601340078115018a5e04baf8ceb0dca57a45988b2d117e1844ba98a9314122a5c51b8a95242a111438c8c7702422ce472684750a7a1d7432b865b0d62349c405897699d75d7cb39941319d55e0668b8903106220bc4839763883605c4876411596560134ab48114ae9b0764619574783be1a7c61987dd2e155cd638c9731ac325ca6b849727a48a1ea2b8bc39311615c3e2d696fea5fb4bf42fa57039ef65bfe3088b2d15fe2cf42a692d51a495bd65589517165a153459b8aff167a1b5c32c8dcaac3b2a34ae68c6905fa14fc58955cd95262a34634853f21a22e4436b897ca1ab06f486a55a1ac36242a54cc0333122242c0b896630bea17ec9b784ef0fee13443738718939f1b5c59b4115ace622fc4e783f912162a6408a8ab12b42483cbb655a1aebe33ac5498a9514122984573987d1ade2cb208ac00f3122042c08a86e5310a31dc006889f035a1c6a54cc3f9121617d42fd84ef0c9614940a290ed0dca20ec44f803702f6015c05f49cfaebe273c9bf9673117e0e9c07c95a0939f22fc4e78a992a125d4aad0c8bf0bea17f4ba98a9314122b9c5968d6f156155a64838903105e3134483804d120620bc4188d17083605c48769195920e003c4588903105e345c0b896630bea17ec27784d10dce227c198871ca1db17d42fd84ef09a256e4c4b404d809a2cea848c5af0a9a229c8764ca98b8e168c9b3938293ff114cbc4404d93fe631402649ff93fe2cca064c9bf05fa3b944be83a5144a03240fc93a893ff2c5459a90910eb232a44ff800f215e013434e85d7232942be1c288b0a1232cac654804d001e42442e990aea123544436788bf2ad209743ab95a1212142be45b8393072242bc59c54ad9c820c9a939cb570b5e2d5c5798ad924e62af2654c04d001e32a4a04c5c7115d32a69d68b2b19520e141c4838b28122c7c58c956b15ca2b2c55785b12461502659993ad19520e141c58b2b06ee50245734ca9962a2cd45998ca91f6f003c4574ca9aa2201349d68b2b001e2cb42d588bf0ba61b3c7db9091295a4dfc17e838f15921d646544fb79a2e240c3fe94ad0eb23edaa56c54d21db1b3c87652738a9a48c61bf9230a12343445af8ac5162611d484850eda1da49caa04c2f72ce62cb455893db88a625329d6c00f11614e5e1bd8ab0809b013459d415397122e4c3ab85cb02a501365998b31166a013458a52fd8bf64dbc277940927b6192a026c6cf1656013445f92cd1671362eb2b8b34809b2cec02689072d66240c418800f272e22c41bb83f90ffa345c6c58385071e106c0a78b31166a544475895cb25fa2c545998b2b166e2cb457f8acd0c221edc3ad88db07aa62ca97ed51115262a344df8a53165a618c2a689752b2a2bf45658de50eb62c7a6c5cb31009a241cb59890310624e5c3fe8d172b964bf46c55397b07a00da97eceb125fa3f74a884d8bab962cac3088d8aa5fb31349bf841b25fa05c425485fa9b172c545998b372ce6362a97eca93152a25f45308de90a9a2d546118b589bd32d146118b48809b01343224bb396ee2dbc5b8980916f1154e96688951cf91386c018b44809b2cd459894ad16760134aaf84e1165618442a944e19ef60ddc1c2838f07222cac58a8b3d02cf3e7c3088b3315fe2ac456686cf0b764bf43ad81f5272e3f1c4de89c3137e2a3c51b8aa10c2e1382026cb311676059c026800f165622d430885cb1bd1059e59a8b3b009a549caaf8b2b0c22059a026cb35009a4eb45d955838c2254a6a0f8b36a75b003c45a85cb275a54fa9d9cb3d0a7f557c29f53ad861217d444f90a3298e0d0c9ea81db30cd4bc63088b2aa4e71534367897317ea114c3ac8e3d29da1bf43fe93b2a147014409d80889f3b1d6c9614f919a622cca6f4cb331bd22b9a601c2f31132300c1a1415d8d9e0c742eb8759283e4abc0ae8b370f5a3e747be948915420034523830f25e231020b3cb1516661b3c59e959f15ce0bdc0b38b3a8aa7175c58a8b2b06ee557c052838916661b3c2a94de9aabe2cac59d8f7b2ea62a4c50489a1956201b48624167aea62a4cae6897c809b003c59a94ad0bfa22c46f488af0b56172c2eb8b15166201341bb8167071e2ccc3678b2b0aa72cf4aaf959f16763e7c9bf97552ce62a4c54689b312fa31a44e3855325163cdc47b83a5074e2b9cc18881d003a42a44d0416796562cf4599875915fe2b347c88ab0809b557c1c283891666059c0264f538d9e406a75ecf53166537a65988b3517672cac59d8b3d165a4ebc5994a9d96262c0c9d68b08941b13f427a888482cf1d6475e404d9642059c5c4400f809a3b640268ed70c4a2ecc3bb800f184257a402690e3079a33fc3bd96e3120e240c3fe87550bfa2f8c46f82a5214649cc38f93490e161b3444e852506964fec901837707162ce454e8b35165a) (q (ReplayFast.packedGroup 6 0x1c6abdacb31165a1964c0d57ab8d9e2cd2ba0c6e50fb25d0438d57a596f62d1cbcbcb71170e5afc5c25785a4be397abc0c5d511695dc64e78b34aec709b459e5025aa2e55bc5ad8ac12a924092b8ed71d16155d1e3d78b36ae4f13c43fa5703948e5bd65999275166d5b9658a95b1014942663ab90989a772d5c69d909916a94dce59282f726e53a2e5a78e8b17295b1659896bf166d3cbe2e588b4896f09b49d6804d001e552c25b90af201222c41c48ed70c5e18c45f18f2f2b835a8cae095ebab5a2cf2aa5c62522de36a447082a92a960fba25bc04d1dae0134007862f0c622f8c25b8f2fa1c6327c15289e50e421b9c6a744b7a75a09b400784b71a3e564cb5197172b813a2e5c18b5f17162de48688e8a896f013431785fd275a09b400795eb1b6228b447187ad1d625a8c59588af0b5634cc59984b7167a5b0c7978ee325622c72797ca9f08a63cba25bcb95170e5b0c25b4e038eae380aaf5c5fd2bd558765bf8af715821a9c56e53efa7de2e0aaf5ceb104da57549d696a316722cccaf58b3d2d86587458b8b1d16465afe3d792b0ac3b4eb4b61826d16725a8caea8ee315422a7c5298941166a287c235964b0bf612a49498b36abd75a8c9bf95932a2e2c54595950d165a153450c8975153e2814ace8569158a01b457d4e698c4a39a29d6c04d275a18946d488e12a9632e28c0d0e30fc6460447086e717c60a941508ca32a0e22129d6c04d001e3b5c734c62f0c622f8c65c88e3054230864428f550a8d0e7e2ea88ae84db09b41cf804d04da003c80488af1cd23084c4a85d484db013400788af1cd230842d58903120e0b549d6841b02e25b142fe862f0c622f8c3129451176a09b43cd89e51672573659593b3966a2cccb728b30a75b1c2c734c9072d66313473452e1aff626ba734c04d1b26240c48382d5083605c473451818c3e1f8c4f250ed96fa375c56d4f079e0e2cfa734d6b31a2e3b5c2fd90ed0c5e18c4b1684d11972002c22093e511c51fb659e95932d862c547718aa1137e317c57f40c9a4be227a026c0c9318a013226fcc090e6d01369d687ed071e0e140648e692ebe308402684df17124a14bb844df8fda03247348c21009a4eb41c7838509be2cd2026d3ad070a0324970804c9cd3003c02687ed275a0e1406496ff308a2c541c88b35167a557c86b47ed96761fb4064804d001e22bc2d585d71aee1b94c42889f186639a49d947ed81920134ae687ed073e4602ae6c00f009a14fc06485d7115e16acc229569967635deaaf8d7716554ece0d6800ca6b32cc42dd8ab0a5c36214a9f8d4f2d7d137e26f92858ec21d7456e50d7802a357459b8f9f11421b5c408928b15422bfc5668a530ec23792734c05900ae328424385a89aef2cd45988b3d1142572c3089755152a2a3454b8a6118d228dc497915b166e197c36b881115ce2c546348e692ff610042a88ba513e6435c1308d76a303003c3729885113e30cc0d6831b00b2015c650848718c93fce0ec928499d713e438c40c981922cea29fcff325f904562e992148193003c06490af162a003c0268115019233ac8c095bf2a4e2cd459c8b2b165a2bfc59e902b0a9a0bf45d68aa1153e294c8f98b370a7e2b343af81f5019d4606675800f1a2a2c5475ad0af002a357459e95271f3e3a2659a8b2b165a2bfc5588eb5159935760ef838f250a095412882e7043934562e98391116d33ae007912b120642bc16a8e89232a106a064cb151a2a549c00780c919d656fc5738b3d252a00aa4cdc5d325c103266758d152b7e2c54a938f7b0bae59cc59a8b3916562cb457f8ae7167a40ac2a68f9f1dc635745508a9f0c36186454789c923024a3c499896b1336032268acceb022a0134007912b120622c416a8e8908320e2468a8b35162a2ce45958b2d15ce00dc45f854d08ea0bdc41c8b37114e4d6209cc6c7027217da744c00f2256240c16a870b08361b94c4587190e365864b934ceb822a01340078ceb1d124a5c97e8b2d166a549c7bd8b1516562b9c59e8b37159a15343b082f70dae2044c5a52fd8dca1f4438c871b2c3244ca744c00f19d6549c7448b2ca42b0e4c45b4e89a6fe22c445783770ba62c545958ab115fe2b9cb3995ea99d744ac68b89032d6620c46269762822b045459d453f8dca5d1a08acb352bd20454aaf853f19d62c5c58e973316322ca459286591fed33ae598800f009a0454a938ceb215e2cacaaf95e92c3914fe67581152a4e57a4026800f2dfe3a2458e8b191652196429f8c5330a13a26007804d19d65bfc08a95272dea0e1418488b50baa2cac5988b2d0c22557ca938f7b2bd2003c9d986e70dd24bf474488d92ad20032744c6111ef62a4cae68a09180648546d7951b027a111402e8e89004d4ece2a686112abe549c7bd95e925aa4ecab7ad6ff2bd22cacb7a8b53160e153417e9780adff1b943e887190e3658640f081d927d15bd6aaf961d9ef65bfc308955f1ef6227437286e70dd25874b7a88d9001a0e44ab4c3cd00ea0d0a675c1152abe549c0079785014a4a5408a95692abe5e14af4804d001e2cac6758b310dca5c0aab4c1152f0a01340079568af0b557caf48b1d2e662c6459497550cb22a4c6869850aad3549caf48b2b2ad22cc2bc0cb790a7e2dcc8f98a9eaad3557c3089755151a31a4ab486cd0dca14fc5c890d12ff62beaab4cb2d2abe) (ReplayFast.packedGroup 6 0x3f5e44a888f172e38ec5c94d3b962a2cb4a18831d11125aecb5180a5111e225436b86cf1fae57a469d877b2fca446c5c84d3bad462e0c69d8b7e9faf2cac32696a31fad5aeea1886d70d9e2224b5d918116655aee18e955f014a1df475e968d8a7e2cda75ecb8117063af45b754318d161a24a1886d70d9e1b3401b8b3716661f6441d959b120950c6a188b2b0c9a2c54596975f1faf2cec59888951112223c18e85ad0c225d4c8a98a93141234347eb8590a8631a2c3448037106252cc16392e10eee29564418a5510f94b863678b32a48f5fb4a594d879b0e2cd26fbc5f91bee491a8d2cd6f158943965628a111625361eb2b8b15234a01343268b2b2d1a5a8c344868b21ca2ce459696a305ee153497097f72bd24a1401b8acd08ea50bc72a8e9f142e1ff460389051b0e105c57f52e1b0062cc2872cb2d009a19348d28b2b2d1a5d7cb518b390d161a2417b854d21ca438c1e692e0a1cb153418e8b31156200dc8728aff269a50c4b5d568da34a2cacb468b3d1672201cbda568d809a469459597730c9a5a34c078b2cad7f1ffcb5f580f8a9a2cec5988b390b5a600cbfb928508ea3fdc72a85fd0ffe2384c04c7d9166d600e9a58b32ad1b0134bb9868b0d124694595864d16765a3487183cd165a0bdc2a692e196622ac401b90e515fe50c49a68acd166e4b846b3568d965a15345988ab1167200dc8728aff28624d34b468b36a1cb36e48728f32afef0e4c77c5431871243aa8d2cb15009a193417b8b2b28622cb4af48b3d08ea23148d257ef8dca5fb63e8959aa12342445845431809a5dcca189181167550c60268b2d0c9a5dcc17b8b2b0d121a2caf497ed0a9a00dc41894b308ea50c474f88c9166d5fb65ae803717021534418847508a61d64a1789051d3e284c16382cd2b9629146f589f6a3031ddc8c057178efa5c5abe9c00900160c6abccc313113d5dce58a88bf05ee1934bb1cb2b165a5c962a696f79432284ca1756f38efa21f2b6ac55708ee3a7ab58d29314c225ca392c8690e4a2192037c06f0c2615a291ac75b246924d640c8934ac875754b2154ed914e53b293ed18324f95676475959c9b3b59dc6ce50538b5a414aabec7592af9501eb6a85a0823f001c08f53918eb24e427fdc8c31ff5343e4538d0e8e13001ca0344ab8e1212aaa50c4172941528e0bc94a29c972304725453b922214ea71ec7591c7956de45095b6ab131204ac4557f8ebe55faa6bc6f12d61179e2a785e692df27344b753cf862a4f3a8b7c34b22dd354ea6b8d529f7f20ccc1486eb245a3344481868f1f7d5b6ea6d8e51289d5b6641989030cea1bac33f890502f23efe6648753006e0b343d5959b09e24f42658c75b1f7d124645484908a2b14546584e35915638d26b0c8c31ac104ce3b181329f4f34cc7d3513f922644fa49ac90f1269590ea939642a9db16bca7652fb921e4bea356c8a50d595b26b6c8578a7cb2f7c9f25653ab2e5dca93ec8bf24f93eb62d98facabe7229cc5a45639152158a52eca5d004d4ed608c93b4abdb3474af6559daa4e56726cec8eb1b39414e2a69052a8a71bbca29535b8dae4d6a069c8ab01a538ee4518e3a949f1c8c52748d39156234a688c5b31a21576647597d2aafb229cabe549faa22527aae9c0212fcd5106a9595d89f573eacb64411fa882047aab1c6f72ac5265e1bf8996a5f3243c97c4ffb91463fea00dc8a30035069e2e681a69fef16e47fb4d0f88f2343a735c8a11cd53aee4628eba896f16b425b5407862a501a255c6e30955033e45380ce9a930c2c6a454a1907e5282abac6ef2ae9528e01894a2a8fb0524a3e4e4b9142392a83fc91120fd508e01294228a7716b429d521d8ec24872370c30b0dc109b6451826c875b22ec1d655c38dca61e271ec8a71c7937964548de4ab6f1d6cbcc53d3804a4f4aacfc5772ded562637695f2aaff22a4ae954598abe570a918c5bd2461237e46f9458a987002ca6154df8dae537a682c8a71a09179e45e85e6a7af22a49eb53f980164fe299ac90f2669471e17b91c6a56b244c95a50499aa641222e7c5cf3021547e1c1980ea8a30084bf7495d91422572a17c5af2db550ae41d98368b831704b7953adaca62fe29b9d451259d4a3645f957e92df0aa44b7526f8a9e52d26d6c6ef1b593ed63748fb4a49716cca15516f914a50ba62fc8a518bd40f6109903ca19f19c465450998dd26282840c62b0af13c8e29395b69dbf15dc9464ea5876e5c926c1c8eb2b3d34764758ede944f10e492549cd855249ba4c0c7d9210112de0378613219d09b632c895c82371f44ac4404d809a12dc9ee8b15166a26049d6804d096e003c68e826d2d463c8cbb18b392fca2ccc45080a516560e2459886cf100e3a942d592b10f5a046c4e683f9144d27363e18ae682371bc496784cd2912227c318811a8f87201c36792b10f861f143ab88a1118a23dc5508a9f148e27346204981a75a013425b800f1a3a09b4b518f231d4a5d8c59c97e5166616acac9953f014a17f45f1821f05022cd49bf88c5100e1b3c3ab8ee31542291c5048a5312fa3ba4595845318821bf40cb87c31b06260268ec62522de36a44708d651a3a2ed2791d3ad009a12dc1369763001e5f949ee96a32a4e4dcc59a8d3b9a7657a44039099168a547c578854d1c762c7c4478f22a6e74dcc57b57e58dca1f6438c9731ae62))))) (q (q (q (ReplayFast.packedGroup 6 0x59a42d688a7072611d4a178ef30e6e195c0f68c0b26562bfab34c8a708ee59a27c3c4751f0d3d663d687b116e61b948f18f5930116096054925e94c71ddc531581b8d1610544835811a1c6603e30f8bdead03184c0c086aaa2370c446d944ad895a2cca70ac7ff0a7a2eac3ae8e14895b12b40df93af303e1eb488d8b2b166a2cb459c8b370ffe4e129d7c8e12d02238a256cae7223612b49d78b3a895b12b459d5809806e1054c0144ad895a2ccaa15cbb11822600c01b91e3a8560c6408c91e2b007045ca918e80895b446c59581bf166a5d7c59c87c1095a2a4ca858b311176184446e83cd166e2ec46088eff1d0200dc13a92c528553a06018868b2fda60d2256c7c10d9e291c5048c3f1d022cb459885ad0c2212b46d757ed899a177aa15c83b04ea50ac37896e7899a1eaa5d8c689241e132c41c8bb10bf64dbc09b83bf0f4d4ebe5d98b3d2dce2ccc59a93af30015f869b78136a23706fc88d97b5a4d218bc3188bdf1972238a88dcb3b165a446c59e8b2b16662cc49d78b348e0f1c1c519572586322744427935500b54d4e188836f26a60dd2b87c36f06ea0e2410b56f791f223d41fc87fd1f795bc62568324addb132cbf0985aab4f54ac5a78b7921a22e5c5898f9b0c220bd49ba53a98062045c2fa85fb09de3d849b7864b079205249da92d309a2002c13d52d3899a09dc006511b837e3f5676896b32bc63b44ad389069d6b60045aa4df7ade22c42270c4e1169d1cb658a8ae71bee33fc59a804d0cea549c32692d322361b5c75a95bf2e922a84686872d1faa50bc87d8b589fab43ecab6472da2363ad402692d30cea549c5958b2d0cea56fc59d950d0c9a5d2454f89c9151e2a8468689bf112e3f5436d86d915fe2ce4396809d122a247493e86190c3624da396c8950b321cb49d4511ba5a6013433a95270c9a3ad4adf974915423434529911b2dd750bc5965643ac32350288dcb3f22362d2a8a1c77b0d3d3ad602686750eee345475a4df7966a2b9c8a1862511ca28b460b9267009a19dc6fb5143965a4b848a15481917e23145cb5143a2865bb49695391add62cca969c04d0cea2cf28a1cb2b009a19d4a93864d25a60e148579225252e1d542c49323037a2ccc59d97bd2c86450a4ffd39113fd4b4e59e92d316764e4459952d38a9a2bfc7fec8c505fa3ff2923c61118e22a3c969933aa26f077c7f98e0384aa0944162821c94c71b9489b4a0794a24f5a0dfcb35162a06fc2b28a0715ce298c9ee8cff1d61298e026864d165a5d7c5958b3116762ce43088ff6940f1b3c366804d140e3dfc6b18ae71b262cac5998777165a298c1c2830925ea3fcca0c821694c71b3c59987772abe1b344478b312e1e2cea503c04d0d121a2c36b92e10d9a2cdc9238036837f2cd40df8b1485db1a2434597b4837f159459582ed165a281c0df804d1efe358c5738ca7166202442a696a32a4e19342d685931a1a2a84ba48b3c8e0f343486f42ed96620bb42b2804d1656281c0df8ae714c65a8ca93864d1c061c1cba095d516722cf45348aa114a63e0659b8e23959a55fc57f4e0385da15940268b2b140e06fcb51864d1666380c71142ed8aca2cac50381bf15ce298c7c0838f009a3dfc38381df1fe60874126924905da0d04151889d0d3d3e062b2804d1656281c0df8ae714c65a8c3268e230eba3e02711d527172a23145349859153d298e0df9527009a1934b9241bf940e01340df864d165a23342eb8a6315de2dd49ee8cff183a04cc5b74a6395ce33fcc018b38837f01343458689140e19345318e2316ba2ddc57c80371726229c2a685ad082e520497a8ca715be07b4048875f0b26285c60381bf299e2e3a711c04d0c9a281c5318b2d2ebe013434586890c9a229c5738e231661533e87d85889c470e142a688bf0c2216b401b8417194e02442c98a13180731c45478a191c46300a531cb3b2a2257a45318b2c9d7b38246f14a63917e5d7c2a696f305fa2c1c58797db1fed281e0268a0714c63dfc6b1952715ce5bdc59d8ca725ea0e14a9388bf165a1534af48475299e1d543ac88b51d7a17547f980df042e077cb3e56f78c9a2cec596854d117e557c59e8fcb2dee2a82b92d50d2abe5c945ae8b77172e15344628d10ae4b22fc59695952e495d8e17e8d8f1421281e5038a639b262b9a503c04d0d161a243268ae72f6a5d8c5038a62af6b00dcbb9c41729655d8ebb18b3b27222cb2bb1cb3b166257a430895291046241420d82c7059a27dc3d692aeaa1322fca8488d4adef56544be50d385a6241269dd4810b1115960268d3b21a6159458a568d8c4a1f6447054318d9e22544478b8116aa2dfc48685af1c7515962b2862511c22cd436b980925c1159659a864d0cea549c5958897112a1b344478673063a1b3c36b94312b7e2cf4ba4802b16662a843bd8d0d0aca50bc5ae4565aa4e5d2454f8a8f154226cc18e83d31c4247fc3d687190e3658640de8d4106562e345ac85651c7550c659987772d19434e8698b34a42b1df490a50d3a1a62c5288dc8072d75434e0268d3b0cea19cc326911b0c4a238447282a9063a35941f7814328622cac2a486cb0b562cb486982f72a4e1534b79c4751d3d5aee3ae8d04a863189447082f72a4e1f4caea9762a237013469d86750c9a2cac596854d05ee549c59d88bf2ded361e17396f29a7701346c38d3b1669) (ReplayFast.packedGroup 6 0xc1a986d52726165e3459d530baa5615347588b6f17062e04c5f861130a2288a966cb371c622a4c5298e22a56706d444f4d3b9a762caa920c411040543965c392cd171139fe73f8b7e9a772cc40df811b00ea1f9469d95a316665d9c59a975f0b5a54a4a9750ad8602247273fcb7b16de2e0495a8b7c9a770c2c1f288e311ca3b6c5f19515053a4b14bac4a81867e0f220a9d6c311f901d60df811b02a6029c7ea8074814f0c2c3798277238253f44128037022e0f24920928680eb046c0df830b25662a0411d8f7f02a606fc08d830b0fca364c95980a70b122a0403a943b047604642118037275a213c1e2851d139a559203ac23b0c9a0464185807513a205e488c9517079a399c02e92b70bfa439211dc1191ce63d642fd40a78236054c0df830b2fbe2a0408c80a71efe09d42fd84c5277d029e0df811b06161f940a98d932566557c11d8a8102320e3c3be88b50b56549c69d8423275a5f441e285fd0c9a0f3459590ad1c06531c73f805d014d42b6366833f00b602442a690ad14264c2c60188b9171628ac5c1530b971228ac5c051fdaabe5b1c47a4d3b837e046c1858153150204641c7877d116a01d42ea423b8de206fc006823b081a34ea11dd1fd28760e3c378830b006e4eb4265823b2aae531c4e696df0f4e0ec4653423ba3fa00dc08c84cb0bf61474a1d877d071e1bc4185930b258a0d0c3cb96df10fe08ec624530ba3fa00dc08c84cb0bf614749d6943b0efa2734b57887f076208ec97a51fd881e02cc6534d0b8a9a342a872cb2b014f557c2a68daf140a28246848a931676439445c88d880eb01d4053805aa383209c13a94fc82a7054c08d81bf0fca4f74a1541538fca06fc08d830b2a4e5a8c95986cd0de21bcc52e8bb3001a138408c85ad02a61624a308b3b1d1618448e091fd1ce638447bf89d1084547f608c830b250e0cec262805b1f4a17ea8e0c54d298e4a2402e84c51b5e17ec502864d18d23424b6690e49d174c3c0f282a52589054e2708bb3071e22cc2ea81530c223a2c98588b9268e2dea52ec3e514ba4006c09800c94bb2f8c98687df14b913862708b4682a7054c5c04f59898a4a1a60dc7fb026e306a73fc07501c6016a639c4cd1c2659fcb8496a526b92a067bc800c8fcb06fc3f28fd50fca06fc08d8cff18e6470495986e70dd247f4af48a8124be59f492f86e90616531c1a0805d00ea0f341f08e7f20021934add965b2a763d645ba553b8a9a18446d78a051416342472291f12a7547f68fe8b2aacfb0e44b3e802526de4adc5fc852309a147f695986e9238206fc08d87e518e633fcbaf925f166216b40f09511037e0c2c08c90011a9219341e6833f00b602448568a13142e34345478c0714665a14c3d86a923fa4162959c1bf2ef6046a89dc023256539febaf8b31227654bc3088e7f11b954be5c98e15171d4ace01087f6a38306fc08d87e518e60c2c1c284112656329c95986e70dd2497cb6f811927a647041e552b39cee06fa540cb4716962a045a6513b970a2e2445d8a3a98e733fcc1e47e5837e046c67f830b309631cc3bb92b3227654bc3f286e924be0464b3e884f0fce07849b783e127825b2c9d6567d8616400408c8fa51a920cec02d47e5861659f43f2800b03b230d4011968f07c604449df8e1104e2108c01984d12b211f96b3e87e52c9959f601081e118695936943802702223522a97d13b18e61ddcbc047e58fca59f289dcb2b18e606fc08d913b0fca1ddc1c88ff330964acc67f952b3012549c2a6971b17162de45cb952f17222c4c30886d718062944b26872103be2b84c12c47527ad5c6e63981bf023644ec3f2877707223fccc2592b3061659f436688b50b565c6c5989825166961466018a9eb04b196459b8acd10221d8481b571b8eee077c6ae80e9071959f638c964d89da6142959c777037e0e1445a85d50eee0e147f98e770dce0c2c95981df304a480a959c777070a3fccb3e902580ea0032639d84b3012046c67f92b3167a2cac598854d18e6545ca938659205a2a8454f8d0d14a62a3c81290eb071e2cd4b268a112e3655fc554564d9622596ca004c73aa56549c1c895e92a8259346398b4715022d2a639cb310a9a5b0c5118c730c222a7c5c38b8d0dae300a959cbb7215d31ce51186590c222a7c9598c72b0a3116c27c95e6b097046c0df954d8616340a89dc391227512ee37287db098a5c246a08e132d4a12ec2fd81192a994b4e3bd838f283144ee185928725120d0c0f0807f004d40a638f80010e35046e08d8b2c94832f8c13796c12d52195e2f783c6895b1d7489d411b966a2cc40df84ad0cae60445958b3b15ce046c7ea983d16721ffc59b411b8b5a1ff4453854d0dee2cf4c048659103a22e4408902b20522cdc37287d10236298c88a87a30f4a491c01b84451426053c969933b0b2200e4502872914820be44ba4657965612b40df865715262a845989811167618445118b3d307a2cdc7ea8b392ebe38c2c1fc0370d16241ac1ed835306f3044344934eb06b478c9079803006d60c6427827ab013557c8c096a2acd34b1400650759cd249a2605c31106d9195e59584ad037e28246868a530cae302c779c7611599302e3aa88af2fee175232bcb310a9a195c59e865927e1195eb348b310b5a2b9c4539811167618446b790ef1562302c5668475285e1cdc32b90749817)) (q (ReplayFast.packedGroup 6 0xdc9bc8207084216744595477913e1c249ea81af28ed0d9e1b3807502a6013434386832b821674a979455a8aa3122ae0c367176f054ca978385176e1dfc45a4bb7870a2edc45a552f967a501eb5196e4a68b547c058838b0e1255ca1b3c38906ce01d40a9804d0d0e1a0ca0385cb0b3a00549a2877b2a5d320664094559992329a9a2c037040e4d141b9540787120d9c7b1952e8f132c749028b7086cf054c03a878906ce16243bf95c107163cba9f7cb29169e2de457d82f727dd0d9e03a8153009a1a1c341838906ce1674a2a842186e20dcc44e8313062a108416682d52dce00321b3c38900ea054c3c4804d0c9a22d4b518b33167a2ce458a8b35118a22843aa88070d9e23d45508a4714a609fc398846b14f616945e28367280d1e26026868321f61b943ec97e5113e3504b7183130bd61c7c5f282a52065054e3c481532cf94a169428b870ed22b62b49c07530aa54fab3ecb3116562cd459c8b3b2cdf4ad459b5629990a2cdaab2c6e700193c0e218925f0176227c01881751e05555e1c48ef8a6fb17ec9be85f4a6f3138475894411cfe4de4b619796aa773ac4bd243af875e2c022a5c5f30a5a18bc2a5552fad4653f659e94fd165554a659a8e4b166d540e5bd8e4b16f953f6b618eb128554d5e188840d26ad054e0a98b2aa9d72bfca30cb3515ce2b342b18b36875f3ac4a308b0c82a71e240a98eb12d460ebcb61942aa8c32c245858b072d7e2c3aa15cb392d8a2cca9f2d66f15ed0ebe7588b8b17062de45ca96bf1721054e1d781530dd21b9c44e8cff0f1201d42e5800d2c5204645fc92b70d061674268805b0046023a1d7c1530dd21b9c44e8cff0f125a8c03a800d02320ebc32686830d0e00dc52e927b27ca0e54a1588b4a7cb1b9c374800d0156538a93dc1191c6602dc206805b078a051c0474feb85ea2b9a739cda5166937764d9989e9b4b257459b43af8b42168c6d285210bf5054e5958075113e0c6418b8e7719fe054c2e5808b075e1a1c0c89693193e18c46ee43af9fd654fa0a9ce7300ea39dc44f8319062e0bcc67f87892d4649ec32686832bba51843188be30bda327cb138153058e0ebc1ca81bd116a1d549f28afb17162c4c5708ac503ea265a0a9c0752d461e247398e77113e0c5c18c927b0c9a1a0c0a99461913e0c6418b800d1cee33fc1cc8c9f022217e4753906d28571d5459e93e595fe4dde59a8acd166e07d472541539ce6005c03a889f06320c5c67f8e7724f6577432682f30f125a8c2fe862f0c622f8c9f285ed011a37b413383c729d603bc1fc837701222cc4ac9937702a62cf29bbcaa1154a26fc51b83531bc62c3a1ccc39911ce13045ef527b801a168421e85f31fd718bc9f290e29ce701d444f83191cee33fc3bd8a5d0b96022c5ee8c1b2a7e1a1c0c88c73193e37761f4927a98e71c64473845b17bd306e3188be3193e077438d4a5d8ef622ba520c4310bf51e2603a878906163df4681889f1ef2297400697d7023208ec6508687293a00dc8f28275258a4a1c1f084c518361e9a3c4cb2b14820e5cb5180751fd623345d986111bba31cc37886f3001a5f5c08c8ca1293a1e249bb8e731ec22fe29bbc119194219343439235006e0f3413a92c4a68f0a940f5533ba66e0032986c2a703d54c2e2d092a30be537767f588cd14822eccb51807518e6227437886f31bba003408c8ca1258e4c2c2e5930d0d0e167401b805b04ea540c047530d80ea54fc7b08e72a61704646508ddd0c2216843268687006e09d496283cd167a48d6ac988cd11723834b664c739fd6290403a8c732d6943d6164825298e723345d996a3099a31cc3d697e1259e17e432695dd022209d43d582d523aa0f0c18890f51679475615483f6a2a30aa460d50f5ab262334a008a8d18d25b3286fc4fb08d13fae7098b3a9c670c4487a838b20d21a0ca4e4e13b03e4eba6eec3111cee0e247bc86f3001a210408c80b7081e32846d7ccc906e134ee2e590f5016239dc34192c70b4929065958b311a7601d46818319062e2cf459a88b90c22290437284bb2d462ce4403800d099a1d7429e826d1fb2192c3d681111942350269dca41167509b63728e1304da17e2520c4bb0dca1f645ef8a4111cd195e32b96c09807377447b47e5a2a22362393c959210d11de98783c2860f2b8498c8ac484db044463b407580ea2cb20fdd81b006d06fe0ef9556823728244be856706020bfc8ea4075965634ec0df8fd518061f9408d8d3b1b2601d40df830b03f62cd4aaf8b3b2a56549c2a68eb1166216b4393839116661844bc6937711aa2a4c5468a47141231a499d8feb1b5e113401f826d15c22b14035923484db09b459b41fb823634ec6c980752a56557ca93854d18061f9475881bf06160e5c1c2830716e22e2c5c4975d0b5a07ea183d5272abe0e1486f834b060e2de45b98b7715aa1d6c71992f30c9a2a7c4ae4307aa4e557c86f952b1d620c742d6930d08ee18449bb88d51526282499d8daf089a017401f8a83032a0c1a86fcb6f0b5a4c2a601c11b137634ea393d52b2abe54442a68eb10b5a4c2c86f8b3b0c22300c46a8a9f1526291c5048daf00ba1c9c1a250dfaabe16b498641fb9806284c54f90df03f63352393c1bd0dfe2cf497c8727144511dea9595270a9a2e5caa78b8f2bf23e3c1368aa1153e34344a090df0b221e3402284770346) (q (ReplayFast.packedGroup 6 0x2b32727c8e511c2359465c813d0bf21344719c009001611047274d778efa092a6aed55f167a2cec6c18b311f422a7c54792f12ea91e2603a8153009a1a1c341878900c514fe29f815300c601d494b90fe98732cac5998b3124262a06abd8b148f134bac5f185eb28a200da29fc15300c6175cc0491810a7e2a040a997b300ea175c00b8c39167a35dc7c087889873172c9a24a8187123d8c2d595688a7f1ddc29f461386165d6408882bc84770c2c44f8d91001a046411d8687282a00dc02d836786760af6bfe83c88443497c99d4153967a018cbda8613150201d40a98221057a0c2c44f955f167635747808c390d061a1c96380bb0b4a16ac5958b3506ce2cc261cc0751e020af4185889f2f6a54fc520936f1c661bd40d781b918724efc45684fd09ea3c0e442887b05920baa719c441087e4ab26aeccdf0c9a2cd457f8acd0ec24dda66fc6e92d26497a309c07504420c2c03197b52abe184c6c88f79230a1a0c3438b3b16562cd45988b33001a00dc957943b04ea1eb49628f590f4d2a0603a815304420af403197b52abe172c1c888b50eaa1ddc5408b3b2b562cac5999593166a2bfc56697dd166d2a061858d911ef2409454142bd8616227c71983850e124c8c0d7800d0dce4f5498790a31501088659e82bd19be35745988b2b02a6018c59a8aff159a2cdc78187610eee56641104d5d99be0af403197b51cee2cacaaf8075166a2cc459d8b371f021844a0f8b330dce1ba40068d5d023202dcc1d4cdf857a018cbda955f02a601d42e58e332b262cd457f8acd166e2b9c40886d705ea1d841bc81f51bca4ddc52c864d138a3c6c2d142bd82a6018c15e8b2b00ea184c7098cdf20eb2cc4781caff15622b345998ae705ea1a9a66fc07506223de46c88cdf1abb1a1c3418311006e49ec0064cdf80ea0c447bc94931ec23c0a15ec0631c26557c03a861302a60e5c71981d116622cac45c8611166a2b345998ae70eb2072466f41d1969a2e04229955082a72cf4031877d20ea557c0a980751aba0af4185838f0496227c8a6952b1e0230e40ed81d12c9a1bd40118441087e02241a183cd16764ab43269301151a31a4739530191b23c64bc587b72a394ab6b2585faa29b0054185889f1efa3de48a6528b8eb231028c2c30b1ef23df444f823b0019453600697d7023208ec6508687199200dc1738252857b3574ac9815300c61df483a955f0579448e59b940516650af659a8b2b00ea1df4125907516623e0459d8611057a2a845048b3313422b9a88ac9a116653c0e6c88bdd305e003215ec8b915fe2ccc5738f390eb24ab44d082bd0f9a282447c8cf12c2a46126c8c3172245341e5c08b8f0eb231046838d909abb4a5c0314367ab062cca0a9cb3d166a01d4031877d049646040a99593002a35745988f810c26602477c822115422a7c5528a0913662a3c51b8f030c9a0d9a7c0c5b90b7e2aca1b3ca5314120d9c5984f0386ee4604a9f85fd148216ac5958aff16762ac45738e8305ea01b43d68de70ade06f42228ca28443018c03a8613044129062d085a325462902309c6e514c61f44b0c91152f3a57742fd43678a625ec41b34531aeca2caa1b3c6ab0d522cac57f8ab1166e2b9c298908702fe1b5c03694370ade123439c4221b012369432680632302602403a953f26de3d8411083f92fa2497c781889f0b5257ec18b800d0bf610dc08887f30e3108869458b3682a70c441c48e7726ae1b9c374800d023202dc420805b081e52749d686832c8d018e59e806306ce3e045988153009a1934b51968115422a8c5528a471c8a28dc59c8b35100e390c58a8f9f16664c043ab909d0d9e14f42568de318820a3c158861304422f2a7c0cb3d16720d9cac981532d46013432696811542018c9428aa31c8a501c5298b35100e453445796e31f022cac8b687ad2b024ce28a6c15300c65a8c026864d06ce564cb408b35100e2a84942807515463914a038a530d06166c67f8b2b22da1eb48a69339ada659bca89514d9efa1b94b21914ca2db217c29e8b30a29b1b9453d96789f035b8c8b68f809c8754b45a2929126012ede1c88f2e8f872bfc210cc5f162909fe6ee8aa084970e4c797406386ce054c026864d00ea175c5db8421002a018c72196a3176e175c03a8153009a19341b38421002a018c9bc84e11766564cb668aa1153e291c5048a53151e16e459987c31efa0e3c45988b10b36092cc358b8884971d5422986cf188209fc0de8a7b001a0c3c1a083452a36051c02e80270ade092c8a6975a8f875a8c2dc8b3316721f0c59a4063ab265a8c3bd967d1df222bc59e8377167616ac6c196cd1aee2a8454f86e513662a3cba98ae72e66311c031950a88435a8c2e597f71a422ecc2108e4397162e545cb8e4317052ede1b38153009a1934b5193392b8253f40a9804d0c9a0d9c99c95c127ba2edab40cfcb16295706a9795c0acfb1dec1c79136ab83087c5988b392b265a8c59e8b2b1f322a9451b8aa31c8a5b0c59a8ab10b765a0459b875d0a7a1ecc2568e4b051e0ac45e547c3962a2b9c7cf87c2aa5f1decbf25339a16201d25dbd6a3167a2cc4210cb1516562cd459c8b3315ce3e7c2dc87c286cf10841b38153009a5a8c03a8bb70b961674ae093792a5e0c241c29338ab8310840a994cf2a5d2ede5db842186ce01d40a9804d0d0e1a0cb5183892aae) (ReplayFast.packedGroup 6 0x13c427b92b70a6e3ddc2d59345250a2cb45959273a06e43b69398b7a9127224c4608b4921da2bd29a2c3110712446c664836ea6732caca81913d1c9649ca98ec31100ea08843398f79293a39dc73386f32bcd4abe9578f04a5632d24a178b849e0b2e2c5ca875d1e094abea9595bf2ab109b695782210c9a4ac4136952b2b7e549c98090d12a6d4c06a999792875f134442783aea5831b9473b52b180ea4abcadf82210c9a174c1368a99250a3c14a998e72a55f603c472426d9a0636441368319221d2f5e2c68bd70e3149eebf88b029f7700942788be49f2f22e468d4eb59d6a2d5a7b6c2f5263937de55e8ac104ba2aea469c47503ea234a263c1e10d7d088603a81670d3a175c11084e11762131c25d8fba898f175c34e84e1176236442638df717f1131e00686f1099a4b3c3118469196a29ecc49848a89774e4459a422180ea131c311822109763db47cb8423006a38bcb0185fd02ce549400686e7113e0ef493d85fb0ef658642c64f979eda0fe403a8167044254acadf95272a4a39dc36686e7001a04642fd84a92a664a2c5c58b5f172a2e445cb96371f2e53945d5528bad8623da7b6c075098e580c2fe822102ce56fcbe89525001a1b9c44f82f324f61dec0ee858d0e3611143d68f6d169e4344b1e8b95172239ec5cb4f6daa5656fcb618b3516722cdc36b8f6d16ba2d342a6875d2be549ee59e92852b7e2cec59a8c8108ea2cb2640cb3516722cdc6408e30a4275b0ca9988f6898f54942fa81110be62fe425d8075001a131c26085490d8e06348c2c5d30d814606a9295651ced088603a81670dca0884313960318ee5b04b549525099a5caa872c5d31d1108869678bf904413db6a0988d48b1b1c741538718897701d40b381172b7e1a742eb84bb09c22ec42c68f6d1f76504c74185fd0be93eee5c5946f0eb22e0a740c1172e5d1636019803100ea059c77e858d17fe188c31396031b2209bc00692c5276a4a1c047458d80ea059c86e85d70d3a12ec2708bb10ba616346fbc5fd1bed16360b580332b2216343614bb197122e043ac8bb09bef1384adf8b2d167a2ce459988b9274d337e5898df716152ec6a198b88897701d40b387892a4e2ec474084bb1f760fe4744811700661dec5ff86232c06077466f4fbb822e5f4405f817b0d7a17d225dc07502ce1e245d884bb1dfa11847dd90dd07f2549c74450dd9dfa045cbe8952300193eee77e86e50ef630ccc3f81d32c0656ca77ec03100665fb2740c0750f122ec4a938a5d1d020fe47444e8182ce1e24be8925f113e0c2c8e74cdf8bf6598c26886e70e392ffe08b85f4976301d42e980330312503a54cc3931ec51e2608b8311081e213cb01972e875f008c1fb41678c4a36a49d783e917be13dc60b86c70d825e1c2e9818c80eb01d40318685308a01d40318685009a3a0454c8bff02ce1e245d88f011d625d7c1d78cdf1f76568c86e85cb01763bf463250dd9f765aac77ec46b1df93eee44388a9168e43945b84efd96562cd4baf8efd1f764abc86e4efd96ee2e4cb5f8b8e82cf01d40318685009a2a645ff8e812a7e5d7c3c480370826478c77e95a31d620ebc66f87fd059e54ec92888a90eb2192c27792ad08d61cc45288a5314e22cc4b9d961702ce2d325ffc03317fe1054c019890a29b00cc9d44e8180ea018c342804d1cff10444834cdf9cfe2d1254cc6851206384c483981b08224d24618852525591e2603a80630d0a0134c089525229a54fc9b78a9923021e248c28e81006d1e2603a80630d0a0134c08953f26de46042ce827b0f12497c66f8f6125894616681920f077a32828c0d8110d0a104c8f197d10b3a497c3c44a9980ea018c342804d229a60443bd8a99230260a429285292559460634280370826241a54cd52500663a0454c514daa4a604434284111cee5f44ab24d4d9a9a5bf287fca83113e3734a3c50d795e62bec57c93a115e13d66036832a9cd35d0c98f4e4fb17a2d1a6aec319023200dc02d82bd028e4b02640ce1910851e26a92889f0616078c38d96e317c9167627e87f68ac750941e1453f95f22c4417a8af916222b0c103c37b1bcd059e5c08b930d9e4ac20aec0b1071636bc834415385ce081c129406382a60134326806300ea14fc6c9856302ba059c3bb859d176e1e2459a4c399bb63e823c4d55f162a2cf43bb90d682cf564caaf8017167a2cd40b385cb0722360c7d08aa5146e2a845048b3b16622cac30885b9166660ac229817d299215ba0b3cb2b1b062cec58a8b3115fe2ac4566837d02cd16763bb96fe82bb158c031853f1b26557c03a8153009a19343be8c6d1aee0e3c2d58015226e2cf46c18fa102ba2a7c547983916750576595955f002a44dc6c195931f422a845238f7d1c06076c0de859d166a2cc47d08a9f151e087c3088b1516665d5c1e6815c8b3b2e245c086cf2515158e031853f1b26557c03a8153009a1a1c341864d070a158c3c495d518723ac46409323037a51542ce88b50eaa357459a95ab1142456a6aecaa1153e291c5479839306532062e5951e98730c241c287771fe622d42ce92028f1301d40318153009a1a0c34394cf0ac71df4636859d190114fe03a8153009a1a0c32680630a7e4dfc6ae91810f123ac472786311cd232e43aa877d11c62ccc61c83cd0b9622cc1bb8b2b15ce43b42b18dd715c1158e59a8aff0ac6)))) (q (q (ReplayFast.packedGroup 6 0x4e540448755072e549c23281d1167a062460982eb054621e41509235052e0bcc67c83c71656184cbc78184982701d46098543006d461617a94ec98270e5c0e88075272a549c44087ad098e2cac62191d517fe0f0c1e382f3030a184e8c28612830b3ac445c85ef006e3dcc23592b12aa632242298a430a1231140c2927b0a9a4f5c5ab4bff9e86307c005803709123dca263d5d31e8d062610083af044201d4936939508ca5f44044811721ba54ac59e8b2b03120e5405f817b098e22ca0c4c07524da437408b87550ba606243629603109e0bcc7588b35166e2044596854d2be5119603a926d2fa20c449128789246a00dc05e854306ea184c4408217139a3c3a044c201075e088403a926d17fe42bc04484230066045c609884b1dfa029c23293c1001a5e0cb0192873025304e185948d0a8a4a1c1e4939f053a304a044c07504422ffc68a830b04020ebc93697d1246a4bf435c80370a863d5441286131886580c04493d2a5fb0c2c793887d250e5f2c3fc8c43054e5d625ffc20117fe316c110807524da0ebc1008bff254a1e244588377006e150ca4687fd104a2ccc89e87b725614a965ae8b4d17022be456f92a515854ac65958b35165a4e1459952af96ba2d345c4938517014a962a6923097ff2ffc03a5107a476441c59a523b91724bfa91ac2eb052e0a841e146b9806643744254201844201d43be8115002a08043398677006e0b9c35c838f116e094c35b82d311051ae61108075252e1df408a82010ce619dc01b82e7002a0ebc35c91e51b0f220c5d8c6b7115d1ae617386770ce61df493688af0d6e220c44293070fce093c18b8507854e07a2100c07504421df408a8015252e49b4283803105ce2ec41c7825304aa53e410081db2fa21ae2672d6032ca12ec6110850705ce00c403a877d022a005494b83af24da2ec48f294f91b0e3c9c12782a71827580c5ea87f89763088428382e7006200d403a877d022a005494b83af24da22bc458837717620444bb58ce51e8e475460993072452093c15396029827220c35d827107860b5c17981ed165654ac609952b1d62549c59690918a9a28644de83551a57026c5584ce585ce00c401a80750efa045400a95271b0e209c98387e72a56093c17981bd1d622cb45958c358a9a25d44d7989e98272c0c8488b0a97632ec42fa9603139a304a5d8c2e70efa361c44282cf0fce1aec60a83c68fcf00c401a82cf260e0f2c1e1824f022233ea283c2211376141a35cd6032549141e03a82210efa045400a929724da141c21180370a86184c313960305d23d5414e82a723aa093c98883c28a0f08843be80750066045c283816b0d72212c35e87e70d8e21ec44182a32c051f9e35d972e8d7b1df445746b980ea088435c87d731191ae603a82210efa22bc35c82e931191ae603a8117110a1aec2fa4507822e1df408a929724da5f4405f817b115e131e35e972e875f01d41108777075e131c33986770a0e1ae401b8d5d1762479416382cd19ca21f43f393be97632ec408890a30fe64f4c01385451a5633925d8c30b1c220f2c94382c319c91cb616388828d7301d461a82208acb002c836450780ea131c33b8673075e08843bb8115002a59f401b82e719ca1cb431381110a0e0f3415e8319115e022c35c814c8a0f088403a83af098e1ddc08a80152cfa193408a8b2b15fe2cb45588db915cd131e1d782210eee01d493685070aca00d42a184232fa22ec461a86130c46189cb0184c718b52ec62a18777022a184c31396030fe60ba47aa46138d8e5dac2fa456580ea08842838565075e2ec461a9235006e184c31186272c0638bc263461397f248ec30981d903c24a92138cbf904e2099c952d651001948ee94383e30a8a48ea91acc351abb1ddc62dc395116130d63bb8bff8ba622ba5d8c0750eee045400a803705ce33943968627022217d2396c2e70eee1fcc0138d8703ba4c1c127456594c61f44b0c97e31a9e11842a286c10ba604e2283c77700ea49b40198031115e141c5ff884b0c4e1aec3f9887a8a0f298c77e90dd2c32353cac843af84421ddc03a926d2aae42bc45788b125fa141c33986770d6600dc2069181075e396c6ae43af862239dc8c086e702320ebc95b450780ea0884aab92250eee1e2428380350a86523429281390c46189cb0187f3110a0a7c6518c3508761182283c075044249b43c496cf2fa24602270cb5d169a2e245c795f9006e2b7c561854d08ea1b5c15687610022210c1cd8e5514ae141c3368c5b09b9088603a822107eb1594396426d9a1a4ac2110c075044219dc339864d0d3a175c13685fd0bda1894b0195bf255e00dc2708bb1254a4c7491a83f5079a0c2c15e531d8622527442752af80ea09b431296030442189c2f5864d255e3c16372826f18ee1ea2136c2210c9a549c9a28f0526f2088432693451e0a4c74136807511c21eb49d096c32c6657d4596938516694e862e990a527231dfc457534584421934136931d00ea384c2eb869d09c22ec495283f51d6a153466f95272b7e5b345508d0d23e223cc6fb52a597162d7c868963d172a2e0c6b492a51cb90fd666f84e12b7e549cb668eb511722a842a68a4707ea0bd44be943116694c76110864d2a4e4c74782934526f356fca959300a68b4c74110864d1e0a5b0c1368eb100ea19dc33988e511c248941f483e517be) (ReplayFast.packedGroup 6 0x19c40b395bf270611ac2e3930b254617f431396031e0a17ec08c800d24be10dc2c687551676320459e48739bee2b0a3c4c16b0d911cb68f2872d08451afe36b878c8d6f130427f4613857a4b149e644c789762cf21facd9100190ebe686835d96562cb457f8ab104e315348f8426da2764752110c67721b90746b0184d103a1080618c8cec83ab201c601408980ea02241fa41d1877217e20c2c2f52be504e65aa8b7b1612609456b40a7a27a2df2044c22100ea49b41d78201011204e418580a7104e0b3c16a82c91d620f0c1e6928707c6151431186130c9a06143aa826c830b549c68a8885167a14dc3d685ab03a20d72053c07504420ebc1008139030a022493681d507f20b1c16682710eaa029ca9584c70a8a21dc94393bf2d9606f435b8b3d1d62549c5998b2b1882290c6348c450d7e587c4768b351a0a2cb235fd7bd11f11ade7588b4d17122e5c5888adf03ea341a263c22100ea49b40448139075e08040ea82cd058e09c40538755292e1eb4621835d098e193459e8b331656114cb028aa12f7a39ca263c2cd0616131c96282bd2eb20a9cb0186c10d8e13862e9976a898f4a1c1d989cd09e217da1aecb972bf24aba053d1c1014e2f0437892872cd109c6793887d250e4efc96280210f11075601a848b00ea10fc1e692870a8a09c432681d50eaa0d74758826d898e09b45c58b4f16be2e0c4ff8b9084db2cccbde8b2b08a62cb4739978904da2a82263cb5d169a2e245cb95f92bdd075603a843f250e15141858d1503a910fe1858e110786044408c930f2eb1075659e8035091600c403a884d2a4e1a740ea888310f6193416182e50d7e310c1e19603079a14dc2d584e103a32cac7c88b332f7a114c596978925b504e60448201044201d41d78139104e0b3c16a82d3098e2cf459581899f2210fa09cc0890402088403a926d075e0e5ca9381890c9a04e41fc840d058e074459e86b70eaa5ef459588b911f22a8468696eb16691ade6c3807488ef22e447c8d191e3104e60c4864d011200d42458201044201d493683af072e04e429786b7115e1d541ae8477075e3ac43268201044201d49368311244a22cc95283771e023ddc1ba81ed10e62e2c5af8ae1154e2b12439d7bd267104e60c4864d011200d42458201044201d493683af072e2ffc3aa835d027211de0e88b3d2f7a2cac7398873154104e69368311244a3c047bb837505960b141e183cb027222021aec27517821afc1ae982d023211da5ffc88310f60b0c17286bf18861fe48ea84f109f60f0c962889d062e5ada35fc7d51e8e11a408894e908ed131e188922506ea0b8e91583ca83130224100822100ea49b41d7839703121d54171840d059a074459e84c710ee2bfc35f852f0f4a1b3459588b91666114c59a8b2d230a2b9a263c40d167a525c2638bfe85c706243aa8089006a122c100822100ea49b41d797d104e254d423b82e3167a2ffe595843fa9d62cca171c22100ea49b4a9583af1d625f44044803104020c4491292a5017a0dd473b82cb041a1bd422083c30be60f342fe82e3169e58f421f42e3aa4e0b8c5498a5310e655845a398bd309d0b8e59b82e311b521ce5238a5319125582138c6132c06099c172888105ae273478783c3062208620c4c0890402088403a83af03122cf413882c710fa2bfc26386bf96562ccc698946084e301d40ea8545031249b413886b98d7622ba138c2710bea044401382e510fa0b5c8ea8f0f043111de7de8a7b0019075644182e52c06184a0c4c03124da0c44912840d2fa202f41ba82cb058a0f0c1e5887d027304448ea408984020ebc110807524da4e540448139061606140c4887103aa108cbe886130c46189c94384770d7d0756435800110e200cc35c848b109605ac0538bc114f61b1c943800d3026580a0c4c07504420ebc1008139030a4e5404481890a8a150c01b92870616045c74083c90c4e580c987826f1c5e5d620c4c30b24da06240ea84232fa248d430988810c46189cb018789854e1afa0eac30b00661e240b586c70d92188c31396030ba622b471786bf03aa3e323c4c117061648d4708884f079622041f19603183e5e1a0c4c0a71782131c94388812fc640041754185861601d49128589070a4c8c73b81af21fd04e603a822124da4e540448185031221c409c8423006605ac42586c70d923bf431385d3011e3644232d3b5001904e603a822124da0ebc100939501120624435887310e21ff40c283f90eaa549c18892250f124a9401b8525104a04e475885fd0c46189cb01962d031a02f436485ab115a0dc490181a903620aac1e69107169e10fe77d8b82831306141fc807504420ebc10093950312108c0b5843f04020ebc1108075272a02240c48185084605ac0ba811700660fe400b95270a8a21dc74086272c061aec2328e2f011a03bc744446584de1e94a6b88b300ba0ddc5958b33165a2b34573854d0b5e31f221fc0752a4e4394364418980ea0c449128789006e150c21f888105d60a840108297031110fe2a1926d0f12489418884c718862ffc8ea8189831a0f2436385ef1ee639dc21f8488830b01d4110926d075e08049ca80890eaa0e5cbe881850ffa21c435c86130bfa06240e88037104a2cac59984531912290c5258c4512565a54a4f41898622489473b80bd06ea06d410b418580ea088493683af0402)) (q (ReplayFast.packedGroup 6 0x1d2c9fc874f191e1ff47708b2b1d123e9c596903f1e093e9e7708afb17222e0c36895a69e0b23dc5968b3315422a7c2a6897d0df25eba744c7711a6e08f44584465af6a01343b896ed009a3c14800443f809a10fc01a84650dda1bbc375800d02322fe42fd84ef1d124dbc78ec64b04f6052c9624e89887e119402686ef0dda003408c85fb17f213bc375803517be38be9628f43275d38464518b2c9b4f568ca9595c72882590478e88d5151a3e9c63488f711f2114ca9e8e1084d709ac1e44465811210fc01a80332cb110fe02684650dd610fc744811918e76194717446598e6013486c876d0eea119486e831700160134bbd8d07276207ac012936f1b4d437602690d90eda1dd42328c73062e0134bbd8d07006e4ec4986922ea1b30224232831718e6013483ad0011a0f5dec9d4446598e6013483a876d08ca1fc4ad180891e021dd4ae3977b03ce436408b8119076600dc664800d2d961d4cb28846b294e17f4af48b311a0e320286cc04d2ef6022483a84651e0231cc2fd85f509de4dbc7b084d123c210f47c68c2688cb01343b68c730112119408c83bf001a4b3cbf08bc688cb01343b68c73011217ec2fa84ef099a5f84325959b0292119283acc73011201348008f051de2045cbbd914d0bf610f45ee4f05822e3c12800cc13199230c43a64f05aef617d42fd8f6109de1334325800d02920c6415e93b498e701347828089009a396c6394f0185aa211a639cd851e02227c73b83bd0bea17ec3188c73001a10f461382d51f1b0b443a94c7398e60032780c00d113e2f041de86310bf631cc21e8ef08113013404487712f6a5f447c6839d1a52396c7804f8d81125ed4be8804d0ee20e747c6882b0e9611fc99d4f8d809a1dc4780800b062e355401b8117079606c4242874e9e035ed4be8804d0ee23c040068bc1175210f42ef85fb105a04443a6864b058a13f427a887e978317cc2fa81171782304a780d7d11e223d1c006811119152ea6bda936f009a1dc43a7874b105a4c1c13d81172ef63d841e345ef96e62e349b08b7c8a9711fc5d4443f873a013214dd7db2c7102260268089087e400414d97d12fc24d741ce85ef1ea2152a72dc3172a8917be026843f05365f441ce808926ba4004bf08f110a974cdc9b7800d294e110c277864b24a258d413d429b809a10fc80080890c5e2f7c14d84830b52396c1ce854a853718bc14d86eb1e010a6e5f1862f0cae39dc44f8e2f062e2f747c694a7053617bc778500197f217d41ce8f8d913e39dc18b94a72c9510fe026843f113a1bb4377800d02325f445fc884f17c510fe21f8089009a3e342a597d1200211fc0068bdd2a894006044854b006a00ccb5a946926ba110a2a5c04d006a00cc3178469113e0c5c18c8bdd312611fca34854a9f1b10fcb5a8035006651a42f94c89969e2bec5708ac524622e0a449c88f112510fe026843f2fa20e74044843f19125f842fe96a32bd23e34a9595a3288259047418f1d151a31a473b8ee1205a55243b18b2b1cfa114c44a92aa9f1b0134788d0dd245e00da778c74f0e960b4c4234c899912121421e85f29913022402696b52ca239dc44f85f500420c2c778811729ee3c4401b8f73002e4fe4644932f2bbd3dce3ba82090e9d3c6641b8036887f013421f8f058dd63a243178f019c5e0e72744c04d17f20e72676d61d16e917be5f18657088617bcb138c27908e471221fced70cae227c0448c2705e639dc3178bdf087e33b2683cd0716962d3c716c8011691384686c8b789a0f439c6998d0716b62b745bf8b8d03921b4422997689a0f341c4008d3b970634c63688efa9a0f2df4229938726c133b67708b2b165a2cf45668ae716662ce459b854d1182176a644d0751655195e3178bdf17c618c45da826f0cad309e0268c270dd60e74717862f17f1309e02687750112309c318889f062e0c640068c7319122f8c21e85ef0e96589c4234c89809a1dd4b5185df04121d343fe8c81965631f65998b370da250aa639cbb51c59309e3ba8bf917fe17cc2fa843d022e304e3a793070e952ffe2428c270019022602686e30eda022473b9525113e0c6400694a70e9e1d2c95693f9041214942668846811301343b686e301122ffc01a8bd5183e01343b688b118ba17542f983912fee40247b0929e97ff0224be88aa6978310f40064aa7809a1db44588c5d0dc617541c897f720122a9c005906d113e116c5ff4aa78dc612145e08c32811301343b686e3154e2f5460f80350dc6022460985f2983f1494290874a982718bc5ef8e77253d2f563a685290e9d2a9e026876d154e2f54026876d0dc618bc5f18e77113e16345ffc4612bfa4fe25eac6e317f217d40888c9f0e361c6463995fd17833dbc3a74aa7809a1db4044c6e32986306c5fc800d2ca21fbc639404d80ea022433a804d1faa01d40448675009a059c553912b219e19d448187fd182220e4ad192b0954f01d40448675009a44ac4818c110a4a03262fd8119077a0322520c51b0d9127fe313803691db48ac1b748798efa0452313c38926ad0d6e012862317a9022603a80890ce2013431386710b8e168c9c188af11664c2c95187770efa580c2fd835b11da290407086c90a8621dc43c92c72f86227a476c67127064a8c2fd85c71cee34ec963976b0a861b22439c8731679189e04480750ce201340b386452a4a) (q (ReplayFast.packedGroup 6 0xe64221842589f61092723c6251b522f7c7528a61898217e2232c00d1af6304c312843d1b523a942fc4221809a396c026977b02ce0224110876d1c8e119478e8037022e377400684cd222e5f843d180010e8229ea232ce47009a08843b687750eaa5decadf80890c9a54acad187f128820004b2084650d0e528c5304465809a1db40b380890d3200dc23284812d691196026816701121934b1a8f050402003422185f1078e0f2c1e6831111ae1194788c8a515fd391e02682210eda059c0448f111c8e3c76917883704ea1eac2f884cd22a2184a788c0890ce20134110876d0eea1d54bbd864d1cee298677095bf16662cac59e8a6120593c167808f8c954f2cec126c46511ad08860b38089009a0884126889f063235ec3438aa69af71a64a538c12849b08840b38089009a09346bd869918264004beb94a69af70934110977b0112045c0bc8ddd001a133488b8f61078a0c4445785ab099a445c2fe86870c9a3b845958d7b08d62cb4716c54d0b222ccc7f78a129bbb05dc0bc97249af7133453d965f222d0936110816701120134778824d00623dfc13f90010402529a126d77b2b7e059c044864d006e1a1c08b94a302f23e9c770902d153e2a3c598824d19cb2f74639d83107950936ad1843d2c82445c2fe931e84430134bbd95bf02ce0224338867718264004723856304fe08841009181001a227c21b82f320da1c740de824c984f174c54c424d9dc2193461385d3049a22c2613cee11ec62a64126c3770499158e41b82750f5608048874221809a059c04486772002304cbbd803704fe08040068437087a138411081e71cee1fc4ad1952b011219c4adf864d1dc2119459d88d52b8a17f41e685f9055604440138bb109fd0886044867702ce00dc313822089c30b24162874c88cb2a4c5468a4718d240b45a78b95172249d45c1427f85960b3c3a64221811219c4770804d0cee059c01b90012ef656fc326820900ca0b2411082f3116204541bb8015049e06f4126cb3d04fe40b2110c2cf0ac609320b3c089009a00d4ad485270a561d2c3ba889f1cee4c5a044c04d01120884270877111621bac37786ed08ca1dc40b38033006a003441585432fa25234211836106c6446a270c04d04421bac270846588ca0e72270c08902ce013411086eb0dc61bbc3768033006a11a400681192fa217ec1fc84230a4a148427087550eea1cfc9f98c2689c31d44172c36111610886044804d04420b943b8882b0a86307c441887b0546580c36386c109c217da61dcb5f15f62c4c6cf8ac48c47188c57b4c27967a2cac8118b2d2b7e54ac59e88a311ee2ccc530c4532f9d1f9e9d38b328c472d2cab7854b96fe2b049188adc897b38b45a542e594c20b92234c48327050b96026822101120b940b384690eda1fc4000854b2d6911a60448167009a0884172803517aa307c2f985fb0c46580c08c800d097a11fc22184691cee0852234c4450bfa07b4adf952b04163b8444f87e705e62cec00a846903ba1c6c3d682a311aa09545498377141226fc61396951659309e6bd8b3e97832d3c8d28b5e85cb132c41a98772c0617ca110c089009a08843b88c2705ca002c6aa80370d73045c9be42e5811201341108771184e11940068ce517820b942ef843d18750b963b882e50d7234f261dc04d04421dc40448c2708ca003467284bd02ce54ac3a5874f105a07b42ef8ea70b1a227c1798311262e22c4770887906ee2cb45958b33166e2bfc3689090984f2084bf38c1584de1f5c3d24bf9a0462cf2110c22114c30c5c2e4d545009912f6a539382844302240b395bf009a0884232800d0b921dd43b6977b03ce1fc4ad187552a56298444f831116762fe408b83c1006e30542fe960305560b6459c88d5152a39145498a47097a218260ad6510be60aac21e97c097f3119400687750eda5dec0f381670fe217ec2fa843d2c06309c13396cb078d298604481672b7e0134bbd82210eda568c3ba87552a560f3444f83b7182a17ec2fe84a9167623645498a95148e298425e98b88b9308840448167009a3bc4232800d178210dc21e96030bbe17ec018900117f2163404481670fe2568c026874d0592580c13385fd2ef654acadf85c907860aac17981bd03ce1f9c00a825306ee2cec46a8ddd15251f9e1c98c3a8b9300c42e4424d85921f9c126839300292fe613380312ef60b14104906d0fe2079c15585c99d4a227a25ec43f2fd65efa21fd017170508860268e5b04410d6e8ab83dc84430134110876d0112059c1ad97e7087e12f45fc9813006e273491744bd9e3200342668cb4887f3bf4bd042218112059c026835b2fce5dec01084bd00623bf4110800d276a05d404785c9087d12f680097d11e2200343ee84cd006e20dc65a443f809a02240b3835b2ef65f9c010843f1dc256fc1378efd044200349e083f9302617f41e68bd90ffa2cec91d8b3c887f0c4421f90011e224754a1a443f881e0882044c04d087e5ed404486ef0dd60e7408c8bf908ca17ec9b78035097a3c72232c11918e62fe2044c04d087e1dc404484651aaa3c140198bd50422108a782c04d087e1dc423283172f6a41d40444d0780463d7a232c04d087e1dc4232882b183e1d2c2fd847f2bc9119621f97b5011201343b890012abe05d4207811708ca54ac1fc977b1a0e598c2fd85f505e60c642fe800d087a) (ReplayFast.packedGroup 6 0x36e26e6c70d00011e163108c670cea57fa100c20112062414c148413082e3b64ae5975f0f0a17444598d211b9a0ddc9bf8ae700ba567c59d85790bfa5d3c3f247858826105c76c87849c8f2ce47238b3684030b544838685040217447528ecf92f64202752c5d11b9a01dc459805d06ee348445790a51d4a227cbaf848b0efe5b8c2bc85eb2042003418b81ad15ce1c7c58a8b3b0f5a471a752d25f0efd373645791670afa3a9470642019b9a227c01887fd05aa4c1c16482cf0402320cbaf89070d0a3ddc76783112f32329c1b9800d07e20ddc1c49285162a3b9cad187f11676079c8ff8a4f05562a4c8e38b33285a291c02e9563088a15fa773c45d20da22b4a584ecf9906241c34287849d131decb3e946b0635373601887fd05aa4c1c16482cf0402320c4838685113a494c3c24c838c56608c472897b24b215fa3c2c64d1d11080648386850c9a08043c291311db23a223c2ced92ebe241c342864d1b9a005464195570ef63be4127967d0f0a56ec1bb870f03ba50b42bf805d149e3b3c59c4a4f949e2bca767d7c9238d320e6e6889d1db2241c342864d1d125074048804f1d4a16ac6414ea5915e5b8c2be4c83a50a2cb459a8c83166d3a26baf95bb16722cdc3d88e47966a2cc470a8b2c9c5f1a246674d798b6a244c23a8d791f72202c4048a131a1a2a3c5199183227d38363f880009bd336e423a88951d7137762da875f1f0d36e623a88a703ea0df404d931527ad369e41b92629b4312146094d87986641b40f1802508c135ee1058389265a3b9a6aacc1f087a304a69dc77525291096026842500013396a3c8a82995f2c5cab58b1f1646114ca784c818f5a1c64ad14aa7906e1eaa172c08930360b9239fc00b006e121441f8fb285cb02241728689009a00dc396c83f1d9d17bec02818e85cb013404481d10427333c01b41d188264f220b3c83d08fe1d2a08ccccf18210226026808902ce1bb437786eb0232045c0bc89d08233084c17281d12f6a01343b881670dd61bbc376889d01120464341839d006e1034a5b41198d323dfc00685270a3a14ac08c93ad0ea231cc9b7820b05d647844e6887e84270b9402681d10ee2059c37680890ce219cc9ca8485105a084c3a842e585ca0744bda804d0ee2059c37586ef0dda2274044839d0232093401a882d1efe0af42f7872d0ea23324657472d8b3e166c02d833b116917be6838f612d710b96026808903a21dc45d886730e5a0b9401b8201058634f2172c04d073a059a0e8c04d02ce0224172873f073a17bc0e886832d9e4f3a0e8c04d02ce1b8c17281d1073a1dd439f85ef27e61d5436680891efe57a49d685fd16562a9c8068e111df52a9e0b3889d009a1bac371839d02321bbc0448f7f18e60fe42fe87750e7e4fcc6d38be307ce38ba2f7c04d02ce07441ce81190dd61bbc44e824d057a17bc7888b3c8bdf0f3402681670dc65a8c1ce86eb0112193455383e517be0f9c2f7843e954f54acad18aa697535a8c8118c808bdf2f8c7b0424d884631ca0e8c04d02ce0b9439f87750dc61bac376889d011219cc126839d023200dc15e8119006e4fcc2f7840d1a0e080442781d0849b0224339804d02ce22741ce8119006e0af404486711dc201340b386e30dd619341e685ef2a56568c59d95bf049917be3128bdf087f305c95b42e5809a059c37186eb0dde1bb444e86cd0112193467282e508d6149c00680370d3204642cf859b057a016c45a83cd00ba0cec0a38377011e05741c98b2b167a5a8c5d4902d154231f487385ef087d2ea64468f11169e2bec5708dd7170517be52389b31cde0c9cba885ee85cb01340b386eb0dde1bb444e8089175200d4295800d0ea2046463982e50845339602681670dd61bbc37680890ce219cc2428ba997523324780875097532ea401b8751001a32be16582009753543c1678201001929866dc8ab893a300c467245639aaa00da232c8b91c1a23d21ccd30f0791059e044804d02ce1dc4bda82210732002c18b8d55006e19dc08b817913a2548cbbd8f611a0e36821ccc04d0112059c3b882212f6a5dec1cc8821093a305423594ff0222119433b86871bba003426687a32bd21eb459e85631655195e46a8b3a8ac72cec59892f9165911968008563006d0e6602681672ef65ed40448399006219dc08b8ddd001a119421e911726de3d8413d910888cb01340448167073200c408b81790d0e528c77097b50ee25dec33b955f044219343a5874f17521ff410a85f9095242547448fa723fa2a7c5478941167637a48918b3087331dc411090010732003401b827f04010e663b88221001200dc6bd882d09c2361a110c5270a561d2a0b3c04d1cb601341108d8502ce0224326977b1cee0e6401886770d0e045c0bc800d2d463b8432b884714c247143aa87750eda11ac21e95e9222e17f43178bdf2212095c2328b4f1a762e4232bc657195d29861108e770112059c1cc86871dc219dcb51804d1b0a0034018864d108e3bc43a6846b087a0854af49117183617f43178bdf2212095c2328b5f21a22de48218b9488cb57a4232889111822d642f7812b0b211196af4902d16662a8454f8e6f1a1a250423285ef100230a22f7c5ef169111965ad956f0b210e6602680891b0a227c232800d006e391c34c94a72b1258d41cc9627078e2f8c5308bde873301346c285ed0be2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22ec7db804712f618a47c396670012002c376889f27f20e3c18d462983f625ec2ef91771f6e011c344868b2bfa18a4bbf8037107e41d22efc0470f7233140fd9177008e25ec86e81d12cce1bb40b385dea1bb07ec4bd80471cb645dc344868b2bfa18a495b90dc92f700044bd87f0a1bb51ec60946298c5218ac95487f10002304a3dcc04703f645dc45d88ad0ae238bcc0d92b72bfa0e7460941fb9f6e011c0fd87b9150b1dc44149075115d1ee60fd88bb1f6e011c3dc90810af215f43f8942d150a1e141c9807707e24374aa281b7035a0aac177803500621cfa542c7b90afa07ec45d8fb7008e2a148658333296242fc004937c86670ccc89ec07d2247227caa2947a950b1ee42bc85fd2102319c3268a84a1ff08243a84a8596725d7c54247b983f6319c45d8fb7008e22b47178ed92b465d7c59c90750ffa20fc87f85fd006e1a2c3dc50759c5e240c482868b08360b4483a9000a1ff43fc59d510780fa0e72846c775115d3836185965d07c20a641e448bb808e22ec70686e30eda453c22e889f0ae2536402c800d03662f54afe874e9c1b22ec0238d7f211a22c476c8e0ca11b22ec02388b30ae2396c84696549177011c96e8047208622ea87fd43d152a391487acb3116661d8c6ca50e7921605c49be85fb21cb10f47b848bb917622ca501c031121605c49be85fb00161bb421e91c49177011c6bf8a0303f61ee40fd80471afe16ac6998fb71176486c2fe862b2b465d7c59c8a852b962c545988b2d16762bfc5998b3715622b34455943d05fa1b4429e801126ea2a4c2c389eaa19720f4ad04f938dda1212542cb3b287a2a5c59895f71659280e02388bb0d121a2c821873f0c9a07ec90d90cb14062a147c98bef001a608c02386ed107e3edcad1944905a21d4c235843d0bf217f459c8b31165a2cec57f88ab1f59432e02386890d161cfc7db81e7006e3b64a2483f12b461fc4baf90cb167650b42bf805d162a2bfc5588ae706f6471a86ec31b21b30034848c6ed113d07ee0fd908d808e1cb45f750758ea21bb479141fb808e074471781faa0871dd4458503f950a0e7245dd21b008e1c8c2e887852312475c45a90810af217f459d8b391662405459b8ae7159a1b4445d91cc9f6f011c7db868b0d12405e01b8fef882e51227eac3132a893f4e10594829f6f011c717987512053ece91583749f4f105c4854f8d8626303a7c3c4372ccd3d862e88a989e3b01742fe857a987f291c61f466f948a2a3c33785fd1d0d3bee3448839099660342fd86f12bc93bbe0c78141284d3a2636782f527ae07248fa4e138eca4aaa6bcd6bd285a60625e8c00900160c6c7bc4b9b806e4c1c87a479b80ee15f23c2c5d12536020c1c8980b0ba20e445cd8001116917c6982857c8b172a4c5478d0d0b163ee22b9c0152cf90bb659b87ff1669011e02385730be20bb49a6838911622fbc00745f1808e384cc1a9837008d0bb617680471db21e142f889071206003c3fe883b115e106c2e681712ebe17ec2fa8b3b0f3618b42b88bd7166a2ce458a8b3116661d5c45f96730a7a1f0477745f1808e1a243458bd10cea15cc752868b03223b643c283f1002a011c480841b1af20b3416386e5113e2a1c3d287ab1d1231dc2f88053029935e676c8b3b0cea193477d82ed166a2ce458a8ab116622cb457f8b330eae1b3c3e08d7897db471c57347859df615cc023838f1b6222cc77c800f0d121a2c245878517a35db44824573808e15cc9a68bd1120e483caf14bd1a69a10645f68bd112052fb620c8bec8ae7011c2b98e13307929f641c8c108ae715cc2e686751f6d15ce0238a7d0ae63d8400782ed008e240478e4f61915e22c47afc5d107293c7678e85d1115e1dfcb7195c30af13c7676c8ae716765d7c1ca88b10efe5b8cae1857f30ba01743d68b1515622b3457f837d238d15ce77d80470ae629f277dc68530de240a53ec907120a483c345976c8ae7586c0238f7d091615cc3728a7d2cf115ce17680470efe22bc3c2890326e620ecb33841b26e26184ac581710ae6535a3c2cf7d0d16240420d82cd0f0a3bec782d17701921e9a77dca7b149f5d140064785a85a17ac54385730f4e2274153988e85db011cb5988231a2e1a2c33a82ed0efa2954173803685db3f540238d1705da011c68b867527ce208c48298472d661e1416682c713ee1f5c7a3942d0192280c2bc85d104034dfc59a92e11dcd03268bb870d0f55011e0238033006a1a24b598907120630c4292908d0be6188410080c9149d3a962e890a4949f62acbaf870bab46391a100c0470d1262acb5989030a4a17cc310975f0bf603e42fe8033006a241c618908d07f21c2c00790af162a2cec5278fd32519011e1008047108a578c48140479faa611c75285d1115e5fcc10095e3008d3a961008ea51fba0bb44834ea5840207ec10087851d4a26ecc1f8e33883624040b885fb1c664df2752c2010f0a3a943bb88b1072a60fc20d890123293a961008eb1006e1a2c48381710bf64df42208efa8f0b240c482868b083508063c282012fe63b44418977329660b1c52a87770efa2cec75285d11a425b243148547292e1eb459a8b15159a2bfc59992a715cd3a963c282011da25dcc418982929660b1c7528a549df7227c1798ee7966a2ac45968acd1b722bfa752c77d0eee3ac45968b3515622c545668aff2b2a) (ReplayFast.packedGroup 6 0x13dc36551318a3e14ac364512b810a0e442e8942901ed433e17582c3058e0f0a835d0cb006a0b24835887aa1973d548358884945b153c5b649a991c62384158c6391459065e0cb82b1051607f44d482de8d131b8c3b68bd50d11405e7d08d192ea932a633d8ca89f4f170c93891772efd3da657e928f15c506ce0d9889d17aa1d3441b8793222e00da756c0470f5606dc0d293e3006a00c4a264e378b421694346868f00ae003401b883b1ed113a63728c770e3e07840ec84e927d138bec40948897ff529c2d44675808e1a0c2cd8ef082cf2d3c2298b82808f011c0b38675009a38bc4819875008e01340b3867525fe395c17296d92a9644ac71b8ead0eda2ffa756c04702ce19d40268e571672059c02382e50cea0134b6c954b1656433cae78b152b962cdc5968aff166622ac17e86d11c6725d452196f49b932bfc5668ab106fa33ae57f8b3315620bf49ab4c6585ca2c525ffc8bb0bf52fbe3eb8dc910f92a1641d8fa694071dbc34f478b951e3eaa345caaf1eda2b92342c7c7234d082637194ca82cf011c0b3804d245a20cc48191a317dd059e02381670d0a240c48382d518ca00dc17293fc82cf059c0238209009a38bc3c580370d16395cbaf478ba89220fc163975f0ee22952104c04704121e2c0268e2f202d1e2e3458eac8413011c0268209150a011c02682091656280c48389030ffa20fc20d8e3726c22ffc5f186310c5e56e45438ceb2a2a0fac47197590f5a0bcc2fd84a90f162cdc5968b151666153446486d12d611e2eab78b25171a2dfc46486d112fa297c3c54ceb808e013441f8e2f1c65333e9528b5a9407011c02682090d1658bc20d929b14062a1e59688ab15fd280e5958b2d166e2c5457f8b3916661b4417e88c90a9a25d452192c48413011c17241678412011c0268e7914060824023804d1cae333c023804d0dc61db40b38bd5150e30cc8988f6e999f4c1401b8047009a333c501876d11761b8c10485f30bf64dbc2ce810b19d6009a543c04705ca432c0264a03999e011c026820926ba280c41495a30ffa0b945438047009a08249ae8a031052333cad19366a71b1dd46d85387ad1e5d629bcc43d09092a1e2fe911709522a1a9b3c7fd05ca572c63e90e7969a2d2c5a2917526cd280e48584190066011c0268a0321cd4d9e3b18fd8999f011c0268209120e4d740b88ccf26c31db437190e30c3e17d44e689e4999f0824483935d02e21064023804d120620cc3fe8ccf1cae0b949828ed71c6617ec5f184a907d6238c3d68a8798fa2d2458b8b4b168a45d44648763150e4a4a9aec047009a08246679305006d2ffe47088e517fe56429abcb2d166e22ac83886d113bd4d164d685948ed71b8c3b5874aa67b04dca4452db96624b6c59c4c6582ea05c48dd8c64a67731c465f96f10acd49f68c1971f24f907e640581f8a67306c410a53378d9a2862997c7190b1a1672996c6ef15054c766068fdc83f307e497b5075861241d2988c20b1d8941d60569074a61b113c5e7530b9686114c5b753058412011c02692ff907e240a97ecc0719b54b6e9b08b32a58b49d45995193966e4cf457f46f985fa1be232dc65b23254afe46486d11d3d1a26371944a84131a2c34480370412011c02691a32459369e37587751b4d468e023804d0dd620ec344868505a20b348d1938d0f5508263448047041220c402694b30ee20b1c52a52af8c225d4a94fcb152ff62b9a104c04725364a7c3428689009a0824699529fa5364a7c59c52a591562c3a94fcb37008e0134342868905ca4a7c9529295162a2cb4464854d16662bfc22986d10f5e4ab617e88ab0a114a9e83b8b32a54b08247f78b2d0a9a4dfc58a8ae7159a2ccc57f88c91156176a94fc04716554a6e023804d0d161a243b686e32002512294ac385061251c2104c775041149ee17982f506ea2c2a931cb7316de2bbc83b8ad4a2eb45d45a54efb91ca3bec470525996e22d0ca178b52a4a700c401a94cd0dd64002907c07b0afd46ee8dd85faa3eb09ec144420d882e08341898374a3c733248cd8752a3831f0436792bf11a9014e029800ca377148421e937ca34b62440b8890aa32b104cbfa51898dc6227a7c3cf871641461657a8af71e5a2be28c0c6e50b1945ce8b985f4a2a32d4c71e8b6ea29b1b64b6a50dda2ee118c3d384f321b9443e0f68cdaa1bb0b0c43f507587060dba7dbc53d0ffe217a7c9c01701d9075e37481d70e353e1e57983d317113bee76d91ba97ff0aa4b9349d793ae2392543d8a310bd22ee3718c1f1d4e1c6489d8bd68f731c44000473fa87a2cea104c83f04121d347c987508c535ba458e45df8dc607ee22e95252f41059e3768166808f011c3428c3726ce517a043d3fb09a24df40119368808f011c7db80870dd620cc0fd86290d121a2c2ef80372bfa58d481380c90f4918a641986eb299a432c9b9848523461d2caba82d12389177e04381fb008e2fac41986eb0d121a2c543873f0afe5b74029910e83f7011c5f58d9123c60c6477d800d17de5fb2043cfb7008e22ec0fd86e30eda227c04385df08ba18a4865937d2bfa368402c874f00622ffc98b46298d121a2c6d045df8b1a1c74a168331035a15fc029831a810f011c371889f0eda396cc08977b0632003422e858d0e3a1c64836942d047a3d842bf91eb2276021a0fdcfb7008e177c54285df03f6)) (q (ReplayFast.packedGroup 6 0xe646c98771176e2ac45998aff159a2cf45958b2f162a22947e6854f05fa114c39f8f2b093a14d63688b368a633b94095955f1e4e14c49f58b3b167a04ac7948d450ee22edc5588b3315fe2b345958b2f114a16ec329854f0e7e127459b86d1280a14d440c8a93151a205c08d8c691e72250a39fc46b00221d9c2298e8c8a633c9c3b8812b2abe35147728bb714720b9429891fb234e2a4c39f51a79676469c58a51fb8dd6562a8d3cb3d165626fc5048a4729ae2ac45998aff159a16ec45282fd06fa0d4c049876708a643147f492e50ace01ac2a892368a6314c479350d196864c2c9b385669ebb2d147438b489b0734345508d8287330c2c93483e511c632e4b47813f07312fce6bf837716622ac4a6b8b15200e2bfc59e8b2d19d60bf424e846b17e53c9e0958b309dcb1dc468f812b1b931dc41cf412badb604aa69ecb5515a22c0c863876727fd0d5e331914a82571dc48578db106ae002c3768d47087a04ac410874d042a09fc3d5412b8ee250248578db106ae002c3768d3d1dc222bc2e68d4502562c4cbbd8ee49a7b1dc4414874d042a0b44a258bb11211345686880471de904ae3b888af0b9a42bc09582e51a2a50245958d4511d6535caad88b106ee20ae6e48b148257351467b8d450ee23454a0490af1b6222bc2e6835700161bb46a3846b084e2bfc2d58ef5025623ac7708b2b1666556c4158a13165a3ae48a58663156d20ae2298a4518e247ec97194d10c36182456994c9246e1c0a095cac315be2c445a68b5d1702524c0088eb90ece04ac251469b95624d5c59943578ee236c4a04869b06ae20ac377933090571dc46a290af1b625024457869b06ae20ac41487fd11620cf41988339261e06f424e83770b9a16ac68a81e51a8e0094b3282a70d9a627444296db17621aeca9585f31dea20b469e929b1eba2c7c5658b270ece114c7488609163534f61e483c302e24792416c3f90786535a415c74b0ea21bbc10a92ef058a0a9c43e469b890a51d401a943486af1dc445785cd0b5636c485794091a2a351424e94691a8e1b3444e96db06ae0b9477a8d3d1dc254ac79387fd105620b434d8c73049a0fe40ba800d00b6017494d937d293e2814634948915c22e0c7cd8767234d4df6a64946ea5373b845808b3f169e3c1c5a0921f18a6522234dd0a32ed60d1ca3c89cd245205cc34d4f278ea2085416282d105963c9cbd34d3d8ee220a476882150ea10d5e3b890af2db60d5c4148903120a1d4434082d108350d5e3b890af1b6251a46a3889d0d9a12744588377115e17342d594091a2a35141ab83cd068e017469e8b2b1ebb535caea8dc9965a15346754d3d963e2c5c5658b27164655ac3db946a86af2c546a28771281236c445785cd093a42bc68a88b106ee0d5c07c8dc91eba1d4410a8035058a34f45d8937d1deb3bd494d8b3e9ebb20ac4168b2b253600dc33b937c9b93535caea8dc89dcb57540b38ae121a22e445948b831f361d9c17e94f086af2bfca6b95d51dc20d5c0f6874f0d9a3b940b38ae121a22ca45c18f9b0ece3d72772d5d51dc22cb458a8b2b1dca0bf42a695d0a9af543458a4357aa560d5c4de89c930862c521abcfc72d120d5a7cdcf9b172d5226a4488fea9932d8c5b587b716cd52c67b58b50a93f47b42b5949388a62e02a37cb511dea51baa44c663165951be5b18b4115a651bc5b3547b88a6245aa3cc3472cba0f84a38c5451e0551be368946b88a61d9c48b5469861a55126a2c6951a8950d6415948c9deb4a6c77a4d45a86a1b8c3b890af1b6222c46a284371a6e0cc444f5461967651463048b2aa89b54347e3544b89c234f26a2c6e31a8a1daaa1bc03505d550d63719678a86719f42e385a281b34cfc06c4dfb8efa31b26d7c0db19e600cc6b840a1871641ec05080b11bf60c4c293841f1b5d50c69f58b9725a223d2a15d1c71629509642793550789504e31a89d69b072a4c51088b91f12180c2aa85e30bc222e474188d909b6049ca1c47c39b06193461b809128265d542fe8e9b00ba1f0a64acb070ca62c123e1c7c3192a5092a09d4131525360e45c85c31b0601742bd85fd202d3f0e2bd857d09f2118c00484371f8602eca14c1770b41360e6c18fa1154226cc59d9425a6fe2b9c19383d316294f362d285a102ee4f32a0fc07b001950569f38d70a82726fc3e153f38b864fcaa03cb332e8e36529fec5fd24e14fee46088c316cd09ae18b826a81b7170c06d53f98b863ffc4598ea50ef61dd41c7838927e74f249f980db81b630da9f9c5c3279a4f9e019817719e6517a9e6cd71017615ec004863d08c54f262be94b1009e00249dfcc372e7a16929dac09b115616d490b479b8ba21e6a4a3cb6d27d6251a9d8c8e50fc239429d7c9e71a12492a9d6c5cd115d4ea60f08026a73f06a4817447388de11cc5d34f299e522dac5bb85ff16994d9e7c085bd15714d7647188e107ce394217cc29105f21f3c36f8a1884930c241c580830ba24c6c45a823f04920db49ae80f6a6c31bac3ba8d7aa6bb61b42f75305983e134297fc1770d254b0e55088f8a54b227422146938d26011c34c464389fa190a75ad29b1d6a15a294dc54f0a9a2d4275acf290bfe2daa30eceb516bd138e00480c28397291496181c303962a3c3688e87143a138c18f83db143224dc67e861ca34f2e0c8688b4f02ce58f448b51a391c2) (ReplayFast.packedGroup 6 0x30d618e8b331656072461a4bd98f4e2f6444084410a86133aa11d2e112f94e1eb0d89050a56241a27dc4fb0af1490e01a84228dc32d045a58b011e0e230c403900287cb15e42bd84fb173106ae1f288e50dc206ac02390978c560222370c3e511c6239427e91f70616001c9219097004e1b840289422a48700840a4923e83570f9447188e509fa47dc1859243053a3a5c0139387029206ac91f48fd87f223ee47e888711f533d667a8de2a86b347470e8b56a80b50146f15429a76a2bfaa0cc5ff2116501667a8ec2a3ef0c2c1f288e311ca316464f87ef027e5a3c0ec8d4890bb2ac459585bd071e2b34008838515fe0ddc1ae8b2d1426285c50d809b148a24a44f6896901aa0174a0283e5061647dc0de885d16720e643f188e290bb1da411c823503ea2cd48c48b3308a62174864540586ba286c4e28a13148a2ac457f8b2d013622ac5958b1505fa317c8388355167a0fe40fa8905120e2cd441e883f105220cc01b8b392dea1a049ffc5d518b94ab655d8ab5156e2acc5568aaf08a6232c9565275961a49d458453f78e265c02993c9130f823c2a121cbb70bde4c9c12180169e273c4c5a2451199e2206c2888736a33f231c8cf51358fb21b9489a476f8ede1b8c3a753b1a7624d729dbc92f12ee1aaa97bc5ff0a9e31e242bc99314a208c442b92f6a7632f849d8493d85ee1554081809500be089c49e89b69d1f229c7478736a007228c90f8663200538ee2aa88c30cc638ea9d7c1c91bf14df65198a0924dd4d5e17a8d8e9bd307d41bc82f5013637a46e89308a66315542ed53298102062c07745578aae1b7450c52ef8afa13e474d52bd861250622f8ca550be2523294dc0af01564eda891c59f02ee304a4f1cedb0c8511ee2ff854f1bde3e049c6884d1a661c8c2c1912317062aec56b853d118624443298011211628cc5188a35141239bc4fe8e45214212942f0844f088e142c23d89e313e612e483f87b5179a01ac2b451238bfe153c6f78f8108a6448c2b38ac518e22444329895aa3f7084467251238b7617fc2a78d3f08a614f42b38a0b18e227b451890a115c2244439fc6531bc50cbe6bf832f070a1cfa65dc4530ece16ec29e8cbb24e93ed6184830d1ab6529ca1445ef87220c24703906902d617ba6a5c7750612521ca4c8d7a94cb1b8c8138955a7ee1d3a3e7cb9f0902082c3b786e317aa4c449e7800d06263b747da8d4a8bcf1b04364850d828a0632272c3891ec509a64e6814b0de209a217cc9cd02961bc438f826989f210e4134802680e311742bf89cd0e3d00fe5478c71117a153c8f788d50ace0a5409884e51266248400f895514ca31c42a7856709ca22f44fe8453088e1f3c17c8071007e00f450c87830bcd0be6638856709ca43bc17c8914800722f4001803d0bce00b428684b8a13719643278b13008e2c127cdce9b0afa117c3234f859c7e1a54bbd800d08ba13a48864daf8b8649c42bd80db1b5e35c434385a09ebb4ebc6ee4d839172201c489875d0b66249c32c88951c7535f63dc8c66924f4af468248919d06249c84d45858b0a3e12298c5cd231901f60958b3100fa14c43268e57167917c62a3802505d514c603e8b3d0a620cbc6a28771008e17c44488b5116c63efc7438b6691231dc46a2832f0a6217c445785ab10523c2c3d6887d10f614bc3548a3113fa22442a78d7d1a2e1bac916822109c24a026bec8cd1eba3ffc8918b58912322f42f084a91ba650f22f8c8af0b56011c5498a09165a3ffc5998b2f1afa2caa298c5311afe0e44558453180fa35fc1c2832f1a8a1dc42da8b3d15fe011c41488ab013614c459792170d52284c2978a8f10f61eb4785453194622a3c5198d0d0b6a23345088fb9276a224423588d5093a3e6c02394c88677008432343379ef259e203ec12b166235141978d7f070a0e3c46688eb0a6247ec19b839106760c7403e929b15622ccc59788cd0ca62cdc566978f19ee3a1c2df87671526360c5968a470b8617c219dc33b23f53a2e9da8aba866f5dec376830b2a8a003419b807d1d1655528fdcd7f071e0e1446688eb0a6222e41bb812b166247ec9778b14a3f70cbc6a2877111aa50f43d6849d0dd620848fd843d0f454bbe47594d711722a345478c6919aa565447594d711722cb457f85c30d594b965468c691f41097e12f83a4a56f2e5c3298b6aa5371bacbbd5237835233928d3c8a32651360e2aa8b3b15622bfc6c18a10a2472d547438b5c9dcb2cbc5988ea98c062cea6fecb5316ba180c5a8432f865e364e1c28d7e99cb2a0c0278ce49a8f0e3c6bf43378616227c1ce974522ee4ada197c9bb0bfa04aca27832f16762cc40238f34865f17f46c9832f0ee215ec2bc946900fa00343769236865f04ac2fe8d93289e557c197833716762cc459e8dfd0b86174445c8ab115fe2b34596837d0136196419d8fa1162a293e55089bf18bd0cee1859122866f364c2e187710bfa351419d800b0dda351c21b857f066e227a19dc5fd06761bbc0f2802508c6293a19dd02f25de06a414f82a71d52351a197c12b1a8a1dc4458833b065e469c772924f0e1a002c91bc4371a8d3b9677280252cca30828d3cd930bfa15fa793cf3516753b9678184f318424aa427082ea9b2704ac79388170a62364c51c4e8d9cde428251ccb2b0bfe2cba40bc5fd008e513c794473f9dca14c466285ab1a8a))) (q (q (ReplayFast.packedGroup 6 0x2c4c5b68b4f0d9e0bd4a8a43f5aabe564c1fc841f1f922cc459d8f3524762374aad8b8315f62e2c5898a930d9e0bd44a34341906a3d6a11dc30b04762fac1a0423b861600d413a82bd0786103416a843107ea0d1c1a18d91113e08ec0f282a70de2170c0128fc505ca133a11dc0350616364444f85a503ca0a9c378823b004a133c7e243f586160af40288f7907e90d061858f4b06820d0c98783c3079205c434180369e970c2c1c28f4b261e09dc1a3889f0de2003402883c52bee00dc9638eb2abef00cc9a884229e970f0c1e495b902e24d4401b468380a204ec851811d0b861a0c2c48f4aabeb0b945a18b6128c7153c91852819206241476892809ed716442ca864f1ed547a627c857ca1ff10348f4504197be18f493440f38ba20e4404180f2975f1a0c343859b173643fc01b49f5a082492a4cfcbaf28c50126367844d08aa294c2a788c311423ba44038a1f12fa23d40cf8a9f13fa250401685e10092142c48e899f13ea12e43d7977d185227c41315555aaaa2d0aaf1cb43163a2dc458382fd1ea5481e2c1951116fe2dec55d8b7d161211d45d5809b240d1cee4d485d31206241cc3988390a3e3b6c71386c7139a18e439d41f9915207e2191ca47141225f462083230ad9577e5c3940516f5574e7618b7eab730f241e1817108454df65968b31167247c67fb8b349b83201c92649e585ca19040d585fd1b8247c494b877d26963bd4595937d16c22bbc5838b5305ea2f9c455839320862dc492c8a2b14262dbc8cf89e516e54df659582e50bfa19040d58dc123e24d2c94b937d28332cb45738aff1e662ac29bed71723e14d2e595833521624a5c5988ae7165e2bfc5588b3d05ea153c93788c3114a2814507897513723db41e688e30fa61f8c67b51f1a3e24d2c1c48afea6972cc4172934b21622cac8f88dc10bfa3be49be8aff0c4e50629bed6a326fa2ccaa0ccec91cfd4df69be8b2f28322ce29becac1280a2ada9a5d1f1165637042fe934b160e2d4c1c4955720862dbc5158b70a6974d2c3ba9043115e0e4c2ea534b966a57a41728ef523e22cac6e086410bfa2cb4515934b1666555c587534b9ad24d2c50b8b33180e1dec4f295b4a3e32cac6e082e50bfa47c49be90b12bd23bd485883931df22ccc22994d1140a34245968d6916694df68f88b2b05ca19040d585fd2b722cc45588ae706964c2c8438a0f137250f41e688e30f5a2cd4ae88a4918b22cca67accf5210d47c63ba9043115e0e4c9be85d497cf2bbc5a98ab91ade2f9c8f8537d85ca19048218393165637040d585fd2b825a8c5978b3915ce2cc4558937d1bc557066688c111f83334448394491f81474e53986a89b832cac32682e50c8206ac2fe95c1120639fc48382d5082a00dc41e8c0d1072474c5988ef51fc25744ae98dc1156e193c55a4dc19dea5fdcaf48dc11fc5574eb158a04a3a756e485891d32617153c59751d3a61624ac57391d32ba22cc28e9cab7155a2af48e98abeaba32cd45978aff166e22a4ae7c6d705ea231c39351d385ea22a48e9530b95ce4c2cae5d0871561570659e906585ca4192985c5690ace01b498597f7157156e62d590a526cd56cea178aeaab57243c32993a2ab5318b4026547f8b9a51fc2bd910d283d081e17a8206ab4f54acbc95431a8622e22ad0cd0d14123bd4af492591d6a5c42acccacf168a2d1c367875b0dfd505e5a78b43168245d499a525fa78633848f640df86120e14901803102ea085c97a404f9fe60c24b0894172406037c02796df2596497c22e871ca82f1b8c69b94170e3547e62a785bd23da159c971806b00c247e2acac2772ffd5626301903b1e15560ea4180311735560601b820f04e620dc16b55758dda1204ab5c5a10cf2448e2d291230b4151fe9fa947e99571c6c38c81e1195555a604286370af53ed637191891c7e3ed2a9fc037042a56a2153c2a703c93ed67da953eaacb5ce45ca556397062dbc3298b62aab72d7c2328b5caab339c446b5555a2ea1aa2aa9d4a70ea63acc66455518e9a2f54423553f861a584a759c1791d651cee76d873b0fe954f608585f8aa771824a68477384161dcc0945537969e2b845628afb19120dfcc0a4de780da16f40e4837905ea379c63590b49ea3174c6624ca19942132c34185f3027e20d43758f5114f2616c5da813682531bac0945535918a232c5af804716a138d636886cf157e5b6455e4bf39f9a23aca6b8ebf1f922ccc5968b2b17e62bfc9cb8b3516621b3c71a4bf391d63bd43b88bf2aa432ad45688b3f24622d52a82d6dd2a0a17e2834cb1905fa2c0a1c1c38320d1547e3298f390d8353c4930450d8a1a1b02a8ec1a9042954562a79374aa274864629921eaa1b2314465950b967a540e0238b2ea9ff3a543d5531196762caca30854f20764f0a3e7d3110f9e082c5cf8c3102ea0dc4a7ec48114fd1e0e3018895111e2a3c4fe931f0f061782a7cd42d304153c647a82c111f153b63b887750055539629e89130c063f62a64c31d0b8e22bc45994998eea0e52a3cc5552be54d3e01b867f269d51be9ae8c9f0c760fa4472546b8cc654827a7c71b0e3208f42b884f91e9d279637287d911c21c6427c89e4a18b42241e6943d136e24ac4da8bf500da157c22990c50b7a37ac2fe856b0eaa1d8c97594092add50f67b68afe9bd7114c86285bd0bfa15ac47088951bd5) (ReplayFast.packedGroup 6 0x1f4c3f58be31d2e1f8c6a881b713ca325449288b107124dfcb8b83770bfa23ac19a8caf1a2a0c6452a88291d62544450c897f142624acb1c835d0c9a241c1fc869a94ab24140bc8902863300dc3498831120506de54e8caf066a0c6449288af0b5622c431c87eb1d2e1f8c3e98d51139a17f465c87ad0baa0e2c52a8831006e06dc5858b0916024e0458141b7866a54443f18e970bfa5b5c5f182f518aa06dc5a38b4507ea2b3a0dbd51111d6345475885fd036e241c20a8c9518b63cac2298fe2836f19340bc81b718b532be7ab8c0c98b754447c88eb1192a28646578a131a7a50bc59a4c559d2e0fe448287fd256106de09f9251078a06dc13d4a9d8c721f4c3f183191d62249445785ab0fd63a5c5f18d510bfa1eb44478f9118b6172c7e48d312dae2cac9fd8a9d05ea53acbdb4a9d96162a74583488f8c721f4c3f18925115e22c41bb87eb1d2e32e409f8be31aa227342fe87ad201257ac7c88c5511322ccc98c888f06220f141e48e770372478298ccb7316c23adc5a14c558b56322462a8311078a0f241fc825716664c645778ad52bea2ae298cd4230ca64c62a11cb6514922d0298cd319168e508c5a4531994922cd2669cab118f348c45664c558b5632545988b3318f22b9c59582f718a931e65908a49162d0c6649288b10c7232e409f87eb1d2e1f8c3e989cd063240246698c7911322ccc848cacd15ce403e17b8b1724622aba63cc6390fa61fac4e68cb9027e22c418c8cd3201224941bb8c789a7305e448240b381660032183c30716f2228c5a94307a01e0c1c56688a315d64c6455a4307860e2bea63cc7eb1d2e2f8c3f187d31aa217f43d68c7899a70c441e2840f079247841b0948f03721d3263ccb311666223e5668c95111e31e4573488f91122254368888f169131e63b381c90dfe29344dc989e8633249445886391972051409f87eb1d2e2f8c3f187d31aa217f418c8394911f315457a8ac7111e2bb262acc5515b62aa4368872698ab072463c8ab7157e223e36887670a2d0c6645785ab1162172c0728ef5212222741798cd31cb60c644aa800d08d611fc52a87fd1052523c7e48ee10d2205ec1fc8d31111e4fec350488f911e31548634d3195c22e0c5a78b911a7234c2848d091113e1bbc6e7800c99a72274be98cd3205e1d2c1699316924b22bc45883770c721fac74b8be30fc61f4c6a88cb9070a06ac4dd8d1f124a0cd42ea4c95a8b62c8c4658b66924b16ac2fe832f21a23254179968f037a3e447588b2b124a2cca868d30b165528b65168b4e992b564c75895d529ae25fc44d892b138a434459e962b0ca63254aca8b64ac57564c75895d5167a25f455094d711fe2cac80d98beac3f26b41ae54239182204447f97210d7d432e1c783429f273e4c2ea4a0d96ae198c5b2402f805e2d8a442d423166918e647088e3029622bc31c80270542221435d8c208c73052c01286390c7a13d478189e513760fba3f1c7770fc6283445888e111c6052c150802709f213d465182451e0528363f18777110a22bc47086bb141a308262cd0cb18b21c6ab0ed4dd2335169e33d89030e82169a9d2d40f004605149d2561781f20f1a0cfc6db1432067c39a561588a62aca4aac9550e95584e0fa8c028c87239432188e2ac233a3439d42b1a4ce0ac484455ffa6a24d347504dd181360df45088dd118bd43c632686632a962bb23efc7df05f13fde3278ff694071b8c1c781df1406095415190f0a7ef4fdc63b55fba4ba340aafbc481299543c60ef90f0883713a40d5841b120556565f88ad2aab7002c374974ca4f349e42f053718956227a399c7331669307eb948c1f144d47de9a4890302f21a4a5ffc77b1b61106e48382d508360e149c39371108a1b8c34a8e3f17fd106e16a88b10eda624420d906b8956397a823c8e1208e238a62cd06b053e0baa50ad51507d60fb464f8e5111c113a68fb87d924ce316450a814b09d1545647188e50fde394203cc07900193a3633f8e8ca68b1b8c8368a651b0e11fcafe52438722174c8a74a9b9d0a2a6c83f51a7920e2414c4889a98a561a4a389d225070a42bc4d493230e261dfa8b0c777215d44de32c8091234d40d637287d1206944d63bd8015226d0be637287d918b223840a58027054a0be48b050338dca1ea4b948a7517be279481950518dd61db4bf289810fb206ac5ef871911ce58644f291329f8f1dd412547df8fbe238460b84f922693a36340803697b73a345194bd78eda2f5a309c613057a06dc5ed4cd3890a51d46694f5b8a4e05dc01b4f4ba68a25fa68cc00b0dde40ba689c6e50e321c6cb948a7513bf289c29287a4928f1b946c88d0320da0c647b248f78bbe41b22b2cbd50e9e40bcafe8564904b40ec46a46418066490a1fac37905ea37d46898bf087e30c2c1e440eb904620843e98f470fae1f443c98827104a00dc1f883f502d605e40b8886f10d61e5420e95950792087418585fb0a0e22c445788dd072a174c2e880eb0c82053246ec393002a093a436c2fd13be3f1a1fad05107ea103c58a43f596762cf42078f7b02d605e443687fd0f5a0fe41fa86832abe48a436493f50b8e4ac2341c8f71a3247fa1fac86b215d0fc60b5817910d61ff43d689cd2b2248a41fa840f215e0fc21fac3cd167623749f583f92abe0fd4794868291bb0f8c20e4683ab2648ec5c18afb1716)) (q (ReplayFast.packedGroup 6 0x301c49489bd148a1b3c5668aff03ea4f5c0e48379046a124c4d842018fc62ccc596805b0ee22cd457f805b0efa1dc400b87e92a22080449c85d10c7211d436793d7159918e631c8a57135a11d49f885991662024431a93291972238249cc05b0ee254443f4877d0eaa1f8c77a893924da260c59f8b45159e2d1c580971103ea11d497e8a1693071f8c599893924d217f402d926d2bd20e5c3f48ef50ee21df4466845329a22814684955d130635a4ad9828d15a1260e02d8771166924e63f4805b0ee21f8c5958ef516664dfca888b35165a24962d786cf08ea28ac74f85fd25d632523f4c05b0ee25fcc026420180b61df41ca88b300b61dc43be87e30fd21754936820091271b3c773484b95c62b24580923115590c1e1838b048fd3016c3b8877d0fc6173440c937f0fd24e1c18c8a5510463ac477347e98b561fa45974819a082357a3f4d1c915fe2cf45668b2d0aaa3744558468b965a18e62aa8b2e860f2d8c5698aed156e379c5a04305aa422baa15bc3ff20e105665738acd165a2c5417b8c34814700cc018884a80b70adc45788b1014618e402d944f24d21eb40ac83050ba6172c1c58b3d0fc64e1c18c8a550ffa20a495843058fc60e541828d150baa3224880888f2ee63f72182c7e30b8e0cd49f74159856e22bc051805b289e49a43f181590b8e2cc42e58b33159a2ac45738b2b162a0bdc353415991620ddc02d88e5079a513c05186390fa61f8c15b889311d622bc65c813d24d21fa43d683050ba60e2c599937f0a6a0c1c0ac8ef4860f23ac7708acd16561d9cabc4305860e22c41bb805b11ca0f34a2780a30c721f4c3f182b7112622bc2d592690f5a029c2ea868b16660ddc77a830512491a2e15b88af0d161752182c6d1111a24e44af8767201e2ba45728aab21e2114c18183050dfa290c6348d0911fe4b5c8ef915d10322e9a183c8eb056e22c41bb88af014618e465c805b11ca04f41e6944f24d21fa43e987e329ae2ccc80483070b8e1a2c77a90911249257e56582f7158d24963f58aa9159e2b449ed8ac68fd72ac4573923116551a2e15b86391972016c472813d24d21fa43e9954b009a4e545d88673289617e437684d0860f2ccc47585d5159a0c1c59780630bf217d429184d10d0e1bb46aa430795622b9ca318b2a856f22bc45880a30c72016c47283cd289e49a43e987e32fe6170c18380a300b6513c4588639115e17441ca834b0b9a170cbf983770fd61f4c3d687e3056e2d8c7f18b5517062a242aa977305d632bc2f887fd10523ac47c8927716f50adebf9868b056e2aa45698ad515c22b4432785552ee60bac65785f10ffa20a47c8927715b10adebf9944f056e2bec5768aeb15de3f8455597730aaa1d9c1758caf0be21ff4414927715e50adebf988e5079a49a40e482b71d2626d45fa87670dfd0ade5948b19163a2c6c15b97730dfe0bac5218caf1a1217c4925882916411a2e3668eb10da22e44bb988291cae08842f8430786ee2b345738b33165a07244518b2f166e2c542aa86d1253e26bc74942b78ece2b2a051d2970c72016c4728ea3289e49a43f487e314225c5c3f1805b24d218e465c88e5252e513c051868b0fa61fa409e815917e50a16595854f16c9073651c8b30833b44641ce415980c617e42fa852309a21bb46b940a3814622bc02d92690b8e173477a954b0cee01343398bb1291e34b401b40a38c72016c93492970d161f4c45788b106ee5c5c3f180a30b8e5754a6b81b6814718e465c805b11ca49a494b868b0fa6575445785ab11620ddcb8b944f043e0f3409087ad0fc624942ea8583167a2bfc4528cf71666315439194d726fe25f444d897f12e6272c4dc89c512562fd457f8b31060e0d4c1a883a7074a010c0ac819d056e07f44c5898f12da260c4af8a2501462cac54e926f050a073262ad37f2b2601345988b2b12fe24ac22985670a1217fc3ac8b64953b114c38149258c72016c4729269252e513c75187e90fc62842345c8af0b5622c41bb971700b6513c93492970c7232e447281431d460f343f487d30fc624943458a118afe493c9548d72924b24949148902924b3a345d88eca911f52cc34dce8d120d1a2e47583351a2a011c64a938726fe1f8c18c8a5510523ac4a88889b12fe26e44d68b2b0d160fe45588907287a19345758a1115c51a2e64a81b6860f2bf43458b16836f33ac58a405b8c721fac3e987e31aa23a5c0db886f00b60cd4482890314aa0b1c34982eb13ca4a5c9c3405b8c721fac74b8be30fc61f4c6a8869b00b6279494b89252e2e2a7202dc7e30c721f4c3f58d5117c61a6c74b81b7139a1eb402d8307124a17f444788af2a4e3ac47e48ef51a622db45c888c718a934c67588ef527f6315650c8a130b56614c4b98bf518aa5ea4acc4c558b56406a447c2f3219e4dfa183c88f00b71f8c31c87d30fd635445f1869b1d2e3bd40db886f1972052409f85fd1afe331419795e906ee0bac16382c5058613843a892510d9a227437682bb08d6325402d8dcf01222a0459983071e96315262dd0e915e131565758b3f16a62ad486387268d37249431c87eb1d2e2f8c3f187d31aa24d2c45785cb124a22c40db86390fd60bac1ca803500620b1c44794b7073a13820dbc6390fd63a5c5f187e30fa635444588925036e5c5c4f283890d362fce9a58a9d95ce2fcc59e469b8c72) (q (ReplayFast.packedGroup 6 0x1a9c036888b16664054837856a8733010459c835f06120c3ca5389550eda4f74b7a435f8dc61bacb7a422596763dec5958b312abe4aba100c4b32889069e375922d106639e40bc8693270e3ebc2938dac80b7069c020c201044a010402d8cc30b862caa02dc3990402010485c822500b61dc43f18b2b0b8622cc1af93c88b0f2abc2df8b1c8733089440c8b2a8083080411285870fd2016c3b8877d0eaa1f8c447926d073249a440c8b432bd22ba45a28b41159e2d1c59f864f2496072436784751caa284c3fe8a450082411c0128c1709ea220417582c32ee61e9cc5e488f962a089459587e9165e016c3b88d8b00b61dc459a87e300b61dc42c388cb1a022cb41008fe50eaa2494bb9888f12be0c64606864d131e35a44d68b330d9e2b9c4d8c2f712fd263e2d585b72009257ebb9888f08ea295420c87fd1046241c758864d1caa49dc2d98ab8911f44047ee888e924b1f8c02d87710b0e3404596847504023f943aa8b3d124a18d42e692eb1d6240142db946b166d249649285b30b6e2ae2492d2e914262ccc367901915cd205e23a8bbd1ad10806492881704022cb219acad30cc62b82100c7e9165e249402d877d0fc6005c19a881723b2080432686630c9e2cf459889030c6a6122492c2251655205e512833580b61dc419a8b348f77170c4c743358f7634043dd81ab044a161c3f4805b0efa1f8c5a28b41159e2c045598b1725221b3c454837d11960bf46dc886d167e0cd44c147bb844a161c3f4805b0ee21df43aa87e30f76205c40c8b41159e2d1c5808ab315d25ea494886cf11520dfc00882f5046a32dc4c98f07197e286419a88c32a6d205e11287e900b61dc43f18817168e4fcc1008a0d13622e2a40bd37f0f7608942c387e900b61df43aa86cf102e2d045678b0115662ba458b97a9252222a41bf80111196306240bc05b0ee21f8c9f987bb0d9e4dfc3be8ee68f77089402d87710efa1f8c5788ad716f62d145848abb27e622a46f48b54892724945bd428d86de0db47bb8007042d08962af85870fd2016c3b887e3051a0cd411287bb092654449c389b12db6205c9b38c3506322ccc52a84530ffa208c2b38c95140a3cac62290691c7a2cd2249c28d2ee62fcc14697730f76089419a855f0b0e1fa402d87710efa1d543f1864d1d1a17546618b35060a229c24947bb844a0a3419a855f0b0e016c3b8877d0eaa1f8c936839926ce175461a830511660e5473f84110c9a24143fe9272844b0a3419a805b0efa1f8c112926d07321eec100864d0fa7241c60684150631089614683350abe161c3f4805b0ee21df43f1895f13624894af48c35166a32243e98c952cae0892644c7e918ab238c6b29046844b08945964c358fd2016c3b887e30d9a3ac497587d3104641343d14225aee61d5459a8475186a1ff4481864d1d3e089457882f7163d30d63aa90370c9a2fce98e890693630cd42c387e900b61dc43aa87e304024dfc32689031a2e1ff47588c95165a57cc59a495f851a0cd42af85870fd2016c3b887550fc623cc40b895f2bd254449c3831914aa1ff44118eb1192a2ccc22985671e5641a450289b1188a38f45b249b18abe114caf18f2b0c9e40dc58582fd1641257ea6d944f072223cc19a87e900b61df4184977328ca0bac82384f5110220bc18c987320e91eee73f838b062210441b7817728cd0a363f48b2f0abe0a3402d87710efa1f8c4af8bf30f760e14184947726451eee14696db167a157c4af9367051a26c422981ab00b61dc43be8755159a2bfc59a8b150f762ac25f9c95f051a26c40d587e900b61dc45f9855f19865b6c2ea495f851a26c40d587e900b61dc46f7895f17e72bfc59a8b3d165a2c5417e86cf1f9a198c2d795d692bf016c3b8828d1bde26c42c387e90eaa330c91285ab1f922cf45f985ff12be2cb25f9cb7116a61b3c23a8a2b28d617f49338b7293631f8c599428d8fc60a34599492595e62b649188abc851b016c3be8acd0b0e157c146892521721faa492c28d0b0e1fa402d87710efa1f8c4d88925167926c65b18b5115a62d9457684532462072455b89b1244a290c5b08fc91a124fc2492c05b0ee2161c3f4877d0fc6249493692691f9217f4599855f2bd2114c2b38a05141634245fa863912be2d5c6f98aea92bf28ac59a492580b61dc4a9385870fd21df43aa87e3165a198c59982251669124e8768b33044b16bc6b48a17180e27b45098a4508ea114c367892519b6128c620822512bd0a3602d8771166a016c3b895930efa1d543f188cd16662b3457f8ae708a607d41bc8493289a0a322c3c7e90b0e434254ecb630a9e2d12544cad30a9e2b3a508cab30a9e2ada2c3c5871422170c3f1805b0ee23f9466193c9103222cc1afc0db06be357c44f8d65255128e65ab8e4b16b128463f4868a8b0f1fa402d877d002e1dc43aa87e3142217445128b2d23b215541008b6315a62bb45828b650b0e0de47444a258ba21f8c6f788b30402193461b85a101ba15ec2be863d2335284602d87710fc61df43f4898b165a34049f9498f8b4216949e681771ae215f24c5c899112a15545698ab7160a36e45b24983aa5a2d3a49cceb1192a286231ccad11ad22b62100c7e31666016c3b88b3500b61df43b88201066a564c466863915ce2b3457f81f506f2513458a828d10325faa31ccae700b61d543be84939382) (ReplayFast.packedGroup 6 0x32ec5654847911622942e4c84b16110aee698804d073a0aec02380892ec20aec2e487f58bf204f487145c980820aec2e48edb1d5e239a2e4c2bb1a62013402380891cca436415d80471a62022473285c8857723840208d31009a011c27882bb0eda1fd415488e48577211c87282bb260935562408f70908f1494423989d00620e746aa4d519c2a2e2a1f7c147054a0cfc1f74d31887e3b62696c10f0019320e6e688b4918f231c0238b3711822cf221fc047212e0b9476788e50ba22f7c21f8c829a270e4c82141198232241a680c3c9057a09ea422d4471d2e1fbc93540558622104473f89050a566244422941d059e0a241e583e900aa047267bca711c8a26fc78d8cf6996f2b9c17a8cb699ef282c51a85690d6201748ee4ceb80822ce265cc777115d32de5669165166d1f7e45787df0efd22463b48453112132be070940e91231f044484c9585b64c3485044ff8ef613fa645cf81210e159cb0a8aba975f2b0c5d78b4c99130634286d1310a3e143261ac18d185f05aca074c1b945a30665588bf395ce0dfc5664bbd95562af45628aaf114200aa5d7caf915be48c45c0418da81e4e940c64a2d96562ac42de844a93c7278c77d48c7966e231c5974a25956e145c55d49f1915e4744459498f9ce25d4a4b1ce0923dd257e79489599412249659595cb1661223e7c08b308fdb22f4a72444b96562ac4573844b165d1fa677d89e318a91ed61cc872f9aa613a627487de883716842d281771f061a5c29187a286631f641cc94091302106c39785c3116a340c19881ad00a62f748b38d128e5f1b943ec871913025f94b0c81ab2265106e37287d90e32260422e845b08725f940d5903287334fe43bd94090496106c1cc86e7002a1ed439787d913021c6422d843920651ed69fc8b2b27f2106c026930b0ef6502459893f908360134597877b04962ac420d83990dce1dec12580150e5e17fc57393f9009a555cae8472f8ef659f41c792bc8733106c397839916691cbe397877b27f21b944c08f6f1b0a5f921ccc7b52aae1cbc20d877b27f213fc9af839889ff1ba4a60439991d613fc02096a10fd23d8c3bd841b2aae1cbc9fc804d28120874006803500620b2c24386972c9653a41cc47e98836555c39793f9008201343bd940906ee08f461986e9043a4d7c006803500620b2c24386970b52592c04894e90fd91ed620d95570ae613fc39793f9009a1dec12587b5116208f461986e9043a4d7c86947b5ab262c4c5a78b6d158a28b45c88afb0bfe573a397c77b28121ed43978b308f6b092c0208389002a094ca4182c722064f3c006472f95fe1dec125841b0ae6206439787b526fe4fe402697e5192a1fa40de8c330d9a2ac45738b2f166a49bc2a788a912b120669cb8ae68fd34dfc5588ae725ee2cba1ccc04111d65a841cc45738ef6092c2b947b5a7f22caa397d3f90ef650244f2944689ff1deca048b308967194c4ae444f957a2d945b894b515e5106e9fc86e30836361422794c30019113e20d95c103564fe43bd940913ca1b8c1258041001612047b88e771ee6113c37190510fb2116c6ab8fbb09fd113e25988470066398220dc6e30ef64fe420d90271ee62e7cbf2872e88371deca048b3100824fe43bd824b0dc6120461981bd03be1ed42418e49002a560c1bb838926fe5f9420d844f313d106e020877b28121b8c3da8e492d4622bc617868f0835113e4d78c6900822cac9bf87fd16722ac45738b3725ee540c22747b5a7f21b8c3bd8481186608f4821439980822bfc1cc8b3d162a2a7c8118bac8e5f1ff40208b37096616843bd940916624fe40208b3907322a7c20d96a3089d12ce764950e889f2cf457f88a51b6e21643298089165d106e37b85c71662172c55885c31656010459c804712062cbc483841b15ce49bc5058a0f17ea26e42278b35202a0d7cae0934111622c540ba837705ee627c0de8c33090216a2227c5c30836241c481839913d2264c4b185c71662172c5588b2b0b56010459c8723089e4d24608952f0fbd113e3ae8723008e2cbc573926f141e26e4502806d0bfe153c29e850126a22cdcae886d72aae39fc94f8acd162a0044850837f1a6a4304252844f1aea05fc499872f127e0b6c11b439980822ce42e38b310b962ac42d58b2b18e227f44a08399009a2cd4597854f24de17fc57385691d8606ac0358b33162a5434259841b09d21934347868d166e17842f189f1006e1ffc08086bf055a1ed410044b3966217fc59c8b3d2d46194c4508ccc883701045ff841a873331c452285c71662010459c85cb15622cac391835f09660e64597926f0bfe2b9c7618b33202a556c3f1c89f0d4f0c2418794a712a90e662598acd1656010459c8a4506be171c0238089113e2cf4b518b1507320c341898f11014912ce5958041167229141af8c710b8e2cc42e5801515621a9c59784b3113d1a9e3ba8b2b24de17fc5738ec314062cca259c775148a010459c85cb002a2cac2598a03071e4e64184830f2dea2ebca53800d2c96322a259c04701121dd45958041167229141af85cb15622b9c03686a70966306caab97e5063619d402c85f489672cac0208b39148a31c42e584b315611a9e6388a4500822ce459594c309672ccc3b18dea8733011c0448b15043e0bcc5958041167229141af872318e2171c59885cb156216ac1cc8ae7014a))))) (q (q (q (ReplayFast.packedGroup 6 0x83c02685cf011614c2107c00b041e1a22045cc7702821f74b0197230fb61f4404585cd1c1315243654df385ca31dc08887dd285a17e42668deb97ba340a079c5830d3a193c07995489b9f22741b881b524051c26058838b002e1c242f795729b7302449844d2388ea1554503c8a90dae467c5034c6f8d8a1b2c33f85488f370204316857a81e7011c5b440c381060e442e880172256383c07981690f3637bc06191d9061e117c6378d2306891e6e07983910ba2383c0b4879b297e030a6afd1771abd361630195aa9abf362492787a28837191c27784fd0f4659c420d4d5185ea1b3c1bc875b275d14463ad81f5132626f45288a9f0462470cadb85112a8533fe9958411120e2414340867f260d33a62f185e1024a10ac5df4cdf8ba2016431591670102423a618c2f5039243325f1c6eb106648b4b6c8e79034e2954209953f0d26148c6154ba98eda40245d0cc5d2fee1db437185d11a3e2e469a290390ac90e762e888b281570e7439e80ab0b492c9619880589647002c2408a6482bb0e2c2e590791742120c5918179164a22740ae4b2390822c8a592c5cb1742120c83c817902ba30c418983152aa52c8ea53859f1db928ee0bc900093df17fc229876713dd288e2e58a99009a20ac2388ca11b4e00da50fc4710efd26ae0419066905b20b45b848738112173435e8470905b436c5bc470b848a5822382cb73170a249c5ac46318b8637ea238c245011201643f8882d08e21d54000804700b2319c5d995a3118e18c4382861d24e217f446a8a93152a2a345298e4518d21c2c5c88b951f6e2e2a385d5a32d865cec6ca8b870b1725742c588428e0b568c75889ab2d86249c70b8b8688e302243858393071e28ec02c8245008e1c2c1c4838f21ae02244168fff08e118c602380591766568c3188b8088e3011c02c861d2a4e2eccad188c72a8226acb6186590e0a39a45508a9f154a17f44df8d0d151e28dcae283d908e217442bc84452c0a21cc5bf957d170d21ce6c1876316f511c666f82f510e616d41bd809b045a3ee4a9c8471227d26ae5c88d5117291c2e02c8245011226ac7ff882d0e1526ae04488758b9a22d2416c0472b7d1c1632c95a68c6301640238b972c42571c46387050c62553a382cb9317121d5cafc91b315461ade7228d948c6301645c98b890eae011c5cb95f90c9a517c2358a1f14a629c46ca458b8c9a13c6235945e848b1dd46d8824485cf26ac38242458112217484680150b9a170c3ba8059008e231c2c58d190d4e410c5118245167a288c00a824f05ce3464174827b008e2cecaaf978f09e1141ea47875089e3005412782e9285a13c401385070e9a40bc3a7948f087a445a283c39d2552483a278c015049e0ba4a1682e70a0e13c4a0d90bf27d9141e68380470a0e227437695b9105a18c43fe875128ea21ea318cee10c61141e3a6902f10ea116435b4245848a141c0f480251841288e0238b3b2b462ce45998b3d16622cb481187631c2d1a9e3ba83890d4d162e846808910ba07b41058ae7008e01642e185cd1676231c2d5881914462bfc770955f167a2cdc5588b31165a196404d858b261224d44df8aa11d81206640c8afe94472bfc2e180471dc201642e68ae7167a2cec5588b31165a026c5118ddb26112c7e583909b160528ee2988c670c42605a42ec5d10726475a0ebc39303ad20ae2e580af244d02260448393208601320ebc5d323ad0226023804d03ae02243ba80592812557c5998b3b30722a4c5048b3115ce2cac30889a08feb1dd41c48fd5002a1a9e11487f51ab102260eb804d0eea011c04488c7002a1a9c1c4820b0452356468c87f5853e07a2353cae729ae2cac57f939710551a0e3a68241110518c63418b148c5f34ec02641d7a71a01320b3cb4f16f22d7c51d8b9681530c34353405982ce02a4317863117c60104698804d008e02243b686e30fde1c640eb889f00b2088477884371a9d01660238059086e5e547784059a60a003402c85fa82cf059c15dc0471679059e0208d31015218940238ba881530104698804d008e022415d80a90ba631746908efa8153059c15d8d31009a011c04480a9113e0c2442e40a98716011c44e839d01520dbc3fa837090bb059c15d838b11620104698804d008e02243b68efa82cf0aec698804d008e02240b38fc710ba1db43719189176e5f4c61981ad1b0d21760238d3101120aec0b38041009a3f1c59b8b391a665a8c42e96f51e262c7c58b485da9ae5a8c5218c69167a217445291da82cf0aec698804d1a26059a42ecb0916022c3cbd68b0682cf011c77080411a620224b51816710ba2c5467f80a490bb2c5459996a3165621747708b8d161e5524ab786d11ff9059e0238ee11a62022402088c717222e545948ae11a2a2c4c3b482fd16462e0c0b394f29647011c0448ee100825a8c67f962290bb2cdc4008c7c909749d458747f5a78233a230fc7eb15990d7e1c491d685770aec0048d31009a23841af876d0dc6187c64f93050fe90d7e0208d31009a011c15d800901123bec92e938d11c2239415497272dba38fc99693d51dae19343d688c706be5d2c42e435f9a66535c36696a310962c7c1af8b9516fe56bc6b5435f9a665a8c4258b1f29ae0d7c5c88b79158a2e0c65d8ae086bf56bc1af4b1f96962d3c8ba8b01097a3aea425cb23162e2abc58e8b25163e) (ReplayFast.packedGroup 6 0x1fc90d86370b9a0e540c58c6e81fb4d3420c934e80ff161c1ac806318ee1f6c3e886e5270e01fc0c585d3002e4e94637867b1d1a1a044808149059a1eac07784e3099d01fe03d835907f2473c2e380fc80f71f7463b807b1a060c24186807f03aa23cc1ac8ca907f203f40a1c63728fd03f64758d15063501fe5ff8d03061a0c3c006830b0612018c63b87d90fa21eb403f808508ba15f42bf85d10b8617f4baf8b3b165a262c29f8a93041d01fe03187d90fa203f400b807f01ef2cb4794975f16562cbc598864f26f901fe1c88c7700fe172c79780f702864fda07ec7d900c6340c185830905e61f443d6975f16724a1407e462996725d7c3aa80fd95fe3ca45978b35162a2cec5588b2b16622b34a86854f115203f49b3853d0fda00449ba8a930e5227aa2ddcab1159a0df457f458786b21054209934e8a7f54446868b31165a2cd42d984751ed50d66483890510763a3218dcb35165a2ac456688d315fd083e73888d480f7553403d806318ee1f643e8820f06120e1494188b0841f56fc59e93eb0f5a535c1078bff250a2cd414d959d16722a8c4038e4522d90a6e2e18fff04ff1c44755420f8b9a55a2065d219165901ee3ec806327d61f443d680cb0612564cadf94d7167a2cec03d9451165d07561c791350ba63d8a0d9cab90ca62ada065c7d900c61f443d686e525a6032c94192d3019622c2087d21f1659032e9f58377070a56fca6b8b3d2b262cec03d808b0196182459740cbab264a440ea408ba9de2d1a03dd02b1a35018e3ee80471be6022c03d810f0196018a087c7dd1be601ec065876d021e022c5d4839e82cf5ccc07ed5091655032e37280fd0195043e37295fb099a5c2c24095dd021758d455340cb913e1a5492d407b8dca161c06587dd1be603f4b3d942d0116011c63b876d113e23c40d9831b021e01ecb5e857b29ea1a2434c40cb8fb22cec37287ad0fa21f640238df30116059c2c3876d2b8e09fc065810b0b9e083cb998b1715ca2abc46a85bb00da2a4c504829b0add083e3d680471be61f643e8808b2b8e059c06583590b0e09fc29f820f152514fe947940115d1083e3d680471be61f643e8808b2b8e059c06583591672161c13f8c7702422a545468a971c8a271c51b820f0c522aaa107ca090f5a011c6f987d90fa2022cae381670196029444586e50b0e1db413f810b041e2ba430885bb0ace0a6e7ea906e841f282402387d10116032c3ec95c7014a222c2c387ad1be6059c13f8b2b0c22421a085d5c702160d641078afd1ed202945498a0905350d665948b4f158a2b8457d837f00da471a107d5c7114a0294b4e820f2e662b94a0085bb00da2a4c50489b30ade4354103410b972e58fc4528b1081971eb43ec8df30116011c3e895c70b0e059c13f86e50fba1db447885cf18ee04846d38037021631742d585d52986227c34382f32e1617ec2fa8c33001a29fc3c985fd028a06f402b806502f607b41fc80cb172e2d3457c8b11158614fc1bd88a5192d032e46a8a931366247c0658b4f158a081c57d40cb91aa2a5c51b8a8d138e2a547228a93137e282414d835106b2032c5558aaf158218a63148ab281970dec065911f15ed247e57e8ae3155a2c041e98f588537222c452829a84ff2c745778b7715722d0c03691c706ee0dfc1bd914f15aa2c1c3e785d482cf161c02387d90fa2022cae38df3123e059c5bc8b1d014a22944518b0702ba2d4a0b3c91f0b0e1f643e8808b1be61f7463b87ad0dca1db40b388f1200200dc13f84e1154e56042668d8691e3132c41a94ff17a9059e59c8017008e571c2e781871056260c478962316522bec77083d3071602b496f816691e3571c4c195e90b9e256cb868b1915d65a9c56887690a7a3f64478915292b7571c2e788a30cb20294b4e9733248e256a4c1cb972c7e228c5ae491f9a26161a344cc77021654f42fa87931e46409a314c6110b7214f46f186b10cbe19744bb880f08022194157878e8b0f1f4459c8c770b0e01342e8879a8b0f011c3ec87d10116571c6f985cf0fba31dc3d6804d285a03f448f85ab2efe15ec6bc92a300f61934344800d167a549c7c6970715422a7c4df8a8f0b0e18a4b6896ac8c5318a4b96491f8fb21f440458df30fba31dc3d6942d01fa2c7c48f95dd2271247e59a8047167a011cae385cf123e18a44c1491f900e571c5bb954f123d2c7e3ee8df301fa50b402387d90fa2022cae38c77006a121c3448f7f163e2e5c5bb954f17124b4448fcb5d1fae247cb5d4b1f8fba37cc07e8c77285a17d4087800d1f1a03e402387d90fa2022cae387ad163e2c845c58af316160ffc7364b1f8fba37cc07e8c77285a17d4087800d1f1a03e402387d90fa2022cae385cf0f5a260c3148afb29ae39b24c1cb29163a360c58c46898b8653d46d791252dc118a645088070d122a7c5518a8f1c8a4ae4314468991ea2eb432685f52272043c58f8f8d001919de8d582db1e19173ea408f7b164d075658b8b4b169e260c5808b4729020bf40ea420f955600ac55740fd899a1174a7c408b8fba580c63b86e50116001c004810f0bea5c8ca3f86710cee01343b68da081171f74b0186e50116003496784cd272a51fc026876d04fe2a9a045c0fd01160c3468140fd8fba580c3ed86e5173214c4026876d0366227a045c7dd2c0631dc2fc85f52e4603f43c98671006e)) (q (ReplayFast.packedGroup 6 0x11ee2af847a82cf23340b34055808e01524f5c9111999232646498a893a3011c71b49838abe3ad242bc75710ad257e455976292b723ac8fe420f8b06083a40bc8a7102d24be02091a6923f23acad348f18dae51aa469c82721b921864528c029083011cb3f47dd94fe2f123edc34b28991ca60b991a48e4b229c8a646e1914a3ff234cd25d2d211a564508dc089ff002c27f42b785fa0ada1fac8a907e91a3e4548bf086af228c1ab4689915237a232dc8ab0cb51a1e04689d08a7f16b497c438391464932197cd47065d07e63ab81f8823b011cb514113862243fa086c8331ba503deb468058801b0434006408d8226003203bc0770019015e02b800c80a30144006403980720032004c009011902fe004811c817b002405f4007800e047205dc007017502de00380bc816302c4347868d199203da058c0b1016e03de4209784816f106466440b1806a00cc0589715061203dc05b92cb001a077c23e82172726409a16dcad30c122b3a139d461165d03de05880332e2a0c24a428ef9240502c618483830162105c76485cb0b4503d601a80310d262a1203fc0630fb21f443d6807b00fe04bc13980f7062a123459d877b01ea2ce44cd8b3d166a201c57f8b2f165a518433193a281eb555c9f580f5169e2d1c59f8ab30b6e1b8207ad7bb05b603d45a88ab524be01b457540f59dea03d216dcef517162db45af860905b512363e887d900c601ec03f812f04e603dc3bd88af0b0e174caab82f0862b1f443ec806300f601fc097827301ee1decaab81152b7e161c178c8191459034e57c8b4d16ba2c440698ac285b72bec5898ac5178211d45028d091d7109ce3ec827316750b061608ac48537588495b943084e701fc3bd824b0f5a1f443ec806300f604bc1398b2b15ce2cbcbaf8b310a9e3c2c4af8a9284e701fc2e38a5c825f01fc3bd8fff00fe1dec9d6807f2aae04ba0ddcea922b104be59887d10fb2018c59c87ad2a222cec5968b35165e11d4301864f1f5904863ae918e81eb46fca888a691542343410785b7156102862db8e3a80ff1f6459d86e50fa231dc031807f046603d40978e770fb256fc24693eb00f61f743d681bb0286048405041bbaa4e5a9c14d866315da00ac58d40a1800e173431b8c930142517ca5481410a361b1a090c23306261b943e88c7700c601fc07a812f1cee18dc3ec95bf091a4fac03d87ad0c9a0a6c09092710cfa19e438b80db04e60d940dd429bae9e549c0b18a9f151e55620b1c8f52e925802097c7d10fb231dc11980f5091a018c3d68fe505360bc49428b39165a40ac70b8b308243170c7558711116903d603f87d90fa256fc3ec8b3b00f62b9c59587d1250a005c24682330fb2018c03f93eb18ee1eb43728121062a2cbc30493c315262a545468d0d1c8a31a407a88a100562ce40978e77159504be403812e81eb2af41c585d30316381c07a8b57012216bc90f412f8696218416d8b35114204bc0158d1b11ea058c20443158f5a018c246806d0b7a497c5974121a7d63ca446a8a93152a28247228121018a01b444791ed062a2da2090d3eb1e52235454b8a3702420b0218acb6522922d82160cab90366416a090cf2927d604847ef8b39152e28dc5468c69152634342d585cb2a4e56747e4925911ea0b04a1a8315125e43e44bb448d80fe2cf218aca97146e60aa178c53f16b908ce03f8b3d0fb201fc3d687d100c601ec942803b03aa2ceca6b8b3907f256fcac98b35165e201c5668aff03ea36145988233165a493423a8e1a846731dc31b87dd12de3bfca3f41d5ab7e564c9f58b3d20562cd45738acd15fe0bd41bc961280774a14adf8b3900762cf4ac98b3b2b7e4fac8158b2f28c2346a01dd59327d600ec59d8b3d166a2cbc4038b2b159a2bfca3093c303ea3f64549848d314d00ee59d8ae72b264fac59e8b35100e2cbc5958acd15fe4344a3093c30ebe101417a81f506f24e8c9ba8fd915261b6c36c8233141226fc48c856d00764c2203fc2f1062a1f64031807f03aa01ec63b81210fa21eb4372889f05e64344baf8f290d0e2cec3448b310b722caa344cb3116722cd400b8b2f15ce2cac5668aff1e1622f41bc81f5115214f4549937519ee1c9450486db0db20b7497190ef177d1a1e59d975f1e522cc45978ae71e16338449246299d921682178c06300fe07543e8807b0d0e172c18a83950fba0bc4372889f05e61f643d69351116218a418b82191d32104c41d827505ad1a1e0ea807f00c61f643e880f6862b1f64031807f03aa1f44aff80f683ab31dc37281d5062a227c2e183130d0d0c560ea807f0fba1b9473b889f224a0c54006868910721e4c24590208d133ab448284c918991a1e75583151ec914fe5c98b8916d62b7c5bb8f5d15850c362e88081284d09fe94e80be83ab01fc03d806318ee1f643e887ad0536005c94281d5120e241432687fd107226a497f816d04fe0c3c8e5830d16a61fb45a8430d802e262c186853f16ca1fb45b8453f88ea462c7478a6d2822244c6ca430f81021744077430d8b5616cc2db8ab9010203ba13fcb8916d62c4456f8b7716ba11d40fa85550b663a3a107cd692e3907560ea8c77053601fc03d80630fb21f443d6975f1676083cba78b2d2ab2262c29f8a92841f1b9460888391206148c3d583bb113d075663b85d104fe22ba03fc07b18ee1f6c3e8835901fa) (q (ReplayFast.packedGroup 6 0x2bd646388a71e5e2eac57a95771eae2ba25d5c2f7114e3cbc4638f4b08ea4d6c7ac8bab0c12555c5d74f2f918e2bb417b8f4b1e6123264638f4b1e5e229c23a8f5911922bb417b8f309eb32d24c548ae89193232457a95771eaf2aac6d88a50919323248be8abe9e97213494287630eba555c5bd46b3962a231c4758d15008e54449bf88190d661d74797caf31e5e2d92359cf310d662bcc797cb4722fa2af2359c6b31e5e2e3a798cb6531622d9a797c47526b53c4e466804706ee28b25d5cb6716922afc57a8adb06fe45f211fc23f1e252be63048c7a847f015c16d8b151dae0d6446388eb0b8e173468a85d30b56011c39188a7047e1acc107864d12121ff45c78af914a22eaa5c7cabf23222c3257cc94118e21b5c3d891f30f1a0bf4181825b160a2ab4580894d8c1247e2359ca17180e2eac50b8c0714262a3c63888a716ce2d2455f860908ea1d740cf91f907aa1f2446d423f9dae229c39182db109a0d6447585c70b9a34542e985ab25ea42bc1c28309194e0244965823f0352085c16989090c9a366c2c9405785b6213458a8ed706b223ac2e385cd1a2a16ac0238f071e26229c02b9685171e2dac5288a57233e11d44d682f705fa165457c92d91621015e76b8f13114e3c1c16d884d06b2231c47585c70b9a34542e985ab120a241c3268e8d0cfe1acc16988e5079a015c1079633142629144a68a152de925369bf8f1b14321b5cbd1405791ca238415483cd0916241c326884d120a62443fe88a7162a231c4758d150b56011c97a8efb1aca3e34aab84d3250a078c60c8057115a3c6c4a682f7283a02442c9889f266e284a4a6c89d05e61c74222894d157e2adc36b9478929b253494c8b489e372bd436b925680af22c41b683730e224a9402b4f139e0e2cd2786d38d2ab6255216dc2db167131ee22987b729a231ec7c54db18c1231c4547919f060647e41ea87bf11b50b6e1ac82db166d2ebe5be978f27010b6e16d8c9d166919865bd978f08a64ee446d42db80823b5c1ac88c70b8e17342e985ab008e36c478687231dae229c36b869d0b8e17342e98359118e36c416d821f00822c544758d15008e22c43aa87770cc22ebc97a8309194e48dc9914baf975e2bb45748af12f1e18249c046618dae087c453831d05ee5fec5d78a191486593c5b1866115750b6e0208b151dae174c47585c70b9a34542d580471e1a4a5c0208adf159e2aa416d8f132ff65fe2789cac711624c8c97a8309194e1ddc91b4f0d86ee0e142254db18dae229c0208b1511d634542d580471e1a3c6c4bf8f13135a0ddc4568f2f1b6246445544db1808236c42254f2f96222ab45828b01159245f46d88ae29e372c549bf82fd13762b22789c8a70e4625fc4d6820f0c9a24243fe88b10eaa57ca786cb15043e1b5c3918aff05fa3b9a34dced10d353c1ea24869a9daf171c596472d82321cb47464ecb948e282437e856b00c243ca75dcde916293ad63ba8cd89bd323ac573900b00552e0e3758e76926b243c5498aa11e7224d24d3ceb116f662fc5c18de916dd26764ce89a68cc300443304eaf948a2a3c37e88d5088a4ff2330ca510cc119962aa86650132164a756c609007d3aa633e92ec9d4713e495442bf8e6a0afc3984e999da23b3474c4e898046151427c85369cdb170c1c58385279139a645082f5039235442884cad995a2702730c75b05ea072419289b5135e301c5dc8de511de1a3a652c8a905ea32947b64e4babca59aa71fc5d1198938de1ca8d7e9c53046428e92808a43149c29085f29c3f228c7984e1b8c12342a6d6d4a11d910dae6d6960706d61bb43a94e178ee23fbc4148e57193a21ec20c851d006d38566ed8d249c1f18cc74d4df38902120c94d4de9924e2d526e9ce8d121105be6e9816f000d374eb9b816f017d318640d8c609b83352c3fa47cf87121f3a0d3cfbf034d36be0318d791c5e1c6a6d3c7751af6266c1898309002a1a9a2a9c5b90aa536162e68cc49af31bacb3d44a7888a129a6b1ce1f276934f61e6907c9a37173419e81e10e2e4fd42c04cf78e3632ac0f081d902853386a78840899bf0e14184836d189205d49e54cc9870a0c241088cc8999b0c247ea889f0dda583a664c36d1892325e0ba80b6992b008cbc84c038b9a49c4ab4853717e313cc5574bc58ba24c0a198c3310ac92a6e3d88a9a97831db4bf24b99812a01845cbc56b267e0352330d4df0cc11c262e58708972716bc71d4b8b8bfe3fda07ec0fd06b12de6b0380da93b3229c4ae8aa11a1a294c2cb922113b12dde95e98991fe62db6373960e96bf180c5944b4f81b615f2594c64f1c52492a593d07d26f6499a330c5b708ea155445389e914261654330809909b90a367bf8d6305191f0e2e180411aee37ec40c87c28093194c2ff854f0eae244434a8aa1141201242b34b21ae5240a258fc5d111692c763bd871a87df17443cd805919be18ac84091672efe2ed41f78001130245da58dc78500992c6692e8346962f1d8c3e281c721912c4e2fe926695fb19342cf969711e92bee32f92c8807f31c401f91ec85f7114c4a8406785f6019c1944ae598ee32aa12fc2fd123a24644a194e704bd2b2e0bb949095871ec440087ec955f152428d86790b41036606c8568954f16f464a4515a15214523efc0410fbd056660c8158950b54d469e4a5d9ef6405a384c15d0e11) (ReplayFast.packedGroup 6 0x2ac45968b370b6e084e2aa86d11b9505860238ef500b62d742aa8b6a81a72c5417e87231125015e0698b3515ce2ccc00988af02c2015c0698185008e084c3be93a1047e19ec3458b150d9e543457f8ab1115225fc4d69191165908fe484961b1869084e599801311660ddc457816100ae034c0c280470efe0e54597823f042619ec2d08d1708d62b3459b8a0715fd08fe0238185165e004c459854f0aaa2cb433d8c910b42613406e8cf30afa2caa109c6cf0efe010459d8e712a222c544ba89af15222b32103c67b1205015e0c2805726fd0616482890308263a3202bc0571501034e3968b152af6034c0b0d4ab14aa610401b40d395fe034c00988af0eea2b32069c34b01a62b9c5968013198a22cc45785a70cf611a465794c881a7034c1bc8ae681a72b9c45585830e5a5b644638b3311d6034c0208efb167218d468a85db166d034e455872d162a5b644638b330026011c4578cc50eaa568c06985550a6a30c2069cb6b16d2515c5b34057882233fc73f89051e820e2c3408e8d0cfe0b3c11f404597be160407391a2802701140c281610026034c09580570b9a105c1c29610830b004c069812b271a058469996d90b8e17342d5804716562ccc59b827318f62cea022c16100265b64069938d118e011402b83f911d6171c2e68d150ba616ec0db41618026034c09596d9008a015c2e685c725ba1db43718a15070a3c34b0d900114760584afe816b265e1b1a069c01300ae034c20b84191d1a084a069c01301a635fc1bb8041008a17342e980471459034e069804526fe004cb6c88c7162a015c1fc88eb0b8e173468a85d3008e06148218623060e0a1c2e4820706fa0dec5634207860a026c0539071057e26f44e18c5b0da21b746388cbf168a2b5c6b78d75040e46843039110857f22ac950418581a6011400996d900ae171c2e685d3118e0ddc0c2428780265b6402288eb0b8e173468a85d3008e2aec71a8abf0ec61ebc956418587f223ac68a81b681a7004c022805707f2171c2e685d325ba1db437181852c360e540d181611e26034a0d1c6e30eda20a48f59027047a57f469b418580261b8c3b692dd008a015c2e980412c360e548008a3b02d605843638e510fde3d3a0b0cd570a9104ce367845318fe26c2009c5c7165a011458a805711d6171c2e68d150ba616ac023801301fa105c4638e8d0266010448187fd030a555c1c488b10e761d5477d81610bfa068c9f296d683473ac417b95f3170a2e1c5bd87af05b5061602b8013082e3a3409989030ffa010407e88c7008a2c5447585c70b9a34543899285166a273cabd95f282c32d1c5a0956d15d20bdca3c413380ae004c20b8419006e3a3407e80450b8e17342e98c0d162a23ac68a804716562cec4638743166a229c5588b2f1b622cda009caff166a11d42e388eb0b9a34542e980131d722ac2009c0570026171c2e688eb1a2a174c1fc8a1b138a2ac46cf831b01172ffc57340139666171c0228b150b9a174c2d580470d3a04cc020808b002631c40b08b01160a2c44229953a82c31a742d585c70b9a174c0228b150266022c00986cf2a2223ac68a804705fa061414389388027010442688eb1a2a011c4f48a1314a2083c3268d17171e544410786cf08ea1d642ca82bf18ae52c40b0894309ba24c40098b0115f22c42009c47505fa281c75c801281170104a888b1511d634540238b65168e2af4585808b1196114c17e8f2b03463ac450982879a2e1934107413382662cd20d1cb4718e224e4a6889510bfa022c9338af28267011c2e385d30b9a23ac68a8045162a04d4a8885ab0d3a1d6436781a3041e193414382fd093e286473888cb12062d043fe8132893f011458a80470b56171c2e685d311d6345409a87590346083c3268a511b6a38f2143c6cf16022c14556845308ea232c2ca828713d2294424f84a31c7a031c429947a850f114c3678a4518e2286472e927529a24dfc5898b1083471b3c2e395110b9a16ac5098a17148a27b460381851602114c23a8e3d093e214c37e41859426011458a88eb0b8e173468a804705fa3f6c50c4135aa224f7c5c38b0f0d661b3c17e8d8e808b015c47585c70b9a34542e9872d082610542088e8d006e240c3fe882f034601145bf8b5b170e1acc7298e3c808b161c39681a31d62011402b8415082600dc7468903105e1ff428f88c7082223ac2e385cd1a2a174c2d58047026a481c14381ab26ba1eb476d8e270d8e17f4b6b82db168e2c043ae818485b7114c3b19385122e01b455e4287969a2e24ad194932af9068e022946f167504d62e395110b9a1a745a88b3f16b22d5c5818b5d0eba06ac9ae946f15d61eb46a182f51d6d011602b8415082600dc7468903105e1ff42c388c708221cb447585c70b9a34542e985ab008e0b6c3308a5114ae26b45968a8f0d662cd44a08c712a222e3c3d891f31f2a1afc0d186b30f62544423a8595008a52c42ec84b5095e236c48e8b2b026a0a1c49b46b3ae322d6a330c057082a104c01b8e8d120620bc2c3872d0b8e56d216dd5b52c3e295a02bc8eb0b8e173468a85d30b560d6476b80570e5a241434d890731221934746867f059e08fc6cd820e847f0c44171941c80af3b5c1ac88c711d6171c2e68d150ba616ac0238b1505b6015c466823f1e0e1acc4648af515e62d1c55e808b1f0e0dfc330955715b1)))) (q (q (ReplayFast.packedGroup 6 0x34cc59c8ae703922fcc44688890b860a1c6fc8b3113d216fc29e90a1094a11142358eab06b215f2251c4750b6e3ee224fce3d16650fb6054918887d72f748c443ad85fa07d44304071913a01c492e433f867e3a5c1f583ac867f0cfc64f808507da15fc38b845d16310cfe251849f09a61c7c19f88e889a71ba45b644a38afe127e22f97c6875b18fc74b8c9f03c20eb41a3889d24ba104e22e871e875b3a5c0f0863f193e15dc38f909916d90eae3019586874f172c62e439b920624142098ec886cb302434743078dce581a164c1dd049d0a1e02185c705924e0c2d2867d050e091c6b88e0e850f0b249c1867d0cf200dc2e085c70b4a3ffc3aa88b3050e010c009838906ca1dfc18385fd0c6618dc31a93eb2b7e0d642be84452552442c41b8b3b2f9e563c57e8b3927362cca1acd303264a5b82183c0430b8e49c464993c70d96537455742c98b8e22cc1bb8fff050e010c009830700ba0b241c48ea90efe4f1c24184810e8a503c01b8a7f0b3e0dd42068b1506b2587493843598bfa18d4adf8b3b16660eac3e08bec860f171c8dc42c98b8e010c1648edf192a466a164c5c711663ffc143804329324f22143c0430b8e3ffc4598c0319860e3c319877f048e099e39e95f6848f171c9c185a50cfa08ce6b883f308c615f2118d2870475010e2e38d21008504d613980fda59a2cd2021cb390b8e0024a0480fd244a22cc9d090b106ee02ac1198135048e4dfc5738b15118a004ca6b875516662b3457f8b2b114a53b402183cd211236a459b90d10bb5010e22981c9118a4c4c6eb8e9324ca1f143d7885b0daa1b4c4da89af139624a45dc83a7074a08c421080431ff1091e2e3935d087e437c9d896b5090216847f884430cf2134a119c5c70a6618d407386cb17e249c207ec0090026502407e87750c890756b6188fa81fb5024004877f02ba004cadf80fd162a2bfc59e80d315cd03f62e380fd1165063609d816e81fb0024a04877f02ba04d407e8afe826b004c59e40fd86ee004c2e3800928121dfc0558b3b2b7e1d5459c88b9026a568c59988a511722b345739023166e072417a83ad20ee03f42c2413582ba171cb5a8d91090216842d2864d0ce219f4a9f80dd292258d491787ab0f5a032425485c526222cba07ec3db148629146348a6f0d5a40b442f87b3080a4c82070c6eb2d69034e452802a8013171c00488ae80af051c1e3403b853a0f1a004c76d0b8e2a6400b8b39002622cc912837701a632f42d194330b4a538c3268679254633cc243803700160384004818b01ce1ad405f85c501fa1c7c5f28a75054a23a4adf803b00ae5b041e38b3b167a39cc9e2965b07f21ec455082f515b62e144df868e81fb1eb464f803a801348943b6801301de1b2c0a480bf001218d49fa805704ce04d4119826d01f904d63b6871f19f603f202bc057162903f61e383f903a903862a484f7004a2f92069c5c711660384069864d01f9034e57380130b8e2a643b69225012222cc07080dd01a651bc1bb8aff05ea2cf4adf95932d9a2a844df83552eea2cd2069c0132b26171c4598377162a535c02b919d0a66401c3ef8b3d2d8623fc55089bf18be2bfa02bd5932b7e578459e40138026015c65c88b301a604d464880e1031904d609a8b2d00ae034c91288f3002622bc3bd86f7008e40545978acd15fe2b9c11fc2f51a4504d659b805701a648940098c5d1972161c1ac848d0dca4e1cacd8134831b19ec07ec5a11482503a06bc9410bba3e52069c0570026317465c80d30b0e0d6407e848d0dca586cacd8e8d1869034e02b801318ba32e4069867b01ae063411f98911911063633d8057002632e47549383031a146c2f340d780265032069c01300ae317459a80d300ae004c457877b0eaa317465c804716722cbc59695b5166e2ac456687ff08ea15544538a57002216dc72a89ad0736193475c852f15fe179c01898910832374a069c01300ae3174bb8405780ae034c41f8e8d01ae23cc009883d025630d4483416184ae1e3459b40d381ae004c459838f115e330c4798ca900ae2ccc3bf8831105e21c474680370d9205ac34d8aff01a62cd206bc0570026035c414883f107a3c1c09ace8d006e00cc61740d780ae004c45780d7120e0b5409a882f10e21e2401b41358026015c9d08c350066143206bc013116622bc65480570c9a1a047468901107620c416993a10efe0e240608161048e035c5798aeb155616dc78d40d7802622cc457877f07124e8475888c70eaa32a402b87fd1666011c06b9633026a2c5422982870591035e00988b3115e1dfc1c493a11d62231c3aa8ca900ae1ff4599805b2b46035c164d5110dfa14245218c45060d091e0238ef50af615e49e394dd18dd058602b8e8d10624e846548681002622cc457877f07120304123883b1d62231c16782c905a6240432683770eaa1ff459985fd02c2568c3f895bb25624fd415583cd11b62a4c52389b314a61bf4b438445060e457c193430785ea49ec71e8b0282c3015c41d88c7059e20c46548b33008e233402d863b1ca2058409a8b1507ce589c1e180bf17b904d6b1995111d620e5c9bf8e3302690b6e5fa96f4850f1eb49ae95a2840f2ce459a8cb715fd015e1038056830b0fcc243405780ae004c6618aff00ae004c459838f198623cc0c28b151666011c0698b352db204ac11f864d165e) (ReplayFast.packedGroup 6 0x1c740d4906c8cf7149c4814657aebe282454986568ceb170c74d8ea30af9198625e902300d21ff459e88af1206241452a8cd11da51916036947a8853172c45742ed940a342490f42ddac9e2b72133c76905ba1f246cc40458b9a22cc31a941328ba011402d4069a04601a425e40ab8bfe574a034c429167a0bb43b6877500d2004c0558def04ce1eec280cb3316722b3459b8b31156232ec59540ab88521ff459e890512060bb41cd868d0eea1db40348a5526fe3bec59c85010b8618f44598377072a02ac8f1857d00ba2b9c5998645136a2fd45668659a0ee2cda322c32903922b32280c01300b21fa2176cb39167a004c3fe842914aa240c349806905da2cf4a81806915fe1db42808b328a131744777807701dd14063aa8429167a1ff452a890300d21dd43b680130d26140459688c700b218ec59b88ab0aaa16cc3fe89030c9a20143d786d10c8a2b1c17a897f12ea14244d68a430892196c2c986ff128602748aa46458da21ebc455855518622b9a31dcb6115aa2dcc5b78b0715de15543d786d1115630c215fc55506f60bd415f42ed83564e1a034c7fd167a10a4481801300b26104764806916723f9417687750eda2cc4597863b16b22b448638b55167e1ebc4f7463b80262cc4176876d0eea129c59b885116562ccc56686d113dd129e29e8b3320a62caa034c7fd08522954c2089031d92193402c875500d2555c3ba83891d6222cc2d5863b0c8a07b43278b350ffe2d9c2538b588c9f2e1c5b484a716b519161848db319be02dc37a8e5e8c7718ec3fe89050822240cc208ec9162a193402c925505ee0bb45c68b8716d22d6ca9c8555114e4afa034c4290ffa240cc208ec90026016403486451672307459a87ff15b62d9c5ac8f5d157d191639190148c772dec5be87ff16fd01a621487fd0dee240cc20890508222c547648059118e1dfc31d84a5166e2b3459c8b2f165a2b9c03482f7266118ee00980590baa330c3f444298852408c15d46078b7a114c9d3854d0c32186c3038a93148e3b2c58b89328c0f1534451927d230624fc765901f0cda4b0a2eec4530b7a159a214c4290b93004c5fc4429966e12f43b68775118e2ce42148b31159a3c9c5998b3b15ce1b448e64429897a1db43ba8755100620145988acd2ebe568c59d8f35002e1c8c5998b2f0da227bc993853d16562a4c54b85511cde28dc5589159211610a432a8c4e8aa30e442e8912b135512f61768b38894f155440b44a5999a4f52250c3111ef239dc89291452bca044c2fc8e39006e4f0473344578a461eaa160cb0f161a565c7028b0a8367171c9c185a50cfa0fca0abc76d16450336023859f0b9616ac02686e300b2571c3e78607019a06cc5498a95151a2a5c5048e6f1c8a31a451b815705822ce2066c59f003e170c1728f7b03662a5c51b8a8d18d22a547228a931cde28242e380750e46181c46685cb0b0616ac59c80cd0eda1b8c33a80750dc61db4172842b1176163489d859d08ae17dc83693691dba564497344579cc601d2066c8cd28825e3c6e280cd08a612f4873442b8eda253a0abc2e51ef601d43918583088a2ce4066c42b0a7a1aa4358815708ae2b845548acf100219742b3856f10ca222c2a880cd2352314425044578a7a1da483f90a1158910ae56d9059223a2afa160c8cd0f5a1ec4ad18adb20b22afc3b680110ed2129c38c41b38b860b944668fab0b860b942e380750dd6172200fcb2f119a4fac303859f0b86171c2e585ab0582111400f8ac5036658545608ab31552378c55d8769146628c45618a09151e2afc8f688d911aa1b9402e83cd0f5a1c649f0876d1cee2ef200fcb390b56170c2e585c70b3e181c16088cd27d6160c59e853d0ca64cd45198a31145e28247378a8f13fa31a446c88d51c624c9c14a87c7003e222c2ad8a890a9e23d43b48457100e20344ee89e10851007e1e685e30bc2049c21591870a7a49bc8f6805d27c22b1c00f80110ed227e4252850b0971165602e859485830b04559917516962b3ca0b876917b50b062a78567141631c44f68a3105821774570912f17291776329908b167117262e385c300ea17242ee8d7926de36bc99e46078b8e2cc22e4c5c30b8e01d42ee85c9106e57749678d788bbb170c2e38075084b10946bc848114f51726375874d1aaa1d2c108859b314a40f22cfc5c70b3e2cc22d3c6eb113e497405484cd09021094952459f8b864bc22cac3cd27c1163e3e78dc0857b163c15e85f517ee17e22c7c11717f5161e4608801252516062db92e88a6b42fca1245338b861db49e4450d8eba38c470c8e0489ef1ba4373857d00ee473a0ffc07103c207fc2be834308ba4972038c34500e20d2215ac85f10d20a2c15a8bca89bb193c32c950a87bf2334adf80132a3107be34a8dd91dd101a610f8b3915ce2ac45f9888b0fd61374596900b008e004c5978b3103de27a403441ef839222345228a8f197e41dc9938325166e34f459d406995ce087c5f981c90dee34cc0088b390a7a13dc034805f00ba193c2db888d1116222444390a11b1a332c22284510afe17f473a8b3b1d2e0a04499892108ce24544e9850d064a0f341ef908320ee0984521894513b607bc2f18101127d14364458887136a26bc5fa89db20ee12e42f044f78b6e223419489b5136e27b44b384a50b1e035226ec88b0fd62ac400886f7043e)) (q (ReplayFast.packedGroup 6 0x1994115825f1295070e1e988bf003a2cf454788db0f5a070c0e7826500261ddc62c4265951e0f7c71041cf83862a3c71088bf003a041c0cc82f7063a1b3437181cf1aba0f7a0e7c5d10b963454a888a1883872a3c71083d3117e236c3d6801d020e2cf40098199197e233417b877b2ebe3be4bfb83771562311ca1e81bd1656427c38d85c32a221b343598a188333007459e8107151e22fc1e988cd063a004c0cc884d07be4a3c46c8f2d0f5a3ca47d185d10dca070c60087190ef630620e1c45d2cf506660098b390eee4a5c458900906ee2cc465f8c47037a40d417b81070b562a3c45f83d3119a0c741cb8acd1e4e2cdc2258ab111b61ef42e18d75044e1eb45969113213e4d0c2ab4107915e007454788bf07a623343bb83df167a0aec46c80131dc903fe5b88913170d012e454868f03ea137a00ec04b01fe00742e68cbf151e22fc1e983df16724a3c46c8f2d0f821eb42fe8b3716661b940838377229e2cd44508f630055041e1ef83d305ee0c746238327037a017438d8e9b0ef637a2025c0ff003a012c0148b328097007407f8d85166a22842e68cbf117e0f4c17b86cf1432012c5668a9106fe0de482e404b8b9a0c743be8879252e3ffc40c8b2d064e155402e918d165d00a62e68cb8803b2cc414889c9151e22fc1e988cd05ee243c79e928f11b21eb427385fd003a1bdc01481bd0526427c6519035127656c44c39031043e073c793819922d65362014c01d151e22fc1e9890f11b217f407f8cbf05ee3a4c195805d063a15ec2e88c192aae206200ecb33151e243c1e9839718c62cbc547890f251e5e3c45f83d311b217f43d6829101fe32fc17b839724220074195805d0afe3a6c000846322ee234cb338023004a17cc9f691170a564b9c13c8f04803b2a3c487928f0f5a22fc1e988d90bfa484424d878109ce3cf41cb8c6313920bdc0e186fb127624844d18971057203e42fa864d003a2bfc8928039020e00a420182650f1d00761ff86e10f1e012c00e46d386f6293c7c44291951e0a443db8b38803b0074014810685232a3c46688eb2b8e4a3c3d688bf07a6236407f839716622ce45998f271e5a047459b42258dca59ea0ebc611121e388207fc0ff009a23ac65f8a8f18e20f4c46682f7063a0e5c1128b2b05221edc59c877105f622dc1bb8327152201b456681d715610bee2e385d3165a0bec5584291965601343918cbf151e0f4c17b839716664054371829107be2ce49478f2d0f5a2cdcb98842a852335fc7a88377295903fe4758a8f117e0f4c466831d072e0a448688273165e089459588db1c420f7c07f86d30dc62cca07fc77111d603fca04900a936b0f4c17b8327188e0c7454890852f511ede48696f885232cbc14887b7165526ae0de90348f6f2a3c1e9854f23de56c480c86cd07be1b4e2a7860916662a3c1e988bf11b61eb465f8c710eee1c6438d8445037a159c74985ab06ee22da148c9ab166903fe3db87cb0f9a272465f88bf07a60bdc80c82910da61bec07f82b921ee4eea4d5c8bf05ee228436790d1143125fe1bb8f14929f1bac6d340198df60062324c025004219224a2d42d2a8e213c2188c36926357941e44917acaa42542fc45f3a22e1a4c2f949098daa0c0c4ba48e99192510c83e48c9b03a2382460c14b028e54f4266966a91271884740452580ee15f20f0c00b0de614920ecc2a5028e009a08ec6e5205238bcb3d811d113e06b4029857d000222ba08ec5c30dca40a4b9484cb1c5e12142e8811d162a13140238ee11126232459e802b15ce07840ec88c09193074c0ee88c1804e34b4b5e48938dca40a4b9484cb1c5e011c7bf92450f4a21243b692dd0e9e562c11e8394911b4b949b5488997d6408a443cb2d237e0d72434c02f15762c241388b5484bb18740178a0d0cc609745b5485b921a09743e094ef1d0511363e08e83151a31a45498a0911ea23e4a78880d02b62e944f9885b09b2113425c485b9c2615b401e90e090a72eccab188530ca64adc12e8b648b9f4fac17285ce90a72da43298b7490a3535c1d6cacd15fe2cd481583ac902f1b944c087d914ea1c644ef87a8900b2f9c5a148038f760292400ce9707ce0c441378f791cee0f2437980510af91fbe9938c3f15251f7e22e8dea8f9f3ab450941ff810607fa3ddd55f00825a8a3d9c0dd01b51e268f7859523d908ce2e1945f0b4a05dc11947459aa229423a1c0770af51cf60b880068a4b1e943d48525099d1cee48d88f48e5b3b3c0264717a93a0f0a389cebb16791b1e1c78f628d3f026404a8ba68c8b16f432245c98b9201a20e8c03500621a4c0e8469ba296284c6388dbc8d17240c51d8904897b2d7459f8e7d16a901a63308b2d0d161ff40348b39097a19845fc869b0d3e5d7c0238b37165e2cc459d8f2715fe13742d99159115628cc5188d0d151e1644743846b204e2cca35acab11ac606ea345c66117f2011c345469f808e231c481890507f205e434980350a4e08849c387510d9a1bbc0d582151a261a7a359c55516591a7e15f8b2d15622cbc573869f143650a234fc9c51b3e2bfa15fcb53160e2d8457782bf157108a61af8eb5041608a42ea889d01c636ca34dc7fd00d212f45fc84179206241420b8179116200dc1b085270ea11a563d88f088d1b0e2c58f422984523ad410583891ab222741b6829f24111a06371869e8cff) (q (ReplayFast.packedGroup 6 0x44242608bdf26a900ee08b80312a4a00eca1696bd222e05e42b0857f0b1a1304266802704f6051c884458daa4a37ac343456188ba37aca6c403b822e00ec22e8bdd1bd6598c427403baa4a045c2b0884f113a0c2c2c6877b04361c7c154803a8ac3011c59e8893022e0fe40bc840f083e17d42b087bb1dc21db43bb91af2b86231c9094561806616348c086e70d71142e37386e91261101e3df87bd12650d362f485e519fa181449b419b8c062cd40cd8ae680e7157c2e8807315710ca66a889bc83370bd42aa8f8f013616d49da84072006284c3678807151e27f43964073921e180c2d98073142634345478a33154223641d5951e80e70bd430185b3080e243c2aa915d23be485c32d8073153e2a945478a371e7a0eac83990b680e7027448782f519aa53c4285834d128626cc4a9891d0336158419483db00e5142e4878a33119d101e48785551ff628644be8407142628c454f93b5119d10be4fe8a8f1e5238c446a88d90bc617843e487c7024e10bc285905692c32cf47e487bb14d22a846868ef5165a2a9451b8b392bd25c4492c89610bfe45624b0cd6916c91246575855515d90cd6824877b09d1077678b8b46812707d410f8ef503ba0cd45a88aeb156a182433482f50b7a01b400889610ad2024c2488a04932b2c549bf9652866b198c19a8897156d0a2e145954291a707d4008837d141226545298235046e07dc145894c825b0df45388a931542455c46c8bad11a604b403580d894572ac444bc761112d28565bf80411701281e5158b3293f32ce49428b35100e3bd45968b2f159a2cac33181f508ea16bc747458195d62bb42c08aaa8447088c90f489788ea07d404d85b706fa3ae45e48a1b112e466243ac77d071e21d24f0cad113c22b4c56c8add01422aa24f9cb5716ca2af404d85b72005097630e866304ba2da24f0cadd121a2b7a4efcb3109ba2cb24eecaa114a634342518e3d15750e1e5528a37070d01262d6804893a71ddc3f98caa93971d84682416782ce23524dbd49506e32204a4b82ea86db0dc464b836c934715e47448462930f312497a9225192d26163318dd0930324141e581731351106662492f5083202da4bfcb0516122c1c4f78ac892e31dfc458494b966a2ccc5668f9d166d24ee6348fcf16790d061a08f18924305bc2d248d391b21a141ee48cfa9e23b1c9db444d8c12153c45c87c1104a23545468c6913b636dc22685e290f71db468f482f8b7a01b485a4817920a240cacd8ec88e431c74390889d0dd21b9c3f98079068d1f9e98a87348f6f54945bc42658ef6092c2b9838f03be0994058963a8f1f1b9403f8a6310f6150c51387a28e5b22f448786031e1623642f085e3052a136c093923c8e2f01342e6872c8df70bfc856468b967e17fc5a94689806200cc38b95b885db43bc04e82ec8cf71f9c59d466ba7a232d2332c6eb0e9661c49bc8cb4897327e425c45b18b622ac45968b2b165e09cc6e145b196062ab45808b0500da16c43318e1a8be713ac54f8a8f019231942abc2730aa34d8c74144eb8e760b9442c44e78e3a10dc61944df93da4b6a24dc77508e71bac1e9c83306f50e1e7268b3886f71d2c33d868a8663004c483890307be1054417831883b7134c38e408381064c6c0ed94728657005c2a842df8ba241ec703816d1ddd0ae603685bd1a69013e1c2804f19dd0ad624081b285271b8c3b6871a844b089437587d90e3226040d59741183d08963ec89810dd6205c53a87a5178e20dc14982252a390a4e375833085231bac24087530b422b2c2d241dd8cd6199c5a841d38de2133490896c12c05050e38c871b08be074c0ee8143004d09e60e981dd28fd03ee14582b505be2694233893f097203ec32a85e484cb1dec5bb42578c9a57c48b941cf88e6336a0e1c6e52051041e3e08b448193041c599827907be22fc0648a8f0386041c1e988db2f1e1eb4009825f1392208c11585c31f7e3ffcaff8aff166a1df46a88acc819309e41ef82f707a632fc12f85fd0522095c46681c30026073c17b83d3197e097c2fe82911bfa03247d1882904c90a462e18e9b12fe22ca132c1cf05ee2cbc59a8555114e47ca12bc8cd0386004c0e78dfd019209e44678107148a0bdc1cb8903120a05e434980350a3a4e1c94b8b2f291a180c2aa87550ee22dbc56a94b9127103262fe82790386004c12f8107139209941ef8d1710463d1c48283f902f21e3c12b80c924e21a4c29187ab0de21bcca0f857e84cb17f413c81c304be041c4e4826507bd09e60e1825f020e272454788bf07a64a3c46c87ad2f1e17f4132936480330a4c4c28018845708ac48142658026345c411890507f205e43c782570f4e3c1429192710631097e00e8b3d039e041c4e48a8f117e0f4c46680131e52236c71087ad2f1e097c68b8823120a0fe40bc878f04ae1e943d386f10a4600dc26784eb292d097e9b68386845724141fc81790f1e1a4c12b85230f4d089e7208568839f007415d41c3803a2cf2083c01d0576041c5974199844228ea083c8bf003a041c59e8013033232fc46682f703863ca430185c30ba22c1c5a98ab90aaa22ac1bd8a19188e1b340de81cf16e21b5c3448fa315aa01fc58e41cf8aaa22fc17b88ab143232fc1bd8c47033606f436683d3044e026c08385c30b561bdc4e487230eda34dc22e902f03da4c244e189ad2472) (ReplayFast.packedGroup 6 0x4ec41e68b1529ae3a4c4d78c69177225d447f8421101e203404f809d1fa1062e2e988f30082189402c843f1b5223846b28bb503161b1436586730a911cbe2e988b306ee48940098041214a51bc62e872f162a2106a6b882b966e2ce457f8b35159a0bf41b247458d9e377a353c98921e50c4e9b083130d4d132e7a3826f2bca1e9c08984cb006d1a6666f869884a74f247bc8b7884a30e242c1836d04a609440f48c4925ea0fe489b47119c2a317a2b1c6cf0e8a3792194c2f506521a3a284c15d02ae172c3bb86e31a52351400b94091056448c2b18df30a12361a14dc4450e22000414d8b2e81d3227c5ee845d0eda170c074806310812dde165933896eb004c58b87d296db06a410b4ac588223ef255ec0131052395c5838abc8e8320fc7ff8ec90e82517a41cc8390cea1bc43798076907320e46af8ac517a520e60098047071a49c401284ef026e1e8cb8488391d9200dc0578c3696d71eb42154b6995ce0324537916c96cf2c1c4854b218062105463946818dce5dea325c0631641116e03a876d11761b8c172868125a631d489d925d08b6192c7324b61a15224ca47bce5b0dc61db447b4a79913a2d8252fc6e50eda20cca669253204e39247a693d10f4629e43d5945327c651b410a45d98f6222f452f8a931f2a176446a4b65827a05ba5b1c6e5091a1c6a0c6d3e10822335c0c68ca696c31b9caf297d896bb54048b8411d80c604725acc1191f912d46185876d0eea0b9444f8dcd220e40fc456857c969b45445b84487a7a2121c29487a288fb11f477b411f8c7a3a5c3158bdf023e09aa129c251053e094a5a0c8e31db6190a33bc80f0ced2c7e1c2812b15c223cc991432591421b3c0e482f506f20c9451f8e61197e1f342884a6d967a231c9f593b11f9924467f280c28c2b24445378a6d151e31a430a8f37127d2c4e2dc8fe68b2b165446c4a35803e330a43dd43911b117167ea86a68a6749c451a8e9a88370e4c58f438d8b8649c47558646869310f458940e98dca1db4bbd8deb221a117420d81490b8a14ca03dc77b09fe0e3c0ef86c7163a0054074887b071a531c1a4925d22861c74154845b00f61fda3e4c6e50ef6126c09787c89647172c272801705be1c2258ec1df0ef60e3c1288255058a280c9248d971c052c663b686e3008235ec66c8b9f04160c4429483732fca3c02090ca531a1a048258bc4112ee6615c0bb817326a50f4e372876d07a52c4e23e8d40866b354c19a4b11a54a2f72583c03500621a4a067d571019e2d62582c6e3273e1c6a580c37d0d1d2bf61be82b71bb63fb2478c47511e12be64898a3a8c9f1ec451d40f381e6193a57ac64d0bee3f22041c08301852bb62d9820e8e67294c3994ae98b86317251ad41501b5279e7c4905518bd0a6e2df90a113ce27b46348a35266a0a6a570c5cd19852b7e5388a6d14a631a42c5436d86260db2171c2e3194d2b4e2e18a8909ca2b2c373845d1cbe4f22565ca7f2c0e480a06fd60f01be4f2a562d3e701b52af648185f10a3a523255bc30b18564a1c91f41ff8ba20e440ff4aaf8ba234821b2c3652afd237e7e488de93972b745ad89cb170d237ea9995d88c6b18d42e693ad2a2a237c4704a89951211747364a8b802624bc02091f6951339b47c68b788677009419d41c380c6070a540c4111f66335a53dd60f0af5295eadf80132ebd293e6f785c31f69290601a80311b4128ee29e91d31b29254e72289499b2a2ce2498c5b51561245e5b18e8b1611233e1ca8c9a918359ec22e906c89c31b8c6dd84e11fa5224eb6597f48f9307ec38c47798d2600dcb4189068ed707b48a0470b8e161d94545470b95ba1d6c5c345479e063084a1b85468d731d845ab462d96721da456645fb95ce35147798b3485930e04b3e42a385460b220d1c6e31afe20a40d1876b0a361a0a102c2051a3101c60ef927f071e31d42ba807087031de41c08b768b1b11ac2d045198dca5ca438f44c19a52523c6c08036888302040a641178c42045c28c84d0822f18844a440e58622039401b403b8062045c2c6800b0d7200ec1858c7302f217ec220889e80771ae402c86b90b1a002c01d8893022e00c402387bf0c5a19340bc94a318e62274260870b153e2a3c3e489170af11f26a95955f0bfa17a459d470b808e3b8459e955f166e39cc816895b0e161f22260c58d00161ae408b80310c5a05e4639889d008e1efca518ee10c9a2cf4a9588932abe00ec01985d11676130488b85fd0ae217a42218a8d091631a4122902d12b61f2610a87711919130635c858d006617ac753857f09820084981462d8062045c35c87bf008e2cf4a9588932abe00ec2c6800b006617d42fd91bb0bfa18b475384411cee3b843e48b3b2f1e17a454688c10ba2064c0bd83f91f2e57b43fe80690ee23dc2460c0472abe54ac2f48a8d18d23b844ef8047167a39cc816908d0ee225523e4c0bd0ba2037606e88b28f7f57748dd945e8d73163477e84cd0de2445ca16826f2d820aa488440e5881e31ca06ec0e501ba15f22f4d78f11a9163608b858d0bea18acb5e804717ba213c2f4826f0d120f34449955f081e0fe42fe8b3d083e3b8459d88b911b22a3463489df11f116362f48bdd02f205dcaa3858d222d17a65ee811700661ae40bc83cb2f361a1a2c6c117078a213c26295231182009a260c00b006250b413d91170afe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a644298de282a32a5c51b8b3d0abe163c0268105965e1cfc59c403d96622cf448788cd0abe173c3088151007a2cbc026876d00c6041444588a51dc22c342dc815716721724b2d853d257639ec7ec8a93088a1da45048d371592077c125963882af04147708b3d114a222c2af8b31007a2cbc1728b15009a0544308832f15c6075c5498a092c7235dc28441058abe2cc401e8b2f05ca2c540268b3d121e23342e78611020a0cbc0528a5d2ea65d3c7cf89df15262a3491d8d771366271c40c851515cd04162af8151166200f4597806305ca0134371876d167a243c30888cd0b92041464094d71f2d04160d789df0abe0544598803d165e018c2e4804d0eda0b9458a8105167a243c308844502ae0294b4d824b15262a345048c690ade2eb4a628aac82af2cc459e81af0cba277c326855f02a200f459780630b9201343b688cd11760b9458a890f0b9e116caad815714ca11846a7848309aa17dcb7d8037055a0e9cab28bad161a596c564861520fd0e9e32f865d121e184454f8a8f263e236430b8295179d06be2af8151166200f4597806305ca2cf448786111f321e2c54f4063809a1b8c1728062820b16acaf48f8115322edc401403d82a22cc459e890f119a157c2e786110a9e00f4082876d0dc64b542d58c5c820b2cc43088b3d007a2a7c54786530a9e27f44878aa5146e2a8452981510dee564c08281af0b72378c2479335170e1cb424c8842835f00f45508a091662153c30884b0820b00f45528a371542282454f854f02a22cc430884b10eee21343088b3d151e4c7c466855f0b9e194c2a789fd0bc2136c48788d9052a178c09387ad0dee1114499872d19461c644b58783035e1b9c4be80390b720e8408292c91d5900f65988b3d0ca6153c0a8890f119a1844288803d0b72159c22283a714c639ca1d3cb3d2b265b3201ecb3102a2144459e86530a9e243c466855f0b9e18443b686e3074e23d43fe90270e9a11ac27381a9007a1eb42158445096316e42b3403d967a194c466855f0b9e243ca7888f511f2153c3088f0b2b1214fc5498a8d152e143c4ed8a370bc6056c5d2896d09623e2401e81258b7215a201ec03d024a0412258c7fd0e462cf4329854f0abe2c0c2dc8de31aaa159c5878d610072111c1978787123212c457143a782a21b8c3b68b31167a194c2a7890f0c22157c4528ee10b72159c22287190f5a3c2c54b8a371bc62c3c19783a72c71144659e86530a9e243c466855f0b9e18445028a0913b62a4c98f88d91e2212d614a85e3024e178426d88f911ea53c40ad850f179d119e7618b08887f172470585e882a32ccc5988611167a243c0a88b2f08ce2a4c504855f119a173c2a985b929762cc459e890f0abe054459782e529ae23342e7843f11f2277c42c861108ce2a344e38a9313662c540268aff16721dc4197974f014a2b9c28a824b272d054621f8b3d121e23342af85cf0c22153c3298b330b723b0c5028c711412276c5188a930bc61aac98f88d9096a054414a95930d8112d63918b3d121e23342af85cf0c224c9c7438aff0ca6153c4528f391ac22814761443f967a243c3088a9f151e119c21f8b2e88cf23342af85cf11b20134172974f065e4daa21fc8cd0abe173c3088b3d121e2a7c54785e90f02236498f8295154a28dc4fe8aa11412153c32985e10bc6136c0938ec31bc648f2193ca9f151e236455083a111090be636783d915fe2b3417a83790392286428842719f12314c13841318a9a1f045508a9f148e28246868a8f0dfa15ac353927c80c7018c32596190855000e2a78c71151e27f4971856711b238c42238131126e24cc48e846700050ac68bc91571299098645089ea84b72e144698ada831722a47a94133911e2acc55d8a11157217fc7a940f795662aec3678a24813f1dfc0d38efa80d705040c94061863a53b43ba884680b72cec04f804100b606ac9d8935d087e51bc02287ad165e2ce45588ae7166e2ccc3b18b2b0da20be202dcb3b162a027c558805b01ee1c5c02c8ed91b522ccc9ee8b2b079a2b9c03682f7218a253c60c8acd064e31ac417405b813e2ac458a8013167a0104597805b05622cdc0308b3317fe0cfc3168acd21a22cac2de806b0b762bfca6b882b0eda50244c28b2c80d7004c59e8cc3215e171c80a88f1165901861588b37008217240098b2f013e2ac459c8b3d118a1bdc3b187af0da204cc8688b2b258a16f4a3d8a4300c201ac52d8587185212d4257826104b62efa099c2b1166e1b4437b8041013e2ac40098b3d118a0a1c2e68b2d1986155433185b712be2bfa02dcb2f013e2ac40208b39002a2b9c09985c9166e062c31a87630f5e1b4417c805a8c6b54545994313940a26bc825418b813e2ac41e6818b16660c4c31a8b2a86270c4c5998b1515ce0bdc0098b3d118a153c2de8625135e31a4684929f0dae1b7436f8b35202a4b74a048377165a24f433191df12323d2447f4625a87a359caab8acc8627004c59e88a120164054a04418b95ce027c558804116721d8c3d786d103160be62a786448317027c02dc05b165504ce5738ab100262cf458a88c52112359402d82f921a22cac599806d0b7a48c48628acd06262cd44508132813f004c59e80410ba623cc0219225167242944598ee106ee1cbc599818b165e29b457f8acd15ce2cb417a81c90aaa198c2ed8b372112) (ReplayFast.packedGroup 6 0x23346e48a5682af157c00f8003008e2cbc2a78b310c2223345498a0902ae295c4928d9315cd055e2af800302ae372459c41579662184454b8a370abe545c4ef8de0824b011c8f7898f079a0c4420888ed19ad000e09280030abe17540ab400382ae16ac09289df003e011c5978b310c22157c1d08003033e2ce41839853142608ae54789c90455067e308891312c6378a001c3a102ae0e8c2d5812513be007c0238b2f117a153c59886110abe23341d38b391226378c5198a311a1a294cad08a8f30a636fc2179557052a452c9428003033e2d5a1d3c84d060e2cca1d0c3a302ae16ac09289df003e011c59788bd0a9e2cc430886f71d86281450489c713b62a4c2f19327167200fc58a822b07423d4c59a422b807e2c540238b2f117a236c3d6978f104608ac57392970b110e8e0928d8a860f0e2c8598b3882af055c00f81250746277c0238b2f117a2cc430883cd074e0c1cba78b3319ae03e401689db16722a349934307879a011c59783071b2d0e9e00f89df008e2cbc2a78b310c2210d451883a6886b0f341ef8047165e22f454789fd11aa17842f187ad095203e466b974f1f5633bc6cb87150a310e9e1ef89df16621844b3041578746007c09283df13be011c5978b310c2247bc0ab8a968747007c01f801f1986011c2af88cd252e3f7c60d4307837a098659c8b330fde2cd2125c6111672154c59941d78b9231f2092c01f024a5dcc7668ea0824b049400f95ff2f1e42e40238b2f117a2cc4308855f119a17240eb865707be02ac2f49625152a42bc72287551b29075e00f8047165e22f42a78b310c22157c466865719150496591801f0abe233409292c103ae1b940238e5f1835075e372848d0ef6075cb9a8b62824b0494b1842278f621fb20efd66f1671075e2088311071213fc1b783071ced049600f80470abe23348b08777116242e41bb8a2d007f2c5c73f401f967a00fc4508b3503ae04945988611167a00f400f890f0abe1dc40ef815d1832092c37182270c9a194c51e8b2f18660b940de8b1519c62b9a125c03d03be05740928b310c222cf401f888b121e23342af85cf1f02092c5498a09191652ec578424baea62e0c2f44227807a077c0ae801f0ee2075c0928b310c222cf401f888b121e23342af85cf0dc61304694803101723e0496a8227088a159c5028a0913b62a4c98f88d92ea61eb41e682e5081e427c5978a752c2e178a113c6e30ee241b42f88edd0ffa23f20efd00b007d075e59e803d007e228cad88b2d02b705742c74125967a00f400f803f1142364c59a4103862223d468193bc807f007c01e8b31167a243c2af803f165e0134172832f162a18bc052403f803e21345988b3d121e23342af85cf0c22175c2a78653007e0e5c0928c6913b623e447a94f11e6e17842f1850f02060e8c5d289750f0e10d46b086db1231049601e8b31167a243c466855f0b9e18445028a8d11b2263c1e68309024900fe5988b3d0ca6153c01e834b121e23342af85cf0c222c540a88311140a2a3446c83cd007e2b9c092c38506860174092403f9662184459e8a8d263e243c466855f0b9e236414a8a2f140a194c2a7801f109a49bc79e85b925c600fc3558a9f24163fd20a8cc6913b623e447a94f10bc2178c0ad850f081103363b38b12803f00f45988b3d121e23342af85cf0c22007c4ef8151009a2cbc77a81d703be2a7c0668a8f13fa0c4446c85e3079a46d20efcb31003e277c0a8855f167a347448788cd0b9e29a20ebcb3d003e05442af89df1662243c46685cf0c220fe4ace81af954a055e51b9660819b2a7c547855f02a2013459e80cd1662243c308898e82a305445988b3d121e1db400f89df0c222ce475e855082a3157c01e801f1a4d0336066801f007a2cc459e890f119a157c2e786112bd205445508a9f14122a3c98f88d90f5a0f349f08d9700ba15a44c1945905ca38bc6bc4151803e157c46695e9019a00f418489df16622cf448785cf1672054444488f482a32cf448788cd0abe173c308888b114612f46f18a33146228245478567263e11145b540cd807a007c4ef8b31167a243c466855f0b9e18440a880cd167105462af804d13be00f45988b3d121e23342e7861115422a7cad08a8f0b29033668e959d11ea0fe44038ca716ae02443838de2803f00f45988b3d121e23342af85cf0c22007c066804d165e194c0a8807b2bbe22844f58b3882a3013451a40cd807a007c5988b3d121e352c0a88a35007a05742af888f1a962cc430885a70b920334699978f15f22ce20a8c03d0abe007c6a58b31167a194c59785a7019a17245988b3d121e31f2066c0cd18b9007e5988b3d121e18442af8151003e2a4c54b8a09146e055c08282e5162a02944458ae7007a05742af888f166218441134105820a2cf20abc01f151a31a45498a09007a2cc459e890f119a157c2e7804d165e2ce42a786532172113c4508e1c803f00f400f90b9035d007e0a8803d16622cf448788cd0abe173c3088157003e31742f486eb1cee353458a41578abe0b9458a968b00c635320a8c03d16622cf448788cd0c2205440ab858f035f2cc459e855f009a2cbc329854f121e23342e786111672378c5198a0904c2113a0abc03d119a157c2e78b3d166218440ae8b390b96288c42d8a992ac609845bd4151967a157c54b8a3702a2057459c85cb1446)) (q (ReplayFast.packedGroup 6 0x18442af88cd06e2310c07b805d2b42227c54986f511b602fc1e68d0081ef079400c830b003e02a40018047165e153c07f834480f3031c00f8019137602a40018047165e153c68b8823120a0fe40bc83190a4603dc3eb8f470faa01e43d5930f1efa3ebc94480ff87220c6a03cc6f30de201e455b961a81ef345c28e8523104624144dd87a7287e0a5c1b840c7803e00644dd80a90006011c5978e991bde2c540638d17104616ec764890507f25fbc1838acd166a22f42a788a903ea4b8443640c78032007c6f793591d322c544dd884d0152000c0238b2f117a153c59886110abe03fc7c88eb12f1e25fc17e823f115225f44ba80f712722a4c5028991137a294446d856907aa067c45482fd03ea0df45808de50e6a0d541fd83fd0a26031caa18236847f2dec4f78ad881ff02a459a801f003226ec6f780030b763a6458a831d008e2cbc2a780ff0d9a2bfc0238b2f117a0bf44548acd12e607d460385fb1c0221b207fc7770032007c6f793591d322c544dd8003008e2cbc45e854f1662184418382fd115203fc0de871d088a273c79540ff8b76153c0c180ff1599060e45482fd1326467c59b40ff8ec207d411a80111561006657380ff047e000c00f80470abe233400c8cb91d32172c178401985260e7c07f823f003e011c5978b31119a295c00c80c50b962ce454c830703060de4566418385ea22f42a7861104ce3cf41d588d50d0a077c56687ad179a16e429e86e512f2060c2b38569088a111c5e1871f0db629d4c5687a508d620ec314418383ea0bd45028c71177228c434793090d62057c0c1426785ea22f42a7861115262a54504897d1c8a1b6436d8acd0b724b8c1338bc30ad100664668a5705260e7c07f8003003e011c5978b3110322bfc17a801907422a4a00cc55f1f0222f42a786111e7a235459c81df156224943d687c70a7a1d74372872725ee282c0de801913da441438f43a1803e011c597854f166218442af8958873f02a459a88a9060f000c57f40ff87460e84001801f008e2cbc59880ff05262ccc45e854f0c221b3c1838a93264e2c3c17a839e860f153c504897d05ea119a07fc0a9003e011c59788bd166218441838b7b170e03fc2a94307803e000c0238b2f117a2cc430888a916120c1c58743a3803e08fc05483a1166218440238b2f0a9e0e9c00183af07462bfc4548b34875f3a6475f43a7808e2cbc45e86cd1d62345c411864d1d920e6c40b8905059a5d3c3d687ab11b612a481d43a3803e011c59788bd0a9e2cc43088975140a3b0c59943a1847e02a4001801f008e2cbc45e854f166218445718af315e222a41b58af71d324dfc1cfc5b91ea50dae45e8611060f244c2a9423f965a08fc05489df166218445038b3480cf16b41bc8066847f2cb411f829381522cd211fcae7166216b418380c5000602a4a8889df003e011c597861108ea1a6c222829312265fdc59c8a63166e2bfc11f8acc852716b49258b8b0f9d049648b8b5480cf0bd439286cf235a072450c8973113625d479584791326284c5288bf51372281422a865b00ce01bc65840a986d6007c0238b2f117a2cc40548771052502a6092855f01520e7a1b5c01f07a6007c3b6836b1a8a04942af80a92a2e277c0018047165e22f42a78b310c220e842228567140a34241ae43a1919a0f7c371855f0c22320446a83af15250dae09280a9060f277c0018b310c225062054cb31003e02a40238b2f117a3b5414940a98152007c371849b0eea04940238b2f0a9e2cc4308855f119a3e0400a8ed514060f7c45d830707d6120422184450ace28245498b3925762cda183c0031032007c023855f119a28b2054c01f008e2cbc5988ed5015217241d0876d074d02a600f8ed507be011c59788bd16620c1c00f883300063b541d180a91aaa1d2c791836b29990e9e054801f1daa0e8c023842f074e20cc52f859b0e9510be00f8ed516710e9e00f8ed50b92011c5978b31166e1ec431687ec8153007c00181251daa0e8c45a83950152227a1d0c8cd07be22f430883a0874723341ef801f008e2cbc45e8b310c221bac37185c907435e3c69985e90cae2a5435b80aa824b049400f83a1193a2ce21d0cb31122621340928003003e18442af922d1a263f04a108dff2bd22e84bc78d3314750dae37592530e9a52f498b9544860f1db4125419f9d862b5a0abc76d0b9217a4776819e824b2cc400f8d13024a395c59c89131b6a04643088157152a2a5c7228a371cf2067c45785cb13be378a0cfc9130eaa1db40cf41259a26007c0928771115e172c55e412596622ce44898d130006007c0238b2f117a0494ae08ba10495049659c8179162a586c34985cb1f7e37bc62e978f0b9234cc5b44003824a0e2c001801f008e2cbc45e8b3125ba35fc149c3df0495067ebc78d94824b000c00f81251b5a007c0018125031b067c0c6890a833f20f441f94a5006e522c91194fd0b5102c694a8ec90162313441e818c81630e14184815b194e4bd405891fa831b3134241836b0b51055e0238b2f117a3eac52f936a824b000c00f8047165e22f459886110abe055c0cf91ef11aa0f343d68307024a4a546cb818d248a3eac4199092824b2cc4308801f0006157c0ab819f060e011c59788bd11aa1eb48f783cd167204944c7932707120a245998a7505250c1e0238b2f117a23543d68e16833f) (ReplayFast.packedGroup 6 0x2a600f92250005019600d860680c31bac4108129093a2fbc74a938f1849007e2af800300262cf4030801f00ca27c42e380a9165e013437587711afe208424e839517de1a0cb018bb1259e51d2032c003003e21345738093119a157c00985cf167a174c7a89215009a564c7c88b3516662cbc367854f0c120be446c8a9308a60c8a00fcae700c2024c466855f0006004c59e8b3900ca174c0218ee101ee0b945978557003e2a341c98c6923ae0974b6640f78006024c0308ae700ca010c2e988cd0abe004c2e78b3d162a1c4c12f8393153e475c7d0804d04b9019600180130abe2ce459e881901ee013417286eb162a4dfca6b825f137a2a7c09a88a506a22eb4032802a826b2c2455687c100da50aa07bc8cd0abe000c0098b3d165e155c3048a9314124452032c7fd03da0192030cae700c2024c466855f0006004c2e78b3d01ee010c59c90231dc217ca07bc00300c2174c0498013167a3d4490a818880c3024c2af800300262cf407b80a9165e01341728089162a2b9c1ca8061116103de049800300262cf42af85c713e203dc3048b2f05ca022458a88472bc103de001801316722cf42a897031525024e0018013167a03dc597860903be024c2e38cb91672067cac98135047e2a346348e730c9a2cd459b938308d6143209ac19f03be024c00185c71972010c09a88190ef603dc5978609119a157c00985cf167a1b9403f81b90e362c54baa937f29ae06f46718a8f0d5a2b8a0cfc0030126171c65c801303be157c09a8b391ec613fc3bd804301ee2cbc59e86e32aea55ac0cf84e70e9206f411e8341016a50ca11ec6090abe08fc1258ae3047a2ab2125ca931366206457382f5313d08fe7188b36826b024c00185c71972010c0ef8135072a453a09ac0930006171c65c804303be03dc5978609119a157c00985cf167a564c4ca81b9204608fc3348667026a2a4c55091ef1d065a64945829507b6596c202893f0496101c5c6424b8d0a2f3a09ac0030126171c0098b3d119a157c2e780f7165e077c65c8043132a06e4811823f0c9a4e0c235928514a60b0409a928515822b744698b86847f4a14ac986092f263bac5508a9f151e3a0c718965b04b62afa0dcc5c71972004c372807f2d6a0d240d9409383be03dc59786090a9e23342af80030026173c59e8ee1049606e411f8cb90b56174c0498663041e284c6868a8f13fa2a848f784b51d05024e11f8777000622c41bb8cb90ba6157c0ef80f7165e092c0dc80131dc223342e78b3d15d62c0c5688b57156a0bd40fa86b90126265c4d58a38847f077c07b8b2f049608fc596424b8006004c59e8c27015108fe4ab81df01ee157c0dc8b39165e000c0098b3d1c762cd20efc0030026077c3b6823f0eee03dc5978b3d16722cb45c98b34847f077c3bd877701ee2cbc0018013167a157c466804318322b9c1258a2c83bf08fc0ef424b8622340c558823d80da08f459c423fa812000a11ecb370f6216f492f41df8006266c1a5955701ee306457380030026402c59786090a9e23342af80030026173c59e81df15622cb43318d6f02a228120efc55f119a0e5c51640f78abe000c02682e50eda1b8c58a80f72e9e077c4cd823d0aca19fc2228acd15ce0bdc55883a9165908f6001855f009a1db4a0441df8006157c02680f70eda50240dcc6e30eda2e4207fc01328124a5c77040f78006157c1728b15009a004c59e80ff252e35fc0cf87fd01ee3b8a0cfc6e30eda3b14813823d09cd03fe2af82e500065d3c58a806300262cf42e480ff153e555c42c40ff8abe2334547825f230903de54f825f15cd02a65738ab10c1201e65968dc315fd007e5968ee11666198c2268acc80332ce459a800300261c02001c00300f22ce2001c0f7003e067c07f864d1662244c03c80190152000c0238b2f117a092c24686e52a9a227c92e81b90b5216842e58d5b1d66241a0dcd2a3086e14620cfcb3100f202a40cf81df1709067e03c85c91662244c07b80190152000c00f8047165e22f430887b1033e154c3f68b7b0ae64a120cfd2b5166103fe00c80ff003e01e40548047165e2cc459a836b16661a046f581de82731cf41e440ff966216e4598891300f2007c0238b2f0c22378c45e854f146628c45048a8f13fa159c46a8fab26d6178422287ad0952146207bc079167201e44668a5713be02a4598861123e22cb2063d3871a720c6203cc0190abe031c03c8cb90eee4cca03cc55f018e57a400180a92a22277c00f80191376011c597829300f23ac4bc7897f01fe03dc58a40ffaf1e22f42a78a8505fa5bca07bc079018e007c00c830b0fa63b4407b8981120a26a40b9979b18e503de063801f0fa6006418580031376011c03c978f01523ac44bf82930abe57a4a8889df165e22f42a78b310c22233448092810a3a03dc0ca889f037203fc4db87f91886135439e83c9079a236c5498a8d148e282468695a112fa276c2b398530c720c046608ce881ff00841f0873d04d503de063801f0fa62404940851d00320c2c1cb807913be26ec18e80a90006011c5978b3101ee0a0401280ff00ba5974b3282a7110103febc78eb11f22157caf488bd0a9e184446685692b4228145058a21152631145fa85e311b604e4bb7812707b903de063801f0fa62404940851d02f20fe400c830b00f25e3c4ef89bb0152011c59788bd1662))) (q (q (ReplayFast.packedGroup 6 0x535c07b8873165a16ec2a681b681ef2bfc2af82e5162a5eec065800300263b8403088cd0b9e2cf45998ab1165a1f04138876308a6153400d864d01ee13ac5508a9f1d962a3c93e40f780c22ccc3b187c1165a157c1728b15009a00d446680030026173c59e87fd101e03dc3038acc81ef1dd45ae8664819700d459c4061806a2ce400c80bb01261db42af88cd006a01ecaad87e3165a000c00980bb1dc2006404992430abe233401a807b0b76173c59e854d00c22cbc1728063162a535c8118ee315fe2a8454f82fd137e2a3c4be8421313649f436f86dd013a2452030c54d0006004c05d80190126490cbdd876d119a157c2e78b3d0bae1824030866325aa0c2c7e74093919a00642af803500f6000c0098b3d009a4a1459780931672010c4fc8b0b17262c0a05dce5f003102d600c8c71151e1e22054ca931a1a043a049c093014716f455840938abe013459786090a9e233400c803500f60c7400180130b9e2cf45668ab115fe2cd48158b390022234c09640618006004c770855f0032556c466803500f6173c59e854f0c124b5427587fd0b92392410a82d105962664a6b80ca806b0064466855f0006004c2e78b3d02560134597854f0c1200d465c87770b56171c857952700c24b5427587fd0f1e39cc33198c11419018600c8003006a1ddc85788b10abe556c47989bb0256004c44e86e50dce018404980a3015202d41b3966a816b428c00687f302364ea4b2e40a9806e108c1269235001a1fcc7aa40a38062028ca4685452a0e4a1cadc808d0e420a646a440938006004c00c812b006a32e42e38777215e157c0268b2f0a9e23cc4dd80f680c300d4372889d0006004c00c812b1972171c3bb90af0abe556c0268b2f0a9e23cc4dd94f7018200c40ba8c7301ed00d6001801911e604ac03080930b8e330c0538035017600cc33e92c72705029e2d285a30cf24b1a01ac019000604ac00980930b8e330cac98061113a157c0268b2f11e623342e78b3d086202a4053803500624b1c6b883f30b420d1c37a864d079a47bc5468c69127623e413a9648814f171c0b48543014d02a62e38cc311e610c409589bb043222cca04889d009a004c19c930f03ca0f24010829f0c92107429b88710a860b5c053d2c7006e06cc05a409380c22274001801911e626ec095855f0126067c1c28ce51b9d024e00188f32f76157c095804d165e18242a789bb0de6024a030c1850006006447989bb0256157c03085c7014e2c7c184838516da31244c38ce4814f000c00980190256171ca9385ab0abe013459786090a9e23cc4dd8b3d119a024c05487ad0312046c05380f682370094a3840a78616153c4dd855f0b9e2cf494395b9261e09bcb2e82eb00ba21f4a4f87fd140a31a42754061830a006400189bb02563e444798cc300c215142a18037029e067c0538a47023606e41188eb11ad62cca0dcc00300262cf42af8019025601345978cc300c215140c28543006e053c0cf80a7148e046c9e18a8f151a2824ac988b306ee23cc4dd88cd0b9e2c54a6b81b90a9e2c245568ac916162424660894c83730bf4356411b8032000c09580132b26157c0268b2f0c12153c47989bb119a173cbc78231162a046c54f8ab116662bfc2de86f88237000c00994d7003204acac988cd0abe173c59e8cb310b20064001812b00262cf408d881d1669046ebc78781014e21344a1892314d6207c00c80030256004cac9855f009a2cbc304854f11e623342e78ab116662bfc36785bd0235029e00c80030256004cac9855f009a2cbc30488f3137623342e78b3d15262a849e191ef0bd20f3414a823b162a535c59a8b3310b20f5c65987cb103a2f3a030c185014e0064001812b0026330c2af804d165e18242a788f313762cf40b497bb012602a43d68060814f0064001812b0026330cac988af0abe013447988cd0b9e2cf43fe887102d25eec27580a7154105a60dc867d0d9205a42d141b9806e19e42f34185806200d400c8003025623cc0dc85c71986077c3269383030a168a0efc0030026564c00c8b3d03be5decb4041df8abe013459786090a9e006446680030026173c54f89fd0bc65dec1938b14837300c401a8003003223cc4dd855f033e0c241c29455016e33920cfc003003223ccbdd800300260064095855f009a2cbc30488f3167a2ccc22994d1140a342444341898006004c00c812b2a4e26ec7c8855f009a2cbc47988cd0b9e16ac45680a7152647bc1e68b330a9e5eac67340a7965e18242a780030026029c59e40f7a9ae0c6a054c6090a9e4f0c54980a7941234342b3845310d1024e7c8978f1666292463d8b8480c31e949ce8880803f19e4234401981262ccc57380610032007c94b80a9165e153c66940618032007c00192970152024c2af804d05ca33143b88d7f162a171c1bb80612f1e029c8ff8a93148e26cc07b8af1158e04d622987671f1503de2af89b516650066054801f0126000c0098b3d0abe03dc00c813505ca2c5475d85c70ce22b9c2d08c19090235e4bc78e41238d04d6597860901ee02a4049800300262cf42af81352f7216f45558aa911222ce209acb2f0c12153c07b80a9012623342af80030026173c59e81350c12153c5788e7d15ed04d62af88cd0a96155c73e8a93157628246b640198126006207bc0a9002a007c049800300262cf446685c52ddd) (ReplayFast.packedGroup 6 0xbc59b978f159a04d4525892b05f63314ad240358a2e15b419088da803f000c0098b3d003200b45998453005e2cdc36895a52f1e23342af85cf0112007c43c90d104e62b9c00a80a3222a29245058a09166a2fd454985c50e063c4446d831f1e5500b60018013167a006403d802f0006004c59e8019119a157c2e795a5166e2cb48058cb90eee15342d785d311622ac41bb80350dc604ac573806d00ca2b341ca856500220d2c0f6867f042211146c38951172e2e642138437140a282c5078099204e31a468489db125225a43fe91df1a6a01e41cb82e5165e09cc33194890bc200b420484af02460acc888822e80f3000c0098b3d00325694466802f166e2cb48058cb90ba62ac401a812b15ce1ddc03286e30aca19fc2228951141e26e458a974f05ee1892032c00300262cf400c95a51972174c55888cd005e2cdc596900b006a04ac573806d0eee22c41bb85af0a9a157caab8aff05ea026c1898be91a125d3c1728064806b16bc2a6855f009a2cd4597827308ea23c43318d0b0ec201b40458acc805f000c00c807911e6021cbdd802f00262cf401a95b10abe018c59786092b4a2cb459a8a630cc611d4222869a810f00bc00c800300262cf403dc5c71972569203cc02f0006004c59e801900f21ddcad24079805e006401a83150abe018c59786090dca000c45787190e3616ac2e985c7088a5864a688a051a1244cc032c013167a555c44340358abe00bc0318b2f0c12000c0098b3d0032233496e8c5d06ee16ac2e985c7006a112cad28ae700ca2ac43b9807880cb4b041ca40358032000c0098b3d02565692017c02f006a0186001801911e6004c59e890d119a157c2e7869d2b4a2ccc5668ab1014604ac22987670022013459a90d104e622843678e9114923cac9c481bd0f9627a458f8505243a2bfc37d8a00806b00bc0018013167a006448688cd0abe173c59c8035009a3e44597854f00c203145738b33159a2cd49c586cf039222845968c41148625d417a90ba80c32b9c0018013167a00bc4668019121a2ce401a855f009a2cbc2a784930d3a0184bdc8abb15ae01b4008837f293e45f45028a0f162a34244b492e901aa0c146a18091014e16942d19433254619e4a1d91e7006d0186558855f009a2cbc2a78c78806b35fc017800300262cf400c855f2b4a2b9c5998acd0ee204a40e4876703da00d41c587eb156222644cb40359ea20e52017c00300262cf400c88cd0abe007c01786eb129e1dd408a9043115e569457385c71042127434180ff08d62ec435d9475259e16c2017c01f0006004c466855f0b9e0134597854f0c1200bc1c483932b262bfc5738b3301462cd417a8f52805f000c0098b3d003200bc3be8b33166a22dc9c58ed6805f000c0098b3d2b4a006200fc00300262cf400c890d119a0e3c4dd938d11662dfc9ec85c72716600200cc0030abe00d4030801f1672010c00c802f0dd6013408740198006007c2e98019072222d403080350abe2334371807b0956024a017c00300262cf401a90230032007c1c88061113a157cbc78b33005e013443986ef0dda4094996402f8006007c2e98019072222d43aa803500862ce403086cd119a157c00985cf167a2cbc30480bb1fb2125c955401f816a2ccc001801f0b8e018406580f7165e021c2af82e5162a1bac05a8873005e004c59e80352f1e1b3446685cf00c9007e0018061019603dc59780870abe0b9458a86eb016a21cc0178013167a00d4bc786cd119a173c599801f00cb01945238d6a80cb2a8459c900b165a2ac456691ab0a9a019200fc6ed0dd6007a043c55f05ca1bb437585ab2f76007e00f8cbd0ce2021a07bc0b501ed00be0018013167a00d403080cb0dd6408c05a978f0032157c3aa8d3318da02242d585c7165e4f0c05d8a8d16fe2df4017900d1e75032e2af804d165e182405a8035119a000c00985cf26d6000c0098035016a157c0268b2f0c12153c59e8a931412032c59940b58abe0184371804d165e02d454991ef079a04c205ac8cd0abe000c00c803500f602d403086e3009a2cbc37386e900262cf45048a5302620f348f78a951c8a04b41c288cd250a2b2ca93811b13c104c603086e70dd21b8c44e8019037e04b41c28dcf2dbe4f82096c0610dc6024a05ac55f00c21b8c0268b2f0a9e000c0098b3d006a1b948118663070616bc5508a9f1a1a02d4107411b96b62d5c55a8807056102ee304855f1dea02ec9e187c116b6114c6ea838281772a4c504845329a1018601a8019119a157c00180130b9e2cf403080bb0b8e010c08d8b2f009a0b9465e867124fe2c542d084691a66169c240902324ba2ccc0968a93154257145d683cd15fe581c9f0947d2f8904b6bc78091006a00640018013167a157c52389bf219206f49658377070a317c425411b806a000c05d804300c203de59986090a9e00d4466855f0006004c2e78b39014639f2065c5dd1bed02ee05d80610032157c00180cb01ee174c1c888b50eaa043c02691d715fe23342af80030026173c1728b1529ae2cb47708b3d166615343e08acd08a616bc9d3801b0cee186c30c811b07aa24cc49f8ec10cda04c208dc47705ce19b40e38bce821f2cb459786090006004c466855f0b9e19ea07bc0cb0006004c03088cd0abe173cbdd80f7165e3bd4304867b097903de001801300c223342af85cf05ca)) (q (ReplayFast.packedGroup 6 0x1842e18b2d08ea362c4ef85d1156216ac02f80b5094635a457f889501160c4459b881113b2249c1c48ef2816b2ac459a831d143634344e28aa119e2257447a8b3701162bfc40c82f523863c94392872b180a156474f40a781462cf445c802d119a557c0018b2b00c2170c6c58b2d13be174455885ab166a2cc418e855524962d7c0cd8d111a1e284c686817f01922a8467040a380062cac03085c31b162cb401689df0ba2017c59a8b31063a011c59788bd0aaa492c0538a13166603243bb8b1511622dd457f839505ea1f248f98b3680c3017c0018b2b166a00b45988061159a028c0238cb9165e22cc59988bd06ee072405a894b1486293468489b924962a445968e99162902d6459837719722ccc59a8d171046193448283f9014e57fc1948afe814f2cd43678047165e2cb46c5855508ea16cc8d68e9f15fe0bdc01f8b148147018400b8acd00be213459a802d1662233459e955f1172028c5978f270ca6029c3c080b5165a15542d9924b16be34445098a171a1a055454789fd180e28cc1d588d90e5a56dc93040b580c200b4466955f166a2cf44509031162a005c0518b2f16623c9c0538acd0ec2000c595831d0112364457f831105be094a053c02d1662194c59a88a111722b343b0800316562cdc9bb952909661b5c4088aff03e62a7c5528e6b124e11945478a37165a0f6c78582df080e2ac449f85bf15f5028e030802d119a557c59a8b3d114240c458a8acd0ec2005c02f800316562cc418e808915fe39dc366808b166e20444938b2d01260b7c52293c92c9e10ec3db8b328127294454f858a81170c4401d8d91287612847bc95a9099650b2044c02d119a557c59a8b3d114240c458a88b9159a017c426800316560c74045809316660c941ec808881271ddc4a3408b959a2cd40fa8379167a228401688cd2abe2cdc9bb905f0c9a277c52c85a3138a36e2044c3791cd1018635e805f966a00b459888cd07be2ce402f8b3d008e2cbc79388bd00c22ccc13093270d9e1f043ab92ab03922a545468e4513b614f43f68d9908a21124642880b101203ea030c02d166a23341ef8b3900be2cf40238b2f16623c9c049806100062cac18e808b01122c8c9e4408b81162cc2049c00316562cc42e1808a80c323340168b3100be2cf40238f27165e2ce41ef8b3500c2022e4ef89f51659018657f808b00be2cf41ef802d16620224030408b86ee0de47b18acc8113011c5978b39166a000c595875d00ca2cdc330822680cb117c22e8047025e1b9444f848713a101860018b2b15fe0bd40238b2f117a23345988f27063a15e42be84f7071a0cec02e84fd17ca1f94a92974e80bf2ce446683df00062cac59a802d16620c7447588a12dde14f46c1875d165a170c7ff877b20622b3458a805f15fe0bd4030857909ee17f407480fc80c32334b77800316561174b718deb00ca2cba02fcc991ffe170c4759005053639b2016c31d119a004c59e80190b9a2cd4450802d00be569459c96ef09ca00ac58a801f165e4b0459b80872b6a010c60c8013167a2cd4450805f2b4a00642e6802d119a5bbc272802b162a007c9608b3716722b343af8b2f010e210c23587b1205656d40218adf0b4a2ac442f809100220182043c8a1119a301c5298aa30bb2247a030cb3d0b16210c5508a9f092a259454780d51e3a08fa02fc02d00262cf459a88a10032173445c8029252e2ccc8028acd1f220724008805f00c22cdc4a58811148631a462288ff1c7a210c326858d165901862e688b306ee072436792250052004c59e88a111720c7429c8061165e2c5406482f71522264c52889af046a3184adb89c712ea07c4830928c80bf17344598377252e2b340148b330392004c59e831d010e017c47788110b0a2cdc030974e810f4a5c56685cd200a0044459837700522ccc0e486cf109a004c59e88a1063a5e3c3e68061162a032420084031326294411c8c612a85017e94b8acd0b9a401400888b306ee00a459981c90d9e0d2c0098b3d114222e418e8df51486292c5268c4514b6259c49689b91c7a31848bc87312b6e08e4548832d165a11ac2378409162a17040af815500c22cbc0688b3700be308c35f8915095e0a0c499402d80262cf459a80190b9a22e457f802d159a0de4043884d00522ccc7c8832507b239a446883f511de158a043caff005a2b341bc8b3503ea0bd40098b3d114200642e688b9063a2334ad296ef205600ac4308b1507f2007c5978065025e1b9403d8deb221a117431b93f50e3e09bc10d87a5235e02fa03dc2771dfe341c0f04079973a37aa016caff05ea00642e68013167a0c7446686bd2b4a2ce4b778f61005a206459b87b100ca2cbc8c6801f00ba50aa032cb3720562ce4ad28b3500f2198c0328b2c80f31ec445088b92f263e3c9d180d7153d019636b88a11172193433486670bb21684529897d08d61ce42ad855d180901861888f79005e48942e68e77134618cc31b93f525523d1c137857d217e0f2c1e4840f054250ec5ec403598a6387a017c62118ce14c42509776805b1dec09786e50285007e2e6862118ce158488695252bc900665958003919a157c0018013167a173c017802d2f1e2ccc59b86d108a6007c5668061026a1d9c5738a4b17ea24ac54a8019009a2cd459790d104e6228401a40198006004c59e8019005a007c0308ae71666) (q (ReplayFast.packedGroup 6 0x1a459788c30f5a1f547a38185151a31a40f7924f071907be1888f79119a2cf4b3b952713be5bdc47c889f001a0fe43cb83ca835f040c73b805506223de403480f30de648342c4867521961a442449287035e02cc4ff943b097e07962a0852c835f0c4465383b32cd5040e96080f3167a01a459781032aae4a145988105170e2b0c5c24105919a2cf4b3b810501ca0692082c8cd167a59dc5978b310ca62284a99891e820703cc5988b3d165e194c3bb88cd01e659dc0348055020a0e041c48c9b2a4e040a082c0550eee01a408285c319de069602f8ae6820b2cf4597865300aa1ddc34688cd01e659dc03488c30622549c082838519de3fcc2d592030122037c915834307c64a1c3f9845f0afe13d40a188f511f21ff41fc887f05c60b0c63941439542343490b8b2c820b01a4a938b3d165e194c46680f32cee040e02f80550eee1a3459788c315e6040c629858080d306945978b3d01e604140d788cd2cee0614546806906960e5c0a189df166205464618603165a402c2aa8150830b3c2c598414380aa1dc434683110b8601843b880551936103c2068361028600da034c0f3020a2cbc0c28b8300d22cc43f68b3882db01a40c4816c835f0154095d38d094903ce079812b035e2cca0f0cf4304da0f1a0dbcb37165a402c3318f1e835f01542e6876d19de0d7c47b412b805a04ac57380550b9a13941c28cef095639da095c0f31665024e757809282533614143410597065e3a079c6f700aa17344668b2f167a330c4578ae70eaa00b46c28a5716720a1c596900b0cc61f041888e7717d62cdc337919681cb28d459d403f8822327401f4055822a233402d8b31165604140798ceb119a016c46382e5165e17fc0948055167a3f24a9389eb166900c6019803101c904a60798105119a016c1888e5b036e10444828e7f025e26a2079c10525822e0c8928129119a016c02082e5165e57a407983f90822078459e81611f92077c01a90c32a7103ce02081af1a66233402d81ab05ca2cbc1888905167a05847e4952703be04ac0798c0b0716430c31140f38a0657a40d782e5062207b410b827513321b3486180f282572cbc0ef88c32bd2400c47a809115420dbc1ba8d0d071607b4c29862303de2cd2094c2e5020a44945c192c1035e0c443fe8129042e0784095837483c3233402d95e900820b9477a8b2f07f2104459e81611f9223ec0ef8aa1006a3434a9c985324b25c440248b3482531034094412b82561e7444f41df96b62d4c5aa8b3f0d16501201ac0352431076e2ff8b30820b04143da88c703b6570402a41db919a016c082804105ca2cf40d28b35288e17f45958b2f16722cc40afc8a10ca627aa09ac6f10f2e00341e44105820a04d40ef4105835e233402d8709035601041728b2f118e076c02a8b3d02c256b459886532f262a9451b815f167a2cbc329888f020a55520efc1ab1cee06bc466805b0e120b941888beb1b221bc4b0388e3208e0fa460b808f2cd60ecc1dc837524021e9a09ace77119a016c02082e506221eb409a89cd1682190c3cb8854826b232409a81dbab82076a09ac041119a016c03488c7035e34cc0d582e5165e06fc59a8b3d02c2228459886532f262a840c48a4716fe2d2c56e81351719076e0db8b2a835f0b9408a88cd00b6279469d81bf119206ba0e3ce771b221bc4b03973f0fb906fe464805483733bd4b8841af919a016c5988b2b167a2cbc32980410b9205844618b350bfe22840d788f4836f000c59d81a5008217240b0805b18f90696188918882c3233402d87ba827301042e488c700b20c4447387ad02c204e41e1419f913e10ec0cdc579178a15fa0c8c05500b20c440c88e970c7e047c1f3889f11c61bd414e83c90d1202fa0c8c059119a016c02a8fc92a4e01044638b3d2d465e4c0c28fe5062206ac47089d70f5a3b6c0c88cea80ab010402a412195420484596416d8b922cf4b518383165905a659e8041119a016c2fe96a30356232447088e513ae17243d68edb12de05b457f83111fca061459c8169165a06241c141918b925a8c0c481698fea05a42bf4189954639145508a471b2a498a0c2c75511620e24699416d8bae172459e88c32d46229439d8aa31c8a5a8c87a8b3882d34c949818da282bf17fc59541558fa21b943d287a32756534a0a9c6e70825050e2418506823f18fc08f41318a5646bc34b412f82e62c82096cb65079504ae1e183cb07d205ba094c311059e0b4c08983c316ca0dd208dc317300d045659580031675043e5498a8d137e31a447c8c3a821742fc0ec83c881ff00ec9088bdd2bca0f2c71c97d481fb4e1c54540fb9936170c9e4857d067a076a07bc8cb0eca1b443d79077148629345228a5b13b6404c4dc8a6f18524a4c89086a52182218c157820081ab541406a40e98dae57ba06bc77d0835035626686eb259e15fc7d78437021600da068c30917d5032e68e8b232b2d02ee41d8ec8816b05b46f6830d0321029e17a822c81471ba444e8a7503c6142c19d40618a6a15ec2be84f90c8e04fc5fe405f80be2cd40018b2b005a0c7446680610b5617442e1801513be2cb46c5847501462cf4aaf88b9014e2cbc05a8b15014a03243be8a13153e165c7d088f91b3a456c048838907f21ff40a9820306de29fc26681a4816b028c0168b31014e2cbc59e88b9119a557c59a80031656) (ReplayFast.packedGroup 6 0x2a3471c8577283e17f43f988d919460f34051403f80aa326402a80070622227c0308031007e22c437386e90dc6373cb6f80472a4e016459d806113be231c3668b3d0eaa1ddc3dc90232a6257642bf8705154217f478f8a53139501862e68c8318cd00fe0038059008e557c00380591676277c463831100aa227c0238b3d007600fc37786ed2bca01841fc840d006e38e42fe807b8bd22a34634900b11f10186188977918e500fe01880070622015444f803b1b9e00fc1fc8c0b036a1bd47f293ca807f001c02c8b3b008e00c47c889a72a4e277cbc788c70622015444f86cd167a57b423b8a43151a0f3437f86fd0bd206f422285fd1b2e15fca5790bf057900c6003838911621dec3be8775143d001e18880310822001c1c4862724820dbc01f8c7302de008409e91f4807f00c42088311000e0e241b792411ef202cc5e98904800f00c4208805506220184003803f120a39fc74b88e90a5604bc1f39195006d00fe0038061006210440098311067600fc0a580f125ea329c0b783cb0596085c5f58c72807f1044188828919ae04fc0b783750596085c5f5827a800f0184018803f0822004c02a8311023e0cec03d8e5b016e03c466b8729027e001a078c14b07ed02de018841106224bd40788ca680f73bfc37982771879018601884110622018405b80f3158a3bfca91827717a604f4a7d8ca723aa01ea079c05500620c4405b8f7900c21044009889f01262fac68185890a6a3a6c2bf80f52552085c6838a80816f00c4208801300aa0c4405b889f01e603e4b03843b24e103e607c9737245610eca5740f98796213c6398e9d16cd03ce01880550622227c03084110026329c1b7838b0a6a3a6c2bf843b1cfe241434389a8816f00c401f84110622396c05b8375041a3c3c9a9813d0e52001a05bc03100c200fc2088055062203c499592f5071614d40798e9b016d03cec48817728d903c60d8812d1e1d0186208801300aa241473f81bf11d21d0441e89a925fe3b74a51403180c22cec02a810301e606ac03b8031165e01045c181610226016c69988e10f5a05b459c40938ba21d0a03bc85d0fe900c60308b3b00aa18fc2fe805b02263f240208103170617241888093113e1bb40b08b2f167a230c596855507062a7c4fe85e301f200c40c7811b07165c1403b85d101e1046e0308b3b0082058402a8103170617240898b2d00b62cc474b82810bfa2cf459783970236042a089c06100aa0c44049889f02061bb45c1805b0b86044a08dc06100aa040c5c18ab100b62cc41888093113e1bb42d585b5165a044eb038c370b4a528c894410b8ca615544618383154a27ec2f085e3146e400c35586a90246404426b90fc820703cc0308b3b00aa040c2e188e903220152081c0f300c22cec02a810327f2064402a810300c22cec9fc952700b6024c0798311113e05845978b3d1186042c31e92a91001042e02a83111ef20e2445a87550c4e4fe444f86cd008215ec2bc941f2dbe423cb87911b07f20ec40f6959d1e0a2a843fe87328207018459d805b012603cc02a8161035601045978b3d11860c440f3877f0d1a30640858f790206071c74b857b00ba42fca0f96df0226423cb8783cd07f2567455089b315ce2ccc6e38acc82170154188889f03561bd421d93c90321040e1f387e104de0aac44982ee81e7018418880550126227c371805b01e62c8c56940f380c22cec188889f0dc60104681816100b62cbc59e88c311bd024e1888c0f1cb6024c02a8061167603cc9fc83891fca0db2079c06100b62cf45978b310ca62cd40498061167605840d58041165e2cf446188a102062a7c0798a45268e042c5998acd16721964573410b8de6046a079ca9f12820154188811f0356239c07987e10de607ac08d4103adee5e4a079ceb100aa0c4408f804111ce3b6c09c409386224aca034cb3b00821c2c50a8b7b0ebe2b5a030c069119a2cf408196ef020623340798b3d2cee01a459788c300aa0e5c030810b0b8658340498653167a07944508b7b02a22e120f2cb2f167a230c46696772f1e06bc54f88f5317e054459b41af951e3c2a0a8cb2f0c06233459e96771d0e2a34634895d1669024e758978f16de2dcc5b88ad50eb6024a085c10b165d050e2d985bf1569042e4ef95272f1e233459e967711860d2c0c28a8d18d223d40a8882c80c3040c03480f3119a01541888f79035e39dc379810b1a0e01848bb84f316f21a44244814307860f1413a97372e1d050e207840d028501860858055035e233473b86f306223de403480f303ca14942bc8061279213d4277840f081a1a44244814283cb233407981af0216341c02a81ef1cee1bcc1888f7900d2170c2e88691091207c42bf90bf0a6a044c1e4840f006e1e843ce81e483e301542e885c3004a0c447bc84f509de07c40f98389115a3c0a0f9c311252e480a0f8d22b0166044c0a1d43b1e7d042e02a81af119a07bc73b86f306223de40798b3d2cee01a459788c303e2549c4ef81f31ece16ac10085d1002a042c2bf8647027e052cb3583c501220fe4a8988f902862d4a085c05506223de4a0f96df004e480c13782e90efa042c12a420180aa3d9c1888f79071222b4610854705420cec13783c900a215fa0f9c3111ef2040c23141f180aa0c447bc806901e623345bc838c83df040c02a83111ef223340798b3d2cee))))) (q (q (q (ReplayFast.packedGroup 6 0x15d44ef814d02fa02d448587bb030a2a5c054ca37198e2cc2030c06100722f74185803f04de02a421b847f0afe3a5c05940a980c200fc3cc803917ba0c2c44e80311f7a02dc137800720424a9422c80a9119a357c079890501d503ce2e6947313e103ae59e8b2f0f5a1a443dd852d030a14bc43b8a97115e28dc2d59335166102a659d805b00822414348964480c323a401f879900722f74185889d00623ef405b8007167601846c48fa91622242c23f8b3d00fe12ea030cb3b0f5a22745978fb1029202040a080a900c22cb2054d2a50aea27c2030c46b086e149c28d8579121601842d58b3d0f76387c7908184811715e47b384fd09de1e8a01cc0311f7a3de444f8d0301d60f14045803914f615e49548d0700623ef444f86eb000e022c7bc8093007e00e429984890af65b7ca0f8d030af24aa427980eb0f4202dc13a8045120a1a440c9852d02f600da01cc0311f7a022c075803f000e227c37587a10d9a02dc5978aff0b861734a888039008206ac48296a3167a2bd44618a6915ce2a8417a86b312f900e60188fbd1ef203ac01c80f32cd501ce45e85cd013601cc55540398b9a170c4ef80311f7a00fc05b8b2f113e1bac00385ab1ef2022c04986cd0072340c04880c102ee053c4858b3d167622f4003951115fe1eec59685550b2603e4a898a1705fe0d3c2028b35180e2ccc3ac81ce811700c407583c5079a3ef47bc803f016e2cbc13785fd02963a5c9fa8027167613e445e808b01ea59ac03d857d01224bfc2d5890b167a1eec05488d881f315546c7859281eb00fc018826f1d2e03ac7bc80f2811700c47de803f04de3a5c07583c50296009c7bc80070066022c079d20d2849022e045966a81d700fc00380311f7a227c37586cd1a063de405b8b2f04de2bfc00680510772009c91f807b2a2203cc74b93f509f22cec4ef857d117a16ac2e880ea81e700c47de889f0dd6001c7bc8051007e09bc006802700f6544468183b9247e1e5c36680b7165e2bfc049857b11ce16ac2e68b3b13be22f4075cb2d15ce15549ab820e816f09d4137803b2f9a50b401b85231c72579c1e08f78807f00c47de803f00aa2274b738bdc80ab3de4af283ca807f00c47de803f00aa015e7bc80510795015602a803f006222741858bdd0f5610e42bc85d1260642fc02b4055807e2cbc01885fd24a215dc05b802700aa0aa45da8f4718ee0f0c1e38b3b0c8e2274185816f217e004c3d5866b1a5e2cf4adf80f515cd01567de8cf90f4a4a1c5ef889d0de20144a12403f80aa00fc05bc4fd09de1e9a01fc03100aa494401f40558afe1f7c782403f804e00fcb5a9403182a36242bf857d0b9a191a01fc031004e4f4c7de8007113a1bc437586e51e8a02dc3238013014500c64748031077e36441de8f7900a2340c003817100aa02dc00695e5007e19040098647097e506c3d340b79e0a15fa01fc00700620efc1de8f791b225794028800d02e2015401f8b3b113e1bac6818c11098d00fe7a387a7007e133c51384ef0afd00fe3208523120500c601f8007016e3de437883bb0062170c20f80550f5610e421e8eab0afa1694b4f8358806323a405b8f7907761bc401f8031165e0fe40038b3b117a03e43d587a90ffa01543d680eb006605ac0bc841514ae2cf477080f30e762a7c5478f970bfa15e422c854900c2061207ccb3b016e3de41dd86f1007e00c459783f9098610e42648c11167a03cc2bc8f671d5615f42fe930301f2295c71f81a481f312a459788bd01ea2bac248866324f2486207ac4a9117a00b46c28bd716662ce459687c10aaa198c41240f3800e3b8459e8b3b117a0e5c2d585cd0ba2277caaf810f030a1eb459887a50c062b9c3fe8b2d0756042a05bd6b50dd600fc47480b3834a2cea051cb3b0b9a00b486b89f1012646dc292408b80f603042e891e9012501ee2e192ee80c31734361403f86163de40038d912ef65534906966b02ea00fc02a806104de0ec491f406187e21e9ca0d928680ab2f4c8f2403f8f420fc494384ef09da15fa018c007008e00ec2118031059a0fc494384c527d900c66c888e9167600ec02383f9000e190421191e5006217d42fc84cd1bd65ad404986eb007e173401689f121ad00fe01d80070a661a4a018c047167a23a459d88b9000e2bfc45285fd0c4250b4aaf97e92d6a184c37583cd139a23647e28a8d0bd631a447c89df0b864a8c2d04007862201540038047167a00c47bc84a11af2340c315808b2ddd00c600380550622016401f8385071601ec29a8031109e50b4a6a4031800e016459d831100aa227c030803f07160e1403d85350cea14c44ef80472abe00c44638b3d022248ac1ba81b52bca1bb421d819f2a4e085c2be85fd16620b1416985ab115a4bec21f407b807e0e140038059167601841c58031118e0c4402a889f008e2cf401d83f9081a00dc03d8111217e14c433a955f13be028c2bd819f0afe148445695e5088a118c3868dab004a13cc7818f912f9e0752051c5fd0bd22a346348e1111f101ee02c8b3b118e011c59e87bf1c7217f4310955f13be01ea030c03f070a001c02c8b3b0622015444f8047003e1b8c54480a300c2017cac240a38dce1ba4af28c73160e29e2030c007008e016459d8055003e0c4444f86e3006200fc1c28a890dce1ba4af2955f118e2cf401d83f9081a0d8caf680372cd6) (ReplayFast.packedGroup 6 0x3de437883c1007e1ea421c805524a2429a02ac0231ef20f04378803f0f5210e42618d9101020c2c02a819b11d2191a02ac0231ef20f04378803f0f5210e418585cd0afa017402b9302807f008c7bc83c1004a00e43fe8031000e1eb402a925109fa2ed47a3803f167617f457f8a5700c2004c2988b3d12364e8a01fc03100463de41e0805524a20c2c5da8f4709fa1eb401280390ffa001c57f805d260615dc52b806118ce00fa030cb3b0bfa277c32393a3057501567bc830b004601542bf857902762f1202ac7ad0046116422e8055176a3d1c035857b1ef20c2c981802500721ff40188007116622bc85280e714ae1dfc41a88370a9200dc365803b13be0182035c0231b22009401c87fd0062001c2e689df14ae018401d89a92289018659d8b2f017e05cc0c28907151a2cf47708c6912b5015601c802300420424a1d88e90ff5008e6c880390062001c0358f790616008c3ca8793078e0aa44e68be100aa116422e80270ff607a40a38c25104e21bc435857b043a22c446e8f5e80ab15fc2bc81471789008e018803900d63de46c8802300c201542be857f11d217342e8807880ab116402a802680f316ac0408b2f167622f401289df000e1bc413f8f79061600e43fe80310bfa15c4323833b17ca130cb848b1108d614a4245883310422cf477080792a6205f447a8aa1154a343451b8e1f0d562d4a030cd91006200e40358081165e008c7bc830b05e61bc421380250ffa001c57f805d2606174402b88e91676277c03088bd11560224137879f004e135422c8b110af22f9423585fd0152208c4198b3914ae017c5788af30eae4702054c46b0ffa2cf457f88ab0aaa2cec45e895b0f762a8454f93a308ca34344be89fd052a2ccc2cc85e30daa02740938bbe81131bc41e387a9187a10e42bc4081816e2f1a030c0251659015e7bc802500721ff40e9803f965a2cbc022801327d6001c7708b3d00b617441858663007e26bc63488f515ce295c662802c807f016c18582f3000e2bfc573802d10ba23dc5668b3306f23962011c031007201ac7bc830b0de236440128007004600fc0a38149010205041e380ff11ce09fc13a879f00c211742ba8057011227c4704408b86aa34ac59640898a56147c361405780ae01e659d89df165e22f43fe8aff167a3b84348817b287600dca98883511ea27cc4ee861c80c300c401c806b1ef200945888eab0a5217342458037106603aa01fc031007201ac01f84390f3e49442bf403f806200e40358f79061600fc474810d016500fe0128007006200e403586f1007e174413f85cd0b5636443d480b7165e3de41da97090ffa2cf477086911f920184473814d167605f44ad87bb01522a92039c073200501862b88145162205ec616403f9b2200c401c806b0de21ea405b8b2f2e12008401287fd000e15ec03c85fd1d2e4fd40a28b3b13be22f401f8057167a3b84348817b287600dca98883511ea18741c38bb280af2cec59787fd021a208c45787551672295c0308057152500fe59d8b2f004a00e43fe80070122138c05e8177007e043441183311672018454980570eaa106c6994061a6c6061202bca53169a015c54a8e45166614f48de4057a64e2cca01fc7fd167a2cec45e87bb165a40748014025807200c40038d91007e009402b800d00d5015e2e18eab0042008c378845d087210dc11997090b4a16843cd808128e618a4057852b0d2d009601f8d91007200c4012802700f6015c030806b97ba37c4b5a40619b2200fc012802700f6015c01c87fd000e2bfc7bc86f108b2130c1859271162211f45f2970927da4c0c74b93f508d6120401b8b2f167602bc45e8c370c9a02ec59e916f0f7604c447a8d7715423e445298b3319ba2cd202bc0511ef21bc4261979e804b00fc6c885c3006209bc01285791d36015c02ac89d17ba10e4b6040258062170c01f806107ce09bc012800700aa213c44e8bdd2d822f1c134843d0c8e169406e81b280ab00c42e1803f00c20f9c1f0826f004a364401c8007076e3de4681805501c202343238bd30145018613783c3078e22745ee96c1178e10f4490403f8b8600e4018879101121e543c9896f113e5decb5a83c7007e009c5da8f4718ee2cec030806b162215f424090bf1072017c86b406b8b8610dc14385a10bda0cea030c5c30af23a6c21b90bf2d3e169201fc02124a20f9201cc031000e3ef401f826f04ea02dc5978039113a2f7403085c300d61eb404480271d56117421b85a50b4218a4119817723621eec04091691d2e46c42228b3b1abe35dc0c2953f166a2a4c5998f910d9e56f2044c4fd09f501ae3d18ba309863aac0134061807e00e41e08bdd113a00c47de80b704ea09bc00380610f462e8c26184c9004e00dc75585cd0ba209fc482869102f605140a0857e80c323a401c8bdd011210dc01f827500c200dc1e0889d00623ef405b8007011615fc2bc85cd0ba209fc03580b4811700e45ee8089086e00fc13a8061006e0f0444e80311f7a02dc137800727ea13f404580270ba2051413f80b582f624143484089807e09d403080370f321eb401c83c1076a2f74185889d00623ef405b826f000e40849528459004e23a459d8d5f016a15c40a289f115fe035c10a80170ea60c3c7c881771216022457340b5816a061c22040b5965e02d44f840eb8d2205ea05ac5ab0b9a)) (q (ReplayFast.packedGroup 6 0x1734bc782450b922cbc039cb3316622ce43b187ec80df1dd47ff403f80721dd47ff803e80d7170c7e1403f807e1dd401c800d115e1734037824500e62cf40128a5700d501ce006806f048a00e43ba88af0b9a00fc59d967500d701ac573406f80722174003803f16761dd445785cd0b56206403780252abe2cb45738007004a3b8459e89df0072217400688c715fe0bd40398aa1166e23d449a8b3080e726fc686808b03da3b143b7948f08d600ec70f8b2e80df00fc01c8775115e17344ef85ab040a2174006800715fe295c45d8073167a01bc59640738dc600e445785cd001a074408c85df03320884349842b02e60782037c8ab0dc6005440c88eb205a2a844df8d0d15ce0bd404581ed1d8a1dbcaa8902f1c5611ac58382a31c3e1674b288b2e80d7001c57f803910ba00fc59d800d118e2cbcbc7818500de01cc0f68a931a1a277c3ba82f5165a15544be86cd0e9e11ac035859880df0034463800715fe2cec597978f030a2a4c40c8ae700de01ce4558b2c80df26fc984806b80d65c4c5a9406b85ea34340358b2e80cf2cb4686806680d7049459680678aaa4ed44be86d1157d00fe006805900724fe4022885d000e20643ba8845115e16ac01f805700ce04645968ae7007221740038aff05ea23ac9fc8775001a01645978045043e1c8c463839711562ac404d93b501f2286c36689c506f60d4c0539309135206840a781fd131a27542054067908a003402c8b2f0082172402288c7000e2cf4b518ee102d21cec5528a37165a456459c40578c9a2d6201fcb2f001a231c0038aff16e62bbc5b78b5315720bd436888ab01360afc07c83f90c9a241c7e44039800e2bfc59580031676016c0d580392b820464326803f13ca344c47283cd00ae2bbc5308b5280af000c59d81ab05ca2cbc00385ff283100fe01c8b2b00062cec08c864d00b65704af48e5b03a2003402081ab05ca2cbc2a788c7000e2bfc10a803116820fa46f6803f167234cc00b80610bfe015c02e806701de03b4456806b115601bc23589550ea206744d4406f8bfe38b2035caeb16aa2b4486380cc80cf17fc326854f01223d6c0bb93932cda019c5758b55019a2b42033c8ab1fd603e2030c63b16a5015e2a785ff0ad2015616d8a0a807f37b41ca8fa5011e3e4c4594039800e2bfc59e88a51656000c59d804100b60b94597800d2d462cc459c80330ca6451c816403197520e5496e40258ee220a472b8ed1250238a4a468d7f1106149c12087508047006402d400d8046003402d402380462cec006c003001a2caa011c02500aa1eec00682e5165e009402a8b3d1186001c57f88a5007e364401180410072018447389e500ae2a9451b80410061018601c800d05ca2cbc0128055167a230c0038aff114a00fc6c880230356010403096b50dd601ac0338a6880d7609c035406780ce2a82035c5cb29c1019e50482e521a22494573406197be1bc42618e25113d015e53488f50dd648bc3fe96b5042a526a02ac39b14fa02ec48340398c9a015401c8b3c80ab0034832403f801a0b940e64025801a0b9459780250067076c5954025801a00944f288c880632ce45958de316610096011800d05ca00cc0128b35209e0432012c00d05ca2cbc59e88c3000e3b8457f805505ea00cc018803f1dea008c6c88b2b165a2cc459a8acd0b5a0bb4375922f00ae284c54f835709d611ac3fe802480af16b44618a4518e227f450c8c4b00de1784222842d09b210ac8888fe9166501560d58ae6806700c401f800d05ca008c0d5800715ce238c1e68032807f0034172864d1f9200e64818a7d120d00ce59580411dea0cd459c8b3315fe0bd44548033018a2cb45988acd0b5a019c0fa8379147e10cc7ba84b70f8a4cec518912c80672bfca0c8804806300341728ef5004606ac020800715fe2cacb518ae7066a232447189e5079a2f8ca888b3516722ccc17a8b2d16622b342d681f506f20724219933b10ad008e6c88be1176a015444f8bb5119204fc3ec8be10082001c0188795078e0b5453e8039007e00cc2958529004500fe3c98bdd001a01844244039801a0b945978031176a232409f8be10f2a0f1c53e8b3d07f21e4c5ee87d900823f24af487bb00ae077c235803480632ed40068d9117c2015402082e5000e00fc01c8031120a240c1dd8457182100e601f8bdd000e36445f0800d119227945da813f00d601543ec804105ca1d4c21e87ab04ea0eec48287bb007100fe5ee80071b222f8400688c913ca2ed409f806b00aa0e6ca4d803e80d72ddca5e83c6807f010400687d905ca001c17987bb007d01862408057a1be4a9202ac89d026900fe5978b3d20c62cbc4618aff114a29a45508b2b165e230c452854f110900e659e8b2f1f9200c4012846b2bd2077c70f8a1709be2caa018cb2f167a230c57f88a512c100968e2874a804716842d485cb1ab5003601280390ffa00c40038d91004600fc5ee8deb2d6a003402895e5011a1bac3ce8bd328760f0c02a8057008a4fd49e980a280af17f41e68b3d000e54447e480570c7a2cecae3846480af2f7c323405580723644011803f011a2f4c59e943b2d6a1bac6f5805503565bba02acd91007e024c01180512d6a15ec01295e5007202345e985cd1f922cbc00386eb2a2250ec6f587fd15fe23a42e685ab167a230c59d861d2b8e01ca01fc0230062) (q (ReplayFast.packedGroup 6 0xf600080070042544457f803d00822cec001803f165a2cd457387bb165626ec02380c3159a262c515403f804200f40208b3b13be000c000800d000e2bfc5968b3515ce2cac01f8047167a1e146d28ab115423434251403f9662000459a800d166e0084596803d00822cec4ef88c7072e2cbc7938555249616cc5948a13151e27f40d785e30f7a048c43d403d80420004006803d16722cdc57381ab16761ec4723403d95ce06ac52b4025810a134c4e9402380820452010c02300822cec001803d0042000401f8061168e2b3c5a2875b0049018601f80211ffe1d540128b32807f008c74c8b3d00020034b0540258046010459d80031656008c0208b3b1d322cf400680212f1e213401e80011d62231c0038aff072e32641bb8b37166a017c5668ae720be07d46f78a5114b22ac45228941125a004437f8a670f1a08dc0e082af05c2267413140238046170c00685c9007a0084000800715fe009459d8069035600fc59a8ae70ac62b3201fc021166500960068021007e011c5978025010d00fe0108001098d009600080210026131c02d402380460b94597803d00020034463800715fe2ce401f8b3b14ae000c5a48b47159e00945a1403f965600f40038001001a231c0d582e5165e153c103403d804200f49fc803f00c200342388b2f1676021e2e48079af1e01ca030c061007a170c6fd8ae680c300f49fc8b3b00af000402f403f8b861af4143403d9656000459a80031676016c4f281ab05ca000400680211d62231c0038aff216223941e68ae711522cbc2a782f5194a04ca010c02105ca2cbc000800d000e2bfc01f803d0026016c2e38b3d000632e4ad28b49168e55b45678b4b1c9e4a140438de4807b00fc010800700ae010474c8b3b007a2caa02bc2e5165e000400688c7000e2bfc2e49285022a06ac5738b3505ea22a40288b4b171a2b742a7916280a32cac2a78cb6807f008401cc3990229009634a8e192afd0086010884503fe009459d40218b86008422e857d1d561b9cbbd93028043549401040278b864efa012c001034900860128bdd0b86003401c96df0af6009c010814b1a01009e01c96df00f6009cab380392dbe01ec013803f0b8615f4c138bdd000e0144ae488ce80a3170c00093f916763e6c022c02d15cd00fe01c98272dbe00542e1857b0afa01ec0128bdd0002003400396e3116625143df889f1c1a4d7c163870f049e0e5201cc5c300024efa012c5c3000254940289737169d000600087ad004a1b8c01c81fb0855009601280010f5a0034bc788e3167500960068001004a5e3c59d87ad00722f7c31e88e0804b00043d68025007e00e4371876d08561c6c22f845d03b20a940f18bdf160a03c474d4001800200e4012803f11ed00060038039007e009400080099c7e38da000c001004a00fc01c800d118e001c57f85c90012022c03c8059165e015c5988b2d1a6601842d988ab0aaa011429e8a7114ee28ec6868a370bfa18149da915d0b26164432d86af11ca23844eb809d08d60fa41f397271622067c5588093032a2eea030cb2f1a6601146ca806080f3009459d808b001a1724000803f118e001c57f8d33011a011c03c8b2e811b00fc04580011676277c0068025001217244638007167a3b8447a8aa1011e2a8a045c009001a1724000803f1a662cc40458a4514de2522045c08b165e011c000800d00b2009459d8b3d0012172401f8039011a3ffc537897b151e2ce493885fd0aa1022eae0808a811f291c722808d966234cc6ca973b15ee0b745bf408b800e2bfc59e88a5001200342e48001004a00fc4638d331662194c47a818916710026000800d01160024ae096a28117011c02c95c6801300fc699800d004a231c003800915fd01e602287ed00c101160228af680132cbc5738009008b2e345ad8ccf16fe023456e400985ea2cdc5998acd165a22ac998400180021b8c03c400180022cbc0038013167a003401c8d85008a016c2e68025007e01e43b6914f14ae0e540048b390aca06dc5bb867f0bfa11745ee809314822c1413695b880f300e409480790eaa022a046c5550da230c2045c001000e2bfc0098b3d114a003401c8d850b92011402d869d004a157c4638a570e762b9c59b8b3303962a7a03cd3ad007100ee56692a7166d000601c8d85008a004c006862118ce007c72d96552bb61fc433986ed086e00047784025807200340d5830b167600942e6807900762cbc89e918c80f31eb4bc786e30eda33da01dc00715fe00940098b3d114a00e40d58d8514ae00342e485cd16760c744638397007640b454f8a8f2746182c30680790dc61db48a78cf71a361c7422f87f711ae0a041ee4079801a06ac01c80251b0a295c0098b3d000e2bfc452803b205a2a8c7228b3b0b922a7c9d1860d0c162a3c18e803f072e2cdc5998a1d159a2ce4699835a807700940098b3d0cc62cb401c80251b0a001c01f80c3056a08241434025800e00fc01c80c306162cc40128b2f00762d4444f8e5b1ffe441c37680c11c95009601c81ab004a2cec003955f00fa2bfc59e88a5007e030c0068653011640b45748a9f2f1e06ba012c03f000e00e406181ab16760c2c0238b2f004a295c59880790117180c00685c913be02263168b3716722ac42df864e81034ed45584079949e227c883806a807f00e4006803f035649fc0388d471676) (ReplayFast.packedGroup 6 0x44937806d25ee33d406c8a0b038a194432a81811c8a27b455384ac805b011c5978b350016000458a8a5715ce0bdc85c95ff18322ac42e485bf00562cac2a7926f00da17fc5028a0f086625a41e68b3711c62b3436b87ad05721a8c809402b99323ffc544877e8053002c013c385215e41ac4b8400b80822cec0018b2b166a002c64c401d80262cc2005c01d0b06004c1c28aff000e002a00ecae70082020a009c001162a004c02d88cd0006007452b8b2b1b0a00a401385cd005a2cd45998acd11662b9c367837707220e1457f94d705fa1a3c77389c10a66301c31993d708d6091a00ec05b00062cac0008b1500262cf42e6801d1b0a009c45788b306ee00ac570839115fe535cac9803f005e26fc5508fcb0c9a003c48d402f80022c5457f82fd22f6317c8558b2c8057007402d8d85008900762e68001162a016c45f8013167a00ac0178043009613947b08aff29ae4dfc40c8b2d0d5a0074573404b805e0a1c59640438b9a016c466801324fe1b1c143861c805f016c4668013167a1734015802f0d8e49fcb77402f805617340098b3d00b6000458a802f009601dc8eb885d15fe535c9bf8377008621742e6853910e500be01585cd00262cf402d8001162a13947b08aff29ae4dfc40c802f00872cbc90c8aa1153e26fc00e9071155500be2e68001231a188463382790386567a015cb390056014c597402b959a2ce401785cd00262cf40008b15231a35f40218b2d201600ac57381ff2ad233bc2698ab115ca2bfc57e8b3680871734633845f0c4244348c68001008619c489c95fb022d014e01785cd00022c5402d88bf00262cf40298b2d0086019457f94d70b7622941d6802b0dc60ad4a658ae680cb173402d806515ce017c3b686e32aea59ea032c5cd061233bc1c2937080a72b3437b8001162a160c33185551bd207fc55885b70142374480a8cef15fd00be0098b3d00b6000458a82871a66014c59c8b2d159a2ccc80584bb0f8237a433b8911156200442db80650cc615546e88aff070a00bc1848cc907f22a0c653805d0122088a017c5b700022c5402d88bf00262cf42aa801b0cc600d4a89846d012a026434f8ba5005e438418186a080cb17340008b2f231a1884bbb8c6680a717341bb88b50efe0a1c0008b1500262cf46f48911094a16ea017c05b00022c5445f8013167a1724406802f165e544c2aa92190d3e2a8418186d512f9012e02d88cd002600b486b403f993250243aa8027005236140008b1500b622fc0098b3d0b8e0d2c17e83ff0d5a00fc54785fd0c665d54061824708d62cd40008b1505fa2ccc5588acd0d9e07d46568b00801722a41a58001162a1eec00585bb01860292005c7bb0b86010459d8001162a2cf41ff88c505fa0d2c356801d00160d2c29985fd156221340008b1507fe231417e8b31159a16fc3b081f51602004443089c11386207440d8929146e08d411b8afb0515009e2e686bc800f0d2c0038b2d0043004c02380010b86007c01093f9004e14cc19d804b00d604dc0a485770c8e4f242778f7d241a1bc49f4404b8b861dec03280fa804f4fe47b08838800f001c596802727f22b3201fc5c30af649c43d98532804f009c01ecb3b0b92004c0238b2f166e2ce402f8acd0f622b9c1328072804f170c457877d1599003600080fc800f009c003864d03ea087c00988a9165a170c0068c3728be2cec048846b007a1724942873714a629c459c9629166100f60fa821f1152000458a82fd197228a47588f910fcd009e10f834b004d001e10f834b000e009e59680218002170c01086e500fe019444f8eab0afa1c7c0d68f8517a2014a010c5c32722007e00980011a2e208c063935102aa24142e18ec9059a0b1c78289f71d563d1a003c013069600040038b3b001a24bcb0d8a8a801b01042e48b370082087c7ff877f0b8628a494281f51152000458a82fd069655c452c89c5067e0d54048802729c635ca003c01316622cb40068761000d003610f834b00be2ac4005c0c315cd001e0fa8047165e22a40008b15018a0df40038011166e00342e181f5043e011c5978001162a002c2e487ff102632e449f8943134a2ccc8bf89930306291467e81c11295002e00988cd008e0d2c299833b03ea087c59788a900022c5417e957114b224b44e28237046a0d5434782d9037a02441fc8c37004e036c764800b071a086413e84fd05ae054c4188078801b000458a82fd055a20541fd8ec909e2012a003c2fd02fe025c1fe810106aa26fc0b24001807e00f40038aff003e0bd40108001001a2cb459b8b3500be2cc45668b3b06f2010459c8e2306ca301c1fc8aa3125e3a1459e403f800e2bfc00f82f500020084a88800d007e0b9477a8b2f166e2cd402f919f1676294402095b4807f007c000803f0107017c59d403f807e174401e802100020034020805900c32cbc02bcb2d13be2cdc59a8b391562155494c403f807a0004010800d007e2cec0208059165e2cb44ef8b37166a2ce42aa88b307264a64558403f80ae007a01ec01f000200b402d401f800e00f402d800315ce2cac185803f0106007a01fc03d00b6000c59585cd15ce23340098b3d000221d436396ee803f2ac40008b3500422cb4003951115fe2b3400f8b2f0aaa225a00fc03d00b6000c59585cd15ce0c2c4668013167a00043108c67003e227c21d89a32ddd)))) (q (q (ReplayFast.packedGroup 6 0xa400b800116760014017838506120414857828d001d00a600b8b35004e2cec0238b2f002e000c595807d002e0014009802900ad01f659d801d008e2cbc3018a5715fe001c26e807c804f0014463801700022c540208059004e2bfc17e8081001a160c59a800721a22cdc5669165167102060008b15004e16ec002801700822102013c041002e009a00fc017166900160008b1501022bfc17e8017003e013459788cb000a00747c080830bfe153c0428005002a007c00b8081022a59f42744085966a062c5994083803e2caa040c01f00460e1400b801f000a004c87d806b00ff22ccaff85d480d701345978013006600740268b2f167a194c00987bb1f02000458a88cb1656577c450816315422a945048a371bc202aa017c01313be000458a88bf0f7600ba024c8070242058a010c01313bd007e5938017002600843dd8a571376007a010c021002e01ac024807f003f007c8b0858880ff2cec0238b2f002e2cd4596801313be0074301807d93ea2ce2024cb3b003a011c59786030026277c0008b15117e005c1c78bff137622cc2d5804880d7008400b8b3d00d62ffc4dd96ee8043000458a8b3b117e005c00985c31932330c1bb838f0042002c59e87bb10a101e600a801d166a2ac459984a308ea1d6457f910f04a101ae59d801313be005c0008b15117e0014a67802e80c700745978017166a2a846868055a4962cb2017cb3d0002535c2dd802e80a72cf40008b15117e005c0098377071e0e1400594d713be00be61c802e80934dac5498a971a1a28dc6f08b2d170e15549f8400587220e740028047002e004c08a8041167237bc19a92672bd217f4ae64005800a07fc08a800503fe2cac0008b15003a005c59e80130f7600140ff806300822ce446280cb165e194c0b18aa5146e01e2002c001162a2cf446280130f761e0400b801d00a62c6c597865300aa2bfc7d08aa1153e2a8c5528d0d14a627f47228a3700fa010459c8ea500922edc3aa807f0dc2156c2ae854f153a0a148ba880703f207dc735828f213a418400284b900d501fe03c81dc80932cbc77a804880fb007459e801716362cbc329839100262cec45980030b9617440dc4055802e2c6c59780130486092477a80230093004caf49527003a2cf43298001162a23143dd8b3902c6077c5508d0d2e22614c2ff80492bbd014e00b858900a62cec00180c31655014e00094d7002e015458a8b3d118a004c3dd801d00820cac59c959d009a2a945978fc9146e014c03cc5ff1bc5015600b8bb700161dfa029ce43168d005e02a801700a60e643b686e307d901ae1a686010bc9014e00b8041167201546f78053002e0104009806b271a1402038c05b14e63782035d38d00a601542d38b2f003a3efc23d8b2a80b734cca03405380aa01e42e18c9919860ccc035401780a62cb400980710eea1db400b807d0bde016c25280b080b7016c038877500fa0e1452b8b3b0006000458a88bf003a03946618c990b3e2d2c2d3815680fb01c43b6877500b6295c0008b15167622fc009807d167a37bc2dd807f01024dac2fe80830b4e60e2041c76d00023e9a040caff00022c545498a8d137e31a477189e70b4e172203fcb3d00022c5445f801d165e180c329888c80fb2cec00e8047165e180c038805b14ae000458a88bf16723efc0ab40719676000c7ff8b2a80b72cec0098ed50f7601f202acb2d00a7014c08a858300a6004c000804100aa016c3dd938d034e175462e850080b7160c029801300aa4ffc038405580822ce402d8b2f00a6160c00e801300022ea403f87bb16562ccc2ff81a700aa3b0a03fc583175201c60208b3900b62cbc02984a70039016e029805b00e2045202dc053008e0cbc02d8b39167a000458a88c500261eec00e84dd0b063f2c54f8a8f00fe2cec00181671752041a03fd3dd00b1016e023805300b6160c00990ea80e3034402c405b967a004c3dd801d00022c541bb8391070a2bfc695871080a7004c02d80470f76014c038805b008e2cf445180130f76000403c801d09ba160c58a807f0dd60344a34889f1f9649745528a37167202042fe8e4c8103133488b80d480ff004c02387bb167a0074000847100b2568c2e48d9d154634cc4a9407180b6011c59e88a3000201e42c1801d00262c540388d45023a1db42e480591b3a2cec55090af137e2bfc2dd8b39056e2cdc54d8aa880b701e400e8b2f00b601fc57f8083010201c43b6822514ae1ad459c408380261dc402984730f75020602d8013000202040d387ba8103016c593807f15fe000458a8b2f119601e400e8b3b0c064dac5498d0d010101fe02d86eb00f2160c1848cc9066d016e03c805b11562bfc731812a80f33f9442e80c280b70074498805a80e7084c59b40658c06022202dc05b012201cca43806480e7016c6958afe80b74e3402d806586124624252405b965e007490b8d0d1466286c4e284dd00022c5457f85bb05fa317c1a98b3d166e2ac41fc8c9d1672084c599833f14ae06ea029c04100fa2cea025c771157901161848a8301be480a021cc4908321a6201fc0c9153d00b60238b2f00262cc45668b3515ce2cb402f924b1676285c02089ed16723f946ee8ab08057004c0008c54802300b40238b2f166a002c942801300022c5459c8acd15ce14f417b90b92bfe00ac85e8c190b92223c59590d10066) (ReplayFast.packedGroup 6 0x19d403d857d1ae6118a005c015003a157c00b804d165e17fc0008b151196002c0028021166a003c0af8011167900860058027002a000c59d800b07320e242af8017009a00240028013000200a401040178016004c00b802d0f75005e0028ae700160574558800b000a00542af815d02b61c8c0018b3b002e00d4597854f0c3e405201ac42500b1005e01a800b002a000c59d8017165e01643758d791942120460980b9191d005e0008b15002600140048015001605740ad8035006e00742a785ff002e33d43fe8653082e2cf201bcaf705ee33b201ac00b02ba056c00a8003167600243b68b25165e2ce4017c00900062cec000855f178217240028ae7002f00742ff854f000a30642af8f810012004c0008b1505ee2ac44928acd0c5a01b497b8cf5141614f421981c50ca2195472289ed10ce0f4455340159656002c00a8017005b36b40c64017802e2cd200ac00f002e2cd40058009002a004c3dd85c3000a007401685c918ba2b9c02d8a71148e00ea016c5c30dd62facb3d848105220da42d24029805601fc4f140278712172c4594017802e0e240058c991655005e002801300022c5400b8b3d0f76481200bc72300160014008801c801f002459c400b80162cac0078b35165a002c007804d165e007400b800917162ce200bc009004e2ce41c5800b001e013477a8b2f00022c5400b82f7003a004c52b8b2b166a17fc5968d8b116216b43aa93b308ea0cd49ad8b36804f002c0078017004e555c0008b150016003c0268b2f11963bd400b82f7003a004c59a8ab1165600cc6c58b330d9e1c9a013c001162a013459788cb000a009c59a8d8b16661b3c0ac40279656000c59d8001162a013477a8013165e00742ff8b2d11960bdc59a8335114e2ac459b86d70e4d003e0058b2b0016004caf48017001200140008003167600a41c5802d005e2cf4013877504160d7c11480370b8a038c007837308d61d1c294848507f206647809373165e3f2401a81de806f0d7c105877507161b8c58c8bd501c602b45cd402f8012004c00081a71752075a016c0091672004caf48723003a00043dd96a1005a22c45d48047165e069c69f8d15006640545668b370da23f9a014c00b0012004c00085d506be00a43dd8c5d034e1402014c0130baa00240008027034e31740eb4027801200140008712801f0e243ba899e801700145738029001e0054004801d0026000458a82f70016295c7528d312aae2cbc0a188cb16662cb46c589df0d9e11d42aa8e9e8017002459c800f1d4a000458a8029001e00740058047165e555c5968555114e232c92589ad16661b3c4d8400b8052003c00a8009000a00740098001162a2cf4a93800b118a009c59780590c56047412b8048804f000458a8b3d118a549c004801d0ca6012200ac85d002a009a016d043166900a60078025002a2cd4013c389001200143ba84e100ed009642e8b34801f003c002802d1b160014009800110062c52007c00f00472cb40008b15167a004c3dd800511460292007c00f0eda1c8c0098001034e00743aa8047165e0024002801300022c542e48023013e17f459684dd0aaa2b9c80a8b39166e1b443d7803b2026290a011c0090b92000458a800500262cec59c8a572b462da2007c0050d1a30640238b2f001200740008b1508e622bc2e485ab001e105c7ea8fef107a313401b9421029e008c77d8b2d0bfa15545738acd16722ccc59b80f700e1008e37188c0801f00242e48047165e00740098b3b14ae277c0324009801e1dc401280231ffe009c007877100463ffc54380411676000c595800f004a1dc47ff8009004f4a5c025400980822cec0078771004a3ffc71f8473003a011c5978603000a0004ba78b15117e2bfc004937f03462cccbc788db00ce2a4a012c001162a001400987bb004a02940208b3b00062cac007900b0ee23ffa012c0411676000c595929700261eec59e800100822cec3e180050026000458a89df15ce00fc7e54017800a2b9a007c04100172cec0d28005800a010459d800f003100160058d1f0eaa003c00285c90016005c0098b2b166a2cdc6f78b2d13be03a200fc5c91676568c3f6400f955e002e00280170016087c1c7800f003e0094010802727f200f2013c00b000a007c0128471002e00740098f81165e2cd459590d100662cdc5998b390f5e2922010cc9900d5007e007800b008218c408a400f8016005400288c7002e004c00f800f167a549c010915b1542343452980271bf61df42d585d5059201e45964027803e001400b800f2a4e231c59e802126010096005838f002a1dec7f98b1c801f002c00280170026003a00fc00b000a005c00987bb001f26ec02380608017005c59a8013003a005c00280271676003c005802500022c5457f9511003e011c00c89df000e262c57691931425009600b800f0016009c59d801d003e011c59786030032004c1c29161008a010c0d48d97079a08ac50980551669007e00b800f063a007c2fd8f90803f005c00280271676003c0058b3d00261eec029802f0612549c00088c713be456c54f8aa114a62cdc00f8b351022018c03a80cf25e607b44d38c4925ea337c012804f245656349f092ff2816546c26885f6803f1d543bb92f32ac1003e0138b3b0006001400b8001162a2cac014800f0b86326466183771081003e00f8013004e)) (q (ReplayFast.packedGroup 5 0x16d490b8a1b138a4c240f6801313be00340008b150eea126c0398b330dc635cc817401180122ce400e853d00062cb40078ab10b6a002c57f809b000a2064455801313be2b9c006821f00022c543698b3d008e2cbc00892171426285c50d8d0d270e32fc72289c514661de49848de114aa17f43fe88e511c20f343d68d9510ca1d740cb8e92801f000c596800916720014573800d00162bfc00e801300022c5400a8b3d0f76349454f80c9167616cc0078b2b07de009471d8b2e801f002c57f801d00062cb40008b15002600543dd8b3d1a4a2a9451b8009167200145738a9f0a7a277c2d986af224e27245508d0d29ae03149bf800f0a9a14ec32d801b1fea25dc1e78259074900560238b2f00062cb40068005002600446898ea52fee00ac59a8b2b00662ccc3d69380802300740018b2d0b66002459c853d0026277c0028ae700022c5459d8a571e4e454a007c0012a1a2c52006c0030046000c0058005001a00c40068001162a011c59788cb00120014001800b16724dfc57f8ae7165a2b3459988ab0aaa176c5f18b36801b2cd400287230166002c57f872300022c540238b2f11960014001801326fe2334003938700d21de452a87fd11522cb45668b330aaa1d12003c0470006002c00983350019000e001800f000e00e2001c00f000e000c391804d165e0014000800b15fe00240098b1500322cec19a8b3911960142007c0030e46002c0048005001e25c43bf84290729003e8588001162a001c0018723009a2cbc465800500164dfc57f801d00263e0459590d100660212001cb350012003c00185cb1672004400b8c5d0029005e0058aff000a004c0008b15167a22940524015801e00246998fbf008e2cbc0038009000a007400980010fd2007a008c0070012001400980010f76295c7df8c5d008e1fa2001c00f000e0014005800900260e5400187bb1f7e4b742804003800a003c0058ae7000e2bfc0048b2b16722ac456680031bce2cec5999015164a00bc597400f800e0014000800b15fe002400e8b150eea003c0088b3b07323f1c7c08b3910322ccc5958ae71562114c0368015140a26bc4d0856b1eda48cc3079045079e2d8200ac00b15fe2cf445280130f76000458a8c6917723b8c3b587da8023001c00c400f800e126c08a8047000e0024002801300020e643f44007800e2cd4037801100162bfc0028ae7159a0de40038b3500122ce42e1800126fe22bc62e8fbf202a00ec0e4800f149a0174643401180162bfc0028ae700022c540048013167a1eec0694007800a2b9c2c1800b15fe004c0008b150e4622a4003805f0f762cec9fc80a4801f170c00580050002) (q (ReplayFast.packedGroup 2 0x1440c80030026277c5968ae715fe00740008b15000e0d745958a1b1e6617fc4e28b2f056e0aea003c003165a00740078ab10b6a002c57f809b1156004c004800100221eec52b8d31165e485c9c38a170ef2301c52a87fd001a2cd4003849e801b0014573800b001e206457f8003165a22ac558809b003a) (ReplayFast.packedGroup 0 0x78ab10016))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821957 : (runProg 6 (evenMask 217) (s1821957,get4 s1821957 0) p1821957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  intro h32 h58 h60 h96 h100 h105 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u36 := (R (R (R Z4090 u32 32) u96 96) u100 100)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1821957 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2808,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3691,Z925,Z925⟩,Z1549,Z2331⟩,⟨⟨Z460,(R Z2909 u128 128),Z460,Z460⟩,⟨Z1057,Z3840,Z1057,Z1057⟩,Z1786,Z2418⟩,⟨⟨Z596,Z3257,Z596,Z596⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1958,(R Z2565 u58 58)⟩,⟨⟨Z752,Z3488,Z752,Z752⟩,⟨Z1403,Z4151,Z1403,Z1403⟩,(R Z2169 u122 122),Z2700⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2833,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z3737,Z952,Z952⟩,(R Z1584 u96 96),Z2356⟩,⟨⟨(R Z495 u3 3),(R u57 Z3010 57),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u70 Z1097 70),Z3883,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u36 Z1821 36),Z2444⟩,⟨⟨Z633,Z3327,Z633,Z633⟩,⟨Z1275,Z4084,Z1275,Z1275⟩,(R u71 Z1997 71),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z808 1),Z3522,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1434,(R (R Z2217 u105 105) u123 123),Z2745⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2853,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z982,Z3774,Z982,Z982⟩,(R u65 Z1685 65),Z2376⟩,⟨⟨(R Z525 u67 67),(R u57 Z3116 57),(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u7 Z1130 7),Z4028,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1883,(R Z2482 u128 128)⟩,⟨⟨(R u70 Z670 70),Z3384,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1317 u122 122),Z4114,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2040,Z2626⟩,⟨⟨Z849,Z3577,Z849,Z849⟩,Z1471,Z2250,Z2764⟩⟩,⟨⟨⟨Z425,Z2881,Z425,Z425⟩,⟨Z1022,Z3806,Z1022,Z1022⟩,(R (R Z1741 u66 66) u100 100),Z2393⟩,⟨⟨Z559,(R (R (R Z3205 u122 122) u125 125) u128 128),Z559,Z559⟩,⟨(R (R Z1187 u8 8) u32 32),Z4047,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,(R u6 Z1921 6),Z2511⟩,⟨⟨(R u7 Z704 7),Z3432,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1353,Z4132,Z1353,Z1353⟩,Z2124,(R u36 Z2657 36)⟩,⟨⟨Z889,Z3642,Z889,Z889⟩,Z1512,Z2297,Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2812,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z931,Z3710,Z931,Z931⟩,(R Z1555 u32 32),Z2335⟩,⟨⟨(R Z469 u66 66),(R u57 Z2920 57),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u6 Z1067 6),Z3866,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1796 u67 67) u100 100),Z2422⟩,⟨⟨Z609,(R (R Z3262 u123 123) u128 128),Z609,Z609⟩,⟨(R u121 Z1246 121),Z4070,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1968 7),Z2570⟩,⟨⟨Z772,Z3498,Z772,Z772⟩,⟨(R u124 Z1410 124),Z4156,(R u124 Z1410 124),(R u124 Z1410 124)⟩,Z2183,Z2713⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2837,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z964,Z3754,Z964,Z964⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z503,(R u57 Z3014 57),Z503,Z503⟩,⟨(R u70 Z1103 70),Z4015,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,Z2456⟩,⟨⟨(R u6 Z642 6),Z3335,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1293 u58 58),Z4089,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),Z2606⟩,⟨⟨(R u65 Z821 65),Z3547,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1452,(R (R Z2222 u105 105) u123 123),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2857,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z993,Z3780,Z993,Z993⟩,(R u36 Z1696 36),Z2380⟩,⟨⟨Z532,(R u57 Z3123 57),Z532,Z532⟩,⟨(R u71 Z1146 71),Z4033,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1890,(R Z2486 u128 128)⟩,⟨⟨(R u70 Z677 70),Z3390,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1321 u122 122),Z4118,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R (R Z2060 u72 72) u100 100),Z2639⟩,⟨⟨Z860,Z3591,Z860,Z860⟩,(R Z1479 u125 125),Z2256,Z2768⟩⟩,⟨⟨⟨Z433,Z2885,Z433,Z433⟩,⟨Z1034,Z3824,Z1034,Z1034⟩,(R (R Z1745 u66 66) u100 100),Z2398⟩,⟨⟨Z568,(R (R Z3210 u122 122) u128 128),Z568,Z568⟩,⟨Z1202,Z4052,Z1202,Z1202⟩,Z1926,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z717 71),Z3439,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1362,Z4136,Z1362,Z1362⟩,(R Z2140 u58 58),(R u36 Z2666 36)⟩,⟨⟨(R Z896 u66 66),Z3653,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1517,Z2302,Z2793⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z2817,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z939,Z3716,Z939,Z939⟩,Z1573,Z2341⟩,⟨⟨Z474,(R u57 Z2924 57),Z474,Z474⟩,⟨(R u6 Z1074 6),Z3875,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u36 Z1802 36),Z2429⟩,⟨⟨Z616,Z3272,Z616,Z616⟩,⟨(R u121 Z1255 121),Z4075,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1976 7),Z2579⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3508,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,⟨(R u124 Z1417 124),Z4161,(R u124 Z1417 124),(R u124 Z1417 124)⟩,Z2191,Z2727⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2841,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z973,Z3759,Z973,Z973⟩,(R u1 Z1655 1),Z2365⟩,⟨⟨Z510,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z510,Z510⟩,⟨(R u7 Z1116 7),(R (R Z4019 u32 32) u96 96),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1863,Z2461⟩,⟨⟨(R u6 Z650 6),Z3353,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1297,(R (R Z4094 u32 32) u96 96),Z1297,Z1297⟩,(R u36 Z2016 36),Z2615⟩,⟨⟨(R u65 Z830 65),Z3564,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1456,Z2227,Z2755⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2861,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1001,Z3786,Z1001,Z1001⟩,(R u36 Z1705 36),Z2384⟩,⟨⟨Z548,Z3173,Z548,Z548⟩,⟨(R u71 Z1153 71),Z4038,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1901 u69 69),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z688 7),Z3413,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1344,Z4123,Z1344,Z1344⟩,(R u57 Z2072 57),(R Z2645 u123 123)⟩,⟨⟨Z873,Z3598,Z873,Z873⟩,Z1487,(R u124 Z2265 124),Z2780⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2891,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨Z1041,Z3828,Z1041,Z1041⟩,(R u36 Z1751 36),Z2409⟩,⟨⟨Z576,Z3228,Z576,Z576⟩,⟨(R (R Z1215 u72 72) u96 96),Z4056,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,(R u70 Z1941 70),(R u121 Z2531 121)⟩,⟨⟨(R u71 Z726 71),Z3446,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R Z1372 u123 123),Z4141,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z2154,(R u124 Z2678 124)⟩,⟨⟨Z902,Z3661,Z902,Z902⟩,(R Z1529 u96 96),Z2317,Z2800⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z2821,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z948 u67 67),Z3722,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1579,Z2346⟩,⟨⟨Z481,(R u57 Z2928 57),Z481,Z481⟩,⟨(R u70 Z1089 70),Z3879,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u36 Z1811 36),Z2433⟩,⟨⟨Z625,Z3319,Z625,Z625⟩,⟨(R u121 Z1261 121),Z4080,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1988 71),(R Z2588 u122 122)⟩,⟨⟨(R u1 Z798 1),Z3515,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1429,Z2196,Z2736⟩⟩,⟨⟨⟨Z368,Z2846,Z368,Z368⟩,⟨Z977,Z3763,Z977,Z977⟩,(R u65 Z1673 65),Z2369⟩,⟨⟨Z519,(R u57 Z3106 57),Z519,Z519⟩,⟨(R u7 Z1124 7),Z4024,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1875 u5 5),Z2468⟩,⟨⟨(R u70 Z661 70),Z3376,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1306,(R (R Z4098 u32 32) u96 96),Z1306,Z1306⟩,(R u36 Z2023 36),Z2620⟩,⟨⟨(R u65 Z837 65),Z3570,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1462,(R u36 Z2234 36),Z2759⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2871,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1006,Z3792,Z1006,Z1006⟩,Z1724,Z2388⟩,⟨⟨Z553,(R Z3181 u58 58),Z553,Z553⟩,⟨Z1163,Z4042,Z1163,Z1163⟩,(R u6 Z1912 6),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z697 7),Z3424,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1348,Z4127,Z1348,Z1348⟩,(R u57 Z2080 57),(R u36 Z2650 36)⟩,⟨⟨Z880,Z3613,Z880,Z880⟩,Z1499,Z2278,Z2784⟩⟩,⟨⟨⟨Z453,Z2904,Z453,Z453⟩,⟨(R Z1051 u69 69),Z3833,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1763,Z2413⟩,⟨⟨Z580,Z3234,Z580,Z580⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1949 70),Z2547⟩,⟨⟨(R u71 Z732 71),Z3470,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1377,Z4146,Z1377,Z1377⟩,(R (R Z2164 u105 105) u122 122),Z2686⟩,⟨⟨Z916,Z3670,Z916,Z916⟩,Z1534,(R (R Z2327 u105 105) u125 125),Z2804⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2809,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3696,Z926,Z926⟩,Z1550,Z2332⟩,⟨⟨Z463,(R Z2910 u128 128),Z463,Z463⟩,⟨(R u6 Z1060 6),Z3841,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1789,Z2419⟩,⟨⟨Z599,(R (R (R Z3258 u123 123) u125 125) u128 128),Z599,Z599⟩,⟨(R u57 Z1234 57),Z4067,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1962 7),(R Z2566 u58 58)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3489,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨Z1404,Z4152,Z1404,Z1404⟩,Z2170,Z2706⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2834,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z953,Z3739,Z953,Z953⟩,(R Z1585 u96 96),Z2357⟩,⟨⟨(R Z496 u3 3),(R u57 Z3011 57),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u70 Z1099 70),Z3884,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u36 Z1823 36),Z2445⟩,⟨⟨(R u6 Z635 6),Z3328,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1277,Z4085,Z1277,Z1277⟩,(R u71 Z1999 71),Z2594⟩,⟨⟨(R u1 Z809 1),Z3524,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1440,(R (R Z2219 u105 105) u123 123),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2854,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z987,Z3775,Z987,Z987⟩,(R Z1687 u105 105),Z2377⟩,⟨⟨(R Z526 u67 67),(R u57 Z3117 57),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,Z2483⟩,⟨⟨(R u70 Z673 70),Z3385,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1318 u122 122),Z4115,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2045,Z2627⟩,⟨⟨Z854,Z3578,Z854,Z854⟩,(R Z1476 u125 125),(R u124 Z2252 124),Z2765⟩⟩,⟨⟨⟨Z427,Z2882,Z427,Z427⟩,⟨(R Z1025 u5 5),Z3816,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1742 u66 66) u100 100),Z2394⟩,⟨⟨Z562,(R (R (R Z3206 u122 122) u125 125) u128 128),Z562,Z562⟩,⟨Z1190,Z4048,Z1190,Z1190⟩,(R u6 Z1923 6),(R u121 Z2516 121)⟩,⟨⟨(R u7 Z706 7),Z3433,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1354,Z4133,Z1354,Z1354⟩,Z2126,(R u36 Z2659 36)⟩,⟨⟨(R Z892 u66 66),Z3644,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1513,Z2299,Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z933,Z3712,Z933,Z933⟩,(R Z1558 u32 32),Z2337⟩,⟨⟨(R Z471 u66 66),(R u57 Z2921 57),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u6 Z1069 6),Z3868,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1797 u67 67) u100 100),Z2424⟩,⟨⟨Z610,(R (R Z3263 u123 123) u125 125),Z610,Z610⟩,⟨(R u121 Z1249 121),Z4071,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1971 7),Z2571⟩,⟨⟨Z778,Z3500,Z778,Z778⟩,⟨(R u124 Z1411 124),Z4157,(R u124 Z1411 124),(R u124 Z1411 124)⟩,Z2185,Z2721⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2838,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z966,Z3756,Z966,Z966⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z504,(R u57 Z3015 57),Z504,Z504⟩,⟨Z1105,Z4016,Z1105,Z1105⟩,Z1857,Z2458⟩,⟨⟨(R u6 Z644 6),Z3337,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1294 u58 58),(R (R Z4091 u32 32) u96 96),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),Z2607⟩,⟨⟨(R u65 Z824 65),Z3550,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1453,Z2223,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2858,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z998,Z3782,Z998,Z998⟩,Z1698,Z2381⟩,⟨⟨Z533,(R u57 Z3124 57),Z533,Z533⟩,⟨(R u71 Z1148 71),Z4034,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1892,(R Z2487 u128 128)⟩,⟨⟨(R u70 Z679 70),Z3408,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1322,Z4119,Z1322,Z1322⟩,(R (R Z2063 u72 72) u100 100),(R Z2641 u123 123)⟩,⟨⟨Z863,Z3593,Z863,Z863⟩,(R Z1480 u125 125),(R u124 Z2259 124),Z2770⟩⟩,⟨⟨⟨Z434,Z2886,Z434,Z434⟩,⟨Z1035,Z3825,Z1035,Z1035⟩,Z1746,Z2399⟩,⟨⟨Z569,Z3211,Z569,Z569⟩,⟨(R (R Z1210 u72 72) u96 96),Z4053,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,(R u70 Z1935 70),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z720 71),Z3441,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1365,Z4138,Z1365,Z1365⟩,(R Z2141 u58 58),Z2674⟩,⟨⟨(R Z897 u66 66),Z3654,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1525,Z2304,Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2818,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z942,Z3718,Z942,Z942⟩,Z1575,Z2342⟩,⟨⟨Z477,(R u57 Z2925 57),Z477,Z477⟩,⟨(R u6 Z1076 6),Z3876,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u36 Z1803 36),Z2430⟩,⟨⟨Z618,Z3278,Z618,Z618⟩,⟨(R u121 Z1257 121),Z4076,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1977 7),Z2580⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3509,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,⟨(R u124 Z1421 124),Z4163,(R u124 Z1421 124),(R u124 Z1421 124)⟩,Z2193,Z2729⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2843,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z974,Z3760,Z974,Z974⟩,(R u1 Z1656 1),Z2366⟩,⟨⟨Z512,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z512,Z512⟩,⟨(R u7 Z1118 7),Z4021,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1866,Z2462⟩,⟨⟨(R u6 Z651 6),Z3372,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1298,(R (R Z4095 u32 32) u96 96),Z1298,Z1298⟩,(R u36 Z2017 36),Z2616⟩,⟨⟨(R u65 Z832 65),Z3566,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1457,(R u36 Z2228 36),Z2756⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2862,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1002,Z3787,Z1002,Z1002⟩,(R u36 Z1707 36),Z2385⟩,⟨⟨Z550,Z3178,Z550,Z550⟩,⟨(R u71 Z1155 71),Z4039,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1902 u69 69),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z691 7),Z3415,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1345,Z4124,Z1345,Z1345⟩,(R u57 Z2074 57),(R Z2646 u123 123)⟩,⟨⟨Z875,Z3602,Z875,Z875⟩,Z1488,(R u124 Z2268 124),Z2781⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2892,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1043,Z3829,Z1043,Z1043⟩,(R u36 Z1752 36),Z2410⟩,⟨⟨Z577,Z3231,Z577,Z577⟩,⟨Z1216,Z4057,Z1216,Z1216⟩,(R u70 Z1944 70),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z727 71),Z3456,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1373 u123 123),Z4142,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2156,Z2680⟩,⟨⟨Z905,Z3663,Z905,Z905⟩,(R Z1530 u96 96),(R (R Z2323 u105 105) u125 125),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z2823,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z949 u67 67),Z3724,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1581 u96 96),Z2348⟩,⟨⟨Z484,(R (R u57 Z2929 57) u58 58),Z484,Z484⟩,⟨(R u70 Z1091 70),Z3880,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u36 Z1812 36),Z2434⟩,⟨⟨(R Z627 u69 69),Z3320,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1263,Z4081,Z1263,Z1263⟩,(R u71 Z1991 71),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z802 1),Z3517,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1430,Z2201,Z2738⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2847,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z978,Z3765,Z978,Z978⟩,(R u65 Z1676 65),Z2371⟩,⟨⟨(R Z521 u67 67),(R u57 Z3110 57),(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u7 Z1126 7),Z4025,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1879,Z2472⟩,⟨⟨(R u70 Z664 70),Z3378,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1307,(R (R Z4100 u32 32) u96 96),Z1307,Z1307⟩,Z2025,Z2621⟩,⟨⟨Z840,Z3572,Z840,Z840⟩,Z1465,Z2236,Z2760⟩⟩,⟨⟨⟨(R Z417 u105 105),Z2874,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1013,Z3801,Z1013,Z1013⟩,Z1725,Z2389⟩,⟨⟨Z554,(R Z3183 u58 58),Z554,Z554⟩,⟨Z1170,Z4043,Z1170,Z1170⟩,(R u6 Z1915 6),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z700 7),Z3425,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1349,Z4128,Z1349,Z1349⟩,(R u57 Z2081 57),Z2651⟩,⟨⟨Z882,Z3620,Z882,Z882⟩,Z1500,Z2280,Z2785⟩⟩,⟨⟨⟨Z454,(R Z2906 u128 128),Z454,Z454⟩,⟨(R Z1053 u69 69),Z3835,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1772 u3 3),Z2414⟩,⟨⟨Z584,Z3235,Z584,Z584⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1950 70),Z2548⟩,⟨⟨Z735,Z3472,Z735,Z735⟩,⟨Z1378,Z4147,Z1378,Z1378⟩,(R (R Z2166 u105 105) u122 122),(R u124 Z2688 124)⟩,⟨⟨(R Z919 u3 3),Z3675,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1545,(R (R Z2328 u105 105) u125 125),Z2805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2810,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z928,Z3707,Z928,Z928⟩,Z1552,Z2333⟩,⟨⟨Z466,(R Z2911 u128 128),Z466,Z466⟩,⟨(R u6 Z1063 6),Z3854,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1794 u67 67) u100 100),Z2420⟩,⟨⟨(R Z601 u5 5),(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),Z4068,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1965 7),(R Z2567 u58 58)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3491,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,⟨(R u124 Z1405 124),Z4153,(R u124 Z1405 124),(R u124 Z1405 124)⟩,Z2171,Z2707⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2835,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z3746,Z954,Z954⟩,Z1586,Z2358⟩,⟨⟨(R Z500 u3 3),(R u57 Z3012 57),(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u70 Z1100 70),Z3885,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u36 Z1824 36),Z2449⟩,⟨⟨(R u6 Z638 6),Z3331,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1291 u58 58),Z4086,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),Z2595⟩,⟨⟨(R u1 Z811 1),Z3545,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1450,(R (R Z2220 u105 105) u123 123),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2855,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z988,Z3776,Z988,Z988⟩,Z1693,Z2378⟩,⟨⟨Z527,(R u57 Z3118 57),Z527,Z527⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,(R Z2484 u128 128)⟩,⟨⟨(R u70 Z674 70),Z3386,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1319 u122 122),Z4116,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2051,Z2630⟩,⟨⟨Z856,Z3579,Z856,Z856⟩,(R Z1477 u125 125),Z2253,Z2766⟩⟩,⟨⟨⟨Z428,Z2883,Z428,Z428⟩,⟨(R Z1027 u5 5),Z3817,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1743 u66 66) u100 100),Z2395⟩,⟨⟨Z563,(R (R (R Z3207 u122 122) u125 125) u128 128),Z563,Z563⟩,⟨Z1193,Z4049,Z1193,Z1193⟩,(R u6 Z1924 6),(R u121 Z2519 121)⟩,⟨⟨Z709,Z3434,Z709,Z709⟩,⟨Z1356,Z4134,Z1356,Z1356⟩,Z2130,Z2660⟩,⟨⟨(R Z894 u66 66),Z3645,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1514,Z2300,Z2791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2814,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z935,Z3713,Z935,Z935⟩,Z1571,Z2339⟩,⟨⟨(R Z472 u66 66),(R u57 Z2922 57),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u6 Z1071 6),Z3873,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u36 Z1800 36),Z2425⟩,⟨⟨Z612,Z3266,Z612,Z612⟩,⟨(R u121 Z1251 121),Z4072,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1973 7),Z2573⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3501,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,⟨Z1415,Z4158,Z1415,Z1415⟩,Z2188,Z2722⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2839,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z969,Z3757,Z969,Z969⟩,(R u1 Z1650 1),Z2362⟩,⟨⟨Z506,(R u124 Z3098 124),Z506,Z506⟩,⟨Z1110,Z4017,Z1110,Z1110⟩,Z1858,Z2459⟩,⟨⟨(R u6 Z647 6),Z3339,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1295 u58 58),(R (R Z4092 u32 32) u96 96),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,Z2610⟩,⟨⟨(R u65 Z826 65),Z3559,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1454,Z2224,Z2753⟩⟩,⟨⟨⟨Z391,Z2859,Z391,Z391⟩,⟨Z999,Z3783,Z999,Z999⟩,Z1701,Z2382⟩,⟨⟨Z538,Z3158,Z538,Z538⟩,⟨(R u71 Z1150 71),(R (R Z4035 u32 32) u96 96),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1895,Z2488⟩,⟨⟨Z682,Z3410,Z682,Z682⟩,⟨Z1328,Z4121,Z1328,Z1328⟩,(R u57 Z2067 57),(R Z2642 u123 123)⟩,⟨⟨(R Z866 u2 2),Z3595,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1481,(R u124 Z2261 124),Z2771⟩⟩,⟨⟨⟨Z437,Z2888,Z437,Z437⟩,⟨Z1037,Z3826,Z1037,Z1037⟩,(R u36 Z1748 36),Z2401⟩,⟨⟨Z574,Z3219,Z574,Z574⟩,⟨(R (R Z1213 u72 72) u96 96),Z4054,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,(R u70 Z1938 70),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z721 71),Z3443,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R Z1370 u123 123),Z4139,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z2142 u58 58),(R u124 Z2675 124)⟩,⟨⟨Z898,Z3656,Z898,Z898⟩,Z1526,Z2306,Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z2819,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z945 u67 67),Z3719,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1576,Z2343⟩,⟨⟨Z478,(R u57 Z2926 57),Z478,Z478⟩,⟨(R u6 Z1077 6),Z3877,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u36 Z1804 36),Z2431⟩,⟨⟨Z619,Z3317,Z619,Z619⟩,⟨(R u121 Z1258 121),(R (R Z4077 u32 32) u96 96),(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u7 Z1978 7),Z2583⟩,⟨⟨Z792,Z3510,Z792,Z792⟩,⟨(R Z1422 u96 96),Z4164,(R Z1422 u96 96),(R Z1422 u96 96)⟩,Z2194,Z2730⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2844,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z975,Z3761,Z975,Z975⟩,(R u1 Z1659 1),Z2367⟩,⟨⟨Z513,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z513,Z513⟩,⟨(R u7 Z1120 7),Z4022,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1869,Z2465⟩,⟨⟨(R u6 Z653 6),Z3373,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1300,(R (R Z4096 u32 32) u96 96),Z1300,Z1300⟩,Z2019,Z2618⟩,⟨⟨(R u65 Z834 65),Z3568,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1459,Z2230,Z2757⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2863,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1003,Z3789,Z1003,Z1003⟩,Z1710,Z2386⟩,⟨⟨Z551,(R Z3179 u58 58),Z551,Z551⟩,⟨(R u71 Z1156 71),Z4040,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z694 7),Z3417,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1346,Z4125,Z1346,Z1346⟩,(R u57 Z2076 57),Z2647⟩,⟨⟨Z876,Z3609,Z876,Z876⟩,Z1490,(R Z2271 u100 100),Z2782⟩⟩,⟨⟨⟨Z450,Z2895,Z450,Z450⟩,⟨Z1045,Z3830,Z1045,Z1045⟩,(R u36 Z1754 36),Z2411⟩,⟨⟨Z578,Z3232,Z578,Z578⟩,⟨(R u57 Z1220 57),Z4058,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1946 70),Z2537⟩,⟨⟨(R u71 Z729 71),Z3463,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1374 u123 123),Z4143,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2158,(R u124 Z2682 124)⟩,⟨⟨Z907,Z3665,Z907,Z907⟩,(R Z1531 u96 96),(R (R Z2325 u105 105) u125 125),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z2824,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z950 u67 67),Z3733,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1582 u96 96),Z2351⟩,⟨⟨Z490,(R u121 Z2943 121),Z490,Z490⟩,⟨(R u70 Z1093 70),Z3881,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u36 Z1817 36),Z2435⟩,⟨⟨(R Z628 u69 69),Z3321,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z4082,Z1269,Z1269⟩,(R u71 Z1993 71),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3519,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1431,Z2203,Z2739⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2849,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z979,Z3767,Z979,Z979⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨(R Z522 u67 67),(R u57 Z3111 57),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u7 Z1127 7),Z4026,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1880,Z2474⟩,⟨⟨(R u70 Z667 70),Z3380,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1309,(R (R Z4101 u32 32) u96 96),Z1309,Z1309⟩,(R u36 Z2028 36),Z2623⟩,⟨⟨Z845,Z3574,Z845,Z845⟩,Z1466,(R u36 Z2238 36),Z2761⟩⟩,⟨⟨⟨Z421,Z2875,Z421,Z421⟩,⟨Z1015,Z3803,Z1015,Z1015⟩,Z1727,Z2390⟩,⟨⟨Z556,(R Z3184 u58 58),Z556,Z556⟩,⟨Z1176,Z4044,Z1176,Z1176⟩,(R u6 Z1918 6),(R u57 Z2505 57)⟩,⟨⟨(R u7 Z701 7),Z3427,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1350,Z4130,Z1350,Z1350⟩,(R u57 Z2083 57),(R u36 Z2653 36)⟩,⟨⟨Z884,Z3632,Z884,Z884⟩,(R Z1502 u32 32),Z2281,Z2786⟩⟩,⟨⟨⟨Z457,(R Z2907 u128 128),Z457,Z457⟩,⟨(R Z1055 u69 69),Z3837,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1783,Z2415⟩,⟨⟨Z586,Z3236,Z586,Z586⟩,⟨(R u57 Z1229 57),Z4063,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1951 70),(R Z2562 u58 58)⟩,⟨⟨Z739,Z3477,Z739,Z739⟩,⟨Z1383,Z4148,Z1383,Z1383⟩,(R (R Z2167 u105 105) u122 122),(R u124 Z2691 124)⟩,⟨⟨(R Z921 u3 3),Z3684,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1546,Z2329,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z929,Z3708,Z929,Z929⟩,Z1553,Z2334⟩,⟨⟨(R Z468 u66 66),(R u57 Z2919 57),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u6 Z1065 6),Z3861,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1795 u67 67) u100 100),Z2421⟩,⟨⟨(R Z602 u5 5),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1237,Z4069,Z1237,Z1237⟩,(R u7 Z1967 7),Z2568⟩,⟨⟨Z766,Z3495,Z766,Z766⟩,⟨Z1409,Z4154,Z1409,Z1409⟩,Z2181,Z2712⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2836,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z962,Z3749,Z962,Z962⟩,Z1640,Z2359⟩,⟨⟨Z501,(R u57 Z3013 57),Z501,Z501⟩,⟨(R u70 Z1102 70),Z3886,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u36 Z1825 36),Z2450⟩,⟨⟨(R u6 Z641 6),Z3333,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1292 u58 58),Z4088,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),Z2600⟩,⟨⟨Z814,Z3546,Z814,Z814⟩,Z1451,(R Z2221 u123 123),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2856,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z992,Z3778,Z992,Z992⟩,(R u36 Z1695 36),Z2379⟩,⟨⟨Z529,(R u57 Z3122 57),Z529,Z529⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1889,(R Z2485 u128 128)⟩,⟨⟨(R u70 Z676 70),Z3388,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1320 u122 122),Z4117,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R (R Z2059 u72 72) u100 100),Z2632⟩,⟨⟨Z858,Z3589,Z858,Z858⟩,(R Z1478 u125 125),(R u124 Z2255 124),Z2767⟩⟩,⟨⟨⟨Z431,Z2884,Z431,Z431⟩,⟨Z1032,Z3823,Z1032,Z1032⟩,(R Z1744 u66 66),Z2396⟩,⟨⟨Z565,(R (R Z3209 u122 122) u125 125),Z565,Z565⟩,⟨Z1196,(R (R Z4050 u32 32) u96 96),Z1196,Z1196⟩,(R u6 Z1925 6),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z714 71),Z3437,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1360,Z4135,Z1360,Z1360⟩,(R Z2138 u58 58),(R u36 Z2663 36)⟩,⟨⟨(R Z895 u66 66),Z3652,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1516,Z2301,Z2792⟩⟩⟩,⟨⟨⟨⟨Z141,Z2815,Z141,Z141⟩,⟨Z937,Z3715,Z937,Z937⟩,Z1572,Z2340⟩,⟨⟨(R Z473 u66 66),(R u57 Z2923 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u6 Z1073 6),Z3874,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u36 Z1801 36),Z2427⟩,⟨⟨Z613,Z3267,Z613,Z613⟩,⟨(R u121 Z1252 121),Z4073,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1974 7),Z2577⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3505,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,⟨(R u124 Z1416 124),Z4160,(R u124 Z1416 124),(R u124 Z1416 124)⟩,Z2190,Z2726⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2840,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z972,Z3758,Z972,Z972⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨Z507,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z507,Z507⟩,⟨(R u7 Z1113 7),Z4018,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1860,Z2460⟩,⟨⟨(R u6 Z648 6),Z3341,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1296,(R (R Z4093 u32 32) u96 96),Z1296,Z1296⟩,Z2011,Z2614⟩,⟨⟨(R u65 Z828 65),Z3563,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1455,(R u36 Z2225 36),Z2754⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2860,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1000,Z3784,Z1000,Z1000⟩,(R u36 Z1704 36),Z2383⟩,⟨⟨Z542,Z3172,Z542,Z542⟩,⟨(R u71 Z1152 71),Z4037,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1900 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z686,Z3412,Z686,Z686⟩,⟨Z1333,Z4122,Z1333,Z1333⟩,(R u57 Z2070 57),(R Z2644 u123 123)⟩,⟨⟨(R Z868 u2 2),Z3596,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1486,Z2262,Z2776⟩⟩,⟨⟨⟨Z440,Z2889,Z440,Z440⟩,⟨Z1039,Z3827,Z1039,Z1039⟩,(R u36 Z1749 36),Z2404⟩,⟨⟨Z575,Z3220,Z575,Z575⟩,⟨(R (R Z1214 u72 72) u96 96),Z4055,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,(R u70 Z1940 70),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z723 71),Z3445,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1371 u123 123),Z4140,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R Z2143 u58 58),Z2677⟩,⟨⟨Z899,Z3658,Z899,Z899⟩,(R Z1528 u96 96),Z2311,Z2797⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z2820,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R Z947 u67 67),Z3721,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1578,Z2345⟩,⟨⟨Z480,(R u57 Z2927 57),Z480,Z480⟩,⟨(R u70 Z1086 70),Z3878,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u36 Z1810 36),Z2432⟩,⟨⟨Z622,Z3318,Z622,Z622⟩,⟨(R u121 Z1260 121),Z4079,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1979,Z2586⟩,⟨⟨(R u1 Z795 1),Z3512,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1428,Z4167,Z1428,Z1428⟩,Z2195,Z2733⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2845,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z976,Z3762,Z976,Z976⟩,(R u65 Z1670 65),Z2368⟩,⟨⟨Z516,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z516,Z516⟩,⟨(R u7 Z1122 7),Z4023,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1874 u5 5),Z2466⟩,⟨⟨Z656,Z3375,Z656,Z656⟩,⟨Z1303,(R (R Z4097 u32 32) u96 96),Z1303,Z1303⟩,(R u36 Z2022 36),Z2619⟩,⟨⟨(R u65 Z835 65),Z3569,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1460,(R u36 Z2232 36),Z2758⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2868,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1004,Z3791,Z1004,Z1004⟩,(R Z1718 u2 2),Z2387⟩,⟨⟨Z552,(R Z3180 u58 58),Z552,Z552⟩,⟨Z1158,Z4041,Z1158,Z1158⟩,(R u6 Z1909 6),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z695 7),Z3422,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1347,Z4126,Z1347,Z1347⟩,(R u57 Z2078 57),Z2648⟩,⟨⟨Z878,Z3610,Z878,Z878⟩,Z1491,Z2276,Z2783⟩⟩,⟨⟨⟨Z451,Z2897,Z451,Z451⟩,⟨Z1048,Z3831,Z1048,Z1048⟩,Z1760,Z2412⟩,⟨⟨Z579,Z3233,Z579,Z579⟩,⟨(R u57 Z1223 57),Z4059,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1947 70),Z2541⟩,⟨⟨(R u71 Z730 71),Z3469,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1375,Z4145,Z1375,Z1375⟩,Z2161,(R u124 Z2684 124)⟩,⟨⟨Z913,Z3666,Z913,Z913⟩,(R Z1533 u96 96),(R Z2326 u125 125),Z2803⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2829,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z951,Z3735,Z951,Z951⟩,(R Z1583 u96 96),Z2353⟩,⟨⟨Z493,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z493,Z493⟩,⟨(R u70 Z1095 70),Z3882,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u36 Z1820 36),Z2439⟩,⟨⟨(R Z631 u69 69),Z3323,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1274,Z4083,Z1274,Z1274⟩,(R u71 Z1994 71),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3521,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1433,Z2214,Z2742⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2850,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z981,Z3769,Z981,Z981⟩,(R u65 Z1682 65),Z2374⟩,⟨⟨(R Z524 u67 67),(R u57 Z3112 57),(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u7 Z1129 7),Z4027,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1881,Z2476⟩,⟨⟨(R u70 Z668 70),Z3382,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1312,Z4113,Z1312,Z1312⟩,(R Z2035 u8 8),Z2624⟩,⟨⟨Z847,Z3575,Z847,Z847⟩,Z1468,(R u36 Z2241 36),Z2762⟩⟩,⟨⟨⟨Z424,Z2880,Z424,Z424⟩,⟨Z1019,Z3805,Z1019,Z1019⟩,Z1736,Z2392⟩,⟨⟨Z557,Z3204,Z557,Z557⟩,⟨(R (R Z1184 u8 8) u32 32),Z4046,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R u6 Z1920 6),(R u57 Z2506 57)⟩,⟨⟨(R u7 Z703 7),Z3428,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1351,Z4131,Z1351,Z1351⟩,Z2117,Z2654⟩,⟨⟨Z886,Z3635,Z886,Z886⟩,(R Z1505 u32 32),Z2283,Z2787⟩⟩,⟨⟨⟨Z459,Z2908,Z459,Z459⟩,⟨(R Z1056 u69 69),Z3839,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,Z2416⟩,⟨⟨Z590,Z3237,Z590,Z590⟩,⟨(R u57 Z1231 57),(R (R Z4064 u32 32) u96 96),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1952,(R Z2563 u58 58)⟩,⟨⟨Z746,Z3483,Z746,Z746⟩,⟨Z1389,Z4149,Z1389,Z1389⟩,(R (R Z2168 u105 105) u122 122),(R Z2696 u100 100)⟩,⟨⟨(R Z924 u3 3),Z3689,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1547,Z2330,Z2807⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821957 ok1821957)
