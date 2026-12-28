import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1866955 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 136902151184565) (lf 8523604055) (lf 3375445)) (node (lf 99516071190675) (lf 141300197744825) (lf 7047274537) (lf 14227767301)) (node (lf 14966579355) (lf 129207314800843) (lf 140203773452495) (lf 128653061865496)) (node (lf 11879686315) (lf 1540279456911376406) (lf 1153061708313116862) (lf 128657088397396))) (node (node (lf 319495) (lf 68723570860085) (lf 1144036915261587614) (lf 3408225)) (node (lf 84023517546408279781031942) (lf 14161600707) (lf 1925227) (lf 17046683653)) (node (lf 1017906985415508131) (lf 15906480325) (lf 9445818464107210014896) (lf 12080037940)) (node (lf 12819243183) (lf 5973401625) (lf 3227907) (lf 138553095848026))) (node (node (lf 9961593105864873607174) (lf 1135012671898681516) (lf 1876069) (lf 3359083)) (node (lf 7969822190145161576584) (lf 125908377247941) (lf 132507057873125) (lf 15436144742)) (node (lf 56628003282983) (lf 1712209) (lf 1153058409375531192) (lf 15301640246)) (node (lf 132504104607913) (lf 138003676373211) (lf 3227927) (lf 139653681234026))) (node (node (lf 1543675923) (lf 140200686117023) (lf 1892455) (lf 3539325)) (node (lf 12684894365) (lf 1035941177349128326) (lf 69826438324303) (lf 14227767313)) (node (lf 128104984289445) (lf 1531274456747122756) (lf 139104127525053) (lf 16912449594)) (node (lf 101716973625493) (lf 68725718556749) (lf 3350935) (lf 101716973625493)))) (node (node (node (lf 1335443) (lf 136902151184553) (lf 69825364451407) (lf 3490133)) (node (lf 99516339658901) (lf 7121298999747529801888) (lf 128108608659625) (lf 14630469637)) (node (lf 8191210140627843104918) (lf 5167996997) (lf 8855513644349823500462) (lf 11274731560)) (node (lf 11879686309) (lf 122609976533143) (lf 141304358969585) (lf 139652204838996))) (node (node (lf 1368199) (lf 68723839311917) (lf 1585318751787155488) (lf 3539297)) (node (lf 963857191877664902) (lf 1613893) (lf 9224444023324234498250) (lf 12080701492)) (node (lf 55528894308389) (lf 7449747535) (lf 9445818463007429755056) (lf 117659824472116)) (node (lf 16040452267) (lf 729113) (lf 3514795) (lf 16107995236))) (node (node (lf 1433759) (lf 1564735) (lf 1603338648727093284) (lf 3285391)) (node (lf 120407194837147) (lf 8412670172895966150788) (lf 139104127639781) (lf 2031623)) (node (lf 127004935774371) (lf 131955422773392) (lf 17114816747) (lf 2031670)) (node (lf 450613) (lf 9224371956933029609626) (lf 3522841) (lf 16913465468))) (node (node (lf 10134659219) (lf 139650795946142) (lf 13208364209916567142438) (lf 3441023)) (node (lf 14832607389) (lf 5973270597) (lf 132507192090855) (lf 16912449553)) (node (lf 8560118009301034107016) (lf 12544200349672429617172) (lf 1139548160517701820) (lf 119859653066816)) (node (lf 101167217803412) (lf 121510733455517) (lf 3506497) (lf 101167217803412)))) (node (node (node (lf 172037) (lf 4228358203) (lf 140202699612375) (lf 3424599)) (node (lf 7822122132367603810436) (lf 9445602264933327044768) (lf 136905372803301) (lf 15436128358)) (node (lf 2214830105) (lf 14027432139) (lf 132507192107241) (lf 117659019165736)) (node (lf 15906218149) (lf 999917878962077846) (lf 141304224751809) (lf 128657222615126))) (node (node (lf 684626317392527492) (lf 106115557138605) (lf 15369789635) (lf 3457381)) (node (lf 84628054252200188107210760) (lf 5704884293) (lf 9224435015574619766954) (lf 1105978)) (node (lf 125906229436579) (lf 14966989007) (lf 16779067602) (lf 16107601972)) (node (lf 1450033) (lf 136903762026649) (lf 3195149) (lf 128658296356966))) (node (node (lf 270353) (lf 69823350956091) (lf 130307766132933) (lf 3187075)) (node (lf 4093878299) (lf 5839118407) (lf 139104396091597) (lf 17046683655)) (node (lf 1035923583082487942) (lf 14295916691) (lf 2072701) (lf 14227767354)) (node (lf 483383) (lf 6241869909) (lf 3457321) (lf 483383))) (node (node (lf 14161207443) (lf 11806208975238779568176) (lf 1071984270166999238) (lf 10201636888)) (node (lf 4228112411) (lf 12101532535098593296392) (lf 140203907735783) (lf 10200989720)) (node (lf 95669055742114) (lf 121510330671253) (lf 210015244632158) (lf 16107700288)) (node (lf 1515577) (lf 139103053717661) (lf 3342663) (lf 1515577)))) (node (node (node (lf 1220741) (lf 35738222026805) (lf 140202699579599) (lf 3359067)) (node (lf 47830836387863) (lf 13356277955) (lf 1080992019110461608) (lf 1966213)) (node (lf 864779649745649808) (lf 14027432133) (lf 132507192074417) (lf 128654135607336)) (node (lf 7449485359) (lf 5973401685) (lf 3162371) (lf 139652339056726))) (node (node (lf 1417373) (lf 139101174472861) (lf 15504007331) (lf 3424615)) (node (lf 119307817394325) (lf 97926681115943859833552900) (lf 59930565189677) (lf 14362001415)) (node (lf 8412490009117514285188) (lf 16040714443) (lf 140754200363224) (lf 12885426230)) (node (lf 106114751783081) (lf 1558297154291458122) (lf 3211535) (lf 139653412798566))) (node (node (lf 1319057) (lf 69823216705583) (lf 1062977070778040484) (lf 3416479)) (node (lf 10537361557) (lf 127007486173379) (lf 9298240007368016167084) (lf 1187894)) (node (lf 89464347826477860678582280) (lf 14698569923) (lf 1711436585126035516) (lf 15435874362)) (node (lf 483347) (lf 8389369941) (lf 3408183) (lf 483347))) (node (node (lf 46730922074131) (lf 11806208974138999439392) (lf 1071983720075411622) (lf 1089590)) (node (lf 12819112095) (lf 120410416455883) (lf 140203907735727) (lf 117657945423896)) (node (lf 3288703013) (lf 990909030104334484) (lf 140203773386943) (lf 117661971955796)) (node (lf 35737953542169) (lf 1826911) (lf 3457353) (lf 35737953542169))))) (node (node (node (node (lf 1204359) (lf 101716973658265) (lf 8523604047) (lf 3391829)) (node (lf 117108257235091) (lf 106115557171377) (lf 7047258153) (lf 14228168788)) (node (lf 12819095703) (lf 129207314768067) (lf 140203773452463) (lf 16107372568)) (node (lf 11611234469) (lf 12617996333166656798742) (lf 1148555359906676926) (lf 16107864148))) (node (node (lf 581639) (lf 68723570860077) (lf 6376104017) (lf 3440993)) (node (lf 118208171548823) (lf 15235342531) (lf 61030211084363) (lf 10200743943)) (node (lf 1351717) (lf 15906611405) (lf 8892402629997261095088) (lf 12080070708)) (node (lf 16040468655) (lf 729173) (lf 3326211) (lf 139652607492186))) (node (node (lf 1302663) (lf 1135012671898681500) (lf 1603340847951945796) (lf 3391851)) (node (lf 7969822190145161560200) (lf 954875284410613892) (lf 139104396091627) (lf 15704342535)) (node (lf 56628540153895) (lf 663631) (lf 17114833147) (lf 15435874358)) (node (lf 7084346957107568115856) (lf 9224371956933029675210) (lf 3375385) (lf 2031856))) (node (node (lf 1812111379) (lf 105565935485086) (lf 1612349146718330950) (lf 3359103)) (node (lf 14832378013) (lf 1035945575865442438) (lf 69826438324271) (lf 14362001425)) (node (lf 6789194545579406164104) (lf 12544200349672429617172) (lf 1153060609606910172) (lf 17046683706)) (node (lf 846777897163456660) (lf 68725718556701) (lf 3375425) (lf 846777897163456660)))) (node (node (node (lf 1597587) (lf 136902151184537) (lf 69825364418639) (lf 3539285)) (node (lf 117110136316053) (lf 9445602264933595545776) (lf 136905372803303) (lf 14630821978)) (node (lf 1318945) (lf 7315497035) (lf 9372026984762365821102) (lf 11274764328)) (node (lf 12685025453) (lf 999917878962176198) (lf 141304358969537) (lf 119861129461846))) (node (node (lf 1630343) (lf 68723839311901) (lf 1585317652275527712) (lf 3375461)) (node (lf 963857191810515078) (lf 5704818755) (lf 9224444023324234498218) (lf 442375)) (node (lf 55528894341157) (lf 7449731147) (lf 2056419) (lf 125356405981236)) (node (lf 12819226791) (lf 136903762043093) (lf 3547567) (lf 16644866148))) (node (node (lf 1695903) (lf 35738356244535) (lf 1603340847750348836) (lf 3482023)) (node (lf 120407060603027) (lf 1026937276964839556) (lf 139104396091621) (lf 2031751)) (node (lf 127005338443943) (lf 14430150867) (lf 17114816731) (lf 16912449590)) (node (lf 483381) (lf 9224362949183415074970) (lf 3162395) (lf 17047683198))) (node (node (lf 10403094675) (lf 1581121) (lf 131407277777123) (lf 3473791)) (node (lf 8117414157133615939732) (lf 7047094341) (lf 140203907735787) (lf 17046683665)) (node (lf 10994520702001000833058) (lf 121510599237829) (lf 1153060608667254972) (lf 125357211287616)) (node (lf 103366241058964) (lf 139103053766861) (lf 3522881) (lf 103366241058964)))) (node (node (node (lf 303109) (lf 34638710399003) (lf 122610245099679) (lf 3473751)) (node (lf 7822230218758660702340) (lf 9445602263833815416992) (lf 132506789388457) (lf 15704342533)) (node (lf 4362346525) (lf 13758980293) (lf 141303419363565) (lf 119858042454056)) (node (lf 15906349229) (lf 999917328870719638) (lf 141304224686273) (lf 16107880534))) (node (node (lf 756683911430455428) (lf 106115557138589) (lf 15369789603) (lf 3506533)) (node (lf 84628054252200188107194376) (lf 6778626117) (lf 9224444022773874507946) (lf 12885426183)) (node (lf 99517413531813) (lf 16040730831) (lf 141303956185305) (lf 16644472884)) (node (lf 35737416622121) (lf 119311374647448) (lf 3260685) (lf 16108011622))) (node (node (lf 401425) (lf 69823350956087) (lf 130307766132901) (lf 3219847)) (node (lf 4093911069) (lf 6912860231) (lf 139104396091565) (lf 10201735192)) (node (lf 1035923583015338118) (lf 14698602707) (lf 208915598770268) (lf 14362001466)) (node (lf 450595) (lf 8389369947) (lf 3162411) (lf 450595))) (node (node (lf 14161240211) (lf 11806208975238779568160) (lf 1071984270166999206) (lf 11275378728)) (node (lf 6375596055) (lf 12101532535098593280008) (lf 132507192058063) (lf 10201022488)) (node (lf 128654538801323) (lf 990910679573217476) (lf 210015244632126) (lf 16644571200)) (node (lf 35737953558569) (lf 995415378645057692) (lf 3375433) (lf 35737953558569)))) (node (node (node (lf 1351813) (lf 35738222026797) (lf 140202699579551) (lf 3391835)) (node (lf 47832447000599) (lf 13624713411) (lf 1117020816129425576) (lf 2031749)) (node (lf 864779649611399312) (lf 14832771277) (lf 132507057856721) (lf 16107503656)) (node (lf 7449600047) (lf 48934106603545) (lf 3187075) (lf 125358956118106))) (node (node (lf 1679517) (lf 139100905971885) (lf 15772442819) (lf 3457383)) (node (lf 6789122479188201341064) (lf 117111747289283) (lf 68726792429645) (lf 14362402902)) (node (lf 8412526040113757855876) (lf 14966972615) (lf 140754200363192) (lf 14227767350)) (node (lf 132503030849705) (lf 1558297154291458074) (lf 3244303) (lf 16108044394))) (node (node (lf 1450129) (lf 69823216705567) (lf 1044961022799544484) (lf 3441021)) (node (lf 12684861595) (lf 127008023044291) (lf 9298240007367613317292) (lf 475153)) (node (lf 89464347826477860678565896) (lf 14698569875) (lf 1711436585126035516) (lf 15704342586)) (node (lf 1482805) (lf 6241820701) (lf 3424567) (lf 1482805))) (node (node (lf 46731190542357) (lf 106115691421881) (lf 1908841) (lf 475141)) (node (lf 14966595743) (lf 120410282221763) (lf 140203773485287) (lf 119856968712216)) (node (lf 7315267629) (lf 1761367) (lf 1153061709118554334) (lf 119860995244116)) (node (lf 35737953443865) (lf 6376087639) (lf 3490121) (lf 35737953443865))))) (node (node (node (node (lf 1335431) (lf 136901614280873) (lf 8523603999) (lf 3424597)) (node (lf 99516339626131) (lf 141300197728433) (lf 132506789404901) (lf 14362001413)) (node (lf 14966579351) (lf 981897982156300482) (lf 9372026984762366017742) (lf 138548666662936)) (node (lf 12684992683) (lf 122610110881991) (lf 141304359002361) (lf 16644735060))) (node (node (lf 1122439) (lf 68723570860061) (lf 1585318752055656528) (lf 3490145)) (node (lf 118208171532435) (lf 15235375299) (lf 1630363545496281162) (lf 10201653272)) (node (lf 55528894275619) (lf 8707854109071898132676) (lf 9445818464107209818288) (lf 105565196386356)) (node (lf 11745452199) (lf 5973385241) (lf 3449251) (lf 126459138850916))) (node (node (lf 1433735) (lf 1135012671898615964) (lf 1603340847951945764) (lf 3457387)) (node (lf 10404224882845128286226) (lf 1026932878448541828) (lf 132507057873101) (lf 15704580202)) (node (lf 56628540137507) (lf 663629) (lf 16980599019) (lf 15704342582)) (node (lf 8855234388183685070992) (lf 8191345281055680184474) (lf 3408153) (lf 16913399932))) (node (node (lf 172051) (lf 139650863194286) (lf 1612349146718330918) (lf 3383707)) (node (lf 12684861589) (lf 8486466157489704943750) (lf 69826438291535) (lf 14630469649)) (node (lf 8560118005452542083208) (lf 1531274456747122708) (lf 1153060609606910140) (lf 116561118134336)) (node (lf 103366442524836) (lf 121510733455565) (lf 3408193) (lf 103366442524836)))) (node (node (node (lf 1597603) (lf 136901614182553) (lf 69825364418591) (lf 3359063)) (node (lf 117110136348821) (lf 9445602264933595545760) (lf 132506789404841) (lf 15301640197)) (node (lf 2214846489) (lf 7315529805) (lf 9372026984762097385646) (lf 105564391079976)) (node (lf 15906250925) (lf 999917878962176150) (lf 141304358904001) (lf 125358687682646))) (node (node (lf 2751668233) (lf 68723570810925) (lf 15504023779) (lf 3391845)) (node (lf 18143619768341) (lf 6778560579) (lf 8781713157805590528170) (lf 1105974)) (node (lf 99517145063587) (lf 7449862223) (lf 2056403) (lf 126455917625396)) (node (lf 16040452263) (lf 119311441764505) (lf 3383707) (lf 138553766936676))) (node (node (lf 1695919) (lf 35738356244527) (lf 128108474425541) (lf 3252619)) (node (lf 86871888846994) (lf 1630279) (lf 132507057823949) (lf 16912449543)) (node (lf 127005338427555) (lf 14698586323) (lf 16846250203) (lf 17046683702)) (node (lf 434211) (lf 9224371956382669815962) (lf 3195163) (lf 139654889193596))) (node (node (lf 14161191059) (lf 35738356260897) (lf 128108608643271) (lf 3506559)) (node (lf 2214846491) (lf 7047094281) (lf 132507192090831) (lf 92369177608216)) (node (lf 129204361732267) (lf 121510599237781) (lf 2089087) (lf 126456722931776)) (node (lf 4228309015) (lf 139103053766813) (lf 3547567) (lf 4228309015)))) (node (node (node (lf 565253) (lf 4094124059) (lf 140202699612367) (lf 3490135)) (node (lf 1237015) (lf 4765294659) (lf 136904835899561) (lf 15704563818)) (node (lf 4362346521) (lf 14832738507) (lf 132507192107217) (lf 125355600674856)) (node (lf 8707709976289488486564) (lf 1777753) (lf 141303956250817) (lf 16644751446))) (node (node (lf 9887797121271134814212) (lf 139101174472885) (lf 15772475619) (lf 3359079)) (node (lf 88520954929301) (lf 6778691653) (lf 1941613) (lf 14227767303)) (node (lf 125906229469349) (lf 13893198023) (lf 141303956054201) (lf 139650057355316)) (node (lf 35737416605737) (lf 136354006220952) (lf 3326221) (lf 16644882534))) (node (node (lf 663569) (lf 69823350956063) (lf 128108474179749) (lf 3375485)) (node (lf 4093878293) (lf 6912925767) (lf 139104127590605) (lf 12080783412)) (node (lf 1384489) (lf 14430134467) (lf 208915598770236) (lf 14630469690)) (node (lf 450579) (lf 68725718605909) (lf 3178801) (lf 450579))) (node (node (lf 945840594210685075) (lf 11806208975238779502624) (lf 1044962122311188646) (lf 12080685108)) (node (lf 10805829787) (lf 1663051) (lf 132507192058031) (lf 105563317338136)) (node (lf 128654538793122) (lf 990910679573217428) (lf 210015244501054) (lf 138551351017536)) (node (lf 35737953558553) (lf 1135028616763637916) (lf 3408201) (lf 35737953558553)))) (node (node (node (lf 1613957) (lf 35738222026781) (lf 1004422578034032798) (lf 3440987)) (node (lf 47832446984211) (lf 15235326147) (lf 1117024664621465768) (lf 16912449541)) (node (lf 11208532131) (lf 15906513101) (lf 132507057856689) (lf 138549740404776)) (node (lf 11879702699) (lf 729175) (lf 3195139) (lf 126458467762266))) (node (node (lf 1679533) (lf 139100905971869) (lf 15772442787) (lf 3506535)) (node (lf 7969714099905612644488) (lf 125907840311491) (lf 68726792429613) (lf 14630469639)) (node (lf 1368103) (lf 16040714439) (lf 140754200232120) (lf 14362001462)) (node (lf 132504104607919) (lf 122610379350227) (lf 3178773) (lf 16644915306))) (node (node (lf 1712273) (lf 69823216672799) (lf 1062975421309026468) (lf 3473789)) (node (lf 14832345243) (lf 127008023109831) (lf 1957999) (lf 1187898)) (node (lf 97318121824421) (lf 8043744303020015894674) (lf 1711436585126035516) (lf 1966138)) (node (lf 4094074901) (lf 8389369933) (lf 3522871) (lf 4094074901))) (node (node (lf 46732801155093) (lf 141300197744829) (lf 7047274597) (lf 1089594)) (node (lf 10671579287) (lf 129207314784459) (lf 140203773485263) (lf 125354526933016)) (node (lf 4094009381) (lf 1540282755513507910) (lf 1153061709118554302) (lf 125358553464916)) (node (lf 106115288703145) (lf 6376087631) (lf 3162443) (lf 106115288703145))))) (node (node (node (node (lf 1597575) (lf 136901614280857) (lf 69825364451415) (lf 3473749)) (node (lf 117110136283283) (lf 141300197728417) (lf 136904835916005) (lf 14362386518)) (node (lf 14966841503) (lf 1053955576194228418) (lf 9372026984762366017710) (lf 139648178307096)) (node (lf 15906218155) (lf 119311441649815) (lf 141304359002353) (lf 138552693194836))) (node (node (lf 1237127) (lf 68723839311925) (lf 1585318752055656480) (lf 3514795)) (node (lf 711652314142883974) (lf 8338874188302428700867) (lf 1630362445917274154) (lf 11275395112)) (node (lf 55528357437477) (lf 6376005711) (lf 9445818464106941382832) (lf 116560312827956)) (node (lf 12819226795) (lf 5973385241) (lf 3482023) (lf 128658162139236))) (node (node (lf 1695879) (lf 1135011022027194524) (lf 13134568226422339960868) (lf 3342701)) (node (lf 87421711769747) (lf 1026937276495052932) (lf 132507057873069) (lf 1966215)) (node (lf 56628540203047) (lf 114912791199888) (lf 16980599003) (lf 1966134)) (node (lf 8855301943827497287824) (lf 9224371956933029675162) (lf 3424537) (lf 17047617662))) (node (node (lf 221203) (lf 139650863194270) (lf 1612345848116068390) (lf 3408255)) (node (lf 14832345237) (lf 5436399685) (lf 69826438291503) (lf 15704342545)) (node (lf 8560118009301034123400) (lf 1531272257522401300) (lf 1153060609606779068) (lf 117660629778496)) (node (lf 103366442524820) (lf 139103053766869) (lf 3440961) (lf 103366442524820)))) (node (node (node (lf 873787397950718084) (lf 864792845361676440) (lf 122610245099727) (lf 3408215)) (node (lf 6641530511650192507012) (lf 9445602264933595480224) (lf 136904835915945) (lf 15301910628)) (node (lf 35736342732825) (lf 7315497029) (lf 9372022478413690945710) (lf 116559507521576)) (node (lf 12684992677) (lf 972895731106496662) (lf 141304224751857) (lf 126458199326806))) (node (node (lf 6198790635083801870468) (lf 95507501207548606221221916) (lf 15772459235) (lf 3424613)) (node (lf 84628054252200188107210772) (lf 55531042021443) (lf 9224444023324234301610) (lf 475143)) (node (lf 125905424130211) (lf 14027448519) (lf 1859795) (lf 128654940913716)) (node (lf 16040583343) (lf 136903762043033) (lf 3178765) (lf 139653278580836))) (node (node (lf 927837191354318982) (lf 35738356244511) (lf 130307497681093) (lf 3449251)) (node (lf 1946378261) (lf 5839052867) (lf 132507057823917) (lf 16912539772)) (node (lf 783718705347707014) (lf 14295916739) (lf 1144052860663447770) (lf 12885426234)) (node (lf 434195) (lf 1810525) (lf 3244315) (lf 434195))) (node (node (lf 10403111059) (lf 35738356162593) (lf 131407143297191) (lf 3539327)) (node (lf 2214846487) (lf 12101532535097922191368) (lf 132507192090799) (lf 98966247473176)) (node (lf 129204361715875) (lf 119311307415701) (lf 69826438225983) (lf 128655746220096)) (node (lf 11437260579666835849238) (lf 139103053717709) (lf 3178821) (lf 11437260579666835849238)))) (node (node (node (lf 1122437) (lf 1548349) (lf 140202699612319) (lf 3539287)) (node (lf 30238247673875) (lf 5033730115) (lf 136905372803241) (lf 1966085)) (node (lf 725166411895472272) (lf 15906480331) (lf 141303419363561) (lf 126455112319016)) (node (lf 4228259887) (lf 5973401685) (lf 1157564759124345024) (lf 138552827412566))) (node (node (lf 1679493) (lf 139101174472877) (lf 15504007363) (lf 3408231)) (node (lf 84122774184073) (lf 55531042086981) (lf 68726792478821) (lf 14228185172)) (node (lf 125906229502117) (lf 14966972619) (lf 136904835801273) (lf 475190)) (node (lf 11215841098488869093392) (lf 1794139) (lf 3162383) (lf 138553901154406))) (node (node (lf 1187977) (lf 69823216705591) (lf 1062977070778040516) (lf 3391869)) (node (lf 10805813403) (lf 98531217821735768159698950) (lf 9298240007368016167116) (lf 442385)) (node (lf 26940786663433) (lf 14430134419) (lf 208915598639164) (lf 15301640250)) (node (lf 483363) (lf 6241820749) (lf 3359031) (lf 483363))) (node (node (lf 1220629) (lf 11806208975238511067168) (lf 1071984270166769830) (lf 442373)) (node (lf 10805829783) (lf 12175328513094859710530) (lf 140203907735759) (lf 116558433779736)) (node (lf 1417261) (lf 972894631594852500) (lf 141304358756543) (lf 139650862661696)) (node (lf 31339772715033) (lf 1135028616360984732) (lf 3424585) (lf 31339772715033)))) (node (node (node (lf 188423) (lf 68723839311931) (lf 1144036915530023070) (lf 3375457)) (node (lf 47832447049751) (lf 13624729795) (lf 1117024664621449384) (lf 16912523388)) (node (lf 15235063971) (lf 14832738501) (lf 9445818464107210014928) (lf 139649252048936)) (node (lf 11879702695) (lf 5973401625) (lf 3219847) (lf 128657491050586))) (node (node (lf 918828892453732484) (lf 864795044384964764) (lf 8634112179769926238370) (lf 3539303)) (node (lf 7969822186296669536392) (lf 125908377182403) (lf 13429720636300764741676) (lf 15301927012)) (node (lf 56627600613411) (lf 16040845519) (lf 136904768684216) (lf 14630469686)) (node (lf 132504104607917) (lf 122610379350219) (lf 3277077) (lf 138554169589866))) (node (node (lf 1204243) (lf 140200686117039) (lf 1062977070777794724) (lf 3506557)) (node (lf 10805813397) (lf 963883583311200390) (lf 69826438324327) (lf 12885426193)) (node (lf 101716705222821) (lf 1744981) (lf 139105067180221) (lf 2031674)) (node (lf 103916265447573) (lf 8389369885) (lf 3277117) (lf 103916265447573))) (node (node (lf 83417800140907063963435012) (lf 106115691389105) (lf 57731273498665) (lf 12885426181)) (node (lf 12819095707) (lf 120410416439491) (lf 140203773485231) (lf 126454038577176)) (node (lf 7315365933) (lf 1540282755513507862) (lf 1153061709118423230) (lf 126458065109076)) (node (lf 106115288703129) (lf 8523604059) (lf 3244363) (lf 106115288703129))))))
set_option maxRecDepth 524288 in
private def p1866955 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216c3e985af0a76083c48b84cb122b1d040e887568fa714bc24b853b040a19d439587d3099604bc22c40378b12216c01b84970a760814391890783a21c8201bc09f0b5e013c20d88e7020621941aa82e107220ebc1ca85fd04c200dc44ac7510d17074439d403786f616bc2c488e710b60fac04f804f0836237c2a1884b120e1a2c42c81510a5e145448c8511112a03a41f98037007a1f4c0b989150241246642c85890a76083c2b08917912a14a411d81c28ac3158426883f301ce07ac48ac12312270ad431849078a86162444985670a2214ec107823d1173206c393c67d03a219e2345c5430b120f3c44985670e4e144429d820f047a206c1e8868a90cb106c0818543013e239c45c45f586c217d417743eb813e16bc2a1858906f610441a9857f11be212c43284f9009e03fc08183c7079a0e4c1f5890691cf027c2d785430b1213c4473881f091615f420d838508ee20860148820813f150c20c809e92230e8c44d4907853e0c1a22fc49108bd145628a8906921f148429384d1068d24361d5838e9217072439b490986960eac1ba451b8a36241e1a3831b0ac522e645c8392920b036c1e545b78ca216da481c29b060d20e6231883d08851ca600c80e510351c9e2a188930ace1c9c394834b1072206c480c019003a0de241cc34b01ca08f41ba83ab0e651ca634388390e511c9e3938683107118c61b08631089123fe1ac853091fb048c0f246118c9e18441be48fb896e154a47cc34d0a6123de2a988f590520d82302c64f0c0918be327862e91e70d4c29845c78c9e171a31dc63b0cd523c62c5853c91df165440f48ed8b2a20722fbc64f0bed23ae04381e68bbb17b42ee48e9826a058a473c58709e2237a472c1470c25238e456857091c3089c2ab48df8a8615ea46ec34b0715122621681350912116a46dc2510ae50d76004800d06b916ee2dd804091b3121422b48d78a6e0a4246ac2d511a70df4309863b8c9618ec23148d19046109a312c6270c49233e08a889f119b109c41f861e9197143425448c98116030a463c84d0aad231642685709187109c2ab88c18cae188245fc08703d522f64518530917704a422248b985c20a8c29848b7875e213a45ac3610c6a1802459c115084d22c60a18464915f19a42edc64f0bb522b633488ab8c9e18e2454c66d114f16a41b048a5886a12a2451c009001610fa450c2d50fcf0ad41be87e706c1227e04d837e913b0a74298489b856a0d8244cc2050a75225e18383cc901f094440748958a86161c2b248938a86161c2b148918cde17ae13985ab8b5617aa447c2d5111b137c231488b880215c2444c12303d116962d2862e910f137c23248858566110a156c2ad059e0bba441c4b70aa91b760a184668ca7122c2c7853a8baf02c42eb86650b851676329859c8b6316c402045af8db2074436e459b8b5e00d203ec07d06c916662cd859891030b541be487f8cbe16a41b2487d856a21ee22188798c620d82121c29b06260b22120c2430072090243bc34d078d21d62b3856507e2206a304c2390c1121ce18e831908ad21c627a814d08e5215616e885490df03241e2486d863e0b0a435c00d05b611c423a84f5029d21a618f82c890cf13d42934865804e00ac1c986ba90c7120c3d74861885a116a42fc85d09a613443f2803f0472159a42ec5630aca08dc3f2485b8392072c39b485988fa120c38b47e587da1f9242bc23503cd17e632585f890ab13cc2384853896a115a428c257104d213e103853c8c1b081c29d45ad8b5a18341be484d900a1952425c4eb0fd92126200884784a615d2422c401104e210e3fe837c9083193c308483f8cca183241ec6350c5520e611e823b107120ee16a8462865310bc2984327864e0ca241cc4d1007d0da600a801106d1180e30186590c4120de14c82e0906b13942b848338a9a14c2418c5c30cc716b43318574905f133401f482d846a159a415c8050c55206e268881a905316943024827880215d2412c4190a0314042bd4823900a187a405c57d101615fa410c1ab009d207e245853886530ca42b8481d840214f2316c6590c59206e269803e8b9719442e548198aea0cb42b945cd8ca617322e8c21f0aad169e2d385d086d30f641b446578cb2195a408c8110ced205e1d5853e902b005400883669027080429d481183a219ea407c3ff0ae9203620983929017106c27c804e8c1308dc01f45a98b521822318c6310c96181a2fac5f5101319643014807840a14fa402c6650cc5200e208839290030f4c2ab47ff890e14e22fdc5a90bf51ff6308864f0cd11fee10087f98b2a14ea31ac6650c691fde15a84488feb08c401f47d9862a1f622fec34b07560e322f7c5fd0ca217ba3f9c45b08b20c84267803e8fe3116c22c832105851fbe19e87ee894b12dc25246418caa199432047ef835e013a3f6c5890af51f6618b8562828b10cc298409f89ee161c2bd409d813e02740a241478c9618ea0a2c145028e1f6400047eb80ee0d923f4c5a70c611f9e30685ad0c011f961f5803e8b7316142bf45b18b72167e01a859f0b6116662cc80008fc710ec18184b08fc3000401a85990ca216ba3efc301082a0f0a3eec2570ae51f6e113855485ff0bfc15347d98082167432985b88faf16e402045a58b4a196a3eac29d053612a23e9c35506ae003a3e8c08b06ed1f3e3c283970f29) (ReplayFast.packedGroup 6 0x154c212826704460c342d843118622023a4adc21f12b3045413946d58daa000c00380050c35248e1ec8922809f001402749478cbe1894213484387ba251a214c3430851102e1d583b10df10c9e20588431069099e20183268473151c1f385630ace0d3411c826692af01ec0594953885a24dc16d8390920b1ddc125874c864f0c9c212485d8a8e2172480c2b506c5219610589528fb3001c00180288c1300b417944d5885a121422c4239847218243ec83210796255c1bc42678a8e159c2b18267078d13262a383e70ace158c0c9834d1202219448284c909aa00fc06d80e507960de419b8902920b151c1f385670ac6064c1a6890110ca2414072803f0fb20f2c4abc06b0d9d24160c9834d07ce24042a3837906420b1401f829b12092556274847092a70ebc29e4951856a18141b0494f8ed6121c3b6407d874a01f24a6c3f9012a17f216bc29505ad252e1d5853885d30ea4016811501610b9e17482e7084925260e88748928f0d14212487390e6023a4a2c143110d250e0e8874c8c07180c1b0494183a21d2a49fc82703f224f62d5866e92770d0c2d84939867a0b1a49bc42d090e11c2153c34f057e0a9a49ac42d08ad24ce12d82590b6124c6245853a92530ec4494492f80aa01442144907920e24b642d87229257074439e49078396241a494c20b0a7917c60e5872a800300042f843d787ae0adc1b047338ebe072c39948a1914222ee1ff84010f1522863cc83fb0f4505b60b684ae90fb023411981e690f7026c1c148718e8a12dc3a0486d81f6045a435c1a9035a0482434c4c50951061e02683370966061c0b8485f8056009c1c7484b8de61afc37846c58fbe1b123f8c25104ae1ce23efc5750d7e21ea365c6cb0dbb1f0425b87ae8d9f040406646cb88861eba363c4b708851b163a788470e6d1b063dd84b70f511afe12b85748d771c7c3dc86dd0e991ade19f850d0d63012421046ad887a14c2354c43708e1015e298811f03c9005e02b80168d4f1a9438481f50dd91a960fd81f30de11a7e0e587208d371bec04d873e8d330ddc07383728d2b0d44298468780121a1a348c03b01991a3e015802908f11a1e043868383d2079c0c781388cfb0d3418182fd077e0b141b9467986060a9a0c3c4a9030e12ca33ac39f113d049e09384448ce710dc3f8439987322282338c5470fbd003e34c800e8ccb1a1c35346598d061a92328c6790cc9193634f86588c931a6c32846278d2a193230dc6750c91186633886268c2b1a4430d45e18d1e1862027c6730c29009633e85e0802f005c012402f802e00ba018c0170061001e003804e800b001402740038006013a007c6c7001d1a9e35d800e8d4b1adc00746658d5a003a32cc6cf001d1946365800e8c9b1b1400746498d52003a313c6a5001d186e360800e8c331afc00746158d4e003a2f0c6b1001d0116022800e8087010c007402b8056003a014c029001d011e023800e804f009c00740358bc200d2000c5e10001168e32485a28b4319342d045c18c9a17022e9c6510ba517b632c861a8b93199430c45b58bda17222d9c6270c2900d62da80348b4716cc01a40018b4600022d0c5a1000120de23e887c8fe3001c435409d803e02723f7c02b0fe11f7e2c9885e869311fc45d431d887221c20dbc053036d028600f80a085af008c16b42b9802a0ae203fc54d0fbd0046008807e80bb017418e43478a92212a172c02b106d007600e886c85c7007443442e180ba0d2216fc02b05c90b1e01582de838f00ac17141c580560b82019c01d058d00960128032811f01741a340198032023a049c0190125024600c809080b7016c0e241c380b6070a08dc05b038d00be012802e80b3016408d4031804a00c208bc059022d0b0e01587ee814f009c05340a9804e02a20a8c02902a1053e014814e8157009c055413b803a0b0a00dc01b0275046602c811882a700a40a947e38a9a1f8a164c01d05910b1600e82c4859700741654139803604e2417c059105d240e1898902924f14543aa4243803a090a325c4950a7d07e608a81f904e5191619f83310a4d0cce29083330a51190e32586448b6f196432144c781ae0a32262c4c5098e00fa020c5b70081097612e8925880a15d2491c3d30ef524860d88168923f195c307459d8b3a000248ec3d30aa5246e42685549233137c2b848bd8b8602c2417c0f501ae045a26cc4950a75133e267882e89af135c01e84d880e701cc45e490f8a9a12aa473c7dd0ae621ee128873890cb0d341f3856710ee099e1e1819301b61f6401f426584ce0124132481b8cb6188c1ef855701a6109a206c40d0ae9193e04d83a1070111a623486398c72193c405c6690ae51fc616f832f067a148a1f8c3f107de00fa3e9c5890a7115861cb83608a3707a40f280e5012114562a5876287d71d6c10f876e87231fc400e845a863b0c741a34037806e1ab40e886b0813f125c44c4037813e16bc2a18589006e202a1aac3a310f500de2c485430b5e027c42d83eb006e13e40d0890f122e146c292847b07221c8433c881b047a159c43a83cf06aa1cea1c8c5890a8616bc04f885b07d600dc27c81a1121e245c28d852508f6074433e8723103608f42b38875079e1d441aac3a30ac100de2d7809f11ce16242a1804f0836098408188df0a2a21941aa82e107220ebc01b87d3122f124448a47d38b12)) (q (ReplayFast.packedGroup 6 0x15342544a8d87f215fa4f2c4b7106d0c862d78135131e116c19089e4951718d45364a8981d20912543c1930322078a542c95d136e280a401c3d911f5013e2d78007009d01be19c8353079a01bc4014a6394c6256a541c069014d2a0612b876094ff0e744404a7d87ca0f2a53dc4b1095206a40b840258b5e00140018007004929de2548a77095d29e62d784eb10d212bc2be8a77887a29d60d3817094e727143984a718c7a16cc1ce8a6f88022202536c1430902119a4e2c2090b2a271214fc335053e0c12535c48508e529a627b857a8dab098412f86d494cf0f64532c4010731298e4db85d094c3236c4268a02829305240b248c5918a23ea52fc2d514bb137c41c4a5b94062966426896c94af137c5094a55862a0c1a529c75702521c2a528c10304c5291e1e68a470785293e01c83f68ddf1c9439086ef0e4629360fa824b12b520d62d780031069292e39681c90e8529261e6806f878603f40378a4781ba0332522c0fd00de0332521c243079a0f0c06e831f07ed13f620c84fd0af5290627f857c933b07443b04953835e1422326c5af000a001c001864c835b06b43ecc5af0fb109be1d0826e8a0f09ac4ce44b9890e254a095c4b902551416282804d0a0d09be0f9826e91b3133446c42d1873a0b420c3c33f030d049e23f8126941b137c2b945838a9a160a153c431054d27ce19a8a0c889f113c4f9487d80de21f230ac5af000a000c00386148d1f16bc0018007000a1a3a410c5af10411f6600287d8947f0f642b04a3d8a8e23ca51dc2c7029e11d251cc493131d28de2c88562946b0ffc1e98424946718341d94a3189221fea1aec35d0a6128be1108554945b1ff443d4a2b8402241a514c58b1251200e1a98802944f09cc13c8197036d28962a588f89447152c2bd4a218452155250fc0770bbd28761ec855294370ec44c0491f88020f641be891f0aa528660bd817f04f110a62018428942f12dc4418445142b085c47e4a1384a611fc0a1863908c928460d98040941f0ffc4234a0d853e0712505c4c30ac5282644f83e3908219a442443e184560f8c2ab42b187c20ac41b04a0785aa16b42f94a058552115a429c6690cce181432b83610aa60aa44294a03843e1552138c22904e1280618183c293ff07a4034851a93fb043421342a38546071216fc2a305bd27ee25b844492a3254433449f9822a23424fbc29d059127d61ec83a3106d27ce14e89d093e3030c0608069015527be045837493db087c39b49c38a92270a4bbc7d512ed27ae39b8763128a1d6a4f4c0e7003a002c04849e583d2079407289e493cf10cc0f481e508b2116c072832113cb064c01f49e3891e201a4f0c205040e00ba4efc3a111a927761a583ab06e5276e19180e9007d035e1e280f501ae0332442c4bb110927664988742868716540df828a81a7210c21284270686034c2d849d78836267e130857e8db3140c12f857c8c8f1b640028003000e194225fc4310866194201ac0350c8e12fa369c34d133e21da30cc6d3000a001c001861893ab044c1ed8426812701b404949d383a21d4a3fac29506f91c9e39387f4847b1c9c11e48358e4e20d242ec72710b91f6639387d884731c9c11c40458e4e0112434c72710d1010e3938042804f1c9c01340478e4e011a014c7270051217e393885e80571c9c015468f8e4e1a3a1f8c72707e1133e39384ce898b1c9c262451b8e4e146a43ac72710e919c639386708fcb1c9c3f247f38e4e1fca01fc727007d274619082c4939f036c066428f81be0a3a071c0e3022d273601281d10ca1272e09c81e491d307f447449c983ce07ac1028138938f039c0f3455d844e1572057c09b015d271624b8540938713ec2be49c1838a0e4a4dfc3d900f926f61fd837e93770f641b049b987860cfc254458389fa10542c145178b06145c2bf49b78cae17924dac2ab0fc10e6e1cd889e93670f542ab481f8b1e207a4d8c3d506c926be0bc8270935b03dc05549ab891e14fa157c2af0b4124061d389009353053c23c45df869a0de213dc1e904f607aa117c5a30bbe08ba30dc1c90c35269e0e88024924b068c02d425b84b624924d2c471134711d427a814e85e700b415a85e70bee0bca051c0a302312686106853c933f0cdc1e5499d88021b124cdc19103c9266625e82290ab904ae0958444932f081c4cac08b03cd264e472846684df050c04d82d5090200b432786130c2e169c2da85dd02b202c413781ee847b08ec11e803e932307243a6498f826a11624c6c62f0889255621a8954845b08b425e855490fb03f405347f590fa1fd2229c45308aa0c9241ac005000e009a204c4091069262e1c7833b05c9236616088d8931306fc2924987816216d430b49858caa17241dc498385320b121c0c8ab1075007e011801f07012606245853e92ff07ec4ae42d787520b5a112c3df044a155a4bec6231036210c2cd497b83f6045413b4979853625de18982c492b309444ac48c1918210aa167c2cf06f925d61a683e706e9117609d845c92e70d2c1a688a08c771394169863b106925c641f85f292df121c29f496d84a215d24b1c963078525ae260845692d3094410cc21903f1259e01682ee92cb040403a496382020f2a4b0c0d900d6006216bc02d05e20b5c179495f8b8e188a168c34305a20bc2093c4bd024d2576128895a84b315d412c825b0aae) (ReplayFast.packedGroup 6 0x1dac3d787150dfa1cd639a896c8fd3012c3f4449f840617840268049035e06ac0d08903078a27ec132834d12060f1417c83c306ea14ac154847b093e24241d885330a6e20bc14980db019a002c16384790d8329743e2449f855211ec24f87c90e6607f40f381e9042e048c3608af50cb618bc22387aa955b0a6416349fb80920be40d081af009a11b44d4c8790a4a09fc13e872b83ce241a236c265040717841a6801b0a961b4c07f872b082a15e42bb8411104221e4101800700062b92101c0ff05f2068412f8525113a080a1dac6c10f761d743d4877115e227ea101c04504060dd40398537091e1a0c39842038e661a541ba807308da0ed455682c515a6080c0f348798632023a395c5e10a9619661a689790785189e24789a885032b6414045e184862b5400d872b15f61784134824315aa189c3488af9078917861218ad508f609a4121862705521a442f04627882a0f0c023c35906b6011a2f0cacd0796001c001864d06a6196433286270bc20e5c1ec88790d8d2bee3958afb0a9603fc1344691800e000c34882c895f7152c3958243078a041c134472b8486006c024872b15b62b9c1e54af98aee158a17cc06b05f12bde4a0876095b70d641ad80448e5706ac0d780490e560924295854b0a8e11e456d82a908f62bdc1fc8ad195d215d433486670c5e195c3e286c115a12bde1218ae707892bd6360855495e7151c2a585150d971f343bb86dd0d962bc62d28a0295b72b6c0d7854b03422b74292859504c92ba63d787890f9a1ee436e89f495b7151c295872b035606bc23c854b04920aa456d46cb8d961f32573c0330596002c3484add86320b2a56bc1a1035e2a7c13e83190a492b4e01d803d04891cae14c8032828b1b043e385750cd2199c3178657088615543b582270e55006e0a28ad70fd200140d38821003610cc22a8120921b0e1416347e9820e03fc43b83c50a9a240a00dc01b087a153456f412d8a56048200dcae9028a240c573804915ae003400482a9058a071401d803d019a1b4c1e2852b15a62b7409183f90092092423d812d003615d444786688037048c1fc834d001211ec1d58909071e006c24b85750cd218bc22487a88037006c04580a68e6b24f44bf412d8246151c024834d001214543d787c10f9a27ec25b87e90cba220c51782170e6a265c09680a7121a2a2a56ec54715b92ba621c814512062b9c0248ad7001a002412482a908f60b1401d8ad3019a048c36983c50a8e0fe4574848b0f8e2bac577c6c10f892bae5758aed888e1ea2575c6630c552ba62a38123049211ec3e585750cd21eac3de87c90c5e27ea573c54b15ce10f456f4ae78a96012456b800d00121b4c572c0cd00760b12571c7150f4a1e9c3a08a0d15c322b44a24ad7828a2b5a56fc1af034e12aa56ec24915b711ec3dac7b50f952b6631588050aea1f2a56bc00d006604ec219845506262b4e5698ad5820e03fc1e2c3c50a5a0f22569c0051042069c09042f981b203320a2c04b009a05141344173807205ca0a2cad3069a152c20a83c305f2152c1a6800d028a0b12569c00d15a60be409d42198eb21db439682190dfd1cc63ae81cb0e612b4e026804b04d2012c0068009159a033401d813a95a3110c2a98acf87b21df2566c54b082a0f22447c62f115611244474a8b8e3e1f043e687af0f321ee43a682d50d8e2a2c3154acb8c5e22ac564888f8f4e1e3444787a495931124363872f02521c62140c7bd0f561b1c3e4427f850209fc29247b58f7a1eac3da87c9141a20ac3634ac78f4e137c3d24a5d8d821f1c3d987bb0f521e4c55c8a5c958b1f342008796958710043c64ac188021e3a4c8c9910e692afe3e384010f252af621c853095771f1c3d988870f752ae616a87b2956f1e6451f8788956b10043ca4ab39056110a500ca01072e0e7c37b4a018ef20e9437c4869807e0bf443444af87d22422256c4af0a5612b2123c03b007a091a086c54d06b22802079c10d084e03cc0584ab18476134c2b246d3869a1b4c48183ca8927149428f819d0302124c0e14aa1807e2a7c5504149825a0522557c07701850eb604583ac955b11e423b842d093d2aae15a88f49553166c2e580c480fb0f4403e4117822e0a424abc3770d320062400c2db005505f60d0852482b705f40da815a821f043c4ab418d8a4e147c0c681c285bb0c0c53d40a185b60b74001802a80c3018405045e5843e256c40085e4954f039c048432f865e0b1a229c1e903ce1a0c2298a9e954b1ee438f873509121eba551c4ef0376148a550c08903cd2a7e1198231007d23761d588dc91c721d44ed85650ac60fbc11e488789be238c44348018cae200254ec9d30e792a6e2b3856313b7134411e49af92b224f4507493988e624e423a416f82de0012281c5030af905f60be89ae8b5f16bc4ed49e18b5e27824f3c5af13cd1c9e2d78726847b16bc11e44c98b5e132242ec5af10b908e62d7823890d316bc43440058b5e0012001c5af0005001e2d7800687e316bc1f844cf8b5e133a262c5af09891ca62d7872890eb16bc43a48b98b5e22e2338c5af0ce11f962d787e48fe716bc3f9402f8b5e00ba018c5af00610b0e2d782c2807f16bc01f4a9982fe08ba3ecc5af0fb2000c0038005005611da54bc5af07d20f9401f4a9587f622021d6c34b075a0dda549c0e113292a460c881ea951f))) (q (q (ReplayFast.packedGroup 6 0x12541ad89250eba2d045a38b49873a0e8c3bc4b47968e0d843454b478c0a196c47087c496832d044454b45967a1dfa5a1cb2b0f2d2d0657b8b3f87b21a2a59ec3d90f6d249601e803b16762b4c2c58201103a15f40f4851b017224941484b3b83d60794103809094b329642e84b398ba2213446d48e18aae088439188e10e9d2cc61108b310e452c3e3ae85d10ee12b5e56b88ad161d25fe3ad87bf0ede1c644bf8700966f1efc4dd8780960315d458084df096126e619d81c4921f0fe41e24905920a1d8a406c3531019222e3b083d90ea112c63ac82510ed903f608280fd0789124e249890e8607222c46d830282df153418089b880ff153456c813b00fe12a42588b29007600240b7804b0a192cd62a583c7079610544814b338f1e227c37f4b31844e1d3a263c0db098d2cbe16a8a6c965b22043a1486b8efe29fc3bc428f90d62b6a072c0e5051d2cae1ec877887932b6403f8b290009092e125873a804f01a4013424b84961d920fec1fd03d105be2a680cd02de0cfc1e44b29895206a42584b278eae1f743a04b258e8e1afc3ae4b238eb21afc3a14b21800600140074b1f895a01340b8428b83720a2a080c6590da604041ba4b1188f62c443e54b1d8a9619643698375082e0be258dc74f04a61cda58cc43d02de243a445c77711161d9a24dc3c302020f2a0c2c979093613a421a8a8e8307060c0c281eb120d2c5e17c81ea962b1e4458088269627095c39d410182020be2588c75f0f561ef43e48749096e2acc35f4b0d8ec2095c3a54b0b9616095c58649ad81861a1c4d680be961f1d843db87bf0e96137c3ee4b0d961a1d5a585cb0b0e810a063e5875f0f2a1d24200825705012c36363875a961721c42214a538eae294c2244b098eae09443b54b0792f20b1418f83c2960b07443ad4b038ec209443ba4b018eb609443b74aff87ce0b8a57ec1bd0a492be600180cc95e31fa42ab88fb07d52b563d984df0f7525261a688dd12920e3a55ac491058928be1e680dd07ed252620788348dab10f44a4446d83921c8a181c88b0ea506be36a81c90c8d011e1ac854d00160c0c236401b803606bc02383c1077a28ba24fc64907ed011e0d7845500360c7c24f800b06b20a6c15f8047079a152c483864904ca09ec54f809103fe079253bc9070c93039c07481ea893f29dc00d849f06e206bc22a864894ef127c0d789f7869a1ed622687b48fab1d4c04d86f2893f06bc22a844d093e006a392ca9f03c919265788264832b065411e8906893f0c7c22e41af803606bc2a68649020e0efc13f849f0faa0cfc0034649835e153432442218442087c392494980ea010a3f4c7570ba21daa223c9490ebd09a61a9831f05960dac1c541af835e006c3f4826906e20c7c53b41e3953e078a0d7c47b055209243f4801b04d20f9c22389f682fb06bc0be49f78fd2006c1348371063e27dc53bc90704ca080454f81e693ef1fa400d831f130609a41a6836b07160aa41f3847b04920a044bbcab50f9522fe2ca898890fb207448347e9803609a41a6831f0a961a4644e82c48c9309a41a6801b093e002c14d846c893f006c18f82c488db011c1e642c98b222192134c01b063e0b2a121c75d016f07443a3404781ba03fc066401b803602dc023844d069a20ca00dc0b70a9a011c2268adf0036090c0838187000e01fa121c0b70a9a011c226801b021a01fe56c846d0275011e121801b016e011c3f48269003602dc02387e904860d3403f80070a9a19642bc8977093e0b12121c0b70a9a06bc4bb827e808f15341218ad504fe0b2402383c3030e0cfc4fb849f807a29da164c2430a9a1a4400383cb059214bc236c03d14f509fe0d7816d14ed09f64568a0c816f192405b85470ac609f42b440b7816e09fc16082bf093e19242368455003609a40228907153e22fa2bbc7190f621e442bb870084ff127c32480b708aa11ec13f8491090e125443e890707f2092410081e5042e23a63e385750cd2199c455865711d22b5e3df874b0f6e251438e48e98aae0f643c1487d88da09a4026890315f112761c9838b075e21f213fc907003602dc324849f08da09a457d827f034206ac22a849d03fa23a40f28031153e0af4022808104f509fe24f846d04d201340d78649016e115456b81e510f209fa57dc4850f852be61e282f915e309ec48349eb8eb227ac3854ae592861d8a56cc313053604ea539ca45078928be22685308f6b152c2984649893e09922f0c08500e915de16a8966893f152c05b844d0036127c248853106b20d6c007449f816e11342a5801b0a620d641ad864888db012c4818ad48407013413140b78bc20d3405b85470ad2158c13e8979078615dc13240b78bc21fa400d820308da1ed413480b7093d111e1fc8280816f1fa41a68ad904d2013421083ab12120fe40d081ab15de0924154847b15ca12641728209071e14f454180b704fa265c0b18a7302461f1c2ba86690cce18bc32b84470eae28bc3d64ae5875620044834ad987f20aa4124847b050120064f783751506021c400838e94a7294c3914acd869a2b341e24a5f896e297a566c2f906e926a616a88388f6b11b410185e10fd2006c134804d035e068443c85250b2a1ed41b789a88f6b1fa413481ab035e0924154847b0f6a0d341ba82f90da614ac23c8299005627ee0438906828b05143e2496d8eae) (ReplayFast.packedGroup 6 0x3431387c7099219a423d80b8828b111c0a285470b51091e54f82010686272a0a2c03305360a740b78447092e12441ac800d0016006c1238145059600ec01e8ad30272114e59d8906828b006c019800b001a0d6414d8447053a05bc123848b092e1244154847b028a0ec41d5853302c2152c20a84170afa13e40034145888e006c019800b001a0d6414d829d02de091c245849709220fe4154847b163a1a1c03986c515ae19a40a2862f13de2b22123c48b092e124415485950d962b74165803b0d9e2cd443e8537072a2ba401e813900760fe423d8ad7048e114c59d851b00ee085c1d7858500fe0d9c18981ed0f2116163ad83130ead091e01d83f9048e161414683af10d91b2e43e853706de1a0c4834633898e1b3a2d4c58f0ac505be2a6816e8b0b2d24565865b0cd215c45638367159218cc2d48803166d0d9e2c2878083db0d9c3008805107e15d41bf81ed16591ade4e78b168d6327dc44146878d961d8a2fdcb010ae117c63b588470e8116163c3877914be1dfa2bbc331067e14920b7c35912c605bc59480068ad329c441d450d8a1a2b542b886670cae2bd43e2450d8f5e1f0418987cc89932b542b8448d89f2163457e4185891a0612235c7b1140e15da224c3d90f010c4e36385a51105078e3c787110ece1e4452b873c838b1dfc38787650f02295c39d405b951e2ca42864033920e111c02d8547003a2bfc2b185330ad208f41898033069a126c4ba407396122b8a02dc01d051e111c00d803300e6241c4bc82c500760c7c01e848b091e0d34154847b038a0dbc299853703d21a0c34381e302462af42a68aef0f8e016c1fc8aeb164a1124586405b878a035c06682910092016a0e2c34d06ea27bc24d854d15de11ac28483f9038a08043e38b2508921f120e2c54d018207143e2446b869a0dd424d854d15de27bc3e383cb04021f1455f8469964a112633486670c5e195c57a8a1515d90f2e3e28abf038b2bbc5928ab312d901ce2238033003a0a3c03981c5120d0a2633488ab13d507f602686b0838b2ad424b834d055211ec0e28595040214f41ca836f07620eac0f381e90d06085c091811f0a6215345458af7111e19a432d81fd0892220c31985fb0aed07f65638b26838b0c7c01d897905522b4c0e2836f0a6e079a0e2c997069a0dd4043849b03fa1424209840f038a029c1c741fd8a9a265c23d8161951602060a28303162a1b1426f8ac080e7111c019834d003a0a3c00d82a908f625e4162803b007a0c7c0b08247010207f41d586c10a9a01ca0fec49904120d3423d837509361534360846b0a12104c2078b21038a06e41c780b5816a0a22040c34d08f6165c0fe83ab00e62afc040407387860f2c4b186b70d9e10840048b1f00e507f624c834d08f60dd429e849b041a11ac4b0890f010105864bc82c500760c7c24c82a9040a078c234836f0a660ec40fe8161052221b441783c488d30d3423d837513de126c2a684c90d81078e569859703ce0dbc29e414595ae19a4337862f115616ac4f5897f0d8e01fa096cb250cd218bc52984430be103062a68af2810315343e3814514ba2c0a019c01d006501fe3a0825715c5007622680810a8e23e40408547088e12542438491089a0a3c23d801d146e01fc51e80c081731ecc45587bb111a2ae43c94081888e1254243849108aa11341478081058204b41b8890708f602e410081e281730f3c1a680b90b0a14c41e088dd059a2b9456a80b70e161d643a787370286094c23445858f8a2b9456a83030cce195c587446b92c211ac1e2412d825a241a22ecad70f990a1e1a6849b0da6240c02582f8825b0204160844708aa04b40cec2010e4904b6040834d088e121c2488455089a0a3c0ce8287025a0d34243837513de023422e84c98a1211ae209840f150607141c7445d8922121c24a847b01810b8e0e88744850f1534594816f11950676223828f089a12442438081092a11ec4f980b912060cdc46e80c0825b0dbc29b81e881832b9456a83030cd222ac05b89ea81730d342a686950d5a2732040c447090e124422a844d051e006c22e801d00fe241c143852d007a00ec56c801d092a121c2488455088211ec171820103ca07a410b80c10a660204048806b078a0fe423587c68103020405c829100b606740cf812d0089030610b87c701821324284ca73071903063e38217002e0304048806b078a13261fc846b91d21d7412b874685c700ec23d8ad3167607ac0f2808100d607c41e287c707f22b5c36286690cde22ac2d589eb0e8e25fc381895d129e25143864287807a00ec56c801d08aa11ac4838ad9092a005c2488455089a080417181e909360d4c1ad8091018214cc05c829100b606740cf812115b50306100884f050e27c407e80c088d700ec569890705c72cec0f5835b09350a3e223801b0a960b8c147848712f20b14019831f069a126c298837508d62d1a171c54b088e161426485630aca0c7c17187e5031e113422e428f8036111c147850914f923c651588f094fb0d342a58979058a2c1c01d831f14fa105c20a849b0d9e2be41ba807309fe2d1e299857c93ef1694221492583a21d02318c1d10c8d14264fb828f851e00ca1e4c3970c610a3e223854b0036113422a84910a6224942c5857f0afa105c20a828f07921422492c2a90036111c248854b089a115422e853106a6)) (q (ReplayFast.packedGroup 6 0x124c4c4848d02e111463bf8b3d04e111363ac81d10e850be643b85df01fe0be2224c87705f2177a1f6c2a9143d0f9e1ec85570797196c1e0c60512210c463ba874b0f2e0c4438243bd8eb222043a943b58096013427b82630b010dae57c8007112d0d9e2a5835308220b7408d851709f202d4208854b0207040c07f80b907990c4e578888b159e112425b8a0310061d92188c115015d0c061808415011d0af601d803d05790c062758a2281af00e406b42dd8a9610442bd42bd8a960af401f41ed86b207b2165c79716861d9c2e88752857b0bf453c42bb9122283215bca87152d0a7606f80e103cd0a6e37986f50ba21c12147c525062212b211bc63f045b17740f741778a8e0f9c43a8a0b0ac622e439480db0da6177a0b6c4d3046e15aa02ac4c509de05b2028c05500a210aa077c2d5079e2a5c0bb822d0cd2199c33688411156195c312883b0706155c21384e701de034a116c2d50c7615d4108860f06f908463168657110a06761118210825704ac2d2822c80e70ad41d1819d07b227d425e895111ea100c20282250422166c0398572844712f4111855485031534006843b05b909c63ac85d10ed909a60fd8958833b12ec0ce82478b4a2872029c05100a609da027c003009d0846112893283ff12f451041ed887619e20a0c403080a1f5c2cf83df0456155a011c14109ce1192010c0230042119a0dac1b504e1067615b84bb088506563168657142d06163ac84df0eb5060e04385de82eb1d743ee874682c30d343e840d7869a023406b401d88a2007208dc41514d1035e54b8378819b07fc55040b993e60e4a05ac007106a2702040c30109da2a3a039c4e7008100ce01e8a4e803711ec15480b5063e035c00e801b090e122c24781ed13060b141b5837107ce2374006803300e6241c100868280e7152c2a680c1120e165c42783ca806702d418f801d0036121c0f6834d0d21006e00d80d70066152c28b87c2806702d403983e700660a641f6854706b2035c14d83cd148a002c066880d0f9e0f3c15487cb12ee02e2039c0d7016a0aa423d80730a9a00cc14c808104d20a02040c2bf08aa0c7c24f873280e7007406b80b500e600cc04081850f85020618f898306b20a6c1e680dd148a002c066880d055225dc588407395f6007202dc0730f5d007604080b5063e0b2c06b801b088e05842a385b9016a0584040801d01ae0d6422383ed0536151c1e6831f033a03f424a800b019a012408d800d00961f9422a844d00b605d40ca4161803a0a6c1ac808101ae02d418f81610a9628ba0b0c447092a02d418f8081033a007400584550306153453b8161120e2a7c59d416188f60f3c0b04183816a0c7c06b8081003a0d6414d8a2e82c32b9456b8b0f15aa196c32a88ab100a1dc446d89ea825b1fc448240c98e221e3c458873c817b1c3c0a1873a81030d34040854b0259020622380b507ce035c18f82a908f60204064898311ba02f42a686c0817b111c06b80b5063e03244c188dd01020f9c1f4834d055211ec019800b05360a741e680cd0096016c3604081888e02d41f3837106d6035c18f82a908f6124424b8ab51306003446e80bd0a9a03d406089070d06081c04040f591da241a05ec44701ae02d418f84911306237455a800b092e005c4bc83e7152e0dc41f4836b069a0aa423d83cd03062914066804b009203d443c850f017a22fc0b04183888e02d418f8ab5152e0dc40c187e283db121c165419d89220b2a0b7c1d10ec5051638d87b30e8e050c55d412d913a0a3a07ec59110b9035e05a83c1077a227401940c9857e00ca05cc7850ebe1d241b082570cc6180205ac01b006600341ac829b05320a74223816f025a02d41e183c50a96032406b80b90a960aa423d8ae70096012407e850b101a16a42478abf042102e614c829b0016115424389070a0a1adc02480fd101a2afc05c40d781920a6c1ac83c30a960034005829d05320aa423d82bf11ba1a1c24c80d700960124285862681af0f1417c89cf159a14dc39540c985360d641e1854b001a0f1400582990552124424b80d715ce0b2c06480fd007a203409c814515a6114a0a2c47b0922125c2458ae5120e08040f48b3b00ee085c5a48ad70b0a01fc1b383130f2210040f640d78916125c248829b06b20f0c2a5800d078a002c06b8299055211ec46e82bb028a0304040890702c70ec44f74145892e12442ca8929048e25841ba8537098e0a34148818b007d04b62a38530816b0514019829b053a05bc22383590016006c05a8415082e001c0968b350d9e00ec20b84150a9611ec1658b1d076214cc29b80310afa140c31981ad034612643e283b502c504b61ac87b4816b05141fc803305360a740b78447001a002c00d80b5033a0aa423d82cb0e0600f401d847b02720af45698b3b02590af63e387c515de04b41008468833b11ec22a8487092a0af4483819d0f8e2b5c5928669115627ac3f888e9043e1dc205ac4c9009201341fc829906b2003400582a908f60afc21083ab12120e3c365848f0e4a165c05a82170a191c964d080a6816b012410481b9016a029a365c3ab009211ec24c8801025b2bbc096899089930fe426486cb01711c0e24782118a1a1d741088ad08d97103c20980068d0f123c36045a98c4e126228dc3ab1291132619f850a876b048c1da434387b21cea05cc29d0532) (q (ReplayFast.packedGroup 6 0x127c2ca8033151214d406e8395079e01cc2e8865b0c0a1fac0f340738cfe1b7c359847d00e61f7c334862f11fa1fda06ec503075e127c29a8595079e1e1c37086b50efa1e243b284c70dee087c2e88a5904a22ce406e811508fa196c330832d080a139c0aa862f0b56010413a85d5036e05ec0bc844489b7139426d84e50a1e250a281c49f0b2a140a2d2c207120d140e1e784e509b60f3c28144e589ca1d42292c1cb0ea21d8437988e1105226fa24fc3cf04220f2429d81f10a4a14e41d7849f0a671d643db87b90eda12c437f8271136e256a24fc3cf0a76149429c8395075e0d4c29987510ec61d843ab89e513ea1d6c25a854d0b0a1d3c39b875700661c2c1078a130d5a137409c851f0636127a2c2c205120d14ce29988948acf1f343bb83e70f5d14ce4a0892507ce0322292c4c90a0612963a984a50ea1143e4a0819d0fe214142878a590ba2100433086f90a2f16ac288c1f512b5143e53387668a0b299c39e450389ca11ac26444e58f0e1e243bc87650802296226dc4a50ea513263ac87b70f722b0452c876c894b1d8c3b0849d94ce1d5a235c1d108c50f9e10f83e688c71d3439e8a650e810f2651583ea86470c8c1e443eb842214ea1e4c31b0a510f0e24087148423241c223821107021d741c080b681fb151c07e8591040208d4416899b0fc90e062a3858f15621f9454d432793b6159a181c353078e0f0c4f9849c81df2bbc3e280ef0f510a8e21e835314920e4c151833d163d0c0619184da85a715fc2bd820312a505d65728ad50f761c6c3a38ae102e90ace217854d11e50846009824281df27d43c140c983a21ce2011c7a90f26299c3c14013889a111c064834715ca2bdc064854d088e0d1c24b80170922004c12280ef00462b0c483825712d9008e24b849108f608443a9870b05aa100439b80230d89084600b890704ae24ac11183a10421095e0458207076226b2077c4470922245422380c90a9a004c12280ee848f22bc0f7424587560d9a077c4470b2a004c24b80ef0ea60e7420082d50e1624a439b86f3046f29b4472887a81df111c2ca80c90026125c2488907040224a449582d501de1c2437683a1080228b442840ef85aa09141d080ef04ae050c536809b03ee08da077c34d0a9a11ec33b86d70d561004077887706020f0c41780ff05fa1c9c146421185aa074419386770dae1aac2008021165a0844307424585aa091c378422d89222492112c64f013607dc116861684470744378419d8ed62b0c52c402185aa2112009c447033a091400987530ea2222c532401396920084009865b108229bc54e4013892e2d2423d82d30c1e004a010cb49056618da009c667002629bc5a14013844a088c2a984bb00420054009868507921a02169cb490565091e4288023915a29b2010c25b00421c24428871080430084011824705aa0b4c37185b0856720240e8873b0686226a122c447092203242a6849706060d9c29b890701bb0d4c2a686ad056627cc1e683c301ba00cc12289ca86cf0d4c252838c8607111c24880c9092e241c1a9854d04021ab415989f3079a0f0c06e8033098a04e4140802b00d607a2159c3530a9a1ab45218393093a07b452483c7004e0bf41fb80e903cd091e0108a6d08c61b5c27285b0833b245c2234195822a02ca0b1cb1509be0c0a064c44d15ee0d9c572847b088e124424b8367048e14141a683eb01921d6c34986c30dce1e441ce84010c7603bc48381630f2210041ce82d50e321b9c36186930e0211ac2d682b30c561954093819d044a209c2cd8669108222ac1c1802301320102064c47b088e124424b8367048e14141f584b709be1324064830314c219a41c08766819311ec2238491092e0d9c123850507d6137c4838201032a18dc41d80c8899315a43a943eb91ba0b3426484b709be223441c86370552195c4ee83cf0aa5091e223849108f60fac3d287b10efe091c3db43eb888e12441b3849708f6140c5748ad7088e12441b38ae9098e11ec1898655100a143412383eb07cd14363d38b091419140e57b844709220d9c24b847b0a0614163d7807f80fe1d5a281c47b088e124424b83670a061324123c2b5096e091c36345038f021df43878789120e08040ca8637128a1cea276c65b0aa9131e3c387650ea21e043be878906d612dc530405b80b6132415a84c689930b8c3ad44c7896e1b1c41c862b09be18d435d44938016029a1f4c49315ca0fa4586883b0c6e18b458584ab056a2452255cb130ea112961c589f31491124e57283e90c7220ea1f4c18509be0b8a1b5c78109be1e221b3c447092e124423d85890a9615fc1b3811b0af6137427c85110036124c1a682f9079e0f941f4836b04c203fc1e682f5094a131c3a9879709560322252c7590f4a1ec43db876d096e12943208a02898f2bdc1c0865b15e112ae31b85b705c612944924493888e16242a5857b06ce125c248847b169213742558b43092512ae2268b4909561d6c3a887610eae222c4f244ab8d1607443a5874110e20ad44d4449389ba1de43c680c9056a22d2037c54b0af601bc2bf409d813a119a037c06f12a5123601d830688d310c429842038096080a232c18f01b600fa22ac19303d501be2a5833d00dd114e21788f2845f1b6c11744498c620092180c659089102062178080857b152c21784eb09820af418084ab1632) (ReplayFast.packedGroup 6 0xf6415184eb0afa098c0d081a7051e12d44fa42a393ca0b8a14fc4910513149c02e8520850f097c52042818a96105420b8267004909d642686be84e31c1c44f874c84cf097c130c58909f215f20bdc26b02f504061a6810084b711f441d42238876088a12cc4fb05ba10d42a489c3104a15ec20d882108f21a3c0d384b315be0c5c14f4251925e0962069c92f01a5040608083728103020415e4021873a0082125c3530a1108be33d822e84830dc414342238a5e1b5208dc54d10d1015601c8054821b152c08d4047808e043210ec39d1529086e2a484fc82db164c0b641b7867624320c9c37113d105d621688d882c7064c2d7412f88022462040c4c10101037659987428047008c1214043875e14fa019c5290666023a011c023004f0e044834023806628ac0198043004e14d401185970a960d9a011caf70046010c01980270a6a0acc2c48353071a02544838205040e07c409780dd006504be44a812f0e9e1d8c3ad87370e16094c0a18247141904be4a180c907b206dc037c5d1136e2572013c907008604bc013821d006608140ba80dc804f152c2bd806f0afe13f427f8026825f010c01182110066241c102812f02c6086c3db822188ba120438e421b8422008c483803313c2010c09781630242081c06e8943112a06161ec821a82c7152c2bd857f023613e40134033842214ec0b185950f6600cc01180430422058c0c2821d80860acc0114185920e14ec2ca853f075e00c40c2817582ea06be240871a830b054409a816902ca06e40a9416395ee084401180430a7e0ebc018853b120e00cc2cb812f02c604863a7875b0ec61d6409087370e16094c24082891419058e1088023008614fc1d780310a76241c0198597025e06141ec81af0eda1ee425886ff0a6609c410f811503f6198438b85ab02c506be1088023008614fc1d780310a76241c0198597025e06141ec81af043700c409082e30fe2137c5068b390cd21ce438688ab0377120445841b78dea1c0426f8b38835f084401180430a7e0ebc018853b120e00cc2cb812f030a0f643bb87070ba2067633085ab149a1d320c2c7510efe1d9437b87890f020dac10f825111b6045415d866f03f616ac387816384ea04d44904033920e010c108853f075e14ec1a9858b0065010e021824282a304c44f34043842206140214121826a08144f3816902ca06ec0a9404395ee1134021875d016e010e48380431692008c108812f02421d4c3b1840102c61ff41de41218422008c0218b4902420672097c54d085e130422b845915b204dc0988a7a82430484217812e82430f640a885d10cb6048430284c1140a26ea0cecb490ef21e2412580208087084448380430eba05ce3e985891465010e48380b704221624306804282a30f643b387390eee214c428412f87b204842e880c88243195440281d102c61d3207cc65501d72014362409392d224f441340338a96036401983c68087152c2c4857f0046084429d87d3072a1fb427b84f9068e098c07c80ff0d16024c2a585890afe08443f684f709f20d1c04f815101d614bc1ad8359008604c43f98173024103ae07f819c81270904110820f033a14bc1ad83590126010c09787f308b2116c07584b505520f3c47a855a833b0f1c1e6831508d20c1a0c7c813120d06163fd8906820729343a140238046040c3ae4033879a00cc18a8a89138e0fda081c023016d02463b2824b0a221cea011c0230a9608442c487ed0afe046c27c853b0122080413081ae81232bdc011854b0b1215fc3f682110a7607c412484dd068e241c1028207089a024418940b581921d3a048c65b0cc222ac2d5806b0e6e1c2c458847f0ead01ae0e8873912b61bc2013c54b06a6040c05a4023804e008c3e28a2b0eba1cc40f88207031e2252011c0270046165c1f54023804e1ecc483806b00462bda035c02701de153418183530a9a009c01983010a620a8c18a83f7153e271a011c0270eba008c4a1402780d6024401380dd83e22d142d28532804f2bdc06e809100d6009c48381f1040a081c44a818f0ec61d5c3a787370e16284c0c2854d0605063e4a1817987b203242e886610b56257411140dd812201ac06e8af7120e081c26d83d911290246048890681bb2d14264409180d6084404887b70efe1e945a282710cb6181429f8395113502460358027042202441a9853f072a0ebc181854d15d203641e289f3072627fc09184c701ba1eb458187bf08fa283441587f681bb0c4c32a88050a1a131c1ec80dd07ce27943ad40dd93ca1dba06cc05b03ce07a456984648173063c01f409195ee024459f888a812301ac2728ae5012212743a94091833a0744282406b920e08443fd405b80d603640484027893e16540138211079e132448383cf00b614fc0f882070a65016e3b683cf075e14cc37f81f50e85009e48385030422009c29f849f0b2a0f3c102889506a60e2c16683670a9a2ba402d87ad08fa2b5a02dc05b15e2216432a88050a19009e2818033093e165454483cf072a14d41d780dd0ea21d843ab89e513ea1d6c25a80270a4a1c8a013c2810a9a0d4c35681e70a62009c05c82a281bb241c24f859501ba159c24f85950a060ebc1e787f102f21eb43f4876b0e821bf428b866082f305e44a0417b822a1fc42f386230cd2256413b82670856096c473821b043a06641a285b082f3))))) (q (q (q (ReplayFast.packedGroup 6 0x152c275857d021a001400e81a703420a3c262804f01ae241a027c979089e12ca00cc019082a0014086854b05a5006600c834d0a96112420b857f01fe0f3411882a50a6100762a587ed0afa105c1314019800a152c121817709f209843f682dd03420fe4144849115ee00641d8884f02020f3c52588e10cb6210453f8a9c80330014121854b09f20b7413081a105121fb41fc834d0a6205dc24b849115ee11ec451801d0032013c1e78af10cb6198442085ab153a29fc37f876d02061d62027c34d06e60de424d8537054a01141838ad300ad0066451817715ee09241a6895700320e541e783e5011e05f425a88e10cb6197c330862f108222ac31285ab01be1bbc10c8ac906920b9c384871110f61bb200cc34d06f2126c00c82a509190076227801a800b162c002801d0057152c20a8500803b152c2c580050db20abc22440058b16001420a83c8800b0014072802b055e28a42c5854b0006097c143857d0346063c4fd801c800b0abc2c5834d0a96001420a80e0800b289401582af1452162c2a5800500fe013c02284330932038a027ca250b16152c51482af0056001412f857f08220b7c2be81a300fe013c071c8130e61001600280e281cb162c11c40e3800e269c32340e18af60ce4523401d869a038400e84d7003503861bc837701c6235a03fc2090b16097c03f81b90afe0a44070886c809f0d3424c82a7003a0efc1bc837301ca14dc08b402b855e28a42c5834d0a9604341338073000a013c00380030c3200ac28d86650a62099c149823705650a4e24582928567000c0038005087e28c430d84be846f0e841338003000e001421a83470c2a0fe416a82370ca10abe2c5854b082e267a14ec7530ea21cdc1cd86f281fb03f43b2429389e21f6208cc29d02310a2e18e800484eb231c2b841af84ea06ba0d4c1a3033e11ca0d2c1a5035211ca13ac787072e1e5a110c17910420b0c23941bd8ef21d94424873a835f2b143cb87750e960f8c1be4029805200ac23a418585b20bfa0bcc475035a11c20b8c339066a11c20a2c473067a11d2085c2fb064903f63b3873907361bd205ec8590179037e3c687a50e822cbc38a40bd87861e92048c91b0ae901fe104828a805f037c1494023815a00bc2088022805f042c01183f9005e02f4338807301fa241c3fd88ed08f60e5457b8ae901220f6403f81450f622c8c42688fa828b01fc15789e5160903f601780bd01df28c448340bd821600bc05e80ef01fa241a05ec10b015a008c1fc802f017a082432583af04e9042e017854d015a008c209840f06a6042c121859500e6219448382010d5a11242a681710d0613bc0de8045010a1314436828f034e0a42090cb250f8d042e2a68453015902f60d7814481231dfc05e878080e708242ca84970a7500be01183f9048602b4483838100e6024424882b3051a00bc3b687b90e2e1bfc3ac87350f6d00be44a802f09220484110894309220612048c0170122042c151817882170ebc10386c50cda189433386570cd2181457b889507b20e8c3f48427056a042c557836282f322543628af70cda1894333865705c61d3c39c86f50e1a07dc0bc42e395ee0af61ec88b3053501ce1218907070202b40118413081e0fe41a98497100e0a7c1028395006204d404886c500e6199c32b831315ed02463b185670f1101ce362866f0b5601cc37b878701221d42039c031026a1b1433386570cd218bc2a686ad02ca048c17184510d8a19b431286670cae0af41ec874f0ed6155c10b807285c71edc17187ac853f125c14f41c5838a1df217ec5290a3e068c0e142e388fa1fda15ec3d9143a109421384b5068204545518618855f1d0443889f485470e8c1d486f6853f0834021428d840e010a140c3af04fb213c4834275806208cc48342718eca1bdc0fa873a846712541028134835f06bc3d94231879a29541e340ef81de1eca115c27d111902f605e88868227094c12e88470fae05042cf8661022608ac2f541fd8c0a0d840ea81d3055d07662c4809e83af00e409b87f2837f12541028320819b1244066417391821572088c3db0222109a0b8c43b11fd04d609a815102cb05a40b2819f02a5046e2a5858715621f9407dc327112502b60568446819b10bc4b540ad82e61134483824303ae03f40568a31094902b607e8af7015a008c0eb8421067e0cc42ca820101f612442a086450a3e06fc26680cd076503ee0ec81d704e102b60ec859503ae03f4100802307f2041c08280fb051a0a4410b8233153e08c451880ad0f321e5c5a1873d04ea155a056caf70382008c0fe83f9015a11ec28c851d07d20bf408d84ad087a05c2056c5950a820e54056427187b211aa056c0ad002e0f6405d855700ee21fa056c3d90aae196c32a865f0c0a2104402862506ca0dfc1388427015a212a0ecc1d70f12008c1fc84ab0aea19a4420886a83af090c0118417082a152c14082670c6105ce226885b02e61c8c3ae87370ea61d443a780230702222c0eb876304a600820ebc3f90a96105420b8589004a098427c81a1053e0e643ab41738d1605cc05b401f872e0f642e8865b0cbe18144208625102a28fc1b2801f0fea07640eb89d5084e166408a85bd002108b608a894682e7008c0b9802707f225040e887390e9a0d0c52c4173804e008c20b84150a96241c151822d02e50a8e2c48af71692) (ReplayFast.packedGroup 6 0x137426681610fe612d410381f10c92116c0df87fb008e002c025807700b6016403883f9078a22ea038c5710cd2199c2e388410cae03f450e873b015e1de202cc74b15022b144188310809707ac10b88950356199c33786570b562874025405392960e42023c36f15ca07ac0d58217008d003e166800f085a122c0018131037e0c7400687fb0722252c19782c709e60632007c0030262135426584b50916054410381f1085a1fcc32487fb0b1214d4289800f09720234484400f8c9210b40df800f011a2b941ba81eb12e6085c36280478cce19bc32b85ab0aaa012a007c42d08b6002c500804703a21ce43a58a850de1002e15487cd0f120f6400740038006016416d800300b20a642448081085a122c22b8513015a04f425a858f0b120b3405284410ff6076c230800b130207c4103807f00a61d2c038879680a722541ec8a1d018e014c32d4059885a122c070823100b1002e040848b000602941d9800b085a1fec2448457099e144c04480ad029e01240558074814b0204001842d0916075c0ba82bf069e00fc22b8699011a14d41bc816303cd0206001842d09161fec44c85390a7618343398059072a0b3414c82a105b2218422b81e1099e02041bc80d710e60f3c036818d09ba13c457288a10ae219a433688410c4a0df4050c6f911661d9a040c0030916226429c8673146501fe552874d0f321c1c482822480e31c1438e8b030449014e42081d10de6193c3a94003885a122c0df80530006016419782c700da053c0a2406d8352219a02cc42d00b1000e245842d037e000c02cc9a301c1012e382871d0eea09a43b040038b1e122c216802900061a54298835b00a61624038806d037e1fec166804b00b201d6103811900fd01660b588a1085a280444a80590f9a1ddc3a6879901fe1c1a02cc1af10a61b12025c05300960b1a023c7530ea2247c3b0403b8c06109a001c0030092012c029842d091606fc51d400380a610b42458029037e075c3fd8047000600ec2678457155a1fbc02681c2800711cc0a284f50005011e07084f3008d00ee245842d0052021401d852d0b12163c02981bf08de0164103814f015201340d2807501960c142a784c10959016604285890b1e10b40df848b03ae1fec4b781e701b62a2421682c7036e01340b883c50386153c26087ee80a7122c216802910aa0d5c2988059014205e400181ad0352020425a84cb099e1304266808502c20a242c480530a6a0e1c0f380db00e9014e2458085035a04f414687fb130207c405280950712153c257814d079e031c06c8053027707443a7405384a607bc2ec85db0cae179c029813b0ea228743b0413b82121b3438282a3102205ea084c21f0ab103663e687770a2a1c1c4828a62818f1ce43a6874b0de201bc39b40a586ae01d41c680cb083d028621681bf0092053a02cc48b085a00a41ab87fb08e611d427884f50142029406384cf04ca0162063c0c70bc10166216848b08ae215414681bf03ae1fec43982fd0b1e016410c898080b302941d58535070a04ec01d805901b20422118c09f0a26263a111c1d50fc1086621684d510aa04c40f080290432000c27a81a9010108661ab80a512ca0e32108c497100d07b62a985570616034454c41c787fe1cfa0dcc8470e95029e1a5838f07160414053418383062a0a0d5c8e7163615ca0c7c3ab031e01a20d1c3cf13b9063e0c7819587560d2c4c585fc831f0eac1a580a70307012c08282e511b9029e54180a706ea002c1f782c480d30d2c1bb895700d2002c2fe89b9071d05f604d839f137900761d88351003905de3be83d10f3505ae49187a107a21e1a0a6c3c50a5a14ac43780cb0d1e0534014416182e20c1a0a9c41d000a10820a5c14b0372059a08dc1b3049a25ea08bc08d040e0ec454980c2821b040c02681a310e6147a081c33310e614a2080c2350b22159207fc37b0f4622841e988ce81cb05ac25340e38f120ad43d7401f826e1162007c895140223da002c005088e008c2a5801f001e15ec2788242801f003c22340e1885a121423840df823a054a057c0af0ded02b62168a6a808f121c2168178803f007c20b84150891007e002854b003e011c011858b0db1011e2088005015a007c2a580470f85007e20a80050a96090c27c801f004609842c4848b03420a2200fc0050822090c1fc890702361e140ed87950ee61f2400f875e8177058c54840af822a07d405740838de2065439c408190e6148a03fc01701750016002844680af0d1449d40478b1a1b62015c7bd0f5612dc3e440078d3e1cda002c007000a090c2c4848b09e21f4c015854b0af615f420b82630356011c110404f8b1224c2023c477086e06da022c4f10fd900661a68018803b020c1bb401b87620d344f7808b040e0adc1d8820702c2006c29f401989360dd2003c007001f16241214007920e015c023801d00320d342a586ad040a226429e84d90422105420b81c7008a15f427f8003000e003a023c90700ae0064023804e80af152c2088244809f152c2bf857d0b06105c27f8448808f0014101834d0a9600640e38329003a0064002834d0a96126429c80450af6011c27f8b0704c6294417c853101fe0db41114045869a152c3568005082e15e413181a700ae01144bc804f095901160f681830089015e54b83bf06da12b40c88454803b00641a384170102)) (q (ReplayFast.packedGroup 6 0xa62008ae4801b26041d58a1b09160e54329804f00161fec014800d008e1ddc3a688cf0e0d00360068704808f122c3fd800b13020e5450d8047084e1b143338657016a174408a86f2808f122c3fd80eb0c3d00a63cc87670e7a02844118846801b1dd4006874a8017000410286530916201c00583ab1681002e2458001100e002c1d882050ca62d02005c00103b20814329800309161fec00587390e7a1d343a5840106860f4c39f834d0e6e296c0638058801b1f345628a08801700042458807072a07643fd813b02de01fc0e8875308022822000c3cf09161fec02e80e10002001402785890fa613c40f8820712960e540058395000a15b41e9873f0df61da4389878b005a045404d80b10b8620fc0e889270fda0fe444f400b8e0a1c743ba874b0f421e5c08a817d005a026c4c34001879e0174070800309161fec000898103e2081c00587050e3a1dd43a587cd022a003433989090696277403b8087011a217c21c831d12f2215432683a9005a025c05987a10b862014507400d8f9a04541298ac50f2e198c1cf809b104e178c2e1866904ee02c42ed815703dd002e1e7805d00020f7c1ee83d30016260410381f109161fec023834d06ea0dcc00680870182031c014852b0481030621b80f2801b0d344c0820703e20384001848b0ff6003421c831d127204f429889150a5a0dcc15489d1058a00f418c81c30a461374274805b01f61c7c43180c081f706ac33486670cde176c32b85ab00a625fc03a8882808f1e8c39f878b0df61da41cf80fc80170f3c02e800107a6122c3fd80e1000619cc484834b13ba021c04682a910be10e418e89d112f20b1442a803d06320a2c0e1852309ba13a404b879b0e26011c24184430c5e1e8c005880a812f104c125400189161fec1e7805d01c2000c1ca83b1075603ec57280b507560ec423086a700021cf438486f108021cd439b400187ba0f7c1d583b1072a094c07e878d0dc61ae434287110816120c07f8423080600042f3865b036a25ec0d98140800300b408a85c70bee02c40e982f10c120b5c04b8295000103fe39a875281fb094c42484010cd219b433788410c4a16ac408892f113e1bb435181d3036a0b3c11140fb8e0a1c743ba874b0f9a2b143cb8a81022a07d4016809b0cc622f2036c7a30e7e1bec3b4800b03ea01b2079c29913490386001848b0ff6194c2c78a9b0a5a01c411d81df0abe08f417e831906f101c62c78a9b0a5a15ac26988b909a202341bc89c9001a0b12036c3950f461e2c37d87690e261a6c0168663022a22f202ec3cf0006122c3fd80db00e2014414683810ca6207c2c7817703e20e5454d852b10aa01742b5821704760bf41a0806d07a21e8c37d87690eaa1c4c4ac848305e501b63b2873b0dee1e243a889af0ef5017625a805d00da063426e889507a21e8c39f87550e26120c15a844310561f7206dc3cf000a16240b5854301f503260388051103e0e5432981f100060e04245828d0ff602d406486f10e0e1bdc37e86fb12a2283a064c11500ae1cec3c480af0ef5015e02b80ad8e7e07443aa4057822a016c02b83ff084e188c30f8605100a0d8415a85f080af1a8436886eb0e3e1d8c43180e3005a0d84303860b1012169c2fc85b50b561884304810f0236056c079805680a3122c038828d00061fec056816b019201443bb87890e0e0e9406bc0d701b317443b140d78f12196c30280e306c101460b5800309160a343fd80510dbe1acc33f86f50ed61ce438687650ed20e941ff80d712aa1dbc40188c509c6196c32a84e103fa201412e85ba81af0b340168483056a17d2028c16b09160a3402880cb8df60ffc52c86f280a3122c14686a702d6000c0378737022a01443bd83ff141e19b431282a3084d01461298115074a01445078847103215cc35e86890f361b9438980cb0856188431486570b56154c4cc82770976066408940cb8dca1a2435e83a5022a0ad41a288a70cbe17a44cc8141036609da028c6690cce19b433786050cae18942d5836907c2154c213842b00a209dc1868a1907fe100c202859b0d7a284438940c98e0a1dd43a587870f9a1e8408a83a5015f0ffc4688a0e815b122c3fd800300e20a341a98b41018e02b432d829b15e21ba434e86cd0e3a1dd43c387cd0ec21a941d2817a815b2bdc302805b015202b418987570cf61cdc3b186af0db61d3c38586f30d4e02ba063c435106502be1d286550cc220142d5881912f606d40d983d7022502b606486a703a2031a054c7650dee1e24138806f0ea101fe0e886f280e3000c24587fb00fe081c32980710f9a1e241ec808080e302945a4805b0802209c33486671082195c1be82cd12aa01c4189899c814b2d243cb878d16561de455582ca80ff000c24587fb0766207c4c081f100fe1e5c59586f90f321d9c044c06f0ea501fe02d807f059a2554038816f0802209c334884103a20a7203fc8951692016c03f83d9108a020607187770ec62adc41485d080e301d4038407f8e0a1c743a587870f2e1eb4007802d0c9e120c4b882ee80eb1ce44f6874a80e31cec3a087450e121d2c02c8483056a1ac202dc905025a2c6a02cc8710e95014e0e887d503dd012e36e87cc808f1e6c3d084b70f3d003e15a87ac80171cfc12987688007003c07084f10916000c0a8842d001a04c426a851300a614e41ca84cb0982) (ReplayFast.packedGroup 6 0xdb403840298b1e24a4000848b012e0eac476818e8003163c000809f120d000601485470a86163c29c8057075622841d883950a76151404b89070402245403680c10f321d9c39e81e3108e0004336862501410306572805b01821ce437881150a0e008433687430c4a000421340c183a21d3c3798a0f0ffa05f2036c8a100d9015e2c7853b0b4a163c0148539072a14ec0f885450a8e150c04b8907013e08040058051038a1e22028c915015a2b9402880570de1014615a805080af1ce41e8805680a307443a783d100a100a62c780291536241a05ec57d020e237a035c44902a613e43f6403388c61d0a014c9070b1e14e401984d307e21f9404b84c302c622e43fd809f0c1a00a401b806a80530e541e7800b0c92048c57280bd038a244c014406b8c9201ac08f835c8067163c2b1856501d2030401f818b006503062c7853b01d200f4191831b05060bf404f823e812f163c24884cb0182025c295853b0ac61594074818b050600fc18f831b08be057c17e40c18182025e04b89068183132c248858f0a56158c1918032815f040c0578458805f08d445c851d005e079a02ec4c300b902fe0a185a7028e056445881b109ba0a2420c83b4815f04340c481c2812f025c2658a310b1e12440eb8103021a070a042c085139902a61d88207011602fa03dc9110f5101962a4806480f30e9c4d88361056201ec03c89b4814b0f4c4c2891c8147064409c409b88e605142854047892e0ec4018804702cd025e2658a38811f106c20c8448811315c40cd85748103080c2be833f0afd01ae01c80e7139101962c582870436275c224405d8a8a0402029c257120d01464548a0e809708140064049832a0332023c0df02d1002e00580c880370eac10381170116006c05f80c30b22028a022c75300a6176c33488268023195c40489b30aa60d840bf80d5061e168c2df806503ba004201dc40107f61d34002873e80370d2c1d8811700360eb44f7831f07e9003e4c684ec8007003c00183f915ca0034102848b0ff6162427880450b0214ac101822100920634144808f007a070a001c00f0016122c3fd803b008e000c3bb81150096188432b80d880970ea421340038076011c00682070016000c24587fb000a162402580510f161e6c12c88fb0f3d014624587fb0006002c00682070076011c02587d3072a13c42c4891d096a147c1a084250c4217b41dc82f515e21524452404b8fa60e542c4865b0cbe18143128427014204544a5876b11361d92023c00f001a081c005800309161c1c37e86f9008e16243e9865b12960e54302889b0ded00ee007800d040e0814005848b0ff600ec38385890fa613c41ca80470cb6197c420862506fa1094166834108ee06340cf8526808f0034103848b0aa2002c3fd829a8077003c005848b0ff60e7c02387770e7200142c484f1013600ec3b489bd084a183c1a086570a3e12d448e4047873e002c08a84270c42195c2e887370077188c420867480531dac37e879b0e8204541d480ae801f003410285510ada014410381f10016122c3fd805b001e0d3401d86550cbe198401488050c4a16ac37986db0d5e1d3c33d87370e160ea408a897b036a10ac214857303320d14089403b8016000c24587fb018e2bc2014c56d00b619842d5806a801f003424587fb040e07c4005800f01961bd2007c3a9001e0ffc3b4806f0ea9003e07c85510aae01d4362866d0c4a074421381150e9d0036005800309161fec4c0804f0ca60e54006800f00762284014828d008e0ffc37d876901021d52023c0d70eed00ee24587fb0006002c027865300760a3404b804700961ddc3e687070ec6067408440478ca62bdc329803b012e122c3fd800b009e0034001828d008e2bc432d862f0c0a017437a876b0ede0ad448084b700ee2224225405d8006194c006848b0ff6002c01d809715e21954402865b0c0a013c007828d008e02243798757022a240403b805d0355025e1a980c680bb15bc02e85570cc216ac13981f50e6d0226329848b0ff6000c0058981009e003401d828d008e0e542e8865b0c0a020444d86fc8103000c329800d0916002c2e886610b56196c30287fb009e26041468047072a293444d8740808f02a43c3403b809e194c0078ac509161fec001800b001a020420080a480531f341ff87a0801f194c006848b13020e5400587fb0052003c3b287870ef20a3437b8115084e188432b85d10ea1003e24587fb0006002c4c0804f001a00a41ca800f0eee1e64146870701c600ea007c48b0ff6000c00589810ca60034014800f072a076c02386011012181440286210cb6206c21285530aae0c340bf82cb051a0af4359867f04a208ba023c48b0ff6000c00589810ca600a400780470ece29643a9404789161fec001800b1302194c014800f072a0a34023836080bb085c0f34047856a1dac37e822d0fd1003e1ca87750f2e0a34382800f0077045401d40298006194c006848b009e002c3fd80290eea1e1c3e6800f0ac2180440281b880530dec001800d0916013c00587fb0102122c3fd800b13020e54006837b0052196c32a865f0c0a21044028625037a0df41738a3e8053122c3fd8003001626041ca800d15e2255416680290fd229643f3876480531d5c3f38750801b122c4c083ab0ca6013c00587fb001a2b1401487990ece1cf420581f50111))) (q (q (ReplayFast.packedGroup 6 0x26cc11481d300f100a6022874f0e6e1bcc018875900261d4c13780290e15011600980ef0eb900a6119846c80431d7439b80210b12011c236402180421c2c39b890b0e46011c2ca874f03e6016c3b187590286004c00b802909021bcc022802d022a026c4f58049012a175c0f74047802612443ac80210e161cdc4a58753002e1bcc13787fb0e9d00862c28013092a1d6402388170ea61d742c485950ec6016c010404789b2004a013c43100fd00961e980548027009400987370eba076423640258026021c3ae8589004a0ec40234025802600143aa875d00021d841e98087004a1d3c38587590de600a40fd8115005a01543a9834b0756009c1fc84270c46171c05880b3012a01dc0ca8376804f0d1c2fe8af1012a009c32d405587f6233410e4047909e24b2012c759010e004c514858b0eae1c2c01480250ea60eac0554025800a1d5423f83fb0012050c39b401380261d4c3b184010e6e1d643ab867b0db611f416a839d0c76009442088ab07060b3c04e40258ec61d643ae80010ec21d5c23e80130ea615a427384dd080218ec1ce82d50e6e021c33d86db0d5e188c334881b10861b1412e80470fae1c2c2cf8a6d107a049a00cc65b03fe1004334897d012e0102009c7570eba021c3ac808d0e1611fc00987550ec60ffc3ac87370286021c1d5834b0eba1d8c00c8095071e0b342338147039219ac39188ed0d8900663ae8087075603d43ac873702861d8c3a7805b0d8a07cc1234013810e0eac3ab875d00021d8c3ac8737011a1c2c23f8143013e004c1fc840f08260094443875b0a9a19f400c8055152d027e1d5834b0a7e14e40f8859500b6026c23382cd11ba0e3c1fc8095048e1b1204dc63f028e177433581ef129a1b12048c3f90bf902361d58211120d021e39b80230eaa026c3b1808d0eae1d4437983d107fe0e9405687590cf61b6c357808704ba10240448b250b7600040fe87610cb6027c4834087874a0ffc1e886690cce19b40fe85ed03aa18942e783bb010e024406240ad8e9e27e4362408d8046026c3b187510eaa1d643ab808d0e9e1cdc1e88a0f078219a2055c81d1259026e3ae87510eae026c1ca83a70de6162413e409b80461d543a880010ec20f542c482b50eb220dc1b084b5096e18043ad883f0b920d1c2a484eb07f215f41dc83bd05ea09fc04d408d8eaa1d5c3b1808d0ea60ebc07a875c811b101c1cc83d5011a1d82054c4910ff1029e1d8853e81430f441b082a906ca19ec36d80010ec2000c3ac82b505621d5c24880cd0eb602841de828d0ff61bcc3a78115084e188c310861f1156195c2f688050aa60ee448c84a30ec6076438581bb0e6d02861e8860f1082195c2f686231036155c2a983bb084e05fc03180ed1551027e13583d503b619ec36d85570aa623ec25d875b1532035406883650c0217241dd83f9068e0ffc3b1409b8832106c012409784aa1032048c40513f90046404801113610236000875c803b0dec00e408b86be0a8a043c3a5022102061cb891e8017012c005407f810e273202fc05f139900be017877e80e30d740c3401d9102037200dc6a70dea1c340fb8738802f022c1038017022e007400d82570582265405c81e88037006c45b401d8152081c1d888c901ee00741d680aa80db0ec429e404d87a20ad42418354808f125c10489c50b2a0704023804d051101761d5821080a7246444683f9059a237201fc05d007a0014247806d00e20eac018890700962264102814915de135c2cb814b00fe05a401f82170f8e1f142aa8655100a2afc592403f91d6014c09989cd03ce2a5c1a6808d06de00fc0c282e1021501fe002828500a6026c0ae81e480a723ac029407d8e961d3402c86770d561b5c3a287210e7a1ce401d84e309c21f6c113865b0122210412a81cf059e16ec0e685a0807700ec39e407193c6241a036c3b1041a26aa02ec0230486012c4834057800a2b92029c43708722732028c2db0d5100f60008242807312443e9400f844e04a4007403380661e0201bc249151900ce380879f00fa1cba017c6ff0f3a01f4396402987521bca013c5c70161002616a8993110100060048001012e009c24b801700a6027c013c001091611344838027000211ec04b858f0012238c29685430a8a00cc02d80290de21d343a281c709be277c1158a9d059a0eac03640298002125c014802e8067163c04b8201046a215c02b881c805f014403f802f05aa274a017ca6d0c7a16cc3278a9c8053000404b858f120e002447185450a8614b4013849708f60eac014806d00b60b34572807114da07440a3874f0eaa19ac5074009912a241c01b8001091600f41af8027092e11ec04b858f0402017411a802f0ad6079c1e781e5103a01dc1ca83650072180409c8635001227ac55381d1059200ca01bc543007a00042c780370416241c0178100806f00f41af8037076603d201ec907007a150c01b835f004e0004245847b012e163c06d8b49010201ac05e84dd122a0ad41b08a9d0c02028431a825b0f3902861fd88d5089900f601e8027015901460e8870a807b02d4013835f007a0a8c0008497012e1a9c028403d920e00f401380010916163c45b80b511422b941af8b4907a224443008805107e203c1de403d812e245201cc03d00720fcc0b6409f8b1e0a02038c22b0e3101b61c5838f014e0414541837680af) (ReplayFast.packedGroup 6 0x241c0ec8589000a0d7c2a4834709d615f4083806b002a1314038843d0876028c042827b040500561a383370a921624275857d095212b42bb843d030229d2008c00b120e07642c4837b116e008404580150a9201941a384eb0436023c2be81a1034e00441474015920e002c01081d9000a005400981d100990056005890703b2162445b8a310036022c010800500b20f642a880150a56074439c86f100ea04542f280371185005624889071462002c2c488b7011600841bd81d9015e004625a81d100360084005800500b20f642a887390e121bc403a8a1d022a1794461865b0cc2093c1fe85c70b560152005c35f0016008c02c400b806a15441af83d900160054243842d10a600441ca8b4900860a8a00ac3d915ca002c333865707fe17b433686250cd222ac01a8441002200bc00a83a305ce28d43d9807d05d62232017c00b0cd218141ec80508023002c33686250cd21814333803507b2014424883d915ca195c2a983ff0bda0ee4185855702fe0eec06884b5002a0aa403f845f08ae172c08f843100be0e8c10a80c513fa0042005cae507fe0edc01a835f07b2011c00583a306c20aa409080cd0bf628c4054820b005e2464019400b806a011c57283ff06be0f64243842d0ae2137449b8473059a01b408e800b096a013c154805187460d82005cae507fe02242b8857507b2247405280810caa0cac2e483bb01e2025c2e6800b0d7e01441d1836480a3018c06780c4801713741af86770e7a0e8c02883610e8e017c155800b013a0734390404795ca0ffc1ec86010c0a172432d855700f2008201acae507b2028402c83ff008e00d433b87410e86015c1d1883708fa1804302881b0c7612ec25e88050b92021c2ba8089077603c404b403595ca0ffc1ec80530cd2199c30286570bda154c03d855707720eec18584a101a205fc01a405395ca0ffc03b4047814201640238053120d015e488874080a72b94135835f03b6002c1ff83d900a61a5c3a3860500ad02861af8023920e008c0058242808f008449283d9008e01641e580a6808f011c57283d907fe17c41d189110c02202430285c90c42196c1dd84270aa6155c076817f0aea0224136867f0141011e1ec86670cae029c0238058814f0d7c2ab80231662002c587404787b22b94333865700f612842ab855302fe17b4334860507fe0ee41dd830b01a200d6488868d0069011602380448087010c3ff820b0b2d024620083fb15ca001402c4055805a046c02a85c1012101864ee80ad1211015608a81fb00aa01840594049852e0c2402480a6815b060c0ca4047863e260c02340ab8de21ce41748708814f0c2415c407b8026154a02bc61d0cb619a41dd83b90d7e029a020c04100fd00d602b80348023015c008401980ae01ec00c40a780ae07b2050c07b01a5027e02b807b1265027603d859c813701ec2d0409780f6015c3eb409180f6015c2dd404180ae01ec020408780ae167a03fc0570b3501be0378020809b1cfc3a0804d0e1101f602b83d3123a155c1dc83bb02fe0c2c068803480f71b2401f86aa80f30eec109857480ef1afc010406d88b60a641c84059807e1cfa013c02708b5015e36b81d10db5007e217801e80ab04540fd80b0808b0eac477804500d1011e1a583ab11ba0e3c082804680a70f4403d404f890e24d2024c5ef05ed009e2198026808f2a0c24982c506ed00fe0e88020801f02dc010400d8092004c3a08745001a1654007848b102600aa007c74308fa1d0c007860f007e011c3a6403f800a1cfc10e873d008a241a007c743007e1bc2006c7410e8a012437880130e72015400681f1001e083c384811500061d0c01683a9007e171431080b1012a011c3a680050e7e0f4c012842701221cf2023c6670c6e014c097873c807f195c01f891d0e7a00ec39f80050e9a137c4ef403f8c5a195c22185530552068a007c00d03e2015439c80490de21aac33b87450e82004c0aa82050e42089c08a812b0fb6196c32e86610c5e263432185ab0886073c09281f9144e09e42ea81970ba6166414b81cb01c9003602a874100921bc4009800f092e003429f83ab008e1cf2006c01300921d0402a800f0e7215444c0804f001a00fc1ca83ab0e9a1c8439f88a1044e0f4c03e8274801f1ce437886a70e12003c02b800d0e41015e39c80470e7a0eac29e85890e9a2a14010404787421d0c39c8745022a009439f804700ad01563a0805509061c2202ac05508f61d143a0855108fa27643a1853f0b12003401f839507561d3439f803b07a601f446240558e721d0402486f1002607c402a82050e4211f43a1803f0e7e0ea408a83d3123a05cc32d865f05da171c31280b1084e02541fc85fd00750156107870908fe000c3a140498092081c015c02b0e4101263a087450026286c3a1847d00921ce403685890e9a137c2b4873d053e005c384800f0e4101262ca8928808f137c2b4401187aa0042022c3ab11d900ae0e580208053169405340138aa200ac577805903a200043b080131216000c3914021920e004c3ae800100061d82009c9070eba01243b180450e9e00843a880230eaa0f443ac8737002619ec36d86af000212442c481d90ec21834385801b0de600a4240802d00aa02fc32e804680ab162424880bf0c0d0126022874f00421d441d1873700461d541ff8a0f0eba19a430280a0808f)) (q (ReplayFast.packedGroup 4 0x7c43a687430de2080439c800f026e02ec0f5801f042e016c3a281150575003e39c83cf002e001c00a80030e9a1bc454b81c7022a0ea4055895f084d002e40b834b075601a41bb81e1004d000e00e874b000a1cfc1e98441002a0d7c0008743000e1c2400b86f1005a12041d48747092216244a5873d00760b5410e860f0c2617b42fc83b905a2259c024848105aa0ea410e860f0cae234c251891c80031d1c000874b0006241a003c0170de2001c005803b0e7a0e7c3a38001009601cc3a587210e72089c08a88c307a60164002874d0e721cdc02d809280171d1c000874b0016023439d400780460074007873d0e860b5400b80310de20e7c01d8739000e005433b874b07a60f741ef8059000a0d343a68747092e00a410281350e82003423e854d0d5a18ec2b4816509ce048c00c862f108211141c184bd01320102014c74b000a1d3400b86f10e721c84113805b127d003e00383cf002a005c0304007800e003c00a805d0e8d003e00b86f1001e008e0398746801f1cf41cf803b0e720454213800f0c45005e0158015002e008c24b8746804700a400a401d80021d1a00ac73b0016004e01e874a8023026c2ff400f90820072005c00f00161624483835f0022004c01c84911465004e005890703b2001400a8013007e013200ac0110016) (q (ReplayFast.packedGroup 3 0x183c309813f001a18b42f685f9094222141dc83bb055a0b4417b80670021003e005874d11e2002c3a680050e7e00743a583d30006005400b86f10e7204543a383a9001a0d1c1fc80751185002e0098003002a00043a187470e82001c38480170de219dc005873d00c201141e78739003601ba005c3a908fe0b5404885ad0c7618ac09388850c2219a440d8827013e0082001c02b002e001c0008015003a1bc4001873d07421d0c16a8709090200b43a5874709221fec01d8739003604542d680250c3e170c2f98059084e020c4b383cf07d9000e00184910e8d000e48380150002005c001800b032a02540308193102e) (ReplayFast.packedGroup 1 0x88e00fc33b80170de2001c38480010e860054001874108fe002c3a680050e7e00743a583d3001e0e541d5873d00760874004802d0e8e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866955 : (runProg 6 (evenMask 217) (s1866955,get4 s1866955 0) p1866955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  intro h25 h36 h48 h56 h60 h64 h91 h93 h100 h122 h123
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u89 := (R u25 Z1216 25)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u25 Z2918 25) 57)
  have u59 := (R u57 (R u25 Z2922 25) 57)
  have u61 := (R u57 (R u25 Z2925 25) 57)
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u41 := (R u57 (R u25 Z2928 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866955 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1414,(R u48 Z2388 48),Z3707⟩,⟨Z450,Z1620,(R u36 Z2657 36),Z3917⟩,⟨(R u71 Z727 71),Z1892,Z2849,Z4027⟩,⟨(R u70 Z1086 70),(R (R Z2194 u41 41) u59 59),(R Z3262 u123 123),Z4118⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1488,(R Z2433 u112 112),Z3759⟩,⟨Z500,(R u65 Z1681 65),Z2700,Z3937⟩,⟨(R Z840 u89 89),(R u70 Z1950 70),Z2907,(R Z4048 u91 91)⟩,⟨(R u71 Z1144 71),(R u36 Z2232 36),Z3321,Z4138⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1529 u93 93),Z2541,Z3801⟩,⟨Z578,Z1736,Z2780,Z3968⟩,⟨Z905,Z2011,(R Z3103 u123 123),(R Z4070 u91 91)⟩,⟨Z1207,Z2305,Z3425,Z4161⟩⟩,⟨⟨(R u1 Z370 1),Z1570,Z2594,Z3879⟩,⟨(R u70 Z673 70),(R Z1795 u100 100),Z2820,Z3993⟩,⟨Z990,(R (R Z2138 u41 41) u58 58),Z3204,(R Z4088 u93 93)⟩,⟨Z1309,Z2346,Z3613,Z1309⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1419,Z2396,Z3713⟩,⟨Z459,Z1634,Z2677,Z3921⟩,⟨Z735,(R u6 Z1912 6),Z2855,(R Z4033 u91 91)⟩,⟨(R u70 Z1095 70),Z2214,Z3295,Z4122⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1496,(R (R u48 Z2460 48) u64 64),Z3764⟩,⟨(R Z525 u91 91),Z1693,Z2747,Z3948⟩,⟨Z860,(R u7 Z1968 7),Z2911,Z4053⟩,⟨(R u71 Z1152 71),(R u48 (R u36 Z2241 36) 48),Z3337,(R Z4149 u56 56)⟩⟩,⟨⟨(R u71 Z311 71),Z1534,(R (R Z2565 u49 49) u58 58),Z3823⟩,⟨Z610,Z1744,Z2784,(R Z3973 u60 60)⟩,⟨Z928,(R (R Z2062 u100 100) u112 112),(R u121 Z3142 121),(R (R Z4074 u60 60) u91 91)⟩,⟨(R u57 (R u25 Z1220 25) 57),Z2326,Z3439,(R Z4165 u60 60)⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1586 u91 91) u93 93),(R Z2619 u59 59),Z3883⟩,⟨(R u70 Z679 70),(R u36 Z1801 36),Z2833,Z4011⟩,⟨Z1003,(R Z2143 u58 58),(R Z3209 u122 122),Z4093⟩,⟨(R (R Z1319 u89 89) u122 122),Z2362,Z3618,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u25 Z1429 25),Z2420,Z3719⟩,⟨Z469,Z1638,Z2684,Z3928⟩,⟨(R u48 Z752 48),(R u70 Z1935 70),Z2886,Z4038⟩,⟨(R u70 Z1102 70),(R Z2221 u123 123),Z3303,Z4127⟩⟩,⟨⟨(R Z189 u100 100),Z1518,(R u121 Z2522 121),Z3780⟩,⟨Z552,(R u36 Z1704 36),Z2751,(R Z3952 u93 93)⟩,⟨Z880,(R u71 Z1993 71),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z4059 u56 56)⟩,⟨Z1163,Z2265,Z3373,Z4153⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1538,Z2579,Z3866⟩,⟨(R u6 Z641 6),(R u36 Z1751 36),Z2793,Z3977⟩,⟨(R Z949 u91 91),(R u121 Z2100 121),Z3158,(R Z4079 u93 93)⟩,⟨(R u57 (R u25 Z1229 25) 57),(R u48 Z2330 48),Z3512,(R u57 (R u25 Z1229 25) 57)⟩⟩,⟨⟨(R u65 Z409 65),(R Z1609 u64 64),(R Z2641 u123 123),Z3904⟩,⟨(R u7 Z700 7),(R u36 Z1824 36),Z2837,(R Z4017 u91 91)⟩,⟨(R (R Z1051 u69 69) u93 93),Z2161,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4098 u56 56)⟩,⟨Z1375,Z2374,Z3651,Z1375⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1482,Z2425,Z3733⟩,⟨Z481,(R u65 Z1670 65),(R Z2696 u100 100),(R Z3932 u56 56)⟩,⟨(R Z789 u112 112),(R u70 Z1944 70),Z2892,Z4043⟩,⟨(R u7 Z1120 7),(R u36 Z2225 36),Z3317,Z4131⟩⟩,⟨⟨(R u70 Z277 70),Z1523,(R u121 Z2529 121),Z3787⟩,⟨Z566,Z1718,Z2760,Z3959⟩,⟨Z894,(R u71 Z2000 71),(R (R Z3099 u122 122) u123 123),(R Z4064 u91 91)⟩,⟨Z1194,(R (R Z2297 u41 41) u61 61),Z3384,Z4157⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1549,(R Z2589 u122 122),Z3875⟩,⟨(R u70 Z664 70),Z1784,Z2801,(R Z3986 u91 91)⟩,⟨Z976,(R u121 Z2107 121),(R (R Z3182 u61 61) u64 64),(R Z4084 u93 93)⟩,⟨(R u57 (R u25 Z1235 25) 57),(R u48 Z2341 48),Z3574,(R u57 (R u25 Z1235 25) 57)⟩⟩,⟨⟨Z425,(R Z1613 u64 64),(R Z2646 u123 123),(R Z3910 u91 91)⟩,⟨(R u71 Z720 71),Z1880,Z2841,Z4022⟩,⟨(R u6 Z1069 6),(R Z2168 u122 122),Z3257,Z4113⟩,⟨Z1387,Z2382,Z3656,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1415,(R u48 Z2390 48),Z3708⟩,⟨Z451,Z1624,(R u36 Z2663 36),Z3918⟩,⟨(R u71 Z729 71),Z1895,Z2850,(R Z4028 u56 56)⟩,⟨(R u70 Z1089 70),(R Z2195 u59 59),(R Z3263 u123 123),(R Z4119 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1490,(R u48 Z2437 48),Z3760⟩,⟨Z507,(R u65 Z1682 65),Z2703,Z3943⟩,⟨Z845,(R u70 Z1951 70),Z2908,(R Z4049 u93 93)⟩,⟨(R u71 Z1146 71),(R u48 (R u36 Z2234 36) 48),Z3327,Z4139⟩⟩,⟨⟨(R u71 Z308 71),(R Z1530 u93 93),(R (R Z2562 u49 49) u58 58),Z3803⟩,⟨Z579,(R Z1741 u100 100),Z2781,Z3969⟩,⟨Z907,(R u48 (R u36 Z2016 36) 48),(R u121 Z3132 121),(R Z4071 u91 91)⟩,⟨Z1210,Z2323,Z3432,(R (R Z4162 u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1581 u91 91) u93 93),(R (R Z2615 u49 49) u59 59),Z3880⟩,⟨(R u70 Z674 70),(R Z1797 u100 100),Z2821,Z3995⟩,⟨Z998,(R Z2139 u41 41),(R Z3205 u122 122),(R Z4089 u93 93)⟩,⟨(R Z1316 u89 89),Z2348,Z3614,(R Z1316 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1420,Z2399,Z3715⟩,⟨Z463,Z1635,Z2678,Z3922⟩,⟨Z739,(R u6 Z1915 6),Z2856,(R Z4034 u93 93)⟩,⟨(R u70 Z1097 70),(R Z2217 u123 123),Z3297,Z4123⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1497,(R (R u48 Z2461 48) u64 64),Z3775⟩,⟨(R Z526 u91 91),(R u36 Z1695 36),Z2748,(R Z3949 u91 91)⟩,⟨Z863,(R u7 Z1974 7),(R u121 Z2939 121),Z4056⟩,⟨(R u71 Z1153 71),Z2252,Z3339,(R Z4150 u60 60)⟩⟩,⟨⟨(R u71 Z312 71),Z1535,(R (R Z2566 u49 49) u58 58),Z3830⟩,⟨Z613,(R Z1745 u100 100),Z2790,(R Z3974 u60 60)⟩,⟨Z931,(R u121 Z2093 121),(R u121 Z3143 121),(R Z4075 u91 91)⟩,⟨(R u57 (R u25 Z1223 25) 57),Z2327,Z3441,(R Z4166 u60 60)⟩⟩,⟨⟨(R u65 Z399 65),Z1587,Z2621,Z3884⟩,⟨Z682,(R u36 Z1811 36),Z2834,Z4013⟩,⟨(R Z1025 u5 5),Z2154,(R Z3210 u122 122),Z4095⟩,⟨(R (R Z1320 u89 89) u122 122),Z2363,Z3619,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1431,Z2421,Z3721⟩,⟨Z471,Z1639,Z2686,Z3929⟩,⟨(R u48 Z755 48),(R u70 Z1938 70),Z2887,Z4039⟩,⟨(R u70 Z1103 70),(R Z2222 u123 123),Z3305,(R Z4128 u56 56)⟩⟩,⟨⟨(R Z190 u100 100),Z1519,(R u121 Z2523 121),Z3782⟩,⟨Z553,(R u36 Z1705 36),Z2752,Z3953⟩,⟨Z882,(R u71 Z1994 71),Z3095,(R Z4060 u60 60)⟩,⟨Z1168,(R (R Z2271 u100 100) u112 112),Z3376,(R Z4154 u56 56)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1541,Z2580,Z3868⟩,⟨(R u6 Z647 6),(R u36 Z1752 36),Z2794,Z3980⟩,⟨(R Z950 u91 91),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4080 u93 93)⟩,⟨(R u57 (R u25 Z1231 25) 57),(R u48 Z2332 48),Z3517,(R u57 (R u25 Z1231 25) 57)⟩⟩,⟨⟨(R u65 Z412 65),(R Z1610 u64 64),(R Z2642 u123 123),Z3906⟩,⟨(R u7 Z704 7),(R u36 Z1825 36),Z2838,(R Z4018 u93 93)⟩,⟨(R (R Z1054 u69 69) u93 93),(R Z2164 u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4099 u60 60)⟩,⟨Z1380,(R Z2377 u112 112),Z3652,Z1380⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1483,Z2427,Z3735⟩,⟨Z484,(R u65 Z1673 65),(R Z2697 u100 100),(R Z3934 u60 60)⟩,⟨(R Z791 u112 112),(R u70 Z1946 70),Z2897,(R Z4044 u56 56)⟩,⟨(R u7 Z1130 7),Z2227,Z3318,Z4133⟩⟩,⟨⟨(R u70 Z278 70),Z1525,(R u121 Z2531 121),Z3789⟩,⟨Z574,Z1724,Z2770,Z3960⟩,⟨Z897,(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123),(R Z4066 u91 91)⟩,⟨Z1196,(R (R Z2299 u41 41) u61 61),Z3385,(R Z4158 u56 56)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1550,(R Z2591 u122 122),Z3876⟩,⟨(R u70 Z667 70),Z1786,Z2805,(R Z3987 u93 93)⟩,⟨Z977,(R u121 Z2109 121),(R (R Z3183 u58 58) u61 61),(R Z4085 u93 93)⟩,⟨Z1269,(R u48 Z2342 48),Z3575,Z1269⟩⟩,⟨⟨Z434,Z1614,Z2647,(R Z3911 u93 93)⟩,⟨(R u71 Z721 71),Z1883,Z2843,Z4023⟩,⟨(R u6 Z1073 6),Z2170,(R Z3258 u123 123),Z4114⟩,⟨Z1392,(R u48 Z2383 48),Z3658,Z1392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1416,(R u48 Z2392 48),Z3710⟩,⟨Z453,Z1628,Z2674,Z3919⟩,⟨(R u71 Z730 71),(R Z1900 u69 69),Z2853,Z4030⟩,⟨(R u70 Z1091 70),Z2201,Z3291,(R Z4120 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1491,(R (R u48 Z2456 48) u64 64),Z3762⟩,⟨Z513,(R u65 Z1685 65),(R (R Z2721 u49 49) u61 61),Z3944⟩,⟨Z854,Z1952,Z2909,Z4050⟩,⟨(R u71 Z1148 71),(R u48 Z2236 48),Z3333,Z4147⟩⟩,⟨⟨(R u71 Z309 71),(R Z1531 u93 93),(R (R Z2563 u49 49) u58 58),Z3806⟩,⟨(R Z601 u5 5),(R Z1742 u100 100),Z2782,Z3970⟩,⟨Z913,(R u48 (R u36 Z2022 36) 48),(R u121 Z3136 121),(R Z4072 u91 91)⟩,⟨Z1212,Z2324,Z3433,(R Z4163 u56 56)⟩⟩,⟨⟨(R u25 (R u1 Z376 1) 25),(R (R Z1582 u91 91) u93 93),(R (R Z2616 u49 49) u59 59),Z3881⟩,⟨(R u70 Z676 70),Z1798,Z2823,Z3997⟩,⟨Z1001,(R (R Z2140 u41 41) u58 58),(R Z3206 u122 122),Z4091⟩,⟨(R (R Z1317 u89 89) u122 122),Z2360,Z3615,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1421,Z2401,Z3716⟩,⟨Z466,Z1636,Z2680,Z3925⟩,⟨(R u48 Z746 48),(R u6 Z1921 6),Z2857,Z4035⟩,⟨(R u70 Z1099 70),(R Z2219 u123 123),Z3299,Z4125⟩⟩,⟨⟨(R u36 Z161 36),Z1499,(R u121 Z2516 121),Z3776⟩,⟨Z528,(R u36 Z1696 36),Z2749,(R Z3950 u91 91)⟩,⟨Z873,(R u7 Z1978 7),(R u121 Z2940 121),Z4057⟩,⟨(R u71 Z1155 71),Z2253,Z3341,Z4151⟩⟩,⟨⟨(R u71 Z313 71),Z1536,Z2570,Z3854⟩,⟨(R (R Z627 u69 69) u93 93),Z1746,Z2791,Z3975⟩,⟨Z937,(R u121 Z2096 121),(R u121 Z3148 121),(R Z4076 u91 91)⟩,⟨(R u57 (R u25 Z1225 25) 57),Z2328,Z3443,Z4167⟩⟩,⟨⟨(R u65 Z403 65),Z1590,Z2623,Z3885⟩,⟨(R u7 Z688 7),(R u36 Z1818 36),Z2835,Z4015⟩,⟨Z1034,Z2156,Z3211,Z4096⟩,⟨(R u25 Z1334 25),Z2365,Z3620,(R u25 Z1334 25)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u25 Z1434 25),Z2422,Z3722⟩,⟨Z474,(R u1 Z1644 1),Z2688,Z3930⟩,⟨(R u48 Z758 48),(R u70 Z1940 70),Z2888,Z4041⟩,⟨Z1105,Z2223,Z3308,(R Z4129 u60 60)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1520,(R u121 Z2525 121),Z3784⟩,⟨Z554,(R u36 Z1707 36),Z2753,Z3957⟩,⟨Z886,(R u71 Z1997 71),Z3097,Z4062⟩,⟨Z1174,(R (R Z2274 u100 100) u112 112),Z3380,(R Z4155 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1544,Z2583,Z3873⟩,⟨(R u6 Z650 6),(R u36 Z1754 36),Z2796,Z3984⟩,⟨Z951,(R u121 Z2104 121),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4081 u93 93)⟩,⟨(R u57 (R u25 Z1232 25) 57),Z2335,Z3545,(R u57 (R u25 Z1232 25) 57)⟩⟩,⟨⟨(R Z417 u89 89),(R Z1611 u64 64),(R Z2644 u123 123),Z3908⟩,⟨(R u71 Z714 71),Z1852,Z2839,Z4019⟩,⟨(R (R Z1056 u69 69) u93 93),(R Z2166 u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4100⟩,⟨Z1381,(R Z2379 u112 112),Z3653,Z1381⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1484,(R Z2430 u112 112),Z3737⟩,⟨Z490,(R u65 Z1676 65),(R Z2698 u100 100),Z3935⟩,⟨(R u65 Z821 65),(R u70 Z1947 70),Z2898,Z4046⟩,⟨(R u71 Z1139 71),(R u48 (R u36 Z2228 36) 48),Z3319,Z4134⟩⟩,⟨⟨(R u70 Z279 70),Z1526,(R u121 Z2532 121),Z3791⟩,⟨Z575,Z1725,Z2771,Z3961⟩,⟨Z898,(R u71 Z2003 71),(R (R Z3101 u122 122) u123 123),(R Z4067 u91 91)⟩,⟨Z1198,Z2303,Z3412,(R Z4159 u60 60)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1553,(R Z2592 u122 122),Z3877⟩,⟨(R u70 Z668 70),Z1789,Z2806,(R Z3988 u93 93)⟩,⟨Z978,Z2112,(R (R Z3184 u58 58) u64 64),(R (R Z4086 u56 56) u93 93)⟩,⟨(R u25 Z1275 25),(R u48 Z2343 48),Z3579,(R u25 Z1275 25)⟩⟩,⟨⟨Z437,Z1617,(R u36 Z2650 36),(R Z3912 u93 93)⟩,⟨(R u71 Z723 71),Z1886,Z2846,Z4025⟩,⟨(R u6 Z1074 6),(R (R Z2191 u41 41) u59 59),(R Z3259 u123 123),Z4116⟩,⟨Z1412,(R u48 Z2384 48),Z3661,Z1412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1417,Z2394,Z3712⟩,⟨Z457,Z1629,Z2675,Z3920⟩,⟨(R u71 Z732 71),(R Z1901 u69 69),Z2854,Z4031⟩,⟨(R u70 Z1093 70),Z2205,Z3292,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1494,(R (R u48 Z2458 48) u64 64),Z3763⟩,⟨(R Z521 u91 91),Z1687,(R (R Z2725 u49 49) u61 61),Z3946⟩,⟨Z858,(R u7 Z1967 7),Z2910,Z4052⟩,⟨(R u71 Z1150 71),(R u36 Z2238 36),Z3335,Z4148⟩⟩,⟨⟨(R u71 Z310 71),(R Z1532 u93 93),(R Z2564 u49 49),Z3817⟩,⟨Z607,(R Z1743 u100 100),Z2783,(R Z3972 u56 56)⟩,⟨Z916,(R (R Z2059 u100 100) u112 112),(R u121 Z3137 121),(R (R Z4073 u56 56) u91 91)⟩,⟨Z1214,Z2325,Z3434,(R Z4164 u56 56)⟩⟩,⟨⟨(R u25 (R u1 Z385 1) 25),(R (R Z1583 u91 91) u93 93),(R (R Z2618 u49 49) u59 59),Z3882⟩,⟨(R u70 Z677 70),(R u36 Z1800 36),Z2824,Z4005⟩,⟨Z1002,(R (R Z2141 u41 41) u58 58),(R Z3207 u122 122),Z4092⟩,⟨(R (R Z1318 u89 89) u122 122),Z2361,Z3616,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1422 u91 91),Z2419,Z3718⟩,⟨Z468,Z1637,Z2682,Z3926⟩,⟨Z751,(R u6 Z1924 6),Z2858,Z4037⟩,⟨(R u70 Z1100 70),(R Z2220 u123 123),Z3301,Z4126⟩⟩,⟨⟨Z188,Z1502,(R u121 Z2519 121),Z3778⟩,⟨Z550,Z1701,Z2750,(R Z3951 u93 93)⟩,⟨Z875,(R u71 Z1991 71),(R u121 Z2942 121),Z4058⟩,⟨(R u71 Z1156 71),Z2259,Z3372,Z4152⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1537,Z2573,Z3861⟩,⟨(R u6 Z638 6),(R u36 Z1748 36),Z2792,Z3976⟩,⟨(R Z945 u91 91),(R u121 Z2098 121),(R Z3155 u93 93),(R Z4077 u93 93)⟩,⟨(R u57 (R u25 Z1226 25) 57),Z2329,Z3445,(R u57 (R u25 Z1226 25) 57)⟩⟩,⟨⟨(R u65 Z405 65),Z1595,Z2639,Z3886⟩,⟨(R u7 Z691 7),(R u36 Z1823 36),Z2836,Z4016⟩,⟨Z1043,Z2158,Z3231,Z4097⟩,⟨(R Z1347 u59 59),Z2372,Z3632,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1481,Z2424,Z3724⟩,⟨Z477,(R u1 Z1647 1),Z2691,(R Z3931 u56 56)⟩,⟨(R Z787 u112 112),(R u70 Z1941 70),Z2890,Z4042⟩,⟨(R u7 Z1118 7),(R u48 Z2224 48),(R Z3314 u112 112),Z4130⟩⟩,⟨⟨(R u70 Z276 70),Z1522,(R u121 Z2528 121),Z3786⟩,⟨Z555,Z1710,Z2758,Z3958⟩,⟨Z889,(R u71 Z1999 71),Z3098,(R (R Z4063 u91 91) u93 93)⟩,⟨(R Z1186 u56 56),Z2276,Z3382,Z4156⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1547,(R Z2588 u122 122),Z3874⟩,⟨(R u70 Z661 70),Z1772,Z2800,(R Z3985 u91 91)⟩,⟨Z957,(R u121 Z2106 121),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4083 u93 93)⟩,⟨(R u57 (R u25 Z1234 25) 57),(R u48 Z2340 48),Z3572,(R u57 (R u25 Z1234 25) 57)⟩⟩,⟨⟨Z421,(R Z1612 u64 64),(R Z2645 u123 123),(R Z3909 u91 91)⟩,⟨(R u71 Z717 71),(R Z1875 u5 5),Z2840,Z4021⟩,⟨Z1057,(R Z2167 u122 122),Z3247,Z4101⟩,⟨Z1383,(R Z2381 u112 112),Z3654,Z1383⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1485,(R Z2432 u112 112),Z3758⟩,⟨Z493,(R u65 Z1679 65),(R Z2699 u100 100),Z3936⟩,⟨(R u65 Z828 65),(R u70 Z1949 70),Z2906,Z4047⟩,⟨(R u71 Z1142 71),(R u48 Z2230 48),Z3320,Z4135⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1528 u93 93),Z2537,Z3792⟩,⟨Z577,Z1727,(R Z2776 u56 56),Z3966⟩,⟨Z902,(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123),(R Z4068 u91 91)⟩,⟨Z1204,Z2304,Z3417,Z4160⟩⟩,⟨⟨Z368,Z1569,(R Z2593 u122 122),Z3878⟩,⟨(R u70 Z670 70),(R Z1794 u100 100),Z2817,Z3989⟩,⟨Z988,Z2117,Z3193,(R (R Z4087 u60 60) u93 93)⟩,⟨Z1307,(R u48 Z2345 48),Z3602,Z1307⟩⟩,⟨⟨Z442,Z1618,Z2651,Z3913⟩,⟨(R u71 Z726 71),Z1889,Z2847,Z4026⟩,⟨(R u6 Z1077 6),(R (R Z2193 u41 41) u59 59),(R Z3260 u123 123),Z4117⟩,⟨Z1413,(R u48 Z2385 48),Z3665,Z1413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866955 ok1866955)
