import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1804687 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (lf 103916265447573) (lf 62128917192781) (lf 130307900350669)) (node (node (lf 2214830101) (lf 128655075131446) (lf 2214830101) (lf 2214830101)) (lf 103916399665309) (lf 15101272265) (lf 8892402629997261095088)) (node (node (lf 810742502202319010) (lf 126459138850916) (lf 810742502202319010) (lf 810742502202319010)) (lf 9445602264933595545776) (lf 140202699612319) (lf 141304359002337)) (node (lf 11879686315) (lf 44535120437257) (lf 127008828350631) (lf 3473729))) (node (node (node (lf 1433759) (lf 1736788) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 14698602707) (lf 62129856929895)) (node (node (lf 6375858207) (lf 109964048269376) (lf 6375858207) (lf 6375858207)) (lf 35738356244511) (lf 990912328639266970) (lf 140753059381432)) (node (lf 100617059377319) (lf 8338874188302428700867) (lf 106390194929469984315408416) (lf 3219847)) (node (lf 4228243495) (lf 8560226109437932765320) (lf 62129453998121) (lf 3424597))) (node (node (node (lf 99516339626131) (lf 117659019165736) (lf 99516339626131) (lf 99516339626131)) (lf 12953526453) (lf 121510330671253) (lf 140203773485287)) (node (node (lf 1008911880453079196) (lf 128656283091016) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 140200686117023) (lf 139103053766869) (lf 141304224653501)) (node (lf 97318121824421) (lf 125907840344261) (lf 15504007331) (lf 3211535)) (node (lf 62126769446957) (lf 5436448837) (lf 8855486620552901755048) (lf 3490145))) (node (node (node (lf 100066162565266) (lf 123157382692916) (lf 100066162565266) (lf 100066162565266)) (lf 855787295844155546) (lf 999917878962176198) (lf 62129722695761)) (node (node (lf 55528088969251) (lf 128657222615126) (lf 55528088969251) (lf 55528088969251)) (lf 35738356162593) (lf 53332690001999) (lf 140754602934462)) (node (lf 129204227498147) (lf 118211393167559) (lf 1062977070778040516) (lf 3424565)) (node (lf 12148170899) (lf 6375989323) (lf 1941613) (lf 3309933)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (lf 828761849185206420) (lf 132505178595533) (lf 139104396091621)) (node (node (lf 10537361557) (lf 105565599039546) (lf 10537361557) (lf 10537361557)) (lf 106115557138589) (lf 122610379350219) (lf 1859795)) (node (node (lf 1026919682631073957) (lf 139653278580836) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9445602263833815416992) (lf 8265145767599913156766) (lf 17249067201)) (node (lf 11879686309) (lf 110514274869385) (lf 1071984270166769830) (lf 3342661))) (node (node (node (lf 10134659219) (lf 1867876) (lf 10134659219) (lf 10134659219)) (lf 855785096552431766) (lf 14698569875) (lf 62129856897071)) (node (node (lf 10671579287) (lf 125357211287616) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 68725718605909) (lf 1024059)) (node (lf 127005338427555) (lf 55531042021443) (lf 9445746397716005191888) (lf 3514795)) (node (lf 12819243183) (lf 12175256455500821782594) (lf 16175145191) (lf 3359063))) (node (node (node (lf 98966516703378) (lf 126455112319016) (lf 98966516703378) (lf 98966516703378)) (lf 1531963) (lf 990909030104334484) (lf 140203773485231)) (node (node (lf 1306066984232058915) (lf 117661971955796) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551866543) (lf 139103322218701) (lf 140754468831420)) (node (lf 97318121808009) (lf 1026932878649893058) (lf 1876069) (lf 3277079)) (node (lf 106114751783081) (lf 14027432139) (lf 131407546245291) (lf 3391845))) (node (node (node (lf 102815008792731) (lf 131953475846196) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026805) (lf 999917328870719638) (lf 111225898279995991730552880)) (node (node (lf 55528894308389) (lf 123159932829786) (lf 55528894308389) (lf 55528894308389)) (lf 96718788228421268288176160) (lf 69825364418591) (lf 70927023841393)) (node (lf 129205167055019) (lf 127007486173379) (lf 1062977070777794724) (lf 3359031)) (node (lf 12550824099) (lf 14027448519) (lf 68727060930661) (lf 3408241)))) (node (node (node (node (lf 1376393) (lf 3473791) (lf 1376393) (lf 1376393)) (lf 1396149973103861798) (lf 132506252353737) (lf 139104127590573)) (node (node (lf 12684894365) (lf 119859250413626) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 121510733373595) (lf 17248887001)) (node (node (lf 56628003282983) (lf 139653412798566) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 1843297) (lf 141304224686305)) (node (lf 15906218149) (lf 119310502125705) (lf 57731273498697) (lf 3457353))) (node (node (node (lf 12013723795) (lf 2064508) (lf 12013723795) (lf 12013723795)) (lf 31339772813353) (lf 1531274456747122756) (lf 140203907735787)) (node (node (lf 14966579351) (lf 138551351017536) (lf 14966579351) (lf 14966579351)) (lf 96114251527134608856825886) (lf 68725987057741) (lf 876635)) (node (lf 1035923583082487970) (lf 11953940561512800755778) (lf 9445746397715736690848) (lf 3211529)) (node (lf 16040452267) (lf 129207314784459) (lf 128108608430249) (lf 3490135))) (node (node (node (lf 1237015) (lf 139649252048936) (lf 1237015) (lf 1237015)) (lf 103916399648923) (lf 1540282755513507862) (lf 9372026984762366017710)) (node (node (lf 15235063971) (lf 128657088397396) (lf 15235063971) (lf 15235063971)) (lf 7084410014100092207262) (lf 9298167940976811344076) (lf 2089087)) (node (lf 8560081976655523119240) (lf 1630279) (lf 13134568226422339960868) (lf 3424553)) (node (lf 132504104607913) (lf 14027432133) (lf 131407411962027) (lf 3539301))) (node (node (node (lf 102815008776339) (lf 105565330604086) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 53332287348809) (lf 132507192107185)) (node (node (lf 125905424130211) (lf 138553095848026) (lf 125905424130211) (lf 125905424130211)) (lf 106115691421857) (lf 123710025195679) (lf 70927023743041)) (node (lf 1053944579064430763) (lf 1035941177416278210) (lf 1612349146718330950) (lf 3506487)) (node (lf 33538661720085) (lf 14966972619) (lf 68727060930605) (lf 3539313)))) (node (node (node (node (lf 1679517) (lf 1490998) (lf 1679517) (lf 1679517)) (lf 101717107957927) (lf 14430150867) (lf 9298240007368015970476)) (node (node (lf 14832607389) (lf 128655343566906) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401697948) (lf 120410684874907) (lf 17181769944)) (node (node (lf 56628540203047) (lf 138554572243056) (lf 56628540203047) (lf 56628540203047)) (lf 14161600707) (lf 106390194929471084095537232) (lf 9482770506746634698944)) (node (lf 3288719399) (lf 119310502109321) (lf 57731273269289) (lf 3178833))) (node (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639157) (lf 121510330785941) (lf 132507192058063)) (node (node (lf 53330676293661) (lf 119860189937736) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117051) (lf 123709890977997) (lf 2072701)) (node (lf 89464347826477860678582308) (lf 117111747289283) (lf 15369789635) (lf 3244301)) (node (lf 8781505959783715651750) (lf 981897982156300482) (lf 15638241449) (lf 3375457))) (node (node (node (lf 100615985488019) (lf 109963242962996) (lf 100615985488019) (lf 100615985488019)) (lf 105015911211163) (lf 122610110881991) (lf 1974385)) (node (node (lf 12013887651) (lf 119861129461846) (lf 12013887651) (lf 12013887651)) (lf 9371810785588483047582) (lf 9298167940976408625308) (lf 141304358756543)) (node (lf 10994520702001000833058) (lf 56630687948871) (lf 130307497681093) (lf 3309867)) (node (lf 1080969475564880040) (lf 15906480325) (lf 1071986469458690218) (lf 3457383))) (node (node (node (lf 837756402579759250) (lf 119858981978166) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557187757) (lf 15101272279) (lf 132507057856721)) (node (node (lf 99517413531813) (lf 128657893703776) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744825) (lf 122610245099727) (lf 70926889394241)) (node (lf 4094042157) (lf 1646665) (lf 128108608643239) (lf 3350935)) (node (lf 103916265447603) (lf 16040845519) (lf 139104396091627) (lf 3187075))))) (node (node (node (node (node (lf 141841429446674) (lf 3441021) (lf 141841429446674) (lf 141841429446674)) (lf 103915996881045) (lf 62128917192777) (lf 130307900350637)) (node (node (lf 4093878293) (lf 131953610063926) (lf 4093878293) (lf 4093878293)) (lf 139100906021045) (lf 1008925627905638600) (lf 9445818464107209818288)) (node (node (lf 1026915284316102818) (lf 128658162139236) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9445602264933595545760) (lf 140202699579599) (lf 141304359002305)) (node (lf 11611234469) (lf 99135754527527676485877828) (lf 1071984270166999238) (lf 3522881))) (node (node (node (lf 1695903) (lf 1753174) (lf 1695903) (lf 1695903)) (lf 855785096552530086) (lf 14430134467) (lf 69826572574827)) (node (node (lf 10805829787) (lf 116561118134336) (lf 10805829787) (lf 10805829787)) (lf 69823350956091) (lf 999919527894007962) (lf 1040509)) (node (lf 127005338443943) (lf 1613893) (lf 123710025212121) (lf 3326211)) (node (lf 7449468967) (lf 8560262138234951729288) (lf 15638257893) (lf 3473749))) (node (node (node (lf 117108525670547) (lf 119858042454056) (lf 117108525670547) (lf 117108525670547)) (lf 12416622761) (lf 990910679573217476) (lf 131407411994831)) (node (node (lf 123158188531870) (lf 131954818023496) (lf 123158188531870) (lf 123158188531870)) (lf 105015911309487) (lf 121510733455517) (lf 141304224522429)) (node (lf 101716168335525) (lf 125908377215173) (lf 15772442819) (lf 3244303)) (node (lf 62126769446953) (lf 6241787981) (lf 1925227) (lf 3514795))) (node (node (node (lf 117658348609682) (lf 125356405981236) (lf 117658348609682) (lf 117658348609682)) (lf 846779546229620890) (lf 999917878962176150) (lf 62129722695729)) (node (node (lf 55528894275619) (lf 131955757547606) (lf 55528894275619) (lf 55528894275619)) (lf 70922862469153) (lf 69825498701911) (lf 1153061708313116862)) (node (lf 129205167038635) (lf 127007486189767) (lf 1062977070778040484) (lf 3473717)) (node (lf 12550856883) (lf 7449731143) (lf 62129722712165) (lf 3342701)))) (node (node (node (node (lf 13020446866) (lf 3359103) (lf 13020446866) (lf 13020446866)) (lf 846776247694688404) (lf 123709085573321) (lf 139104396091597)) (node (node (lf 12684861595) (lf 109963645616186) (lf 12684861595) (lf 12684861595)) (lf 139101174472885) (lf 122610379350171) (lf 1859763)) (node (node (lf 1368103) (lf 128658296356966) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 9371954918371161194654) (lf 17249050865)) (node (lf 12685025453) (lf 119311039013063) (lf 1071983720075411622) (lf 3375433))) (node (node (node (lf 10403094675) (lf 1884262) (lf 10403094675) (lf 10403094675)) (lf 855784546461073558) (lf 8043744303020015894674) (lf 69826438324327)) (node (node (lf 12819095707) (lf 126456722931776) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 53332555767885) (lf 1040491)) (node (lf 127005875298467) (lf 46734412161093) (lf 8302034753247350751392) (lf 3547567)) (node (lf 16040468655) (lf 113813212455107) (lf 132506789404841) (lf 3408215))) (node (node (node (lf 116558702747794) (lf 128654135607336) (lf 116558702747794) (lf 116558702747794)) (lf 105016045559987) (lf 990910679573102740) (lf 140203773452495)) (node (node (lf 11208532131) (lf 123159530176596) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 139103322218653) (lf 140754468700348)) (node (lf 128105521160357) (lf 1026937276696404162) (lf 59930162274341) (lf 3391779)) (node (lf 132504104607919) (lf 13758980293) (lf 130307900334251) (lf 3424613))) (node (node (node (lf 120407194837147) (lf 138550545711156) (lf 120407194837147) (lf 120407194837147)) (lf 68723839311931) (lf 1777753) (lf 111225898279994892218925104)) (node (node (lf 55528894341157) (lf 125358956118106) (lf 55528894341157) (lf 55528894341157)) (lf 96718788228421268019740704) (lf 123710025195735) (lf 70927023841377)) (node (lf 129205167022243) (lf 127008023044291) (lf 1892455) (lf 3408183)) (node (lf 12550824083) (lf 14966989007) (lf 62129722662989) (lf 3441009)))) (node (node (node (node (lf 1638537) (lf 3506559) (lf 1638537) (lf 1638537)) (lf 1396149973103861782) (lf 1008921229322191048) (lf 9298240007368016167116)) (node (node (lf 14832378013) (lf 123157785346106) (lf 14832378013) (lf 14832378013)) (lf 139100905971869) (lf 122610245066955) (lf 17248886969)) (node (node (lf 56628540153895) (lf 131957099724906) (lf 56628540153895) (lf 56628540153895)) (lf 14161584323) (lf 53332690051153) (lf 141304224686273)) (node (lf 15906349229) (lf 119311039013061) (lf 57731273498665) (lf 3490121))) (node (node (node (lf 14161207443) (lf 2080894) (lf 14161207443) (lf 14161207443)) (lf 35737953558569) (lf 1531274456747122708) (lf 132507192090831)) (node (node (lf 14966841503) (lf 139650862661696) (lf 14966841503) (lf 14966841503)) (lf 106115691405495) (lf 68725718556749) (lf 876603)) (node (lf 1035927981128999074) (lf 112713432342723) (lf 9445746396616225063072) (lf 3227913)) (node (lf 12819226791) (lf 120410416439491) (lf 16175145189) (lf 3539287))) (node (node (node (lf 47832446984211) (lf 100067638165556) (lf 47832446984211) (lf 47832446984211)) (lf 103916399583387) (lf 1540279456911376406) (lf 8855513644349823500462)) (node (node (lf 11476983971) (lf 131955623329876) (lf 11476983971) (lf 11476983971)) (lf 9371810785588751548590) (lf 8265136760400524181660) (lf 14093889002892771967038)) (node (lf 8560118005452542083208) (lf 56630151028807) (lf 1603338648727093284) (lf 3457321)) (node (lf 864788446912544936) (lf 14832771277) (lf 131407411765419) (lf 3359079))) (node (node (node (lf 120407194820755) (lf 109963377180726) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311917) (lf 53332287332425) (lf 141303419363561)) (node (node (lf 99517413499043) (lf 139652607492186) (lf 99517413499043) (lf 99517413499043)) (lf 141300197744829) (lf 140202833862871) (lf 70927023611969)) (node (lf 1053944579064422562) (lf 1035945575462789314) (lf 1612349146718330918) (lf 3522871)) (node (lf 1387141674337476644) (lf 16040714443) (lf 110016382146554406048989228) (lf 3252619)))) (node (node (node (node (lf 1679533) (lf 1523770) (lf 1679533) (lf 1679533)) (lf 105015777091735) (lf 14698586323) (lf 9298226494919463764140)) (node (node (lf 8117414157133615939732) (lf 131953878499386) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298023808193998979228) (lf 999920078253867210) (lf 17181769912)) (node (node (lf 96218610196643) (lf 139654083887216) (lf 96218610196643) (lf 96218610196643)) (lf 15235342531) (lf 106389051217826615441096736) (lf 3162371)) (node (lf 7449485359) (lf 128106595131529) (lf 62129454227529) (lf 3342673))) (node (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 12953526455) (lf 121510599237829) (lf 132507192058031)) (node (node (lf 123708011454621) (lf 123158724870216) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 139103322218715) (lf 8389500989)) (node (lf 89464347826474012186542088) (lf 125907840311491) (lf 15369789603) (lf 3293453)) (node (lf 1450033) (lf 1053955576194228418) (lf 16175145161) (lf 3408225))) (node (node (node (lf 118208171532435) (lf 116560312827956) (lf 118208171532435) (lf 118208171532435)) (lf 102816351084699) (lf 122610110881943) (lf 62129856946257)) (node (node (lf 15235113123) (lf 123159664394326) (lf 15235113123) (lf 15235113123)) (lf 9371806279240076607646) (lf 1826911) (lf 140203773386943)) (node (lf 102816082665643) (lf 113812943986883) (lf 130307766132933) (lf 3440941)) (node (lf 12282405043) (lf 15906611405) (lf 1071986469458493610) (lf 3506535))) (node (node (node (lf 981871590655615122) (lf 123157516910646) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557187741) (lf 14564384969) (lf 141303419314353)) (node (node (lf 125905692598437) (lf 131956428636256) (lf 125905692598437) (lf 125905692598437)) (lf 106115557171377) (lf 140202699612375) (lf 70926084087873)) (node (lf 7315267629) (lf 44535120453701) (lf 131407277777095) (lf 3375425)) (node (lf 101716973740197) (lf 8781650092566125297862) (lf 132507057873101) (lf 3195259))))) (node (node (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (lf 846777897163571364) (lf 12396716465226540220488) (lf 139104127639757)) (node (node (lf 6241361941) (lf 138550679928886) (lf 6241361941) (lf 6241361941)) (lf 139100906021037) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 1026919682362613922) (lf 131956697071716) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 9445602264933595480224) (lf 140202699579551) (lf 17249067249)) (node (lf 12684992683) (lf 99135754527527676485877768) (lf 1071984270166999206) (lf 3547567))) (node (node (node (lf 1695919) (lf 1785946) (lf 1695919) (lf 1695919)) (lf 855785096552530070) (lf 14430134419) (lf 69826572574823)) (node (node (lf 12819112095) (lf 117660629778496) (lf 12819112095) (lf 12819112095)) (lf 35738356211759) (lf 1810525) (lf 1024107)) (node (lf 127005875314855) (lf 46734143692867) (lf 123710025212065) (lf 3449251)) (node (lf 11879702699) (lf 8560262142083443769480) (lf 128108608659657) (lf 3490133))) (node (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (lf 12953526441) (lf 990910679573217428) (lf 131407411994799)) (node (node (lf 123158188531868) (lf 138551887888456) (lf 123158188531868) (lf 123158188531868)) (lf 105015911309471) (lf 139103053766861) (lf 139104127525053)) (node (lf 101716168335497) (lf 125908377247941) (lf 15772442787) (lf 3260687)) (node (lf 97318524526761) (lf 6241755205) (lf 13355938164705535279146) (lf 3539297))) (node (node (node (lf 117659959222418) (lf 126455917625396) (lf 117659959222418) (lf 117659959222418)) (lf 855786745484361882) (lf 972895731106496662) (lf 111225898279995991999184976)) (node (node (lf 29140078370853) (lf 138552827412566) (lf 29140078370853) (lf 29140078370853)) (lf 96718788228421268288241712) (lf 53332690001951) (lf 140203706269886)) (node (lf 102816082649251) (lf 127008023060679) (lf 1044961022799544484) (lf 3506485)) (node (lf 12282388643) (lf 7449862223) (lf 68727060930667) (lf 3285391)))) (node (node (node (node (lf 17717067785) (lf 3383707) (lf 17717067785) (lf 17717067785)) (lf 846777897163456660) (lf 123709085556937) (lf 139104396091565)) (node (node (lf 14832345243) (lf 116560715481146) (lf 14832345243) (lf 14832345243)) (lf 139101174472877) (lf 121510733439179) (lf 1728691)) (node (node (lf 25841275035683) (lf 131956831289446) (lf 25841275035683) (lf 25841275035683)) (lf 5033730115) (lf 9371954918371161129118) (lf 17249050849)) (node (lf 15906250925) (lf 128107132035271) (lf 1908841) (lf 3408201))) (node (node (node (lf 12013707411) (lf 1917034) (lf 12013707411) (lf 12013707411)) (lf 1515577) (lf 1744981) (lf 69826438291503)) (node (node (lf 14966579355) (lf 128655746220096) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 68725987057749) (lf 1040475)) (node (lf 127005875364007) (lf 55531042054213) (lf 9445746397716005191840) (lf 3383707)) (node (lf 11745452199) (lf 120410416455883) (lf 15638257865) (lf 3424599))) (node (node (node (lf 116560313360530) (lf 131952670539816) (lf 116560313360530) (lf 116560313360530)) (lf 105016045559979) (lf 1761367) (lf 140203773452463)) (node (node (lf 11476967587) (lf 125358553464916) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 139103053717709) (lf 139104060407996)) (node (lf 6789194545579406164104) (lf 1026937276964839618) (lf 1603340847951945796) (lf 3375401)) (node (lf 106114751766697) (lf 14832738507) (lf 130307900137643) (lf 3457381))) (node (node (node (lf 102814874558611) (lf 139650057355316) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977645) (lf 53332287348821) (lf 132507192107241)) (node (node (lf 95119098552483) (lf 126458467762266) (lf 95119098552483) (lf 95119098552483)) (lf 96718788228420168508112928) (lf 123710025195727) (lf 70927023841345)) (node (lf 837765199746654370) (lf 127008023109831) (lf 57731273252903) (lf 3424567)) (node (lf 6863008549520194945170) (lf 16040730831) (lf 62129722662957) (lf 3457393)))) (node (node (node (node (lf 147339658756124) (lf 1376296) (lf 147339658756124) (lf 147339658756124)) (lf 1396146674501730326) (lf 1080987069898670284) (lf 9298240007368016167084)) (node (node (lf 12684861589) (lf 125356808634426) (lf 12684861589) (lf 12684861589)) (lf 7084401006900703232156) (lf 122610245066907) (lf 17248755897)) (node (node (lf 56628003266595) (lf 138554169589866) (lf 56628003266595) (lf 56628003266595)) (lf 15235326147) (lf 53332689952801) (lf 17248952513)) (node (lf 8707709976289488486564) (lf 128107132035269) (lf 62129454243913) (lf 3195211))) (node (node (node (lf 12013756563) (lf 98967321215016) (lf 12013756563) (lf 12013756563)) (lf 35737953542185) (lf 1531272257522401300) (lf 132507192090799)) (node (node (lf 8191210140627843104918) (lf 116561655005256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405487) (lf 105181121531399715726917660) (lf 745531)) (node (lf 1035927981531660455) (lf 117111478853827) (lf 15504023779) (lf 3178765)) (node (lf 16040452263) (lf 129207314800843) (lf 132506789388489) (lf 3342685))) (node (node (node (lf 47832447049751) (lf 102266661453876) (lf 47832447049751) (lf 47832447049751)) (lf 105015911276715) (lf 122610110882003) (lf 9372026984762365821102)) (node (node (lf 12013854883) (lf 138552693194836) (lf 12013854883) (lf 12013854883)) (lf 9371810785588751548574) (lf 9298167940976811344028) (lf 141304358887647)) (node (lf 8560118009301034123400) (lf 56630687899719) (lf 128108474425541) (lf 3522857)) (node (lf 1080961229026328744) (lf 15906513101) (lf 129207851638955) (lf 3408231))) (node (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (lf 95509714830349899919622172) (lf 119311441764553) (lf 141303419363505)) (node (node (lf 125905692565667) (lf 125359358771296) (lf 125905692565667) (lf 125905692565667)) (lf 106115691389105) (lf 140202833862863) (lf 70926889525345)) (node (lf 1417261) (lf 1035945575865450695) (lf 1612345848116068390) (lf 3178813)) (node (lf 1387141674337476628) (lf 14966972615) (lf 110016824868412175078228012) (lf 3449251)))) (node (node (node (node (lf 13691617436) (lf 1572928) (lf 13691617436) (lf 13691617436)) (lf 105015642841239) (lf 14295916739) (lf 9298240007367613317292)) (node (node (lf 1302559) (lf 138550948364346) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 999920078253867162) (lf 17181638840)) (node (node (lf 100616656707747) (lf 139654889193596) (lf 100616656707747) (lf 100616656707747)) (lf 14161633475) (lf 106390194929471084095537184) (lf 3187075)) (node (lf 3154468903) (lf 8560262142083443769540) (lf 62129454227497) (lf 3375445))) (node (node (node (lf 46732801122323) (lf 109962437656616) (lf 46732801122323) (lf 46732801122323)) (lf 12416639145) (lf 121510599237781) (lf 140203907735759)) (node (node (lf 105563922088092) (lf 125357748158536) (lf 105563922088092) (lf 105563922088092)) (lf 140200686117047) (lf 123709890977949) (lf 14020102025498287898684)) (node (lf 89464347826477860678582280) (lf 125908377182403) (lf 15772475619) (lf 3326221)) (node (lf 62125695688745) (lf 1679437) (lf 16175145129) (lf 3440993))) (node (node (node (lf 118209782145171) (lf 117659824472116) (lf 118209782145171) (lf 118209782145171)) (lf 855787295844221098) (lf 122609976631447) (lf 62129856946225)) (node (node (lf 8338730055520019054755) (lf 125358687682646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1581121) (lf 53332690034775) (lf 140754603065566)) (node (lf 129204361732267) (lf 118210990497987) (lf 128108474179749) (lf 3375413)) (node (lf 12550840499) (lf 8707854109071898132676) (lf 1062978719843958954) (lf 3539303))) (node (node (node (lf 981886983818403986) (lf 125356540198966) (lf 981886983818403986) (lf 981886983818403986)) (lf 139101174472891) (lf 15101272277) (lf 9445818464107210014928)) (node (node (lf 125906229469349) (lf 138553498501216) (lf 125906229469349) (lf 125906229469349)) (lf 106115557171361) (lf 122610245099679) (lf 17249067261)) (node (lf 7315234853) (lf 48933166964805) (lf 131407277777063) (lf 3408193)) (node (lf 101716973740181) (lf 1712209) (lf 132507057873069) (lf 3219847))))) (node (node (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (lf 846777897163571348) (lf 114912858317001) (lf 139104127639725)) (node (node (lf 10805813403) (lf 139650191573046) (lf 10805813403) (lf 10805813403)) (lf 139100906021021) (lf 122610379350227) (lf 9445818463007429755056)) (node (node (lf 1026919682631049378) (lf 138553766936676) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 9445602264933327044768) (lf 9371954918371161194702) (lf 17249067233)) (node (lf 15906218155) (lf 128106595147973) (lf 1044962122311188646) (lf 3227973))) (node (node (node (lf 13825851550) (lf 1835104) (lf 13825851550) (lf 13825851550)) (lf 828762948696850582) (lf 14698569923) (lf 62129856897103)) (node (node (lf 14966595743) (lf 123158187999296) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 53332555817045) (lf 1024091)) (node (lf 100617059360931) (lf 46734412128323) (lf 123709890961617) (lf 3482023)) (node (lf 11879702695) (lf 8560262142083443753096) (lf 128108608659625) (lf 3539285))) (node (node (node (lf 117110136348821) (lf 125355600674856) (lf 117110136348821) (lf 117110136348821)) (lf 864792845495992488) (lf 972894631594852500) (lf 140203773485263)) (node (node (lf 2886000675) (lf 139651399532616) (lf 2886000675) (lf 2886000675)) (lf 140200551866551) (lf 139103053766813) (lf 140754468831452)) (node (lf 101716705222821) (lf 954875284611965122) (lf 8634112179769926238370) (lf 3211543)) (node (lf 106114751783085) (lf 7315497029) (lf 131407546245323) (lf 3375461))) (node (node (node (lf 117659959279767) (lf 128654940913716) (lf 117659959279767) (lf 117659959279767)) (lf 1548349) (lf 999917878962077846) (lf 111225898279995991999184944)) (node (node (lf 55528357437477) (lf 139652339056726) (lf 55528357437477) (lf 55528357437477)) (lf 96718788228421268288241696) (lf 69825364451415) (lf 2105473)) (node (lf 129204361715875) (lf 118211393151171) (lf 1062975421309026468) (lf 3522869)) (node (lf 12282388627) (lf 14027448523) (lf 68726792478821) (lf 3375473)))) (node (node (node (node (lf 17717329929) (lf 3441023) (lf 17717329929) (lf 17717329929)) (lf 1499191) (lf 132505178579145) (lf 139104127590605)) (node (node (lf 10805813397) (lf 117660227125306) (lf 10805813397) (lf 10805813397)) (lf 139101174472861) (lf 121510733439131) (lf 15168323762)) (node (node (lf 56627600613411) (lf 138553901154406) (lf 56627600613411) (lf 56627600613411)) (lf 13356277955) (lf 9371954918370892693662) (lf 17249050817)) (node (lf 12684992677) (lf 128107668906183) (lf 62129454243941) (lf 3424585))) (node (node (node (lf 10403111059) (lf 1966192) (lf 10403111059) (lf 10403111059)) (lf 35737953558581) (lf 51132995510293) (lf 132507192090855)) (node (node (lf 12819095703) (lf 131954281152576) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 53332555767837) (lf 1040443)) (node (lf 819750800968704162) (lf 55531042086981) (lf 9445746397716005126304) (lf 3178761)) (node (lf 12819226795) (lf 120410282221763) (lf 15638257833) (lf 3473751))) (node (node (node (lf 116560313417877) (lf 138549740404776) (lf 116560313417877) (lf 116560313417877)) (lf 105016045559963) (lf 1540282755513507910) (lf 9372026984762366017742)) (node (node (lf 12013838499) (lf 126458065109076) (lf 12013838499) (lf 12013838499)) (lf 140200551833759) (lf 139103053717661) (lf 1153060608667254972)) (node (lf 8560118009301034123428) (lf 1026937276964864197) (lf 1603340847951945764) (lf 3408169)) (node (lf 132503030833321) (lf 15906480331) (lf 131407411962059) (lf 3506533))) (node (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 35738221977629) (lf 48934106603593) (lf 132507192107217)) (node (node (lf 99517145063587) (lf 128657491050586) (lf 99517145063587) (lf 99517145063587)) (lf 106115691421881) (lf 140202833862875) (lf 70927023743073)) (node (lf 1053937981860438178) (lf 963883583378350274) (lf 61029808136231) (lf 3473719)) (node (lf 1482805) (lf 13893198023) (lf 68727060930637) (lf 3482023)))) (node (node (node (node (lf 1417373) (lf 1474612) (lf 1417373) (lf 1417373)) (lf 105015777091763) (lf 1080987069898653896) (lf 8855504637150434525356)) (node (node (lf 14832345237) (lf 126456320278586) (lf 14832345237) (lf 14832345237)) (lf 9298023808194401697964) (lf 122610245001371) (lf 15638143161)) (node (node (lf 56628540137507) (lf 139653681234026) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 53332555735073) (lf 17248821441)) (node (lf 1433647) (lf 128107668906181) (lf 62129454243881) (lf 3342667))) (node (node (node (lf 14161240211) (lf 100066832859176) (lf 14161240211) (lf 14161240211)) (lf 101717107974313) (lf 119311307530437) (lf 140203907735783)) (node (node (lf 53330676293663) (lf 117661166649416) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405471) (lf 123709890978005) (lf 13946306041454304903226)) (node (lf 1035927981531652258) (lf 125907571876035) (lf 15772459235) (lf 3195149)) (node (lf 16040583343) (lf 129207314768067) (lf 15638241481) (lf 3318163))) (node (node (node (lf 1252030385236402194) (lf 105565196386356) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 105015911276699) (lf 119311441748167) (lf 9372026984762097385646)) (node (node (lf 15235080355) (lf 139652204838996) (lf 15235080355) (lf 15235080355)) (lf 9371810785588751483038) (lf 9298167940976811278492) (lf 141304358887615)) (node (lf 8560118009301034107016) (lf 56630687883331) (lf 128108474425509) (lf 3195179)) (node (lf 1080969475564880044) (lf 14832738501) (lf 1071986469458690250) (lf 3424615))) (node (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187765) (lf 14564384981) (lf 141303419347177)) (node (node (lf 125906229436579) (lf 126458870415456) (lf 125906229436579) (lf 125906229436579)) (lf 106115691389089) (lf 140202833862815) (lf 70926889525313)) (node (lf 7315234859) (lf 1035945575865442498) (lf 13208364209916567142438) (lf 3277119)) (node (lf 1387139475112755220) (lf 16040714439) (lf 132507057873125) (lf 3162491)))) (node (node (node (node (lf 148439304618014) (lf 1638472) (lf 148439304618014) (lf 148439304618014)) (lf 100617327796375) (lf 14295916691) (lf 1957999)) (node (node (lf 4228112407) (lf 139650460008506) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 999920078253801626) (lf 15571026104)) (node (lf 127004935774371) (lf 15235375299) (lf 106390194929471083827036192) (lf 3195139)) (node (lf 7449468971) (lf 7969930299079227113608) (lf 57731139051561) (lf 3391829))) (node (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 106115288703145) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 123156108132508) (lf 126457259802696) (lf 123156108132508) (lf 123156108132508)) (lf 140200686117039) (lf 121510733455565) (lf 141304224653533)) (node (lf 89464347826477860678565896) (lf 117111747322053) (lf 15504007363) (lf 3162383)) (node (lf 62126769446959) (lf 5167996997) (lf 15638012073) (lf 3473761))) (node (node (node (lf 118209782210711) (lf 119858847760436) (lf 118209782210711) (lf 118209782210711)) (lf 855787295844221082) (lf 122609976533143) (lf 70926084202545)) (node (node (lf 1351717) (lf 126458199326806) (lf 1351717) (lf 1351717)) (lf 35738356260913) (lf 69825498701915) (lf 140754603065534)) (node (lf 102815948431523) (lf 127007083520195) (lf 130307497435301) (lf 3391797)) (node (lf 12148170915) (lf 1695823) (lf 1071985919098699946) (lf 3441003))) (node (node (node (lf 1286173) (lf 126456051843126) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 14564368585) (lf 9445818464107210014896)) (node (node (lf 125906229502117) (lf 139653010145376) (lf 125906229502117) (lf 125906229502117)) (lf 7121298999747529801888) (lf 140202699612367) (lf 141304359002353)) (node (lf 90673421238059478307651620) (lf 40136939708425) (lf 128108608413863) (lf 3440961)) (node (lf 103916265447589) (lf 62128917192783) (lf 139104127639781) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p1804687 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7c02b87450fca1d224e2c431138a154a55ccab9089d2b664bb8210937f163c1968383137e10c256bc6fd0db919ae0e1866a95ab163c2a647a18fea1e82569c6410db92b460f1868e8f971fd43e54acf8e121a72552c2470d3d17562ea84a28f1f1fd43c7478588ea2a923b9c7850ee52b3629b856094c7001c0178a62959717541324ac9806a01e2563c53515852b16003836b00c211a2561c1db0d1d2b062f489c6957f00bc12f4abd8dfe18dc36e4abb889e15c455cc9750f5d2ade1b8800700120c6c55ac1ed0d1d1e063f68780950711c454145578aae1a3a559c6690fdb1fbc3f64ab186aa2abe20183829383106423047a58f4a27040fa4aad8bc6153a215c005001210aa555c2670d912aa6109897904211d0e3a1801e954f1a5c18347c18f861f02552c419125d2a8e003807714c52a8634683b7127e096c2514a9f8bd2153254ec7a90f711f9e40687e69537195c2eb4a9983ba097a54bc7ff0f752a56310857095270a7454886668ed31da43e982110ae60a74548c61f0dbd2a3e53c868e951b03a42a74a17942e1da2545c9a10f392a2623d869e950f044c2b94a8588e62a0e20185188edb1fd43b64a81901e1f5e3fa87d6933b03a40f989b9133929fe29e85d694fb1ec43e1877094f7013c01c4a79800a001c2a3472d86aa0cb4227872d0861285650a843294ef070c3334a75865a10c2539c26703e529c6277852e94df10a403c4a6d847a089a535c2430d3529a6095858a94cf04ac2c34a6589761b2a531c3bb0945298637f86c894bf1bfc36347838a8e1a3a395c72b0f05297631585708e4b1c943e54a5b8df6100c3354a5986aa15d252bc62b0ae51c7e3fe871e8e6f1cdc00f4a5586aa100c33287e7126720344994a53816e0a9c1754a51821615ca39ac7350029271e196854c8e3b271c2a6471b8e3a1c6a527c355089d293640387290865292e1968a498a9a271421849dd8842277214cc31107960d3214bc299002e0a5a523c41b0939291636586c9099e27a2521c03100c12906092815493930a3c4e44a3f87aa0f442b04a3d8c7604a42c24a3b930a0ee251cc6dd0dc20b044cb4a1d86da287230dc3db003a132c30d4a3787ae0d1a51ac05f004d28ce1eb834c944f289c519883d0b3a22f2519c5a10b36211a518c63b0d09289e5138904945b28a43078611145928be514860d0c1628b64ab801d14570a3c3654a298d8e1b241468956944f230c2cf884c944b289445f859f109128962c885931079255e263895694470af43704a2186c6160a50fc19100391e463f78790943b18e42c14a1b831e007250cc631131d285e40687c6935726ac22747ad8fea1eb250ac72d089d1ea640687a8942726843e347778e8a1f943bb4a0d85260a445064a1186aa15c2507c5370d1d2836305801c9417077413b820494131f4c406878a940f01dc251479f8f3e20043dd4a05861e0dc2501c2390d3d280603b826493ff0a2c36547558e561d523a8c7f50ea127a630589e893fb1c943b049fb8c4a15c24efc2b313bd27e60f182c704bd27de28189f58c961b724f9c3650b05273636f89cd0dc127c60d9802693df16a434c49ed84721a723bac75f0ef909d63ba827493d7090434e475f90021d7a3e4c8010f9127a6306801c93cf16ec34c49e58ed220343bd49e3876e12824f0c28304bd277e0f182248ea7076c11c82248e4f1c9c3a949dd89f2276e1da84a293b3184400e49d78b5e2756122869a8fff20043ff438d88f21c1c279853108c6119c21183e90d320e341b849d384821a6a4e8c9350eb9273e1db84a28ecf1cac3b349cd8a0a272e31f802693930a3400e47298e521e924e3c435138b1f343f787a293871e944e0c7c30ec926fe3c689bd90021e7a4ddc2430d3d26e64b487629017203440549b789f611a24dac23b0d3526ce11d869c93630d944d349af8b461a623c9c7290f2526b62ff86c887cb0d6422783e50ae126ae3d687f5101d26a61b28586934f106423a8464934b076c11c822693471d744d0c80d0fa5267e1eb801c933b0cb42a94985879a26124cdc41908ee118a4ccc5650ac60f641a3499787ee26424cac16b0bbd264e08f85af0b0d26460db8026931f1c1436e498d8c4223da4c5c3cf09412626117858f0386044c0748573130f04e43e9880d0e9926161e786c693071a34128849c9303056c130497f85960b24013497d8a761a3a4bdc63d0dfe1b724bcc05500a625ca4bbc76f12eb1fbc3ec4973822e0464494c929000525c616585050dc9031606280b492df097c059849c92db01dc24e496b87e2009a4b4c7270f99259e08982108e5b1cb43d449658b921b5436449638a02258627f802692bf14f4347472d8e5a1e724aec5670ac216e40804937800603ac49b495b88522566213800a92af131400e4955850e24c24a9c287050a00724a8c1e9129f07ac005494d8bb2177c0c983cf0039252e037893092931bf437049478dfa1b1a4a2c3b10039250e32487418c8e009a39bc7410e4300543908736928318842b9471b8e36000a49fc543076e177249ec543127715140054939800624de00a871b0ff21cd249ac80d0ed124ce3e985709263181c302801c925f0d94230492d86b624ae1d983209253007c38f87fd0e81249e3a0801e8e4b1c944014925862a0c442eb4923884610940054921824a161a48fc0890039) (q (ReplayFast.packedGroup 6 0x282a55fc1eb157d2b6627d86e4957b10843474ab78146021c05f4a8f8b721a6a3f3c6650fa71f9c3e9494d8ffe1fa2397c26504ba022c4a64615803e1cfc39746138c26006c30a4037806e2a3a535c2cb1285299e312857294c30824014844c94bf04941114a498b3a29da512c12b0455273600c80170c2d203620d84c10d96291c3f7c49b0326022c4c2801c85ab02bc059899a85a70b5401082d28fb3150453347cd858a265a3dcc4cf099a00723b4c4c909960072341c01900360a52337c0b305ad19b638286988c17100c31085950bca199228dc46d086111361048205086f0254025438d87aa104a1bdc233053e0842171c5bd14d507e65808705139a2c0438289e703f218fc0d486dd09e62c242de81f9035218fc38286dd09e62c044f38b0915f61a0c2f0858d12fe1f3421b8abd071a0b8c43288f7117e27a414986cb148a1294467832d08e62922171c70513ce2c043e681f90c7e06a416686dd09e62c2457d86830bf20b8c44086b110f10b8e38289e716021f344bf81f90c7e06a436e84f316120e3457d86830bf20dec44c82e310710dee38289e716021f344bf81f90c7e06a436e84f316120e3457d86830bf20dec171837d8d6a23ba1bdc5f915f90b8e0fc82bf05c608cc40e42e3822607e40d4863f0e0a1b742798b0113ce2c2457d86830bc2163426d82cd057e008414e87cd086e113410887690ede20343f787c70f721d343ec85750c162b743628a45114617844f4809906a216344f386cb148a129404b885b116a232c171855101be083410586970d1a290c23242e386fa0dec1bf851b0a320b8c09e460b8d62153419688b8871b16cc47586b5112907e65808abd0e0a279c013850505820b3c05280af0dba0e3433781f90c1619b42d988288cdb1c1421b866d0d36091c5798afe8cdb1a242de869b0486218c491860901e2158a305cb01004e14143828a1912fe10dc30585bd0d36090c43386b310a9182e58080270a0a2af4057870513ce07e4211837108ce11ac4cd80a5071a0b3c160897f10421c144f38abd0f9a2c0401385050dba286452f8ab7144a04d434686890cde182c3368a610132134c00d892302e22b6406e460b944a1c1434d82470c162bfe53086870522074a305c6c50c16134c04b820b15b3037c4e2832d11821acc4454a5f8e0a297a55bc705094a297e52f86cb0cda1a6c506824683f31c1428286dd0c3e02bc50c82cf05822c044bf829d0f9a2af44f38ab708d20d441b8831b0d1e2bfc53081f90d3616342de882b15fa206440e823315b12bfe30f86090cda1a6c116824315fe289457e881915b220aa57fc87d120222f4423859915b3044c56c85708f9b2c0438284fb08421b8436e8a190c7e009c05580af093a128c23484c5161910de5808705139a2af43e68b010e0a279c4bf843714c22bce3048828957b2c043828637157a27bc2d486df0a0a11644f885888f9b2c043828aff08ee2bcc3e64aff96021c144f38aff0bc22984579843695ff2c043828aff15e72bcc587c63f16070b2436f4aff8e0a279c3e6843708d61b2c2528afe9603140c4bd4aff90422bfc40f859110552bfe524832d103d2be62828503004d1f3638289e7086e298430485f90bc21b2c25286990b1a16f433686dd0dbe13ec27985030a0a291401382bf059a2be457e8aff01d2153c3e687ef0f462c0413488a3114e29d44504b01911a222c4498a7588e629d257cc895115209a458049e788f6279a21bcb030c7e18f43188705086e2be427d8421098a1b8401380ab015e128c2348b0d862e0eea57cc43701321c14581863d0c7e18dc57c801b004e141437080a5015e0e344cd84d295f310dc04c8b030c7e18f40f7829515f22c2e2828026960f16cc2b44af98e0a18f431f86e10582009a21bcb03086e297a578c2cf0dc110de3048437105218dc578882a8cdf19bc57c4b038e0a1b7436f84f30a06141457b8b030d361a6423d8b07047a0b440d48b098cfe1a143058412960f07bc582824696071c1436f86dd0a06141457b84f309f616342d985bb0b7a2bec5818b05859a009a581c26705a206a434185e10bf22c0657f89030d6223aa57fcafd137208d4118887095fb210c358884a95c310645704afb8cf22be620983d30d8d2bde15f802695e7009c4bf8af295eb009c1678af38a0a1b82578c6ff14be19b434d822d0ce21784133881f0b220cb44ce854d0f8e1f3440687ef0ec607cc06f8815002608f40a8881902161da221bc705086e208452f866d0d3211dc41149b981d226e45464ab7956e11a256fc00700122ad221bc63115be10dc4688a5f13d20a1c359888c95df127424f831d077510de318863d086e297c571860b0836112457489e915cf022c25044378c3e18dc3188a5f15c610dc225882b08fa11fc23589e9050e2b9c47786b311212b9e57783550b222aec26e86b111f110de30f86370c62297c305866d0bc2099c382832313d20a1c21b8aed15ce1a6239fc7f90e7d2b9e573847f15df1ac44604437864607bc34c869b08fe10dc1168349000e002418a868f03da08f44248a2501d215344dcc9b903e52bb61aa8aeb8b222b92574c31107752b9e23f88b895cb15c4509854c95c702544f44adf8c62240c52f89e9050e1acc44a4add94be1b2c56e8adf13d2106404a8ae188ee111256fca0d10b92b76506885a95b7) (ReplayFast.packedGroup 6 0xf3400e493781c624da5e1c53d178530e611c8222986f02a40304c358a7e15040054c33824a08f40a94b6f8d162dba618c46507ea2812617c3f7140930b6191844298571c5c4d94c2983260a52613c387061e0d22612c41b096e1112556c59d01d22ab2611c717173f12045cf49d98c1e2762610c32b07051e6e00a879a8aa30cbc2f58550983f16a434f4bef804e002c0f28bee983b17b4333410f821e15ca60dc31118330f2c1a4473397da1122391c7330e45305e6078382982b106c26084449827100c41e4c118ac6159c2db834693fb27f40fa4c0f8f521e2a606c7f70d1d302e2d1869e925f11ec4974b9d84d22e725b1cb6309413026387881c980f2b845f68a4697eb2fd424d4c058bee1582601c56718031fe42ee4bff8852079c3474bfd83ca2fee2a2868e97f302b401c4bf797da12825fac0ad09412fce1db800a97e304b42c54bef824e088a5f6c089005601225f5c5ff0d992fa62ff856681430284270892697cf164c2a94be58d1616125f1c03d08650c9e39f8327124d0a3e26086c70d96106c14787ee97c31b2c364861112ad0c9e39a83270e3d2f7e2718450931b263447d4bdd8a6e158a5edc6af10652f66515893114511e963d2843297af11a45eac4f9004d066e0cd81a302710c9e193843097a708ec40c4a2b898e28aa072c0e503e52f4623d83a6979f15140b085d8979b09a405b82e6979700fc0fa4bc98a6e180c2b34bc58bd61004332455181d21542147c28f139226141ec84a1178a11223f7c6cb0d8e1fbc24e4ae792621b22406c4c10d961b1c0c9841b101a2b9c2ff860f003a022c04a84a108922f1e1f88ae895cf130436586c70326106c4068ae7012a00744c284a1178b00ac5b14ae78326106c2608445089211fc1ec8349003a0c445734bc38c5e160a5e0c4af09561c825dfc5e10d912ef636486cb099e24c25ddc4770d312ee62dd891a976f04440878928976b15942b08191020128ee2ff8a3b0f721b1a5d9c11314ad2ec64898403118128ee30885370d92063c0c285670bb2177419e83f314752ebe3cf8430975b1b1c364898517512eae29b85ff0d8e1b242b083d7175302642694ba789061a625d2c44f153a2a0a5d1cba3119611bc45d4ba388da11c445a4ba186aa2aea5cfc5b70d312e760e1823505c92e6e2d185b7117d0abe157821297330fdc1b74b978a6a168c2c14b95883a0cf41904b938d1608925c8c5a90d352e3e1678026971b2e34410478983861fca001c33100061e225c6c82308da209a5c5c98506420f641eb86c6971312942f086c6937312ac197843091d309a44dc48d98d5e1ab444844e79712236447484e711b5236626f84e311b12e2647f88e709ba23ca0aec15d0bb52e1e223830f08c92e161f583f507492e0e0b5872e970310041ff873696ff1a944164b7d9102179c43e4b7b814e02fa5bcc1b1036a03725bbc1290b152dd60b58b170bb12dce58b85d696e300941f88b6f8bbe1fec0b64b6d8d521a9444c4b6b905e20ac305881e96d302c40334b6787ea0dda5b2c6a70d4a23ba151c2a3055e21c25b0cb61122e179c4844b63815a01e25b0c54d12112d7e2f3854c96972d2c48985e71209141e28383f90a1a008405886570af611925aec3f90cae2d6e010850e8a1715140ef868e8a0f142c011850696b31aa4351889e96af02c40314b5588a229f410a4b53866a0e7a5a8c53f0b0526364c688f8969f077c34780d104092d3640a823310312d2e2f285e912052d26223809708852d1e0f0841f0d1d2cde25f8b36968b01741124b438d4e1aa44484b3f86220ce459f4ac5800a07845624b41803201e259fc5d70ff618723fcc0cd0ff12cf62c78848966f122426187fb00392b1602289fb8412081c0c7810293cb11fc2d6869e937308d44cec0e903e51fde0f287f690030edc19047fd8b6e1a7a3fdc5d7030e177a3fcc18302011fde0f3800a8fe70a7c119811304221f964f282e48f8708cc089800f02791ec6073854e8f2b164c4dc477988462b12396c46f0e591d6e2c789fa8eaf069459b40158ef20052001c7790005007e3f2801e8e671fcc39946b78ffa1ada3a5c7fd0f291d163fe87568e731fe439c40c99002032239ec7c30f611ade3fd86b68e731fdc35b417f8eb605fa064c74b0191007e3a2801e802b1cf400a47238e720052001c723000526562a2899485631894158459f8b3e2672525c591149500de01a803694c710a45314ac18b2a2b02551c429154528be3898a2e8c171bd43054a678b1e299a59dc5b913a928960f28a2493c307744f04a8d8b262a3251ec5411479264e2a08992951316dc5444b098e1e2c22505c24114152b7611f8adc95d30f2c5744b398b721a7a59bc18103ad2cd60f18a5e9667026426c8b3180360a6a597c3b509352cb613e8a6496570ed42eb4b2987f20fac3424b278cfe0fb43434b25876a14f432185d69647256c24d4b21876a0fea58fc30f0b0d1fd62e684a08ec31fd43b04b1d810e0c0a58dc08d04bd2c66056825e962f17ec2fe801c962b058c12e473f8e7e007a589c18702dd1ede27986e08e7700543db873a80e301c40054b118ffe1eaa586c09300391c7e38f80028f0f1fcc3c34b0984fa1b22580c0d501a6097257fc18304b91dde08b85728563189c314801f0eee0ac257ec16b04b92bee1fc802695e70d742324add81fa))) (q (ReplayFast.packedGroup 6 0xf261f383c90829360e14c84a3093602341eb84d89b0304841114d7f812a0a6a6bec23d04ca034c0984d7b816207c26bcc2cd1ae135de16082cb116209a444e4d758a0635ce32386dc9ae3192436f4d6f88da163c1aa832d0806305c5274d35836e194a68cc3a3074a0f441a64cb985822bda623c0af132d2c161678b0483e306d4013417d83e205f20cec5e903392d162f18c468757150c1d546518b1e32e2327c1e71689135632780250ca11346268801909a934362cd8d18988308d46204c478de2311a1d5c3ab1a1930fe0f18c3e89670c542594b87883a2e1a698c6f71a6132ae11a8caa81cb08d407245518b3a15425b8c3f916e131a62ca8c6896ef15045bb4d058a8a34123d8c6410f6130f60f18c3c972b14e45ca4d1187de34d22acc5591a2132de0668cb6986f00bc61b4a219442009a657c02f195d35b613e86ca9ad712b428d4d69800a03dc2264d67845e07ca6b2c31308320d1a499c355070624cc3c54d6383d21a3a6b0c70f0d8d357e0f182c7044529860ed844d14c2001464e4d5d8df205ea6adcae10052266a6acc0d5025d355e06681029aab0a0c3664d5382d617624dbc421136d35464de84309a9f047411142e7816e0a9c1734d4d85721b7a6a5c44b088a10741a449eb93d601226a4c9b300c1351e54086d29a8b1a541124d4398b231441d24d418e62003a69fc10901b934f60ed8c389a7710845684bdf88da2f7a69cc2330b26044c2b98d378fba1dcc6394d35862e0dc2699c4250d1d2cfe2fc86c68347068c49344b3867a2cfa195c4b3065610c2663c1bf198d34c62f881c10ccd34be16c80d304c934b6213868e92db10a44b64d2b8096082a694c3b7093524862d3892095272a4c1724d2783860bb2692c3130d1d348e18d837085d319741744d2186360dda3cdc07704c50206040879b0809347e34a81549a3b0c541a649c78b36271a68dc07709413466201832d0cca310c2a64d17895a11cc5254d15862a0d22689c7c90f55344618a8cc2837b2c04097410d837a043409e4d0f874a31441d34d0d8c020cec2eb83f70641342e2de8d09847a1a6a683c28303ba097260cc925183105f635287ff137a12b42188be3007e05f435e4c9d844e32741124d0582d6177267ec209040a025467e4d0383ba0814680c27f0502007267fc1df0a76082410285630aca02541ec8cfd8326007267dc2c90c921b9267cc243002133de037809a99eb120c679c0110741271e2f189c699df10646774cf18a76159a677c477088533b61ed80990039132e67584cb0ed227a414286c899d71b2c363828713d133a649882930d95339e091858499cb0b0437047038e06338e32682bf0dbd338629c853b0015337e3c289b119bb02c40304cdb83be1f8e0f0800a8be716142c1835f0256002a0bec17d01ce0f1c00a87e30be53366022804700f5317e20d8c5f148d335e236803f199e1e7c219441f883e10740054cd580662d5a669c22f0421334620084ab065d333e05c84af0a3933363468223044e02bc03143e9874e0fa41d14ccb812a0122664c83510ca214c434885710aa21843f9c1c30df61fca663c1c10e6d0c2e185844e998b02640468260833b08c40ce4cc387b20d22660c3cf077532fe1e583b8997b062c0eb4cbb811601e265cc5e90a9d32de0c1816c976f023c1824939812602fa49bc08d00f51ec629e858a89d3081c105824302050ab627482ad0da50cbe271851883371c04363417b84e21af2073c32f065224da070c0e701c204440bd40e18a9e1ec4070417b976e249c09c817b0e410446088819b0ae5039e07380e181c224e265ac53d0c8a31d2659c6410dbd32c637f86de995f02a40314cad8fda2922655c2690f2932a602f822a991f04c40da8c8e994f11f4383869c994b13742284ca3895a10c2619c5af1865328624d83f90bad327e32384ff0dc919ce37286730dc132760d981308efb06d409841a18ffe1df20ccc1a103320b925f4c53717d1326e38289ee99330a0c1054c978e1627ba64ac1c31927100c33440e584da03922d5c5ab0b09324637e829a8e4705a4132400d8e460032647c1ad0bb132360db82d8991705a41648264979708bc1538055042509be1378bca991316bc34f4c878d3a1a642dc8246990b1c542dd86a0990704bc2c54c81835a05ba63fc41b089131f610989d103e90c3618683a88a5b0bdc2964bcd83560752150c2a1179931ee38086dc87870f041e1843098f313bc3704c77807a07d263ac1690bb131ce154821098e302cc056826098df13d44bd4c6d8e2e27aa635c15302ae069c0eb4c6986aa2a52620c0e90b3a070c620877f05c92a765278a9d1509319e19680e9138931962d6836e98c70ae438486e098c316fc34f4c5f87e2128262ec6fb1505316e3018601003931662dd83a687d30c641f4837692530d5c1ac892898af0a44149801c933f1b2436382910526267a50dc6c90d8e158c04c8a1a98ab203426086cb0d8e0a1414383d90039314e03784a098a30c3c1bb4c4f811a098a158c25f030a09920cec58f151a1e5408987c704e2268449a8573042a084404f82b0818f06740638158989b2a6413181af1625312e07e8562985b1a24616854c989307a40054c478b3a188c2a68c459492310e3e487e898831f2c2a740a7814e02f261fc239134a088c01482c500c530f6163825c9877) (q (ReplayFast.packedGroup 6 0x1bd447f4e0192361bb4457437386e6239a33bc6a30d4a245a1b9c8ff1ad6235a16fcd0509aa0fea060c0c10aba14ec05281e900120d1c1b983cb1a0a127c26a82590afa0372060c53b03d22af2052c1e9004a002416384ff014a14ec2db855d0b4616e43478135083603741a382590796127a052c4ff1c020ae40f48005014a317c20d8259049e01bc24d868f075a0fcc0688d150dba16fc33b40a5801213fc70082b9058e07a40128023064616341a68299069600641e88d050936127c72f83970b5a16fc344842104b21b5c05281350182037406f8831171a399c16f8cad8dee1bd445342df9696187c73388211cd20b7c21886a50f4622b44258cad12050b7e25682df11ea229c5248c4317cd39a6352890a9ccf241446988fb095a2712732c6a511c1380673183ad1c01398e24f824f0d9915fe4398883110221fc305887a86e7157429d81e900120d1c1e583d1093e0fec12c83730afe0372730c6a50a9a240a72fc49b08360d341a583d1070e0fea295c287003902960db8e2f0a5614a405286d7004e13541da8d049cbb0e4c1e8834696e700741d88b729cb707742ec85fb162e36d66808db49cb306cc16c4e5781d208d409d4d29884e34a272ac6890a6a119423183f51a45394e148860d0d9132660ee8c98977317844848299069a175c1e88917074a178c5dc4e518836317c57484a09c9f130420d8be10d8e17fc4ec808b012a317c2508ae90891393632086e499b7336c3474e4b8d160822724c5350b06162c2d3812e9c8f109402d84689c8b14d42d380f11331003605c800c9c8714d42d385849c4b0d947124e038a6a380a720caad0bc631126d9c0ad03c60994088818502dd32c631f8cb088eb11d46d94e3f817e0c1a71ec013029938ee2238b49009116c62d88dec9c73036c5894e21804e0d9c7104ded8c9637b22d5c6370b5538de1b5800a99530b3c6544e3585860b1401349218a6a2482719c2b304bd38c602e8c349c5f0fe405989909c3f076c11b8e1e85130a2405f4e2d82aa054c0c481d69c57191c3724e2983b608dc6c04e278a7e002a0eac18903a938962d885889c4704b41668222990b192c6424e2195f2108c2344c21858e1b92586c0d5019e054255bc3db0e1e2c341828093003a061c130825d156e028c0f584bb00f52c361ed818d003a0234662825f034a07a40ea85f902dd0c0e12283010606073458643c38786308270fc125044d19de0128023003a01ec1da867703b2184c0ca46778cf619dc0ca4945928a127270ec41b148e251624d806f1289386e214800a8eeb0b943ba81f29c3308f400849c188ee270258ac2851629029e29980a70a51385e35986b111213856666811d0015384e23f85bb0cd93846253832d175e366a707c18502e138361668db89c1703bc1024a0d8d9628343634b998b0a2e642c3416782ce009a704c1870d91381e32686de9c0b098c055807a84f709ec13c801c9c0716945104e0192a61b326ffc689132a17644aa8193079e18726fec2850f71132e38884ca9bf70acc1114df980f6007405582851bef057c12e4df58dbe1b840d88afa9ba309646e84df38c6618d4013493784c6097405589369be3097412f81631bdf01bc00e4ded86c616226f5c5f90bb537a626184bf0039379e62b86c90322082a2f3c5e71495379636f81f1045533f607e8c4b0aca0f6467e4cf392360aa44574a958552084a4bbca9512ee084a623c4f30f6e1b74165899708c2119c21280609633064c0c8820c94e316b4679457592621762254c287050a093c00e89570762127a16fc4a9095a210c538884484eb089c2c38c470b0908561f98421094626dc24d81f7811a362a0bcc02900c104460598b18810708c4089859301d2154c3e387d1134224d43aa87670ae615d41088215022204e40f981f707c6027c0bc82df01061cfc13a4de38d16161c5a881b5025d305e60b84529a8f11c45274a818da62a042b94a678c4a351c5334de18de2377e15486d29bbb256c478c8f1123a1a9c47948f18d461ab44784dd792321a8c48d4dcf99d2375c2ff86c51262181c04680971b9e07741318ddb82d613a26e7cdcf1035376637d888882db17742eb81b102d902d603280b49baf373c3648283103530760e08c1c9ba7175c6e985da9bab090c2264dd38a8a37460d7816c9b9f33a46e58dcd8d6a20926e5c4c5098e315c5734ce999d21b1a6e4c70f17b1371e3ed873d08e2138c5274dc5822616642ba4bf98d161a240588bf89b870fbc18b83b89b8316bc2c249a98b6226a26dfc05d045536f60788b789b77001c0314db98c9a1b926c5c0a91b1536de06f81949b6b01bc1314db386c211826d8c0b31b4136be1f28aa89b5b09cc0e082e49b5718f436e4da9815e00e26d3c501004d369623d8d109b4711e42304aeb865a2baa6d0c4ed004d350e3158d38990b193401344118822321412280111a85367e1db836e98b316ec2088481190a14a4122801118b20e941878a3295db0cb45764d9d879a0eea6cdc46d09ba14626ccc89b112a20e444b819d10dd365e44a80e9107136561178235106d09ae42b885504d633226c9c0af05a13646251849b011a01e26c7c01709b1363644d85e91129362e01780789b131b8462386dc955f166c1968473155d361e2c8858f118536162b885930b1e21321e4c3c90946126c04683d309b1) (ReplayFast.packedGroup 6 0x1bc19d8eba9ac3009c1f88d1b8852346a179cd6116da1b1c17986cc9d8b30dc2344ec39d72235a296c2f90a593b061e58311068d3aa62318ea91cf53afe47d88f711f221ec74a88449d7b011402182971d77065400e4d619ac23a2a700c6af12391ba670086e90dee22ca75cc8c708de239a748c917118e246c473891106aa188455d4d618b4a15540528d61067a106c728868f006a002a6b0ce911ac13ade45288a1115631a44574eb580462ba47434eb38d4a219a757c6ab115935860528d6112b6127424d80ab15d239ce01282d09ac316942ae8555014a0b3c6b0842708523ac4739849e9ac31a3c24e849b006a3ac22d2c5a51d5e0294728807704ae106c6b04eb18622002a757c5a51cc62db472886c71cda1a4460a4ead83b608226cbcd9710a92b961aa8ae49d5700a40054ea980ba3a9e1b3800a9d4b01740054ea3861e0dba750c10503293a7e460890b1a8e2382641c5af19053a7623988da9d37256c2508e9980ee002a74bc2570d1d3a5608989408b4b1694749c299014a256c250807704ae358600583150d1d169614c8e87014a16947498e951ac20b5a74ac2991d0e3a3a749c2991d0e25f414c8e8f804e14ce27f8b2285e30bc429945a5853202944ad84a116da00842d285ad006e32ec3664e8b9d161abc35588989d17227c35989169cdb00ac7454e67923222c437d88fc968300bc03149ed9cce247448c86ef11f916961a5834f000e2d020b8c387061e0d2a052c0a50b4a398c01389ed02e202942d28e63004e0b247368e508b6b247448c86f1116105c605285a51cc6009c0d781b70b6a14ec2ae85d915d239440b8808b0d9a2db2656ccad105d116622c836e9cc702cc0558a4696c3070c4544b4b9696398c48345b58b6a27b62a28c6c8b6b00842d2841b0012001472880791d16006474483488b4b029400489ed16c214ec2ae897f1d1e009c03a80b3093e2ba41d8816b068e17642d285b50cad3a3e0f481b31cbf059406e4d3f8596009a5b0c9ed03d202940048323069a0a641a5801b1a0a0e1c5b080b3004e27c40b282c90b7e39ac6aa8e5f1a7d1ba63748e009cc724542f189189cbf1a24366824f09412d86682858d1cc6127c03a8027036e0b241618b770b7e16ec72f8851123a244448b891b110e2d8408987c7134225025b1c8d110ea228c46688d3119e20fc3118d3893db002400289ed0d1215541a6829900322d8c24d49ed814a3a3c2db89ec98db06dc0d785d893db0294747839700120d3414c8e87003205c400d8005004e01e40db849f0bae3a4c25084210a1e16fc0848c6d05a627b4386897c9d27001403c849f1d231b643638b6d96da227435989149d1f00241a583470a76157400c83cb02e305c4743c0b30156127a0b8c005004e27c403c81af09421a3406e40a5814a05c474383970046106c0028c5f1d161112746cb5917b62272745c08900f13a1e0528e8702e23a347454a5d8b1a2972746c41b0046009416d853b1d1929765ed888b113e223c44b889911260d546e38a5c9d1b07943474e8b804602940b88009000a0d2400c807918bd2966473891114b2231a743c17108360294011800509fe126c62f83f300f202247434e89872e1112743c41b088a1a4436e4e8598d2182e3e9860a9d07219442e886718d2216252bc58b01aa1a3a0b8c00914ae14ec2ae8171075a304273dc42108c105c652b855d0a76029401280230012001473d82db05ae05c4608801900f2127c27c84ed07f2175c6b085b70b662d645dc4e8197b6206a73fc397070e11820b8c1e50aba14ec0128009164a1694095834701ba006c0b84e7b94ae157429d80a50046002400280c11ce701e400c8c1094af02940128023001200141a682990696006400d839700f2030416d82d7093e0fe46e989b30e1e25f65ac8e74818313fc24f40a583d2295c20d897d14ae317c12786cd014a00242dd8349079634140608e6a96bf154c5af8e6f90ce03a44254e5f8d4639ca52bc0a5001216ec2d9834a818313fc31e8e5e814b07a4060841b12fa07a4060841b05be317c12786cd00de096405280051cf613e41f884ed1a0a19dc1cb85bf067e111400e8e6f14ad19de33b8bb89c17090c7054bb9918a2ee448c4e7d8486081273dc0c10836317c127806f04b20024002849b075a0d2400e83970b7e111452b80f3009139e6483890f109e2214041886a9cef247447284e311f939c64288909122221b40ce888696d7246c47184e311f5295e012819503b2282c02442df8a821a3a060c0a503d2002414e858d05be14ec2db855d0b460d1c06083cb09b613e42768d051cd61b34363824d0dce03745c6810b16d620ac41986250da6203c3eb8a570aee2304620c35511c12ee648e88e5122a23f44878dc718d12dae471891b121a244c533862b15752a065b5882c94cf24341aa88c2873704d406e42df814a07a4004829d064616341a682990696006c1e88d05072e0e6c1c385ad0b7e135416f84db1ce21a2433b8e751612355436686c70212099c12686e701ba042c5dc8a8114ce2d16355890294cf299c4558849168a242a540c90d122618ac5404bb98696246c4288909177221b462088b29ceb2474739c6ab122939c668284a11cdb093c7364e6f81a21a3a736c6cd1cd719dc4184e679cce246c37588fa9ccf1ba47334e6991fe235c23688e69ccf)))) (q (q (ReplayFast.packedGroup 6 0xd241eb849a940f13045194783896e28ca33dc49b070e008c57441718a8e036c01380d70c7e1b7c33d81b8814b02941eb81710f06109c188831515f60b6c769855d067a2b445038ed1002e38bc01382d9161213642768e7a8c473b6c312862312153b6e486862b12253b4e0b8878315f6109c16d83150622029476984c1140e39aa769c1710f062bec21382db062a0c4405283d7069e16fc2138a071da239ac5688b09050a0b647698b2f0d1d3b464ab8e6a940f109c7478e7a8f0705c405283d71daa1e0c50385550aba168c2dc8c11083637a4125826a940f1e0c05283d71daa05c41248323184e0d341a4841b098237a41ca85bf0b5a058c76d826b0d16151450383b50922098c6808e351da1281e2ed81b71d760fe4503800a9db70b2416587f38fe6009a3c1c0a507ae05c43c185550aba304420d8c0c9cc32f544e0424b85920ae40ec824a8f0702941eb8ed502e2092425283230b1a0d341a4841b096e11042608de90b7e16b45a587831cd60b1c15c8e79195a398475986a502f622b2730c8030f96398276cc6a512051e0e0ee86db01e61e0a597c1dd165d3b562d985bb06913b4e0d781a903293a5e251808d09b12bee18a8311084e1774636892504b2128c0598afa9d1f0b244b04e7b9d2e128a731c1630bb938be0d4824b84961a3a54fc90912362a7c48e4d7785b20b6e05982da981b25443474b2f83d20412590c0271be60ed42ed47f389fe191c59047e389f639ea36dc1dd1d1d09ae63681630bb217741da865684970954125819482e305c474042178912175c1fc865682e3085c0b8855518da157405283d70db62ad42d985a30b72304420d84b70986130434787f70fc609ac1608b2e84d70b44135881b0d5235dc3f9426b84d621aa36dc4890db6175a106c205041a07840254b2f9592276c0134ab5884e2ad23f1c68f0a161f8a55ac007076e2ad210bc2171d152bde3878a2c94bb297457b88fb0de2229a57bc6ef0de622ba52ec8ff12361bec45946e9897a007217cc0b309f227c401381b70b15085e0b882170012001c37480a5090e155436c84ff0d1e2c140f6899f16d9085e37480a5090e05c42aa82f9096e0d0c21d82170b46297405984f90d1e0dc45978464842f029417c843b02e21ba405984870aaa1b6427f85b90d3a2bdc34782171cc51ba60528c0d000e109c71745b58dd216d2766c23914c13ad604b80990415303605282f9098225f405282f9098605c420d855505b630343478ac909462ba41f980250dba1c241684e839d0621a26ccc915118a23944878c6912312d660db86dc85f305c42ae8555014a0f5c60842f785ee0be429846ed81ba002a2d2c8d311961bec451417182e2029437684890b4a02cc5ac84c11d1a02cc4b04b5987ae28cc68e80091d691bb60528ecd09821bb47464a1996b22272376c0a502e21bb47668335072a0e5c1eb8c271432366416082bf1da5366620d8ed50b7e16b46cc81b70dae0b4434e80ab048e128c28585cf168e002a6cccde9098212dc5e786dd0d26002c5628d99113a22c443582690fe5366613586a91b313b5e01c800a9dab0b3c1668ed38e822c840134ecd853228cc00384271569286650c81709d271aa444a46ed87ae0d3c20d8c1b1d260d22375c6eb11fa1bcc45846eb8dda1bac4534e93800e2ad20b8c0a502e213045b647f3913a23f444288b1121e24643f9884e9cc71a3c7318b47048d398e00581df048d38be1888ab585e2128a16dc02301562ba42514171814a0f5c14c8171146634741a78007084e0e5c1788b6d0976128c0598ab51c5e143c01282d705b61c3c4d94e2f88ca1a3c597c21d14852ad62138009000e1b6427f8b050d920bce62b8ab485e302340558078814b029417982f1165e15546368e2f067a398c7698ece9c5f2cbc2db8ecd05e20bcc7608e2e9d1f34041054b2f9d26398c1788ecd165e358417980a51d923a3a769cd6100153a3e60d8e2e965f3a4c20d82f104920bcc0528323036e0b240d782c318da32d45978e8f0d1601dc1d88c1b04c60e5c68084450086007414285bb0b7e3b4673c8e718d4639c448d4ecf92da002a766c0a505e60bc4765c96d1a52002a749ce9305e138be7178e8e9d7716ec2d686569d1f175c2ed868904b21282597c1b7124a002a178ce8f1cc60bcc178855518da029419e8eb518da2cbc0054e8f85e60bc42aa8c6d014a3a3c0598eb596e2009a747c2f305e215540528d290b6e3062597c429165e009a744c0ab001610a424e4c199d823a3c1a342f185e202941798ebb1cc6106c1c38eb5000e009c62f83f91cda3a2460c4eb5814a0bcc75d8e6308363ad4764c33500153ad660d84a100f2006400b8d1502d9306660c8eb506910e1e20d849b093a306c7368e8885e302941798ebb1cc6106c01281b7035e06a42d2892518320ec40058397070e0e542228e6d008a00a40218a47134e0074764850f0b7e04140ca82f1014e1c3475e42f18e2e0bc2764c045035206bc15f86d90d8e3af42df81049d770a6474385a5004e256c24d8b7107f2347475ac01b1ba53a3e00d816c8b4b06dc0ae8dd285e702942d282f31d1e1b341428287003a0f2c19d8e9a9d1f02942d282f31d1e0cf474c8e509d1f02942d2855d05e63aec75a85b71d823a3c7354ec792da3ac424d4ebb804a06bc0d4895b15d2346c250800b049e) (q (ReplayFast.packedGroup 6 0x96e2ee825b0d1d37be24b894f04bd3666682849704112b2e345849715952bf60f48afc9a4f094c2ee420983d20822679c90f16be2402651c11d0446052c06e4c25893612741e58dee928f220415488ac926701d4132486f87ea0fe42c547cf83d215044378129004d10fe148841b085224cc14c867b1266106c0b8834b0b7e0a6421f842908421a341488249014a0c8c3e789470d721b1c3498ca31dfe3092651c063184b089460bc82b15fe2d1435588671096020c4404aff921221444368083110d251e73587cf883624cc1a585bf0b760d3400d8019087e0a440b880a50646251c63c8109083610a4210868d0d1209242c68b4b00162bfc3498709053630e4580854d1abe1f3c5c68e790e521a946514933883610a414885b71d8219ec20d8421087e16dc2d983230b1a305c36386fd0e1a2e8c61288c11216238448b88f91762188c4994c258d5620ca60bc41b087e0294735841b0b6e16cc21083230b1a31e45f7cba316fe2ac45048d9895ff1b8436f84ff16f2194a21fc5a30b5a0d2a1c1ccf31105046e346868902350a4e48988ad1a4e212a104c16b04c905c614880a503ba0a4c0b883d7088237a46808aff0db505c6149841b052207741c18171072e10fc34b8c1b04121a3c68d80d1001505c614882930836077422280451cbe0a4c20d8445008a002c14882931aaa106c1c18c25014a11145f78e2f183605c460b4c2d83ba1a3a0b8c4db08362fd4222804503ba3c2c27f868f001635542c68d0502e220c45a58829185a1f1c3d486a51d3e209a5f7c045008e2fba72fc2df00153096149847d184a011402380a518f2106c148838317de306c0058d55182d2fbe0ee833f1a0200746fb800a8707077478d4293852628cc2db8a3685270e0c1cb834b0aba0a4405282931a36077434b844c8237009c08d886e87070a4405282931a363554191858d07060d341a580190b7616fc2d68bef00163414778826704ee1fa65a58cad187215344b487c9100a1fa472f884f121e246448a88b10c422922778c1dd04ba03346954e5f8d4a1af441384ad11a130e676c8906982f34147354bcf91be210445288e11a8621da2e9c07509e2127a1c1c291014a0a4c68d8d5503ba16342aa855d0b66168c2dc85b7182200646958bef179e35540ee83231e161a3c72f895b0ba603741c18c168ba7094c0b285d30182369a60bc13501a62de413284950dc90e0e3a9823918720144104810b00762e8c1c1890f123223944628c1711f90e0e5d18e650706233c46588d3116a305e2018355182d0e0e21a879d0f4626843d4879108a6299c77d86a50705397e68d867a97df346c6aa8c79179f19ec735486f9cbe009a33dcd0500150e1e2eb8eed0cad0a4e0ee83cb053234042ae825d15321b6c03b891f02be3ac2148c0a506463c6460c8f1d0d72281c36386cd0d221a4c385870d0e1e099c1488683069a0d2420d8c150cf616fc2d68edb012a0e1c1f8801d052633245ed88951072225c041886e85272fbc5ae850f179e1fdc0588c9c85233c7460c8a070d8e1a443668c5707960a4420d8edb18290a4678e8c19140e1b341498c5707962b2414886c70d263c641a585bf1de21a3c76d8f151c953bc63448ef11d152d6e0128b5a9e4f106c76d84449e4b243c4838919109e22c44428f238c4a34e2790c12d04453bc62d685bb1dda2a6c2eb816d0bba10a475d80231de130662aa8f1d1832106c2608e4f0d9a0d14347869118ae111404a802d009130662db85a30b66155478c8a3718323a2a78fc835150e214a78ecf191d1939b620d8edb1ca22ba40118e6c95373bb46508a9a9e3715543474f199e261bf440686c70d920f5c5198957031e15546084f178d261b7a392c7250a99272e36f850109fe272a756c1db04723ab43478f1581a227ea789c8311e231aa440d4f0f91823a5441e4e9d81d2399e23689c4995b32b47334ba3974622dc74e88c895931a342508bf5159131e63838c789e1b0dc4233437b82260dea785c7e315b20fdc1b84ab1921e239448c88fd15622312651c91511f2328c4684f0988c63c1e1fa83709e0b10a40934f03805e002a446c89d112612b44464eff81623bfa780c2a911113bfe054849e814713c424f80a30a5d32861da8ca09dfb071c0ca46ed82ce1bb211bc1db046e081260ccec1068e30642eb85dd1dda00640028ef10046195a772c08b15911bb62ec81f10dd931060f882288707242c4608bb118820e0a150c2a1124d049e01381270015174e3728ee5093d05862e98161093e01ac00e4b1d81162c72093c68d024e08aa77dc8f9128223da77cc68d16f2256a5dbc095176d3bde77680268dc72ba477284ff0dc52d865b088469deb009c5bb800a9de71acc4164ef180f2059c1fc849e9ddf1a8c46a4eed8bae06c42ee4ed39da61894357889a9da71abc44b415d8c920572076c0ed01b90e1e24d83b5088a0e1c7698eeb8042195a6c6c6bd0d523632039c07300153ba60138121168208aa773c0f904093b460e483008cf719ec7288ed108893b961f98ae89b4313c46d04ee391120aa44374ee19d56119276fc54502c2177276ec01d0086002a49dc4650d1e017449d4edb89363b442504ed3893a247c0158bcf00153b460568e6c9cf70d5c2274d97825a08aa5f7c4f909fa193c5f74b7d90fa2df42a64553912a365c2a94e2f9836) (ReplayFast.packedGroup 6 0x36c26080a51cd637a42a98163127d057606d8de9083604cc052833d0522057403b800b03d23c6a36dceff01b516d636d81dd03061bb22a9cde90a461a2c2a28e990561148e7318491129d05762518def056207ac758413381b60f5c2a98397026613ec0ae43978b4616b41a7415d81b60f5c2a987bf02ba1b9c25280a5064616340998c7909fe140436f85b5069e0e5c2df80270a461924514899f0d921a74133822d0f2a209c3f489c48b6b04cc05280db02ba1b9c36f861f18f20f5c2a987bf09b616342dc85b71746148c51485b5104e1fa637d881c8e4b23e437d88ac8b6b1c94471452389b232b400b809301322f32099c0db07ae154c3df815d014a148c2da8d1d069e0d342df81328b6b057406d83d70aa61efc29180a50aaa15742dc81331821148e4f68a2914b904ce00486e7091212ec29184bd09da14946d085b5003a0e1c26a81328f7f16cc2dd834e8aa7057437380db07ae029421d8441098212dc3df855309f613f437589ed1daa001c6a48b868f7f1b9c2d48efb13d9154e06d84b7098237a4261843b02ba1b9c24583d7014a154c34e89cb195a3cb41228b7b0b820cd4148848704f60604182455381b612dc2608bb885ff06142ee415d81b6122c24483d7014a0c8c78a815d09d613ec27c84fd0aa61efc2db85bf0b5a347401383871d160bfc4c0895685ff163426c8093013233143f481a505fd1efe2a9815d09fa13e427d8f1501b6122c24483d7014a0d3c2aa85a3004e0e1c735895713023a2a2a9c0db091602946f48553066a3c722a9c0db0982057427d848907ae3cb46138d151e55121e13d826082bb3c5406d84db07ae129405283230b1a121c63c815d12ae130451486fd133e1b2436f8267050a061430f8f19127e3bec3df834f072e16fc34e822d171a154c3cac8e111c6237442088df10ba178c3ca4553938a2acc21887a312d2154c359897d12052ace41f88d1119a228c720885a938b2134469890511f63a7443447bf8b6e2e8c2c685b90f7e1c944e2881f14221f6c3e08a83104d27165cd88f7119e2ebc54247bf91c6232446d88b710822294542840303862acc3df4725921a299c55d415d890e140427f80a518f23c5406d848b09120f5c191858d02ba136400b809301321c9468e834f0b7e16b40138bcd1dda2db43f4c24904be07740f187e91cf23acc13887838d4a22b2392c0db014a121c63c815d0a0213fc78a8489064615542d185b7004e3bb42c68bee82bb3c542438f2d01b637a428084ff014a122c24484a50e4a009c0ae8b6c8e4b0ac43458e6306461634013815b04c2099c5a5883110521c9435e44879e2a036c24583d7094a0294191848712ae12ec2608f2f16b60c543c1834f0b7e16b410b89c51d1528a63878a28938b1ae42c68249056227840f18b0913672e344158aff168a2d8c355897d9cde27123c1c0db090e130478a85a309b616dc2c684bb12ae3cbc18a8b5b042e05c433bc6ab1b8d121e78a80db07ae26cc3c18b5b090e34741a785ad042e39aa243c78316b6036c78a84871bd23cbc7948eb70cee25f2794c0db1bd23cbc49f81631d190bfe182869305fd2ee66f48f2f066a3c542c68b5d1e522ee43528dc69e5f036c24580a51e393ca606d8489124a176c0b182908f0726cc06d84890f060c547948da093673c5406d84890aaa168c4d98b5d0bae39aa796c0db0916029419e8de91e3b0a444a7cdef129e0ac24d9c5a30aaa3c5406d848909da06e61c38e6a8267071c4d98305026606140dc4f15814a3c7478a4f2b89fa3984794ceed1cd53c7638289ca9e2b036c2d983d70b760d3c77fc4c11cd6036c2d983d70b760d3c6f48ed5127e058c7404efd836206b42c54efb89fe140470380269def02dc4934981850a26026f7c1e902be099206dc0db000e109c18883151bde3bc636684a117ea1a3c1288cba979b1c241828bcd0dbd3b0e27c84fd004d3ade1fc86549d2313c40134def81b60c4418a839b1b332dfc4184cf39d6e22b233bc315061e002419a8ad1190619da612c1dd04ee09046124ca182b617043478251165e06540d581a70b15309612e81a506011bae375891d11fe1be44594c179bee009a4f5cbb713d51bb6680825c887f09e40ad8efc8737109c5fa8ca11ded0d2e005827915f905c67618e9081b710fc14881710dda036c1a5896d093612747638c2513062ba412982df031e00941cd8e2f19e60a621cdc5550b720e6a1a5c0db0dda10fc1488171014a2f1c68d84a104a2366436386fd0d221a4c3478f1b00160b7c06b82230d7209241918def069616fc60b4e3d8d5620b26f7cccb1829371e48589171182238447c86231b8e28426ccc29101b610fc3768bc7094209440378bf51a3609240b883231b320b7c6f784ff004e37dc78d868f01a2035c71e834d0696006c1cb85bf05361c244d98b7f1cf138f671e8cf3872e332c2224b7d99e62df454388469c7b0d242e0801b053607241228e3c9bef1c145874def8dda39aa1cdcad10735036e376843f0522029406d8ec7184a07a46fb4d99978e3a6a06dcbc71d3607a412e80db0d1d1bb621f82911bde36644b6849b093a25144c18075031e0ed400585450dd9366605282911b323a6c05282911b3210fc565894f0d1d37be14880a515fa37bc7674ebb8cae3aec2d18c1a9d3f254412f4def814a0a4457e8def1d35))) (q (q (ReplayFast.packedGroup 6 0x1d8c3ae832912ea24d43d48dae9dd31acc4254e7387e60eea651c8af11060dec4264c7b93b21b342b3818f05291c0638084bb18f63d2c651842914ca1b8465d8e731a69328e63d84bb0e02328a739c3f3093d328e24d83f31a6a1b820b0c0231ce501e60118007076601e4251406b8c8e058449885c7093e01ac0458ee90dae1b2a0b0c6490c8e1b1c36686d70d06009c0058161194528261fb83f314113d2e01180210ca501ce2518edf00e52cae3238b2a842b0fdc10a4a63805e298c25183cd09393d2607b800a9e8f0ed43fd4f458dc206dc5c7497986ae25e27a1c01907b629ba7a0c2cb00162f362148bcc8aa714dc2a94f3f879a128a798c9cb004d1ed61da87b49bd706bc6f58489167d1bfe37f8f309e7b2c5c2a94471891611c279dc25b02653ce621084fb1e5a272c339863f071e009a79bc2cd0dbd0e3e27d80af0156128c1c7855c9e6b0b24799cb8300153cc631886dc8737150c1db839a8bab1a2403b85d50f35156e00b855a9e5f1af4354888c9e5b13ec36e4801884e20026e8c6d91ba2128a795c1631dfe24fc0054f29807a039a78ec4c108361b2c363828318ae0f641e78c7f9db631fa78dc931098e3c664aa86ca9e2b153c073854c9dff058c3cd4ed592ae1afc0e683009c2b063c0c5814c8aeb0ec44a941c58c0e1d5c0e285750bba0fcc32b47f58842385211fc06f0fea324a106c23f051613044ab84c701f208326e5cdcb19d13a760058077183227745dcc2b7056a009a3dac7fb177112d600a87b50969385621384291c293a5e0b580dc84df09bc39b4e938d5220c273fc5fb1a6d39be08180d1019a33ea6a4c1e904c519e633c8d4913d138ce0d7825e94df126c537849e9c3b056c12e4ae38982291459f86c713d22b8c0458e5118fd1b3e306828d0d9d37be13d82b50609371e53c8db583d61a3a6d5c41b088536a64ab84890916368614281631cc61a2c1314d4f83ca353a6c7c27b1be131d62fe8c749b1b09fc07c81dd0409355e19688a29a9302442974d378762341268ec09700391e560f587951b52009a67dcc9307621772650c06f0945324e0ee8db5003931d613f81cf02c603e40ca4c19884201dc0f5879513ba09945f7c4fd02d2009a5c1c54503d22e0a5e6c1eb0f292ee66f48e1c976707746808df0810312944ab84330a3a14640ba80808a5737c458a852a9003150c4004bb192ae25125cdc3b107b90f860c18d56861b0f841864087810e02f25c3c05d06ba002a5bec04518fd2ace4ab86cc8fe7244c47c8bb10cc90e3e234838f08c51cce5598de90e65156e20d80470fe505762ad815c96bf375c351890f110a22c43128de09683078c7194ab39bd2291a558c3bb1a352826190800a872b0e5429949cb89fe36aa4e2c2570766128a291c537031e09ac2918bea93670a144ab497d822634dc5d9479b83d61e6a4a7cd5501fe255a4a4c427076e0c842eb83f7070d24b6682816b01ba0ed42ec81b50cad1fce6f484488267077403b813312d91efe213849d093601bc1d7801c8f2b01dc4b682b104be128c6f486bb01320f3426c46ed925a002a374ccc509b11b6e31a8c748d7712e4374455d9a2211a22a9c3b50c66175a238c2b11bd10e561d9800a869b0ecc013425b8036363a099c4a3079a340406dca9904c606bc0b740a581b60f5c0ae8133072e1304052825b069a39345b6434d82ba036c1eb839704b61304746425b82ba036c1eb83970836168c2d68d15183604cc2518349001213046f48c270b5e16a412d8ad11942320c14c864b1cd50a66213802700ea128a0dcc8c711fe324c48d415d82660294238894908e204cc0ae80db07ae06e41a684270f7e0a6425184c7000e34742a983948aab2d1448445538266057406d83d703720d3c1a684271cfe1efc23884bb145216fc14c89570d72347425283230b1a09247318ad10d1e07744d9447181b60f5c0ae81b9069a109c09980a508e231e46c1447188e2057406d83d703721efc1a68427000e347414c81331b06128c25e839488e3057406d83d703720d342138d1d053204cc6c184bd003a398c73541b9826602940dc894908e106e60dc8c190622109c0ae813301b60f5c052847118f23a5a238c0db07ae04cc0ae81b91832109c18887bf000e1554251808d072b01e401183871d1506e62ae855502ba04cc06d83d7014a06e42db8c1118f21b8476084270dfa3a5a148c68d091e0ac20dcc5b30aba15540ae813301b60f5c2c685b718223b04213830f15a2128c046801d1cc639ac25d8ec50cee20ca0c0cd0103ba34aa0aec13301b60f5c25280a50646163420d84c31bd2130425b81b90dc219cc37286e70d26187c0ae8c2713820a4478c800706220cd425185c100f2008c0108653127e004c0c08183029a042c1ca88fd11ca231448784711422282455843959d260e543548896872b15cc3ea87c90ffe153435d8d8c852304cc06d83d702ba309c4e081b9014a1b9430f86e10d261b9c33984c11bd2110420d84a50646163412485b505220e5419a85bf129e01dc03a855316822d2c624868f0a8e057c12e8267044a39e435e88030f961f5c5af8b7c8aa701d467d87f285230c8c60d8d150946096c5a582910d4a2394462890f15ca241a148c9031182242c57288e0837304cc06d86db0982130c20d85530522001c1888315094601e401181b88aa7) (ReplayFast.packedGroup 6 0xa7430f82ef1b920b4404e80ab0b8e129426284c712ae12ec55a8ae7126205d4133818500e6173c50d846b01c61c0608c881c85e33dbc43441198f1220ba071c82f1046208440c881718fa1e944158827103a20a401f858f023220e4071876285df3c4c03586fd0d321bfc10a869b0dc22b5c3808f511a6a3d2c5168a29048a28e417783ed07e63d0c00884830d960e845ec82f1140e109c25146ff9e261bfc0424dd9896a182450d459f920623042cf884a8abb338434742158dba08543708d750c9215726d1c599109d350e36e86e1139618fc2ae4cff99fe16642ca884c99ff230c2cb883c99932014540c7ed150132de1e78560994703dc67f4bc98d5e21b2043c52f010e127a58cc5370bee15842b18a8b9d823002523c5eb102d27465e58926801b19ac00649bf890619b2006c1c10019268e76087ef9dda32dc2ee47758a6e2b0a3a0c1610dc90b6e0118f4b0dca02ac16d849d0946096c1e6861907761c9629c8560853f207414f88188cf3108423c84631b461c1c6c442f785ee102c01345eb845e20722aec42108f6009c05580af0aba128a28dcf5b1061113647e86a311fd0e3e0ed8429084e3334794844c811300ac044804a859f1cb4462426f91ea23fc42288a711f2350c43d420d91fe066e35588f881830f6c1e9868680d73c4c035841b101a13043488445148e110c04480a5126239b2035cf131d0201ac2d9819b0dfa12d45f086e115ae1fbc36384270bfe27647398d35011603020cdc06b1d023c4c37e8be102ba255c0c78bc9010b3bcc40d406b9e263a0437e820d00d612ec532819b032619e405182950e02022c2e3406b841a3c4c7408ad70dfa1b840db829d0c3e1ae42c684850e4a16fc2de838f0eea01ac7a882d1013a02ac2e384a5098e255c57382cf10562e8c28d826f0b4a02141a9c8a90df623d2042c0850df61d02137c26702ea20a45d18821010a1d044d188b710ee0cb46868403045e10c42f589bf02321e9c1a9876704dd268e0768873045e31f43d28119007e268c41cc92913a215c23a0c8a101da229228dc8fb11c6230c4698905065a2844545851a859f2e8c432886910b6218c42e885910c203b61aa8403137d01ae2de85bf071e3c4c37e8ad701da1fbc36386cb0d121a3421484270d06064c035861681db3c4c37e86e1059e16f456b81b7098a255c3a08d3517b20fcc17884a30d121a34076895a8e8306dc3a047758e4a16f474085bf071e3c4c37e82451ed51c961068f131d022b5c37e86e1036e0a747b68b190e4a3d4416880ab1072171c2638ae704ce332440d881d0eea1e2637d88268eeb2d3440a81c30f121dd407489008b8f1bf456b86c70b8e127a4d1c0e30eee268c6b349d195761f5427089bd064d1e263c481c310fa03a43ba407380e61a242ee4839909a226c486890510d222bc4e88ca28e4b2c647408f130dfa3db4465882f10721c943598dd911253dc647b86fb11553dbe42b86fb10c120e67408f130dfa3db456b820d1632232c30f882f1ede225441c88551112390444c4f6f9e263a0437e88cb1de52f6601b8f6896333db42e08e811e261bf43708ad7145228e45158bd9058234d41f983ed1632255c362818d1ede1a5c008839f1466109c03c4f6f817e0c227b6c20d1e263a0437e86e10b7607e4517897b160a091c7b5c4830d393da600384291ce6128a106ce811e261bf43708ad71eba372c69a83f3163213147b38c571ed2083411b8f509ed33c4c74086fd1eba372c56b86e11a6a0fcc58c8f6705163b347a84b198dfa1b8436389cd16313d9e262895718ae064436443e781160244577849f07ce14ba7b2c05d193929be5f084b518ad028e53284bb145627244c283d5014629ba15dc957098e131411e8a291392073476a8309057602fa7b1c70f17b23a2a042c8bb010a236a7b0c833104e1bcc40e4c6790da231c633885093ff1c3425d8a650d8e315c1e783d501463d0a106c70f041a27fa741c8c711ae343447f4b199d0e29ba145ca290e1e0904515828b13fe255c0c88b191d0608127afc9170bc62924621854e9e4723d447f884510f63c8c4534f5d8e16394c4ab8a0c9d0700b4025460b90d2218442c8e830c16219a3f2c7e519a53d6e3518832871f10841c749d193a223a27acc8031ab93d5e210849d093634447624f559232241c46288e5010a2464312891c9dd7008c7754f5387b6187270ac1df169e1a3c06b8e149ea31b8436e81611a692b3e1208ace9d0b188c31089169ad3076c3478079063e2c140fb875291971b8436e8d790c8e2e3a464c41b096e11f422148b591a2232445a45578b7208e40ed8a611ad2256c2ab48c991963a144644e0f83be35a24c8c06700710e3e70786910dc2085436e838f1aea2642572c32d118d0216196846f14222b943ea85ed0bd602127a7c7d3150d288e3848a229e9b08e42858429084e29846668f298196002a707c4211c1e118a285c2390a16076c756868f193a150c75544358d562302134c2690b3d02164de8431010a10d2707c4611a2207da315c8c10c56231a704c90b0d4a243a3bdc41b09821fba10ac6dd042a1b8225ac60f098a1b1a042c0850969085610a8d3483ef126c0fb84a281db04740768e0f1c1112364ab848d0c0e3b7a08cc1bf02320b942b989a10ef5399e2198daf807e3ca263ec053007a31f23b1cd671cce)) (q (ReplayFast.packedGroup 6 0x28664e8800a8ee31dc47ad49d18a8634b21b9c8d71cd223fc25687a50f421d841b981f39b5e07ca42ac3b519423cf23f4c02100ea127425183cd1666096c26c8263012e1e543f483bb001205ba3f4c3b702d6002a3b8c2290d4337dc38289cb1b4e1c146fb8d3f0dc110de24085b70d410a7e77788d6851b206c40b806b09de0a3425d870d19d23a2a146c28d00d50a2e07e8ca302a7055c0a981a7026d0a2629b8c04845300dc114829f05160a2421b8a188ecb165c427443785163a4a144c06b09fe14043848241004e0afc36f81ab060e0a24180429f90aa2f24035885509fe14043848cb9004e1b7c32486b310cd08a6415881b006e20845ed89d100d63a4c26d84ff0a021bf41148817053e29bc6e581db047229841c78f670d1e3ab43658a79086d0a7e37e8764845308a41788dcb0ee21fa414f42298452217446d88a511c621dc6e58a6f11c2237431081850bc622dc3d986d1108108a611488611b961dc635988f88da3090c2df869a8453205c6e58a6f04521b4435988ac8da311b414f86d10d662202368c815004e065c368429f8d66244a114c2430d3616342df8229115e22846b788a8845311b414f800d0d662302090c6d9004e0484114822303ce018a368c59703860dec119876f0ee21db439389750e7a1dfc1f286158da2294c30a49d19d263d7440b48e9859a073a3d9c58f1e9e29223bac239071e1dd23c8ce290a151dce12285bf0d411ca648485ff122d00de40d806b006e13bc5ed46858b7e1a6233fc5f91d150a36277828c88231204208438d83de009a040c685071a19fa01bc82b00d6020440d80371ec60a363548e00806f00dc40d41ef857e35c201bc7090a0213fc0f78e9314562dec0138a291b922bdc38482bf0dbe06ac1838305048a27241468a0702120f3c51c84a1006e32ea1c2c02705430afc0e7c7050c7e1b7a040c81b01021c040e78bda830b18840c2400d97ba1eb43de87af0f221fb41aa8403153a129425586c7070a147c2f0800d14b50a7e48288c3065a2f7439687290f55073e0358f110a0213fc040882109b620c437e829f096a0a7c37e81cf03de321c24185b70d6620b42ff853714350a7e411881d0dfa073c5c6882f053e08bc40c429f9052163c4138027053e20640cb82a11576113c31387ab0f661f244de87731bce2742150c58f06b20d5c554876b0eda1f244de877f1bce0a823b2c23d1ed61d762df8d088103020440d47298f922e242a6408181021ca47b046f3904e1bcc419472980d63c4404088310a0213fc37380270c7e32c46f58ef2839f37fc779408197b63c440408175106102060358f111042136c418881d0e0a208c0e784830cda16f441488e901021d743d48bdc839f1c142dd8379039e20a4040cb8d0cb223a43ae87650f521ca43e0844f06b232ac41389b9010132ae3638b3f0bc232ac77448e991d220520e7c7051de62cfc2fc863112ae073c33f41758e1616cc0ba86989c232f8c78a4e0b87aa10526ffcd79004d37e601f84af0865379e4dc80eb0e422f0401f843281d717b4075854e801b1bec0064de388da384215dc4bb057501f6002807c871f10841c74dd9800a376255bc0b3156d1b163628b0899a31bbc6684da18c0e36822c8c59114210be61b582f89b7f165c74a4b878cb22e1a51dc1e71b7d28367278a3a8f871904796853d196627dc36e85050f851c463888e530ed228326a3c6410e0e1b74277853d09ea1b7c05987c393e2162c01381af0bbe31b41e78dc281c3164c07046d19a8e1f0a179c95305e508fe11f801c8cef1b4433b479580ee1e5215dc70f0575182e2b5860a8fcb08bc3f2446f8d723cba1e1c46f078501f66fc807c953b11cc54e497988da25e26ecc1e71ec936f65038ed492fb08d44be4db387e63aea06dc1dd01b536b64ad8ea894af150452b4dab82d637fa55bc0211b651b163628ab698b31c5462c4da58036379a66bc4af19ad33462368cd0989b07746264c25856a3092376c95b0dd916d600d85b49b37110473642f98a7e0be26b0c0b31d1133b62138f0499ab002472246f78dee36b265fc0091bc531f62538d9a975728ec5d54bdd88de293a5ecc6491e692e1e2b58e8496eb35844b64ab5956a34a25b1c0b31d1d2c9e0ef8e0a94d315045344475883211d2523c53b1b791c4e2a28b7485bb0b74523467989d619e2367c7130d9d0efe2608daa861b0efc1864a398d123be222cc3f508b109461288ee488bb117466a4a2d862232fa503c19319d9232e3908735124e232c38d49ff87fe14624d1c5ff17b925e601f84af0f49147627280b70a39232e31481150ae5066631481990ae50aae155862d0da5154e2fb8552907314dc2ff85611346158a3b1c901119e23dc486890b030a22fa37fc689084e26622e7c4631b4a11a22e3c3cf0c2d104e11c81db071e1a3c1038a7900950f9e41588191052163c4bc857285df11ec2318b8708c103b646b80ed12350a8e45388ad030a2282051c4bb13fe2994363819301461a0c1f3829481db2424473891111fe03b4463421596c6235a0c2c5e31a1901ae0358e8082eb1c2c5f086091bb21b1c29c8957031e062c5838e5d0d0d038e3438b27082501ce151883280d73c4c03586fd0d361bfc0398dcb048208e47a840739e261bf403988cb010901ce789806b0dfa1a6437f82150d3608b456b86e1036e) (ReplayFast.packedGroup 6 0x28443ed87930e7a0f0c5ee84e109ca10bc186c403061912c648d8cc703710f9e23684e31741000e4108001002a203c40187bd000608a2111c1e304450f962718dde861b331c33441a3923a39dc6ef400380060396379883309c61aac369882d055214dc0d188188007152414980e50f561ebc4de897500050396149846d01ca1e743d389a10ece144c25a883104e212b437c851d0ae60f9440c8973045e31da072c2930b721a846568831095a35ac0bd86a506461784566882c800712d4289846d085e20c440c81c1095a35ac3bb8be30005005640e8817104e0f9c410865909622974000854901ca208400a84b10f5a00041148f5b10620c34419881917be078c11e81a300a21fd411285390a760b0c162800b16ea01dc2638a7a861b11b411788330f5a1db42718c730ada113a00ac82710420f9c32c84b114ba00042a4801501cb3d6c419881509c6039200ac229104212c423687d70f5a1db441984e317be113c028835906ae005418688188963205c1148001052620c41f38001104212c441345178bc2179417088f8896308a43d0846d1ad60c8c258858d0b2e205414987ad0a2e20640f182c7047a068c112805119c2114426d8bcc8a2f09c43b08d6701be159429b8b7e896311b43d084ad17c635ac2a484b103821f5c2898815021e2844001451386ae15c2258c46d0f422f8c11487d70962206425ac23d14a2357a258c7d70f5a1db45e585710ae60f941ab897287cf0f9c2178228895f163448c8df70e0a272c34d80270a02091c7a2898e895723042cc884a885f1a8441742898b660a221f3c001105e05d428d43a98d4221a21c1c50105961b82186ca51037d0bae37d84010962146454b817a85c314dc5ec8b2b19150ab6658802685271bf45f081f5896a254a0e0c5ef0df610042588665129a05ea0d1c23d0fea2b4209fc97f004e14043704001902e000441440e58386165c66b846d0f421d843d687d7089e043c09f881110261fb43e0866719a2039439d87e10d5617d209fc35908da0ab41558929124e2f8c0728bc08003000440e40c7901e1fac3de80c70a3d000641180011055031e36982e10cd1000641380c710421dc40008a5d0bd208a40e081a309c6189466b8d6f027e2a7a0d1c1a306f207d209fc815046a070c09f41f58d7209242428851046a070c09f877f0fd607d42e1829309c2139417586290d6e249a175c1c3046a163c01f86690bc2145417682eb04ce0a743668afd1e56255a149c235038604fc3de80e90b1e11b466b82930c52189c1868a8d0aa203ac32d87211dee147a186c7c70fa21ea43aa844f0ade04e2149ccd7046a070c09f87eb0b1e00fc5e285ed0e721cd209fc0e90b1e11b43e587a10ea2379c6a0813e8347163c23688c71ade0a4c27084e50f1a1e2c3e489bd1342379c52c81a30b210a4e1aa8aae838320840638771000229740e0883309c6189414941f5970e07d4271829399ae2a7a0fac58f0fd62e1c5e287df08da245c2f1871c838308a43d6883317be189402887ad08da163c3eb83e50ae215cc08581bf0fae0f9a0dfc1e314d9056614e838303c62c5429589d112ae18141d88d371d35031e3b8882e807f31145464015855208bc5544001800220a2006c621080631a42ca87e68003205c2f482290dfa194478d85e10ee2121440e88271046208412481f50efe1ef43ef87eb105e20ac37e800d007e1d1437d858f05ce0ffc200846d0a2e144c25284af0d96099c14986210cce2aec0e08357002a1cec3cb87590752171406385730faa1f240df815900023c52149c84b046a0a4a173c66b0cca1884425403f8b1e1bec37e8745094a1b2c133803f11820b9c31081bf0ccd00362c786fb08da1bf4217800c85cf12bc255846d0b1e1bec46086210cce19940e083ff0a260c3201fc58f0df616fc3ae869b045a2a4c0e081bf0df62064173803e8e8b11b437d851d0e8900fe2c786fb105a188401f86648e8b163c37d882d0c42199c33281c1037e00fa217c4db15da187c56b41f58f961e843b0882f105611b46fc86fd15aa163c196854f0e8a129421786cb04ce207c54688150b7e1a6c11681f48e8b2f8c07346518d8e26cc36445e98ee208a42f4886b0d4621b46028eb28bd31dc42f488310d4619422f4c5e910611c763338665038206fc1ff803f09ca335c186cabb0e7600541ab87590f2e0ea42e28159018e00042b98a131e2900fe1ff86210b1e11b44938b810e8a1d2c01f8cd71bf21c74186879d0b8a268406389409917009c1658cb08bd31dc411485e91db23016650897f1962009c5eccbd903d601dc64545e98ee22084114882b195a20bc2f48c051006209c35284ad0d7a05ec13388ad194225fc57e8cb9004e05a43cd8bd8997300842808cab1e8130164138823095a1e843e5846d1bf22f8c6024cb18042140403a8bcd0412002c655c3b705312f66324816917b2150c1db85de994313fc64f83b50c8e26544ad85330946096c7a982590bb53076104800a953f11b42c78abb06b21ef43f5880f19a20aac156873f183a1cd2328c44d195a244446b8e691166242448d84ad04e217a42c786bd10061f2c3d08a9f1cce1942602c5e90b1e3c525e4c25b1ea51dc6114877117131c2c67584c5098e254c4f486c894b707ac08882b11afe00e2529c1e3044a35f41154a39970628623b8c7711061))))) (q (q (q (ReplayFast.packedGroup 6 0x8a400080a102b205f411a86890a7214ec15681330b6e2e8c0bb8ce1022e077472582050076099c10b8831029e145c47d414f895a10cc54087a2826714ec29c8689045200040508ce1029e04cc08bc1170036096c68d896d07e20eea099c53b0a721a2411481dd040a340c34f827f090604cc1a08b670ad20f5467a414f80ee077473e8243151e09fc09984ff0a021b640138265034a06b40a742ad846a14ec344817d04520004020815919c203fc11481dd00ee04cc06d85010406264211ac229000201040ac80a103ba1a3c214895b01ee06842db815d19e217840bb81991a56209c65682350383070448741998032066211ac4ad195a099c66486bc842f32b44138e09038212b452686bc83832464462800d122906862b1856507b206040ccc0170c3105f61148001008205640ee8239058e357c3a9817d0a7214ec6708eab00ee16d4640826482fb00041148239071e2b420bbc8cf11a622d446a4175801a22820acc0a101c9045e0ee813300ee2da406d82010071045604480da808301041148001014239aa086c6ab11a102e66df87d314ed02de4168dbf1029010611480010142077429b8775016e16cc2a982890bee1b6c2b180f701fe02e45d98d01003a2bec16c8111001610a4020879481730ec419d83d71d3502de000822903ba02dc05c40c98a6e18041d88eed070e2a6c10b83ab094601dc33d40b992b6283a05bc53703ba03dc0b5892d0c06180464940a183ba29bc1418293003e028405b86bf098a131c4ab894f1a56340c21480770f361a4c4f0815b1aee15a205bc2831aaa2764307861100de324c4f08c4d02ca0b64059802315dd028600f828303ba08e42ab8ca3040a253c4ec806f1899007e29b85ff129e159c0528562800712441304001904620ac41382290002000c00a801f1162028435080e5115e188445640a18d4622ca00fc2290002000c00a861f003e1b9c1fe8cad0dbe027e6fb82cb1e61007e114800100060054410801f106210bc114861f0a92188404f80a110ce14dc5ec896317b21b9436e82cb004e3d1c1da80c88143189c31484ad08da187c138822f12f202843d0876d0f5a11b45e58d6b04e212b411787a5007a25e43a18787016e136c372829d19a6045c19385f10dee06840bd40b7895a11b454e830b06620f1c17540a184e218a43bf87bd1006357432e865b0be217bc17285190e42028204fc6210452187c04f886710a614dc086409f895a11b405c87a117c602e43d686270c52187c04f845109b6308440c409f84e22b6c05b851d013e1eec3e287ff0e560ba46ae40b98c4e18a43de88030a3a357432d85f10bde148405c8736821b078c1638bff1471007e7ad82290002000c41880158c3e05d4149801f1236188c29b85ff0029007e14981750c3e15243108625170e1ca429b8015802a175c2ec8ec102c605ac4ae4003904200041148003003e22c435188b30f06039629b80c712fe13fc3238f47076a1b74064c9950bbe256c6e840c797b2327c156401f914e11b40ba8293115e22cc35584e3115a00544508595174100562ff8537052616dc4d18561066e0d0429189531565000e0018826801f0ac40b74003800208a4063829300061b9c65689cb161e04fa001c2290002031c1498003002a1fac0078835075221ac2cb8a771d661784170400f8452000406382930006005440187eb0f7a20840078379003e03242c6815919fe2c6435284aa819308bc23680e504e212b44bc851d0f4a2e8450884e10faa26f43af832b1ace0c340be401f86f2007c2c689bf19fd007e1aa846d021a12b40bd851d1742284427087d50fb626f439e8df9065635ac5f1843308a60c34192805702fa1d1c3a487210e3e007c0bb8115019104361bc884f192a043448c400f845200040638003002a1fac3de877f1042003c40a8597085d05663b284ae801f08a423680e5095a147440a800f085d04362d989be801f12b413881c11a6211b411a81c312f21e9433482ed007a14545c087210e6a2aec0cc873106ae1f74007871b0eaa0432072c2931061031e00a880f000208a41fe80c710da138c35186ab0da60f944358867053a214c29b85ff03c62ffc29589d11a6e002a063c00107fa000c410846d002a203c40187eb0f7a08a4063837906aa03941f3891d10a2126413884ad02f608d42cc81130d4a14742f0857712f2245c3ea8537174226f40ac84e1065616cc25843e78d46368c1f34499923a221c256817b03c61a942f08917141e377468283b5093238d410440e586f20ff40ba80e519fe100c1f38669038621421fec6eb02ea2972063c0c70a350f0e3518830818f000c00a880f1042000411480e5018e203c1f28832818f031c2cb8814818f207c06384e31065031e236880f0fd62054419881914ee1aac36980c703c61784416829d07fa2c54295895706822e6a001c003102d056613885630ac20c8c06f8d6b1386359a072c17512362dac35586d302b2244a001c0031042005440187bd0efe000411480e505260f0c37c883087870a4c23683c3045e10bc4188271095a05ec4bc851d0cc2198c2f885ef0a320b9439084e1054a249a1e1c2931062206435281e3047a1fd4507882c81cb0054407800101ca08a2001c0010b72208400a880f0fd608a400183790906039433683c30f3a268450843c3852632b41aa846d1bf2) (q (ReplayFast.packedGroup 6 0x7ac56880a10b72080c23d804d12a2085c7ab84fd018608a44ec8235850e33da114c5610d9a0cec4a94217898e255c4ec821581f6158a101c5b908421a3c0f581e915a21a64005804d040213f4061806108ca0c3c2b089d90d821afc67b420188421184231831703ff30dc25141a5832204220cdc47b0d0905f67ad817c8327064c14d4159832605620bec001106205f40d1868b127a01dc0cd89dd04c62fbc2ea417d82fa068e78d865083371b0c4a983b11a3505f6210814f0d1d05de0f18d3b047a27442a2800b0c9e01dc02e82c513ba27c4113414f884207a40f5800b076e053c49886bf18a5053e1cd8da91541045629b8a9b022a1282079c0031cc50006000882280b30f8404482628003016411486a100b20004517851a816f1c542de89d480b300041148059016e3664072c2b90e1209f46b684c506061b1205bc0591cd60164106800104521c3c6b68a2912ae06345158059016e20ca05fc309056e24e205bc70f1ada02fc12286c5053a20bc377882b048a068c40787d717a602dc41740bf8e1e09f41808309056e02fa02cc059000208a46e48c050002372428d405980022bdc6cc800115ee08a40728058819303cc064411580de316a064c95b019101667ad805881e7180469b405980022bdc41840419972009a000c823008208a4350800100823d7402c8e6a81db234435288d4808301640208229000203b40798d98820722c448a8885109e18843d940f383ba0a0c37e86c90d9627344ab8f67030e1e6c69540ed80b239ac0768a5d00820164114800103ba0a0c59381030aaa03cc6aa81150bc22444459891b110e21440a0cb870f6503ce00284c712ae03cc6954115808203b4000822905062c9c081814f09c6297402c821508da1554004800503ba35542f089cd1a56037c07980cd1926171c68383d907aa0a7474382d90346009440783770f961eb40bb854f0b1a33d41ce410381da0004114828304720e3c5a740ed80b203b473540ef8406098a076ca5d00b20104114800103ba0a0c08a8a790a8e0c6c077814100ea01bc69583e10206341c00d8191053a355436484a5021a05f40cd82d9029e009420a80ed13f600ec219879d101626840d189111236245c4438dbf10a1068e271814881db04340be8cf90d2a1a4c41583a519fe19dc076419b8082016407782290002045453c8283028201bc209410d821a235a0bec46d033639a2077c059045203bc0004177889e153c533858f0b3622fa08ac229000207740ff822900020a0c02c804103ba04540a0806f1a56040c0c88d55091e30b20a7c8f71e4623ea0a4c6230da505060ee80db04c6006c00b83e10301045611480ef850607741218e7d040e03e408a40598452000407781170d42016208bc1dd0a8a05ac0d18e5b0c66009c03a82631cfe340202cc0010452077408b8a1902922d6c0778229000207740208f5d022e1a2402c850b143219640a08df30292136c03b82d9004e2dd4158825f07d6129450381d30d020a7c2dd817c8283052426d81dd013a04440598bf9171a3404565803b077a346c252829f028228541aa882a829301dc34485d502ee128a02cc1170d120004077822903ba31d450c807700b22d6c0b484a30762324a02cc2290002077402080ef1eba045c02c8a1900ee090c2de869f08d6150c32c814f1be60b640138b7517662f3412f84a51466281c1de840909b62d9c340829f0292054c725801300760de421981410f3a1ea42288055103105260a483a102fb05f4351891112121cb4463417d921e0b3c483414f845200040ee804101de3d7408b8059143201dc12185bd0d3e11ac63a86890cb2008c04e814f034a120c0a98d0300760de42078399077a17ec1d88b9b0946129426d882102831bac0be8a1508660f8c4de87bb106620ac316873f0f321014197882680b3150c344822900160164161879080b301646f982430a8607740138b75076a050473e8e4b140e3aac2ed824d0ea5050602c802700ee1a241da84a307d637cc2de82430a860774100879b040e172c755868102822692100c059004e01dc1da84a307d62dd46f985bd140e2c84340824d028234f202cc2c500b21d4a0ffc4290d1d05f6219879d10163d6c0be414f83ba008c0d282030f3604440a741a580ee10a401c8b690f29068e31a81691cb505f637588b103462212077c0ef000208a40208c050dfa372a077c041045200040ee80ef0d12150c2a28135089a1c64005829f00ee11b40be8f4d034a07fc25682170402175454c8b5b02220b62100c07703ba340410083b100722da425142178d12392c681803b076210cc251879d09b6202c5af883283ff0f84081818f0f3505f612186d11ed504d614181351dfe002a09ac9571aaa181411f40ef808208a400081dd022e00140b580ef01ba05f47a68135036606d4397417d845207746ea40ef84520004020811702fa1c64226816b14ba037c07780f31e9a39bc64985e11ea60f3c4ca8b5d093e01d46468afd04ce07fc34d858d034a085c35186bd095a235a10bc8030f961a8c2a78908834b3c9448e417d82d600140ee82831a0e2c9c131806f126234ac1358e6e822f08a408b800082ef0ec468041598c3a3d4c4c5414f80ee10a40ee8945179a128c12683b11a3a081a08bc1dd0d1e274470d4041845201043508116826714047a041178082) (ReplayFast.packedGroup 6 0x9c5a58763072a36b412d869103ae055c06f8c391b0e153c50984b4817f13ec37e8ad703461b841c182c71a6a265c1f983788083000404a84fb00d6108414983c702023d5c12d810d02a602fc0be8040817f000404a84fb00d60a4c7ab825b02a602dc0b780bf19c20c34599879a82fb10845078c9f04ae27720a9c29309f60b245ec8bcd016e338405f410d8002025427d806b020210841e382930b7207fc009810d02a6009409b8e2d0d2a3cb41f983f706f1054e27d802705922b6437081f10356347a086c3c7004632e416d410188420f1c14984fb058e2b445e682f2812b025474580151b923a3404ac09502fa39aa05fc421078e1a3c0ee81010ac605744ae40b787b6186204ac0b703a2005400084211b922bdc15d8dc7056e0ad404a847b17aa080204ac1d10002005405b82bb056e108457b8dc91b8e018415a809506a22f5a04ac0151b92043400a8a2f1452178457b8dc9041a025441786ef1065025604a8623168a1d8c5758434816f00540008245017e06fc13b8add164e0f8c05b8e6b02a60d520dfc015017e06fc73581538002005405b84fd09f209141f180bf104210841bb8153089a009c15a81691832002c2a183b7127e177c2f0861f13da0a24351891b1d062422144c907123234344624153800210841bb8015048a0f8c0e885b905120324009827b02a603ec00e806f1d860ad40b48260837f005405f81bf1cd50f9e1ed8560839b008c010807500160a640b783cd090d06fe0008015017e074412283e31eae096c2108377039a004c1aa85bd037d0f8e23d8c6086ab00042108d8303a200547ab8bc91d3a0c7c4a441cd800210841bb8015017e09140e88b3b141e2a2438a81eb1eae032426c806f17e6128a05fc2450e1e28a413e8d6d12ae36f40e680be83a3005415981d10576078c11d80010446193c2108ad101ae002c4e88e6a85771c3c3628d6c83a3000400a823b13be017c159864f08420d5411f8d4f004e002c1d983670946126c03782bb09b20f4c1eb83db07f6200426a871503a216f434343d19c7a20ca00ac0151d010f1e29d8d62877b38cc13143ab8d0e19f40d581d2863f0c7c18d837887330e6445e430d8a760c346704399917e18ac41e8d3910e503be21081dd0d1e08e46ec8a6101a2002c29c8ead07c20224077401590660e6400a83a9971239aa1ccc01507320f0a1d2c8d5120e23141968e7887331c2c0d1438f80160184579437988423b14251437783d22fea0dfc10702a504761aa823d03c610840df84690b9e089408e84a3058a27c403b8ea686ab08f411f8ec28663207c41685e710510cbe40f847310410a2654785bd0026108429b82890bee283c76086db03d2175c09b867502a90abe1d283a307a21052109c81904260abc780432b9da61abc77186d2851716e4121828a864f26944f88752864b08f463040159d0205f400a8e6a862b33fc48688490b4222fa186c00108423cec7ab430b91fa0c0635288f885e714e400542ed82de0982175c097009d0ba611e8a8e855b128c6ce849c83ff108423084631a2207fa00ac17d14ba000421080151b8e0ab423d8e3d012b025446b42a391460a8c45740a1814221d2170c49b07f6131420b42ad82fa00540008421055a080426d84fd00c211941a882e0846b188c061880f10221f5c3f68d85115608d448542e194ba20cc061880f0fae20a4415875b105d08062108463040230dc03084a3093a008c6ce42ad802a05f452e82ad1c7a244445989091236214448b8b870b1e39047af886d01be3b3201fc90b10ce244c01f884a859f0e8c18a8d18855b00540be823d0d3e16fc0868a5d1c7a025211fc1e30586360211ac90d1092178c5244203845e08cc41a40a1910221f443f887b1106061443940959222242447f891b118e061448b4015812a005429d85390d1602840be800108f6002c10184c5098e255c51b895313b22f843cd8691030615a2101c077084225b468d84f908b60eec01c8019009d02e607d8568812b005429d85390d1602840be8a5d0002002c03b80b909b613e427e80270406025412387fd1caa014441980c3101e1db440c8eaf05522d34109409580ee108402e82c30072097c04a804e840700040be80150a72108429d800b00ee02e427c84fd004e136c34580a10b722ce434c822d047a08d468d8cc1040508d64ab86c302b61e6a101c07714ba1b34143804f0072014441980c3101e20643b68a951039030e0a486ab128d02e6210846108c6298c1f784a2802b208400084210d1e07ac0f48ad1014205f4101801508f6013411f84fd0186254476180b913b2131c11a40b989b6297413584a512ae122c4c0829d1066052405c881319fe1f0447b890d150a22fa11fc47b08423d5c26282f317c21a445da8eb1068e128c1878ec4802b080c000842115a21a3c0f581e9014205f452e823f09b613e47618015094a255c2458981053a091c3fe869f0b1a20cc05cc149101e204c3eb87c11d7e206475782e1150a3c3c45f401588421a3c0f581e900162b44050854904d617844ec806f09422ba418b8bb508ca163402882ad122222cc48d888710a21ca400a80b8855b188c1568eaf059e0b864868869109a25f448942cf9bc20aa440788110eda1fb41098a77045e20d2156c6ab110109ae77886cd075e254a11fc2010015080e00084210d1e))) (q (q (ReplayFast.packedGroup 6 0x2a01fc001090626ba01bc53506de027c4cc40038002168c29a80030046009400f80bb006e0d8c70183ed007e01ac538896d068204344a98b00807f14d410b811f164500de0128535006e01ac01f40bb87e60fbc2c1406b898a255c4a9829115a206f201fc96d0936109c79486fe803f16141fb8586800700042d18535007e02f4035801f000501ae2d1853500d6255c0768291066e3032035c08700de27642b0806b0d99000e0d185ff134602ec36187f90006177205ec535042e02ec043807500de009c4ec811b0ac20f1c76340bb8bfe2fac2b0806b8682254a01fc0010b4614d401f80bd0176007c03540bd8002168c29a84c512ae0a44568868f01da0d1c7518cbe817714d44b6808700de27642b1856104523a8c04fcf290b0d021e24f8aef079632da035c5ff13462a2c2b0403f8002168c01bc53519aa085c4b6800b0f7e18441144001806e0004277806b18f20b2c3838c63007e12044bf840b0a5214c425e80bc807f000401b84ef00d61a84000803709de01ac01f809f0e0e31e4631867909de1b7430f82cb12fe191c1f983ed1696021c05d84a5097a02f4298846b10420cc441540a785ba206204fc001006e13bc0358c790e0e045404f80a6822b00dc00084ef00d631e416582c918c61c1c36e802707e60fb40438059097212f435d84290239029e000803709de01ac01f8c790596318c38386dd12fe191c1f983ed010e1aec02c868d084e256c2478a3701ea057c678811504c50166251807704ae1572026c23d047d00de000803709d602840354037800200dc000804d014e01642dd841109da308c62c40598002029c38b804d09021dcc0be81dd141609dc120843700b2081a0bec001014e1c5c596804d090230ac3b9824902fa060415a8717090210dc6d882b5056e0bda0bec001009a029c2408c2b0e2e1dcc15d817d04920606738883082fb00040538717173e01320bbc59714ed05c61de879b1891046e010802512b603c408d40a78002013428d84810e1a12ec365828712a61034053415b83d2291c5c141158332064a086c0df0dd903be0f58a0081bf0cdc005404d8002013401b40c99a02093c50383cf093d030e3ca800a817f235c63389088177239446a890f120e2bb4462404d80020134265851a813725b40b2815b0f7e002a031cbcd021a018c676404d8002013401bc0370519013600080bf09da13c40618717009a149425c86bb004e071c6f7404d800202fc061871709b614442428d6d01be000406187171ada0134735408f848a3b42026c00101861c5c064827b009a0774505824115ba309407f81d5040e00740478308809b00040618537017e013424983b718190136064827b0a6e13b468d8115070e013424a8c5b0176026a061c001017e136c2888485018612ec06f8001018612ec35d80bf097a1224735853702c6316c2ee40c3817e136c0be817101861a8c73a40c3817e136c0be817101de05dc000870d0d8e178431188211052060440780c30322067457688ab0de224320c0c8210f9620b441789c7103d05f60bb8001017e136c288848502fa037e14f80df0d4624444738eb9118e246c4848a4f1a262b02077c0ef030202fa0dfcba11055067647186f11149064646186f11141061635588d10b3e219a0c0c4db1c7a05c2077c1e3000202fc27689d11c6a03bc56585451d3505f638681a282e32444463891b0b2a05c20bbc00102fa02fc278818102ee39aa0c0c00102fa39ac29b80ee82fb1c340fa86ca82ef05dc5078377022a07ac5f94177884e10a424a849300162654646820881df000405f84ed03c62b445ff89d1092a03ba0a9c01b079e257208ec0ff030104361e382f315a103be71a8c1c81db15940c8856081bf243c4838d871eaa243a05fc001014300fc28d4095811201d45e68c1c811300840118caa807f1c3425d8a650ca235b4143895307aa261429785d3017900060008421012a13ec035803f08f61f8c231836106ba362437e87050792037c01382c915b22f340f8800b078e360c030847b064a357c008869317a100fe000809509f601ac631803f0e0a3ce46a1869880830ae4370403f8002025427d806b0842010405f803f01be03bc6508dc7014207743478061063e26dc2e7800b07ee128c0688ad9049e022410540a18002025427d806b007e02fc06f80ef1eae096c01281d7084201046508dc7023a043418a8cad014230e45a584a504920e940768eb308d620ac4178331033a20fa08ec0410002025427d806b017e03bc650803f0842371c06f81ff0d22018479683f7136d03b627d84210fc6118c1a8836700a23c2c14e80ed1c1232b408e8eb302a62bac68b898c82a7230c45088c1045e25da08ec8fd123223140c28914821b009427d842103fe004c03089b70b9e38841fb84a300161b7456c82570d2a1a3c06b815481df000404a84fb00d602fc06f803f1eae32b4020802705922f6456c8b4b1872187c0d88763198a361c26c83cd06f20d442b887d70fd60c2c3f986a50512235206fc02312e20b2c6588f4a807f000404a84fb00d602fc65680410842078c6108ad10c3e037c0778831020204346508b4b18720a8c352803e821b13ec16386e1184207c46918d5f0d2a1f8a080c0230fd1037e000809509f601ac0098c210c3e02fc1638bcd0dc232b4020823d023a05dc6a7823f00be) (ReplayFast.packedGroup 6 0x16141a885d900de047471a810b023e17842fb8263056e02dc133842102b6235c47f88b310da221c48e8909040612b41b98f5882b70a7c0ad86a3030323f423688e482b71a8c094c8e51cee221443588b1089e29f46694089806e2e240018e6b171200042d4808912b62152044c001023a0adc044410184b6032626c816f01321e6a01bc0370002025629e83d0806f00dc04a80c9000239ac06ec3b50c862652064c09503d21a3c06481d1091e030a064c003012a00040f4868f157a001401b802500460b64095801f01920374127848f0d961a4c66640dd8186127a064c3f307de29a2061c1e9098a255c4a980bd82be098a04ac003006e256c05a868f138a002a01bc001006e1a2429e81d5025201dc035cf3f154500de0018bb900d639ac00080370b5a168c2d7809503d20024002806b000605ac05b8421030201d41318dab0afa03740c78109019233ea05bc1e9000230b406180270f9e069465a4037800602540f4806b0002047415b80c31cd6000408e8075056e008471a81e9053a05ac1318cbd006e3a1c50385dc806f099c38c80010d3211ac21089ed0762340401b8dab0c3e02dc1a880bc816f27b42c38993021602dc4f686a31bae221442788b1037a21aa01bc69b0d3200240028037048e264c08f80f107220542061cc2d0fd102560018bb900d60254735895b0002168c0358003018601dc12c800b1a522f2449f40c38002168c0358003094612741e683b717921364636809701850256035800300020474044819d12b601d4616810109460c5c4a8408980ea022400584290129047603189f1132e161204acc2d093a128c59983cd076e1364005809703d60ef43ca406b8002056c0018001016a01ac00481e91c6a0b7c55e8095032204742d785a30b5a0dbc77a858b056e01d4069826304ce0a0c0c2411d8006000403581e905be02540c8858513e20adc03a811c832306dc32a411d94ba0004001806b03d20b7c04a8e35053a042c08f80d304c6099c1418e3d016f246c459886d110e06f4428409583d212a4246816b0d9a252c131406b816a256405a80950d1e2b4412b849d0946131c035800b062e04740db81b30b1501ae035800a816b10a46da40958016109c347809f04ae131c251806b062e0672001c001000616a45c48bcd016a108461a8a1d021a02dc04a40b580062e245e680010b5230d405a86390b060da40058b831cd502d65c48bcd000216a40c88715016e07a451e802700ea097c4da869b05fa02d205bc71517122f3400085a9016e002c213809f04b60734031802706be072c31d808083232e245e680010b5202540f48a3d0236009c31780750562097c13280d30322006404c8aee83230a6c062cd3d00cb0194062409597122f3400085a9016e002c213809f012a0c5c14c84a30c7601bc2c284d9034e0f6c1e98680813f126c24e8075013e018a05bcbcd03422c5c005806f12b6273a04acb8904b600042d485870b06002c31d81f1084e05bc03a8c2d16660982043c8f91226021c48140038002000c04d8bcd03aa02540c880b7038e39aa0fac369125502de012825b0b46007c0fa80b70ac6158406583d702de1ba20fac64317062e5c1b4800a83ab30d400041918002000c04d8e6b012a0004001809b03222f240d04191813606843008c5b1b1e01bc662868d0b9a128a04dc2bb0e1e275a04ac003000207440948191012a000c0e88e6a812b026c00181d112da000404a817d12b1026e001896d0002126c24e807503aa009c04d89511cbd026e04d81d10f7e0c5c13c819d032609742d18b2f0c2610fa0eac00312da34a41a5894483a31c3c6b6410d83d20b7a001c00100061a2c29f8541001601dc5e6896d0562255a001c001021a009401180030b5a288432183d0837b070c3f24003821a000c00081bd038e39ac0008025004613144ab834f05221a3c0f481eb12a228241b4834d05c1071e59280f3179106460c88e6a837b0434000819107a1061640e8b4d030a20ca0c8c96d0c8634a4799410d800604340c88bc91cd600040d0c095196a009a0cec5870b0606d432a4191821a06441e841938b5e048c2c34191979a000404a8d29001605f60be8b8283030dbc77a817d8c8a009a086c001021a056e29e8129098a2a8c61a4129800225b461a410d821a03cc1e8411d8caa320a08dc5850252034c4998026821b04341e841158b163bd4069893281e713144a98957098e24c40b180f2817b207441388191066208c27180bc821b0434346852b0c0a0ec43668d27093d04363478bb11306181c36640df847a2cd205ec9ab07c9021e55788c080d724c455040638b0e07c42c1403f86de264c0054003800214d42d18003084234ec1e3868f03d6002c71b85870b060de465f812307e60edc32a40038002168c29a80030e322f3434d80630046009400f803f06c6043451089930256032c32181a1048d018e00085a300061c6434d8bcd0a6a00fc0358063048e07743478427017a2ecc043834107cd02f62d185351e920682043cbb30682180451f8b9a80c72f342d1853500c617cc01080950ca901ae001871900022f3401f85a30a6a1b44035825b1666021c05b85630ac203c406f4087979a2bf4005835f066e2002035cbcd0002168c29a806b010e01d4013811b02460f1c24d8587013f0c5c005406b979a0254694802702b6)) (q (ReplayFast.packedGroup 6 0x14b4653409182021c2420d868f012200140f4819d004e13fc0d3c6dd07e636420cec709020202440ce841b0d1e07a440680cf03be07940028129057e31e437086df011e13ec30f81ab034e068434c847f02e2158c2b281990dc610ec56441a7976e01220cec1ef004e13fc6b9409188361a3c0808709012200d40ce81a709fe317c36e84bf1ed1069e20d8709020202443478035033a07ac406802d17fe2d1c0038129004e0ab415f84fb09de1b7c047861f0356068434c847f02e22ed421d8e508343106c0d0815d034b184c05241a18892111c49c8aa6833b07bc013819189fe276a048c1010836024427f800b0766318c6c8409182021c240be838d012105f6080870914460af411d84fb0dbe2d5c6204091820205f41228ca7004e023e1228709057e023c0e486e1060e02445bd417d88361a3c09481010e12009c15f800b18f21b8436f84fb0c3e06ac095837502b2274c0f680e502e20cf45da4171906220bc18a8829169605c44228849109620f442086f5001905c60b8860b02fa2a34621857e82e305c445f417d950e182c3ea87c9151905c648588f710ca100c37a8aad188619920acc41b0b822e540ae84890892110c5db86971c7d04ae19a847f159e38ea094c1010e12272c1c241018e12140467240c58c8a339a05dc36f00c502de092823d04ea297a05ac70d0d31028e38680a2811302ec18b806280f3128c24d808d00f1021e0008003010e008c28082cb00ea0e0c6318e4d18f21bf45e6808903d20b7c12f8265084202dc06982810189022603a82cb0a0200840118133001e109c0ee849d016e096c17640878006021c3828df71e61021e001800102e202d404381e3058e04ac094800700ee0404077825f09fe37d401386fd1c462f6411c808882570b1c2a0812b190a357c78b85848253000c0b88087058e078c000812902b213fc0138e230d26381a094c171010e000c000812909fe009c326800b025a14fc2c241718006000438482b918c6381c4b041658012009c1b7864d16ed021e0018087000213fc01382c917b2381c0adc6fd1b310376326800b06be2d42043c0b5000600040658101010e0564013864b01ba2b5c6cc41598002168c05a8101186a02d408080010006032c01380030002192c4ad800b03ea2b5c6c141018002000c0658005085201dc4b680270946192c1da83ad15ae0402065c2c91b71021e00081290a82000c013864b003e02ec3728a210196021c37f8058810f02d4094802700021504001864b0b0628841a886e5003e034c06589f50dce2b5c06e80bb03d205640ad849f04c612941338b4b10621af4401878f0d4a021a0adc06f049e34aa0acc129004e00042a080030c96160c1b6801f023e288405a8483154904a60018001186a045208dc3d30829045600580f3023a36e401340f38c960da42c140b5800631e400084ef0e0e27d44bf408981122ccc55840958a6a0d9423d8011059d000e00080950005028616c800e8137261468d400380062e2428d403780420682001c0030142000401b80b30136146a050c003000202d4050842708521084079800b01ba143a079c4950842109c346800109da05944ad40c387c2098a050c037016a37240018001018603cc2d181590142037401340a18002000c01b80b51b92030c07985a302b2009c6e485a302b216bc050886e81e702fc031850f06d63032061c0011b9213b406185a302b2009a061c4ed023a05f427681911d2102d601b8003000239ac04d81d105660ad424580271d6e030c1fa8c83017d00de0018001016a16a45c480bf006e28f401380750166082473540378002000c05a85a9017e2e2426d895b185a03cc3178bc3006e16141a88b73021601bc08a84f109fa069400583b706be2fd42eb8ba3094a2ccc2f0811103c6046c47388ff116621b448e844f1622357208dc6a3025222c41548884822b04740c8802681e70ea405a40bf87ea0fe42c140b5800600040ad80b5017e00240f482df157a12540b280210166082432a811b18ca045205fc0b512b2000428d80b502b6000c26d8c2d15a205c401084f109fa01d4059800b01e619540ce8c830b1a16bc2d185ad06a20c5c5d18bf5094a069c05f40f381e6278a0cec51b15a2000c0ad817109fa13c452e8001016a002c01084db0caa06742c2835106be0c5c0978ba317ea085c25281a711ce23fc48d8ba5118d069e5d186ab11c2021c607844e810f021c46841718002000c05a868f02e2002c01381bd0a1e38dc17c8efd038e26041308957034e254a0e3c001016a122c24b826b06420f641cb41bd8e1a12ec532895304a2069e1d784a082e3002c0d380630e1a12ec18b8a6504a212820b2c02702ca099408e81b70b5a0dbc5bb4159996a19140b485df092e0edc0ac8170834f143c71b8062834b02c40598a5a83432544007c00f04c9064632281690bbe03bc5f941858356069c2c24181835a06c42c2415b80060004012886f07ea0fe42c185af02b61a3c5688d5882b70094011868d12b612540958d2e819301ac00540a195a204ba01bc1630bfa1762001c0a1000200dc5c480030d12150429e8c3500ee25b403584a304b600941d680c880d701dc035896c800700dc5c480031cd5045e0c088d4816f2ccc577808980322cc2001c08903d200dc5c480010b52000c14e81170c5e2f0c0b5871301ba) (ReplayFast.packedGroup 6 0x16408a82431062207435280c710cd04561238c2d008a30d206ac0590196019434a8114814f019403c80a70836110c2458de9088e016404780d50b5e090c34c8e3b0db207ac23840d5848e07f413f83bd12c5029e28084ff00b21a54044864d12c50226581802680cb016420d8065011214d42d18c0b067a1a3c21d8e51006a002c06a801f1d46161a044c06500b2022409080a70d3620340d241218836019460d80590112048c21d810d1d8e14cc751812082471a7434f86fd0349048620d8059021a306c21d8d1b12c61934164800b1df61a445a841058c961d02044c70517210196032815b0255019602c841b021a019429a85a30d1e30b4076869b03d62ed46f481210daa390c1ca85010246009a032c06509fe140460b80650266016427f8501025a106c0868ca7011230b45628e26811301e45b4850109fe0164047841b011207ac03b802700720ef432682c900861b7c1588c908113106c02c810d020a140426d8079011e258c32682c91c0e002c37386fd0d2214fc044858503020614085813d17ee112209ec6131696289c2528de9032a099c41886bd1006201440387cb0ea21fb43e0882d105e20a42a6881d169a05f433581c3155a04f41c088588267106c34e84430db211c40f581dd1c7504b62d78c890d361b5401381231b8203462c4853f08b1019602c8065013f18dc4c7406580f2004c068809f08360164653812d083601640868079011e048409f86fd02661bf43098017020a0194713824a80cb032c372864b00ca009a09fc05901960456072813e813f01640658ca7011e106c2d7869b0dfa1c14716811f0266002c08a853f01e6130c04f41338836001c0f580771e82019c4b6843d00710456005853f022a0b2c032c07500c9034665380590836307c64480d1025b30b45628c3481a3106c223803b088612941df808f195a2d2c03c88310f062d3440b80c784e2034203cc0590836071c03c853d0c82257c5ff8ad100160edc5b787fb1af223a46f486fd096631fa03cc41b00b2071c063823d047201e429a8bff02ea002a03cc0c700b2106c0968c1b026601e427f85011d4605cc25f8f27004e1a540dd41739a2a258c3268bf080f3306c0948e2f0a7e01e4582868f0dc2086434985868267306c20d8059038e2b4429f8d15097e3a6a096c239047a016409681330d2a03940dd8da7034e0162099c41b00b2071c08283bf0886111c71d84bf17da079c014813309fe140401382cd1b2d04ce003808f08360ab47b48025131e05cc0ec86131d7904b611c8059058e078c096869501ca0e0c0de412d88360efc2218e3b08e22f32063c41b00b2071c009812d0a6a168c5638bff00161a6c19e8bb5018e04ca096c41b00b206440e3812d1836366c0d0843b1ca2126c5fa8533195e0704751869b00c61b645c941a1983e1a7c60a81a4825b106c02c8191002606840d184ff0a02070434d86d90daa009c0968be51e41070628084ff0d2206f601381bb859a381a0d1c41b00b2071c0478e0d03761a6c37e87050c2606f40ec81a30ab62b146b4800a83470a5c0e081208343016420d869f088e068c0d084ff0a022d5c1938e3a838f079416f41c182e63a820dec1251c5906ee02c8691034f03947a286dc8347016420d869f1692111c0d08e3b03b635a472f41a183ce2ffc0148579044d06461638ad103c615041128e23195e003a0bec8451082317441e417b98a20aba0acc6fd106104ce09080fb02ae06342b4412188361cca063c4ff0a02048202cc0590dfa031c4184129861e38ba068c9fd02f5031e06380590dfa106c5bf837701a103be20d84ff0c8e0ed43da84a30a863a62068c0ef17b2106c06880270a8613fc32387b481df008c65c40d197b204cc005802700ee0642063c059014f1bf4789405982fa01640d180c700b229ac5b186dc8123306c2ac85de80b3023c20d80ef0046009427f89cb0dc21b743bd829d132e187c1f683f31cc2126c25184a51bd212dc0d082c700b2095c12782591696184c34780d1020632b45f6812908fe024405388fd03822392053c15904e2029c0bd8803100a20243b087ed0e5615fc1728d67037636da081c2431b1903463bd861303b2065406885470022040c23f8b52820738246568b4b0122069c48c8103120d069e18a81a71cc9024645780911159069e0d383010357295441741a7918621cc45e87b31079068607784ff0ef62db2077c0ef0342194c6d386dc834303bc09f8ae316d906764c786df0a020b42077c0ef0dbe0b24095417d901a3c4a094c699083630542238129034905d619e8bb50d2e38ea077c1b7036203bc6cc81718836130478e86cb18aa332c22440ef81de04aa0aec47f0d0905663058864825720345b6412988361a640ae8446812322ac45381751149023e384808f0122039627f89f481231c240478ce30202009a047c0e50e12023c27f8c630dba191c5b6408f811e03940808709004e0afc0f78df501de2db2047c1010e12106c04784ff18c6069a047c1bd012203940ce812902021c240be8027057e023c37086df002213ec30f81ab1a4204ac005853b02b211fc15789eb034105662e08170825702443848101025206f40be8027057e1b8427d8d210dbe06ac30f819d011e039420d8539025605640b8c9d302e1039638480e5051d06f649e8090833b12dc23e84ef18f2)))) (q (q (ReplayFast.packedGroup 6 0x12422286c30d7e3b7c0528e8a82671bf401882b111b220ca091c0510dfa1c3438786e708ee106426d80b102f201842868445004a1b0c16c8abf10660cac407876d042503e623b8115024604a205ec6ab0d5a23ba052c1e9017901762d7812b0d2616fc38686fd022e11dc20c805d19de04541df87b90d861afc0818ee70d1602944cd84650a0e34442eb8e8a814b017467787b90b5e11dc2df811502561a4c3618ee70d1603e411b8419002638545a4870f0dfa045c5218021026e05340e283d080bb16bc09586930b7e16e409481230266076c02e87b90d863b9a02ec477083204ac37e870f0b7216fc34985af0252017402f813d08c2076c3868ae1008e029462b8ee7003902961ec8339014a3554005850d1a9e0094337413d984e0c3c502800b099a0f640128d4f1aaa0b5a099c5bf0b5e04a42dc812300ba04cc4e08c27003213340248ae08267106423b85b90b7e306c09685af0252048c02f812b0d261c3438786fd022e141c28680250266111426686bf069224941e8413380ba004c0248019002e0d2468a81d70012041c0a6821f0d1d04b660a84c117ed04a623b8419025104ae23b841902ba2eec34e85b90b5e090c11e8115024604a6618899a824711dc20c811d0243008c0588a05138104760bc8061088a001c2668348822f16f43858bba822b10642238e3b0052001c4cd8f0708c9043666f89b10f0a00a402d8c150a1a2e141fc81451c49041636586070ed10406197882681ff1c3436486c7050a1da207ac5af0d3503ce2d780b681df129c21840ed81620372072c35f066e0e82068c333004e0d6c06840dd8a1200d428740d587b6134a068c4070741032e1198113130e2a1a064c1dd040e340c0238a1e818f14dc2ff8839018e0fdc2bd86571a223bb2063c5370bae176418b8d111d82169c2b380cd0ff238dc2128cda814714dc62d856701fe03dc61d816c80b3235c5728908806b016401a808709de00046a380a316d9027e2d38c4a81130b1c370408196b21eda02cc0590dce00d4044800101ca020401385010202027c65640818dce338c703864d036606a465685a90101022602c86e7006a0224063800101ca06f2063c50115e1031631f8f368113016437380350002039404481010e06009a044c0590dce00d400080e5018a031c2d48c97013e18dc0448501033a1b7c4f881a914620e2c2c440c78e020162062c035010d016602c8035010e3c4a05dceb51a55016601a808700b2000456b8641010902464de875f03e610c2047c97b171d01e60928e4280ef150408f801e80b3258c27d803500f22f64000809119661bf403b8059011e1aa408b4059817600d426d84fb09fe14040cb807917b21924000853d0122073c65987090dfa01dc354889311362224447888d018a0d4422787ab0f5a26f43ff87bd13fe0162062c89b172e018c44a85ad11160cb45d78a82817701e401a80010122056465940a78a7a16bc0624091806a000429e86490a0213fc27d81b3035e04743d885df0b5a367a02cc893113622744468ccf1ad6147428c8059170202442f8846e810327bc2c48081071628c2048c4ad199e147439f82730e6901e64168035010e01e2047c89308da223a03cc6b3103501de01a882080771b2c01d86c680d700b4005406785923872032c5350d1d01661e283c10a3100fe29d80f50ac500ee4e68c28807314fc079403580b200d401c84fb0f0900e601a847f00b216b434c86fd1e2600d423f80590b5a1a643838e1313ca106c086803b007e032c03280230c960d8c6f68a2118422d44097868b1d9e002c0a2807700ce0e8c220803880cb106c0358ec90836110c25f800b082a0d7c1ce403f8076106c02c810d006a11fc2d6869909fe140436c802701ba07ac03b84711ca2110a01ac059083600d427d899b13820db41b5803f00ca257c726803105aa0874030406583ee0eec15680191b1500fe02c84fb13820dac1b6841b021a00ec064403580b2023c20d8079006a14f4320803b00ca13fc280803f004e3a8c77e8b9701221762032c6410a7a39340828ab506de1ec42c18a570366320a01fc0350076016420d895f0c8214f427f8501166e05942248edb005a2fca01dc0590836257c1bb8bd903d603bc0058963195500d603c8059011e106c032803b0a6a168c34780a7018e0cf40688105055a3a8c05d80350b0e008401f8d5881a313fc28080ba818f106c07685651bd207ec0678449005a07b2053c41b00b214d434785a3021a0a4c61681eb00160cf407685650ac22ed46f48143089216ac0cc8048807701e402c808f018e029c063803b00ca01e402c841b022a03440948e2f000e002429f868f197e090c0f640d180ca00ec08a80c7183601e402c808f09fe140475180d11e4e1a54013864d0111031e02c80c7193600ec60d806500b2106c08a80d5019638bc29f80f305310356032803b022a106c02c810d183613fc2808ea301a2346c06a41158d26029462a861281ab389c03140d1897e130468a8613014a018a063c0590076306c03286950d2e10ec07283831a363a8c61a8062814f1c142d48637011219b201dc0a7077e00ec5b640a78076019434a812a8113039436e86df0a020b440d980d1023900ee02c803b0e0a272c31b8383011100ee20d88c9014e035422184470076129404783bf195a2d2c032822d00f2) (q (ReplayFast.packedGroup 6 0x2c2a085c64915f1033626d8087019a1b7437081b70596009c3238103904a034e358882c819b20cc043882509be209a064c087104a021c268870f16120f6c13e8303057202f6356883281772444459888710a20dec44f40af82d63522031c46500c6118203cc027025e21ba00fc079003e04944908997015e089c1b587f68173009c27a8d72816b0ae415d40ab8a6e17fc363856107ae286a04bc479016900ae0b086df07f21b82012c02505b1003637e805a800700ac37e805b001a001c002802b0dfa000c20d813712da346c5be8135178d003601586fd001a011a025c6ad11d9011e043805a808b1bf401fc0bd11e61ac448b400d809635540158283001a276430780470192326434a855f0895003604b804b1aaa00ac38581dd0506003401f80ab0172011400e8617008e376a022c02b07b20f541df80450022048c34983a6817300ac6048d550bc21c2c37e870f0e1a1b9c05c861707b233bc1df8443008a1a2420e81230d26289c5018b99106615544158623179e0e640d5826e817324c430280471a9502ae0ee8283035a034c58984e9008e24c201fc02b0e161c3c3ab81dd05061a54348847f040a032400980cd07c218140b781ad02a900360158097009635542f0870b0dfa1c3c38686e703ba0a0c6838263053a02ac01f82070192336430283cf07b2106c24d8cef077e136c5ad850f0d2211fc16c8eb707ea2d3c0058c3f16a2042c05c88ff1236245c48888e7001a231a05cc6230292203c3eb882b1052361c2b9403f83ba098c055823919f21a4c34a803f05b239640128e0b01721a2420e8419083616146878cd91986112a05cc443088a0f6448f4097809635542f0802b0e161bf4387870d0dce0774141801b002e181c0c386110206032468382630242302400882390d261a5403a8c3708360efc16c868f1a2a009461a817b055e15544cd835109b608d4443891b10a20504488404b80561c2c37e870f0e1a1b9c0ee82830d7e04dc49b804b0f72133c08184cd02c6060c0af8011040a082c05c800b04721a4c34a8439025615a4347802302220c6c29f841513820e7c2aa882b105a09bc05e891b11ce231c2f1800c809702ec06681830016012c04b8133040e14e43498d250ac1012e005804b003a081c27483d70d261c92015c2830d9600ac0968035026f1304001402b85061b2436583db01b60774002813315ce0074626802b1b4904ce00b809709d104b614186c90d960f6c06d81dd126e061c3dc801d0176025c06684e88257077403d83bd05b22a62090c1dd0506048207bc0f71509048e0ee8283040a081c56283e1008e04867028d06808b07741418243164e3b9c10380c9008a011c3028c4d00f60084055816f1a0d03de3cf8a7481b7077414186c90d9626b44ec8611011a3ad407b80da823b209408bc6b5103502062798080821b17fc29b8c0281ff24c436640fb81f603fa082c74f0faa04e432f857281f7255408240f9957215da061c1db19f9018e22f80b100c502fe4e680d4816f16bc0ed8e1f1c6202da00fc92106d604942d38535003e01e451d800b03ca28945238a3481730f5c1058eb50882134a050ca070132150c2b383d706220bfc00e4073806a1a9c4124065802e135a02ec821094e209202dc83300931ab4412404383ba1c2c67582830d9227a475a808d018500fe131825d01563232016c073042100a623b841902561bf4386805d0d3e26ec11e8029021a00fc02184cd09821b0c016868b0a7a14fc2a08d15088e3aac770899b06da14340888e8a805b11dc20c868f009202fc28680b108ca0dac1a48447005a38ea024c477083227044cd836b00620d2471d4043807e017409586fd08ee1a7c11e870d0052043400989bb0e1e045c20c8cef15c2306c096804300b60c3c1b683490032006c0248d5b005a143401081d702a21604347405b8832119423080b10239010e0a180430692345458f40438032006c0248005020d00fe02e812b0dfa11dc34f823d0e1a00a4086801313761c3c08b8419017214d41a2833d00b62b8401f899b08ca0fd402180fb01e23b72021c33d0a6a10644d18563178e2764308812d00860194286800b161a00840eb405b8f721afc10a403f9d5605e40788077023e00844d186551c8500a623b805d0d3e08f4095870f0dfa00a405c8343067a04a401f8ae1024205e201fcc370f721b0c35f80fb007e158c4d1800b0d16016c74583bd014102e602e812b19de1ee435f80b8805311dc02e869f047a26ec095870f0dfa1b9c08b841901f233bc22383bf1c7613343dc8bed000a001c014802d1dc2266c34783511b86136c2a38da1026d03e602e847713761a7c11e812b022e048c07c89a706c21bf44cd870d06a204cc28680ad05aa0cfc19a870f0dce04f44a98e9e827b266c26d80f9134e0d4409b413389b603e419f870f0dfa1b9c23b8419182a04b427e8bed178e04cc09bc8330656203c3eb86af113622543ad88968267053c4a98df1077a0b62091c47700ba1a7c11e89bb024630542608c07016205e2091c05d08ee26ec34f823d01f20cd4116812b0e1e045c20c812313820e240998017099e2b846ad8ccb1d5605e401081d7161a133c366868f0a8a2732099c0f9067e048c4e08dc308ea30dc19a870f0dfa007409b8d5b00b600c401381330d860ef41694137986e1bf423b84190016) (ReplayFast.packedGroup 6 0x22416384db0dbe187c0df40bb8d921a0c09a4083802a16ec40f4059828a016a025c82b028e20a200bc01b002e134c367402d818217e46e9401d828a05040a181f9003a23ac3568908803b00542d4814303f2007448880150b520514025401d8e16050400a85bd0b5216ec0a181f901a61ae400e814900b220ec4388113046200b44448083007e355a02cc14303f200740a4814500b221e4356888680b300542de8d950b52050c0fc85bb02821ae40a6885101760dec01f805915fd05360a280150b7a0aa44b386ad1085052600a85bd10da20d442988570552080c4b3401d828607e40a2801d10da04ee356885e803b1c2c0a080150b1a16f42d485bb028607e4069801d0ede25d4393876b0f9220ec43881131b8a03a41188149027500763b5875f0f921c2c0a080150b7a16a42dd814303f2034c6ca814d106e00745468267177d05360fc8145002a16f42c6814d10861ab4428414d8ede25d4393876b0f92044c6e280e91cae05261bf8be681a722f442c883d114221cc45f88c701d208c408982a918e6034c3b585e10ebe29cc36441478e5a129459f80c08287050c0a2c0150b521c2c5718000828700542de82470e161a7400a85bb0b7a05040a184830996207c4148819102e208440d8815103a17ac13441438e1611f401f8e810056024e0a2805181c618c4060403f8e1601445224015802a1c2c01f8ceb0cfe1c2c01f8ceb002a17e401a80c0807f005430685f902821c2c30d87b9012619c401f81f90dbe1b74071869b05ea06a406e81d3006e342c0154093802a18343dc8957028217e430d8093006e0302071c6df01661b72049c0e30e161a6c0a080150bf2183430d803f03f2050c0498145804e037431f898e812718342fc89e9012602344ab8a07028a091c4fc80c0828b0b041824143965225ea01fc0150bf218344ab803e81c7005430689570bf2000c060ce1706fa226200ec85310fa267441b40158e161b1c36480990d32030400e89c912a6062c343852701c611fc1c58135006a00545e180351d150306385869b0132006c06084c9099a0f4c17d83ab006e0b8c14a41418e1616cc30481410d361b1c364809903160bec00e83d707a62c1c0a383aa828318242d9870b0d0e1a6436386c90a4e030404c80e3003a0e4c0c78b0680c711ec2d68365125e0fe4031413f8e12353206ac6cb01aa1b2207bcd751af22bd2050c0f7014103f626e8a9c813f14d412180fd013e055c0c680fd18d504f637e8832826b1b1c5d486c881b7036c2ff8ce9135a267c04c80a281eb13d407a413388560f1a097c3f901b904b63878b3a814314dc2ff89ad0d8e026400e818f01423042095c5370bba1fbc3fc8953006e2faa091c53d0b4620e44d185ff0006254c2b086cd1d8200dc60040f78c0a1b1c4c283d7021903d627b802681d714dc2b085630fde1fe4073ca2d07e61762012c0230049039611880d3951a285c4b340cd8d1217641f985dc81931a242118421015717642ef83cf0771029e08089e71719015e161872280a3254c38584cd19d501360f58d3280731bf405e4037810e1344006808709a200dc01c85bd010e134441286ad10661a6424180d30bf218c4364867d081e254a01cc1f900b500de01b8039047a206201cc827007220840cd8037019a03242528a8f014e014402688830df621c2026c04d00ad029e52e80519052014440f405795f20222028c0f7105d00e601b8821019a129401c887b11b61d7411e82e9117603d447a872d11ed00e601b8051007216bc5d340518eba206201cc037104203340648087094a0144476890d11be22fc7b8887f0806378c174803880a32e8c04380371042033406484d10006129405388c3117222844398859116e078c11e82e90d3622f42c680570f7a1eb465280510d5a089416388c680af1bec66b81e30a3a31f420083ff198e015c3ce87a310161ea44b487ed194a03ac0288b81044a18a415582c70371015e37d8c7d07fe14742008cc717c610c419480e700ae03ac3e580aa80af1c8446587470fb6015c39e8ca481571fac37d80eb0bda09b40bf87c70cce067c3d48adb1949029e053872d015600e41748882814f21dc05387bd05d21e8453a88dc8157293c6b78a9d0f5e00e437d89750b7202ac67940a791c6229437d8a8480732374454890512021bec54e403790420334064808709a2129401b819b104e20bc40e881f0df62a143de87a1020629d441485b9175500de01b8821019a032404384d100061294413882b102e208c417881d104a1bec66b86ad153a20cc40f85bf010e13440018817104a20bc41184a510562e3434d822d00720a7416582c9004e0f7c358882d015620a42c7809d137a01dc21985e11556024204ec76b0f5639ec55440778f9226f47084039810e134434d822d105e208c0018817094a20ac5c686e10dbe0fe430f80dd013a3d2c05588290b1e2aec1ac83570072099c4b28c7080731e9401e80910faa25cc2b94037841e021c2d780f50d32048c2418047014e00e436f86e11c0e192c06e80ad006e07a421582de806f134401b800f0a7e0d7c3468587171605142698953082a03944e686c880730b2c16480270c9601dc2d889f507ea0fac01c8e49028a28cc1d040a78b5e190456980a70a7a32cc0598a208247021c090805a822327dc088412193ee25fc088c6e11c0e))) (q (q (ReplayFast.packedGroup 6 0x185204ac64d17762be42bd89c081170084165800e80df022c002406b8836130407f806f18a60254035407d899a1ee4260895300fa0292054c6c9139a035204bc23b13be0acc04b8b408083283402040a79ee2005448640658fee3a9464e401b80360192051c0a30b3a2cf2051c84d0b262432035c41b00d501065d585b9008102864828015120d01ee68283cd00f5027e2ef83f10155026e0f18dfa812f2c740024095876e2542049c08f1bfa2ef2047cf190d8d01ee004854500f50126024881a810b256c74c84a10aea01aa041c8f1010e3a32022c5b7008a14dc2b185610ff20d0419b807a80bb017441340818a6e268c2ff87f90ac2039c2ee407b8bb217741f983b880f31bf434c407583c6274420d8ad117fa3b2c74c80510942317c0138d61159501b61f885de803f1c3407d4013803e004a035c06b077a12744b584a080d701d44b7404b8dba1b7c1648af8800f001c40d80351b99001e025803a800b001c0548004800f3c0c0548006802702dc009401f847a007a031c4a701f9018637e86de805300d4014405f8b1e041202cc7f71275015e49182ee80a3078c02b404d8c8229fa005c06d001500ce019800a800f001c03d4005800a01ea022c5ff008a00b2025c70700960b2c16480b880971c1c37086df0c9203d2024c03517b5011602280350bfe3a32022c08718b601bc301841b1bd212841db8951141d010e345822701ae3272020cdcf0141005e29e86411966351c569801701c60b2403c80dd07e2265201fc365012a1f64491806313e5004e2d7823d07c6071c0098c3314820624083403b820600d41e84031806a04dc04386cb12a6026c0b8402f8386044c2cb822f01d2262409c861f0e9a1b7c49a829d12cd00a60f182c701121b7c1fc8f4b0ca637940d88c3d04ca0a1c017807a80330064419842100910076346868901e50066210842300520064018803f003a11e427980810dba00ec58283f7008900ee2798c471b260584786401d884210640148019006200fc14e8041002a20ac0218b05058e03dc28180bb0dba178430f803b003a0c5440e8119105e012c02887f10e56206c026881680a305dc60982e6809b2e7440a404b90c221144498a770f022e72022c46704361a7201dc0bf0075010e2108031007e010c4bf8d750205010e20c8029003210840208031007e058405d85e1008a208441581011b9a010a022c015084200a400c8031007e00046438d3508aa1b72021c8911126225444584a7149501062108031007e10840208d75106225fc5a14031884200c428186e11c561bf40204031884200c4370803f8dfa00b2018c0310052248c346868908aa1414013803f0dbe1a6434e8b790296091a01fc4210a0a1bf436a803f00832d94418403f9246059c0644031884a108c01885050a06117409340318d1a1b8437286fd006232a4418894316fd00c637080190dfa1b9401886471b3100c6211868d06e207c402f8d4508cd006600c81110dfa1084016c82500571a9c41840199246006436b802b160a0db4534402b80321b5c01584210dfa1b642128831168625fc165836d00c2119a015c6890d22115c2c140198f86048400c40298e12108401485050a06009c0f7810280531c2437082c1057e009c6ba8041003310840604001803a005429b85ff0052168c0158001005a028437e870f0d221c3401f80311246108c21280431d822fa43fc80cd0bb20ee432b8019079a00840db807b041231ea021c423124617fc0868d051aca28dc3418bea807f17fc29b8d11021a30bc2eb403188c2119405885070a1a0fc42eb402d805600a429b80150006036c37e86930d22031c7078923141e2b0c230846503c23372015c0290b4617fc00a84770832283450786fd005633bc08a8b490006028a015c5a30a6e0cf409480310016079406c80610bba17640108db2805317fc00e8097134600a4015847708321a7c50781fb019e01ac4a88c1501d500ae29b85ff0ac2268c41c8ec100063002014c5370bfe15844d1833d06760c4441c80030255007601485b9012e007401585390086004c01f802d0bfe268c2b0833b062204aa021c4230012001c1f1847b06ba08f4230846501620e3a01fc01d007d00b62dc828b0486030a015c5b9003a00ac0148001005a20e4060402d803a00a4016800111b100ae00e802b0a6e00fe0148001020500b609e819a805700a400e80010b72013400580f113462664022819a803b00a429a802b009a00740058cd5023e26a200ec02b007e000c01485b9012e00dc29a80150012108c1b58b5100c62b440c9802d003900fe37e8120805b14d409185ff067628fc0a983dc803b007432a80230ef100ae29a812d0b7200a400a802b172e064c49089931246018c0098839013e007456f800b1c8e3214740402b805216e41b288390109007657c8eb6802f14f4659864115a602cc06e802b16e20fd45344015802a005c01f8820802f051408e401580b200542de801d016a051438582a10086009c31e86df085a31bc00b897b07e200b2021c0150b7a007405a81450e16014200ec1450e1601640fc8043009600ac00e87110125012e02c80150e160314025808f0ce5012e02c870b0086020c0fc8145002a16a40a084db0096208a021c08300b207e421680150b7616a42de858d02821c2c2658043014e120c411869d048e) (ReplayFast.packedGroup 6 0x2eb402640018012004c0028087000e2c240018015104a000440c800b10b6215c42e886110d204ec031846d1066216437e8045011e1b2409a8863002e187c548824d001d005e41a859703863c7c3d980cb0faa152c6a8400b80b61bf436482670015004e002808709b6139c56b86fd14d61b82005c015105e206402d86fd0082002c45188cd005e20fa005c0150ad61ae4020801300b620bc40c800b1152237447a884716c208bc23681130f4a1f9401e829d054e0a9454880f906b224a4052810e8017206440e802f102900260028087000e2c2400180150002206437385a514ba0bc4020808f0d9200dc1338017014e20bc1a98789114a229c41d846d022608c407487a50122017a003c0070006005435c8005010e000440c85e112aa24c42ff807f0012002c04784a5006e023400c868f0046098c491829d0b9220bc023813f15ae25fc00b84db07be004c00d8f6f1ee20d4c07280211089006e002800b011e00dc35c85ff002a000c0038955126200242528001011a021c00c80230d1e248c13185c9008e04fc00b801312fe0f7c56b84db053a20bc03f85e1103220ac41388290036008442d885710ba20d4101846d00a6044c5aa402181ca20fc420883b08da08bc03b809c8037006c42d885710ba20d4101846d0226070c3d98967013a2d54314876f0f9226f46a88055014a1c9c4dc832901c1006e072883f108220ec78a846d045e1f2404e4019800a021c41280191262002c047808d12aa17241308a6b01790066498800b000a001c4aa8009010e016c36f8ad704aa01b44bf4011800a011a005c00500190026345800a800f00140438001001215140b5801112aa24c457e80af011a01a404781d10dfa001c0124011800a021c0b5882500f600e4363400f87b60f342ed4005800a003c01686fd0125003e002805a800f250c6464005806a20cc20d837700d60f0a000c001000a00d401d80750982146a002c8250056016c163800501be000437e80930051001602d82c70002078c00c8031000a1bf403080110f72024c1fc8085050a019c0134005800200c420f801900b60b1c04b800703c6006c0198099004234f43a9800504ca06b4098895f001d00ce16381e3187a27e40468005045606b4098895f02dd00c600c800103c601f4016402181320a6a00cc05b005a0b1c00380010dfa018400880ad01260254325812f01da289455b40139062005405180a11202165c423400180e6000401d40118dfa0222000c0010032021c030805a8003021c000804f0086004c35c801f002a00fc0f180210262004400c822b00de1744241868f00f200cc7758dba8023021c008802185860142008c03f0026004400086b9003e2e3430f8087009e010c412813100420a7416282c70f9a009c419803109ce0fb436983a1101e0c8c3d0882701de2082010c1e3004208aa027c42b17f900860438051007e004c0088043000200540f18caf00de082412f85d10042254c347803308ba0c4c06883e91dd61a5404440138026010e0068087104a006465980bc80472c6c06a400d810e0032009c087104a00e40098019810e008c4124013811e1ae400f8087007e004c34485450a86000c1758019104a078c03785d10dbe02f200cc08f03c63b5c046893115ce134c1278253130a08ac2ed80510261004e01f8087000220940f1868f0856004c64e8693011e0064011c2c7017900660f1822b191e04c449881691989004e043800108560054009803f0b821ae400f803306320c4c00c80210d2e38643498dbb073e023c011811a804300fc04381e300de088c0b481308033021c000842b00660b146dd401380021ae400f8003007e021c0f181330082020450785370bfe1a4c2d18c8f044e00cc18e831302190006001803f010e004c01d80810b6e0002009c03b003211ec00986b9003e000c00a803f010e010c0278ad106ee150c02b8ea500b20d840328021058a01c452940658d72007c013850d0dfa35e2027c0150136248c0b580ab1c6a01ec02880ad0cad010e30389550212010c3448923084605ac0418afd1c6a30f4110836108ce022c04f404392aa24c40f18ad106ee002e2a185cb0016098a00cc003002a00fc0f180190076257c02785c10085013e001801915a200fc35c801f010e078c4af80b106ee150c03286951d4a1b2409a8287130a013c76b824f04a608ac3be85da8087000c00c8ad10d72007c00a808703c6010c05986bf140e02a406a85cb189d02ce001801903c600ec047895f0d2a02c2021cad1002a00fc04381e30d361b04059804300ca27340028263077a38e2059c1e312be00ea032c3770a86019201fc0730d72007c01b803f015a011a058c00300322b441bb85431d4a3c2402c40ad8dfa023c014403f847a021c0928d5f00b5004e2d68013007d00c635c801f0dce00c47b04029802a1bf401440ab8a8a354a04dc92302d6033203ec4cf00f9022e1fc8eeb0a190216056808a80df09741328287000901460f181b1036a014412e806f0455020e0f48e9680e7208400e883080d7024c260806b12a20212035c4c100d61b041cd401d80e6020a009c01d0025020e35c842d0105011601a8044812f04fc384823b0112026c4ef83f91af5007e418801f015500c6018827d012d007e00f803a8157001c7404025804a02aa052c2330fb61f7439e87550e56)) (q (ReplayFast.packedGroup 1 0x6000800500e500060028087104a000405e86fd009629ac08586e080030014043805d000a000401b800d011d00060038005010e000400886fd1056) (ReplayFast.packedGroup 0 0x600040244003904a045c000c03b0002007c00e80051041))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1804687 : (runProg 6 (evenMask 217) (s1804687,get4 s1804687 0) p1804687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h12 h60 h61 h76 h122 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1804687 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1307,Z2025,Z2785⟩,⟨⟨(R u6 Z644 6),Z4072,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1513,(R u124 Z2266 124),Z2908⟩,⟨⟨(R Z892 u66 66),Z4147,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1635,Z2424,Z3293⟩,⟨(R u70 Z1086 70),Z1812,Z2636,Z3617⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4021 u12 12) u76 76),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1365,(R u121 Z2102 121),Z2807⟩,⟨⟨(R u7 Z706 7),Z4090,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1537,(R Z2327 u125 125),(R u124 (R Z3103 u123 123) 124)⟩,⟨Z929,Z1687,Z2461,Z3320⟩,⟨(R u7 Z1127 7),Z1848,Z2666,Z3710⟩⟩,⟨⟨⟨Z453,Z4038,Z453,Z453⟩,(R u124 Z1414 124),Z2161,Z2843⟩,⟨⟨(R Z789 u72 72),Z4108,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1570,Z2361,Z3199⟩,⟨Z978,Z1731,(R u121 Z2529 121),Z3384⟩,⟨Z1178,(R u6 Z1918 6),Z2696,Z3762⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4055,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,(R Z1478 u125 125),(R Z2217 u123 123),Z2871⟩,⟨⟨Z849,Z4127,Z849,Z849⟩,Z1595,Z2387,(R (R Z3260 u123 123) u125 125)⟩,⟨Z1037,Z1777,(R Z2588 u122 122),Z3566⟩,⟨(R u121 Z1252 121),(R u7 Z1973 7),Z2753,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1319 u122 122),Z2040,Z2790⟩,⟨⟨(R u70 Z664 70),Z4077,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1519,Z2304,(R u121 Z2942 121)⟩,⟨⟨(R Z897 u66 66),Z4152,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1639,Z2430,(R u124 Z3297 124)⟩,⟨(R u70 Z1095 70),Z1829,(R Z2645 u123 123),Z3641⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4025 u12 12) u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1373 u123 123),(R u121 Z2109 121),Z2813⟩,⟨⟨(R u71 Z723 71),Z4095,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,Z2335,(R u61 (R u57 Z3112 57) 61)⟩,⟨Z937,Z1701,Z2482,Z3337⟩,⟨(R u71 Z1144 71),(R Z1874 u5 5),(R u124 Z2678 124),Z3716⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4042,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1428,(R Z2168 u122 122),Z2847⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4113,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1575,Z2369,(R (R Z3206 u122 122) u125 125)⟩,⟨Z989,(R Z1742 u66 66),Z2541,Z3427⟩,⟨Z1194,(R u70 Z1935 70),Z2730,Z3776⟩⟩,⟨⟨⟨Z609,Z4059,Z609,Z609⟩,Z1482,(R Z2222 u123 123),Z2884⟩,⟨⟨Z860,Z4132,Z860,Z860⟩,Z1611,Z2401,Z3266⟩,⟨Z1045,Z1784,(R Z2593 u122 122),Z3572⟩,⟨(R u121 Z1260 121),(R u71 Z1991 71),Z2764,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3884,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1344 u25 25) u59 59),Z2054,Z2797⟩,⟨⟨(R u70 Z673 70),Z4081,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1525,Z2311,(R u124 Z3095 124)⟩,⟨⟨Z905,Z4157,Z905,Z905⟩,(R u65 Z1673 65),Z2435,Z3304⟩,⟨(R u70 Z1102 70),Z1834,Z2650,Z3656⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z4030 u12 12) u76 76),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1377,(R (R Z2138 u41 41) u58 58),Z2834⟩,⟨⟨(R u71 Z730 71),Z4100,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1558,Z2343,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R Z947 u67 67),(R Z1716 u2 2),Z2486,Z3352⟩,⟨(R u71 Z1152 71),Z1886,Z2683,Z3722⟩⟩,⟨⟨⟨Z474,Z4047,Z474,Z474⟩,Z1460,(R (R Z2193 u41 41) u59 59),Z2854⟩,⟨⟨(R u65 Z828 65),Z4118,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1581,Z2376,Z3211⟩,⟨Z1000,Z1746,(R Z2564 u49 49),Z3510⟩,⟨Z1207,(R u70 Z1944 70),Z2739,Z3783⟩⟩,⟨⟨⟨Z618,Z4064,Z618,Z618⟩,Z1494,Z2228,Z2889⟩,⟨⟨Z875,Z4138,Z875,Z875⟩,Z1616,Z2412,Z3273⟩,⟨(R Z1054 u69 69),(R Z1795 u67 67),(R (R Z2615 u49 49) u59 59),Z3578⟩,⟨Z1286,(R u71 Z1999 71),Z2768,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z4017 u12 12) u76 76),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1350,(R u121 Z2093 121),Z2803⟩,⟨⟨(R u70 Z679 70),Z4085,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1530,Z2320,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z916,Z4163,Z916,Z916⟩,(R u65 Z1681 65),Z2456,Z3314⟩,⟨(R u7 Z1116 7),Z1840,Z2657,Z3689⟩⟩,⟨⟨⟨Z417,Z4034,Z417,Z417⟩,(R u124 Z1405 124),Z2150,Z2838⟩,⟨⟨Z755,Z4104,Z755,Z755⟩,Z1564,Z2357,Z3158⟩,⟨Z973,Z1724,(R u121 Z2522 121),Z3375⟩,⟨Z1158,(R Z1900 u69 69),(R u124 Z2688 124),Z3758⟩⟩,⟨⟨⟨Z512,Z4051,Z512,Z512⟩,Z1468,Z2201,Z2859⟩,⟨⟨(R u65 Z835 65),Z4123,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1585,Z2381,Z3247⟩,⟨(R Z1025 u5 5),Z1763,Z2573,Z3524⟩,⟨(R Z1214 u72 72),(R u70 Z1950 70),(R Z2748 u125 125),Z3789⟩⟩,⟨⟨⟨(R Z627 u69 69),Z4068,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1509,(R u124 Z2255 124),Z2897⟩,⟨⟨Z882,Z4142,Z882,Z882⟩,Z1620,Z2419,Z3280⟩,⟨(R u6 Z1071 6),Z1799,Z2624,Z3613⟩,⟨Z1296,(R u71 Z2004 71),Z2781,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3876,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1312,Z2028,Z2786⟩,⟨⟨(R u6 Z650 6),Z4073,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1514,(R Z2271 u76 76),Z2909⟩,⟨⟨(R Z894 u66 66),Z4148,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1636,Z2425,Z3294⟩,⟨(R u70 Z1089 70),Z1820,(R Z2641 u123 123),Z3619⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4022 u12 12) u76 76),(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1370 u123 123),(R u121 Z2104 121),Z2808⟩,⟨⟨(R u71 Z714 71),Z4091,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1538,(R Z2328 u125 125),(R u61 (R u57 Z3106 57) 61)⟩,⟨Z931,Z1693,Z2462,Z3327⟩,⟨(R u7 Z1129 7),Z1849,(R u124 Z2675 124),Z3712⟩⟩,⟨⟨⟨Z454,Z4039,Z454,Z454⟩,(R u124 Z1416 124),(R Z2164 u122 122),Z2844⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z4109,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1571,Z2362,Z3200⟩,⟨Z979,Z1733,(R u121 Z2531 121),Z3385⟩,⟨Z1181,(R u6 Z1920 6),Z2700,Z3763⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z4056,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,(R Z1479 u125 125),(R Z2219 u123 123),Z2872⟩,⟨⟨Z854,Z4128,Z854,Z854⟩,Z1607,Z2388,(R Z3262 u123 123)⟩,⟨Z1039,Z1778,(R Z2589 u122 122),Z3568⟩,⟨(R u121 Z1255 121),(R u7 Z1977 7),Z2754,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3880,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1320 u122 122),Z2042,Z2793⟩,⟨⟨(R u70 Z667 70),Z4078,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1520,Z2306,(R u121 Z2943 121)⟩,⟨⟨Z898,Z4153,Z898,Z898⟩,(R u1 Z1644 1),Z2431,(R u124 Z3301 124)⟩,⟨(R u70 Z1097 70),Z1830,(R Z2646 u123 123),Z3652⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4026 u12 12) u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1374 u123 123),Z2112,Z2817⟩,⟨⟨(R u71 Z726 71),Z4096,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,Z2340,(R u61 (R u57 Z3116 57) 61)⟩,⟨Z939,Z1704,Z2483,Z3339⟩,⟨(R u71 Z1146 71),Z1879,Z2680,Z3718⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4043,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1455,(R Z2169 u122 122),Z2849⟩,⟨⟨(R u65 Z821 65),Z4115,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2371,(R (R Z3207 u122 122) u125 125)⟩,⟨Z992,(R Z1743 u66 66),Z2560,Z3479⟩,⟨Z1198,(R u70 Z1938 70),Z2733,Z3778⟩⟩,⟨⟨⟨Z610,Z4061,Z610,Z610⟩,Z1485,Z2223,Z2885⟩,⟨⟨Z863,Z4133,Z863,Z863⟩,Z1612,Z2409,Z3267⟩,⟨Z1048,Z1786,Z2594,Z3574⟩,⟨(R u121 Z1261 121),(R u71 Z1993 71),Z2765,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3885,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1345 u25 25) u59 59),(R Z2059 u72 72),Z2800⟩,⟨⟨(R u70 Z674 70),Z4082,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1526,Z2313,(R u124 Z3096 124)⟩,⟨⟨Z907,Z4158,Z907,Z907⟩,(R u65 Z1675 65),Z2437,Z3305⟩,⟨(R u70 Z1103 70),Z1836,Z2651,Z3658⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4031 u12 12) u76 76),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1380,(R (R Z2140 u41 41) u58 58),Z2835⟩,⟨⟨(R u71 Z732 71),Z4101,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1561,Z2346,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R Z948 u67 67),Z1720,Z2487,Z3353⟩,⟨(R u71 Z1153 71),Z1889,(R u124 Z2684 124),Z3724⟩⟩,⟨⟨⟨Z490,Z4048,Z490,Z490⟩,Z1462,(R (R Z2194 u41 41) u59 59),Z2855⟩,⟨⟨(R u65 Z830 65),Z4119,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1582,Z2377,(R Z3236 u59 59)⟩,⟨Z1001,Z1752,(R (R Z2565 u49 49) u58 58),Z3512⟩,⟨(R Z1210 u72 72),(R u70 Z1946 70),Z2742,Z3784⟩⟩,⟨⟨⟨Z619,Z4065,Z619,Z619⟩,Z1496,Z2234,Z2890⟩,⟨⟨Z876,Z4139,Z876,Z876⟩,Z1617,Z2414,Z3274⟩,⟨(R Z1056 u69 69),(R Z1796 u67 67),(R (R Z2616 u49 49) u59 59),Z3579⟩,⟨(R (R Z1291 u25 25) u58 58),(R u71 Z2000 71),Z2776,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4018 u12 12) u76 76),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1354,(R u121 Z2096 121),Z2804⟩,⟨⟨Z682,Z4086,Z682,Z682⟩,Z1533,(R Z2323 u125 125),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z925,Z4164,Z925,Z925⟩,(R u65 Z1682 65),Z2457,Z3317⟩,⟨(R u7 Z1120 7),Z1841,Z2659,Z3696⟩⟩,⟨⟨⟨Z421,Z4035,Z421,Z421⟩,(R u124 Z1408 124),Z2154,Z2839⟩,⟨⟨Z781,Z4105,Z781,Z781⟩,Z1566,Z2358,(R u61 Z3167 61)⟩,⟨Z975,Z1725,(R u121 Z2523 121),Z3378⟩,⟨Z1163,(R Z1901 u69 69),(R u124 Z2690 124),Z3759⟩⟩,⟨⟨⟨Z513,Z4052,Z513,Z513⟩,Z1471,Z2203,Z2862⟩,⟨⟨(R u65 Z837 65),Z4124,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1586,Z2382,Z3257⟩,⟨Z1032,Z1773,Z2579,Z3530⟩,⟨(R u121 Z1246 121),(R u70 Z1951 70),(R Z2750 u125 125),Z3791⟩⟩,⟨⟨⟨(R Z628 u69 69),Z4069,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1510,(R u124 Z2257 124),Z2903⟩,⟨⟨Z884,Z4143,Z884,Z884⟩,Z1624,Z2420,Z3284⟩,⟨(R u6 Z1073 6),Z1800,Z2626,Z3614⟩,⟨Z1297,Z2005,Z2782,Z3867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1317 u122 122),(R Z2034 u8 8),Z2787⟩,⟨⟨(R u6 Z651 6),Z4075,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1516,Z2276,Z2910⟩,⟨⟨(R Z895 u66 66),Z4149,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1637,Z2427,(R u124 Z3295 124)⟩,⟨(R u70 Z1091 70),Z1824,(R Z2642 u123 123),Z3620⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4023 u12 12) u76 76),(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1371 u123 123),(R u121 Z2106 121),Z2811⟩,⟨⟨(R u71 Z720 71),Z4092,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1539,Z2329,(R u61 (R u57 Z3110 57) 61)⟩,⟨Z933,Z1695,Z2465,Z3333⟩,⟨(R u71 Z1139 71),Z1850,Z2676,Z3713⟩⟩,⟨⟨⟨Z457,Z4040,Z457,Z457⟩,(R u124 Z1419 124),(R Z2166 u122 122),Z2845⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z4111,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1572,Z2363,Z3204⟩,⟨Z985,Z1736,(R u121 Z2532 121),Z3386⟩,⟨Z1190,(R u6 Z1923 6),(R Z2723 u49 49),Z3764⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u76 76),Z4057,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,(R Z1480 u125 125),(R Z2220 u123 123),Z2880⟩,⟨⟨Z856,Z4130,Z856,Z856⟩,Z1609,Z2389,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1041,Z1780,(R Z2591 u122 122),Z3569⟩,⟨(R u121 Z1257 121),(R u7 Z1978 7),Z2755,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z3881,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,(R Z1321 u122 122),Z2048,Z2794⟩,⟨⟨(R u70 Z668 70),Z4079,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1522,Z2307,(R u121 Z2944 121)⟩,⟨⟨Z899,Z4154,Z899,Z899⟩,(R u1 Z1647 1),Z2432,(R u124 Z3302 124)⟩,⟨(R u70 Z1099 70),Z1831,Z2647,Z3653⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4027 u12 12) u76 76),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1375,Z2117,Z2824⟩,⟨⟨(R u71 Z727 71),Z4097,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1544,Z2341,(R u61 (R u57 Z3117 57) 61)⟩,⟨Z942,Z1707,Z2484,Z3341⟩,⟨(R u71 Z1148 71),Z1880,(R u124 Z2681 124),Z3719⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4044,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1456,Z2170,Z2850⟩,⟨⟨(R u65 Z824 65),Z4116,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2372,(R (R Z3209 u122 122) u125 125)⟩,⟨Z998,(R Z1744 u66 66),(R (R Z2562 u49 49) u58 58),Z3508⟩,⟨Z1200,(R u70 Z1940 70),Z2736,Z3780⟩⟩,⟨⟨⟨Z612,Z4062,Z612,Z612⟩,Z1492,Z2224,Z2886⟩,⟨⟨Z872,Z4134,Z872,Z872⟩,Z1613,Z2410,Z3268⟩,⟨(R Z1051 u69 69),Z1789,Z2604,Z3575⟩,⟨Z1263,(R u71 Z1994 71),Z2766,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4015 u12 12) u76 76),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1346 u25 25) u59 59),(R Z2061 u72 72),Z2801⟩,⟨⟨(R u70 Z676 70),Z4083,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1528,Z2315,(R u124 Z3097 124)⟩,⟨⟨Z911,Z4160,Z911,Z911⟩,(R u65 Z1676 65),Z2444,(R u124 Z3308 124)⟩,⟨Z1105,Z1837,Z2653,Z3663⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4032,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1386,(R (R Z2141 u41 41) u58 58),Z2836⟩,⟨⟨Z735,Z4102,Z735,Z735⟩,Z1562,Z2353,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R Z949 u67 67),Z1721,(R u121 Z2516 121),Z3372⟩,⟨(R u71 Z1155 71),Z1892,Z2685,Z3749⟩⟩,⟨⟨⟨Z493,Z4049,Z493,Z493⟩,Z1465,Z2197,Z2856⟩,⟨⟨(R u65 Z832 65),Z4121,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1583,Z2378,Z3245⟩,⟨Z1002,Z1754,Z2570,Z3515⟩,⟨(R Z1212 u72 72),(R u70 Z1947 70),Z2745,Z3786⟩⟩,⟨⟨⟨Z622,Z4066,Z622,Z622⟩,Z1505,Z2251,Z2894⟩,⟨⟨Z878,Z4140,Z878,Z878⟩,Z1618,Z2416,Z3278⟩,⟨Z1057,(R Z1797 u67 67),(R (R Z2618 u49 49) u59 59),Z3598⟩,⟨(R (R Z1292 u25 25) u58 58),(R u71 Z2002 71),Z2778,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4019 u12 12) u76 76),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1360,(R u121 Z2098 121),Z2805⟩,⟨⟨Z686,Z4088,Z686,Z686⟩,Z1534,(R Z2325 u125 125),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z926,Z4167,Z926,Z926⟩,(R u65 Z1684 65),Z2458,Z3318⟩,⟨(R u7 Z1122 7),Z1846,Z2660,Z3707⟩⟩,⟨⟨⟨Z431,Z4036,Z431,Z431⟩,(R u124 Z1410 124),Z2156,Z2840⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z4106,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1567,Z2359,(R Z3184 u58 58)⟩,⟨Z976,Z1727,(R u121 Z2525 121),Z3380⟩,⟨Z1170,Z1905,(R u124 Z2691 124),Z3760⟩⟩,⟨⟨⟨Z516,Z4053,Z516,Z516⟩,(R Z1476 u125 125),Z2209,Z2863⟩,⟨⟨Z840,Z4125,Z840,Z840⟩,Z1587,Z2383,(R (R Z3258 u123 123) u125 125)⟩,⟨Z1034,Z1774,Z2583,Z3563⟩,⟨(R u121 Z1249 121),Z1952,(R Z2751 u125 125),Z3792⟩⟩,⟨⟨⟨(R Z631 u69 69),Z4070,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1511,(R u124 Z2261 124),Z2906⟩,⟨⟨Z886,Z4145,Z886,Z886⟩,Z1625,Z2421,(R u124 Z3291 124)⟩,⟨(R u6 Z1076 6),Z1801,Z2627,Z3615⟩,⟨Z1298,Z2011,Z2783,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1318 u122 122),Z2038,Z2788⟩,⟨⟨(R u70 Z661 70),Z4076,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1517,Z2303,Z2911⟩,⟨⟨(R Z896 u66 66),Z4151,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1638,Z2429,(R u124 Z3296 124)⟩,⟨(R u70 Z1093 70),Z1828,(R Z2644 u123 123),Z3635⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4024 u12 12) u76 76),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1372 u123 123),(R u121 Z2107 121),Z2812⟩,⟨⟨(R u71 Z721 71),Z4094,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1540,Z2330,(R u61 (R u57 Z3111 57) 61)⟩,⟨Z935,Z1698,Z2472,Z3335⟩,⟨(R u71 Z1142 71),Z1851,Z2677,Z3715⟩⟩,⟨⟨⟨Z466,Z4041,Z466,Z466⟩,(R Z1422 u76 76),(R Z2167 u122 122),Z2846⟩,⟨⟨(R u1 Z804 1),Z4112,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1573,Z2365,(R (R Z3205 u122 122) u125 125)⟩,⟨Z988,(R Z1741 u66 66),Z2537,Z3424⟩,⟨Z1191,(R u6 Z1924 6),Z2729,Z3775⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u76 76),Z4058,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,Z1481,(R Z2221 u123 123),Z2881⟩,⟨⟨Z858,Z4131,Z858,Z858⟩,Z1610,Z2394,Z3264⟩,⟨Z1043,Z1783,(R Z2592 u122 122),Z3570⟩,⟨(R u121 Z1258 121),(R u71 Z1988 71),Z2758,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3883,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,Z1322,Z2049,Z2796⟩,⟨⟨(R u70 Z670 70),Z4080,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1523,Z2309,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z902,Z4156,Z902,Z902⟩,(R u65 Z1670 65),Z2433,(R u124 Z3303 124)⟩,⟨(R u70 Z1100 70),Z1833,Z2648,Z3654⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4028 u12 12) u76 76),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1376,Z2135,Z2833⟩,⟨⟨(R u71 Z729 71),Z4098,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1547,Z2342,(R u61 (R u57 Z3118 57) 61)⟩,⟨(R Z945 u67 67),Z1710,Z2485,Z3351⟩,⟨(R u71 Z1150 71),Z1883,(R u124 Z2682 124),Z3721⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4046,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1457,(R (R Z2191 u41 41) u59 59),Z2853⟩,⟨⟨(R u65 Z826 65),Z4117,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1579,Z2374,(R Z3210 u122 122)⟩,⟨Z999,(R Z1745 u66 66),(R (R Z2563 u49 49) u58 58),Z3509⟩,⟨Z1202,(R u70 Z1941 70),Z2738,Z3782⟩⟩,⟨⟨⟨Z616,Z4063,Z616,Z616⟩,Z1493,Z2225,Z2888⟩,⟨⟨Z873,Z4135,Z873,Z873⟩,Z1614,Z2411,Z3272⟩,⟨(R Z1053 u69 69),(R Z1794 u67 67),Z2613,Z3577⟩,⟨Z1269,(R u71 Z1997 71),Z2767,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4016 u12 12) u76 76),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1349,(R Z2063 u72 72),Z2802⟩,⟨⟨(R u70 Z677 70),Z4084,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1529,Z2317,(R u124 Z3098 124)⟩,⟨⟨Z913,Z4161,Z913,Z913⟩,(R u65 Z1679 65),Z2450,(R u124 Z3309 124)⟩,⟨Z1110,Z1839,Z2654,Z3670⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4033,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1403,Z2145,Z2837⟩,⟨⟨Z749,Z4103,Z749,Z749⟩,Z1563,Z2356,(R u61 Z3129 61)⟩,⟨(R Z950 u67 67),Z1722,(R u121 Z2519 121),Z3373⟩,⟨(R u71 Z1156 71),Z1895,(R u124 Z2687 124),Z3756⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z4050,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,Z1466,Z2198,Z2857⟩,⟨⟨(R u65 Z834 65),Z4122,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1584,Z2379,Z3246⟩,⟨Z1003,Z1760,Z2571,Z3519⟩,⟨(R Z1213 u72 72),(R u70 Z1949 70),(R Z2747 u125 125),Z3787⟩⟩,⟨⟨⟨Z625,Z4067,Z625,Z625⟩,Z1508,(R u124 Z2252 124),Z2896⟩,⟨⟨Z880,Z4141,Z880,Z880⟩,Z1619,Z2418,Z3279⟩,⟨(R u6 Z1067 6),(R Z1798 u67 67),(R Z2619 u59 59),Z3610⟩,⟨(R (R Z1293 u25 25) u58 58),(R u71 Z2003 71),Z2780,Z3865⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4020 u12 12) u76 76),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1362,(R u121 Z2100 121),Z2806⟩,⟨⟨(R u7 Z703 7),Z4089,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1535,(R Z2326 u125 125),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z928,(R u65 Z1685 65),Z2460,Z3319⟩,⟨(R u7 Z1126 7),Z1847,Z2663,Z3708⟩⟩,⟨⟨⟨Z440,Z4037,Z440,Z440⟩,Z1412,Z2158,Z2841⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z4107,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1569,Z2360,Z3198⟩,⟨Z977,Z1730,(R u121 Z2528 121),Z3382⟩,⟨Z1172,(R u6 Z1912 6),(R u124 Z2693 124),Z3761⟩⟩,⟨⟨⟨Z519,Z4054,Z519,Z519⟩,(R Z1477 u125 125),Z2214,Z2868⟩,⟨⟨Z845,Z4126,Z845,Z845⟩,Z1589,Z2385,(R (R Z3259 u123 123) u125 125)⟩,⟨Z1035,Z1775,Z2586,Z3564⟩,⟨(R u121 Z1251 121),Z1958,(R Z2752 u125 125),Z3805⟩⟩,⟨⟨⟨Z633,Z4071,Z633,Z633⟩,Z1512,(R u124 Z2263 124),Z2907⟩,⟨⟨Z889,Z4146,Z889,Z889⟩,Z1634,Z2422,Z3292⟩,⟨Z1079,Z1803,Z2630,Z3616⟩,⟨Z1306,Z2019,Z2784,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1804687 ok1804687)
