import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2186578 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 12685025453) (lf 139653681234026) (lf 12685025453) (lf 12685025453)) (lf 1053962173263995074) (lf 8389484645)) (node (node (lf 1187977) (lf 15033171975) (lf 1187977) (lf 1187977)) (lf 66524279136297) (lf 121510330671253) (lf 1153058409375531192)) (node (node (lf 837756402579759250) (lf 100066832859176) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298023808194401697964) (lf 68725718605909) (lf 9482770506746634698944)) (node (node (lf 88255274378863047984037892) (lf 128655746220096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734143692867) (lf 141302345490653) (lf 3350935))) (node (node (node (lf 303109) (lf 12214902838) (lf 303109) (lf 303109)) (lf 12819226791) (lf 1695823) (lf 62129856897103)) (node (node (lf 46731190542357) (lf 10200743953) (lf 46731190542357) (lf 46731190542357)) (lf 106115288719513) (lf 53332287348821) (lf 17249050845)) (node (node (lf 12684894365) (lf 102266661453876) (lf 12684894365) (lf 12684894365)) (lf 69823216705583) (lf 123709890928797) (lf 3195149)) (node (node (lf 56628540153895) (lf 117661971955796) (lf 56628540153895) (lf 56628540153895)) (lf 8412634141899923931268) (lf 6778560549) (lf 3162443))) (node (node (node (lf 79791760605864921497911300) (lf 835589) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8855301943827497287824) (lf 16040845519) (lf 62129856716849)) (node (node (lf 1237015) (lf 15301640209) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 66526963769369) (lf 70927023808609)) (node (node (lf 8191210140627843104918) (lf 109963377180726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 96718788228421268288241712) (lf 69825498701911) (lf 3424537)) (node (node (lf 89464347826477860678582280) (lf 136353804124246) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1646665) (lf 62129454243913) (lf 3375457))) (node (node (node (lf 385055) (lf 12080021511) (lf 385055) (lf 385055)) (lf 105015777091735) (lf 132506252353737) (lf 1040487)) (node (node (lf 84628054252200188107210760) (lf 100065759117336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 68723839311917) (lf 136904298930377) (lf 141304359002353)) (node (node (lf 8264866511433774596240) (lf 119859250413626) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197728433) (lf 8265145767599913156766) (lf 3506473)) (node (node (lf 58827831894059) (lf 138553498501216) (lf 58827831894059) (lf 58827831894059)) (lf 7969930299079227113608) (lf 132506789388457) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 3288719403) (lf 138555109113976) (lf 3288719403) (lf 3288719403)) (lf 5436448837) (lf 8389533797)) (node (node (lf 1543675923) (lf 835591) (lf 1543675923) (lf 1543675923)) (lf 31339638497305) (lf 120960574849172) (lf 2072795)) (node (node (lf 1946378261) (lf 116559507521576) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 68725987057749) (lf 3219847)) (node (node (lf 99517413499043) (lf 139650862661696) (lf 99517413499043) (lf 99517413499043)) (lf 55531042086981) (lf 123710025113761) (lf 3473729))) (node (node (node (lf 1351813) (lf 13422362629) (lf 1351813) (lf 1351813)) (lf 35737416622121) (lf 5302214727) (lf 61030076833839)) (node (node (lf 99516071190675) (lf 12080783412) (lf 99516071190675) (lf 99516071190675)) (lf 136901614297241) (lf 53332287348809) (lf 8658083935)) (node (node (lf 14832607389) (lf 117659824472116) (lf 14832607389) (lf 14832607389)) (lf 106115691372719) (lf 139103053717661) (lf 3326221)) (node (node (lf 100617059377319) (lf 14227914836) (lf 100617059377319) (lf 100617059377319)) (lf 1630279) (lf 15571132580) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 16107044869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1387141674337476628) (lf 62127843434569) (lf 132507192074417)) (node (node (lf 100615582834835) (lf 15704342545) (lf 100615582834835) (lf 100615582834835)) (lf 855787295844155546) (lf 136903762043093) (lf 70927023611969)) (node (node (lf 53330676293663) (lf 123157516910646) (lf 53330676293663) (lf 53330676293663)) (lf 96718788228420168508112928) (lf 123710025195735) (lf 3162395)) (node (node (lf 128104447402149) (lf 125358956118106) (lf 128104447402149) (lf 128104447402149)) (lf 99135754527527676485877828) (lf 57731273269289) (lf 3490145))) (node (node (node (lf 1695889) (lf 12482723847) (lf 1695889) (lf 1695889)) (lf 104465954168982) (lf 8855446076609906933904) (lf 843831)) (node (node (lf 101715631349909) (lf 116558433779736) (lf 101715631349909) (lf 101715631349909)) (lf 106115557187765) (lf 9150593986187708924056) (lf 141304358904033)) (node (node (lf 2885984291) (lf 128655343566906) (lf 2885984291) (lf 2885984291)) (lf 9445602264933595480224) (lf 9371950412022486253726) (lf 3375413)) (node (node (lf 837765199746654370) (lf 131956697071716) (lf 837765199746654370) (lf 837765199746654370)) (lf 1663051) (lf 136905372803273) (lf 3457393)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 761933) (lf 8389533741)) (node (node (lf 10134659219) (lf 16107044871) (lf 10134659219) (lf 10134659219)) (lf 66524816023593) (lf 119311441649815) (lf 2089147)) (node (node (lf 6241394717) (lf 125355600674856) (lf 6241394717) (lf 6241394717)) (lf 69823350956091) (lf 68725718556749) (lf 3449251)) (node (node (lf 125906229469349) (lf 123158724870216) (lf 125906229469349) (lf 125906229469349)) (lf 117111747289283) (lf 123709622460577) (lf 3178821))) (node (node (node (lf 319495) (lf 14362001413) (lf 319495) (lf 319495)) (lf 62126769446953) (lf 14027448519) (lf 140203773485231)) (node (node (lf 117110136283283) (lf 12885426193) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280873) (lf 53332287332425) (lf 17114718431)) (node (node (lf 86441664369572614550798358) (lf 12080431156) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200686117023) (lf 9298167940976811278492) (lf 3260687)) (node (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (lf 56630687899719) (lf 61029808136231) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 16912523388) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103915996881045) (lf 62128917192777) (lf 1153054011731804336)) (node (node (lf 118209782210711) (lf 16643981329) (lf 118209782210711) (lf 118209782210711)) (lf 33539064504365) (lf 123709622509721) (lf 70926889525345)) (node (node (lf 53330676293657) (lf 131953610063926) (lf 53330676293657) (lf 53330676293657)) (lf 106115691389089) (lf 140202833862863) (lf 3359011)) (node (node (lf 101716705222821) (lf 136354072559706) (lf 101716705222821) (lf 101716705222821)) (lf 128106595147973) (lf 66527500738601) (lf 3424613))) (node (node (node (lf 1433759) (lf 13422362631) (lf 1433759) (lf 1433759)) (lf 1515577) (lf 12544200349672429617172) (lf 13872528070709319761976)) (node (node (lf 7969822190145161576584) (lf 125354526933016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665309) (lf 1558297154291458074) (lf 141304224751841)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 53332555735073) (lf 3506485)) (node (node (lf 3288703013) (lf 15704342630) (lf 3288703013) (lf 3288703013)) (lf 50033081278531) (lf 1925227) (lf 3252619)))) (node (node (node (node (lf 873787397950718084) (lf 10201636888) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 14027432133) (lf 1957999)) (node (node (lf 29138736029715) (lf 16912449543) (lf 29138736029715) (lf 29138736029715)) (lf 101717107974313) (lf 118761685827734) (lf 1144052859522465978)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 69823350956063) (lf 123709890977949) (lf 3383707)) (node (node (lf 8412526040113556504708) (lf 131954818023496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125907840344261) (lf 9445746397716005126304) (lf 3424585))) (node (node (node (lf 1368199) (lf 15033171973) (lf 1368199) (lf 1368199)) (lf 132504104607913) (lf 14966972619) (lf 1974385)) (node (node (lf 117110136348821) (lf 14630469649) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184537) (lf 48933972287513) (lf 2105473)) (node (node (lf 10671579287) (lf 138550545711156) (lf 10671579287) (lf 10671579287)) (lf 7084410014100092207262) (lf 53332690034767) (lf 3211543)) (node (node (lf 89462576903014139050622984) (lf 125358687682646) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 927851487757353094) (lf 66527500755045) (lf 3391835))) (node (node (node (lf 918828892453732484) (lf 10200743943) (lf 918828892453732484) (lf 918828892453732484)) (lf 103366241058964) (lf 123709085573321) (lf 1040505)) (node (node (lf 18143619768341) (lf 17046683665) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860061) (lf 136904298930389) (lf 70926621089857)) (node (node (lf 123705863954585) (lf 105565599039546) (lf 123705863954585) (lf 123705863954585)) (lf 141300197744801) (lf 122610245099679) (lf 3162407)) (node (node (lf 8560118005452542083208) (lf 15033221216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311039013061) (lf 62129453998121) (lf 3359079))) (node (node (node (lf 139273) (lf 14362001415) (lf 139273) (lf 139273)) (lf 66524279136309) (lf 12544200349672429617172) (lf 140754200363224)) (node (node (lf 50031738740763) (lf 136349643374616) (lf 50031738740763) (lf 50031738740763)) (lf 139101174472877) (lf 53332555817045) (lf 141303956250849)) (node (node (lf 55528894275619) (lf 119859653066816) (lf 55528894275619) (lf 55528894275619)) (lf 13624713411) (lf 106390194929471083827036192) (lf 3391803)) (node (node (lf 499757) (lf 17046683750) (lf 499757) (lf 499757)) (lf 113813212455107) (lf 130857655943338) (lf 3539321))))) (node (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 12684992677) (lf 136355548954736) (lf 12684992677) (lf 12684992677)) (lf 1679437) (lf 7181475917)) (node (node (lf 1319057) (lf 15033491552) (lf 1319057) (lf 1319057)) (lf 35737953542185) (lf 120960776315076) (lf 1153058409375531192)) (node (node (lf 981871590655615122) (lf 102265856147496) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401697948) (lf 51133398294557) (lf 3162371)) (node (node (lf 88255274414894044026257412) (lf 131954281152576) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55531042021443) (lf 123710025179345) (lf 3375425))) (node (node (node (lf 565253) (lf 12482723845) (lf 565253) (lf 565253)) (lf 16040452263) (lf 5436465227) (lf 62129856897071)) (node (node (lf 46732801155093) (lf 10201735192) (lf 46732801155093) (lf 46732801155093)) (lf 136902151184567) (lf 48934106603593) (lf 141304224522429)) (node (node (lf 14832378013) (lf 105565196386356) (lf 14832378013) (lf 14832378013)) (lf 69823216705567) (lf 139103322218701) (lf 3244301)) (node (node (lf 56628003266595) (lf 119860995244116) (lf 56628003266595) (lf 56628003266595)) (lf 8412670170696942895236) (lf 1603338648727093284) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 1089638) (lf 110512261243017) (lf 110512261243017)) (lf 1482805) (lf 8781650092566125297862) (lf 62129454063665)) (node (node (lf 47830433718291) (lf 15302008932) (lf 47830433718291) (lf 47830433718291)) (lf 1414164371881812010) (lf 66526426767385) (lf 70927023808577)) (node (node (lf 1318945) (lf 116560447045686) (lf 1318945) (lf 1318945)) (lf 96718788228421268288241696) (lf 69825498701855) (lf 3473689)) (node (node (lf 89464347826477860678565896) (lf 138552827412566) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 57729796874309) (lf 62129454243881) (lf 3408225))) (node (node (node (lf 647199) (lf 12080701492) (lf 647199) (lf 647199)) (lf 101717107859607) (lf 8265082710607389065360) (lf 1040471)) (node (node (lf 84628054252200188107194376) (lf 102264782405656) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723839311901) (lf 136904298930329) (lf 141304358969585)) (node (node (lf 8265006124671624773776) (lf 123157785346106) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7121298999747529801888) (lf 9371954918371161194654) (lf 3522857)) (node (node (lf 58827831861283) (lf 139653010145376) (lf 58827831861283) (lf 58827831861283)) (lf 8560262138234951729288) (lf 136904835899593) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 139654620758136) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 7584129101)) (node (node (lf 1812111379) (lf 1106022) (lf 1812111379) (lf 1812111379)) (lf 66524279119913) (lf 990910679573102740) (lf 2072763)) (node (node (lf 4093878299) (lf 117659019165736) (lf 4093878299) (lf 4093878299)) (lf 35738356244535) (lf 53332555767837) (lf 3227907)) (node (node (lf 125905692565667) (lf 116561655005256) (lf 125905692565667) (lf 125905692565667)) (lf 97926681079912863791333380) (lf 141302345490593) (lf 3506497))) (node (node (node (lf 1613957) (lf 13422862408) (lf 1613957) (lf 1613957)) (lf 62126769446959) (lf 6375989323) (lf 140203907735787)) (node (node (lf 117108257235091) (lf 12214255633) (lf 117108257235091) (lf 117108257235091)) (lf 106115288703145) (lf 66526963769431) (lf 14093889002892771967038)) (node (node (lf 2214846487) (lf 119858847760436) (lf 2214846487) (lf 2214846487)) (lf 106115691372703) (lf 9298167940976811344076) (lf 3162383)) (node (node (lf 100617059360931) (lf 128657088397396) (lf 100617059360931) (lf 100617059360931)) (lf 56629748359235) (lf 127558718357668) (lf 3375445))) (node (node (node (lf 237585) (lf 16107217008) (lf 237585) (lf 237585)) (lf 1387139475112755220) (lf 62128917192783) (lf 132507191877809)) (node (node (lf 100615985504407) (lf 15704662122) (lf 100615985504407) (lf 100615985504407)) (lf 1548349) (lf 119311441764505) (lf 70926889590897)) (node (node (lf 35736342732825) (lf 125356540198966) (lf 35736342732825) (lf 35736342732825)) (lf 106115691421881) (lf 123710025162959) (lf 3277083)) (node (node (lf 128104984289447) (lf 14630568026) (lf 128104984289447) (lf 128104984289447)) (lf 99135754527523827993837576) (lf 62129454227529) (lf 3514795))) (node (node (node (lf 1302663) (lf 12483354682) (lf 1302663) (lf 1302663)) (lf 101167352037526) (lf 1744981) (lf 712759)) (node (node (lf 119307817394325) (lf 117657945423896) (lf 119307817394325) (lf 119307817394325)) (lf 106115557187757) (lf 1794139) (lf 141304358904001)) (node (node (lf 1306066984232058915) (lf 131953878499386) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9445602264933327044768) (lf 1843297) (lf 3391797)) (node (node (lf 1053937981860438178) (lf 136354743648356) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 50033081294923) (lf 136905372803241) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3539327) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 14027432139) (lf 8389435469)) (node (node (lf 10403111059) (lf 16107233392) (lf 10403111059) (lf 10403111059)) (lf 66524816023577) (lf 122609976533143) (lf 1925339)) (node (node (lf 4093878293) (lf 11275124776) (lf 4093878293) (lf 4093878293)) (lf 35738356211759) (lf 68725718556701) (lf 3482023)) (node (node (lf 125906229502117) (lf 125357748158536) (lf 125906229502117) (lf 125906229502117)) (lf 125907840311491) (lf 9445746397716005191888) (lf 3227973))) (node (node (node (lf 581639) (lf 14362386518) (lf 581639) (lf 581639)) (lf 91882494582086001678942224) (lf 14966989007) (lf 1080995317913600174)) (node (node (lf 99516339658901) (lf 13422362641) (lf 99516339658901) (lf 99516339658901)) (lf 136901614280857) (lf 66526963769429) (lf 17114718399)) (node (node (lf 10805829783) (lf 128654940913716) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 9298154428528259072156) (lf 3490067)) (node (node (lf 26940786647049) (lf 139652204838996) (lf 26940786647049) (lf 26940786647049)) (lf 118210990497987) (lf 13208364209916567142438) (lf 3490133))) (node (node (node (lf 1417373) (lf 17046683653) (lf 1417373) (lf 1417373)) (lf 103366442524836) (lf 101553901283135817486237712) (lf 1153054011731607728)) (node (node (lf 6715326495144419672198) (lf 16644186232) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33539064504349) (lf 136903762043081) (lf 70926889525313)) (node (node (lf 106113677910173) (lf 136351656640566) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744825) (lf 140202833862815) (lf 3424547)) (node (node (lf 128104984289445) (lf 138553095848026) (lf 128104984289445) (lf 128104984289445)) (lf 119311039013063) (lf 57731139051561) (lf 3457381))) (node (node (node (lf 1695903) (lf 13422878792) (lf 1695903) (lf 1695903)) (lf 35737953558581) (lf 1531274456747122708) (lf 141303956185305)) (node (node (lf 7969822190145161560200) (lf 10201382936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557138605) (lf 1558296054712582170) (lf 141304224751809)) (node (node (lf 93469629776035) (lf 109964048269376) (lf 93469629776035) (lf 93469629776035)) (lf 5033730115) (lf 106390194929471084095537232) (lf 3522869)) (node (node (lf 401453) (lf 16107044966) (lf 401453) (lf 401453)) (lf 58829979639883) (lf 7449960523) (lf 3408249)))) (node (node (node (node (lf 1089541) (lf 11275378728) (lf 1089541) (lf 1089541)) (lf 16040468655) (lf 14832771277) (lf 62129856929895)) (node (node (lf 46730922074131) (lf 16912539772) (lf 46730922074131) (lf 46730922074131)) (lf 101717107974297) (lf 999917878962077846) (lf 2072701)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (lf 34638576148527) (lf 139103053766869) (lf 3178761)) (node (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (lf 125908377215173) (lf 9445746397715736690848) (lf 3457353))) (node (node (node (lf 1630343) (lf 15033475168) (lf 1630343) (lf 1630343)) (lf 7084346957107568115856) (lf 16040714443) (lf 8657969263)) (node (node (lf 6641530511650192507012) (lf 14630920282) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136901614182553) (lf 66526426865689) (lf 70927023841393)) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751483038) (lf 69825498701915) (lf 3227927)) (node (node (lf 89464347826477860678582308) (lf 14362132566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 963880284776317062) (lf 57731273498697) (lf 3440987))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 846777897163456660) (lf 132506252353743) (lf 991335)) (node (node (lf 84626873552489231146975240) (lf 17046839422) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 35738221977645) (lf 123709622493337) (lf 70926620958785)) (node (node (lf 123708011454623) (lf 109963645616186) (lf 123708011454623) (lf 123708011454623)) (lf 106115557171377) (lf 140202699579599) (lf 3408169)) (node (node (lf 8560118009301034123400) (lf 128657893703776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107132035269) (lf 66527500509225) (lf 3424615))) (node (node (node (lf 270353) (lf 14362402902) (lf 270353) (lf 270353)) (lf 35737953558569) (lf 121510599237829) (lf 140754200363192)) (node (node (lf 50031738707987) (lf 138548666662936) (lf 50031738707987) (lf 50031738707987)) (lf 139101174472861) (lf 68725987057755) (lf 141303956250817)) (node (node (lf 29140078370853) (lf 123158187999296) (lf 29140078370853) (lf 29140078370853)) (lf 13624729795) (lf 106390194929469984315408416) (lf 3522875)) (node (node (lf 11879686315) (lf 131957099724906) (lf 11879686315) (lf 11879686315)) (lf 129206509461699) (lf 7584178277) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 846773498580123812) (lf 138554572243056) (lf 846773498580123812) (lf 846773498580123812)) (lf 5167996997) (lf 8389484621)) (node (node (lf 1450129) (lf 15301640199) (lf 1450129) (lf 1450129)) (lf 35737953542169) (lf 120960776315028) (lf 2089213)) (node (node (lf 981886983952629915) (lf 105564391079976) (lf 981886983952629915) (lf 981886983952629915)) (lf 9298023808194401632412) (lf 68725718605853) (lf 3187075)) (node (node (lf 99517145063587) (lf 136352327729216) (lf 99517145063587) (lf 99517145063587)) (lf 46734412161093) (lf 141302345490649) (lf 3408193))) (node (node (node (lf 1122437) (lf 12483338298) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 5436465223) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 11274616849) (lf 46732801187861) (lf 46732801187861)) (lf 101717107875993) (lf 66526426882133) (lf 140754468700348)) (node (node (lf 12684861589) (lf 109963242962996) (lf 12684861589) (lf 12684861589)) (lf 96114251527134608588390430) (lf 139103322218653) (lf 3260685)) (node (node (lf 88859811084653856798556166) (lf 123159530176596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670172895966150788) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 6198790635083801870468) (lf 15704342533) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11363464596172608667668) (lf 1712209) (lf 111225898279995991730552880)) (node (node (lf 47830836387863) (lf 835601) (lf 47830836387863) (lf 47830836387863)) (lf 1414164371881811994) (lf 123709622509781) (lf 70927023743073)) (node (node (lf 35736342749209) (lf 117659958689846) (lf 35736342749209) (lf 35736342749209)) (lf 96718788228421268288176160) (lf 69825364451415) (lf 3490073)) (node (node (lf 101716168335525) (lf 139652339056726) (lf 101716168335525) (lf 101716168335525)) (lf 44535120437257) (lf 66527500755017) (lf 3440993))) (node (node (node (lf 9961593105864873607174) (lf 12214255623) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015642742935) (lf 8855378520966094717072) (lf 1040439)) (node (node (lf 119307280507029) (lf 105563317338136) (lf 119307280507029) (lf 119307280507029)) (lf 68723570810909) (lf 136903761928345) (lf 141304358969569)) (node (node (lf 1335331) (lf 125356808634426) (lf 1335331) (lf 1335331)) (lf 9445602264933595545776) (lf 9371954918371161129118) (lf 3309867)) (node (node (lf 10994736874783114616866) (lf 15301656676) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443769480) (lf 136904835899561) (lf 3408241)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 139654889193596) (lf 3154468903) (lf 3154468903)) (lf 663629) (lf 7584129069)) (node (node (lf 1812127763) (lf 15704342535) (lf 1812127763) (lf 1812127763)) (lf 66524279119897) (lf 1761367) (lf 2089195)) (node (node (lf 6241361947) (lf 119858042454056) (lf 6241361947) (lf 6241361947)) (lf 35738356244527) (lf 68725987057741) (lf 3260675)) (node (node (lf 125906229436579) (lf 117661166649416) (lf 125906229436579) (lf 125906229436579)) (lf 97926681115943859833552900) (lf 123709890961569) (lf 3522881))) (node (node (node (lf 73735) (lf 14227767301) (lf 73735) (lf 73735)) (lf 35737416605737) (lf 6375989319) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 12215001142) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184565) (lf 53332287348761) (lf 17249067231)) (node (node (lf 6375596055) (lf 123157382692916) (lf 6375596055) (lf 6375596055)) (lf 140200686117047) (lf 8265136760400524181660) (lf 3211535)) (node (node (lf 783718705347707014) (lf 131955623329876) (lf 783718705347707014) (lf 783718705347707014)) (lf 47834058006599) (lf 15369535652) (lf 3391829))) (node (node (node (lf 368657) (lf 16643981317) (lf 368657) (lf 368657)) (lf 1387141674136010772) (lf 53331750395977) (lf 132506789224625)) (node (node (lf 118209782161559) (lf 16107044881) (lf 118209782161559) (lf 118209782161559)) (lf 35738222026805) (lf 123709622509769) (lf 70926889590881)) (node (node (lf 53328528777241) (lf 12214648886) (lf 53328528777241) (lf 53328528777241)) (lf 106115691421873) (lf 140202833862871) (lf 3408159)) (node (node (lf 128105521160359) (lf 128657491050586) (lf 128105521160359) (lf 128105521160359)) (lf 99135754527527676485877768) (lf 62129454227497) (lf 3539297))) (node (node (node (lf 1433735) (lf 12885426183) (lf 1433735) (lf 1433735)) (lf 855785096552431766) (lf 48933972254741) (lf 2039929)) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187741) (lf 52233044189211) (lf 141304358772929)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 9445602263833815416992) (lf 70925010329681) (lf 3424565)) (node (node (lf 3020251173) (lf 138553766936676) (lf 3020251173) (lf 3020251173)) (lf 50032947060803) (lf 136904835670185) (lf 3506545)))) (node (node (node (node (lf 1597587) (lf 1105925) (lf 1597587) (lf 1597587)) (lf 11879702699) (lf 13758980293) (lf 8389435437)) (node (node (lf 84672462880915) (lf 16643981319) (lf 84672462880915) (lf 84672462880915)) (lf 66524279021593) (lf 122060287959238) (lf 1925307)) (node (node (lf 6241361941) (lf 128654135607336) (lf 6241361941) (lf 6241361941)) (lf 69823350956087) (lf 123709890978005) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 13422608456) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 125908377182403) (lf 8302034753247350751392) (lf 3375433))) (node (node (node (lf 1122439) (lf 14630469637) (lf 1122439) (lf 1122439)) (lf 132504104607919) (lf 16040730831) (lf 1144046262788145326)) (node (node (lf 117108525703317) (lf 14227767313) (lf 117108525703317) (lf 117108525703317)) (lf 106115288604825) (lf 53332287332377) (lf 17114587327)) (node (node (lf 12819112095) (lf 131953475846196) (lf 12819112095) (lf 12819112095)) (lf 140200551833775) (lf 1826911) (lf 3227925)) (node (node (lf 57727649128485) (lf 119861129461846) (lf 57727649128485) (lf 57727649128485)) (lf 118211393167559) (lf 1908841) (lf 3539285))) (node (node (node (lf 1679517) (lf 17046741118) (lf 1679517) (lf 1679517)) (lf 103366442524820) (lf 101553901350691461298487312) (lf 9445818464106941382832)) (node (node (lf 7895918115861830975622) (lf 16912449553) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570860085) (lf 119311441666201) (lf 70926889394241)) (node (node (lf 123705863954589) (lf 138550679928886) (lf 123705863954589) (lf 123705863954589)) (lf 106115691323553) (lf 122610245099727) (lf 3178789)) (node (node (lf 101716705222793) (lf 139652607492186) (lf 101716705222793) (lf 101716705222793)) (lf 128107132035271) (lf 66528037642313) (lf 3506533))) (node (node (node (lf 1695919) (lf 14227767303) (lf 1695919) (lf 1695919)) (lf 31339772813353) (lf 1531272257522401300) (lf 141303956185273)) (node (node (lf 1269787) (lf 128653061865496) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 999920078253801626) (lf 141304224686305)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 106390194929471084095537184) (lf 3408183)) (node (node (lf 4094009381) (lf 16643981414) (lf 4094009381) (lf 4094009381)) (lf 58829979607107) (lf 7181262891) (lf 3424633)))) (node (node (node (node (lf 73733) (lf 12080021509) (lf 73733) (lf 73733)) (lf 11745452199) (lf 14832738501) (lf 69826572574827)) (node (node (lf 46732801122323) (lf 17046683655) (lf 46732801122323) (lf 46732801122323)) (lf 136901614297269) (lf 122060220711062) (lf 8658067549)) (node (node (lf 14832345243) (lf 139649252048936) (lf 14832345243) (lf 14832345243)) (lf 34638576148511) (lf 123709890928845) (lf 3227913)) (node (node (lf 56627600613411) (lf 138551887888456) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 9445746396616225063072) (lf 3490121))) (node (node (node (lf 40134926082057) (lf 15301640197) (lf 40134926082057) (lf 40134926082057)) (lf 8855234388183685070992) (lf 14966972615) (lf 7584211025)) (node (node (lf 7822122132367603810436) (lf 15033171985) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7084382990303170461848) (lf 66526963769417) (lf 70927023841377)) (node (node (lf 14966579351) (lf 102266795671606) (lf 14966579351) (lf 14966579351)) (lf 1581121) (lf 53332690034719) (lf 3277079)) (node (node (lf 89464347790445215167578120) (lf 128657222615126) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 963883583378350214) (lf 57731273498665) (lf 3490139))) (node (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 1499191) (lf 132505178579145) (lf 991319)) (node (node (lf 84628054252200188107210772) (lf 92369177608216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738221977629) (lf 136903762026697) (lf 70926084087873)) (node (node (lf 123708011454617) (lf 116560715481146) (lf 123708011454617) (lf 123708011454617)) (lf 106115557171361) (lf 140202699579551) (lf 3424553)) (node (node (lf 8560118009301034107016) (lf 131956428636256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668906181) (lf 136905372803301) (lf 3457383))) (node (node (node (lf 401425) (lf 14630469639) (lf 401425) (lf 401425)) (lf 35737953558553) (lf 121510599237781) (lf 140754200232120)) (node (node (lf 10404224882845128286226) (lf 139648178307096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100905971885) (lf 53332555816989) (lf 141303956119745)) (node (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (lf 111063963566275) (lf 123710025212121) (lf 3277117)) (node (node (lf 11611234469) (lf 136355146301546) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 8389533803) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 139654083887216) (lf 1433647) (lf 1433647)) (lf 630859) (lf 8389484589)) (node (node (lf 1712273) (lf 15301927012) (lf 1712273) (lf 1712273)) (lf 66524816023605) (lf 118761551593620) (lf 2072811)) (node (node (lf 2214830107) (lf 109962437656616) (lf 2214830107) (lf 2214830107)) (lf 9298010295745849426076) (lf 53332555767885) (lf 3195139)) (node (node (lf 125905424130211) (lf 138551351017536) (lf 125905424130211) (lf 125905424130211)) (lf 55531042054213) (lf 141302345490641) (lf 3440961))) (node (node (node (lf 1220741) (lf 12885991488) (lf 1220741) (lf 1220741)) (lf 1450033) (lf 6376005711) (lf 69826438324327)) (node (node (lf 83418980732527781374738436) (lf 12080021521) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136901614297257) (lf 48934106603545) (lf 2089087)) (node (node (lf 14832345237) (lf 116560312827956) (lf 14832345237) (lf 14832345237)) (lf 106115691405495) (lf 139103053717709) (lf 3293453)) (node (node (lf 100616656707747) (lf 125358553464916) (lf 100616656707747) (lf 100616656707747)) (lf 8412670172896167501956) (lf 15571132612) (lf 3260753))) (node (node (node (lf 7379382255801213173892) (lf 15704563818) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1387141674337476644) (lf 53331750412361) (lf 132507192074449)) (node (node (lf 84023517546408279781031942) (lf 1187942) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1414163272302936090) (lf 119311441764553) (lf 70927023743041)) (node (node (lf 53328528793625) (lf 119858981978166) (lf 53328528793625) (lf 53328528793625)) (lf 96718788228421268019740704) (lf 52232909938719) (lf 3522841)) (node (node (lf 92919941079177) (lf 123159932829786) (lf 92919941079177) (lf 92919941079177)) (lf 57729796874249) (lf 66527500754985) (lf 3473761))) (node (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (lf 104465954168998) (lf 8855446076609906966672) (lf 843863)) (node (node (lf 101715631349911) (lf 109961363914776) (lf 101715631349911) (lf 101715631349911)) (lf 95507501207548606221221916) (lf 8265118743802991411352) (lf 141304358969537)) (node (node (lf 2617548835) (lf 12483084346) (lf 2617548835) (lf 2617548835)) (lf 9445602264933595545760) (lf 9371954918370892693662) (lf 3309873)) (node (node (lf 129204227498147) (lf 128658162139236) (lf 129204227498147) (lf 129204227498147)) (lf 8560262142083443753096) (lf 128108474212521) (lf 3441009)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 4228243499) (lf 6241755205) (lf 8389533773)) (node (node (lf 1234000593027235859) (lf 15704580202) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737953443865) (lf 122610110881943) (lf 2089179)) (node (node (lf 4093911069) (lf 123156577386536) (lf 4093911069) (lf 4093911069)) (lf 35738356244511) (lf 68725987057693) (lf 3416479)) (node (node (lf 99517413531813) (lf 119860189937736) (lf 99517413531813) (lf 99517413531813)) (lf 125907571876035) (lf 141302345474257) (lf 3547567))) (node (node (node (lf 188423) (lf 14228168788) (lf 188423) (lf 188423)) (lf 62126769446957) (lf 14027448523) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 12482723857) (lf 117108525670547) (lf 117108525670547)) (lf 101716973658265) (lf 48934106505241) (lf 141304358756543)) (node (node (lf 6375858207) (lf 125356405981236) (lf 6375858207) (lf 6375858207)) (lf 140200686117039) (lf 9298167940976811344028) (lf 3244303)) (node (node (lf 819750800901554310) (lf 136353669906516) (lf 819750800901554310) (lf 819750800901554310)) (lf 56630151028807) (lf 127558718357668) (lf 3424597))) (node (node (node (lf 630801) (lf 16644087928) (lf 630801) (lf 630801)) (lf 103916265447573) (lf 62128917192781) (lf 1153054011731804368)) (node (node (lf 118209782145171) (lf 16107315312) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311931) (lf 136904298930391) (lf 70926889590849)) (node (node (lf 53330676293661) (lf 128655075131446) (lf 53330676293661) (lf 53330676293661)) (lf 106115691421857) (lf 123710025162911) (lf 3522847)) (node (node (lf 128104447402121) (lf 131956025983066) (lf 128104447402121) (lf 128104447402121)) (lf 99135754527527676485861384) (lf 66527500738633) (lf 3391845))) (node (node (node (lf 1695879) (lf 12886007872) (lf 1695879) (lf 1695879)) (lf 104465886920854) (lf 1531274456747122756) (lf 8658034777)) (node (node (lf 7969822186296669536392) (lf 123155503644696) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399665325) (lf 1558297154291458122) (lf 141304224751857)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 70925010329633) (lf 3473717)) (node (node (lf 368683) (lf 139653278580836) (lf 368683) (lf 368683)) (lf 58829979623499) (lf 1080992018976014504) (lf 3539313)))) (node (node (node (node (lf 1597603) (lf 1089553) (lf 1597603) (lf 1597603)) (lf 11879702695) (lf 14832738507) (lf 13429734147099646853164)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 106115288719541) (lf 122060287959190) (lf 1794235)) (node (node (lf 6241624093) (lf 131952670539816) (lf 6241624093) (lf 6241624093)) (lf 69823350956079) (lf 123709890977997) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 128656283091016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111747322053) (lf 9445746397716005191840) (lf 3408201))) (node (node (node (lf 1237127) (lf 14630821978) (lf 1237127) (lf 1237127)) (lf 132504104607917) (lf 13893198023) (lf 1144045712696787118)) (node (node (lf 117110136316053) (lf 14362001425) (lf 117110136316053) (lf 117110136316053)) (lf 136902151184553) (lf 66526426865737) (lf 1153061708313116862)) (node (node (lf 14966595743) (lf 136351522422836) (lf 14966595743) (lf 14966595743)) (lf 140200551833759) (lf 53332690034775) (lf 3277077)) (node (node (lf 57727649128457) (lf 123159664394326) (lf 57727649128457) (lf 57727649128457)) (lf 118211393151171) (lf 62129454243941) (lf 3359067))) (node (node (node (lf 1679533) (lf 1105937) (lf 1679533) (lf 1679533)) (lf 101167217803412) (lf 132505178595533) (lf 1153054011328954544)) (node (node (lf 1253401) (lf 16912621692) (lf 1253401) (lf 1253401)) (lf 68723570860077) (lf 136903762043033) (lf 70926621089889)) (node (node (lf 106113677910169) (lf 139650191573046) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744817) (lf 140202699612375) (lf 3309861)) (node (node (lf 6789194545579406164104) (lf 125359358771296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128106595147913) (lf 66528037642281) (lf 3539301))) (node (node (node (lf 927837191354318982) (lf 14228185172) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339772813337) (lf 1531274456545656852) (lf 136904835801273)) (node (node (lf 50031738724379) (lf 131951596797976) (lf 50031738724379) (lf 50031738724379)) (lf 139101174472885) (lf 1810525) (lf 141304224686273)) (node (node (lf 29139809902627) (lf 117660629778496) (lf 29139809902627) (lf 29139809902627)) (lf 13356277955) (lf 106390194929471084095471648) (lf 3359035)) (node (node (lf 368677) (lf 16912449638) (lf 368677) (lf 368677)) (lf 12175328513094859710530) (lf 1630363545428901930) (lf 3449251)))) (node (node (node (node (lf 172037) (lf 12080685108) (lf 172037) (lf 172037)) (lf 16040452267) (lf 990906280989769924) (lf 69826572574823)) (node (node (lf 29139004497941) (lf 17046757502) (lf 29139004497941) (lf 29139004497941)) (lf 106115288719529) (lf 1777753) (lf 1711438235534327868)) (node (node (lf 10805813397) (lf 100067638165556) (lf 10805813397) (lf 10805813397)) (lf 69823216705591) (lf 139103322218709) (lf 3178765)) (node (node (lf 56628003282983) (lf 139651399532616) (lf 56628003282983) (lf 56628003282983)) (lf 7822338331541218279556) (lf 1876069) (lf 3539273))) (node (node (node (lf 79790579942186610048679940) (lf 15301910628) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8855301943827497320592) (lf 16040714439) (lf 7584210993)) (node (node (lf 7822230220957683957892) (lf 15033573472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 9150449853405299277976) (lf 53332287234073) (lf 70927023841345)) (node (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (lf 70922862583841) (lf 53332690001999) (lf 3408153)) (node (node (lf 89464347826474012186542088) (lf 131955757547606) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 963883583311200390) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 647185) (lf 11275395112) (lf 647185) (lf 647185)) (lf 11437260579666835849238) (lf 132506252353741) (lf 991287)) (node (node (lf 84628054252196339615170568) (lf 98966247473176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723839311925) (lf 136903762026649) (lf 141304359002361)) (node (node (lf 7084274890716363292816) (lf 117660227125306) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557105825) (lf 9371954918371161194702) (lf 3457321)) (node (node (lf 58827831877675) (lf 136354475212896) (lf 58827831877675) (lf 58827831877675)) (lf 128106595131529) (lf 132506789388489) (lf 3391851))) (node (node (node (lf 663569) (lf 14630838362) (lf 663569) (lf 663569)) (lf 31339772715033) (lf 119311307415701) (lf 136904768684216)) (node (node (lf 10404368998033204142098) (lf 98967321215016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971869) (lf 51133398294605) (lf 141303419248833)) (node (node (lf 55528894308389) (lf 12885737536) (lf 55528894308389) (lf 55528894308389)) (lf 1613893) (lf 123710025212113) (lf 3211583)) (node (node (lf 11879686309) (lf 138554169589866) (lf 11879686309) (lf 11879686309)) (lf 1053962173398221003) (lf 7584178253) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p2186578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd0a5d4c651086a195a5bccb7913592e9e33489a8974b0adc5c0476d8fee1db23efc8030fbd1cae39580649747050c2bd4371879a0f3c1b8838c85cb143c172869e8f7f027c1728248822b0454124472780a21efc3934ba189f6268a5cfc66b134116462c88656973b169c1bf83c88fd7089c0ee47e98fd21fac3e34b9b8bd619ea5ccc5e50cfd2e5e2fe89b08f271fc43c94b95812e09225c9c175048d2e460b78198971f19944a14b8d8c0226aa5c5c3990b5d2e262f684d30d012e1e1d98498970b0ecc24a4b838bf626aa5c0c5e50cf52dfe33089a896fb19844d94b7b847219425bcc5fd13552dde33389a096eb17b43404b6f935a2dbc4d84b7387f60df25b8c3990b4d2dbe30489a696db2db4332866b13892db64a2866312ad2dae49e866b12bd2da64fc85298cc626ea09fc13b027e289a087c8050f8a143c34f810f0ae91496294852700b1148e291852500b12d9e09f833a96cb1b8c33c4b6384ae094c09280bc96c30cac065826896bf1a3c34b897096bb2754348896096b725a4167898096b31b5459a4b578bd62bd25aac9310cd2247a3d6c8030f5a11ba5a9c66913c92a5e01c8a9696a312c457b4b4f89a62a225a6c3870fa52d2e2ee85ae969308643294b4789921212395c7fb0e552d164e884dd131d1f4e23787d30b452d0e2db838707922c46526846e9187230c043808516211ebe3fb87ae9683182446b47d18fee1f423a0c7f70e812cfe373867c967b1bec5474b3b8bba19fa3ccc7f70f312c162548b0494ef130c53b867096730c241334b37898619c259ac2df0d3d2cce46386850cc2236a598c7eb0fd12cbe2ef84aa965b028c527c4730f671ecc527824896570b34124472f8e5e0192594c32d0d6d1f263e587c8964f13dc34f4b2585460daa591c2d50d3d18ae31588ca9643202c3b98246963f0b7c58ec5750d3e2c6e40087c296330aa40784b1795c2234a58ac09716292b2e0668aca962b0dfc2434b1389ae2aea588c5dd0cad2c3e269867e961b12d4585c1510ae92c26051824a960f12c4582c4510ae52c0e46d8b018cc2231a3edc7f70fb52bfe0bf8247148a28b2236c24b08da168a57ec7c30ae92bee11881c095f3021c042862b8c56194a57bc38708dd2bd6158867a8f1b054455747178e2e1e32579c29d04a52bc614b836c95df142c239406989ee0dfc2444067810e021403480670dde194c31bc6850c6d2bb60a883488e431c8403241f583ea07c41a44aeb8cb6234a574c09f04912b9e16683428e3f1c7c0284ae582fe28b2388c69f100a1c443b682488e0b028c23947038e0a1c0a571c32d06d52b8632d88c694b7028c12441e383be078c27884ef01ee03ec1fa83ef14351e8636383110d550c0e3fd87a086030c0c029830084c705b4131825685f70bec52d4adf8832169a56ec29f04cd2b6e20e839e95a7275c26789b88b9b10741d245cb95a6172c48385cd1325172e2ec85cb12212b664cf85d313dd2b4e56989e895af0a2401e80e295ab271426489b295a726642e9891695a32b444ca85d312252b462dd85bd120d0f4e24b83d309392b3e197862f0d6d2b3617b82549597132c24c4ac9830e16a2563c1a704d51e6e3f5879a8b17162c0784ac58a6e15d254fca9f10892b0e159867a9583066c1354abf89ae19fa55ec58b092d2aee159867c957308c40e14ab78322094a3afc2ab0ebd2ad628f86a488f3008c00f847895670ba41294ab185aa0b12557c4510af12ab63d688030f852aae14e867e95530ddc1dc47638e2e1d8a3aec7f70eb92a9e09f822106752a9650a869e954729545164a69865a29a250aca150ed92a8650a87ae953f180441e4a9d864e09a254dc2d514812a6640687c0952f088403b4a95853a19f2549c66110812a463b58784951f0ab433e476b90061daa546c549092d2a2e1d483ca8f9f200c3e747458f961d12544c5e90cf11fd638887f48e931fec3a44a878bda2922542c2f7052e0d9a3afc23906d51c4e3af83410e261e22541c39d00b12a0614e826894ff0b3c34f4a7d8e261d7a53dc2b70cf511e6284847894f305bc0f54a778fe62006401880094eb132433f4a73899219f2538c2a3065a09a2537c4c90cf129b6156867a94d7134c33c4a61899e2982534c29704d1299e14f8a65865a09b2531c4c514c3153424b4a5f832216a23b9c7170ee5297615b823903b5296e17c805894b30a6413547158e2a1eca52bc6f30cf9295623a87d38fa61fac3d84a53849629463d98a4f8f961dc2526c7971497200c3d64a49856219fa523c5a3148b28743b7480d901e2032521c5570939290627d869e947f1bcc3bbc2a30cf51c6638c8776947b008400f824a94770a8c33e479d8e2a1e7251cc4dd0cf128de15686fb0cf528d6263849894670a741354a318df219e2517c2d5048d1f6640787d8945b0e1c2d14a2b8dca28a6271867c944f132424b4a258f421fec3c84a23887e089403b4a218c36276250fc8ef014624b23eec7eb0fb9287638987d28e1f1c3c3d684728e5b16b42d385e503291c86396870980a21c2439047038e06001250dc00500a21c0c3fd871e8ffb0e1c4c84707800a019438387fd0e5928663968064942f18244ee4a158e222012509c0cd093128460ba85ac941f0e542d644ab8736169a252ca0f094a268425589a4894b12cc25289b6941f26bc4e084a113bd) (ReplayFast.packedGroup 6 0x37a61dcbdf11e52ece0d5826685a700cc0168bb310e10456169811495d30b4c57442d78e821f120f7c2d703de0b0a61cc447075a0f3261bc311115130d61c0846e91530b3c0a883428f7322a40068011001e1ee25d0c50917412eee24f8bba98670e6c2434c318b7a168a617c00f0f011fc600787f097b720243e485748a1b14345ed4c2d8bba1dda615c4470af130a626484df11d5309e1cd8482984b091c1688c2382ee286a610c3950905307e26b8bde983b02742394c1b8142038a60cc15111bd305e1c383ca8ae31dc43a287150ede1e6c05184b5007a0e1c57b8ad70ae20f3a60ac17103d1304e1cf85ac97ff0b345ff4c1193120c2c4ab4c0f89ae2eda606c07900fa070a605c9bd17e223d2604c2b905462382603c38708e130162f1867897e30ae45f84c0389a60f9a600c5dd0cf52ffe0518bab17fb2a441244bfb859a05241a14bf985a62fde052824897eb0044006803897e700f41e74bf189ae19f2508c37f1421294e0518a5317d12fbe2e98a2c97db2c1c47b4beb88a212fc2b94be9896a1c125f3c5fb139d2f9646288890e412f8e2fd8a06962b1f3c3b585a3162a092a5f0c4cb17bf033424b4bdd833e06743834bdb889a15ca5cec79b17392f661bf85a695bf2b7c2314bd784620d025eac2a117a7033413442d185a22f460bd8246979f08c440d4bcd92e60a8c4a04bcb93f611444cb4bc98bba2ef422889f2978f2ab42374bc5978a26942518990978b1284254898a90271c5c4094bc382ea16a25e0c5dd0b512efe118828306812ef62f189948d070ae434143238cd62542190c32306421c82002c0a7000a1cda5ddc67d05460aa44724bb989be2ede154867c976b03ec50d412b89be04aa5d9c45107992ec603f807b0af122ee4eb89b90a6e27223bcc8bb00220034007877882570ae433e41078bf62812046c12b011a041c07e4baf93662e4633189a096c327bc554c66313712886154867a8a0f141c1c4846e913f24ac29b8928850313e4239427984f20a04145891e84f323fc13c890091370b344134897912e226c4e38545136d226e29d85411369225e4f189c50a6e2752449c9df09f62742447c55b0aba0042445c433087a0f92227c44f08961c82443c0b905ea0952441c94f0c02252a43fc9e309f6275210fc21f044605ca43dc03b006e126243bc5fd11ed21ce4ed84fb139921be3328661129921ae188831f127d219e500860113dd213e42789fb10c718044f4485f93f2216e33489568ac711042b280710c69157e2b180730abd215e09e80d4897b215c42d84bd098623ba42dc9910982239a42bc9df11f212fc4cd40819442276a024c08100912146428890104fa2372428c28f04f62382427c5fd0c12279a425c83b0a62120a41dc487024e120a41bc0cf04d120ce0bf8a2e905f252c15488f09057095c12a8203032d209e141817f048d2096185827b0681208626e881f8bc619fa40dc151051e0d2240cc6e5175900664258018902f20cc42f4815905e216a407c82710ad200e41088148ff7214440747f79076200a3f8c84f0ff51f8e42a87f68f97211c3f847bd90561f8a3dcc81f0f951ede40c87bc8f4f210c3dc478f907e1eda3c0c81b0f4d1dee412878e8ef320dc3c04035902e1dea012c0250069006e00d877883f700a45544077842a07ea024c025009101160128044808f0094023403f80f200fa020c079008100fe016803e808300b40204011802201da007c00f00ed003600680768033224c00c485f90f6006242dc8770031215e4378018902b219c00c480f91360062401c88300311fee44b80188fef227c00c47f1911e00623f1c87300311f2e43180188f7b216c00c47b9911600623dbc88700311e9e42f80188f1f21ac00c478190fe00623bdc857003101b6036801880d701ac00c403b8076006201cc039003100d601a80188ef3205400c406f80de006201bc037003101463c0805080cb1f8c032470d8fc61c32002c7e300091d663f187a68e171fc4385473b8fe21cea39ac7f10e691c763f8871c8ea71fec3ac416b8fee05aa3a8c8030f711d3e40187788e53203c394474d901e1eda098c78f02611d1e3c7877a8e671e3c3a3408f8f96023a398c7cb0f7905ae3a9816a8e531d440b541318e9e04c2392c74d0261023e399808e80cb1cc403240518e520142391c72300a11c363928050800b1c34002470b8e1600125afc39b0b5d2bfe2e98afe95f30a845b04acf8dd62b3a119c07d0465029e00f80a6830700840c1418180420602063c02f018d069601881a48717008c1c5438d80460e3201fc01d007d115603f845488a701fc2294041803a010256dc5e3161d2aa60fe8b9083f702140fd46e180762aa22e6c6e115f111a60158ada88cf00ac2e64465810e11a21dfc03b077d0eee01d83ba877b00ec1de43b980760ee21d1c02b0745012601a804888c7021c2314241810e119a05dc08708c9009e01380ba817b009c05e40bf804e02fa11ec085047908ee042823a82bf021412040838106057a022c0350089011e01a804682c3020c0b04a238076288a069c03701a5035601b80d4873f00ac1cf423f810a08fa0b1c08302c506be01c81ae835b00e40d643a580560e921d0c02b07410e9e01583a6833300a40cc41978052065a0cac02903292d765af8b5c975b133c33e41fb83f608fa5d5c151050a)) (q (ReplayFast.packedGroup 6 0x19c007800d0022203a083c10713fd2a5e0338a9697eb003c5fa4d57941a198c4e14d558e661ed2581c2a918d12b862848a5295830a5c196826691af033c68b48d3802606345b148cf8e821d740708ac1037d230e139824680cf2b8446988c300ce1b8c58148cb8bc2297a461cb0311861a3446548c3919e17f434288d680cf019c4614d538a7613ec2b941c3807a0a3c0e14d518666099a6a7c0cd053609aa5a0c013004d2cce5b18d290026345a590c5dd146d2c5e05182770491209616788249603179446d4aeb85be2c8246dc4df118f0aec33f46838df61a0a2e6c6e7025508ce3b582468417069c133408586860d24105823280cf2ccc4678085118e2bac58088db0b9a019a042cb33119e2c0446d88d7162e1b8c0424b3396662d026a6c01302da2d8a6a5c32d15b9352604b82cb04a9351e00a80269a8b174c01e828f02a208c422885790f8a1d743cc81c30b422fca0f9c1f303f20d226a1c411081a15ea58ac4c91629301e1428c069a8305b40cb451386f60ee2171c2e30a261a7a288c511070a11ba69fc2a90cfd08be115822e9a7b05d43ae81c29a77028c1224d398bb22ae601e828f157134de5ec846e9a6b028c699cb351a632a846714d2f82ea06fa696c2e1068134ae11883489a53095c0488b629a4f051c2ba4d2584de07341344c7f98fe114a315c7a508a5021e22a8342810b021c04286010c55348e04b80e29a4305e450d4a79816e12121dfc3e5077e0f9a10ac327052e014c690811b023e0b241b18695042a29e41294d21852e095268fc5eb1a3b0a9c33d4d1b8cc225c268cc7170681345e135822104d134560938469002a02f2177c2ef05e20162689c2b105660112688c4a70e0922b626484828bef07842fb41538df622b41b3815300b122b637d88a3846e0d92401c94f0bfa25423f0c8ad001e003400888028c2f01443f086168f6f228c0078011001a1eda687c125004d343630d89329a1719ac17fc669137508be1178720800f001c17f4c87800e321a656c00719592a0e0038a8297eb001c5fa406d800e01b2035c00700d500de003803680df001c0374039800e00e243dc00710f500ee003803a8a4b001c2924523800e148a5b1c00716c50bee00382fa8e5b001c3964059800e0162684c201047d07a60fe81e89a0f0bdc1a8811f04a932c62138cb09a0b17a43be4d038c5e06b2680c0a305cd33fe270834a99fb0a9c652c5eb0d01317e37e8ca494ab17ac518484398be28ba003c00710850b9e1c38a5505cd30fe378877c826303e4187813082fb08b40be81ba90ab16f41d88387187d001e330800710a933d601e8cf499f703441374cf982660daa560c0c1158133de0a880dc99eb0eac1e54cf38d0a1fea678c0c1061209a2677c6e70cf533b615080cd15392a3606684d1151933ae041859a844308840d64ce9844606b222ac8010f091096212845499cf0e0450d4ce58a021a7a671c50108e532ae1188bd188a2191216dc2db17a107c616d824703e20d0238ec6d50a122c8a01fc71d007d30ae3c288011669308e0bd8c2297ef0b745fb4ae784e60c2c5734c0785be028c28484b5149d14fe29f8c2a97df17ac15e47b38146129c3d98704908f19f433c85e5057920fe25c8c068497028c125477d89c219e21a5c6fb0bd21a02173c17f17dd00ae2718caa8053095c1a5825880171c343be82e68013028c65b4007800e002c004868d108e1a143fd802b005216b4300883e97f70c3c5fd4b058a6e2c12665c537199533860d4832904d9337e26785718dfa2a3a125c17f0ae2092a66ec4d719b70aec33e4cd9846206ea66bc5990ce61652412c2311049335607980ef0266058a669c1510e0a2ab42ba4cd18c120062667c5ed0cfd333609b816299971b745824cc9898a1212663c2b3198b02dc12a4cc38bd20f9a17fc2fd05fe0162660c4a701461ecc23a4cbf88c20f921dfc377077d32f6171814b069122fe09b80828fef22fc007800d0fed32ee0cd8b3899730a741334cb380661c246594cb785aa14045274cb58dce2fc2659c42d196304bc50c4caf81320922616c6fb18592a0e242848702522a0a656c00f002200da655c15d01e52d7e2ef8b5e99531264653c43d0dc1329626c8a3a994729146184ca180fe01e41e788b2993f02440134c9d82d207b40f24c9b8dfa28ea64cc5fd13f91d1e3a3880a992f03ec07b80a6992b05742cb4a5b850a296a649c11f004d32465a384870a3a323e1e88c8d86ee0e82645c5fb137932262708c04990f153c2a58bf4990b00b4018888502fe06fa641cc0d02fe2302640c51f090931fe02887a898fb0a2c141898498f70a3c61b4c798a1e0b6434f4c77871a1e4c3914c758f8a043c286871e98e70a3c0a8834698e30de420a83a098df18244f74bdb97b62c8a636c5e316bd1c7638e872298d7131c2414c6989ca207a633c60913ad3196304891098c711444834c618b5216b42f1839e98bf28545914c5d8512296a62dc49f0cfd316630488f098af13ec62acb23163615ca227c07f089d314e5de8c518c12264a627c60913c931361428bfe9633033426b8b188f831d343e042d185122ba4168870898970c445dfc2cd177d31261658248984f13746134c4788a23102621c4fd188531161888bab859a2eaa621c0f709e131062ec8bf2987f00f41e5440b8af2102c2ba4c3d8182) (ReplayFast.packedGroup 6 0x29a404a8a630a9a196c479897f12ce35644d48293097603d624e8309144610c421b865b0a9a1a144fb86cf14c626a424b854d0cb60b3c07a87850fe60d0433885d5044e16d44f986e90ca903d616788010e9e29fc67282c509ee272c07a84f49b7737cc04a865b11e636ec4ec48178022003400788169be70f1c534865b1be625fc3428df98d9e27da6f9c3c704d20a641388a69012a37cc32d88f312fe244c3428a7793ee196c32e89bb14c626a42a686910d1e125c4b389cb099a0b3c28089950d3e176c53b4df3878e09a414c827114d2025432d865f0cba23cc4bf891313b21a144fb868f13961a440dbc4fb09820544462888912ce0b3c6fb8a41061e0c34402880910161d043fa87c90e2e19c42ba83490a7206dc39780e101c61cec6f8c089018d37ae3168d66878f196c6f98deb0d220f1a6f5c9d9195b1b346fe43c78cb637e404a88f30232033c1e38293052a25fc48986851ade27dc656855b0d1a27c46ae86eb1be21ada1e3cdf91be6046406780950cb60f1c4bf829704ce37ac3758df10d6e156c6b9821706ca0dac17ac2f502c11c6e34789ca878f196c4b3809511e637cc4ec8dfb061e0c34020c1510cb6259c26088c51112030434789cb0d0a27dc1678a4109f62014404880b0e821fd43e4871701c219c42ba857b069214e41e381b70e561c6c0204dfd8d0a27da6fdc65b1be6276404a88f312ce1a146fd4df98cb637cc4ec809511e636ee32d832d12fe1b6c149833312ce0c24342868f1bf236ea6fbc2cf1bee22a26fdc9f70d1e37e616788a9139637de3c28df5900229026f9c119019e02542a68deb0dd237c434886b7066a0cb41308cad08b637cc3428df504aa080c1828121025216626facd990b3616642628127017937ce6948257098a02e46754df18c5e18b46564425879610941e74def8b6a19c26f6c68513ee196c6d54b859ae6033c0d58b85006d08fe0ed81d903fe08fa6f5c65b13e6196c3428dab13ed35be14c8d6e9bd301641ce8482847b2d8c05e8053032d08363008996838f265c2fe89988233196c32e89ba820b07fc11e4101831a095a076c1930b5902ce447849c812b196c32e89bb1bce0a6c5e98337066a35642ad8be113520cb44bf80cd1a9e02541068bdf093a127c26a84d1076e07a44ca89d900721b6c0d3816d1226012414885db0ce21fcc52580ed012e02cc239810109ee13e427a89ca81db096c076812102c502566f3820d0536004c06480a904d609a419b8d17012a04140e38256820b03b408c868f0209379e32d865913f1083632d86590cba27e414d833317a626ea0d2c167041a07b40d24de593ca378e33389b89bc3085c11e4ddf8a0213ca3a9c2f505e601620d2c1a50ea606026eecac3157613942f74ddb86822a441234dd98df62d3a6ebc4c9092937562f684dd1ba70a9c33f4dd18cb6197c4a648bf8b3a22fc2c94dcf89ba17a45b24a9b8daa2a6a6c0c69112cd2f1e27c8387178e36026e5c6dd1b9537364008a7e9b9708c46394dc98c0226e26e3c60913710bb62fe89bc85d70bb417580589b8b0fbc3904dc38c12270a2e8c6011379171e193826682a7054c48885c713c9054e2dc85d11225019e03381529a27019c689400780ce001a643c067190d32b60338cac9507019c541400f80ce003a006c067001900460338010911f019c447452580ce1492291c0670a450bee03382fa808b019c022404780ce011a511c067144501660338058801707e40054dc18cd227e26dfc4cb090d36f60908cc49b77196c4fb4db98d0a1a244ea4db7840606626dac2a517a536ce1428cae8fe3019c00887f09b63165c2cd841b017536be37c8b4e85df019c1774dad840604a41824c2f80ce004461745d5893e1334268899511e6175414986709b571a346d4c5fd13e1369e6d386cb0d9a27726d3c9df0da2280a6d2c6cb0d9e260a6d1c4971b4302440694d9f875e111c1e64d9d80ce14742908058994b2564361896c87fb0adc37d8ca486f710dc1bd83fc9b37033c1374d99823e020a6c4c3b509291d5649a8d89125d1d4e3a987549b2f17f44994d95846e0db20eac06703aa01126c2cd851251364e330893a9b2302ec2c94d8f92763636330893095bb06a456e4d8b899e12526c4c6091271361e332891e9b0b199c4984cc394961a74237446780ce17a423084e10696164c15c82b7008a330c1f2837708cd360e30089329b03128429b85729aff260c6bec60912f935ee1398283120135e64b5860912c935de491891f11be24846bac27d061622a26b9c067001a32b26b8c17f118514be4d489310a5e2762686c9351a1a24c2217cba1134a14044e34413885e104c1204cd3896a334a6b7c1a904cd33de051828519ed35b6033800f002200343fd43a587c60f9420c83a49ad705fc5294d69937218244df4d6784462fd26b2c0d1092d358e49f8c0711c12fd60338bf4820f041c4f6421f82ea087a297c8f3180e25fa125c289049514ae29580550a5d092e2e9824a97bb00c45ee4855894e215263dc6c918f530de36a8c3691531b544544be590822f92412c6d3104914fe254853e85b70a0c16d4c458d92311261cc4a9187132c603f8cb09ac31afc59a4ce1853e338260ac4c51901144e10e8c1483d310dc289416f82de07a26afc9f11abb17f44f94d5b8c1227ca6acc067001e003400887a6901f))) (q (q (ReplayFast.packedGroup 6 0xfac6124187918a2224420872f17ca0fb4385412f898215d42b9867102a211142da85d712fe27cc31786eb046a1952088c8011646360207ac4f917d102ce50e85a2810b0e542d340419bce025432d865d036224c44dd8841118a010429a854d0aba156c2ab89d91ab2272c19a81a91b6a352c479897f1bfa1b6c16f84fb010a1a7a020c65d0cb603d44d489bb012a379c5f08041132a131c24b80cf0d0a27dc3468b8d13e20e6c21b40418166197432d89bb0782010403980d107721272020c65d0cb626ec07a89a917c20f0447984c30166379c08883b91ab2081c0d48d4b0d0a196c32e89bb01ea26a45f088f3092a13144ec897f02a21b6c24e809512620a346f389f70d221a3c4b389cb09f637dc020812f17b50446088865b0cba26ec07a89a91bce1a344f88187098a1a1424a89f7087e1adc3748d5c830f379c32d89d9195a196c4ec8de71b02196c6f381110d1a27c404a89310cba26ec07a89a917c223cc0d8818713e61a142fe89f6830f1084261828d0cb62314420862d0d0a1a3c35b89f713961bac16a84fb148225fc42188051012202c04281511bee1db43e487170a7a0c34574857b03ea11345f24111812a196c498865d137603d44d48be111e60a340d88de706120ccc19a832d066e259c6ac897f059a07344ca84c3022213144ec86db02a22eac3c387850f161db43fa874f0f92091c5748671058605a40e241118cb619744dd80f513522f844798de7066e0cd46ac81cd132a130c0238421065a25fc199896706120254498828d016623144448841092e033c13082650f4e1a144fb86cf022219c42da85cf030e07620e2c1ed038907362638d88838b1b6c32d88c51082173c0c087571a861c9a059c65b01ea26a432e89bb012a24c46f381c5039a0c241998335065a259c44780b312fe0b345f0849504c2099414388f3093e131426389d9008e1b6c5d587870eda1fd4123867102ea16d40ec41cd838a0dbc32d80f51352231444488410cba26ec04a89311bce299c479828d0d0a1a4434789f712ce272c16a840b092a127c26284c713b2265436684fb039a290442189e5100a05d41ca87f51bde16aa205c65b1bce1a144fb809512621a444b382d50d1e272c32e89bb01ea26a453388f3118a21040d885350a9a223c4ec81a90d9a352c520897f010b054436d84c1051a2014404880b0eda1fd43e487170492091c338840b0af207d41a4809f0e4e190c3b38084839b0b542e7828d166e1fcc3b586130c2a2ba45178caf1a41071604a865b1262379c32e89bb01ea26a41db8dfb14ce23cc14683b3132a0ddc00a8b8d0d0a124426289f70d221a3c134826f13b21b344b389cb038a073416a85ab1482279440285cf0fea2cda6fdc335066e00425c6c4871076009a533c0cd17c20a94521c88f035209b22c2c5850b02120a25bcc8b13710a065c689a681eb025432d893101ea0a341438de70cb619744dd897f11e60cb46da40f58cb6379c32e89bb01ea033447984bb03e2299a104c691148507c63428de681eb197432d89bb1bce03d4702820903e237f2104c7f90aba37ea0f8c65b1bce19744dd8281132a12dc07a8e0913b21424366801508d619b41dc84210ab6125c34884e912ce36d416a8b2306120cb440287ff101625fc3d7876d0e321c5c2888bf903e20b0c5fd834104122f92704c54d092e1344479868514cf1a444fb8a4392ce002438d40f58cb60a044ca84b70cba26ec6f380f5066e157452187a7093a0ddc6f982691b6a071414f81cd11e625fc051868513ee1b3c16f82490ed616bc3f989e50b9e19c2521c1a71be503d632d8281132a12dc32e89bb1bce290c2a68e090f4e069c533826f12fe0ccc19a896701ea003a0c3c18713c9382632e865b1376379c7018e07866a06a41374a438cba196c4dd846b1bce19b44ec8a430f4e380c19a81a919c209b44bf82a50db623cc27484970a6a155c66984f91395380e00883b70165290e0d38a6704de09ac4bf830906660a9436d8967189a23ca140c65d0cb626ec6f38e031c0e1e9c0d38a671be609bc135897f06660cd41528967001e23cc166855b076a12ec05182490936290c3b884cd13961c5414089d89c0f197432d89bb1bce3814703855d092e13344ec83370cba196c4dd8de71b6a20dc479829f12fe301c6fe4e07801a0ed46fd4e05866a06a46cd4e038cba196c4dd8de70766126424e80b314861354266853519c2272c47989d912fe13e436d8cd28197032c1364e01937e370c4dc4be797ce27326ffc0a312b232dc4c34dfb8ff2156c0064df9897612dc4734df3866e33ea1b8c03d06e136ee2fe8a0c9a3327bc32cc6091419025632d8659012a27e2511ca23140d306e00680110fc529de0a58c1a9447197c50047f9819e127232fc5fb13dd0a4e1958a97052e0ca46b9826a8233117c00386a4812b196c149811901a229a404a897e8bab17f448a41b78d0a281204ac65b0d0a37e414983370232034413482990cb6244c1498337023203441348271012a06dc342865b14ee23ca0dbc65b0d22276404a865b11e6196c34781b7139510de30089e4836f0a4c19b81190d0a034413482710cb627dc32d865f0cba06da1e3cd1910150a4e32d865d052626ea088c2cf0fe61fe4400874f0e2e29fc0f782c306820d0c08884110412051439042939b7637cc19a8333078e) (ReplayFast.packedGroup 6 0x3abe332894a9d5b25ac59189349d57063c1294a17942e275a754c959062a24f2753c499012221ea752c6650fc13a8e33189bc8ba317444e143dd93be23e425a89ae87b70f741ed85929d4325bc18889869d3f05fc49c4e9d846a194a74dc013032d3a665a4869f0c022d6a6bbcd771259189e313861f0c3a27c2313c9f30c4e27ea74bce9713c2282436d89869d2f3a5c4c286d513bd3a5e36686cf12f52a3e3738a8e9d2b25b459189369d273a4c74a89dd0d8e25ea74ac6c50d92260a749c9e3140e1b744c44e8f923a24ec62e88fc9c5f278c4d9893b1312334c47e41119d1e04423f9c7f31c5d3a465bf89b29d1f2c8c2ed409592d202544b74e8d8ece396c3308d5e9d170a6412b435386a20d4c2cd4da5935a269436e89748db31b646d28a030da6261236cc98714121b6450244d1801e13423a3c2d516461d1c1614e8985aa0b3c49144d19ada00342684b4992ca29fc4be4225844a2d22743c67d1d0b0a9c2f74e839d06278436489869d071afc35e897a9d031bcc51d4e7f8de62fc273ece2113c939ee2f485ce9cf3205c3338d589cef1a7c2848b789cb339645064e7592a219a44f94e739cb62832738cd1b12cd39be1f586611ab139ae73589b2882b1a3c7054379882a0de41cf4e6d8fc219ac40b47f38fe6389436989889cd7267c25189c49ccb399459b4e699342199c4d44e67930217f44c14e659a16200a731c9771cc3199c4bf4e5f859a0b1272ec0411c6d396e5008e598bfa281a72bc66112fd395603a83389ca713147254e51852e20aa727c6fb14753936008800d10f5392e24b84951ae6033c1db803a9c931a3c3b38e479c5238ca21bc43713e1197632e89830daa2772722c3db0832118a721c00d0031390625889b68ff713443fd4557801a155a71fc9d91c7b199c4db4e3b8d1e2ed271cca05130e1b744f04e378f4e282271ac7f5141a281436289e09c671a2434788669c6319844d4891313ca265449889d9049623ca1e8c96f1272261c44d891a860b015402b830487470f441bb83a29c5f283450286c7130d38b633389c29c5708c44be4e299b021984713c60113e1389635d87f29c4736043308e21911e27ca70fca0d1c3b38544f74e1b90de217a70cc6651299385e5068e158c12281a709c6ff0ca538460208cd09c1f0cdc19a800e887710ec3294e0d8bba382e02089f50cc2282a704c95f0cce259a702c5fd13012e5e4d58b97135902fe07780f1023e02fa6f7c9d912ce25fc4988bab11e537b60208db59b6a27026f3c5fd13b537463a98dc9852e094a6dfc3dd07a212526dac0410cce27d26cbc6890b9d1b2e36589a69b0319844f24d4b8b461804690c93302fe2452668c9fd13d61804504486790ce2832656c66713c932661588252992727dc61dc66912a9306e50389bf0a8227725dac883170b299c4e24b698cce27ca59bc9c30cce27da43bc87711e92ba64f983b11331299e33389f8911f17ec4f848838cc22da23fac7f5140e1af44ee47f58d761b444f147f3940e1afc4c147a79932280a3b3ca0d0cc227da385c66113e51b5e4e0854113bd1b2e28489d68ce3269c4d5866f8bf626b232ec6d30da225ea32dc65b0cba23a425689a48cbb128425388ee8cb726dc4d084b511d5195668589450cce2532321c9390bb7365c49a45d79b4e281450486d713c1173e42781068b570f6420c839e8aaf01043f844d199a21e3a205c9f70a02272a1f8c05500ae0c1a18ec0f31732012218dc31b063a28620a3c1470aea04b407043ed8a9e152c1f5c00f18350b6e20c841d0b390a36194836a850f0d941b482a102c109960208a0a84b7063c12d403f829e054401f421f83da0b12104c0b71b7d07c64a8860912a907b607b8bb4808301046e841878aba061a0e6c88312a9061e2ad8bf482a737244de412f8a022cd2088c969012b17f44b540419bce025432d865d137604bc02081f113ee04444f984f70d1e272c27d850113b226a43748be114c6131466480cf1926165a088c65b1bda379a020c12f012a196c498804112260a2c32e89bb1bce054c4ec81110d7219bc0e288f30d0a27dc36786cb12fe27cc1968acf0d6e082431689a91ab2034453141118cb6379c6fe865b012a24c46f3818702221fca0c3c65b02a6276409780950082244c32e89bb1bce061c4f985d7039a071447941cd9262244c1458671093e19b406b84bb166e26a44ca8a63092a0ecc1da80d1019e1e9c6ac8b85066a099c34882bf12ce1bb4421821f0d6d061e09780950cb624c40208913051619744dd8de7030e25fc16f8b35100a1db441389e5038a23cc62e89a914c613140678b8d073626542ed8b36838b03342688496830f1ba4489832d159e1adc3488bd50c5a259c4798d5916460b54068880514c61db462e89a882a7196c6f38cad0cb619744dd812f030e0254498804112260a2c6f381c511e6073433885b50bb6054c4ca868513ee082425589a8838b196c32e89bb025e061c04a89310082244c1458de7038a19c40e6c7f3022237f20e2c9130bb6265426a8bde830f127c2608c3a825f025432d89310082244c145865d1376379c29a854d0aba156c2ab89d91ab2272c103833503e227dc36684fb02221e143e187f3025e23cc5ea897f05be2cd440287ff0eda1d3416d8249048e13c4277808b021205dc6c088c5111221045fd818707e2)) (q (ReplayFast.packedGroup 6 0x2b6c0238e1b06c23d8c68b88d7032600dc2d3837907261d4c02c82550236049c27a436183220a641b081dc9e633cc42e485c1122d3cc64cc85c3120d1fae34787670d1e3e9c3478e711c92389c71d867f09ae2b6c023867b0d7204443478e910a123f1c4bf89f91d8623cc7cc8f31059e0544147880b12261c5c3f54fc78cc239247138e3b0cfe135c56d867b0d7204443478e910a12127c4c488fd133e29fc0a8880510161c5c6ba895714be3d8c48e81750b920a3c01e88ce8fd70d140c887ea822339247e38cef0ece38ec724867b1f8e1bec34986b90cfe135c7e581111f9b379c4ee41118a12176c08888050f5e2fa443b4fcb9c923f1c33d86fb0d262de27e3ce3b1c9219ec35c867f09ae3f1c3478f9f1f963a844b74fcb9f3e3f26330852e9f3f262449d8f9f14193f1e4d4868f16f93f160c685a89f8726542288c5486af0d5c0ed4fc189c63ef27dfc4e31a7d3ef615d86809f773eac13e88de9f730aec33d4fb7856631a27dac66711d53ece227857a9f630a8c61d4faf853a19ea7d6c4cf0cf136de09980828b2308e40ed81dd02da36dc2c8836c9f5709cc13b88e49c4f1a3c7134fa992720a7461d4d2b940a261c4f0896f1c7234ac47d82a9192534ae166827102a23134051830b049225543b582a70f0a34ac48d4f8184e23ac47c08f989f4f27647d2c66113c53e8e4c48f9d1275389e7d189f713ca1a4c7134fa38d263d6a7d0c2a31c353e7e4f18f9d980e23f241fc97311ca028c41f4f9b851223f27cccf0512ce27dc4fc89d912fe3b0c4798f3108aa22a27cbc5c912210ec64b98977076211445a14f9582fe376a7c9c9d90dba25fa7c8c9230dba24b225bc667096d3e3e49d899f123a092c47e4f8d92622764479897f1d8631327c5c4e5176d3e2633289489f0f1a4c6d44f8584ea0a244704f839ae6003405f4f81983e386a750c9e111f6261c49c8ea118993dfe3b386611c393df633489509d5f3abc4f74f7b8c4e186c5004f7980e20cac7bbc1ad1971145628a84d90905390e0078e429eeb234c68b4f63853a3d8a7b9c387133d3dc654a86549edf269436889ac9e8b00347a24f6d82ea025c12b4f6b8c0227ea7b4c28919813d9e2718bb695470e1c12a8253012e05d45514f658cc6242a7b1cc1f16653d8633089ee9ebf378c3008f5d8cce26f27adc66110cd3d661668afe9eaf0ee409d8f55802a034a7a9c667102d1b6e36d897e9ea309d449b4f4f865e0cc43944f4d93b6054447a4e8b83223a2a72ac0731ca93d2e0c782989e93260c16689349e8f17f4771463380e601c43194b4996921a7c6bc8609059e260a462c8c51e6a22ca7a2c00f00221e3a777c89b12110ce603980750c5a0ce435b46cb9d321b2c3008eee856b0ad41b544c18aea25ec53f89628977130425d89a49e87080c10081d69e832f7c6a78bd30aaa156454b4f3f823e048412a4f3d91c6239453f88fa9e770fa420f4f3985f21a923fbc0110fed3cde03f807b0af53cd603f8079116e0ec41e64f3392660b544b44f3192ce29fc4bf4f2f80f601f41a34c2f801a30ba6fcc0c101b934b61168d2c898737e447484c313152a36546890e8193032401b4f2d85aa0b0a795c99d131614244c84f298c5a194a793c62d0d6d1fc622b86528e5300343f8419d82ee06743944f258c0e1c82791c2ad10553c864c282df126d21ae4358c109e3f2be47644ebb80823aea78ec9a508a2262a78dca01126635844c04f0d9e1a275a78cc03b006e126a78bc66713b13c5636e8e629e27276c36e89809e23245c50289e912d624d447b817f0512210a690cd2113cd3c3e33389f09a4334843e94dc38cc6370c4df4e498d123922786c60113b53c1e78389389e17137c53c4e498d1e39247464f098ece19844b382d512613c1e4ce89b1123627b44f0824b11f5083610689929ddf3bbc4ed4e498d12105434985dd1c913c167418a0d13c61b544c44f039326269c25c88f08d8725f44c085fb13051b063608a0b130a1b244ef46c19e061b0c360897a9e07278c36d89889e03249c0bf89089dff10cc22086529dfb19844ec4efb9b0227ba5f1cbe313dd360e6c1892e9d3b18bc3758e9c9df319a44a74ef78dbe2ed277ac66713893a7e74f891a9da73b4c4d64ef393f6260469589149de325f430089809ddf14244d54eed92ce3bae334893c9dd3033470d4e338d2638ca773c6930b9d3b962648bb49d1b1a4c7464ee3929e3b8633489f09dbf0a7470d4edd93ca244c4bf889b1261328e0bf8ca311353b6e4bf830b12993b6633389be9c8319a44a24a47948e226a71cc65d1c712f165e2898d1c82268276bced70cce3ac675889a89daf3ae44e14ed58cd22522769ca050a122772758ceb113ed3a2634f8e8912e224846b089589da31a7c744896312422d644ac4ebd9d123af44904ecf8d3e2d6c2fe896b14fe260a766cbd316653b2e4ad831112e53b265fa8d7304d93b1e21e83b88b2f36642cb4ec58cc2259a049c093006d304660889709d87259c188897e9d831e6c5f946d78dae282a14cc29904a53afe333895e858b23a44848bcf12e9083e4bf8d2b1225079616382c5041e079275ec2df12b12ec65d888bc9d7727d433489529d7326dc28489a09d6f260c18589509d673acc4a14e2b9c56244275ac091006d3ace185897497072e0c4d34eb18a1227620f8c1f11295) (ReplayFast.packedGroup 6 0x35f44c3502d89ba2a1a6bbc80510161db438b902d1aed40d668f8654a067137c66d503193b21b544bf502f9dba259a816c2df048d401e26e90069473178c51c439f8b52169c0ca8057073d40ae3788678847b08f441550298dbe173a813c6850b9d409679f8162858b269416289aca03f1bec3bb45878b06161c33c457d8afa160433c501b9fa227127e9c9b31fa6271280ccfd7134d2f5e4c48bd71239400e4d9899f1276247447e8d0113dd3f6e1598a2a82231a3c0884fc38862166a7e0c66113293e8625187d28a931be42f58fc08087010c15d80be82230d5c5da85490d2e04427cecb171f33316447d4f979a120772568cad11f2e264a2c8c6f90bd616447e080469f2f3e5c4f24f419fb625fa79ec9b113da267449c891b1a0223ea764c25500b2047c1b64d9789c6336c2f7867899c3011c0ee4c5998b223da2acc2730e210de615d8b9886af1a3c71d83790d260d5c6ec8d9706f238ec79e835786ae386a2aaced513b10d5e1bc83571c761bec5f88697022215642aa82a3111a39ba1abc6931b2e386c1bc86890d2638ec34b81110ab2155429a82a306ae012480d8ce1202a123c758ce490cfd33867398e351dfa1d9c3308fc90bb627cc4b38eb11f850d5e1518b99174a179426b848f008e33847648bf506ad3cf67d08ada999f1f843348d58911b08d41949002908b211444688c90e412e6e41e888511821c8252cc2b70df62e6a3f5c4d3199d00e606682a900722f4a1bcc3791c3513062848f3d02a213021bcc3790fd61a2471d8697022215642aa8a590d263e747a08f5b12fe244c4798eb1051e3e627a0c4d71e813e7614e85dd1f8a19fc2478d1694b317ac524848f14b11fae3f58e1a983f17ac76547eb8d2e0de471d8f9d183e1d9c3f59024983f3c142f58c1e9f3b3e741bc8e3b0dde407c5a78c0f1c611fae80c87ea9f3b38ec34b83791f3a17743448c1f0ece409458187eaa04b1d9c71d80490fd6406e26b901a983f3b2c60f50238cae193c10d823a970f21ec0698b86907f20fc4be502191ea1804478501f8dde347a80ec0a301c53f267e4898b096a239a7e4c4b1097e23a2120c3e507c610641204f7f85662afa1bcc3791c353dd64b189a512f623bc49682cd14b53b9e2f68ecb85762afa602c97511d209f44a147ef8bca0ac47ef452f9d96256a1bcce3b0d121c04773837909a62a543b387ef0a5e30147bf47ef89a60334154901b09320f5c34043799dce1a2434b81111c760de426b848f0d26173c3f7829d1ee90de677380490d121c0471d8a9520360de47e487669dcf1a2438090131dcd406626980cd05522afc80d83d70931405680c8a328fdf3cc4749901513f226cc4c489e3140e247447e899f12760bc401e8151096a028c65587ef0e660a0c07150159cae3bf45bf8e932029406e7a080cd0552235c05f4a5994b2406654b8a80a02f0a9c6674e319c623a864d98ea113c540563308ec311e624c462689669e633cc44f989130bb22652809c2a7170140461538b88a01f09cc13d88fea01b2e64805c2a71c35402626990078bda19e2802c34713112b1e0668ac680732a5c1354037806e00e4135500386d60d940908160a00316ec5514d6b923a35ac47e4fff985a19527fec7af1a213fee33587e09ff30ae46344c99832232627fbc6e316ad3bce4c08f4d1de53fd63468bb49fe73ebc32a4ff1832616a27f7ce490b512f462e08bd09fdb2c0c479444f8456113a7cec6891e090d1e7ce8a0c86270b7c5e7422b862608ac1a34feb88a208bc3224fe986fe0f2a7f3c14d0ae93f9627288c78bda231a7f1c4e50bd219fa7f0c5e514bd3f7e0c88fc51fbb07740ec8217035d10e621c816f82de17e27edc669127d2dd615b8b749f7b17ac7de4591856e16441fe4fd99312296c47e4fd792fa296c4784fd5857213941a54fd39a2223f27e8c66b12ad1ef60068011001e1ef2461c2bb1701001613988c3049205e40024fcf8c3626aa68ec5ed1a393f2e1668a5b113623727dcc6ef0bd63ee27e3c5e909ca2d927bdc8ef0daa2392784c9750daa2692577c0a515dd37de3538f08978f12845e344d1897e134246bc01311ad007603d801c98971b1c62542f18c723dea10ac2f10429164637f85909a8b1b546fb4361852e0d82268c6dd1a8900fe00884d0803b007401f431d98d20c72233c6fb08cd33d62e48cf49a0312e46804cf7896a33da6a9c6bd1aa53d0614d8f409f7715340e24dc18cca3702435c2c110d53ce619e8fba8def1bdc79c4f9f8a36120a56ec32915b92b3614b8acc9c4b1a9c71243ed8a9a0fb268ac4811a29220e35388829f2301ec03e83489f1f05242ba41e581160792765cecb132225cc4928c4d11cd2e2e5c580069f03039468b4f6389a62ed2750cf8f13dd3a363648cd29c4f195c5d484629a5724b449186c9127504463448110876325f41d8897a97ff3e4449a43939286247c4a48bff11c1044671d8e490222133c33c86f90d1e3a32088c11107260a8c27a4c3794fe115461b43938726044414e84f58d1e386a1c9c111072634ac27a8e269a5726c469589389c4f1a3c71d8e490cf2135c3f543938726392471d867909ae1a3c7828c1f86f21fac4b78ea113611fae7e4837889eb1a3c38043938dc6044471d8f811c36307c33083799f3e26ca088c68f1c76389c724867b0fd604447e2867f09ae)))) (q (q (q (ReplayFast.packedGroup 6 0x42462da849f001e0044006803b004a35cc84b87bd21320e9451a90970f7a127c0078011001a00ec01285b521320e946ac878f0b7a1e041f284610fee205c84884ad0f6d426684b87bd093e003c008800d007616d401283e508c21fdc1f18d7307362d9408888150aca128424d8816a12f35642da8011001e00342e485bb0f023d1452f849f21060ff41bc88470f6e1be425f87f689671f2c7a287bd07c60f941cd8461102a12cc3fb50958cfa19fc2f58700a127121c20e8b46a123137c463508f825214ca846c419083a16620fdc1fb00ee075a845c9b30a122832795c973124a11ac35c856b11ce422434786df131e267479580f515422d62844c99f124a25cc23588e70222263c27c853b19a5409629d8b0691170acc58c8bd3026a40921dfc3bf00e6222c843c5930b364216091808298072b6c6898c029a1f147c60a8d0f0d49420e1538b9896eb1bf42708b749bbf22e434788d88857000c0458ddf09e210ac1fb50818a8214dc4ab868f128d41fe27d84f912aa009c4a1507d84621704228803d02a215ec3e287c70eba1e645988afb079a16c45e8507b89be03cc81c820914f241e620e8530a0ef014c2984f4d9e9a26022f9c5f309dd41d601e85750f8a1d044678f6d9eda038a839c87f141941c64db89c309f626d2415c82b012208f2837c79917e51ea63d48424a0db26943fe8a4308dd3aa6331886698231a9c5b6486b982221ac754506b92b21afc4b750079392274c30089cc9f5b338c23a8f9f933a0e1c4f64d7191d626dc585897697fb270c35f897696cf0a745b64b2b8df23eb2409cd5501c51a8633189b68a4f17ac52442998a9a164a09fc4c9027e025c24284f71da20a6440542d78cca24fa09fc13f0f0e19943b6891f127e2cac49e42998e2e04fe332813e841741ac6d040d3859a2ff45734027804e132433f82a701a6401a09fc949123e238449f8c451279009e80386f10de61b7c26485ed0cea009c06980cd17c22b2c654843d10763e7c6668565163204fc0e7826c81a71b7c70d4027a00e17b436f84c9004e22b466d85250d46063c14c8e1a804f401c33a85ed0bca32a40698027041614943518eaa8417132480386df0de617b433a8ca9019e034416b84950de22d1c05c820b000e3aac02c420b8722392434580370aca082c03a8b6685af0ddc370803b00ea082c345833a804f17b465485e501a6033c16b8dd7191e01542938027168d0b5e26485ed1952401c37886f30dbe1ae46b8853505ae1a8424242d78182025c345868705ae189c72b866111e63b0c4ec893112ce1aac4098baa85af281c4c489e3133e23f449d84bf08a20a140a882d69953132465450078992401c537867d2066179415882a719b6034c654cca9144d034e26480d320d701cc09e8e6b8dc2375a069cda101a6121400a8527074135c62f586ef14dd336e2438b8d012200545138ec709311f4613283c11ee626cc4f787af19b639ac6b889e30fa205fc83547d18f5e27bc4d983c11ee6336c7358d7113c61f445168ad920d724747dcc47508de028c28488fd1f7228326b8cd711cd727bc503865913de17ec3438a0099b741ac70f89b3097223f425889e3078239ac24f89ef0eda1bc466d8bf10fc71f8c4c4506b936612c44f18d7187823dcc4f7906b13f1336e3788f6717e2336c4ab89891ae22472835c9b30f5e1f442dd8a2d02fe24742a488fd1d33028c25c84748fc70b7c1668a0d0d1625c21accb1906b22f4a055c4f7090a120c05580b5073a0e543f18e9900b141a653e81c2a0cf064c02c47078bc631ba1d7c76d14b626ca116cad7045a027c38443ab87560ebc3834fe78df62a2227ec4fd1fcd419621789d313c213e44d84a439f92264425c88ee8d5f1abc5215063925e27244eb84f919a5331e1eb8048872f331c05b86a3000e0e5c2455061827a15822b3c5f90b9d15862b0868f0acd417e239842f09f2274a639c229061a31ca82ecb031c35416e21a84410b353ece6de885f01720a74555825704aa1694094848a9b7b11ac5338ad4910f0ab44434bf796020124079c0b90566137c6de80f287b32b7c2d3807504360f643274adf8b4e2ea432b83d987b22b7a00ec7b114961e6c3e183cf003a15ea5d1c7c317462c62115c46f136507d635c893b131223f44d9889d10a615ac0a88c0709f203d425a8a0d1c5e294c3da8a4b0dde14f43b987170f86281c5fb822b03ea3eca16bc0dd05ae15e282ccad51d6130ae16f82310da630ac1a05057850a0b7c28087b29ee726cc7b989ee9c8725bc4b586d312b11f2e0088e42856b0044006800f0f95055e0ab82b484bf0c2c139825ea0ab028c3884e5f8e9e397a829c97f132a32ac48944bb897623a425988ee9db73b6c6f7505183420702054c0a91d1537ee19b8dfb03fb003401b41eb83fa07aa827c9690616253a826c15111cd412e2fd89968ffb26943fe89d6a093258c4a4830b12f53c7602089849c573c744d64c83914e320c4524c9593d2275c47889111c56206c4be4aed92c6238c5768958881f06342d64409881e10242b944db89b63252770c6011dc13a660c585a887a31dac4008e9907a227b2823c04113f941160a78342a08740a433d5041846205fc1668ddaa07f0a0c46e455985be156281ec00d0022009281dc163023e048c242503989be0acc7585037936e19ac4a44d7d9306) (ReplayFast.packedGroup 6 0x13645184e8d8bd60a9c73ccee50cfd35ce04b80b51f360922055c0ab0d0e2832055c5a902ea403448e86790d7225c42358e7911fa35cc4c482830156210a73cc97105aa1a6c2d48175201a247433c86b90956267c144824710861dbc53e8e6f0d2641ca737c6f90dfa281c69c89889cdb19fc33e85e90e012a9e5da803585522f4c6a78aa70069397e3788f669c9b12345da4de9826a04cc1374dbf89c21c0269dc2df1a7504a605a8129090935ce4d984df057219fa43fd05910fd35b615c8a569ab318e42b589891d2632aa01dc2310bb200ea6a4c4f913a933ae8058cea99e7134c5b64ceb8fd62ed2673c6851769333e33389ca998f2654330899e997f1f143e187af10023eb46a48ce4995f2664628899c98b71fac0234bc58d72292c3e18b071e56134c80b82d70cca2f120fac98913aa281c47e828501ea07d452589570f860a9c43d87eb1e5530be305801c984f19844e54bff8cc200fe4f98995007e27925fac99916a227a25e3c66312512f1648f88e11d1a255a5c6c9990dba25ca58fc8f120c625f2532ca3511c121ee36e887a94bb24d446f892d17fe248c43d892494a719a44984a358cd223ca508c9e313123a4c503887b88a200da057c4d9101e121461080af00d502465138dbf090e02445c646778f5e2f1471f905f1cd112464d989a5134638ac6a943fb853a345c038813b1eed001e26b86770992234c088867311ae2ccc7bc8d1700d6064c2d2849106fa0fe41fd832d000d0fee65c8de106d50fe679f8160800f0c9c149832907f60fe40828699000e3b2240bc4b919c611bc28880a10136339a127c097049e316c239481586620cbc007480f9b3a37a23fdc5a90b4e064c1ce8058897702e4290848487bb12ec1ee47f78cc623aa261c4c311f226bc25c899a8fc3264429d899e80df27bc4eb853b139101b63798a6c80d701ac037806d001d1f3e15c84d70d011f2e4d7850113a11ef626284948f7323ac485898d134234044dc47b78dce1dda3c7c9c320e223ac494890b06272d6422a83128f03273c4df893511ee277450284ad0a6e054427d8b1e8ef70a6c5e946c19d2e1a1436047798532298c2a6852101a233aa394c6e90a9a1ada392cf3f010518ee84285928b8b262434789788b7f15742ad800e8b731794677458f8cce25122c3c5e310420e6c51c8d1307ce163c61345578dca19e22a3c4cf16d912ce48a82a7129d128631d863f069111b6334897e87d7133c81543e594b62c5c49f43db8cd226521d2c337001d0e7e12182cd048e40647e58f0085cf25e4486889b13910ad67e789ac84830ab452b4213853a09520fec8f313e627643c68994818711445e3403f807e2c1a047c4f917d600fe5568b508077070c5088bf2806f054425f857a806b3dfc26b888b1a9e03340e78cc7093500968258992803713e4529400f801e155a00cc0f9028a0c3c2a380c51cbe1c92008c0fb01860264657808f0ee1003e6ac8f53001b333c0fe84cf0fee003c0068011007600646b98bf500361b74362880f07d60a8c532401b801e0044006803703fa135c3db800f0022003401f88151ae62fd451987b90146133c3fb803b0032134c3de8451004a00d400d82a3054e203c6178151046200f42ec8ad70e861d04598879b0f0e1f1465583cd1036372c2bc8d4303f2084c16e8cb283fb003c726403b8076333a0ddc5eb14b9010e26e8fe6807735cc5fa803b054609b41968e6e807700340078011007639e401fc4c910f500ee01d87b7101e35cc5fa8a330f720044007800d102a00fc37786f91ada301c3fb403f801e0044006881500860a9c6b98bf514661ee401d87b7014600fc40b8b4f001e00440068815185e35cc5fa8a330f7200943de82e71e8a17741cf403f801e00440068815007e198c1f5403f9ae62fd451987b9101e00ec3db8285004a0044007800d0d1e1a443bc877b001233ca01dc2a900850096008800f001a155c01287b700760aa401b403b801a003c008849f10f639b2012c03f0f9600340078011093e155c43d88170076009425784ad0f7a12cc3fb40438022003c0fe403f8086155c01f87bd001a003c008849f10f6205c25787b709521fdc7b38ffa808700fc3de849f0022003c006887b102e12a43fb85570dca39ba01fc6390086155c24f800f0022003401d802503760ad433a83e3048240ac1cd803e856b18e42ab80430022003c0068a390ff61a1424f80430aae1a24008800f001a19e46b9803b146a205c1f58569056a1fdc25687b71f163a9215ac51f07b6120a0ddc6390aae010c008800f001a20843c7803f0d0e17ec15a40438aae127c0078011001a00946b9881507ca205c25084a70fee1edc0218f83202a1f847ed866507d5010e007800d0022009401d849f0aae20541f2881709421fdc25187bd0966006425387b7008609c415c82a905660aec40787e10f7230bc11883a50bc61e3c6ac817f034206ec3ad87cf0ed611b21d2c557001e0044006881507ca205c25387b705521f84012803b093e12843fb84a30f7a0e9433283eb0dca3222259c5e9197d0f96008849f001a003c43d4043893e003c008800d007600942da8d5900861ca42dc85c50b7e12ca021cd590b6a127c0078011001a00ec0128d73212200642db85c10b863d143de878104820f8c1f2901707361fbc40a80430f6e129c40b85871e31)) (q (ReplayFast.packedGroup 6 0x248a326c5e51d961fbc1588c5a8c07009c389458d804e044427c83c90cc216322d1c6df0d72006427c858d0a76334c5e289828b1b009c00c81f58dbe07d22b4d0090dbe33aa2afc01913f626047a689db11ea27344998f13096a13e407a8cd3149614ec3e18a010af61b7c8048bca8a5b23d44e680f512650f2647989cb13b203d449843ad92c2257447180f512410be65ec847482330fcc6e240bd875a0f2200cc6ef00de006451d80bd0d0a3b9205ec0bd0e25006603780bd0dde339c246868500322a542648b7f15a90066377806f19ce303c34280bd003217a42f581190d160be44d488f312fe259c76e893113f213243b58cdb0f0a32a462280cf1a1e276217cc68b0dde01bc6738c0f0d0a02f400c85e90bd616d408c8b7d0992336c1bf8f6105f20bea1a7c8e3097e258a17dc66112390be617c817f1b250be633089891276291c4b842298e82038205ec685017a386a0e1c8dd070e3a6205ec22908d61a2400c85eb02321bbc51d82a305f2070c1a782fb05ee2b341298f3f01d63a6c05e42fb99ce0be400c81190dde1a142f485eb181e0bea1a7c2290d0a0d3c235822905f200642f581190a5a0bdc34285e91c6108b64f2822d132914b6377801904520a8c14682f9147611ac34485e90bd61a941b3836d06561934324800f0ad2049c29684170abe139c46b80bc8abf0be411482a30dde28ec3428689003217a42f58e7f01ca157c68b8443002e0eea2b4c22900320be434285e90bd6046456682fb069f39fc5da42fb88d638c217cc6ef045228ec15182f9099e397c3428689003217ac35282fb08be0d3c1468cd706be0cac77f856886bf09a4133858d10ad0d3e1af834f02b6384c134826704470354111858d802606b217cc58d05f108a6342822888d3383c6fd4229803217a4663868904520cee4e5823d8cc22752114c46b045211a41c3868b003217ac2da81190dde180c5da8e1b053a2a5459988d7093e133c0ba823d02da28cc65c80d106761f4c2d184f90faa0894477890f0f3a11145f9460384521bbc5898bb48a5f138c55d4523975e2622234c1191df508a623580190bd217ac08c86ef1c362ed460790031b021bbc70d8bb5181e00642f58229045b24c44898d0111e508a608c80190bd217ac23586ef1c362ed460786612005070e02b80530a5a1bda037c6851c350066377867900de132400c8d1f1822070a00cc6850dde19e403784c90cf62d9c377867900de1324342867b189a00620e1c68520350066377867900de137c26c84dd0992127c08c868b0d0a2d8400c866312be26dc475892912ee14bc48540198d0e1a2c3428db9133e214c44e88d91276278c4e28a0112e223f44c4891d0ba6006401e8151113605fc3b787710c0629f43cd8745038630e4114822d143101be37786790cf61a1403784d705522db2037c6ef0cf61a1476f806e8727251c1adc669139501be37786790fc6133c56f849f0cf61a2c344868502320e4c364806f054611a41ad406f80de21ac29189c7131e2434495824b11d921ae4938975134a24244ae88e90a5f226c5488c448a47148c487899111de34044964523857a0974291852f0a7613e42e9838708de1f4c525817f0f862c2c46f43938cf2127c33d827114f6347c4358a510cca0e4a528c93b12e226241668a508fc72b7c377867b04e21a1408c8b1f19e624ec4e288fd13663dcc8018cc114f61f8a679c6ef0d0a33cc58f8adf0232198c3dcc7b912512c7e377867b0d0a3b7a56fc6ef0cf219ec34284d316ce1bbc682867909a619ec13886890d0a04646958b1f1b7224ec4f789e311fa247456f89b29a5719e42698cf39a3e2db258fc271163d31361518b6c981303d44754baf8cc625da58fc6a716c22f1c3538f65175e198c0bf89b5136e006c4754adf82fe006a364c119099e1a14750452f93162f34364852e872724fc4a4893d0d920e4a528c93b13c626cc7b98fd914a23ee21b4c33106d118de66988f280df275c03789a712fa1b2458f45ab9ad624ea291c90511fe240c46e890906221b2462644698cca400a1adc91f129624044a48c091282092c4a141d18562095208cc5dd0dde19e429186370bba16a40ff85a70dde1a1408c867b03a206541ec801705460d6c352847b19e611a2291c6370bba16a40ff85a70dde136429186a5023219ec0e8835b032a408c00b85aa8c6f177437786510c6e18bc33c8adf16562ed231bc6ef0bba2ea432886870c6d0f6656f83d90b512c2e49689231a562c2a091cdb100aa048c6c8488d80e222325b8c5df16e12a161348a8502660fe2325c32d04ce3ddc23286b70c5a359c0d6815b02da0dac6e88b330c9614742cc4f77959e0a342c48e9c9ea708d4197836a9b2b2454300891085f3148c17c8d949dff1a941a68efe851b08d414645f38f861d442f9489f9252227c2a0868f12753d1626785569e5719fc33d84cf0e012af626b8b1305662c640668359157a222a78cd04d12e52bd636f8b128deb179457a43d987b207fc11d411991962c8437785dd0cf23fc408c8adf07b208ea2a8c3dd0ef6129208cc6f50a46046481140ad815a01aa232c55108c932ae2ec8caa9e0317747d74ec98de62e92389c9a90cc21a144d945538d7617641478231059e0c443898ab888cb154c007416f8a56107c2328075086a05ba152d06f0f89032e15280ca9d4b) (ReplayFast.packedGroup 6 0x234c1348a69092e127419984311a2e064474582531b3213545c08ff70ce63e5a26ac19104a60b2c7458097093e1a3c2748685060a423c2cc86b9008227444d78a09093734c467240a98ef603346a7832d066e0cd41998e03152e061c24d84d5035a02a403544d5831a1a1412983051825126e1da84d50935384e27c8f8e9c1f27544ab89b3131214041398a149bff274c4f08537138537ee333899497db2fb447e4dc58d2a02aa679c8d711ed2fb647388ef19e62fb26dcc3af1009366e2f184aa94873f2452189a49b233dbc4d84d8f93c2261c0a888fa9ad71b9c51d4d49900a1d7457d47819c721e044c14d3f8a4202ba472c30b1a89214642888e5120a09fc49f4d33940a27744b588f713063adc6a289ce9a5706340b94d0f9362268c4ae88e912ea35144d24cf391de14ec4764cc79cde23f262dc40b135104161b6810506cd311684589e2983714245f4434f869e256a055c0ab12752da6246856b0a6e316c60d41058432041246bc9f311ae135c76c48d791ae27cc33481b712a21b7c5db48d793e6235c3348d3f12a1235e4f98ed913e63df40db82a9103206dc62289830b6a2da408889cf135a281428080911332277471c84b1017e420c4f48bf5070e1ebc3e9880502ea339459a82cb15e624d205fc0cd0552012446b888b017d316e34789ce96d339d46638bb90552137c0488b69137e03345ef8a1318b620ec21e83b9036e2cfc3578ccd00922c62663c09113e63b64660c0cd1951316e2c28bde988b0ae459f472181f21c82608c68f0dca273c27d89dc943713c4277810906e6286a575c4df0cf92a965528246942b2bac59a4091812206de3858a068123010450189f30cce19a44df895109a60244608893515562a542f186df17dd02460208a0313e6199c4df84d30cd225440db86e50a9a3d147b38a95012106de4f98667137e0104501866912a2134c80b89170d1e273c4ee8a1514722a5451d89e9126a260c62281b6989b0dfc6184c4589f6209a50ac04114061b7c5028c450bc627a43468f6a904f0b7c5ac8a15104d31164ee868f139e010450186df140a13ec37389830d7227cc33389bf0cd225442699017122e2aac33f893504e20aa416f8b590e22201440580970eda1c5c243882707363252608c041140626b460886df0dce1b945028ed31306277416f8b59180e201447b876d0082280c4f986691fca254448b8b03104e27a2608c0411406134c33c85e30d0a2fbe34685ce96cf009c5b347078e0e281a5ecc0b719a92f1626e8e6c973b3d744f84b878992149a5bec68f0d7238d43f984d9056e39243404b67899229bc33f82b70e012d36477827712912c7e0cc80571c4d1b2636488e1123e0a1449f4945929242044a24b0b87fa16442734b098cc6257a56fc5fb1d452b363478b6c957726b436289a4955b2d1c5da4a999fca365a53dc6dd132e32ac48a4a6582fe12c45a64a5d9c3e19940f84a538bba2d92523c5a902ea291a047c53b011d29462178d32948f278c4d989d5003623f251ac90f1a02275a435c22d1351215e4e7899911ee24d44b584b9001118ee2e08435a0b610d431d47e38b8204d46d847138f0a312a387ca770a061c3c39f46f781462cd440287af0eda11cc23b8d3b09720dfc0ba85ad195d08f632687671d22168c2ff823d1d1220143b68d8f0ddf0b7c52d464d8c06239481f88de8c07180c14482851209180e491828f11fd17fe0ed88f28b8336c40918082847b140411e840a8b4725d44728973097214b22c6c3b9086201cc84345798cf22fbc33e455f940a261c47d89e110f62672285c50b13b514b64ba88e5124637fc4bc450b8a5a26aa17ccd49136508be23981f58e2a1d820edc66111f904b62f28ecb03b607d4343812c83eb005c00a87eb09a60ecc1538495093204f45c3412d804e1c4c2f28ecb004e0fac5218ec902223f84096822f05f207d4476858d2026299217cc92b09f234da117c12d004e17941f58ecb1fc2290c477892d03eb028c17c412d8bca0fac7658ec91fc21ed43b9812d11de25ec496828517862c24496412d94961f0c3da87330f622cc42f28ecb004e0fac5218ec9003204447f0855f047e07d44e7883510fa22e44bc88ed131e24ac36e861b19ee054422885c110f62f442bc85ff173a142c216812d045d07d652587c30bca3b2c7f080270032044476483eb09f229742d188e511ee239c53286dd160e404c29d81f48b473b2400c85e51d963f8452587c307d613e452e80270222168c8098f411cea21ec36e8685211108fe4bf88f3139627cc4d489d9132a0f2427c86f683b701bc11f81db004e00640888ec90bca3b2c1f5848d20260a9c84181a70d721b7c3f5849f00d620dc34383090c06198456a89d511fa267c27c8a110f8a1ebc07a84731276187604b8e8a8c0725fc4ca88f3139627cc4d489f113f211440a8853b09f218742bd8a990d5508fe2f283eb13b208fc80986df1f4908fe2f283eb0aa9076e76485e507d6076c301855483b73b2c00c82a70fd6011c0ed823f04322ecc6cd806a8c07009c00c81111d921794765864d0c0615a43778951127e251c470891f128241fc07a86f7955a21ea377c5e51d963b2432686c90d16180c013801902220fac2368a53146a054405186ef139e258436e80d28ddf054407a87b50cd21c5c73a8f9315ce259a364cf391f56))) (q (q (ReplayFast.packedGroup 6 0x3bb2005c4c1018625ac005811396063f1c70d400b812a04444b0895d003225bc28084c10186044c471834f12c612d42038c2d12b2114c669800b1241101e26080c30bc62dac2698b6515890d3e061822f8df23412061c4c112ce0e244ac80c31436114c4b889630d0a390c2ee8f451d7d030e04a811112c225740618501080e25ba061c96512d63bb41c4895912b6025408884c112ce08bc4b1866712be0d3c06180bf89ae02fa1a7c95d0962238c43d83ff0f8a240c3d783ad0c3a11ca117ceed012a04444b0895d069e0a7437a822f059633944b786850de225c433e8663099e257a117ceed069e0a744b2896b071225644ad809512ba13045798255193205d40c680971206345c11788e31fb60334219422f897208bc69c46f59dda0a744b2896b071225644ad8095098220143ae8ec512e21b947ed86f511c62ccc48181751a710d3e776838912b202544ae89671242101c4b78b35100a1db437788e3069e3d9a4b2ceed0712256404a811112c2257426080190bba25bc280896512c61be45958fbf1f5e257c47189211a222a8459a496589821774776896712ca2ae47d7496592b602544ae84b10ad604444b0801912de13042ee8eed071225644b3892114a2028c471866705522afc4af43898982259c1c4896b185a3baa467c2b914510e264b3866112e21a344b489670bfa0e244b7409592ce3bb404a8ebf099235ac68d434f8dca346a0afc1e7040a05cc10b815e812b13041a784d90a8a3b144b886850d1a02522a2c5dd14610d3e4ac8eed098215141a785dd12ca2aaa1a7ceed053a259c1a78ebf09923ac21a7c96b12c62c24203896f152e01244ad890312ce258427d866712be41ec471834f07fd151654b895916120124776890312420a0c467896b04623824738868f12c215144ac896308a63af4520880b0e2e2bb41a48b7182862c62467c967119e13042ee896716ca346a5b1c0cf19512c266cd84c0958b21bc4b8468389be1a0a55cc6e31a352a5e4b38eeb098225948414a2b8dc6347a4b2c4c91c11233e2648ebe88a71b5436e84528ebf0dfc66d4759854e425209fc4c9183e149c52c85eb0d922cac09f44c192ce130468d474b893e139426988e312be0544562459789ca35b2260c4c11af21516342896e8a0f1b946cb44c1803225bc4b286010d1a25a2229c8cf12dd10ce58489708857137c33f40c38856258c4ac843312c20aec4b586dd08a639c436f8fe519ba2bac5c0895b12be2574061896488a725bc4b38d790bca3b2c75f442b92ce10ac68d443392ce1a3c68d442b857628aa203c96707131a1468d40bb817601cc21985968707177c32741099a9e07140d48c86801711ac08889610ad600644b783c112c613ec31c8823115e04244b3800b0f56292c3d7874d0f86201408784ef0ae61a7c203842303f231fa084c5e90d722d3c7d78b6a801700642f4800b00c725944b7896309f634da005c01912de258c27d846f19c611ac41188af0016141c1c189590212180417186150e3e1d2418180630ea21f0c2608fc71a35018e27884ef085603f403183f6821325742808639100a1ffc40487af0e9a1f24671846f070e0e244ad811309e213bc04581090a8a258c709857301fa108c22987590e9515166d78ebe822717a408989631b5e13844af8b650a8a25c2089c53b0a6e25c44af86e3169d002e4ae811112c2140437d800b100a1ebc237838712b617a46ec877716d5002e19e85010486208c457869f0c02184c4b4800b0226042c23987ab0e9a13c434689710a8a14ec4af8cdf12c50bd611c86eb065a29a454b875f02660bd254bc32d053e0d922a1c5431a4d286e19e906b194a1b1c467c01912d520de05d84310a961252409c81308e5026e01e84bf100a20243d787410eba1f24671846f028e025c04d838104ae2f74697481993c2114450247f997922762387c01f1435154636e8fea89ab1b246bb446981421c3a003ccdf000d0e7e19e839e88273b6c4b341879e62061a1ffc6dd0ff10b166d282c487c71af461b43b5850630aa069c27301a5040e1428d3a81631b74655406b816201aa067c0cf00d5005600a81028027004c08140d5802603520c3c91311e626544f98ab912fd02a605488d30d1e0ed42a6855d0ab6061c1fc8a9708d2085c7668269106e01140ba848f092601ac34286ad0d222a541b5855107fe0e3c1f183e106fa177c20943ff9d2e233a1dac19b01521a3c1da8469166605d426a826901a2359c34886b70d0a1ae41ff84c310321bac37486e3119f4194020898513ea24644b688f9133628244ef8a7f02a20a3c2e4803d119e201240cc0a9098601045b144c3898620645214b638d1a1a140548b6310ee02a43428b631a621a345b84d318d1e1f2c40c842e96e33cc435c8b711406245c4cc88190dce00f44ee8ecf130620140a88cd9851e233a5b8cb711c6e20646f34b719e621ae471b86e71d9e2014404875d0f92381443d8907051e33625b1c6b90d1e28244fb88fb140a246c4ce88190dce41944f089870ff30a3c83e43ff876a135441b868d0d0a02a4469806b0d1e2b6c1d9838f06fa0ffc5b88e5c89ab0cdc54b4469832206a4694846904d10ed605488d300ea13541da87f91a622d8a26ac0750152234c26a8d291a6306440d64c1391d223b467288fa89d32434280890889ab02a4023807500e6) (ReplayFast.packedGroup 6 0xf414084b90d36039408890070d3a2a7c23f80a3098234040048ce310263c344f388c10f561ed42b7814d0c0e1d3439984f10e3e037c3a4808c8c3b1a6c35c861d1e1a1af44338a6d05a3360c16886ed8d22002a30ec84f098228dc6c144c1852a18044f882810d36213c1218669039a0a8c67f820d0b2234046ca447f8c2618144f344578a96153c007444f82563c321c4c1530712379221dc6eb1e510bd6196877b05e90b4634d8e1102571a6c09582810222115c803412b909e0b4477886fb087604ac810443b81ae1a6c22780e5109e10ec2f48d950b6a0b447788243075a054c2648cdb1c9e0dfc0e68b53106629146a54457909e10ec2f4820d0d36113c0728d9505aa12c457f80090522408221dc84f05a23bc437d869b089e039422b902108fe1a3c80383ad0876054c1068a6f097e0024140447f889e0b4477884572042213c37d869b01ca0b5443386bd0cc6054c53782810a12415222bc84f0df61a6c3e781531d520f4615c8cee85a3113c34d8e47200e365416a80e50daa13ec552817f148220143b682d1067a1a6c0728243109e0b0481782911ec20e7c37183ad14de054a168c44f1b2a0b54160869b01ca1b54723900709f62a940bf89e70c0a23044428a41100a1db419e824307a21f0c3c28021109e17a41068291204205445d58037097e31cc1688cb117b5114e7148866889f213c34d82c10bd6114c43386bd0cc6054c22b8ef1089e401c088847d8992374c09f44578d36114c433866302a61af442785eb04721bec1fe865714de127c222828102221424803853b18a9114e427845314b23bc2229c69b0d1e401c427844f02a619ac51581cc889f114c22782852041113e42785eb0d360b04227820d08a6408425f8009050229bc2648b650cfe1ae443382a7027d114e60f884e889f13ec16a82c109a610ec77886d50e22113c14080a3118e4082227c84f0d36373c6ea813f10cd10ee4278fd5008640841408433896a00221d6ccad0713180478742958d36279414a834d8cd2073214ac34d05290da666f8f5e869b1a6c62f8b5303990ba628e8b46852b0a0434d8111200e1404148902113ca15ac42782a319fe0834781866713722b4c66f83fd1b0603946ca80a3001200f4239800b0f6a2a743998c3c852719ac0a9429193ca035c34d86690cc220bc433884f0dc6279433e84d71ebd098e1518a9c83d707ac4f38615108907ae3038601173506263a9834d0fe10396708802983d6062401482710b9e1bec5f886550df6393c7b38bb906ae024c148829301ca098c34c832d19710a4e0498a690d310a467c08f2283d707ac01481890b9e36546c1828b19a21bec1388aeb05023f541068bf115a204448038501052626e42518290852718040bf83871f4226f2148c2910f6228745728de4852311bc1c38de483d7062401482710b9e27b448d81eb12723a7c1458cd11faa1bec024899d15d6174c4d88f9f145a1f5438a8bf1136209c44e184a308de11d404b802b20ca198c3478a0c83d7062401485cf03d6384210ac3290656003a0f5c6fb03d627da0c4c02904e2173c0c4891b130e0a4413d828319a2073449c8fe313ee01240f586f9111638b20f5cb131c59062601482710b9e36540c4897d052209ec1418cd1039a360c7f189e5009207ac5898de283d727942e786f91116378a0c4cd95005209c42e7860113020a4413d828319a207346c18fe3009206220cbc0b709be2ee407986f919a9062630089f10b9e019c37186f910ce222c751406796263d72014c1971b2a40841478ef103d607340cb90211b2a0a246c1829519a209c42e78e4f005232e40338d41042a2ccc30084c91739019e02b82f300ce062210ac1971b2a408414a8cd10b9e0a240f581cd04e227946c180291972393c6a08b330992378a014c3290656003c193832d0df600a4727419783d6073413885cf123623ec144828f052a24e44c38cd10df62a5410a832d05260cac19380298312065c57980291ba22ccc1a6845708fa11fc21d841e832f065c6a08a3301aa1324088869883131bec02b82f3046e3744578818907f2345c62f882a842b23ec48d828f130e173c14a8cd10df60a2449c8271042a0bcc451421583d6073448d88fb052a33441448939150232e42e7828f130e1bec54a827113ee350469484c91c5907ae0f5891b04fe23ea0f5cd9504fe408209cc4650d6d024e1748215052e0c9c54e826701260b2410e817103d62aca049c0930272004a049c093027200521a7c6ed15c50b8e0ad836885c3028c52840c389c640aa04ac5a90ff6064c0c68d3e80c7106441b400b898202544ae811112c2030c2f1800b0a0213e44b78c3f12c5002e26080c30bc60254088896112ba167c4b3834f11c610cc4b184b50cc225c400587c50f5e0eb417084d316d6018c36f8fae85c302541a7843312c6044400587c50f5e0eb44b384c10186178c5558eea8017259c04a811112c2002c1c4843312c625741a788e3096a25640a884530cc225c426080c30bc6208c434874b0aea15ec33f86790a7a09c436f896f0c3a1ed43d78717100a3b441718ce515560b84227893c8c3b025408889610866258c1c4895908a60d3c471815112ba12d42ba853712be15ec22284c10186178c1d6846f06fe300a219c4c10186178c4b384e10aae346a203cadb17690d3e06184c11606)) (q (ReplayFast.packedGroup 6 0x26a13fcf8511be09fc48f420d91fe2434484800911b907ae4c789251316002447341d5939a26ac47a8933122a0a24004409b8d1a07544f8809b0bfa07aa04dc09b0cce37f20f5c1eb03aa27ca0f5c1d50dca127c26784d909c6138404d800b0d1e272c0f58931003227dc34684370bba3fca0f5c8f3135200644fb8243001207ac144897f12262e9458541eb93ee26a482b88f283ab199c04d41cd91da028c4d1409b8d1a133c26c84e109c6127c372868f131a26d44d088eb039a026c0ea89bf0bba19ec1388691001600247f9892883ab133c34682ed039b133c0dfc6851385048e372867d0aae17bc6cb81231b620adc041419f899e326a0b1c70b0d4e355c3048aa881ab1bec151888d065a29c4133835f035a1adc06a864919f1003634d84530d36010466880e5041a00348108fc7109d0036072820d109e1a6c0208cd10bd2003471488671b9e0a0425a84a71e1a3d140a9400d81ca0834427869b0082334421b800d0502373c7ad412b8d360104668884f01ca083426e8a88801b1a6c22980d701ca0834427869b008233442f4800d1de21b8c09586d51e1a11842708f450cae1a040ea83be82571a6c0208cd108d604448038501001a3bc469a869b0082334442786e301ca08342f48d831f5e2d3c14981cc823f153c6b240e58d36026c7084087810e1a7a04dc4370d360d341d681530782026c08f80e517be329c50940e5801a026c1d681530782047c21b884f0d3640840728f0d0df2058c1d3812b0a9a3d6a0b1c05508be107445f412b9bae0ddc2c640e58136067c6c1869b1c8e401c0068ef10daa13ec0a884bf02562d6400588090f9215d429d81be81371a6c7239007075a054c1e0800d1de210dc54f884f093e132426b84cf05024084786842f0daa05441708d83053a32fc2ba8f370a7614e44338ff71b2a0394568869101361b2a08fc3ad02a60f04006884f03d6307c5ef82a9019a012407880ef026e047c0b186f90cf907ae0cf8d830d36391c80383ad02a60f040068ef12042336c14282810146140425c8ce3196e1ebc00588051ac206fe3488866833f1a6c7239007075a054c1e0800d1de2213c14e8a950a4e1ae437186f91b2a03940248ad110ce3c34445853b09f640840a884bf20e9019e26482a9053a336a015c4c90cfe2aac1548cda801b10dc34d804119a2003401584c91ebd00ae34d804119a2213c37d843714760d32014c4c916790036033884f0d36010466886fb001a10dc23f82810222401c2808029055a00ac78682ab041a12c414a8291204228dc5ab85b51b2a039401e82d10e7e1d6c3cb87c3028e367c27e81eb033e19a40df81cd06d305d459942d18d3601046688029109e1bec5ab82ab041a0a54148902113ce181c460888500563c3414084b10222401c2808437153e292c67188170cd2025c0b28e5103990aae34d804119a200a442786fb0bd229b214ac601119218540158f0d0d360104668802905020444803850100ce213c37d800d086e2a7c23f84b10cce0e1c5a88c0b0f561ec452587af0e9a1e6c3e18c7516ae13bc2b983031b2a111c67a83f680571a6c0208cd100520da421b402985021a6c0208cd10222401c280800d086e213c6c18e2910ce0aac78682950056180481080a30d223ccc3348711039a28ac01442ab8d3601046688e2905a2219a015c69b0082334414a8601050204448038501109e1bec7ea802b0419019e34d806708a507d659e8cda80cf1a6c0208cd10d1e401c348800b00ce07d478685370256054c6c184c9151d07d634d804107123342033c84f0d36010466885350d22002c03390210d1e401c0068437050214040fa8f0d052a119c300820d0b7612e41c387d308de05d43d7880519ca0b2c7998af319be19520fac69b0d1e401c1408501109e010466886fb0d22002c0339021001a10dc54f847f0a7214f429b812b096a054c6c18b4f055a3fdc1068cbf1b2a03945688f37007a026c5208c79059607ac1298255033e05d404b81bf03ea3eb2033c69b0d1e401c0208cd1109e1bec21b85cd1faa0a44140820d0c021404033802b089e360a0c4c45b087502361558239065a2b741a7813904ce056c6f5400d8d36384434d800d031202321c4c69b0313317c0e68ee105290236006884f011a393c2648388811b3c34006869b0d7a219c0e6808d1b062a3c2648292811b1a6c35e886702561a44776400d8d3a1ae44278281001a3f54148820d0c020e1c4f885bb00563c3425880670cce34840a985eb0f9d00ae4f885bb070e3f5415c8549009200ac04b84770f6228740338d4a801b0a0442790210c3a17a42f5820d1b2a12e40468d83001a0a5466f8601070e054c4f88cc30f2e2152006d021011a360c427861d0bd636542f4820d05021a7434d8f0d0d7a219c0c4800d0f6906260468d830502213c30e85e9041a12e42f5869b0222401c34e8a9f08e62d4404b89e7110a2304791860702ca205a006c7330d7217a454784e7007a12e42f580e50b6a1eac3d8874d0f36003429a856d0ade0f3407083a901821272006c5e9151e139c088852b055a16d480384ef07d20e8c196832f06621acc0e6800d031219a455189e4874717a454784e7055a0e8c1fc8f5306d60034324855b0d6d0e8e156855d0d6e191c324836506d61d4c099841f07461272046c84f0c3a17a410685eb1b2a) (ReplayFast.packedGroup 6 0x1f8441488b3133e262c473846f0f56292c3d7880d0e9a1f0c402810f09e213bc2b985430d3e183c211863d03f21c7c355874906060c841fb800301f90a961a688e91c5626b448484910bb20a921a6c46f0f62292c3cd87c317da0d3448e8c47140d0d3629d8beb036d0cc600385a6865f28444cf42fd8a7613bc6a98beb08120dcc211838b05d328941fb42e1899e3e9a16dc4cf09920d5c21742d18596084a155c2f7020a094a148c1e50db106d60db868f036733cc0058983036e026c4ee8c07135a054416f82430d36233442488d704e207944e787811a66290427d8d45054e2014404880b10861c4418689171e2213243cc87c90e2e05d40bd8097013e206c6368487036606d44cc837f097e00dc1e58bdb089a32ca12cc2df0e2209644e7868f036d096627d89dd013606da0acc4c90d3609640ac8c211d6a121212cc259073632a212cc4c9092e120c41d821b0afa14c402b872c843713242f18cda82b30564243883b1a8e3ad20acc395019e211c364839b09ee1a6c0ac87011cce086c3488d32843717f447a89db132e24cc43d8b1b16b105661ca809b02b1086612b819315060952102c5370a8217120f2c69b0fe6026c32e4001814e00040f241fb853a3ac20dfc175186106be29282fd0a4a064c12c81a98a4a064c24085ac834f273c67980f5126906662fe86390332198472d41998c7226ac36982df067a2734672804113fa20143d78243109e026c0c2850a831729ec31086230c1e184442241858cd2199c4a789bd160602fa091c18b0602048a0acc0cf1c3501de03184cf00ee05640c285810a3a14845138dd7193e3234243418580ee018c4568cc9030a0ddc1d0805516823ad4654418580c601dc6648097115a31c40ac86f10dfa1ae4267809b1b1612640d3854b0a9e0154029800f1b420e8400b8199035219fc15387551f32387c3b38d7d035e244442789e904621a540c2800a835f182438541a9808e19d42f781a903ae07ec10d8566830b35f41668311050a0924548834082b3018c26781851b1612642a781af02b2368417441af899e3a1c53741a79a8e2d04753418f80c6133c4568cc91b32167416d8836830b133c33e8a6f031e3a140c2418f899e32420c2c4cf0cfa29bc031809b030a3454647805505b6106445f835d0d4a29720c2c4cf00ee018c66d4077899e01dc537867d056217ba0acc4cf1b1612642a7812b9b423d541d0848680ef133c25d8063008e01dc6c584990a96153c2c08585001e33246d0829d155617bc0d48d6f0432075c0c7818500b20e4406740778de2133c04d807715562972091c15f0d3101de2678063008e19d40918585090e120c6ce8077023e17bc7558f430352069c72940778a2a14741bd84cf1b3a1bc404d86750ae2011c6d1807300e217bc1dc818f002e06bc0eb85cf0c6a01dc2fc412380c6323c1bb851d083204242a583b88213133c25d8571144e36dc66b406380c6133c08483790092026c55e8e1a8213026c03182b31efe17bc70d8ac7021103a622a882480c704ac267812302b21bc472f867d19ba09c403180e90d16361c00582d7059a1994480894b12862bfc4a040e9899e1bc433e827119ba04ac04d89ef133e24ec48e89b3013626243458f590015018e37884cf182a147c074859d00c622b20acc1230136133c6e081f1023e07142a5803882571bf45f8412382463efc09d4123899e0de402481230cea04ac066813b8136386a095c58b092d048e04d80e79ece386a04dc6e50136048c2a285570cfa178c095813b14c2039c0ac413b8dca04ac7b3865482571b9404d81230a8a155c2f1813b02b204ac6b5868d0d0a39920acc54d092a3f0c6d8413b82561a3404d81231ad61a142ab85e30dca19f42a2835102b604ec35b8e65092a125c21f82aa8277026c091812b1ad61a3434285450a9a3992095c68d0246026c2ab85e30dca1514095854d0d2204ec17086330c7504ee2a681230136155c2f186e50a8a047c6c585c10862421a095c09b0246151409589f113e61a142fe8b368257048c04d85450cce26f44df85fd037d048e09d82910256026c37286910d1a1a143588557024618bc31685eb0c8e192400785930b3605640ad8579060237a40d6817102da08146ce800d1e79048e372809b0cfa155c09586b10d1a0a4428385ef0c660adc21a812285271a34006413b8dca026c7b8809b0a9a0b446c48f450dca026c095813b0526003c318902685a31b9404d812b1e8a04ec2a68d8b087e048c149c68d0c6504ee2a6862f0c5a191c007859b0266125a095c09b0dca1a4409585711fb62a5409d82930a9a1adc6c582e106723d5c24b42ab9eaa0ee2149c6e501363dc4095413b82561b9404d8557152a3f6c2b886550dca026c2a686b71b16125c1ea813b210d04ae095868513ee1a3421b412b85221b9404d867d0aae04ac15582b70bde0a4c394865485570a44372809b0aae04ac34882d10bd62a6415582e18d6e39543f142d18522026c2ab812b0bde0064346834c85231a1434682908557153432a4291813639ec2ab412b8dca0a4404d868d0d0a155c33e8a3b1ece0a9c15583350d6e153473d82a70ba2199c435812b13ed0aae2328139066e003c843845b08b217ba14ac15b001d0a4e1978331001e119404d845b06a62cfa148c68d0d0a00344f642818a021b4c53f409b8d22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c33489570186262455381db85e2076a061c5e5000e0902008ca070102396c12c8a0d13aa1bc415a8989002216d4511868b0bca178c06189f91c36267c72f821f123a23f401e828f097208c4005893b059a028c3338e8f138a1dbc3b884cf16621c543a2864508e6038c22284f702861672061c9890de21a2c2f285e3001627e470d899f1cbe030c10fca95099e3bd2061c91d11fa00f414784b911b2214c44e893b059a028c747876f0ed21dc453e87190e2a1d1469c847308ea038c0bb817b09fe0e0419f821e80232754511868b00160ad461f83eb138a267c4c486f1140e19ec061827116da23f446c8853113a3ebc809893b123a0b343d980111ed208c42ec8e8f0a0613fc1c0876f184641a215ace4d138a27e40cf885a84b31a3c3448a0c80d30a3c01e85d902a212fc22887450f3a1f240718bf310f6025c034418b855210aa0c2c6891ce504c63e485fd1302265c4ed887b11e90206098862704b2020434282fc82b328840a2c4d70ca902061a681310c4e0964195835101020f440988351010205641a881310c360ad4195862704b202040c2868f03320514686418588560aa477141598316182426b8379030905167bf818a810304c430d88f50c4e0964347809b06460d4c0408357056a21ec4cb8f4d139a1b44195800b16b60514686831302b239dc25a880b0af615d438b86410a6e35d440d89bd09661fac48a431389ba2aac77141458262186c47a835716b6002c31382590d1e026c191835301020ad443d8997139a188c31086d1050a0c4c0a28d45122a05646ea904e86af189c09882590d1e026c04086d106460cac34886e706761edc7998d0d129e09dc38880a302b219ac53789bc86a704c4313825901360204368868f06460cac3e1880106a61a4419d800b164634321a9c1310c4e096404d80810d1e186c3e188010c1206143e6871711ea1b4419582b504fa343431f835116b6206c52f891486a304c4313869104b10d366d4813086271b441894323810221cc27d861b139509f659a85fd10e506ce1658c988263189c1958cf3140e1a3c04d89dd0d0a28140988935064609f43db8983180e26b453a8691036509f61958627140e04c41918685140a24d4347809b19e6235c4a88277069a1a4413e434d8136277434789cf19e61a44373800b14de10cc4d643238d0a1a3c04d88d7137e1e043db83228263189c503868f139e026c4ee832b13f61a1450284fb19e60cec148898302a239d4555849f026226fc29b85f30ae904c61958e751556127c14e8cf30c4e281c04d89dd0676260c0a88685140a0a4434789cf09f629d426989ad13321a44767880510121ebc3e4846f08e604c42bd83c3078a025c12b8e8b02ea336448b433b855a33ba13ec951130609f46994145850a296c3b587850c7e183c30884a1197a0514422432b8c4e026215ac9831302186c4bf4159856a26a2098c4f917e902660ac86850131031606281308317186c7ae418593ca279c30d89e882b30964503414f950a0aac19583f882930e1c25c846e81fb13642b840f38566137c0798bd881330cc431382fd013205642e785e504b21a3c04d80fd010238e46d480490c3624544c0887305e223d40a48933067606120a4c91504622d6416f8283100e202c59887170692053c0a4818a8677137c1598bf717b10bc625f83fe84b30bc44fc40fd8b9e0cc404c82fd1b5217940ac861b05e2026c348808110e6002c07e89ab0962199c4de8cb503aa2a3c0038ef881fb0bc404d80810da21a44005861b02b2173447a84bf0cce26f42648a8f1a1a336c591837f100a1e6407e4159932a186c4cb409985fa27ec43186271cea281c04d88d70c32179404c8d6b05460cb437386b704d204f4247856100ea0d7a04cccf3066226642f28917007a0bf43138a071cea1a44005809b13ba12fc34789cf09f627cc46b85b51c72260c0a8828f0cce26fc0d9809902b2345c06080e11b9a1cfa0acc8d3031a04042648097152a038c35685ad0e8612541bf879b151502663138a070136277434789cf09f633cc4cc84bf13e6260c0a88667137e0a3c01e800b13f618a446b88cd1092224468688571d5a05645bc825917b620140b284c919b6026429e879907563fa20d9c1b3053a24d20acc627140e1a3c67989f31306199c4df828f11ae215c0ac8b788663178c2e74321813635ac151832d0dce134c35b835f04d201d483042fd93ee281430d89fe85c3024c34c42d1a056178c4f286871c4107e616a8b1681fb24545e58997188223d2001c33b09ae17fc0db849f0992134c26b84cf05b60b8400182a506fe114407e8f7303f21f14402857b14221a7c0a182a3059616b42d38673020907e648e84c91366127c3d7875d01ea338c49d8097053a095c0ba8d3906622622011cbeb0f8a1f0c3d7879910021d4434f85fd03f2008a07ec4510a76354c3e287c30f5e1e6440087510d3e17f430481f90c1e008e165802309e213bc085837301fa22d463b40fd88a203d467180970426229c47f8051007a17643d183cd08520fda001c69b0a5626643f0899f1316239c00180fd0f8a1f0c3d7880101ea338c34f8925021f025c1684003933217f400140fd8aea05444b98573088a0dfc07e87af01ea338c492809704260b2c3a98ce50ffe1d3479d84ee81fb1eec2fe860905f9000e15288711332) (ReplayFast.packedGroup 6 0x31e04a891d051e278c0a889b3133e00f425f85dd029a1cfc09180e30182028c49d829d1f8a345a044c8fd1312267c50380110d0e278c25f8c4507fe27e2032c28f02a200f425f873f0eb61e143cb87c314ee048c071814707962fcc2ba8089018e10b422687390e7a1c24032817d042234b20a6c019141a26cc5258801180e24ec08889d5021f33940878ce2805724744cf88fd007a02544f184bf11b2214c44e84c910be00ac24c8dd7018214d40a6898902a20a3c091873f0e861d043b5879b0f8a057c00c8a0d1e0a14342ba89f909ee41cc28788ad168e0dfc04b8cf51c661774555893b05be09146d98c2282bf278c5038e93155d05366eb84c9093203442358a3b0546393c37986b914ea283404a89e3133e281c22885b5002214d425f848d123a17bc43f86950ae6002c3e28c550f3224ec5f981fb06fe15942b185ad00ea10e2015c85f099211ac48e899f11fa00f404a89e3097e12341d4802b06fe27e465485c901820f2c3cb879f10021ccc091898914760a8c72786f30d7229d40088a0d0bde1a5443f839d0b4a002c6e8813d964624ea091c151051e0382015c4c9090e025c45684f710be24744cf88fd007a02544f184bf0056019c66d867d0d72048c4f785ef00320404506898902a20a3c071873f1002180453f8a0102571a5400541238992019c33e86b9133e24744fc85c9005622b427b883b090e0ea401e809513c612fc46c8853113a17740d480ed140e07ec506805908a2275420183cd0b5a1e6c0c687c707f6345c5f5857b0c22124c29e8539029a1c2472582071431040626481f481cf13246eb8499027a04aa04ac095140e1be407384d913f2040454a885a82032ed448e893b012a281c0738ea50bba27bc0bf8019141a27e426c86f903b619f4138810119b60dfc61887d70ee620cc00581098d2a0032080c095140e1be47b3885e81cf040404a8a07016a1be40ed854501ce400a080c095140e1be405a8a9510bd02d62678bb4815705d43e94095812a133c5c240958c72004434a81010c720044343809502461bf435c81db13f2044411e80631de9025631c801105fa27bc3438a0d02461bf44c4810112760b7c48e8283012a08c435c80b502ea05b434a885f0156376c33a8b38816b18e40088695012a048c37e82fd13de18e400885a90d0e217c0808301001619d4506898912760b7c48e82830d72076c4cf85d902be203c6ce8485016a35cc47e876f0ed600f453e878515f632ec5df4101812a048c37e89890d7218e400882fd13de1a1c0ed899f123a17640c685a90b5a19d40808253012e0b2c0928233073a02dc240880f11fa217c0f3803d051e34ac0cd81ab15f61d8453e87450f122f5c1848a810182037c25789c5106e0fb40844233802e318434a8304812b048c17e89ef046602540888258812b3ecc04a880f0cea064c10c85ad072a01aa12cc9d50c7200443438233123a048c37e8989046228340ed899f0bb226cc28082590cea0d4c47e803d051e1a54005885f05022ccc69e880486a718e40ed834c84b326cc091863905fa27bc0ed899f123a2aac2d385a906fe05d412c88fd198e12e43d6875a846718e40ed8233069b018c5da42338c72004417e89ef0d0e283409186fd131224ec16f891d0506076c4cf88fd069a16b40ba8e6f04661d6a1a6c8fd0c72004434a834c86a326cc08880a30972126c4ea434d8c7200443438a0d02461bf44c4893b123a0a0c0ed899f00160d344d980a3097232dc34989d4869b076c17e89ef072a386c19fcb631769048e0918bb4831f16b4241817509ee210a091c2fd13de0cfc31c801103b6386c5378e4909b219f43438c9b00ce2a5434a811f072a2d8c0c781231b390cfe31c80110d0e28340ed89b3067e23f45da84cf0cfa044413889d50a02386c64d8a9513121fcc37b893a867f18e40ed80631ece2db217ec63905f90c8e72f825980c62db20edc2590df2281c0ed89ef0de21962189ca0705fb0044343865885a3387c15ac687002109663be85e900221a1c3838a0c83b7322427086b90de21bf450689891b3604444d989d50a02217c2f18aab160624ec47e82df1b722cd20c2cbc31c1d04d63048d80817708bc270866105a101a637e8ba480232804503865f002226cc0348e730de228e428f84d91c36397c7408c8109060e743528125017622fa082c2b1173101a60088a01140e36ec4d989f900d2041409a891c820b28044fc8ef51cfe04140c28a06820b27e40d884df009219a44ab8cc117c22c6441d8ccc80d327e44f189b3140e020447e8135123a199c0ed899f020a01a20edc9b3140e28040c2cd9b0cbd04d60138ef4820b27e456a8e8110b5030e37982ad05ee0d941b681351a0e0582034c9890bb2356403487ec8023280400880c3030a396408286b91d261ddc42f41059446076c23589e305f22e144fc89e308d6134c08289891c362aac581893b11fa38bc5f485350f6a1ccc67b821f8182125a0edc9f908d6288c77a812d020a076c42d4105947e216a061ca0100222f8c2da89e308d6281c2f285e313f239cc088891d133e0be45c284510962030c49d885b03b61bcc5f882a311fa00f41448be901461ec43da88130f361dcc0a183cf189204141bf85ac83b7278c17c899f123a281c4c480bf03b5030e2f18111170a278c17c899f0bca247473989f9140e)) (q (ReplayFast.packedGroup 6 0x4192045c283067a090c3268911121e138c2a24061900235843a78311156204342088f2d03de0cf435382590ed60b5412181fb003e022c39387230e3e1d5c3b287350e920bf407f860900c2091c1388283050a029c140871d0cc605a42748d7b0c9a2a34485416982d23ae45b68b6111d6138c841416985b62e6408889c880c305a4030818081ff26b452d8cf280c3358408683110d7e1c2c2fe8bbf193a1e0c0308625101a03fc27687a085fb20046b084110e9e0c44558810d03de096416a876b1e5a07ec04b84f70d4e2ab20fdc249049a0a0c142802102d233cc393860903f50966400804111a2096445882a511b2377c04d8a9b11790a9602f805d00b6013c025804d0549096612c88b5008223443b5830505fa28bc0ba835d114a05fc4608c2d06a622aa1aec3fd0bd60adc11c84df09ba33821a9c05f00ba016c027804b009a19a45f2430586a6025c02088d104b222d440088cd060a22ac1ae835f8da21aec1ab435d84b222d402088d110020b5434f84f7168e19ac45b435791b2026c45e435384b222d402088d10ed6200416a824904e20bf44668305115609d413b88a51142137c3048b9911810c1616a8c5f117a1b4452085fd11721a4c46442fd80be017402d804f009601345f282fd0603198446c42fd8b9a2964450828911490b4630488cc8573025c12681751fdd096612c82b58082234212cc80104b22c8c525824304ca0ad445e86d118361b5435e81a7114222c446c82b91faa22cc5a888c10bba33ba15ac05f00ba016c027804b009a026c46c82a58cc22f92132c46b0221096623585011172010408888d08443353c1108bd284131a3c70d868f00460824746811084130444104868f140e27bc28d865884131a3c27a82450412008c84185a708f60442125cecb176909163478415048a008a119c68f046509162f28414846704441198a0a847b120423d8218846719b4104c68f04c906a622585390ae501ae18d82c2808b131c1048c6b090e20ec022806b00b20ecc0d442118a7a384a0fdc757030107d6839869f141904f609e8970837f06dc0be8767189e19840114199826a06da0bec095004621bc1518406812b02542f180230fe641740be864d033204443b385a90d2a05d40058e911b1a210c330840a833302540be81110c861d9c0db85fd130206644f8417d8bc6025470d8faf1b7e2aaa04ac68b012905363d781138cc20f2204ac5e300460254379877710dd02b62f18a6a812b025400580ad0226008c04486611f1a3a42089c5e3187d02b60118b0310dd02562f18e1b1ec62aaa011c11300221a1c0be80230bc6044c00885a902ea02546cd891d141a38d462280ad1276053447e8289108604aa0a6cd9b141a38d42f185a902ea2c0c0888ff91c1d02b6011817d015a2c0c42f40ad812a008c0be81131b3626cc4f188fd096a178c2d3838f073216a40c98059031a02b45068c451c6a0dfc23787af100a1a7c165821310bd044e011817d0bc6044c49d814d09ba0e6c4108fb31a260f9c5a5845d20cd053604a802302fa044c49d81bf0112262400c85e313c631140888e1b16060a7455588fd15b6127c0a88897029a2bf20dfc5e3146d044e0be8023022626246168dd92035044e00c8a0d02fa008c04a89e305be366c6228b59100a0ebc08988fc82fb025448e89ef02fa24ec0bf89f903ea06fc4c4808905060b4400c8a0d10ce1a540058a2f10862ed43b784f7143a313445641f593de24740be893b02fe008c04a89e3136607ec0448211141a07d471a42119c362474011817d1276084404a81fb0d7204444f182f9136627bc7c585aa84230a0c14489890b2e23f20fdc91d13de05f449d8095004607ec0158a0c83f7182450389b313c6044417c81db131205fc0facfd511fa0a2457041db82fe0a0c50a41bf804627bc0df8fd50b2e385a0dfc91d13de05f449d817f004602544f188fd05120b4400c8043141a2b844d9417d82fa008c04a8e1b176a0a74269802b1cd906a620d83e082fb008c5da84d3048228346ec8e1c82df3534415408981123c12011c0231769019605b82188047012401184d700ca26cc42f803995962c645ef8137087a00e2077c6b902de2fc4044c0191d250196011809508d6019401182b908d62fc437d809513c6267c5038451011205bc6228a0d0962012423584d7022227540be8ce3012e3ba4077417d94962e8c70d416f8d722fc4782415f82220be2044c0231cfe02542358065817e386a011c0230057006415a40239c3600ac04a8c45141a01944d989e3133e23f425f891d054602241bf8f73070e0e146168a07002238d40af893b0222234c4ea800300461a5429a8b3307f6345c24a83f9019e07a41db816f001e08543a98cb9042e0d8a0afca0d11fa0a240518695018f002c16a871081130194151802b012a311450689b313c6267c47e84bf123a02243fa8c2d13de2b6412589b3127602ae0558b32811300ac04a8c45141a01944d9891d133e23f401e89e3097e1eb439f80c7011224ea063c2a30512028c06f847101821ebc54e88051646002a044c065054600ac04a8c45141a26cc4f1899f11fa12fc48e811113aa0a942378c2d0f6227bc4fc8b33143a06fa032c02b136602544f1899f11fa12fc246891d11b2214c44e8989011200645068f05188a386c12e80c713de2b647b9814d00c9) (ReplayFast.packedGroup 6 0x213444a82590e9e3cb455881e101ee1c820e6c06b00c21a3c08a82fd039a1b344f5884d112a1a6c74b8da70d7209643a7868d13fa18140f6842103ee0c247968ab103c203dc07c8f2483ef18b435b855b1bd907b62d685a90bc2391448c8e9d04ea0a24007895315f223e2035c061022a1b3403581578d1a27f2035c2d500c21a3c08a82fd09f618143b58a2f03ee1b34426889504b21d443a781ed135e2fe4384815712a601ac29e853914320c6c0f08f2c80d713bc0f183f300d5055e16a80610d1e045417e84fb0c0a1dac51781f70d9a213412c81ed135e2fe4384877f0492028c47c871f013a05d40e689eb112a1a6c74b833d1b4e1ae435387510e9e097419682c70a6a13bc0f184f107ea0b0c07c8703184a0c940b28919040e178411c83051752055c81e42c785420cb456786b70c5a3c7a0f6c76b05aa0924030868f022a0bf436687511bda3aec0f68c43013e14d45f088f883db1a6c03081151d2e1dac517817505aa1a3c17e84fb039a1b344f58da71d760cb4235860503ee092442688950d7209643ef87510e9e1c243918735063e17d41fa82c703da325c0bb80d71232178418284ab008d0c7e27984ef01f214d429c86b7143218642fb43058bc208e414f81dc85fb274436689c6841301044e841cd8b3e0a4a0b4c04113bd0456347806110020b5434f80411125018610481cd02d20004030880105aa1a6c4f78023022a0bf40fa8609140e17ac75242fd80461ae433c85eb0bda38d415cc077176907360b4800100c2200416a81cd041227bc01189d51366339435c8609140e17ac122d00b0d0108260008292839b05a4000806114960a4c24f89d51366073428089e317d211bc47e84e51ee505a6030868f04121dac16a8111022a39240b44115800201844f78e1508d62b5415c80228003018434d8001022a1a3c011824505b6271408886931ce60ae67468fd0848b018408a868f00460824000876b10020b5434d8b2302221ae42f2868f09b2137415c8b7d1e0a122411c8145873a389a08ac11507260b540308001048a026c08a869b028a419427d84c9206d0b9e18289be828b0bf440082d5164601840008245013604543b58145030228bc0ba85a90bba0b9a182c6d1136d0bf64008b230d720b540308001048a026c08a876b174a230c7bd83e51e12132432a42459002292c34d802313aa07340fa81e58fea296478241cd89b2133c27189b30a023f4a08ac00100c2200416a869b022a008c4ea90130d7207d467284d913650456000880105aa026c0e68639048a079408a42458c72026c3b588010d360a8c2dc824505ca1b4448782fd196a13244778c5d1b210bf604d8e3c848b026c08ac1150d3d073604d80011002292c16a8243039a30b44ee89cf034e29044f98f6f09923b620e6c09b00021dac4008243058209142ee86e30cf6288413881cd1eea132471f41cd8002127c34d8243058203fc29681b58992398a07fc76b05aa092400088010d362a6c5ac81cd0992333c838400180c22004000908300461a3c04d8d6b01fe17740da82459306277454d89ce836b000440082d500c2420c0118d6b01fe17740f2869f01361a3c08a40ff8ed603fa000c76b000203fe33f8271178628ba000c0ff00c2200416a85dd0bca079401182450d3e026c0008c11022b17f4346887280030184122869b0bca008c04d880105aa03fc2ee81e50d3e4194235841104b21d3c3b58243058219f44238271036a035c51e8249022a17f430887270e1a1d9439b800081ff0184045802301361b9c33c85dd01fe0b9e34688030cd20b964ec86d113e503fe3b582d500c2022c0118b3f04e2092404b809b0d1e200434d869f09ee41945a3865481170adc5cc406180c2395c07f808b04ff317c437424d89b215120c0c24304fe240413b88dc81ff022c030876b05aa03fc0c0897b0df609344eb82e5048e0b9c48785eb1a3e1a0c5a642e7851209d44778bb912910b960ba817f06ba243a126c0ff00c206044bd86fb01161a9c2ee8c2d14de2db20c0c0ff0c7201840c081fb8b3e029a0f7c979185a251a0c0c80105aa1af434f841105ca290407f863900c209643a7800d0be206044be89c9107a1bec30b81ef063e252c72487768303200435e800d0be20b5434f841105ca290407f808b00c2096430a8181106a25e4393870d0df61d9439b81fb02ea05fc1ae890c83f711ac3a7876b05aa091c126800104ee0a244a38d1f12190606349800c81ff3bf438582d50d361a9c71a8801148217f433089cb0d2627c2045c1110115029e3538661036e386c4f28c2d12fd022e03086a710020b5433089a9139625fc67286bd13b22ed40cf8e1a80c31afc030808b0b3e029c07f8b7e82d319fc242810d84e22e5207fc08b067a03fc2cf876b04860b04330902e81ff018435f82c1110617ac23e40a7867a1dac40082d508d61c7452d8ce502221dac40082d50d360b9c4e385491825022e4008d610d36022c23581110cc2316a045c8011ac21dac04582d50492025c27b86a70cc22ed45a389a8811701844008d61067a090c13882830116029c484864d1222137c59d40a790023584030808b050a09cc138869b0bd6029c2a48abf08563b5a053c8e111d223c484186631851022e1428273067a1dac40082d50d3611ac38e808b014e23847eb88ef0df2404a053c5490222))) (q (q (ReplayFast.packedGroup 6 0x1d7403587e7115e191434a808080573034138867e802b005445886fb00b60174026805f0096013c5f2807b02de229c0dd81bd116617240158ca1118a0dfc5f88101114222d408880a311722b5c6aa8ce28057016c02e804d00be012c0278be5002a22c40b788a7037a22cc2e487970f3e01ac3b188af03be22ac1518c2d064e099c5cd819b0055077e02d805d009a017c025804f17ca01f403c827520a106f62f48dd9203e19520ddc05b00ba013402f804b009e2f9424f8e4f037505be02d805d009a017c025804f17ca05bc0ddc6691155065e0ba81bc82df0054458805b00ba013402f804b009e2f940b7832d060105be02d805d009a017c025804f17ca30b415681b119722a040ca877b005205ba0cac667116d005602d805d009a017c025804f17ca06c403e807b067a057c0ca88a7037609c4147827b114222ac7f188b3009217240cb88b5022222e400a8ce5100a202c3cc8717068a0c243bd81b8802b09ec455828f114209c40d882cb059e2bcc45780150666236433188b7044205b46a741bb832a229c0af81b103763e4479782cb059e0c24457801511560c5434888d8802b2bcc1098cb9150205b40d683fb1d6a08741648697023600520ddc19502be016c02e804d00be012c0278be50f0e1e2c3e481bb0b6a1724459822f039a2d9415288d8839b22f434d807b00fe127c09084dd0af61a3c83241bb8f321d743a088a700b60174026805f0096013c5f2807d00f201ec60681c102ea066c0d088ab053a28cc12b80c1012e036c4508fe3016e353c45988b5037322dc2518f34832b057c02d805d009a017c025804f17ca06c4121828305be3e443c3875d032a2e6c2de8c82832b0b7c141815f1f221e1c3b68b93178106265e18c0c830b198c46c41698dbe05f20afc6d50d7e0d5a0adc6c70dba0d5a09ec1af0d49048624f88bd11b22ec479b854105b622da077c609173500ae0bf807d00f206e40de828305160a242e988b111a222847ea88b2804722f425884bf095222d4450907b116d00460118ceb004604840088fe11275004609080ef027a1bf400880230bca1ae40158a0d02b623f47df81110309056e077813d0dfa26240158a0d05be004435c8351133d04f60908023202603bc2f28547027904864f780ef14ce27142678121062504f6122802282430484077401181de04f43788a0d02b6004450384d90046057c52486091b8a27ba0afc0ef027a1bc4506815b140e008c2f28c6e827b03bc0ad84d9004619e42f282b88243295401140ef970a03bc09e8a0700462d9c01385e51a3103be09e8a070242278c01181b11366044417c815f057627e45c2837913de16dc0b48ceb14ae03bc4cf8f73131212c42288b510c1a30ba0b4c13d140e0484011815f06f234620afc8fd13c606240af816883130484011900b0cfd05a60b4813d140e048401185e50bda27bc4cf87d10f8a0cbc30482b714ae28320b4c9e3136612d409e8a070242008c49d82b1150e04140888f7305f234642378a5714961f0c197413d8242278c011801907fa056c4d9813d200a149c49d4129857602dc6628a792072121c094907882b7008c7468e1a827b008c2f5824a824336f40118ceb02b600ac0238023027a0adc50681690bca04845c0893b06c23f7a0b4ca0d004627bc70a8157856e1bec11c85eb03762d5c0ee816d163d04f64d9849f13c6008c044813d1276055c15887c50f861ebc400815b09ce05a45068c450d3e0b2c0888c99197e27520b4c023025a3dcc0af822a827b056c4c4899f1366278c01184e7027a1f143e8812d068d055e4cf849f1c36056c0ab88fc82b7135c5c24157927602244d989e3004627e408882f9142200642f58157059607d440287af16a2093c74589ee82af008c49d82b1200232644f7413d91fa26cc12189e31f46283400c811105f20cba090c121176a255c2f28ecb11fa09dc1198a4682431a6c62289b30242127c4f182430bca0a9c5da8abf11fa028c23990050f5e30b440280110d2a04f2090c1210d72404c2f285470cf1048634d81e4821b116c220864e80d70184705806100d6010450185fd024101ae020880102b6055c16a869f09ee01ac34780610ed61f2c0ca86e904e204344a9827711f2057426d8f5308c9043619682670ed637b408684c5023e37aa0abc06b00c205a402081570312200416a815b0d3e1a3c03080410f9613dc035876b032b092404b8cc91bd9062614288f91f7637b20b4c0611e39056e035868f00c2292c0ad862d0c5e119400780411bda3aec7dd80d111f2298c24b87cb135e127c38241158c5e11943168115001d056e090806b00c2055c0ad87291bd9056e03586e90d1e01843a78a4b06120cb419a83370d6a3cb400781df0842116c0ad8ded1f76421c24f84c5099a3c74367899b03c214444d7415b93a21b3c4bc415780c23aea086c6e902ae119474e857f0b061624242810d1ea5055e37486b7102a062422d823706aa36742cc412180c21a3482341158b5a16a4374815b211a1a3c324864705c616642cd847b211d01ae030816900c204543668157039a01ac1388061022a1b3434d8e971b4e1ae412182c10c0a181c0f68f4f032a0dac1b2812104060c1a0cac271048608e411b8919032a09d40b6826712a507b6030868f022a0bf46d386b9084218b40f083090d6e156c6da41e180c2) (ReplayFast.packedGroup 6 0x198444e809b1102303c42c84bf0d1e21f4016802f00660a74151886110da048c39f874314961e6c07a83cb10ea0dfc10d8a6e8037012c015866710f2198444e866910ca303c42c809b11021a3c43e888500f621742de806904e20a74430817f190a006c3ad8b1510e901a603d885d0b7a012c330889d01362204347887d0cce21e40158a730cfa21d426984f910e22d44526806880f7012c330889d01362204347887d0056199c43c866910ca303c0198d1f054e40444488a73098621c4228887509f22d0a034c66710f2012c015802d006629cc33e8875093e305a02fcb13053a29cc599405d85420cb45e9405b8ab63c9a027c461070500ae015804b80822252015c04b0dc600ac44288910dbe182444c404d887a1abc1dc402b8d7200c4016802b10ba01344308661113a1a3c36f809b0dc61b9c43e88991102224443684fb0b860a0c6a48b34809b013444c86df00950136026804b0d1e026c43e84fb11010136015885d0cce21e43308669113a219404d86e30dce013414e8881112221b442c8adb05e221c2026c02b0dce026c33388791f6e0124445866910c900ae015804b8cc22272015c66710f217947658859025a2264016802f0d1e3d1437186e710fa2204448886d09f605447f0886116b20a1440288090f5e1d043e480f501b6038443d8875012e127c61988708047227c496401d8f460fda00ac05b00ba013402f804b009e2f940ca80230082234400a88a500f600ac458801d05620aec15388a7114222ac03488d5004e22d405180d30d1622ba034c015114a0104468801d0562229c15d88a104e200ac458802305be05bc3c387850eda20041248a5b012e22d45938b46803b01044688015114a017c02e805b009e012c026801d14ea009c2f285eb02ba235200ec069117a00ac45880230082234400a88a5116a044445c84f900fa22cc258801d1e6e23043e287c3025a1ebc40088d519c633945ac809705960744453407d8082234400a87eb114901a6034804111a2016c02e804d00be012c0278015114a1bc437c84cf11aa23345cc80ee80d300ac458804111a2016c02e804d00be012c0278015114a2e245c08a7311662e6c45a8111117200745d688bc803b0e1c02d805d009a017c025804f17ca16ec011801500fe13e4258801d16a100ae02d805d009a017c025804f17ca01044688015114a0adc01588d91bbe026c2dc86e7117a2e6c5c488b30b7629cc45a838709f212c45888ca080570104468805b00ba013402f804b009e0054452802b11aa01f42678069030901f601588d5002a229402088d1056e01f446685eb07fa1bec3e784d3174a011c0ab407d917a1a9c02088d10046016c02e804d00be012c0278be5002a229403e86090c3e230456d8b99116604843f48bd080570054452804111a20adc011805f00ba016c027804b009a006409680270d1239fc52b87eb119a2e6c45a88b91142133c459808f1179008e02088d1002a22940af88d5003223340ad88b1056e00ac46c86c5117a008c45b84cf14ad00ae00a88a5008223440af88d5003223340ad88b1056e016c02e804d00be012c02785b917361a34015415f8082234400a88a502be0d7c45888cd056e17ac0cb88bd0d7a33bc46c41978082234400a88a502be22c41af88cd07fa026c05a418984521f120c2c3fd02bb0b445cd413785ee372203cc2970c960b1c232815d0519005600a82b48073137c5f08b19026e40ea00ac01511aa0a9434288d8805717ec4224015802a22dc011c05b00ba013402f804b009e199c5f2401580b60174026805f0096013c5f281e100b60174026805f0096013c5f28301117a00ac4538015119a0d7c02d805d009a017c025804f17ca170c34d81b100fa01fc3538ddf09f600e40118f370f8e2cc40c28644807300e43ae8079002a233402d805d009a017c025804f15b603ba03cc02b114e016c02e804d00be012c0278be5002a23342e1807d00f209c414e81c1034222aa0c2c0390f321d7401588a7002a233402d805d009a017c025804f17ca170c34d81b100fa01e403f860911820614459802319420f341bf85b1032e16b20c2c0390eba0054466805b00ba013402f804b009e2f942e18adb0bc609c40c44023916601240114039802a23341af805b00ba013402f804b009e2f942e1807d00fe00e2015c015119a0d7c02d805d009a017c025804f17ca170c03e807f005600e63f386450102187c34688d8805706c4015804911660054466805b00ba013402f804b009e2f942e1875d0f32077c45581bb037a00e445a811103722f7c0318b19142610f405f81371ad6159201cc015119a016c02e804d00be012c0278be50b8600ac3cc88b3007222dc0c28f35095222f20c2c09b030900e602d805d009a017c025804f17ca005446685c30eba077c45581bd005606ec0d88049007106f602d805d009a017c025804f17ca005446685c3005606ec3cc87411166090c03d88a1037a22d40e684bf117a078604d8300839b32843af88c4837b028c25c8ad683771e643a0807900f6127c46284d70992228445a8289203900ae00a88cd06be1a6c01584d309ba139427081cd116e22d408888a120ca3ff43e2402b802a233430488c10bc62f0c015416f85be3e42015c015119a0d7c30488c10bc6016c02e804d00be012c0278be50b8601f403f802b0eb6)) (q (ReplayFast.packedGroup 6 0x54c08089f70dc62674347809b03bd012e0a9810113ee1b8c4ce868f0136012c0efca6f0cf219ec83289b1093e135c47d8d8f03be246c5158c3a83bf09c401e881301463ea2025c15302021a44371809b0d1e16d42f585dd04021ad40ef8339181e09848328f07009605d402f426194e60984513420182a617ac2ee85b502021a4400589870dc6026c35b85bf192627b448d8c0f040224e47838e9f113629cc033876f01670dfc0594201981e0a745408a73176620aa0efc9f7037630ea080c9f702a61b8c5f881df099229bc0808a531ad6081410541df82a6077c6168c3a83bf1a3c04d9065133a054c3718a59123617245f8804b1e0e05d402f8c3a82a7077c0a98bee83bf077c4c386e717e22cda0efc9f71c5a27dc346833d0136173c10b8c3a82a7054c48d809b11f6077c4c38d8f051e026c4f0899d097e28142ec88190d1e27dc1ff866709ee41944e18203115a1d0c1bf8ec083bf054c0ef893906762a3c4fb86671386001c61d41df8dce026c4f0899d11f612fc0a9891b007a27dc33389c303be3ec453941df92360a24373809b13c21a3c0189065136203d40518c3b0f6a204c19682a30e66050c06f836b06ce03041008de104d9054e2f28b371d9623ec0a989b101361a3c83281a1130e27840188fe1127203d43da8a4b0ee61f0c2af8a2b0d22255400582cd162d054e59b85e514ea0a9c649412780b21d4c093825481c7077c13c815301c63ffc0ef800c82a717f40a941df8d1a220c008415383be2772071c27d0cce38ec44b868d1c76008c44b86e3137e17f413c407d859e1bb2011c65504ce3ebc0118e3b04ce3ebc44b8691001600c40a9867904ee2ee4326825d04f601f4030873f01c626dc333827c81c7137424f82750a7a14e41458c29131a0c3401e80e282a7099c7d781530222225c018842f0d223b4440287af0eda28847ba8275113e30244d0427784ee347c56688970dda09dc68f89450062099c03e830b0cf609c415d9037051709d46a288ea84fb276413a89ba84f7243c13a890a84f3276c13a89bc84ef09e44ee85fd04ee276a13cc1df0bfa09d44de82778d261a3444b42758a8214dc008868f0061099e1338e3b112d099e13385dd0525048601e8c7301c7048407142679c7e1a3c018853703be096e34682ec82a7054c03e86d5136e199c818415384b6054c354801082a7096c346826705ce054c4dd87b71c81054e2ee815284cf096c34780310a6e3c5a111cf8b05461edc68e80d504ce09a4319822284b701040c74209876e2dca090c73b0241021e104803180621a3404389c917ce00c404380190d1a401a12cccdf1769093e04d809e841722b41058b4684971b7c04f42458cca004211ec6e3013d08de346809e8467026c346827c842f2c0c26b9083009200e405f41ef8d1a0202043c087184e004437189cf0dbe274c2fe868d1399057604c815c83bb1be407741d98322179415881d903ba085c6848af31fb905660a88b1c81ff04b400c80ef9b36025204fc6610021021e0438030811f198c008408783de25e404d89c7046600642ee89d30cf61b54138815911da054411b82cf011e26d453789a320ca021c1858947180e053c495408f83de25e4119801913a608dc04d89c702b223b40a885dd0cf609c436a8b65093e1a344e6866d106a19ac4a39013029e24344958c0701fe268c39f87850f862d1456b8bfb18e614fc04f80ef011d08de3538b5c82b308cc2ee815916c908ce4e7868d139a1a1411941ef80621a34018833d139a0d6c0f78685139e08ce2fe89d28063309c008402d806200b2115c51319d217e20e9cc430f8213f2071c151051e048c6f880e283430adc2dc414f8dc63c0209bc373080a0ba40d040c380320a7409b86f30186074c0a7420b841632a2114c68d0ba9089614e819305de094a10ec4d90df22a5210dc0cf1a2d081620e8c8f01cd080e5a388ad012e37e4654406589be0acc03241f78c3e1a1400841f5a05a137400c83971bb907b62b28e6a83c702dc29286a303c5079602b907683c70abc12d41e18fe6026c71c41df96d226fa0e8c8eb12ee1e344c641cd96020adc4108047174a0d843f741c1816e0a6c2658218837b419c6e841bb866a0e920dcc4c50ef10686202838c832f1bac594408f8c0e1814047418f93be270436b85370d1e2742085c39b0a6a277c50484c70956125441d8487092e10542ef85e7076627442eb8eb50a7616b4505818d0d2224dc64f896d031e033413c89191ea2254a00ec751100241942fe869f09e213bc308860f02160dd421480510039056e6cd817c82330b74822401b82b6023a00ac015003604620cac01b002a1c3a0c2c0150036308a0b7c01b002a0eaa0afc01b002a1542002c01b0009057600d8cb082b7006c38141218036005439740ef802a006c39540e1802a1c9a028c01500a1036e00a872281330054384408f802a1c7a03fc01b002a078a03ec97b040a25da03dc62f0e5101a632982250475012e4f6899d11f626c47cf84b90fa500ce81889f6806300647c989f2805f2e344c8402d93b21b6c4fa402b832608f42d6401b911200c4019866710f200ac02586610cd22274432809b181e220442c801b015a404c438885d097e1724016867b0bba224416987950fb21a3404c85b2805b012c015866710f2006c05688710cd22194809885d0b92) (ReplayFast.packedGroup 6 0x6264c1817b8d1a3812003c0030d1a02a40bb8003000e0684733400780a211ac7e480a902ee000c34788771cce1edc3488d6b000e002c0ea85fd126a215c1448916815305dc001868f00620144284846b0daa02a41388adb1f9205ec7f0807d19ca20243e4868d10ee0544147857b18c6245a054c17b00a205dc001868f006211ac14e80a91aa232e400583091a8a1a3443b417b80061a4402886d5067a05dc001868f0a123b4440287af034e0cf402886d50a12000c3478ed1100a1ebc235868d0bfa142a0bbc48d04ba000c347803100a211ac34d8a2b0dc6294c0a785dd185a2d3c33d8c0f093e09c4348800b0b461b54235820d03d61a6c2d18ebd0a123b44402880910161ebc3a087c90e2e02ac23c846f0a22084429c83810242237c4218c1d15de0612055c5090156306458e40ab8a1211ac09782df19a6294440287ff154a2374473809d0f5e1d340bd81770a220654237400380a2142423580110d7a386c001866103d202ac0c48111110625fc4e58931122614ec669882711e6085c4f241898156014428480111c36000c0f486bd0bd619842358111110625fc4e589311d9614ec31b40ab80a214240088e1b000607a433086bd0d3611ac14e8111110625fc4e5853b015617ac29387eb1d96127c4798b0d02a232fc0d98b1c81570144008866108d6386c0018111139614ec28481e912fe220c14e86bd122602ac2ee821715b63f147e488f3132a345c5868151051e00f4060818881570144008866108d6386c0018111139614ec28481e912fe220c14e86bd0d3627940558aab157e2c3c24f88f3197e2c32055c29d08d616d42f48995017e12c41c380aa83d319842358e4f203e0a8c61686fb14b2127c2da85e913ca244c4ca8883070e07a460787d306d224c20f4c5d314c9058e0b18010800700440018882803b198c6b440039c36014400886bd08d6142400e829d022200c429d80030fd63f845ff400382220a7434d81bf000601245558a950bde1c041ac88d31666064c2d282e102270a7410d83fb0d2a082410a8565197212540f4822a803b007440487c9100a1ebc70d805100221af42358509022200c40d3853b160e044c00882a9157e19845de8c4e803b07e470d805100221af434d85090d3e0074607870119da37da00ec05100221af4284869b08d61a7c00e817d001a1a546fb401d88d60444018805100221af400e8201133107e670d8011054e1fac0fc8fc104030144008846b022200c429d86bd0a1206dc0a6cb07029a1f120fcc01111ae135c30483791b0103963468fcc80a30144072405f85aa1bb2028c46b0222014471f84d30bd22d9434d8dd900be1d644878b0f053a24b41548a1f11de3c144bd846b006210bc09788050f5e1db423b810306fe05d40bf85af13ad017e02885e91c7e134c5b28f890021014602f805104ce09820abc1110061017e02f80e58446277202fc05102ae24b42358a4313222c8437d8b3d14b2275c3fe8ad109ce044421787d302ea039402f868d1c35055e0fc801100a208040ab8c2d1f1107e6028820111de028c2358a430d1e00c467181570f6a30b43b9894903f21bb2100c9dd040209820abc04711de26440ab8a3480a311ac34d897b00a224b413688ef1486287c13b8f05022209e213dc7fd08e909e62358a51006109de14282df08d61a3c2178a4e84db11ac11189dd04da38fc37184d71f7a02fc2aa426d88d61a6c00886a109ae19944a48759017d014602889d904462774130814f1da901464bd846b02222764018842f0446027c4c889d71c7a27742dd846b0ffa20e43718ff7121e2c4c4778a4320da00f414787b108d2184c30a879b00a21ea2133ccb51c7d098677e801084473bf44f182018d1a379a00ec501152618e4798846b148613ac34d853b0cc223cc4ca891308a22c1c01e87c50f861e6400e83cc83bf24d47a48b2c8177012c3428222816b012c05d80b5024b026c6c6801082472f1c00840b581361bc409d80b5152903b6111804a8177087c0ef804b0176026c00c8201036e026c19e80ed02462ed404d80110d8e002c1668311025a3a4433088f31226296c5488bbe8247090c076809b0de2147c26c8123090630844238485024a2d0419f420183be087c04d8011009602ec00c8261040201dc3438adf16c1080604d801100160b3419e80ed0de215ac13389a71fae1dac3c28c4b122200441008eae84cf026c00886870cc2223a0e1c1c3120d0986025809b044700640db421f8d16012a100c2a70cfa198c56941df820e056c0cf813a82b7026c5da41238de22ad2083c09b01eb395c00840ed8136006419140bb8096026c05d801081bb132425d829d101e086c1ca80ec8097012c3b3408b9fce022c0ad404b93ee30ec08381df0246012c04d89e10d1e00c458187b711f6261c6c78b37161e134c138829d1272366c83289b1096a334c07a80a30a6a1ed4399821f01b9041e34681df0246012c04d89e10d1e041c47d820109a613746ff89c320ca26c433589550f6e261c66989391f5e0a7437190428403048c5b285ce820f012c7e3810683bf1ae4091804b13ee19e42698e2c82db0c84346832d0dce026c111415382da06b2091c68d009617a4198404b80962cda080c03d0245012e0a9804b0c5e16fc316800f0dc6026c35981010bd617746498c0f01a2289c5408f068203)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc063824f13ca02cc304822f13e502ce12780c713ca026c00880a309b2090c06f8663137601dc59586f91a3e16d433e902f1226019c3b7817f0165037e34a800d018f026c05184d9201a026c00886610146093404d801113e6244c000800b0d2a36a2000c0010e25028e04d8011006301445bf40038b3e000c04d801100621afc35d80a680a3000c04d801100621afc35d81fb00a2000c06f80030062026c00886bf1cad0146001809b002200c435f86b900a2233c72b40518006026c008813500a2198411640518006026c80580510006026c00880310d7204d434d80a30b2217ac3408663099e2ff2051c003013600440d4803080a3000c04d801100621aec35c869b05622d5c33e89e9099e370a018c0a30006026c12c846b02ae04d4063800300a2018c018809b0022040c40287af1b0204d406385010d3631640a48cae820714040638031001a1a545a440518062031c0b1403180a204d4063800301360d340638003013606dc001809b0022395c2358111006204d40878801020617f4140800b0d2a265c25c88f4821f028c235829d026a031c7f08b3302ea000c04d80110eb619840c341038146292c400810e81bf026c12c40c78146000c37c80c7099e2a5402840c782b6000a051c1350006026c008846b0d36031c0288123025e1be468f8265006214040958103132623c47818911007a028c1448cb71f5a002c3da87af0e66201406f8d610182098c4be4103825609940188501025e014400186f91a3e048c063813508d6049440287af0eda070c0bf814b11ce344408187b9033e20fa0a5cd0115ee076c5dd412580621404092800c825709940188501025e014400186f91a3e18e409180c7026a15ac40e892f124a237c47f83870ba612e401e846f0f621ebc3cd880517e60034672840d0c2a10943d2809905b204aa097c1350246031c235869b022200c462c8caf0eaa140405184b91f5a00343d78805024b2c8c0954123826a000c0288f670df2018c063809b003a0042063c0030136386c001809b176a031c2f285dd04ca00c409a800308d61a6c0cf80630c9a048c09281810b4504962ee8501026a04bc40287af024a23dc4cc80a3097211ca092c12f10161c5c4038b31100a1db416f85e50bba16d428081350006026c00881250d2a0cac308817d076a08c418b83190bfa19141a4860f132e23d4224814b108905f60ca88dc824b000c04d801100161bbc62588dc8247049400140c784ca00c428080030136004434d817d0246133c5958f2b210609c406388ff124624d411885db0d2a002c7448ebd06220f1a0cac0a31cce04bc40287af19c612e40e340c780062cac0be869b01363cac1388fbf0a02004433081b711e6028c06387110d2a0b7c7024123800605f47df8265013600440918195175e0a143fb41238006026c091419580621404001809b0022198c29188eb05be41520bec6fd0eed04d623581570d36000c270809b026a022c2a2846b032a06dc0088e250a0205f474485fd0d2a3c6a0bec0030136004434d846b026a13842a2817d0116405c0ca8fe51b0e20143b68665127e238416f83e483531aec0db41638d36000c04d8162826b000c04d81351769065654381be826b04d41178002826b1a6c2358003000e0444018850109c2026c008813516ea1d546be8d6105be20143b690171dce3e740f841358d3611ac0018007022200c4280809b00221d54028819f1afa3584402876d026a235c47b89e9122e05fc08140518276000a003c4e101362a1c6d781be8007001c0288e7500061a340ca41a78c12202c38b8c94832b001c7a341818d2a399a0bbc6d514fd0146001868d001a17740288b210006294c3718ff707b102ae46e88e5120901460038b5502ee02ac0018051032a06044bf8c0711e6135c5298dab11ad06060bb80ab000e000c347803100a211ac3738cb5034202b47e488f30302069a0cac1770156001c001868f006201442358669032a1b9c65a81a1015a3f240c088e1034f00243764195800e05dc055800300a2358c26b8a5302db25442fe868d129d02ae32a80078006001c149407d9f6a23ca02fc6e71a3a05b2003c0030156127c00380e30d1e00c4028850908d61a6c2cf81a90da20654165807d09ce035c0d38b070f8a19dc04b821300be361203ec05100061a3c018800701c602ac24f859f035206542f187b700fa398a0d4c0030156127c003868f006211ac0d484e70782178c04881a70f6e053c3488a2b1b0a180c004800a83530aa446b86e31801065628486d119ca20143ff88090f5e1d343e4846f09de06a42048b0706e60e2c3c883030bfa0fda055c00701c6000c347803100a2142434d80ab1ad60a440d98ce510121f240ca8b0703d2069c06b84b5161a39846b841a7834e199c7f6899483d30144284800701c602ac0018d6b0d360a4434780310366339440487c9032a18246f241b38006001c6b580ab036601f46bf41b38d36000c6b5829101c6014428481b30f860654583869100163af4167829d103e25ca0d9c69b05222004348868d1d9d069e4758b03131906566798b0d130502ae72780030d22001c00186e3152a3af4071868f00620144235869b14562d945db864d0bd2196c2d186d5015505de14980028153005c1dc400780060a4c0018007196a085a003c177000602a400385e30f6e) (ReplayFast.packedGroup 6 0x206c18882cf005604d203bc00700920004009800b12fe276448989f31f262654228823100ee031c06e89311116023447987c5051e372c0a884bf006e206c639830f062207cc6a181fd022e043c29c8be481bb00047c9891313b225fc009800b059a0a0c5e7820f16e223ca063c001000e27cc7c989d91e62004c00587870f0a1e24598905301020234498806b0d0e012a046c75d0e8201dc4ca8913000227644bf80070092222c14e88f3030e0a3c0a884bf007a3db203bc001000e27cc7c9866d021204d400189e500cf1824015c6850095001e00980190096014400385dd005626a42648a5300223b0c70d80511352132400090310026002c10b8aab1262018e6f7806b0f0900ae0038019009600742648a53013d0076028848d0002004c0058975134a3c24484811113162e842e48a7f100a202440587410f321f2438b866900de02fc4748a43051e00f46cf81470241001e00c804b00a2012400080130016001c4ba89a51e12242408889a91316269c5d08a7f100a1d043b6889b0cd2249c037888b053a04bc47480c10201001e00c804b00920004009800b0cda132400e907b000e25fc4ec891311e6265414784bf005604d408786e311ca2a54037402b82a20a3c009800b18f60f8c3c384f70e82080a003c007047a29ca003c007003b007400c804b0002004c75e802b125a24c46c9868f010e19a43718a4100de29cc40282a900ce1d0465480c1024900ae00e8019009601240008013001603d40358785005629cc37180110622198443780391bdd00ae00c804b0cda00ac0378665052604d2015c01300160064025806b0e7e03d400082a900ce0dfc65480c1005601dc031891311e604044ca4077922223c4080899280c7097400c804b0026002c3008ca305f61a34259402b93b2243c65189d6803b0064025800105260222000c0b500a2000435c81bf12ea1364063897f0cfa248c003c29d02c5000605a80510002001c00e8927016a014404d8011033e02d4028869b14aa04145b7401d818e02d2003c0b500a200044ba8195000202d402889090026002c4ba82cf01360044188882d0d36090c00e8007131600ac474828f007a018c4d68609046218442ec855306821e1c3c2875d10022bec53f860f02ce060c0888757010e14140704063800202d400e84cf0136060470d402b80c61be4297401d8352000604d8001003a087470d401d8136004405a80c71b190006000809b0022136400e90830211000626c80010056021c7248aab02750006083809b036e000404688fe8003004c00580b5020e026c008801d00023632015c4eb0136007406e813b176a018c26c80b50d36026c00984bb101e015c41b802b0d31007606e80b50136004403b801c82e733cc147891681bb037405a809b01bf066400840dd89b202d42c380c701be2d52015c4cf0976203c0c9811f053a1c9406e802b03ce05cc2ca81ab08ad06fe04d80b50d7e00420dac0190ce105f6521804b20ca01440be89a880271a4400941b38f8606ca073c4c90236121c1d0837701cd06ce2b9857508a23c620d4c09b002202d40288b90833f133c5c84171821200420b1c66900dd0586335806e82b318244be89b91996264a08dc4c92125004e00880130213199403740138d2e004a064c689015f003402540138d22004c10f40a780323882049c04b0032388c008401382c6029c15183270b8e2a740498109104202bc0b880c9176a13240688cdb073a0bac1648013023604745a340c999da2ed2057c0a70546058c0848821015e2a742e3815901261a6c0d6807500e2058426f8ced01920ef41ca8c2106fa105c42541618022220c26481ed19b505667728b98826704cc0b040a782121a54053809f1abd029e057816302b2029c13041598bba12aa053c011010e14ec27d81630bba062c31c859f0d3602bc7418bb509922aac33080a711e6265449882df097e0562092c92311fe237c4928101897e0402057c16318be136406381090a8a02bc34a85da815f058c14e819f1b3a02bc0c6812504a5067e02b8224832b0234493418980a239a20c0c0510df22a54063892682ff00c4008417d92ea24244d689a513160ffc47441638d16058a0b6c09f1351058e33680310d2204d2018c0310095055e1d48ae91bae26fa0a5c5b50cf619e415384dd0b950526005896c826b0044505401b87ea0fbc00d412f84d6353468b4099813218aa095c88d0b7d0496177839d0b5a094424440938d2a024a091c68f010d043e38d89f880df21bc4ab810f12aa01bc149410f90de1a144ab406f9c3601bc087894d024617743718a6f0b1d048e0b68954821f250c028806f12a9040e2f588da81671b041968eba81630cf4441821710dd00ce19e808d003200ca046c0b3016900ee4d480511bf9000e01d89a9000637f201dc97f011a23cc342809b13b21a3c4e589f709f600ea046c68512fe01944988b01122627cc04d89d90d1e272c4fb84fb16b2201c5988d9b132a07bc058403b813627644fb8051135200ec25f8995177a12aa01dc09b13b205444f98051135200ec2bd887b0ff212ac4ca403b93e601444d487c50f861d743cc8801166a24c404d89d91b363f844ca891308a200ea03cc08d00f103d60288975036a040c07a8a530d1a3bc2081ce570312262206fc4d92106026c0ee8a38818f041c059c09b0022)) (q (ReplayFast.packedGroup 6 0x740fa80b6803b00340128fe5056631a46ee801d005a014402586df012500b600682b3004a31a400e8b8311ad0096006808f0002004c04a8111010e009427c906513522ddc58986df006a0042012c095001a00947bf8ac31cd2014477b804a804b025400e8025009601445cb4025804a17bc04a802d024a0034000803b01620042016c00d0cda25fc3308667026a2bd44bb4025812a003446b801d011e00042f285cf004a020435c8da50dba00b458984b10761020600688d7011e007404a8111010e173c040801300161b0c05380110a761e8440887c901d1029e04a800d11ae007436f803b162612da012c01d001a009446b4095801a000407984df0092045c094400d801a025415880a70192030406e801d204d037609781668193029c00680191fee2e1c0bf40a7814e2ed2060c00d012a011c2f28fc503b1029e006801d1fee1a147f085ce811b12fc4c6400d812a02340038655003a029c025808d0182053c00640c1812a02340038bb4811b0304046809e8183023404a80c8811b0254000808d00ee09f4060408d814e012c047868f010e014400e8095172e058c14e80dd130633cc4cc891702e6054401e84bf0cce26fc04684c914ea1e1c2f787411a46086206ec0a70096023c27d8095003a000433380dd011a04c43c540dd9cc6263448582f111d502be25688e6814f1a1470d8095014e1b7c05780c980ee2ed2057c24b014f029c14e8a7319cd029e04a8001014e2a54273868501b9029e36f80110cc201dc4414095814e178c0578095053a3ebc4108111028e00640b440af814e178c158902d156e06440888b8b028d025605380950032366c08880e4812b029c00e80af1b361a1404a40af90a20004009804b01de1a3c0438d3301563812053c0c913ca0074057801d014d032606480870206055e028804b024b1a1404f40c9803a0322081c01d09d6058c08184dd152a2aac2f49029013d040e14e801d1356269c0a380190cdd007609281030222007434380e5809603940288c04803b004c00581250222021c081808f0002055c7e4817b0032012c83280511e1204fc4d4897511d2007416781511fee2c740bec53b002105ee0ab812502fa1a340b3c111010e023c008817b02cd05f60ab81250222040c0008fe10d0e05f20bdc4f916fd059e0478111010e004429d800101122ffc5bf4157853a049408881030d0e051e00080130016012c83280511e1225d41678a7f10161c5c09f87eb161e17a4162413f800201447848013001625d453f88090f92023c47481510cb6038c2ba4125827e0494000829d0d1a1a1c5e2413f8d1a05c2092c6870d1a0492060c08f12fe244c4ca89f3018223ca092cbb5024a040c2648a73152a0ac4346800700220b5c34980ab010d0496000868d0e023b7c7fa812f000d040e3468102816f02dc26f82b308560004079801307be331412b8dad0915045e81981e31e15040e5da80130022000401ac03510dd03a63448b83004a021c27c90248157012c04784fb10a201bc0f080010026002c69980ab01d229fa072c04b00a20004009800b1d66343a047c66d0002023c4ec8661026a045c072804a81b31a1409a408f8002036400c804b00a2269404782611b9e001a047c001024a023c14e9036811f000400c804b00a226944db808f1b9e036408180d7006625ea092c00104c204fc0928a730dbe012c00086e301c904fe00089a50277014401540d980020364130412f8002009c264909481b31a14097800101b204940258051134a29d42f58bee825f0364092810301ae000400982b1025e012c01389a51eea287c3b887150ad2290c13d412f80020a9c092801300a22694264812f0bd62d940088089027d04be0008a1701b304940d8810301ae00044bd8013001619b42cf812d0bca012c02882cf134a132453a8a6f2106292413886b900de4124496806b0eea1e143328ae7026a1a3c5b289dd046620143ff84d50eda1c6412482c301b2097c33481a4824b000471f41038206045e342800104c1040e0008103024a2762081c00111de012c02889a51602040c08b4125800223bc0258051134a1554154818b024a012401c8e3c824b000447785e918d2045e6338cf28067000471f80238d1e021c00080130016008c13e89131376265449888f30952054406089f3003200cc02584fb17b5030631c86dd09a2000c4f240238d1e00043338929131a23ac25f8151004626fc36e86850f1d008e34780010026002c00c86e3009641c401186d517b502ee32684c919b632a4060810501c201dc334806f000e000403080130016277448b8cf3133224d4080873f00d602ea083c007000209c43268217017e17bc215406180c21a3c0038001017e1a140be40618092000401c80130016001c346868500960b3c2ed85fd00c21e14779410581ea00aa070c007018d02360038001011a0224063c68503c10236003808d036e001c046898319e605444cc8173122e0a740248001111601dc798868f018e1a141a1817d061229cc65c8a8103360304080868d0d5a1d0c04081570fba16ca046c08d01ba1a140bd804a81bb027c03b408d80ee023404f86850452012a046c0490002222c03b80070cda02344738661026a031c342804b03de19b433081350d1e021c1188bd11bea1f92063c01300160b3c015408d8462004c005866d1b96) (ReplayFast.packedGroup 6 0x3a041a5800d809601445b7400380060034000804309ba0074000808b01be012a00ec00100221374740886e801b13740008d6b00de010c3738a39000b1a343348e7c8007000c000898d099200146b583db00dd001e2648001055a3ac2002c0110006263400080050de61bec0258999000e29d43308c52800f000419e866517990016001898d0992000451d81088007123400081611bf613746b58bb480030004001806f05fe000c0b04001800601bc3348005003a001c006808f000204444d489f300ee08fc7c9808709f2135c1bc803b02fa00fa002c02f000601bc334800300de004c005830b09920074003808f000a27cc03b86dd06f200e2002c00d1262007403b808f004a00b436e800300de09cc009800b059a0c2c264846b003a19b4013804b00d61e1433288a9023204d4347808709f629042ac88050ffe007c04b876d0e32046c2438ab1074203ec1b7800513c900b600e800300de001c04780130016235c679891701ce0544013809703c2034a012c01d036201da00ec00d0026000c0378007011e002c012802d005e0c2c807801d14e602b415e88d70dba00cc49889e52082244a019c00302c500760068025000601bc00e802d005e004c005830b0d1e021c003808f0dbe012c0558b5509f6235c6cd83b518c900be001846d00dd00b600e802d027625d2016c025003a1a3c043802b000601bc009800b0616001c006808f00a213ec4d68927076a2422012c00300de15a40258051174e023c0098007003a15a40f0800d00963af434780871482202c38b85ed000601bc00088db0cd2104a00ec1710007001c00680130016007400180510096009401684d3202e00bc00880ff0e161984498897f13ca244c76182cd050608c47ca402f8276000a016c025003a0034336802f00ee041c0168661026a0184082402d800611ac047801d000200bc05f8fc9001a041c088808709f2001c009802d001500be00180510096007409682a7000e1a1406e4025800601440258001004900b60ef8cf2800700b44d48063005e00b4003800d011e0004009800b126225fc7c98003059a00cc4798151050a01341078a91205d00ce00e8007031600d401985ee80c700b400e80070002004c00880891d8600e40c58217055200d409785ee8073003449880010026002c6f787870f0a1db4035804b004e01dc6cd902e805f00b400389f2805b0074003802f013e00b401c89ac805b027c017800d009a249c0168974809b007400380398992009c8418bee805b023c36e802d08a200741e0802f013e00cc34780010026002c47480390dbe012c832806b0f8600da01cc02f013e404c03389a680670a9c06684d714262f7c026867c805f027c01683c1003a0034083800701c2041403088d7017626b2016c0070cda198409a80c7000e19b43308135007200bc04880330cda1984016813480671a3c04380351b3600ac003800d011e00040098ebd034e2902017c01d000e00340008973005e00ca01cc01d000e0a9c3f5898b13321324013908318a2012a01ac01d0002062c01c83d7159500ce4cc810700c100b634280070d1a2e5a00ec01d1cd20144673804a804b1a14044401d801a3614012808f003a3c540038ed8803b00940038ed9176a00740168b0120663754047801300161a3c04386df009613ec03587c302b100b6009800b004a00746ea82a7000e023c0238023176a00b433d90130b6a00cc33388eb12ee20c40e8898d13720a1416681510f8a1f343b687db0e2e36cc1238e0117562fec1a4817502f20c3411381d703ee05bc0cd85b280670074809868f011e000413a88bb0d1a322a016c08f00460004009800b0d1e021c36f804b01c613ec03581b2804b001c006800113e624c47c98013001600746ea8007011e0004336802d004625fc420827d1376265447981fd0a520b34228828502a21f143e387cd026a043c062876d0f322cc4001802503a627940a581ef048e182c2d080bd02bd00b60478001206609f44dd899508a212a45da80258026002c34780870dbe315c025401d800e007426f8bb911ae1ae47318bb50d1e021c36f804b004a000c6274025811e012c27d800d00263af4005800711ae0aa40bb880b0e2e199c494890b1b8e08c414183490e22050c04b831c803b398c0068d85004a2ed400e866712250076012800d000e00cc6cd807d0122023c009800b059a003400e87870eda199c8174025800e00340478013001619b44dd892911d625dc48589bf0cc20b3409a801d00661e1c6cd876d113626e2011c023011a23aa011c4a9015d007636e8bce800f007401180070022386c44182a7025d001e00080230112004400e801900960034009800b000e198470d8ec31262062c0314007804600442f480071105008e00e80190096373c37180250992137c81a800d011e008c07a40258032012c5298292803b00640258051001a0004009800b0cda249c08890651e1226a44ba8a7f100a1db433081350dc6007407288e9050a00945298cfd073d009600c804b00a225d4000800d124e3c2408890650026002c53f88050eda19b44d48661026a007409f80e50dc6134c68f8006803b00640258051003a135c734401d8dc6006402580510026002c5298fbd1dde269a006c00d0566007400c8fe30096025402889a90cce268460f8006803b0034159802518d2))) (q (q (ReplayFast.packedGroup 6 0x15ec29c809280f33f1403c40658056297c0124037809201bc01f85e10bbe00cc011802f805a12c4025848d024613e412e8691029205dc402880910161ebc3a087c90e2e11bc108837f081e01e40148121006e109c58640218092048c01684f9007e00ec012804304862d643ff80110e9a008c348814900ca00bc2f085df009600840194065824613e429a85bf09e213bc621820701f20052017c049005a00fc603802916b220143d78025005e34da010c049096200fc037806500be2d645278aa5100a029404e87af186a0082018c667006102363538062807319a401c4045898e0e6c635840f107606bc0228057011900be24f8bdf005d025604a8062812f085414340958b3e1a1400c40938142026203bc05d032e0a5c3758077025502463168196811f3eec0dc408d89d614c2045c4eb0a6502262758400810f146404340818a2e021a03ec685022901e614d8220804300840c240778dd201e2000c001016501be00086c080db0004085406b8002063a033c00107b901960008f2080c70004705406180023a5202fc00118f9014600084bc809b000415f404b80022462024c00113bd010e000884c807f00044c2403b800227f201cc00112a500d60008a08806700044cd403180022702017c001094900b600089ae8057000449b4029800223e2013c00113e9009600089ea8047000475d401f8002246447c828f0002277c504896d1a8a23e200ec0011b69006e00080d11bd900660008cd0802700043d34011800237b2006c6e90b31002e394805b0c5e003a003c54d053e08e4196834f159e016c14a4005800221344b689fd01f603dc00d40038002277c4c288f9126e28241428d448003000400880868003006400689f300022794001804b0d0e223a001c019000227940068d5a8003006400389bb0002001400580fd13b2000c254800d13e6114400e846b0782167c0328013003e23cc7988913009600f417284fb160a1f143e187990ea22fcc61c84ef0bfa04da008c019001a27cc3448f870095001e002800b000e006400689f30002001400580fd099209040258a8f0022000c1e085fd13e2009401186091c32279400985ad031a044a012c001000a002c2648241055a29d400680fd00060f0402b805305e6079453c820b037a3d2c2f74023800200141568023083a049a011c001000a002c26482410096006400689f3168e02e402c839d189d00760058001000a0ab400e8023099229d454780110a763924043402380320004002800b01fa09f200ec0190002001400580fd13b100663308667001a000c1e08019036200742f7801f00960004002800b055a19b409a86e714e6096c4df401f8016001400086f305ee04f200ec001000a002c156833b1cf1006600c809f000200140058a8f0cce30a200cc0d70002001400580fd055a199c04f86e7067619a4539806f12162b0419681cb110e007a009c5e5039900360008005001600a45da800100260012005c001000a002c00680190df6012c5898188801b002c000800d1cfe2ed4342800d801a002c000801d0096014401186e702d9008e0258051001600145898e68803b000400282ad0de6090417b8ec9055603ac12a400b801601440258685000a0074000800b00a2012c03680c302e1002e4d4809f0002001400580138032012c5908292801719b44d6800b026a1a344d585fd0055002e00e80050002002c025806d01862e3a005c01d15761a9c00183c11c5626b447489a5105a290c00280130016044424887c50f861824308860f0f3220044d38c7901b63f843c989090bb20dc200ec0a301690016002868f0022220c0028e49000a1a3c0088001022229d4151886e800b0094002801d004639a400183c100023f2465a8026804b00140118025005a012c1498026805b26a411b81b4804b00140118e69135200940258685004f00140118e90804b0004009800b013e1a3465a81a103aa17f44d68c2d02c5008e336802d026a1a14012801d0ad619b40168135000217340258023004e00cc32a4027803a1b442b58ed905c9008e043801d009613ec012856b01c6000c1e080010cda00b409a85cd0046004c00580310066009c76c84510cce00ba019c0010f6e28ac06a4031804a1952017cc55125100b60128882804f021c00e84fb0006004c0058931137627cc03587c31609009600e856b010e000c1e080010026002c2648025002214ec01382a31d0228ec7278a7500961ae427d802d126227cc03584510f862fac2bb88f3028603345658be101e210f402481cf042a032c2b2402d804a027a013c06f048a009626480030782000437385cd0d1a35ac5378cdb00de082c10286690d0a294c4f88d5d0095007600280010cda007401289a513b2132477e81350cd235ac0374025800a000404d8011049e09fc4d4401d82b638fa002c051016a00140ab89d8800b01440258685010e13e4000805100961bcc05a8003002214ec00286c5029a2fc4441400580a203b2001c00500063f0400840038006001409d898a800b000400e86e7000a01bc7c580011ad6134c02f4005803a009401385e90009009e00086e714d6342a012c001003a1b9c00185e3015a00043db806f005601445cf401d8006004400e81090002178c0088a3f00610076001801d1769007e00082a304d204cc592401d802221bc26980010546) (ReplayFast.packedGroup 5 0x3c00d8062800f0004011801d002a001c03880d1003e022c20e8063037616b42d38cfb1a4a054a00fc155023a050419b8062802b015c029808b0029007601180010a3e14846ce8019165e00745f084c50f7a0ee43708a0f090e064c6a3401b837601ea00ac12300c5001e040808700b1001600080230022004c00280630dfe0cb435b800b159e001c03e815319f500160028013803200263428062800b000437f8023004e00240388329000a002c01840059c1a0012004c00108ae00c2002c0010dfe0434002800f046a19443178062800b009c2a780308007004c01a808d01b1000604681350002004c0174001811a04d4342808d026a000400186eb012a009400285df001208e45bd8657175218bc0078011004616fc00d83d28013009401a80090022017401140098096177c016802900ce002401580110b52063400a80228013048c14480090d220522002c08d026a00040168003012a009401a86eb004e00c400285e10472169c32b84191c4d00163488149009200cc25881230dd6008c1968bd5004200a42df86b1111a01dc1388009005500060018095004a023409a86eb003e023409a80050002000c04a80250d0a008c3488b2f00221bac02d80210b7e15743588e9d046a01dc231805507e2025a002c08d026a000c04a80250d0a1bac002853500d601b400f802300432b3c048800f1be603440d680a90939007e59785e1047205142d3401580ee340c5604005811a04d40918049000602540128685006a13ec0088691165e0014398880900461a7c030807705ea0a5c56082cb0c5e054c12940058006023409a86910292048c02484fb0076181c0138095004a010c27784f100fe310c00280f902ca005410381a3003e00ac0308747100a1ffc184816b004606745ea81750096011c182401f804e232c0d68ac10071000e008808d026a02540108685006a00ec30286070046048c02480250d0a00d427d806f007e010c348814902ee2014404876d0f92007c2f088cb010a2b2401580cf1c0e16fc5f084970052000c24f8151050a1efc1868bdb02ba15ea00fc049006a13ec01f814902ee20143a082cf00de009c025801f0056017c552817516be283c01980370052000c0268cf1020100de5658ec717c1007e0258049006a13ec0a4817710161c5c40287990e82097424681c1008a00a400f8051006600f418785c91b3e0482010c08d026a0084017c685006900860088095011a04d401d86070c0a00840158639004a00dc015803b0c0a181c024808d026a048c01684f900de00fc04a80250086008c348814902ee201440487af0f92019401780790052019c0a88b0d08e6)) (q (ReplayFast.packedGroup 2 0x1b841dc801b04de16b42d38017039206b2004c6e9023e0a64005845b0375001e0318001000e116c03a80050046048c374868508ca18b400c81390ca6193c02785e100d2015c00481ff011e283c1dd80890885001e00080070022003e2a68062800f001c008400980ae014c0454007802600240118001000e) (q (ReplayFast.packedGroup 1 0x400280070026004400781c500c61ba400484cd001a06ec00580d1002a1272006c6e900e601d422d862d001a194c32780830bc2014c11d40158376) (ReplayFast.packedGroup 0 0x82018c34680030046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2186578 : (runProg 6 (evenMask 217) (s2186578,get4 s2186578 0) p2186578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h54 h59 h115 h122 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2186578 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1097 70),Z4161,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1903 u69 69),(R u54 Z2758 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3963,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1384,Z2161,(R Z3103 u123 123)⟩,⟨⟨(R Z627 u69 69),Z4033,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1529,Z2335,Z3314⟩,⟨⟨Z868,Z4097,Z868,Z868⟩,Z1695,Z2464,Z3613⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3910,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1153 71),Z1958,Z2812⟩,⟨⟨Z434,Z3979,Z434,Z434⟩,Z1407,Z2224,(R u125 Z3187 125)⟩,⟨⟨(R u70 Z673 70),Z4049,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1549,Z2368,Z3373⟩,⟨⟨Z907,Z4113,Z907,Z907⟩,Z1742,(R u54 Z2560 54),Z3661⟩⟩,⟨⟨⟨Z164,(R Z3927 u115 115),Z164,Z164⟩,Z1214,(R u71 Z2004 71),Z2869⟩,⟨⟨Z474,Z4001,Z474,Z474⟩,Z1428,Z2242,Z3270⟩,⟨⟨Z735,Z4065,Z735,Z735⟩,Z1609,Z2388,Z3434⟩,⟨⟨Z976,Z4129,Z976,Z976⟩,Z1799,Z2653,Z3758⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3947,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1354,Z2054,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z552,Z4017,Z552,Z552⟩,Z1496,Z2266,Z3292⟩,⟨⟨Z787,Z4081,Z787,Z787⟩,Z1628,Z2430,Z3514⟩,⟨⟨Z1019,Z4145,Z1019,Z1019⟩,Z1847,Z2686,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1113 7),Z4165,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1918 6),(R u54 Z2764 54)⟩,⟨⟨(R u1 Z370 1),(R Z3967 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1389,(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u6 Z638 6),Z4037,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,Z2341,Z3320⟩,⟨⟨Z876,Z4101,Z876,Z876⟩,Z1710,Z2470,Z3617⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3915,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1168,(R u7 Z1971 7),Z2819⟩,⟨⟨Z450,Z3984,Z450,Z450⟩,Z1411,Z2228,(R u59 Z3217 59)⟩,⟨⟨(R u70 Z679 70),Z4053,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1565,Z2374,Z3380⟩,⟨⟨Z929,(R Z4117 u115 115),Z929,Z929⟩,Z1746,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3696⟩⟩,⟨⟨⟨Z190,Z3931,Z190,Z190⟩,(R (R Z1292 u25 25) u58 58),Z2017,Z2892⟩,⟨⟨Z503,Z4005,Z503,Z503⟩,(R Z1475 u89 89),Z2252,Z3274⟩,⟨⟨Z749,Z4069,Z749,Z749⟩,Z1613,Z2409,Z3441⟩,⟨⟨Z981,Z4133,Z981,Z981⟩,Z1820,Z2657,Z3762⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3951,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1371 u89 89) u123 123),Z2062,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z565,Z4021,Z565,Z565⟩,Z1508,Z2275,Z3298⟩,⟨⟨(R u1 Z798 1),Z4085,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1637,Z2434,Z3563⟩,⟨⟨(R Z1051 u69 69),Z4149,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1852,Z2690,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1127 7),(R u54 (R u6 Z1925 6) 54),(R u54 Z2768 54)⟩,⟨⟨(R u65 Z396 65),Z3971,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1393,Z2205,(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨(R u6 Z648 6),Z4041,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1538,Z2346,Z3333⟩,⟨⟨Z886,Z4105,Z886,Z886⟩,Z1724,Z2479,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1181,(R u71 Z1991 71),Z2847⟩,⟨⟨Z457,Z3989,Z457,Z457⟩,Z1416,Z2234,(R u125 Z3251 125)⟩,⟨⟨Z709,(R Z4057 u115 115),Z709,Z709⟩,Z1570,Z2379,Z3386⟩,⟨⟨Z951,Z4121,Z951,Z951⟩,Z1754,Z2613,Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3936,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1312,Z2028,(R Z2907 u118 118)⟩,⟨⟨Z519,Z4009,Z519,Z519⟩,Z1486,Z2256,Z3278⟩,⟨⟨Z758,Z4073,Z758,Z758⟩,Z1619,Z2416,Z3477⟩,⟨⟨Z988,Z4137,Z988,Z988⟩,Z1828,Z2662,Z3778⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3955,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1375,(R Z2139 u41 41),(R Z3078 u58 58)⟩,⟨⟨Z578,Z4025,Z578,Z578⟩,Z1513,(R (R Z2299 u41 41) u61 61),Z3302⟩,⟨⟨(R u65 Z830 65),Z4089,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),Z2450,Z3569⟩,⟨⟨(R u6 Z1069 6),(R Z4153 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1863,Z2700,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2806⟩,⟨⟨Z424,Z3975,Z424,Z424⟩,Z1403,(R (R Z2220 u105 105) u123 123),(R u125 Z3155 125)⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1544,Z2359,Z3341⟩,⟨⟨Z896,Z4109,Z896,Z896⟩,Z1731,Z2485,Z3654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3923,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1207,(R u71 Z1999 71),Z2859⟩,⟨⟨Z466,Z3997,Z466,Z466⟩,Z1420,Z2238,Z3264⟩,⟨⟨(R u71 Z723 71),Z4061,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1581,Z2384,Z3424⟩,⟨⟨Z972,Z4125,Z972,Z972⟩,(R Z1795 u115 115),Z2649,Z3735⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3943,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1320 u89 89) u122 122),Z2042,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z528,Z4013,Z528,Z528⟩,Z1491,Z2261,Z3282⟩,⟨⟨Z772,Z4077,Z772,Z772⟩,Z1623,Z2421,Z3498⟩,⟨⟨Z1001,(R Z4141 u115 115),Z1001,Z1001⟩,Z1836,Z2666,Z3784⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3959,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1379,(R Z2143 u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z596,Z4029,Z596,Z596⟩,Z1522,Z2330,Z3307⟩,⟨⟨Z854,Z4093,Z854,Z854⟩,(R u65 Z1673 65),Z2460,Z3591⟩,⟨⟨(R u54 (R u6 Z1077 6) 54),(R Z4157 u115 115),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1879,(R (R Z2749 u113 113) u118 118),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1100 70),Z4162,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1905,(R u54 Z2759 54)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3964,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1386,(R (R Z2164 u105 105) u122 122),(R Z3104 u122 122)⟩,⟨⟨(R Z628 u69 69),Z4034,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1530,Z2336,Z3317⟩,⟨⟨Z870,Z4098,Z870,Z870⟩,Z1701,Z2466,Z3614⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1155 71),(R u7 Z1962 7),Z2813⟩,⟨⟨Z437,Z3980,Z437,Z437⟩,Z1408,Z2225,Z3200⟩,⟨⟨(R u70 Z674 70),Z4050,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1550,Z2369,Z3375⟩,⟨⟨Z911,Z4114,Z911,Z911⟩,Z1743,(R (R Z2565 u49 49) u58 58),Z3670⟩⟩,⟨⟨⟨Z187,(R Z3928 u115 115),Z187,Z187⟩,Z1269,Z2005,Z2878⟩,⟨⟨Z478,Z4002,Z478,Z478⟩,(R (R Z1450 u25 25) u61 61),Z2243,Z3271⟩,⟨⟨Z739,Z4066,Z739,Z739⟩,Z1610,Z2392,Z3436⟩,⟨⟨Z977,Z4130,Z977,Z977⟩,Z1811,Z2654,Z3759⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3948,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1356,Z2059,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z553,Z4018,Z553,Z553⟩,Z1497,Z2268,Z3295⟩,⟨⟨Z789,Z4082,Z789,Z789⟩,Z1634,Z2431,Z3515⟩,⟨⟨Z1022,Z4146,Z1022,Z1022⟩,Z1849,Z2687,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1118 7),Z4166,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1920 6),(R u54 Z2765 54)⟩,⟨⟨(R u1 Z373 1),(R Z3968 u115 115),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1390,(R Z2169 u122 122),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u6 Z641 6),Z4038,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1535,Z2342,Z3321⟩,⟨⟨Z878,Z4102,Z878,Z878⟩,Z1716,Z2471,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3916,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1172,(R u7 Z1973 7),Z2834⟩,⟨⟨Z451,Z3985,Z451,Z451⟩,Z1412,Z2229,(R Z3235 u61 61)⟩,⟨⟨(R u7 Z691 7),Z4054,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1566,Z2376,Z3382⟩,⟨⟨Z935,Z4118,Z935,Z935⟩,Z1749,(R (R Z2591 u113 113) u122 122),Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3932,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1293 u25 25) u58 58),Z2019,Z2895⟩,⟨⟨Z506,Z4006,Z506,Z506⟩,Z1481,Z2253,Z3275⟩,⟨⟨Z751,Z4070,Z751,Z751⟩,Z1614,Z2413,Z3446⟩,⟨⟨Z984,(R Z4134 u115 115),Z984,Z984⟩,Z1823,Z2659,Z3763⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3952,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1372 u89 89) u123 123),Z2117,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z566,Z4022,Z566,Z566⟩,Z1509,Z2276,Z3299⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4086,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1638,Z2435,Z3564⟩,⟨⟨(R Z1053 u69 69),Z4150,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1854,Z2691,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3886,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1130 7),(R u70 Z1935 70),(R u54 Z2770 54)⟩,⟨⟨(R u65 Z405 65),Z3972,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1394,Z2214,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u6 Z650 6),(R Z4042 u115 115),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1539,Z2348,Z3335⟩,⟨⟨Z889,Z4106,Z889,Z889⟩,Z1725,Z2482,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1186,(R u71 Z1993 71),(R Z2855 u115 115)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,Z1417,Z2235,(R u125 Z3252 125)⟩,⟨⟨(R u71 Z717 71),Z4058,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1573,Z2380,Z3408⟩,⟨⟨Z963,Z4122,Z963,Z963⟩,Z1774,(R Z2617 u49 49),Z3713⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3937,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1317 u89 89) u122 122),Z2034,(R Z2909 u118 118)⟩,⟨⟨Z521,Z4010,Z521,Z521⟩,Z1487,Z2257,Z3279⟩,⟨⟨Z768,Z4074,Z768,Z768⟩,Z1620,Z2418,Z3481⟩,⟨⟨Z990,Z4138,Z990,Z990⟩,Z1830,Z2663,Z3780⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3956,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1376,(R (R Z2140 u41 41) u58 58),Z3095⟩,⟨⟨Z579,(R Z4026 u115 115),Z579,Z579⟩,Z1518,(R (R Z2301 u41 41) u61 61),Z3303⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4090,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1647 1),Z2456,Z3570⟩,⟨⟨(R u54 (R u6 Z1073 6) 54),(R Z4154 u115 115),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1866,(R u54 Z2703 54),Z3859⟩⟩⟩,⟨⟨⟨⟨Z35,Z3906,Z35,Z35⟩,(R u71 Z1146 71),(R u70 Z1946 70),Z2807⟩,⟨⟨Z425,Z3976,Z425,Z425⟩,Z1404,(R Z2221 u123 123),Z3158⟩,⟨⟨(R u70 Z664 70),Z4046,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1545,Z2361,Z3351⟩,⟨⟨Z898,Z4110,Z898,Z898⟩,Z1733,Z2486,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1210,(R u71 Z2000 71),(R u54 Z2861 54)⟩,⟨⟨Z468,Z3998,Z468,Z468⟩,Z1421,Z2239,Z3266⟩,⟨⟨(R u71 Z729 71),Z4062,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1584,Z2385,Z3425⟩,⟨⟨Z973,(R Z4126 u115 115),Z973,Z973⟩,(R Z1796 u115 115),Z2650,Z3737⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3944,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1321 u122 122),Z2045,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z548,Z4014,Z548,Z548⟩,Z1492,Z2262,Z3283⟩,⟨⟨Z775,Z4078,Z775,Z775⟩,Z1624,Z2425,Z3509⟩,⟨⟨Z1002,Z4142,Z1002,Z1002⟩,Z1837,Z2667,Z3787⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3960,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1380,Z2154,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,Z1523,Z2332,Z3308⟩,⟨⟨Z856,Z4094,Z856,Z856⟩,(R u65 Z1679 65),Z2461,Z3596⟩,⟨⟨(R u70 Z1086 70),Z4158,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1890,(R u54 Z2754 54),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1105 u118 118),Z4163,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u6 Z1912 6),(R u54 Z2761 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3965,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1387,(R (R Z2166 u105 105) u122 122),(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨(R Z630 u69 69),Z4035,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1531,Z2339,Z3318⟩,⟨⟨Z873,Z4099,Z873,Z873⟩,Z1704,Z2467,Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3912,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1156 71),(R u7 Z1965 7),Z2815⟩,⟨⟨Z440,Z3981,Z440,Z440⟩,Z1409,Z2226,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u70 Z676 70),Z4051,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1559,Z2371,Z3376⟩,⟨⟨Z921,Z4115,Z921,Z921⟩,Z1744,Z2583,Z3690⟩⟩,⟨⟨⟨Z188,Z3929,Z188,Z188⟩,(R Z1290 u25 25),Z2011,Z2884⟩,⟨⟨Z481,(R Z4003 u115 115),Z481,Z481⟩,(R (R Z1451 u25 25) u61 61),Z2250,Z3272⟩,⟨⟨Z745,Z4067,Z745,Z745⟩,Z1611,Z2394,Z3437⟩,⟨⟨Z979,Z4131,Z979,Z979⟩,Z1812,Z2655,Z3760⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3949,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1365,Z2060,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z557,Z4019,Z557,Z557⟩,Z1500,Z2269,Z3296⟩,⟨⟨Z792,Z4083,Z792,Z792⟩,Z1635,Z2432,Z3524⟩,⟨⟨(R Z1027 u5 5),(R Z4147 u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1850,Z2688,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1122 7),Z4167,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u54 (R u6 Z1921 6) 54),(R u54 Z2766 54)⟩,⟨⟨(R u1 Z379 1),Z3969,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1391,Z2170,(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨(R u6 Z642 6),Z4039,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1536,Z2343,Z3323⟩,⟨⟨Z880,Z4103,Z880,Z880⟩,Z1718,Z2474,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3917,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1174,(R u7 Z1976 7),Z2840⟩,⟨⟨Z453,Z3986,Z453,Z453⟩,Z1414,Z2230,(R u125 Z3240 125)⟩,⟨⟨(R u7 Z704 7),Z4055,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1567,Z2377,Z3384⟩,⟨⟨(R Z947 u115 115),Z4119,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1751,(R (R (R Z2592 u113 113) u118 118) u122 122),Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3933,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1294 u25 25) u58 58),Z2022,Z2904⟩,⟨⟨Z510,Z4007,Z510,Z510⟩,Z1482,Z2254,Z3276⟩,⟨⟨Z752,(R Z4071 u115 115),Z752,Z752⟩,Z1615,Z2414,Z3462⟩,⟨⟨Z986,Z4135,Z986,Z986⟩,Z1824,Z2660,Z3764⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3953,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1373 u123 123),Z2132,Z3052⟩,⟨⟨Z574,Z4023,Z574,Z574⟩,Z1510,Z2280,Z3300⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1639,Z2443,Z3566⟩,⟨⟨(R u6 Z1063 6),Z4151,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1857,Z2693,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1139 71),(R u70 Z1938 70),(R u54 Z2771 54)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3973,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1395,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u6 Z651 6),Z4043,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1541,Z2356,Z3337⟩,⟨⟨Z892,(R Z4107 u115 115),Z892,Z892⟩,Z1727,Z2483,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1198,(R u71 Z1994 71),(R Z2857 u115 115)⟩,⟨⟨Z460,Z3993,Z460,Z460⟩,Z1418,Z2236,(R u125 Z3253 125)⟩,⟨⟨(R u71 Z720 71),Z4059,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1578,Z2382,Z3415⟩,⟨⟨Z964,Z4123,Z964,Z964⟩,Z1777,Z2647,Z3715⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3938,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1318 u89 89) u122 122),Z2035,Z2910⟩,⟨⟨Z522,Z4011,Z522,Z522⟩,Z1488,Z2258,Z3280⟩,⟨⟨Z769,Z4075,Z769,Z769⟩,Z1621,Z2419,Z3488⟩,⟨⟨Z994,Z4139,Z994,Z994⟩,Z1831,Z2664,Z3782⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3957,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1377,(R (R Z2141 u41 41) u58 58),Z3096⟩,⟨⟨Z580,Z4027,Z580,Z580⟩,Z1519,(R Z2324 u105 105),Z3304⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,(R u1 Z1653 1),Z2458,Z3574⟩,⟨⟨(R u6 Z1074 6),(R Z4155 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1869,(R u54 Z2710 54),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3907,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2808⟩,⟨⟨Z431,Z3977,Z431,Z431⟩,Z1405,(R (R Z2222 u105 105) u123 123),(R u54 Z3172 54)⟩,⟨⟨(R u70 Z668 70),Z4047,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1546,Z2366,Z3353⟩,⟨⟨Z902,Z4111,Z902,Z902⟩,Z1736,Z2487,Z3658⟩⟩,⟨⟨⟨Z161,Z3925,Z161,Z161⟩,Z1212,(R u71 Z2002 71),(R u54 Z2862 54)⟩,⟨⟨Z469,Z3999,Z469,Z469⟩,Z1422,Z2240,Z3267⟩,⟨⟨(R u71 Z730 71),Z4063,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1587,Z2386,Z3427⟩,⟨⟨Z974,Z4127,Z974,Z974⟩,(R Z1797 u115 115),Z2651,Z3739⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3945,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1322,Z2049,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z550,Z4015,Z550,Z550⟩,Z1493,Z2263,Z3284⟩,⟨⟨Z784,Z4079,Z784,Z784⟩,Z1625,Z2427,Z3510⟩,⟨⟨Z1003,Z4143,Z1003,Z1003⟩,Z1839,Z2684,Z3789⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3961,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1381,Z2156,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4031,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1525,Z2333,Z3309⟩,⟨⟨Z858,Z4095,Z858,Z858⟩,(R (R Z1687 u105 105) u113 113),Z2462,Z3602⟩,⟨⟨(R u70 Z1089 70),Z4159,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),(R u54 Z2755 54),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1110,Z4164,Z1110,Z1110⟩,(R u54 (R u6 Z1915 6) 54),(R u54 Z2762 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3966,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1388,(R (R Z2167 u105 105) u122 122),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u6 Z635 6),Z4036,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1532,Z2340,Z3319⟩,⟨⟨Z875,Z4100,Z875,Z875⟩,Z1707,Z2469,Z3616⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3914,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1163,(R u7 Z1967 7),Z2817⟩,⟨⟨Z443,Z3983,Z443,Z443⟩,Z1410,Z2227,Z3211⟩,⟨⟨(R u70 Z677 70),Z4052,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1561,Z2372,Z3378⟩,⟨⟨Z926,Z4116,Z926,Z926⟩,Z1745,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3692⟩⟩,⟨⟨⟨Z189,Z3930,Z189,Z189⟩,(R (R Z1291 u25 25) u58 58),Z2016,Z2891⟩,⟨⟨Z500,(R Z4004 u115 115),Z500,Z500⟩,(R (R Z1453 u25 25) u61 61),Z2251,Z3273⟩,⟨⟨Z746,Z4068,Z746,Z746⟩,Z1612,Z2395,Z3439⟩,⟨⟨Z980,Z4132,Z980,Z980⟩,Z1818,Z2656,Z3761⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3950,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1370 u89 89) u123 123),Z2061,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z559,Z4020,Z559,Z559⟩,Z1502,Z2271,Z3297⟩,⟨⟨(R u1 Z795 1),(R Z4084 u115 115),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1636,Z2433,Z3550⟩,⟨⟨Z1037,Z4148,Z1037,Z1037⟩,Z1851,Z2689,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1124 7),(R u6 Z1923 6),(R u54 Z2767 54)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3970,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1392,Z2203,(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨(R u6 Z647 6),Z4040,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1537,Z2345,Z3331⟩,⟨⟨Z882,Z4104,Z882,Z882⟩,Z1722,Z2475,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3918,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1178,(R u71 Z1988 71),Z2841⟩,⟨⟨Z454,Z3987,Z454,Z454⟩,Z1415,Z2232,Z3247⟩,⟨⟨(R u7 Z706 7),Z4056,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1569,Z2378,Z3385⟩,⟨⟨(R Z950 u115 115),Z4120,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1752,(R (R Z2593 u118 118) u122 122),Z3710⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3934,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1307,Z2025,(R Z2906 u118 118)⟩,⟨⟨Z516,Z4008,Z516,Z516⟩,Z1485,Z2255,Z3277⟩,⟨⟨Z755,Z4072,Z755,Z755⟩,Z1616,Z2415,Z3467⟩,⟨⟨Z987,Z4136,Z987,Z987⟩,Z1825,Z2661,Z3776⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3954,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2138 u41 41) u58 58),(R u59 Z3058 59)⟩,⟨⟨Z577,Z4024,Z577,Z577⟩,Z1512,(R (R Z2297 u41 41) u61 61),Z3301⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1640,Z2445,Z3568⟩,⟨⟨(R u54 (R u6 Z1067 6) 54),Z4152,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1860,(R Z2696 u115 115),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1142 71),(R u70 Z1940 70),(R u54 Z2776 54)⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,Z1402,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u6 Z653 6),Z4044,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1543,Z2357,Z3339⟩,⟨⟨Z894,Z4108,Z894,Z894⟩,Z1730,Z2484,Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1204,(R u71 Z1997 71),(R Z2858 u115 115)⟩,⟨⟨Z463,Z3995,Z463,Z463⟩,Z1419,Z2237,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z721 71),Z4060,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1579,Z2383,Z3417⟩,⟨⟨Z970,Z4124,Z970,Z970⟩,Z1783,Z2648,Z3733⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3941,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1319 u89 89) u122 122),Z2040,(R Z2911 u118 118)⟩,⟨⟨Z527,Z4012,Z527,Z527⟩,Z1490,Z2259,Z3281⟩,⟨⟨Z771,Z4076,Z771,Z771⟩,Z1622,Z2420,Z3495⟩,⟨⟨Z998,Z4140,Z998,Z998⟩,Z1835,Z2665,Z3783⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3958,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1378,(R (R Z2142 u41 41) u58 58),Z3098⟩,⟨⟨Z590,Z4028,Z590,Z590⟩,Z1520,Z2329,Z3305⟩,⟨⟨Z847,Z4092,Z847,Z847⟩,(R u65 Z1670 65),Z2459,Z3589⟩,⟨⟨(R u54 (R u6 Z1076 6) 54),(R Z4156 u115 115),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1875 u5 5),(R (R Z2726 u49 49) u61 61),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3908,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1152 71),(R Z1952 u118 118),Z2811⟩,⟨⟨Z433,Z3978,Z433,Z433⟩,Z1406,Z2223,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨(R u70 Z670 70),Z4048,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1547,Z2367,Z3372⟩,⟨⟨Z905,Z4112,Z905,Z905⟩,Z1741,Z2541,Z3660⟩⟩,⟨⟨⟨Z162,Z3926,Z162,Z162⟩,Z1213,(R u71 Z2003 71),(R u54 Z2863 54)⟩,⟨⟨Z472,Z4000,Z472,Z472⟩,Z1427,Z2241,Z3268⟩,⟨⟨(R u71 Z732 71),Z4064,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1597,Z2387,Z3433⟩,⟨⟨Z975,Z4128,Z975,Z975⟩,(R Z1798 u115 115),Z2652,Z3756⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3946,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1343 u25 25),Z2051,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z551,Z4016,Z551,Z551⟩,Z1494,Z2265,Z3291⟩,⟨⟨Z786,Z4080,Z786,Z786⟩,Z1627,Z2429,Z3512⟩,⟨⟨Z1013,Z4144,Z1013,Z1013⟩,Z1841,Z2685,Z3803⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3962,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1383,Z2158,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4032,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1526,Z2334,Z3310⟩,⟨⟨Z860,(R Z4096 u115 115),Z860,Z860⟩,Z1693,Z2463,Z3608⟩,⟨⟨(R u70 Z1095 70),Z4160,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1902 u69 69),(R u54 Z2756 54),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2186578 ok2186578)
