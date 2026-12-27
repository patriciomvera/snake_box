import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2311899 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 56630687899719) (lf 436900847076180000)) (node (node (lf 10256777031044749778962) (lf 109963645616186) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11216124835161333678124) (lf 5167996997) (lf 132506789159081)) (node (lf 12684861595) (lf 4362543129) (lf 679955) (lf 140203773485231)) (node (lf 3020202019) (lf 96114251527134608588390430) (lf 122060556427466) (lf 4686022498755334094910))) (node (node (node (lf 13423149193) (lf 3195211) (lf 13423149193) (lf 13423149193)) (lf 4094042157) (lf 963883583378350274) (lf 6913024067)) (node (node (lf 18143619768329) (lf 1572928) (lf 18143619768329) (lf 18143619768329)) (lf 417827) (lf 15906611405) (lf 129758144315562)) (node (lf 4228112407) (lf 67624193450027) (lf 4353854988144777773078) (lf 141303419363565)) (node (lf 56628540203047) (lf 140200551833775) (lf 123160135155916) (lf 141304291655872))) (node (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 110514274869385) (lf 61029808136231)) (node (node (lf 1269787) (lf 1785946) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 13893198023) (lf 69826572574827)) (node (lf 53330676293661) (lf 35738222026797) (lf 5973401673) (lf 974899)) (node (lf 1035927981531660455) (lf 7121298999747529801888) (lf 52232909938719) (lf 3260685))) (node (node (node (lf 237589) (lf 139648178307096) (lf 237589) (lf 237589)) (lf 12819226795) (lf 113813212455107) (lf 7047274569)) (node (lf 837756402579759250) (lf 3825655849) (lf 12396644407632502292552) (lf 110621361578709332567638062)) (node (lf 1008911880453079192) (lf 35738356244511) (lf 123159866687688) (lf 7986798647)) (node (lf 6789194545579406164104) (lf 13624729795) (lf 140202833862815) (lf 3178785)))) (node (node (node (node (lf 1335443) (lf 3162431) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 12027736546106405347394) (lf 141302345474265)) (node (node (lf 118207768879251) (lf 126456320278586) (lf 118207768879251) (lf 118207768879251)) (lf 106114751783081) (lf 7315529805) (lf 58830516477995)) (node (lf 14832378013) (lf 101717107875993) (lf 6107586627) (lf 9372026984762366017710)) (node (lf 11342749859) (lf 106115691405471) (lf 122060489179290) (lf 140754603065566))) (node (node (node (lf 1417373) (lf 3211601) (lf 1417373) (lf 1417373)) (lf 7315365933) (lf 1646665) (lf 13060772241828601151522)) (node (node (lf 3246879176145877762056) (lf 126457259802696) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3691405331) (lf 5436465223) (lf 62129722712109)) (node (lf 12819112095) (lf 4501275802401721630746) (lf 122060287959238) (lf 141303419347177)) (node (lf 96218610196643) (lf 1581121) (lf 1826911) (lf 3195139))) (node (node (node (lf 3025491222364862709779) (lf 3252619) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449485359) (lf 8560262142083443769540) (lf 4353927054535982366758)) (node (node (lf 10404224882845128286226) (lf 139653010145376) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4353683833214512447510) (lf 16040714439) (lf 62129856897103)) (node (lf 10625756967207516225564) (lf 4362575917) (lf 6510288921) (lf 811091)) (node (lf 26940786647049) (lf 9445602264933327044768) (lf 69825364418591) (lf 3211535))) (node (node (node (lf 10470228117) (lf 109962437656616) (lf 10470228117) (lf 10470228117)) (lf 16040583343) (lf 129206375243971) (lf 7584161833)) (node (lf 2214830107) (lf 35737953558553) (lf 123709085573321) (lf 140203907735787)) (node (lf 6644080675) (lf 69823350956087) (lf 1794139) (lf 8523833403)) (node (lf 8560118009301034123400) (lf 5167947843) (lf 140202699612367) (lf 3178789)))) (node (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (lf 1053937981860438178) (lf 127007083520195) (lf 141302345441489)) (node (node (lf 100615985488019) (lf 139650460008506) (lf 100615985488019) (lf 100615985488019)) (lf 132503030833321) (lf 14027432139) (lf 4501501009324950503466)) (node (lf 8117414157133615939732) (lf 101717040758936) (lf 50583441129492) (lf 1974385)) (node (lf 1368103) (lf 140200686117047) (lf 53332555816989) (lf 1153061708313116862))) (node (node (node (lf 647215) (lf 3342685) (lf 647215) (lf 647215)) (lf 15906218155) (lf 44535120453641) (lf 1941669)) (node (node (lf 119309428007063) (lf 139651399532616) (lf 119309428007063) (lf 119309428007063)) (lf 32989107339300) (lf 7449731147) (lf 132507057873069)) (node (lf 12819095703) (lf 105015911211163) (lf 122060220711062) (lf 9445818464107210014928)) (node (lf 127005338443943) (lf 292768064666533920) (lf 53332690034719) (lf 3293443))) (node (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 8560262142083443769480) (lf 130857454854342)) (node (node (lf 120407194837147) (lf 139653412798566) (lf 120407194837147) (lf 120407194837147)) (lf 105015642742935) (lf 53331750412365) (lf 69826438324327)) (node (lf 123705863954585) (lf 106115557187741) (lf 6510288969) (lf 1040503)) (node (lf 3837174995301750325256) (lf 5033730115) (lf 123710025195735) (lf 3326223))) (node (node (node (lf 47830433718291) (lf 139649252048936) (lf 47830433718291) (lf 47830433718291)) (lf 62125695688745) (lf 129207314800843) (lf 15638257865)) (node (lf 2214830101) (lf 3825655833) (lf 132506252353737) (lf 132507192058063)) (node (lf 6644129827) (lf 34638576148511) (lf 3468402267056396386330) (lf 2089087)) (node (lf 58826892337187) (lf 13758931139) (lf 8265145767599913156766) (lf 3211559)))) (node (node (node (node (lf 145140367032329) (lf 3162439) (lf 145140367032329) (lf 145140367032329)) (lf 3020251173) (lf 118211393151171) (lf 9445746397716005126304)) (node (node (lf 819742003801809042) (lf 123158187999296) (lf 819742003801809042) (lf 819742003801809042)) (lf 1080961229026328744) (lf 14027432133) (lf 131407411765419)) (node (lf 6375612447) (lf 34638710399003) (lf 52232641470535) (lf 508967238280806448)) (node (lf 56628003282983) (lf 105015911309471) (lf 6510321693) (lf 141304358772929))) (node (node (node (lf 1695919) (lf 3195235) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 3837319128084159971336) (lf 1892455)) (node (node (lf 7969822190145161576596) (lf 128657222615126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 32989107224596) (lf 14027448523) (lf 16175177901)) (node (lf 1318945) (lf 103366643761306) (lf 729175) (lf 9445818464106941382832)) (node (lf 127005875298467) (lf 106115557171377) (lf 69825498701903) (lf 3227913))) (node (node (node (lf 172051) (lf 117657945423896) (lf 172051) (lf 172051)) (lf 11879702695) (lf 58829979639883) (lf 130857387475110)) (node (node (lf 102815008776339) (lf 1966192) (lf 102815008776339) (lf 102815008776339)) (lf 855785096552431766) (lf 53331750395977) (lf 69826438324271)) (node (lf 123708011454621) (lf 105565801250972) (lf 123709622509769) (lf 8523800679)) (node (lf 92919941079177) (lf 5570617411) (lf 123710025162959) (lf 3277079))) (node (node (node (lf 30238650327059) (lf 128655075131446) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446957) (lf 1053962173398221003) (lf 128108608430249)) (node (lf 6241361941) (lf 3825541145) (lf 1080987069898670280) (lf 140203773485287)) (node (lf 11476983971) (lf 69823216672815) (lf 122610379350219) (lf 572024230805094462)) (node (lf 10994520702001000833058) (lf 47833655337027) (lf 53332690051105) (lf 3244331))))) (node (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 56630687883331) (lf 436900846807679008)) (node (node (lf 10256777044239291965458) (lf 117660227125306) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 11216124835161333661736) (lf 7315497035) (lf 1080992019110232232)) (node (lf 14832345243) (lf 3825541145) (lf 6107619411) (lf 140203773452495)) (node (lf 3020234789) (lf 96114251522628260181950494) (lf 999920078253801626) (lf 141304358887647))) (node (node (node (lf 368669) (lf 3244363) (lf 368669) (lf 368669)) (lf 7315267629) (lf 1035941177416278210) (lf 6913024035)) (node (node (lf 3246879176145877778452) (lf 139650862661696) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 417811) (lf 8707854109071898132676) (lf 130857655943338)) (node (lf 6375596055) (lf 2287666513556575436826) (lf 4353827965996922093590) (lf 132507192107217)) (node (lf 10846928735012546469922) (lf 140200551833759) (lf 123160135155868) (lf 141303352131776))) (node (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 3288719403) (lf 114912455614601) (lf 4353927054535982596166)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 14966972619) (lf 62129856929871)) (node (lf 53330676293657) (lf 35738222026781) (lf 5973401625) (lf 1007715)) (node (lf 1035927981531652258) (lf 9445602264933595545776) (lf 69825364451407) (lf 3293453))) (node (node (node (lf 86321931657363) (lf 100066832859176) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 120410416455883) (lf 7047274537)) (node (lf 981871590655615122) (lf 3825655833) (lf 12396716465226540220488) (lf 110621361578709332299202606)) (node (lf 1335331) (lf 69823350956091) (lf 123159866687640) (lf 7986667575)) (node (lf 8560118009301034123428) (lf 111063963566275) (lf 122610245099727) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3277119) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 12027736550504854511682) (lf 123709890961569)) (node (node (lf 100615985504407) (lf 128655343566906) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849705) (lf 6241755205) (lf 4501501009324950700106)) (node (lf 12684861589) (lf 106115288604825) (lf 6241804309) (lf 8855513644349823500462)) (node (lf 11611185315) (lf 140200686117051) (lf 1810525) (lf 140754603065534))) (node (node (node (lf 1679517) (lf 3342673) (lf 1679517) (lf 1679517)) (lf 11879686315) (lf 44535120453701) (lf 1941737)) (node (node (lf 101715631349911) (lf 128656283091016) (lf 101715631349911) (lf 101715631349911)) (lf 3959840803) (lf 6376005711) (lf 1639370194860736556)) (node (lf 10671579287) (lf 4501284809600976371738) (lf 122060287959190) (lf 141303419347121)) (node (lf 100616656707747) (lf 35738356260913) (lf 53332690034775) (lf 3219847))) (node (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 7969930299079227113608) (lf 4353927053985891008550)) (node (node (lf 10404368998033204142098) (lf 128658296356966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4353710855362368028694) (lf 16040845519) (lf 62129856897071)) (node (lf 88521357631641) (lf 4362575901) (lf 729161) (lf 811059)) (node (lf 2066251531580122365960) (lf 9445602263833815416992) (lf 105784551419033653416149022) (lf 3244303))) (node (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 8781505959783715651750) (lf 129207314784459) (lf 62129453998121)) (node (lf 1946378261) (lf 4362543159) (lf 132506252353743) (lf 132507192090831)) (node (lf 2886000675) (lf 69823350956079) (lf 67626341212251) (lf 8255266907)) (node (lf 8560118009301034107016) (lf 5167980613) (lf 140202699612319) (lf 3227941)))) (node (node (node (node (lf 40134926082057) (lf 3195205) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064430763) (lf 118211393167559) (lf 9445746397716005191888)) (node (node (lf 118208171532435) (lf 109964048269376) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607917) (lf 13758980293) (lf 4501501008774590709802)) (node (lf 1302559) (lf 105565532782744) (lf 48384015106068) (lf 62129856716849)) (node (lf 30239321546787) (lf 140200686117039) (lf 6241869901) (lf 140203706269886))) (node (node (node (lf 148439304618014) (lf 3277151) (lf 148439304618014) (lf 148439304618014)) (lf 11879686309) (lf 44535120437257) (lf 15906414757)) (node (node (lf 119309428007061) (lf 119861129461846) (lf 119309428007061) (lf 119309428007061)) (lf 32989107339284) (lf 6375989319) (lf 15906726093)) (node (lf 14966579351) (lf 104466222637226) (lf 1777753) (lf 9445818464107210014896)) (node (lf 127005875314855) (lf 292768064398032928) (lf 53332690001999) (lf 3326211))) (node (node (node (lf 1677893651) (lf 102264782405656) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 8560262142083443753096) (lf 130857454854310)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 53331750412361) (lf 61030076833871)) (node (lf 123708011454623) (lf 105565801365676) (lf 53332287234073) (lf 974951)) (node (lf 3837174995301750308872) (lf 5570601027) (lf 123710025195727) (lf 3162391))) (node (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446959) (lf 129207314768067) (lf 15638257833)) (node (lf 4093911069) (lf 4362543145) (lf 1008921229322191048) (lf 132507192058031)) (node (lf 3615787041520735256611) (lf 69823216705591) (lf 4501428942933745877018) (lf 69827243532351)) (node (lf 58827831877675) (lf 13758963909) (lf 9371954918370892693662) (lf 3227943)))) (node (node (node (node (lf 110512261243017) (lf 3211591) (lf 110512261243017) (lf 110512261243017)) (lf 4094009387) (lf 127007486173379) (lf 9445746397715736690848)) (node (node (lf 963857191877664914) (lf 126456722931776) (lf 963857191877664914) (lf 963857191877664914)) (lf 1080969475564880044) (lf 14832771277) (lf 130857723322570)) (node (lf 2080595991) (lf 67624193466427) (lf 47834326425623) (lf 508967238012370992)) (node (lf 56628540153895) (lf 140200551866551) (lf 12839366271999406604316) (lf 141303419248833))) (node (node (node (lf 13825851550) (lf 3309923) (lf 13825851550) (lf 13825851550)) (lf 15906218149) (lf 3837319128084159954952) (lf 61029808365639)) (node (node (lf 7969822186296669536392) (lf 131955757547606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499191) (lf 14027448519) (lf 1080994218401956012)) (node (lf 35736342749209) (lf 104466155389082) (lf 5973401625) (lf 9445818463007429755056)) (node (lf 127005875364007) (lf 141300197728441) (lf 69825498701855) (lf 3178765))) (node (node (node (lf 1946361877) (lf 126454038577176) (lf 1946361877) (lf 1946361877)) (lf 12819243183) (lf 58829979607107) (lf 1908841)) (node (node (lf 120407194820755) (lf 2080894) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 62127843418185) (lf 69826438291535)) (node (lf 123708011454617) (lf 1564735) (lf 123709622509721) (lf 8523800663)) (node (lf 101716705222823) (lf 6644359235) (lf 140202833862871) (lf 3195163))) (node (node (node (lf 47832446984211) (lf 1490998) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446953) (lf 1053962173398212802) (lf 16175145161)) (node (lf 6241624093) (lf 466985) (lf 712787) (lf 131407411994831)) (node (lf 93469629776035) (lf 69823216672799) (lf 122610379350171) (lf 572024230804963390)) (node (lf 10994736874783114616866) (lf 56629748359235) (lf 53332690018385) (lf 3309867))))) (node (node (node (node (node (lf 548899) (lf 3195197) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 56630687948871) (lf 436899747296051232)) (node (node (lf 87421443301523) (lf 119859250413626) (lf 87421443301523) (lf 87421443301523)) (lf 106114751783085) (lf 5436448837) (lf 1925227)) (node (lf 10805813397) (lf 106115288719529) (lf 5839151171) (lf 140203773452463)) (node (lf 1315075283132653602) (lf 106115691405495) (lf 122060556427418) (lf 141304358887615))) (node (node (node (lf 630829) (lf 3342667) (lf 630829) (lf 630829)) (lf 4094009381) (lf 1035945575865450695) (lf 7181459523)) (node (node (lf 3246879172297385738248) (lf 117661166649416) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3959873587) (lf 1695823) (lf 1941613)) (node (lf 6375858207) (lf 4501284810151336230954) (lf 4353854988144777674774) (lf 132507192107185)) (node (lf 10847144907794660253730) (lf 7084410014100092207262) (lf 121510666272924) (lf 3162371))) (node (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (lf 3288719399) (lf 128107668906183) (lf 4353927054535982596134)) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (lf 4353710855362368127014) (lf 16040714443) (lf 62129856929839)) (node (lf 10625612834976808796184) (lf 4094124077) (lf 6510288969) (lf 1007699)) (node (lf 1384489) (lf 9445602264933595545760) (lf 69825364451359) (lf 3326221))) (node (node (node (lf 10201768082) (lf 102265856147496) (lf 10201768082) (lf 10201768082)) (lf 12819226791) (lf 129206509478091) (lf 57731273269289)) (node (lf 981886983952621714) (lf 466999) (lf 12396716473473078771788) (lf 110621361574202983892762670)) (node (lf 2617548835) (lf 35738356211759) (lf 119311374549144) (lf 8523833451)) (node (lf 8560081976655523119240) (lf 1613893) (lf 140202699612375) (lf 3244321)))) (node (node (node (node (lf 1597603) (lf 3309887) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 113812943986883) (lf 141302345474257)) (node (node (lf 118208171548823) (lf 131953878499386) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607919) (lf 7315497029) (lf 4501501009324950700074)) (node (lf 14832345237) (lf 105565532897448) (lf 6241689621) (lf 9372026984762097385646)) (node (lf 11611218085) (lf 106115691372719) (lf 6510321755) (lf 140754602934462))) (node (node (node (lf 1679533) (lf 3195229) (lf 1679533) (lf 1679533)) (lf 11611234469) (lf 40136939708425) (lf 1908933)) (node (node (lf 119307817394327) (lf 131954818023496) (lf 119307817394327) (lf 119307817394327)) (lf 3959840787) (lf 7449747535) (lf 16175177963)) (node (lf 12819095707) (lf 105016045559979) (lf 118761685827734) (lf 132507057660081)) (node (lf 127004935774371) (lf 35738356162593) (lf 53332690034767) (lf 3227907))) (node (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 8560226109437932765320) (lf 131407277777063)) (node (node (lf 87421711769747) (lf 131956831289446) (lf 87421711769747) (lf 87421711769747)) (lf 105015777091751) (lf 8781650092566125297862) (lf 69826572574799)) (node (lf 106113677910173) (lf 11658630518499585654812) (lf 5973286937) (lf 679987)) (node (lf 3837174995301750325284) (lf 1597507) (lf 105785658228184424664121374) (lf 3260687))) (node (node (node (lf 17044108140563) (lf 128654135607336) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 120410416439491) (lf 7047028777)) (node (lf 4093878299) (lf 31339772715033) (lf 123709085556937) (lf 132507192090799)) (node (lf 3422871587) (lf 69823350956063) (lf 52232909905947) (lf 8255266875)) (node (lf 1400875) (lf 1459208065542299714) (lf 140202699579599) (lf 3309861)))) (node (node (node (node (lf 145138219417609) (lf 3227973) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 127007486189767) (lf 8302034753247350751392)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607913) (lf 14832738507) (lf 131407546245323)) (node (lf 2214846487) (lf 1531963) (lf 50583441014804) (lf 508967238281003088)) (node (lf 56627600613411) (lf 140200686117023) (lf 6241869853) (lf 141304358904033))) (node (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 3837319128084159971396) (lf 1613989)) (node (node (lf 6789122479188201341064) (lf 123159664394326) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30789681315860) (lf 7449731143) (lf 15906726061)) (node (lf 14966841503) (lf 104466222637210) (lf 6510288983) (lf 8892402629997261095088)) (node (lf 100617059360931) (lf 292766964886405152) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 1677893651) (lf 105563317338136) (lf 1677893651) (lf 1677893651)) (lf 4058562945784431853606) (lf 1663051) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 1917034) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168982) (lf 62127843434569) (lf 61030076833839)) (node (lf 106113677893785) (lf 105565801365660) (lf 6510288921) (lf 974935)) (node (lf 97318121824421) (lf 6644342851) (lf 140202833862875) (lf 3211543))) (node (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (lf 35737416605737) (lf 981897982156300482) (lf 132506789404873)) (node (lf 6241394717) (lf 4362543129) (lf 1080978823360118984) (lf 140203907735759)) (node (lf 11208532131) (lf 69823216705583) (lf 4501419935184131276826) (lf 69826438225983)) (node (lf 58827831894059) (lf 112163609419970) (lf 1843297) (lf 3309863)))) (node (node (node (node (lf 11275534473) (lf 3227975) (lf 11275534473) (lf 11275534473)) (lf 7315234859) (lf 127008023044291) (lf 9445746396616225063072)) (node (node (lf 963870386419851410) (lf 128655746220096) (lf 963870386419851410) (lf 963870386419851410)) (lf 450611) (lf 15906513101) (lf 130857723322538)) (node (lf 4228112411) (lf 33539064487979) (lf 52232641372183) (lf 508966138500743216)) (node (lf 56628003266595) (lf 140200551866543) (lf 123709890977997) (lf 141304291786976))) (node (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 114912455614661) (lf 61029808365607)) (node (node (lf 7969822190145161576584) (lf 1753174) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638307680295) (lf 14966989007) (lf 1957999)) (node (lf 53330676293663) (lf 1548349) (lf 53332287348809) (lf 1007735)) (node (lf 819750800968704162) (lf 141300197728417) (lf 52232909938767) (lf 3195149))) (node (node (node (lf 1946361877) (lf 128653061865496) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 12175256455500821782594) (lf 7584161895)) (node (lf 120409073901723) (lf 1515577) (lf 62128917192781) (lf 69826438291503)) (node (lf 864779649745649816) (lf 35738356244535) (lf 119311441666201) (lf 8523800631)) (node (lf 128105521160359) (lf 13356277955) (lf 123710025162911) (lf 3244315))) (node (node (node (lf 47832447049751) (lf 139650191573046) (lf 47832447049751) (lf 47832447049751)) (lf 11215908654132681343016) (lf 1679437) (lf 16175145129)) (node (lf 10805813403) (lf 466969) (lf 745555) (lf 131407411994799)) (node (lf 1351717) (lf 96111964126363120197550110) (lf 121510733373595) (lf 572024230268092478)) (node (lf 102816082665643) (lf 47834058006599) (lf 53332689952801) (lf 3178801))))) (node (node (node (node (node (lf 141841429446674) (lf 3277117) (lf 141841429446674) (lf 141841429446674)) (lf 102816082649251) (lf 12027664488512367419458) (lf 141302345490641)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849709) (lf 6241787981) (lf 61030076801067)) (node (lf 12684894365) (lf 106115288719513) (lf 5839151123) (lf 9372026984762366017742)) (node (lf 95119098552483) (lf 106115691405487) (lf 120960977551514) (lf 141304358756543))) (node (node (node (lf 147339658756124) (lf 3178833) (lf 147339658756124) (lf 147339658756124)) (lf 7315234853) (lf 1035945575865442498) (lf 7181459491)) (node (node (lf 3246879176145877778440) (lf 123158724870216) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3691405347) (lf 5436465227) (lf 62129722712141)) (node (lf 10805829787) (lf 4501284810151336230938) (lf 122609976533143) (lf 141303419363561)) (node (lf 10847144912193109418018) (lf 9371810785588483047582) (lf 123160135041180) (lf 3187075))) (node (node (node (lf 5570224147) (lf 3342703) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 119310502125705) (lf 4353900032388126785574)) (node (node (lf 50031738707987) (lf 1835104) (lf 50031738707987) (lf 50031738707987)) (lf 4353710855362368126998) (lf 14966972615) (lf 69826572574823)) (node (lf 10625756950164884652056) (lf 4094124061) (lf 794713) (lf 1007667)) (node (lf 26940786663461) (lf 9445602264933595480224) (lf 69825364418639) (lf 3162383))) (node (node (node (lf 10470203538) (lf 105564391079976) (lf 10470203538) (lf 10470203538)) (lf 16040452263) (lf 120410282221763) (lf 7584161865)) (node (lf 1286173) (lf 35737953558569) (lf 114912858317001) (lf 132507192090855)) (node (lf 2885984291) (lf 35738356211743) (lf 123159866572952) (lf 8523833435)) (node (lf 8560118005452542083208) (lf 4899512387) (lf 122610245099679) (lf 3277089)))) (node (node (node (node (lf 13020446866) (lf 3350935) (lf 13020446866) (lf 13020446866)) (lf 837765199746654370) (lf 118210990497987) (lf 123709890896033)) (node (node (lf 118209782161559) (lf 1523770) (lf 118209782161559) (lf 118209782161559)) (lf 106114751766697) (lf 7315628109) (lf 4058770143806306730026)) (node (lf 14832607389) (lf 105565532897432) (lf 50583441129540) (lf 9372022478413690945710)) (node (lf 94569275629730) (lf 106115691372703) (lf 53332555817037) (lf 1153061708313116862))) (node (node (node (lf 13691617436) (lf 3277149) (lf 13691617436) (lf 13691617436)) (lf 12684992683) (lf 48933703852103) (lf 1908901)) (node (node (lf 119307280507017) (lf 1638472) (lf 119307280507017) (lf 119307280507017)) (lf 4093943829) (lf 6375989323) (lf 132507057873101)) (node (lf 14966579355) (lf 103916399583387) (lf 999917878962077846) (lf 141303419314385)) (node (lf 100617059377319) (lf 292768064666533936) (lf 69825498701915) (lf 3260675))) (node (node (node (lf 84672462880915) (lf 92369177608216) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 8560262138234951729288) (lf 131407143297191)) (node (node (lf 102815008792731) (lf 1884262) (lf 102815008792731) (lf 102815008792731)) (lf 101717107859607) (lf 1712209) (lf 69826572574767)) (node (lf 106113677910169) (lf 106115557187757) (lf 729113) (lf 549504032302579762)) (node (lf 3837174991453258285064) (lf 4765294659) (lf 105785658228184424395685918) (lf 3293455))) (node (node (node (lf 30238247673875) (lf 1376296) (lf 30238247673875) (lf 30238247673875)) (lf 35737416622121) (lf 129206509461699) (lf 16175145191)) (node (lf 6241361947) (lf 3825655849) (lf 132506252353741) (lf 140203907735783)) (node (lf 6644097059) (lf 34638576148527) (lf 4501428942933745877066) (lf 8255135803)) (node (lf 58827026571307) (lf 13490495683) (lf 140202699579551) (lf 3162407)))) (node (node (node (node (lf 145140366901257) (lf 3342661) (lf 145140366901257) (lf 145140366901257)) (lf 3288703019) (lf 127008023060679) (lf 9445746397716005191840)) (node (node (lf 118209782210711) (lf 119859653066816) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912544936) (lf 15906480331) (lf 130307900137643)) (node (lf 4228128799) (lf 34638710399019) (lf 1761367) (lf 508967238281003056)) (node (lf 30239724216359) (lf 105015911309487) (lf 6510321741) (lf 141304358904001))) (node (node (node (lf 1695903) (lf 3342687) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 3837319124235667931144) (lf 129757942939812)) (node (node (lf 7969714099905612644488) (lf 126458199326806) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32988704571412) (lf 7449862223) (lf 16175177933)) (node (lf 8191210140627843104918) (lf 855787295844155546) (lf 5973401673) (lf 9445818464107209818288)) (node (lf 127005338427555) (lf 141300197744829) (lf 53332690001951) (lf 3178761))) (node (node (node (lf 1946329107) (lf 109961363914776) (lf 1946329107) (lf 1946329107)) (lf 11879702699) (lf 58829979623499) (lf 127558852591782)) (node (node (lf 120409073885339) (lf 139653681234026) (lf 120409073885339) (lf 120409073885339)) (lf 101167352037526) (lf 62128917192783) (lf 69826438324303)) (node (lf 123705863938201) (lf 103916332482716) (lf 5973286937) (lf 974903)) (node (lf 101716168335525) (lf 5033746499) (lf 123710025195679) (lf 3227927))) (node (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672361) (lf 1053955576194228418) (lf 132506789404841)) (node (lf 4093878293) (lf 532537) (lf 1080987069898670284) (lf 140203907735727)) (node (lf 11476967587) (lf 69823216705567) (lf 4501428942383386017818) (lf 572024230805094494)) (node (lf 58827831861283) (lf 1630279) (lf 53332690051153) (lf 3195179)))) (node (node (node (node (lf 13423018121) (lf 3342663) (lf 13423018121) (lf 13423018121)) (lf 3288703013) (lf 127008023109831) (lf 7181492323)) (node (node (lf 1253401) (lf 131954281152576) (lf 1253401) (lf 1253401)) (lf 483379) (lf 14832738501) (lf 1071986469458493610)) (node (lf 6375596059) (lf 67624059232299) (lf 4353854988144777773126) (lf 132507192107241)) (node (lf 56628540137507) (lf 140200551866527) (lf 123709890977949) (lf 141304291786944))) (node (node (node (lf 1543675923) (lf 3342701) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 119310502125765) (lf 56631493189671)) (node (node (lf 7969822190145161560200) (lf 139652339056726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307680279) (lf 16040730831) (lf 62129856929895)) (node (lf 35736342732825) (lf 4362575931) (lf 6510288983) (lf 974947)) (node (lf 1035923583082487970) (lf 141300197695649) (lf 69825364451415) (lf 3244301))) (node (node (node (lf 204821) (lf 1245208) (lf 204821) (lf 204821)) (lf 11745452199) (lf 12175328513094859710530) (lf 62129454243881)) (node (lf 120409073868947) (lf 4362543159) (lf 62128917192777) (lf 110620845065368920025317422)) (node (lf 1008894837821505688) (lf 35738356244527) (lf 123709622395033) (lf 7986798679)) (node (lf 101716705222821) (lf 13624713411) (lf 140202833862863) (lf 3277083))) (node (node (node (lf 10256632915856673923090) (lf 105565599039546) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11216124826914795126824) (lf 5436448843) (lf 15638012073)) (node (lf 10537361557) (lf 4362543145) (lf 680003) (lf 140203773485263)) (node (lf 2751766563) (lf 96114251527134608856825886) (lf 122610245001371) (lf 572022031244836926)) (node (lf 129204361732267) (lf 56630151028807) (lf 436900847076180048) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p2311899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d4449a4a1d8ea22872545c75d1515294e3ae8a5280b70bd402d497f8d7e25fa4a6c39b1299192e30f864a948f0c1c52347918f2e1e4247ac76911e928d62498a348f4b18843118007030a1e9442587e89577150c4f54ab982860bd41d84ab7821e169c55ac02d06b12ace00d80bc9563107c32c4aaf8c32184c0ad8564955b11c434d4aab899612f439c4aa98e6612fc39d4aa78ca62a960c882c4954711c42664aa1882e14c254fc26306652a7600d80be95370fbc1f14a99825e0cd2357c6af0d6200ba3e3c7c700652a5e1188210952b17843c649ff880227fa549c6e90f152a4632082c4951f089c1584a8d84a609441624a8b86f62a262dd877a950f03e415947c3804e20d43e14a858b7e140c28f4a83821a1852540c3f70a511ea63d480068fff192403583f70a5d1eae13e80270f561ffa40ac849102929fe1238245058929f6105833294f71af438b4a79867a0cca409c84d102529de0bc833294eb006c2294a738df21e4a538c6bd0f2529be3b0819f0c4619124c1c6a50c6d0dfe36486cb0066260c1bf4a6d8da21dda50ec5af143929ae106833294d317943c9415f824e03f40af4a678c861d242914a658f3613c439c4a6387de1132530c33b06660404485496f8d7225ba40cc84b1031297e0d982d294bb0a941b9832694b723d43bc836310e92966468875b116d295e0dc82da94ab10042924a5386f629462e4877a949f0e644934a4d84c60842525c74705612926254851e876f0eec1db82d2948f0e3c04582d4948b12742794a4386ba0b12520c6f7073a1e2a51fc28b0dee1ce251ec3a30f1928ee14f829d10e528e61d185ef0f1928de09885308f8f212c3e34a3587be11da519c7930f120e2c3d14a31806601fc3e688430fb128be14f82b0945b1d7c28f4a2b853a244a514c27b0e39289e1fb806b0a61276e005804d13b528963b287789447002c20e80990a61288637c8788943f1af434e4a1d8ece1dda4fbc53d13ed286e0d6865294330fdc28f4a178802137c21a4a158a96143a509c3630ef128463638776941f19ec39d4a0d85861922505c6470e960b12504c2c7123a0b123e5c7cb0065281e2008522940b01ac2904a0387361e2a500c6bf13ff187c32149fd853a0ac24f7c55513dd278e3b289e293f7017c15a49f9833619122a2c54513ef137c2ff49f5811e0c1c05e49f38a9e26ca4f8c08f017927be0a1860093d71d8c4f549ed84f607424f5c0770a4127a613d871693cf1af439a49e589f6143a4f1c6c10eed278627d851093bf06e432c49dd8372195a4edc4770b112766368864293af137c38a49d589be1c724e9c4010c8d27463688644939f0d7416349cd8336191a4e5c4ff0a0223ea4e4c42d0149016e09f805b01451ea642687a8920f241c01949c780ee148a4e2c29d058d1176349868d090611724e1c7650da20da449049c1827a0d9c1d949bf80b60aca4a2c05f128926f60c8864493770bdc14f833f056126e633c86508f771eec01349b7836626a24dac4fb136523fe35e87768f4f1e9c47f49b380be14424d8c05f05651b7e01986df0f9e20d4422435588b6115c47d435386aa00a41a9496b89de25aa4d7c305036607a24d6c1b70cad26ae37981b70ca526a618282d29323107c4c849a7893e0fd24d1c41d1346194429886f30de2269604b803a9347003420e86510cae1bcc0de49a18de61ce24cfc2f9002602a24cec41907c51e461c986f70f21266e2af861a9333105432849978ea21dda4c3c767130d26560d582d6932706cc16b49918de219424c7c4170a59263614e82b49317064416b49898b6a261e3ae83690ef52616019837d13071f34421880a930306443244805909a20124bfc7550c3e19744bec4010c85255e25589568fa320dc3dac0330f6a1f424bdc7130c0525e626f860292ef1d34289497587ba108a4b9c7590db61dda4b8c0df067525be35b802e92db16e43bf496b8d6e1cea4b4c38505a9259e0d9865292cb0e6c19a49638b6a1d6c3bd49618bda257e381878892bb105c328495b84ca00ea4acc5b90c06255e256877692ab156429549538ba214aa4a8c5db0f19192e368864a929f1dec25b87788f9300cc06587c90fb721343ed494d85aa0eec19a494b8a3e12d43bb49498d9a1dda4a3c2950791251627d85129287178c2388588928306cc18282d8927f1bbc3c5493d8b5e1dea49dc5e70a6124e62398588926f0fdc29849358d8e1de2499c5e50a6124c61ff86428fe721243f9492f880a147c25b8642925b105c32b481d90922072495c61f0e9d24a63af85030b7a101428f49278992247a492c705099200ea491c20d0d4524863a88778923f09a401d491d80fa01ec48dc19f034223be477800692330e7c2f78792922f0cd409a8584922b037c2c2491380ee0b1a488c19b0589243e250869a921b0e7419d490b8d3a1a8c11e8497005d2426132817a8f7b009c0a387bd109a1f8a483c7c9120b009c3d5c7ab0f79240e35f864492031e9c02c88ff8f4a001a47ec06111f7001c01387a510961eea47cc47111ef17a42c048f58eba0dcc3bc48f3882e14a2206c40d08da0f8a478c3310b0923be01987a9109a1f22476c7c9006523ae028804e91d30f7c34d48e7861202f2472c08f0a59238e0d9865691c3238445a85511149238629f8541114d237e17282f710e923762a385391169) (q (ReplayFast.packedGroup 6 0x102e21c840b08751f2614f8a8680ab015446345498ce225721eac29f05660c9c1928059023e1f22126cb8314b6121c48241cb86ea0dcc1bb876917062b9c5b487cb0f822414002881d1066172c27d85230e9e143c31183eb081101560e58b2910de2d2c02a8b848397218c0e5886f049a01562cc859700be152417c87690ef60dd41bb8777053e2c9415a817f00aa1f0c4b986d716420f52543c347150d09362cc87690ef60d8c1ba8377164a09320e5c86f16a6072a52dc77517061c542478904839716e42b48b25164e2e0c0e548638ed2296c56e8a5510c62e145a54add853e16ec2dc85b516b6218c2a38add06e623d45a78b4d15b62a3402f89b311da0ad40b28b6096b72d4c5ad4b8983f60caa5adc56916aa072e17d876916b6072a5aac37310f5296e52d8b5510de2e163b4877b06ea0ddc5c24b8782fe0ad25c2c5490ed22d1c02a4b5596a621ba4dfc29f068e26fa5a9c56916a6017c17c8769053e2d5415a4b5386ea16e42dd805580be0be414f8b25056a05fc02a4a5b90de296c5a5c7690ef60d8c1ba8377164a2e141264a5b8ed2151c52d8779170a16e42dd85690ed20a7c5a781cb067e2d2a0e5c2fb0ed22d4c0e54b8585f62cea52dc5b5117a2e1416e8a5b060e217a52dc77506c616e42dd85a90ed2296a5c2c35b160e217a57bc6cf15ed2e0e1bb837511d9134e26983fd08712be61528af897031244279411b8236010c0654b7f8242045c0534b7d824a16cc47647cd8f9a01fa5bdc5250a3e011c03f4b79807e141c2904b7785261cea5baca2f160a2dce0bf88fa96e32c1448246878d0e07ea5b7c061056d252e2e3894a896b12d428f4b6d8b8e25ca5a3c5b9168d2da63e38b6911d9017602e80a896d719d44ae40558a8e1f1c4768b2700aa2d84288405580ba01545b4c7bb07d21ea25b3c5b516812d964f0848b0a252d8e33d873296c313fc28087a896bf1f1c47687cb0f5a1eec59383e896bb05e41074ae786ee2b9a5adcb5513752d4e5828b3b0ed205fc5aa8b5306ee0dd43ba824c95730cfc55c4b5989f622fa5a4c8a306ba21f24c7c08f0f8925662f1803a8f8b15744c744d9883e00ea126c547169205144ac41cb853e151c15a805f00b22c1459d89210ef616ec2dc824d16a21f1c47687b70fc21ff43dd87db164e051406586050656136426e816b002e0a040e5424d8492093412881cb06560734065866d0fba1ee400b43d58e9e144c1ea87c496a3151c5a84b558a8e1dec2dc85bb0ef22cec0bf829f16aa060c0bf829f0b2e2c9c59087c311da1d3c36c86dd049a1f141ea8325055e144a5aacb4f16aa13fc2878b5787aa1d3a5aac7af0f5a1f7c3e580cb049a0caa5a9c54716761ddc3bc85bb0b720dd45a8c7c70f9623b43dd8b2707d22d3c3d64a5b8a8e2c1459d829f0ef2296c1ba87c70f9623b43f087bb164e0fa45a787ad02fe0ad402f8855028a023c302852b09b215744494b4f8a02016428843e989fe0fa42874b4d858e2a34572808096970c9c3e4832496931f843f187c7164e2d1e4ab85fe968b1c5c38a827115a12d0e101869c968313ec2904b3f867e2cf609e83b096770a7c1a38b3980c20aca59bc76911b51a3600981d089071a342418692966b004c21d4b3391b21b1c46747c9849a1f22598c239031d2cbe3108b2d8c4623ba595c6e70ca12ca62d788c0964f16642cb8904964b0bec582c29f16092c8e36388f4964305fc0c189ca963f163427e89b286330c641594b1d89fe14043d34b1b811e02e24d9c54913652c661b1877a88170f3c2054b17811e14aa58ac6250a1314243a74b13833206544774b11867e0aca587c58f09b217fa586c17d0c6d2c2e13d83ae96130c1c583c08f05a92c161a28b0383060ac20d3c1d303a205940d3481990322042580c19b13a12bfe46984df11552bf62008a2c95f709ec17983ae95f30dcc1634af784e21c6a57ac37706ea241a579c06b05a92bc606388fa95df0fb4003881695d30f6c25485110a1e0164215848515d12bb614f874e95bf2b7c0644aeb8f5a1f72074c115008603a40644ae987da204440c87a70c461022573c37514612b963eb87ca95c70514570c7b30fcd2b7e3ed88ec92b318044ac8597120d219e17b82fb10cd2b7617d82e510c52b6e15282c495b317b456bc5ef00752b5625e84c708a12b4e1068a6095a3137426b8906959f01dc2924acd8606004c0e94acb84c6099c0bd4ac9836e1962563c20d0d5e1a72562c6af0d352b0e33a86509583131c21349d18c3e1d644e84abf86c60dcc43a4abd8d7e1a2a52ac75d06e61dea426c7270e521a6a425c09505a92126115869c908700ac070483b8e9e191c28d82c8904305dc41048398f7604543e3483588e60f8a416c69b04621a8a410c22d031d203e3a98a548c971d643254027901e009a003c80f000d00ce41a80328f6320d43d847c190861f023d9c8430f651ebe42187ae8f5b21243d647eb90921faa3ebc8490fad1ee642487b88c5321343144809909a20b23fbc84d10411fbe42687f68fa7212c40447cf90961fba3e6c84b0fa518a641c86288f8b20ec31440338f9e00ca3e0c7cd0065009e3e280268f7f1efc01347b38f82009a003c7b3000d1ec63d880068f5f1ebc00347ad8f5a001a504c76114110dfe363837e94ab150452a4a678ebe299a4acc75112b124be3af892e926b) (ReplayFast.packedGroup 6 0x171c4a44c03835e0e3416c4c0186f22a344904bff84161a725fec3690589284e3b48a12927f0e4449f4bfb826a04bc19b4bf98d8e1c5a5fbc76312252fd627d8afc97e704ac2c24bf1825a0e925f7c6b50d6600ba5f6c19b0c420b2403d87ac8ccb19943234beb88061014477453b89f614ec5d94be987ba109a5f3c335045e0cea0fcc24b02d607e25f2c27b0cd21c6a5f1c2c7150e0d9c3e34be18e960ac25efc39b06652f762c28bdb8b12043c24a802e97b324145d84bd78ec21d3c16382c50c4201bc039891a97ab17b4381879297a71e644a84bd1825602625d8c4b3171f04944764a87858e093c16449b580a60a8c159444f8cfe006c22749038c3e240a396c5c312e512be373865287f30ee44b541fb86c60dcc0b8829f17461cb429981fb067a21ec45082fb05620acc0bf80511362016442f855f0ab6056c1838021115e22f405a84fb00d62d0429185c707f22e3a0fdc53306c60dcc1bb835b0ed20a7c2fa88a117621e6c17d8b25137e017c4d882b5062e05f40bf81fb17a212bc4da85c7117a1564457866d150d12be35286ad11aa1b5c3bb84af0d211cb60b88ba306c60dcc1ad829f062a0bec396833d136221ec450885f0f36056c18383c9046a0d5c087810b0c3a02fc2788020979f13bc30e472d85f60d8c1b9835b053e1cb44d88bb08e5b0bec1b1837306ee0d6c3b4829f0bea0d1c1a288a117621e6c2a7805f056a05f40bf81fb0b161cb45e88bcf136b1ddc4b986bd136a233a5e8caf51706122c5b08512936b19bc32887310c6e13c427783dd07e907ee02f854f169e26d42888b6103f52f3e2d486130c2e13c409c899f115d1cb63cd896f02b21cb25e6c293078d2f2e27e8572976321ec450885f0f362ec25e4c2930e6d1cb61e3872d0c3907ee3ea87e3010605240514167864a059c10c81fa978f05a40c24bc58a722d025e1c05f01492f060ad8b1a977f14e45ca4b1b860e2c6a5dec273075d2eee17a89b097731f442e5451b87c2130421042af8c2e187425e84f4849b1f8c0a4417182e221ba0e7c82709c1072e2ee85d9007505c6157824d0042072c14f8ba30752236445781cf05f616a428d885f02e2056c45e855b170a185c30d887b09360dcc16384f500d612ec2974a8780262a1a5dac76906ea2eb25d8c15b060e0f125c4c3eb08692e160ad855b13e90abe17d88d9055e22825bdc4fd053e0164063804896df1edc00b48fb8aee15bc06380c30b2623ea5b2c29f068e2dba480c29f160a2cec15a89010f752cd619e83c483972e8c12681cb0f3d2c2e3e088ed1066172c27e890515cf0fac2c9850e8c5315045bd42af86c60aba0e5c0210ed20a7c1d488d9115e0bec58281cf0a36217c0ad8171117a156c4fa887b06e60b1c56d88f50326253c09182510d8200cc5a687fb00862e220b8c2fb160a236433488af0ed20a7c2a085c90b8e16fc0e58779126a1b0436787c111da1f7c27d8b3b0e9e241426d83eb086a144c1fc80590c52032c0b8832a8a370bec58286690ed217d40098557137e2a1c28d87790d9e017c4cf81190f821f9c0a44a8792ae149625984388a371dd457a84db0e2a123459a41cf915e23641d480210ed20a7c2fa877b14aa1ddc4f1837706ea21ec36386cd0f8223b43ec87e7039e217c0ad83070a3622f42ad89f08a3722bc3b4854109f62b9c3a741cf8cd20bec14f80130aae26fc5b8814909b6029c5c28439150e146c0bf874f02de073a126cba3049a1492157c33f161509362d4876911b20bec334824d129e1de435e86c10d8e1b3c4678bb110be157c15788bd082e19642978191011e2b6c43d42af88521da42e485bf0f961ee400b88ed0fde1f6c59282fb053e13ec59d853907aa1d3c4828b65053e0abc02c81cf019605bc5c44bb1976217242a188ed16e22edc24589449767017c289424d8b520dcc43d8bb310be157c1268b1711790936592866905f6072e2fa85bf0b8e0a7c59d8539049a2d3c0e54bb38eea2c9433482fb0ed20a7c4df8bb3119e2e945da8b83049a2d844f94bb78a8626d25dac95709661c6c32481c713f52ece17d89bf0eea2c9433485a9176a093457a8bb30a862edc38a848d13c92ede24289e4976b16a42e38bb3917a23ce2ac88f28a4b1da43bd836311421da43bb86bd06ea0dcc1bb835b08520a7c46c887b05f619a436386cd119e2e0c3e587b90fe6149442f801702b6157c18381a704da0f0419e82b300a219c405c86530ca2021c0dc8411001d149633886530ca206441fb85251763152445e452585f60a7c2a1851f0a4a1d24543817f02e60c5c1584baf8a7a1004431c6430e92147a2a9c55310c52eb63678778975709dc38e42818ed21dea0e8c1d1039e087c1404ba9855a0c9a4c0c3f713012e9e2ae8b16974b188c0ca86449747015446d4ba186be0d844774b9f89ba123438a4b9d87f22e5a5cdc03f01012e6612381d096972d2c0a34a1989f6286217cc2f913612e5e282851e972b13ec28f4b9387b610225b8c2f9137e2dc25c8c33f15f52d6e5ad8580971f1ea45c14ae18c0217fc08a814509ba2b825c6c53d09be27dc07a86029717136c3538714970b004c4cf80a700a6020a573c37706ea1f2c3eb8b8316f614841ed8ae7000218a25adc12f0b0d2d4e0a28b4b8f821f9a56ec1bb0cb12a1e03887a90a0a1d3c1ed851e94b706d416948638026))) (q (q (ReplayFast.packedGroup 6 0x32663a38c988a7b14f457e4d7786d21dfa6bac8db0ece23026b9c6a10d36098c1074d7186ba35be1758a089adb09841074665833619926b5c4c107c211d26b4c59f0b09359e006846f04213596235802f0b3e03442c2492d8cf224b26b1c09505b535860c48aca9abf1c143c94d5d8c2e18642ac84f49a6704ac6994d5b8cde194a6acc6710ca534563408d148f9f1f3c3f44d578ce619426aac15b0c35354e37a87889aa31a0439d4d4f8126003a6a6c131009d2e0625c8b80810b02140074d4b826604d416a4d4984560a5a6a3c1af135135160d681e69a8706ec3294d41826a194c32884c712b534fe11c8332847711cc23580d701be00bc11d800e89631dec3bb856f04a612c436f4d3d892a11da69dc5350b5617fa69cc2df139d34de2c485810206038269ac0290b4d34ce02680e09a63022403380be9a5f34bc2c485810206126c2d34d2f8972124427b4d2d835e0b4a634c05f05ea31a2695c20b14c134a608583589a4f13ec3a74d1f8742347a692c395073e228419f888e9a4717b4690c6ff0f11347e380878a9a3b09a43854d1b882614a268cc131124d345e00d81ea9a2b006c0f44d1384ce00ea65ac0970a5523ee3b788fa95d31d245744c998e823262515c1c502e126c617e89b092271d6465a42e985d2244a4ecc2e314551c263ac89d88e0f03fc01745a38e0e00e438445a18b4200ac2d148fb89fa23ea0fdc77103f532663a58c989a2307140fd49778a9e25da314c7550c5105c63b881709a1f1d542914d0d8cc627e25d7c75f175d32d63b2892a90c71d7c431446188c232d24a5c75b1295244e3ad8912997b1d7465e4cb18eb632c258cc76916312ff63ae8bfc94571d8c5154c238eb6308a581c2f31605134e29e84d2962b1dac58a4acd8cda2b32567c763159d276630f89d8944b1b445124ca58de63292685c53913c1319e3ad8c6698d71d6c635472d8ece1cb25e2c755178929563b48a5494bb1da452e4d098df21962601c30518052d7612f8b5c99bf130466f4c8782ee321a5e8c04d17a126664cc803a9a0f1c0c492895b0cad31d60268c749a0b236c5b388bc9a0705f4680c3e50c6d33fe1b98ada99fb31bc29149fd85be27f2029c053056933766568cdc99f70f7c1fa4cf987360b4a4a4c7510b72252267bc05f05c60aca67ac5b912e533ce29f8c6499e3083434e4cef80d624ca676c1ab05a533ae004806699d30a741644ce7908e1b92672c3911351338e111822907693386110827e96cf14d45b349878b5e261a66fc3e108453376367871a99b7140c2df8afc99b310045334cd78ef604842904cd58ce6195a648c2731921334e03580b699a319843214ccf87221e322e6c7b5106e1732666c05f057132c603a85c90a4112d625b84b48fa31f446584ccb895612dc38a491386d2244a664c4730b01238e33988e2998f190c32486230345331633489e892ef0bf44d8805f12ed077616d81dd05a9330e06f83389983150457e4cbf81be161a631c53918c52e1e1508b86997b0de4367877e9977308c36687450eed027605f80bd0096027265cc4e30c052fa62288be908a532de01987f5034532d635983f10d3613241f14cb3852a1cca658c7730b9927363a1873d1399313e16b8c4f05a928963ac8a249213083435048478f6a211a11dc695047624245304caf873a1c043c94cad848e2eb2655c35101ae0442654c5e701b6161256fc4a1021e00ba077c5770ade04740778ade994f13f43a74ca58cee328e0d8865299430e543c64c9f8ef2253c62d824911d93276450888f148621ea64dc4f10f36187264ccc45054e1eb2649c5351925325e14e8c9585be0b12649c1410b321802648c279120d2e5e1e78b96991f1d9c2df8776991b124c23a4c8b846a0a6a644c6bd0cb1321e116820e990b04141e34c8385ca27f25c7c4ab171d32062e4836d0efd31fe29184b30a4131f6182838514bd31ee04b82d498f31bf45ff4c778df21e2a63ac12b0135278e2df89e28e471c8c30c4c738cee259a638c5030b56147a637c06b05b531b604b82da985b06fc1338c2c98d7140c635498b80d6262a635c5bf0a4131a60a180a298cf1d9c2df877a98cb140c2d5852096cf1d6c5b34c6389f6148a630c58118bf132c34d4c5d8dfe17a43c94c5b822e04643bd4c598c9e14c262bc25b05351c9e3c987270f193156183808f12d1314e047855b12a531461cd8792927f1e5c49f4c4f84ca06fa626c30702b60f02625c19105b531263cb83910f15311e1278245075d311615485010e9d310e3f98800988309ec26f871a96070d245814c3f86920ac410f83ae987b01640244c3b869605041d84c398dd21e8a61bc6770ca530d6105833a98671efc3f58184986312cc3214c2f8ab614aa616c25f0d3930ae0b787f3034930a613483a6921b082c4864c278ec60a7416f836700fa0b1a5b9c18316e530961a58b389847171c1fe851e98431b045124c1f8ef6253c5dc4c1d86d224d260dc263067530663ae837b058e048c3bd48078eba0dec03982c68f670d343d98806982f01f42904c1581ba162434c833a93f31d844fc4c1387161e3259fc361167d30463b48377151125b6366896c93ef16ac4fb4c0f876603cc1d74c0d890a121c4f24c0b81f60ec407a80f113c103ee07d80f713c130262ae852a875b1c6c1d68604980f09cc5468716980b) (ReplayFast.packedGroup 6 0x22ba74ac08b0075235e72e88bc90d3004c0a348338ba21602405c75111ae234443888b110fa22fc30f8e948b971b4430f870913a21ddc12784b3024a1f04419880b0b960df44be8d1110d13a16368897c9693013400748919692224252cc8d711a2187c52c4e059c0a1a72630c47118c1397e15282ef1d0936ae6d58e5e98bf11c462f4e9f88e2174c2c04e5f8d3a344c72f4e9d87f6246a74dc01f061e078274cc8871186368446242238e36088c38a4e978dd21e3a74ac4010cc93a4e18680b4990b042c64240f98a2603e42874e9180f62faa025c04b001d3a3e34d82630d41251645e894510bd061e0c3817a9d1b036c0074e8b835e0b4c16d83091c8d06c638281b10cb13a263c985811d0f131451a487f90fe0da44394e8586e62442741cdab0d39080e10186a09d03034406d802f1686003a73fc8bd119e2bf44574e7d86ba21ea73dc4030a3d39e60dd82da96ab2d544474e77911e233c46a887b0da223d21b1c88f06c6228239bc28d0e6d39d6447886f10f62284177835d1cb11b0673a86c70d82232a73ac8cd0da2234a739c2050d4138d643e829d1c6939c62f28e6f124e1e22737c5e50a5139b671b82050d3a1a84238870c9cd704c401d4e6986220f2a72ec4fb1cb9399e177891081c3002c23980e09ccb167c0174e6389f622f2730c88300ee214a72fc17b001d21662a7853910b135563cc8d549cbb14e42874e5b809e003a72cc88f10f6233c43782a5122137661348dd881c31624081812d01c1395e01d84c3197d395646a887b119e2c044374cc189f63302729c171111d3946447817111b533ee2498cfa913f223c46d886f0ea228aa449c8951126226c4bf889e864f0a7c19f83269c9f236c3ac88ce9c9b0cfc4d84e4b80720e92724c87b117a276442f4e47809a026a722c8d50da2233a721c88f0eda235207fc04d17a203fc05f4e418a9622aa71fc8af11aa233c45e897f11b138f6103817a9c770e741cf803a9c731da44474e3784d2098434e4e3590e20bec43888d1122221f2713ce2711b538ce3cd873681ff03fc0704a5994b222fc46889d3116138c646d8e2f91aa27444674e2d911e23544678da18eda3682715c61f0c8922ee27d88ba9c53236446a886f10f6233c711c6bf0c3e34326e0c3911b8129667118a59117d389e3b288d49c4b236c45e85b5118d29663ac8a589c471d7c52c4e219212168c2664e1f853a0b1270ec29d1221386e24c83f497af035c0858338965f2f5c3a78379165d3866017846b1589385e098812b067538563cd8d549c270dbc1b888ec9c231afc30f865d0c85383e09180a69c1b066436a8644979f1e6c5e74e0b871a0f22702c7370e62095c115867d052d266e278899a8a7f140c2d5853f0a3d37ee156874e9bc306b466a4c698cb2194433981bc95e3151c634495d8df2257256bc08d007520360d88df68eaf1ff413e4381806620341c04383901a0e0a061c0c315e11d463a8875710f52b26337865095631e5c3c54755874617843c947518eaa1d4445e4753825e0cec54c822f04211d463a9875112c325843c1c5ed15621e1c3c18ad703760b6c6f0852715912ac64b085ed0bde2ac43c58def874200ea558c9610bda1c1456b49619bde2ac44b04def9bae37bc1d083a309b137be6eb87930c9e358a558cab10f2637bc52b8df10a612ac61d083a30f0a2ac426c800f1bf60b4432c496192c238143c64e098f2e1e32703c6f70f250b66047830705b138161d08e03874600ea700c1af05b137d61848df49bff0e446c64ded9bae17bc6f64dfd874206bc16d4dfb807610646df4d918e0636426fcc1b3125937de33986529beb0e8c6f9c08b05b130de3778c369be310740074def812e370a6f6cdd70bda00ea6f0cc6d1ac6370c6f0800e90af153c2a5885698db0e8c6364deb8b1a27ba6f4c41f1bcf0e5c1cc803a9bcb344c32b4de383660c144db86731a31264e04789929bc3107432c47518ea2236a6eec08f1bb9377e1c283349bbb263c1838b85132600826edc095001d376612d8736827f132c09a891e80bb04fc02e4dd7812a14c26eac6f10de600ea6e9c7390e6208dc14b4dd18fd61efa62cc5ef012e31626e7c6ef0f2e1e3a6e6c4731ae52ac60dc803b0e062ac23a9c753119d372e3d1878c83cf07a40f382330535372637f87929b8f0c0c00980a49333194c0dd89989b8b12ec2104dc38e061c1401d4dc18f461e226dfcad90a6136f6209852e9acb175c6b247cf8dda0a2c39a424b82ca092c10c87ce9b770c2c0ad80b89b7313ec3ad874e9b6f096414c4b89981a2e226dac30712d136ce520878b1b631bd401d4daf8b0a160406b846b005d1f3e0d287cf030936b636685c3132d112e00e844a9b57082401d4da98ea624aa6d3c6590ca6369633884209b471c143c54da18ea6187c5764d9f837206ac341472f8e5e185a6cec351069e00ba6cdc671133136661c282d29b2f1d44490894f0dbd365627f8501123524463a989109b270ccc19a820501ae00ba33ac6750de2364620a86549b1f230463388da93e30c244f84a078a82281a6c6c309160d362e17a89b49b131d84332874b0591361e30b861b093613d26c2c5290a62157404c47238e421c8a68cc2d70cae34643294d838f16344c16d4d81898a35fe2c489330b0235f60818d329af7012c04c4a99826a2a626bcc2670379)) (q (ReplayFast.packedGroup 6 0x22bc43d861f0cc9015e316805703521334273800f0af214f2266c909041a133423584710d3a062c017870d01ae38dc757457998be15e471b8135007515e662f8ea708e615e42358eb51d71168e19e8c828a7b037c46b89150b1239b471b846b08e200bc734803a89cf11cc1f1869b09923a9a266c909041a05ec238869d04ce1c320d4c1a911b5118e20783e28353015c3608e270ea221e429e862f10ee139c02b86c10b461d44316865b1192035c06e802f133a22e40bd8191035200ec2318581093613341fb8649119d22e606b802f01ba168c32d82070076118c2c0849b117213324cec0d7005e235c3a8800f08ce0f8c1fb88cf12e3235450088d890ef139c33f8e2700ae1d44316818d10ee2f9c06f80dd133a0cbc1a7823514b230740d7897094b3168c1358970933b2f9c06e80df066607f44b8c8cf11aa2364457803b001e25fc236899d1179235e06f891517ce2f6c19a48b1892a169a273c05709ce21e62d487511c4e21e2273c0571162139c468c0dd11932f9c46848b18d82389c3a8853c89cf18bc02b86830d82389c3a8862d0cb614f446488d101ae00bc45884e71d5638a2273c4e708c6388445cc3f7119e1c2446a48b18d8214f446888b9116123465ee83349173090421486c101be035c007802f079a11f4233858107c6162c6b483f7081e235c46783ed10261c2443c8779118a2df445c48b1916208444b848c98cb61d4471386c10a7a1a0c2d1862d11a207f41998235119209aa468c7511c4e1b0429e8be701be22c4100817b1193064471748b180761036206800e8a7b0d6c3bc40578cfa19ec02b886d10e2296401d88d1116230542d485d70bce232445f8b590a79305643688710076037471a8c150b0a0cd45f3810f1c3138d61ad83991c69296652c80570cf616a474285d70bce2384756ce631cfd3a164368871007539a6098810d009d399627d8a0694b3015c438886d0cf619f43a8865b14b23994470803b01ba16146b4820517ce1a741ad86bd1c8d39963a8803b022603742c285890b1611cc467886f115e22f446b840113c213ec6318b4f07ce014473f8c2300d62c4c0278e250c92003c6b286bd168536be6b48dae9c8f24843a18ecc94fb38dc53e4d698b3a399269fc55b1c29296633d867d1a7e21b452c887106b600ec1c483991c3934fe4368871007603742c48cdf0a5234d6298808d0acd21c671b8870976334fc0c74aaf99be14c252cc8710076037460a8d6917ce3862438c6ed1a5521b623886eb0d35015e02b88da90c30e1c762405780ae16a471387511c8a1dda02bc67b0cb63a1402b88da832b05fc150819502e5015e02b8e270cf619f43a8865b10c2160466f886d0a5214c4047856690db196c33e8e5490d711b401d48618b161cbc46388cf11aa21bc4578b470da21c244e88b4f0eee0fec2dd8b12901700b469a472f8a8e3aea02bc0571c4e19ec33e880b0e5e2abc277858501ae2ec4017472f9016015c33d867d0cb61cbc4198cdf0b0a0ea42fa85690a6214a40358bd10a66218415d8e270ea221b443585cb8b962892397c55b02b61cba405c0570cf619f44388a5906b6202a52cce4711b5202e3a88ead0cb6202c52c81911cd13ab632d8e471caa39a40c888cf13a222e472087751d9d39a616982db062602c4055872e9c8f235451288ce90e3015c2c280dd0cf620cc66f89150cfa196c298852900d614cc2ad8313013218bc438819105a60cc41cb817b007622ae236800e90e322ac430c8711162391c43048ab90d62744436c8ab10da391c42e486b90d622a442d8e4780be371a70ec8cf10de228443d82ff1c39182e11c835880af16742cf802f1c4e19f402b860b17631e6c5d8835b070e0e241c28e3512421af45e484eb00752ec6149879b1b3a3b441e38c4d02a62f9c1998e47040208b475e82da8c1716742cf802f0cf619f4305852919be3b6c3178eca8c1716742cf802f05261e6c6ce8ed50c16156c1c28e6880af16742cf802f042a162c2fa8e270cf619f43a8865b119e235443788db115e228430f86d11d5a152c74285170e1238345d28a2507f60ffc5d8836d0f522d8458580570a213b6e2c480df040207f400784191db300ec06e85889daf14a42ad8a229d7b3af40df4abf957e2242749c0211d253b562cf860b0c122f340174ed392a21824737460f8c1e0f1a60ec8db11b222844678c1d10f53b463cd82931b3a0f1c1e1815b06213b3e7158649080222aa73ece7d111d3b3645e88af12fa233a765c2931b3a08fa117c22f0d413b266ce83369d7b097c75e4ec78ba6175c01d489391262272762c28d078d3b0e4478e4f17453b0614a830507811cbe39786149d7f01dc6744ebd84b208fa75dc54b114d390645588cb117239045fa4eb796b63184747803a9d6b3adc2bf8eaf06760814105802f0216003c75a8e569d733a9c2bf83349d6f161c19786a09d6b04cc0274d9f89f6244a43cc6c10eed1cde37b87970e6d21de32d82011d620ccc0c88d9f069e389c46d86c10ef221dc715887906d22272759ce3d036e00ea758c20102f52abe3cd8aae90ef226c1b488769d5f083419d4e858ea2236c46788bd11aa22bc30f8e849d5b29b44674eab807606d471ece3d00753aa63748e189d4f1a6c747870c9d4b06ec1694ea38d8e284a750ce6f14d213242114a17919e22f446c88c7142e) (ReplayFast.packedGroup 6 0x202c0fd47578642015c38086ff0d7a06a432d8683038a1cbc3ab88bd142e233c01d88af10f633641d188e08eaf1d5c01d880b0b0216140958eb491c301ac0ee475780ae00ec75b81fb084634d475041fb88e633240fd8cbe864306a402b8dc106421d5c33f8e288eaf06a446c88cf0642235435f861f1c86223c02b8dc110f60a9446387510cb61a0c45781c509be1e243a787a309fe088c38d890314de0ea458e82450ead0c8602b81a91b8221ec470886f05de233c0cd8683111e0a9446387510cb62a8c48888dd117a0dc41b784fb059201ec4e683210e9d273631086230f522fac5be851e8643066c1778751054a0b2403d836f06e21d0c4e68321032a2faa470c0570352370443d865b038a19fc74188e1142f22bc46788bd0802236446384df0aa21d44631807d00ee01ec50b843917ea0f9c00a85b312361edc32386230f4d3a8e2098e6e954723842098d2f1545238602b878911c21e8a741c4710c561a6a55ec61f157923864708a68905b11c44164dc19b821e4a702c78d04d2380a6f7c403123935c61528d709b671d546f7490f88d6243a101c58904063a32657c39317930e5401d4a59851e0f02470c3931d791c7e44788bd10f613ec768453d976e22f20d4c67d0cf6015c470853d0b5217a42f585e50e3e2f246d981a88e3f3b6c01d453d91c2015c52c8bc90a7a1c7c3c44bc98e5214f252cc6e90d5a32bc52c869d10da083401d8737873e235c007420f8dd21ab47518ea90d3a3a0c7028bc90e6e083a470c0571d7219ec2ea85e511c216a47564eb980ae1c9c33e80570cb63b747628e851c86233c44788d510de22f475c861f107621ea76ec7510cfa015c32d87290f2a1e5c76e88cf1142223c46a886f118e39d430f8e0d07460e8401d84a505fe26ec5928b3f167605fc5a84edd90da38dc7018e749db721c435780d712192f6e2388edb17b623e276dc6af10d93b563b68aec9da30a943a7483b8ea20bbc0cd82a510753b3e29c88bc9b670e6c6d942c18c8e0b043a74ecd914a13ec5764ecb8e8a1db4444888315fa2202762c5e51cda15ec39386f71d7b3adc01d4eb98af63ae275dc3a10f153ae63c487270dee380a75bc5e5026204b42c48eb5888a2aba755c39d15a6003a754ce850bd213ca751c02b005a3aa2742c6e90f112fd65fa88ce9cef11cc75b4e6d8bca1e22734c089001d395e3a68c249c8f097c0bc81c29c73037c0074e358ed22bb2717c2f7113529e61ad8a788aab231c2aa885e9063009c418859a9c430b944e24e1991b22284751888e9bf71eec58ecb1d1bf61e9a707c261066937366ce8387078d07e60fc845c94db1d94536484b860a33b4425800e9b570cfc17b83ae9a9b36746c94cbf801a373260ec30b02b60f2a60ac473105924262358908973311ac599c10d005d2bfe46b8d4d00752966239886d10e23b624cdc19105a5118e239846289c7209c2714519840a00ba1ecc4b30a320f64203415d8f36056c4cd4127824e03f40ae4a1f89e21564309499d80d6029a462c8890da2222a345c8c50d16187c45488cd13ae230a462c8d3118a2bfc38a44e78b522f1202bc05711b507ee2c4810317dd021e043800e812b1884321405780ae07ec04a867f113d111629884450a55025650f81fb00ae18b43a8868316662e64315862f09ce0aec34181c51c721d4432d8a5906b607744ce8095012e003c6d5847118be34da4cec8cf115e236445e86c716da26725edc1030b112e6671c862d0cb62204444888d0d8e18ac31784e70a9624843bb835b0b5207740358cd91106025404b800f1a6e11c46d54b3383f6015c71c8b5514b32ccc4904a0d8a8210045068cd8943f015c71c81fb0ea2227c73b888f0cfe1b043bb89211c7e0d6c0ee837706ea16a432d85690a2e363404a80971a6e337c29485670bea233c46a88af17720ffc38441fb83f6236a455c7b5105622aa2e5c1ed143d07ee02b85cb0d5a19ec33e865b03f523de255843883f738e40fd888f119e23dc437499d8802391c4be864906ea0ddc483c623196d23de3a888f70d7a1b6c36e869d03da34443bd829f05f62c14192832b115e22f41a3811f080215045c4890691ef1d446888e4683f738e43a885690a2e233c447886f115e3b0c0fd82fb0bea3964629885f0aae004c490877b129e1b745dc8c5b1c1d23c60cc8b98915710dc21c848509c921e60928b128b97196c02b867d0cf6236c72187510ad2233c44788d51d86395436885f50576284c2e540578c56015a386cd9d1bbd08c61a78231066515e623b8cbe8a7b19ec33e80570a7a18bc43c839d07360e7c0e0870d007615e42f488f102f521e6316865b0e4e17a42f58879115600ec71e8a41040e29dc3cb833b01ae0d62455c5e90bca10942f588ab11ee1e5c520803a91ef17542f285a906b2035c19d821104be23dc16d806b0ea222f44708b4091ef16a40d4ce41119e1d4426681a891732e5445e48ab866a037c2bf83e3001d21e62f285e9084a16a45f380df0afe0f8c007820102f606443a88e41119e187c26686468e1b395c48a4579807622ac47b453d8cfa015c29e8d690e1a1e5c55b857906b60e6c70e470d9ad229042bd870d156e0e2c39388778bd600ea386c57b1c7615e22bdc5e91aa515e619a857b0e4d14f640585d50f2a1c9c3c48a41073e36c2266c8af080222f20d4c8cf10de)))) (q (q (ReplayFast.packedGroup 6 0x131c26586508aff15fc1f14eab9d560cea773c25d04b2194a772c25f04c6194a771c2050d621a7255ac02b1569277e26284c113bd3b8676f895b124e194a57fce0f15fd3b7e32b8d130ca13b7626284c10ca13b6e32984c90cad3b6625d861a908f211c53e4dcd852e08ac11a8332850b0a146e64ed7840a2fbc3504cf7853a33da768cc5b0761396672c80dd11ae3abc0074e59806a00dc72c46bb89421aea762c87b053a21ec42f82e385c627ea75ec28b035e07a2707ce0f067134f602f80a89a5b162469e8584933b267429849c5872e34b216fc2df13893ae60c686369d6f14a466f858094fb08f41ac4995811e265211cc23914f93ad623885869d5b2434623803a9a031a946804847805600a435d4737921a317439b803a8af715ec01d46e18bfe12b442386e09d572f9c1084ea989be324438d4e8b976e14ec0388e8a812b1d7c20180949d431edc3dd80170306074a748c07b19d13a2e2cb8aee9d070d945f54e818bd639ee1cf878c9ccb0a741b48d6e988f0e7c39b490d988e037c486473781ba3abc01a85eb0e6e39662398ed8988f1c041058c4708e61a8a725c39d0e0234aa5b1c07d1d21083e3808797051a1ab45b1820e9c5b1ce4522ca450e65388637b878a89ef1ab471b449d893a13da70ccce91c1b18fc29142158b1635a42888b4f042a23f2147c28f031a2e2a179c55f02a2185a15bc7bb0f7e1e9c3f5805905660adc179818486c30d8419341458f4e1f844088145090a137c1f64dfb80c216642884dc780c21442436c62310d928363308a0c99771d6c65d4c3d8aae371a3a9c1350ea524f63a8893c97db0a8c61e4b2f8ec22cba1eac4b707a912c63b384b090db1d8c5f6483b8cc620ea10ec7630439083e436820e941b1d8c5064aff81be2bfa653c751194d28463ad8a1097131d6470c45378a6e2e22576c75115d932ee2e38cba9b131d443a74d818eb63012688c7711a2135fe20e8ed681ff04ac07f4d7d806a3a2a4eac66713a91d4e01a875284771a5c11d4d7783363622693c7511a4d0676311819c847f175c11f4bdb8bd22f6a6b3c38f135127fe3af89fe9a771d7c7324c638ea2318a69cc61f1c1925f63af897c927b1d9c49e46658ec2199269ac58d1a75345e2f28d7e940f1d445034cd98eba35da65fc29d1a7132063ad8c80987b140461e4c8d8ea23882536c75914d9311e3808eaa8897178422541958c460652070c0e1199114fe3a8853e9783156c5e04af98eba2be25c3c2fb170d303e0dd84d8957f0c5455f4bf58072359a5f9c3df19192b7e11e8ade97170c2c68b414589f626cc2ff86050b6e05125bec7bb16a21e9c2db8e7a96cb2e7c1f64b3d86c22cf25a1c0610b32342a590c5b7163b04f4300419d8d9606743224abd8d96311c3224aad8d9223b236ac6d5034238aa436c6ad10d92a8e726885e942f0cfc14f8bba93b71b2c5a949cd9d1e321c35049cb83821e4a42ac2df05c6215224dc4a109361cea488c7890dfe3812475c8d90d8e236a470c88f11b6231c42f88a106c62ae2469c53d10bd22ee0ba800e911b14ac2948cdf0f7922063c4878d084e34723dec5811afa1622176c07705da0b223abc35d1571087603d82c68407233445d844511a507de2628476838300dc72540578ea206a402b865b038217d410181f70d0610a446c88cf111e21bc46a8e290d7e187c31688a105fe09ec5f287171402383424486a90952138441388290f8e24141b08c0e83ef080c72181c10ea206a402b865b0cfe2364467888f115e23544bf86bf0c3e0a7c45e874f09fe2e2c50083f71cde35fc2ad845510be1a4c55e82fd137e08740fb8dfa8c5f00dc01a870a8c5b1e6466744258ab60262190c889111a2204441897f1115080e0e085f50352015c32d8203084a18bc35e870111b2223c437803b02260c8422582fb053e0854450827b17ca0cfc6128717076a12244d887bc88971e64650423f97de1a542cf823e884b1bfc238882d1ad21602101c1c10c5a1d4402b865b038a19fc315844b0c5e1af438088cf111e22bc01d854b06421d5c10a8425117a20d4200897d04062e2432486230c421a640c88187001e00f43d387a516ca1eea3abceb712a21d5c66f85890b0204ac30489528eaf14c47698bf28c5f015c315844b03821e243c9869b0f3238dc2358473111e00ec6d9829f1d020c840988d2511be2d0c2c1c2b311d6003a233c0511a15112e37f8aac864335a46b28580847f03442c141c18ea206a402b8321038218ac317844b0d061d5c68e870b0f1a00d4131826704ba2b2c3d1823f119e223c46a88bd09f6111630f8ed4847f1e347218445009a003c69b840f08aa119c7378d850aba0b4c1db82dd047e00bc07388d9119e223c43788d510be2af414f8da913f61a9c5904757884e158e45e846389f638b2225c1c11c860c8435e87510352015c32d867f1c7e109c68e870b0f1a099c3d189a914762364467888f118e22bc46a887b1716137c30f82e514de088c3a78b3b1395109e2648d80809b01344ed8589092a16120e0c3210d7a18b43a881a900ae1bfc38087570cfe18bc69781c111ba2384213844b117a233c44788c7007621bc089846309f60bec51d887b1cb2066c686836f059201ec4e644638746291c6e5444b8ac6112a0e0c463088a00ec0958093012e003c2c481c10d3205ea470ccc903f7) (q (ReplayFast.packedGroup 6 0x88c5934323812a35c2190c403080a0c8448e8520842f0d041d7821706450f0e012859716d205944dd431f992224141a083ae86370d04482420f801619640cac3e11a6d03c63a8853509f619742a2850f172e3c6c4f08bc5172a27ac5bc860100fa10140788b53033a2bba0b9c8770bca22f42d481730bca23741e1857f0ea2243410788c709f61c0462483a904822364467888f0cba2ebc2148b95178a0fdc202840300d63ca460183fd10de0a7c6fd82fb164a0c6c3a785790b2e2dd45be831f032915e629e8ae0863713ec6fd8b95080610145e286231d162df42cb8ae0841f179445e8173121a17942bf83c311ba17ac2d488c7041e1d441d48241030313ec46c88cf111e21ec32e82a50b321d0c5ca8bc5125e100c48e807b00fa15e45f587c709ba21ec1728dfb15b61eec18d81811e3d166627d874f0c462e545b18bc48aff179445e875102e6179446e87010b5215fc50c8adc8aff1d440b983c31e0e0ea42f288dd0e02243412085eb0bd216a45ca83f71a123b7c0d8825f0cb61a74352888f118e2f1427d88d910f621bc4f5807d0ea213ec6fd8b2515a22d1430184b516a50f0e45085e5117a16a42f28173121a23741e187510b32233c44788b907ee10145e2806b1e520e841fe88c700d60aec120857f142e2cfc5184599919e22e445e8405080622844478d7110f515fe16e8e0110cd0ff627d803d16f2003c28983e510690f0e2f288dd078605cc1fe83f70bca16a43a888b887fb1c042f585e90bca2cac5618728878705cc2f287010bd617a43d18c7704ca09847708d090d4611cc6d241738bca22f40b9839307fa1bdc558435787860f246ce823d020e0d5a2bcc4fb119e231c43d84050bfe180c4f5807d0b322d4a1fec5e507fa1d4446e8173072616a446c88d50a1615865e28b95064f01ac27d88cf0c3e240c62588cf064e21ea286cadf078d0ff62f288bd0bca23741fe87510bd617a42d48b9507ee19c476f43fd82e63c1c2f283a90b52237438288c70ea22e541fb84fb178a090446c88af171a137c1fe8603022a2b743488b5282e7179445e856102e6118a0f8c8cf11aa187c78c41738bca22f42b085e50ea207c42d4871111ba2e544638bc500d60fdc2bc84290482235445088cf0c3e324c20284031126143443d807b00fa24740b9450d8bd20e74794850d05b6003c12f83ef0afe0cea449c403080a0a8c1508beb0f4e2c8409e88270b2e32e22bcc5e5117a17942b088dd0bca16a427d8e7e8ac317a42f285eb03e219bc76f875107ee23742d488b88a1b002c06f85791c1d0f6e13d886e864f24bc6f789028643141c3a682eb1e1e2822101c673194507c610188d882e705cc5f588ed03e20c820b9c4051926309c03d8beb11da05cc0c08321964e241460685fe8407179445e82030ea20c842d484fb1d320c9c32e86691196226c7178889067e2cf414f876d142e1d3c312862717c20acc5e280590f4e1ea43f487d5030a01fc1ae8c3e864f0c8410185e50ea213ec74c85a911ba2e542d48bc504822d0c193889d1196222c17b833f080a100c14f8a17167a0acc6b8805914610c9e2d48bc500d613ec3a88569064e187c481840508063b540c8891d1e3a21ca193c4fb113638bc444833f167a0a7c76a876d142e0acc1ed862700b21ea43d687d50fba01fc08d835d064d0c8610183210a171974467432191aa179445e82030bca23743a885a9178a01ac5ca839d0bd617a44678903080a100c48e87a31b0621ea101c705040617ac2f48d5912b61e8c6d142038bca23742d4856111863c143a888b50642080c4498e41114e3b2c17b833f053e22a415989b10a8a137c028850d0a16180c21d8da10272004445b885b19a62d02454c8a90c3e3b32782c5a91e5a162c7824f2d8bd2179438288c30f46390c3c5835b04ca196421083e10b0e23360608f029187179446187051c7d230e1ce87a30f1522d645688a90cce2332453c8c3114e330445a472b8e56095c34e4d9183663642791cf230b113cae00d81e49e530e840da82da9d7b0c2400d8ebc9d7f22f442f887b05fa3afa793c03708e234da784cf090f25076618781e2837b07640de4f25831a078a791c4c107c234b2790c62f025a1e4a559c30b15653c7e641887a8d232aec43d468f8d1e1a4278ec3a105b52b061f08ac09e37122c24285fe9e33235476a888e9e2f00742264f1587261c043c74f1394d21e241ca87a29e2333242c28423025624ca5d7c8c7115e22f446c8baf0802203c5c684df0d9210e4301811501422d4a456c65d0cc222b2787c367123526761fb84311339375e3d1888093cf133c4f3432791360c9c4444ab9876e2f7a435c8c7111e2ae4450484d8bca00e420f89cb1bae21aa347c7430d1d1ca637c884d08e61084684895b04be31dc394869c909b3bd4426826118ed3c3646c886f13d22282785c7051abe3c263c483930f453c1e3cb8efa99471c146514f0591b2231c2a288ae9e07223c19388a09e0310442244d338f7a11dc696802b1a65277e3c9812d1a5a16241f0865093971c0c4e5486b9a6e21ac4ef800e9dff0e843c948778bd221da77ec5e912bd3bee1c98da29df33ba476e85888dfb1bf46514ef79dba0f8476f4ef58dfa1a8a779c0dd1de30e7c7764eef873a357a2bccab5156e15e2776c0351d5526ae4d5803a9dd722841b4887a9dd3) (ReplayFast.packedGroup 6 0x37c40b1888f118e235446c875110f622bc17284df0cce1c5435386a916761c6c21a843914fe0f9c3d581c912010606098812d1e4624ca0a2c04d02e600ec06e8ef3001a34b2056c4710dfe3c9c2c480d5158901260b98049028a02b437f8c5d08e220b43518d6d00123c9a056c145009201340b980ad042e06041c885b30f261af445e88dd00ae233c463888f0076236432e83290ea2188c5d2864510de06446b3432989f637ec14f865d02260ca42cb8a4710be251417e805f136227ec1f28867068a05f44c18b448653291c469418182e6013402480ad1c0617a2056c8bd11ba01240a2832902e601342b083a9195e16cc3a88173119e231c46c80ad0cba223c43d82a50f261af404a818105ca28220c0c8d90cba02543a888c7015a21ec447836f141a0d040c04561979229ca194c14511ba15a445e8329119e231c450888f10f60bac2b04329809205140b983290322134a2f4c79318721e322d9c7971d2d158627d875110f602b42bc82a506ba290c60582c70342067c476807b0fb617a45af44d38ea228ec46f8c9c865329cc37c80e11b4d085e7018a7281970a94163807b0f5e07dc3ef80cb042d0c761cd8c5d1cb200ea0a2c04902e6051418cc6ff17b628ca0a2c145073e013401d4271921e169a0a2c73700930c7446e8049028a22f44678173199e1e5c1c887930d7a1d4446a88d903e6158432e81911a7226a443741f38ea2235446c865d1c5505160248729117a237418e8049071605cc46388d5119e051470488d8828b19742d9404982e60c743b683a911ba01342b488bd118e01246678dc10d7a1c0c01d81130632390c44788d911aa051417e82fb10be0b644374145853e13ec69386250c4e05145a1859703e6016428982b3056a0d1401387c3102e1fb41f6818509be199c38d82710392134c5a843198722037438f8eab03720eda024c8bd063a237402441f78f7e1eec3d681f700f62a1a024c87b09f605cc3b688d911aa231c3a883a90ad20b9414e8b430af2210c721888f1e32189431381450b2e07cc03d805900920c6464641f38f4e1eb43dd87dd03e60d14065832890cf0acc15a8345186505165a18b4f028a2792421c1730eda01341c58a330fe31c0c285476d8dde1e5c3c444638f261e3437787a2863b0c7445e876d08c50c763b68e43063a01340b987f10dde19bc3c9835b074600ec4668ef88fe31e8c6e0895f1c091db618e804d02e631441cd878d0f461bd4285c8d100750c7618e850b0e5322f4467868b9c86223c46a887b0c3e1a2a285c50b11791c7e06e839f0669142e43d88dd0a160c7445088d90ea205cc46a88cf0e521c7c1ad876d0342325a3b6c8c70c3e0bac605875109f615e405683270e8e35bc0018005187e2d7a394c04d02e600ec06e839f11911c7e37a8792863b142c0268173063a272c46c86ef0f260e9433789de863b05cc18e86ef0f260d6c6ad88a103221d4464b887a8a171c7c28588bd11ba1c7c46788d5118e16ce3a885b310f51c7e38887a302e61e3418e88a106b6390c31c888f0ea221ec17582a503c2290a18ec7a302e6257c0268e81007507d63b6874f055a0aac5d0876d055a0aac3d480070fe2209422e81f5063a2bec0d1422d845a0842345c2a51a4d02b620280ac8b671afc27d861f125e0254481897f034224741a08bc48aff09e4354871687871c5c38a8c0d19210c9e14e8d2685b3238c0d982651bea2492132c1b31bed096e35482770e2d07de3e387a700f631fa0f0c33f13762e441258324815b16cc5ca404d864e013438080ad117a13dc53440ad82e615fc026c1e102e60c9c45e804d0f221bdc77f8a6906b602b412d8265111e015c3a88035007221ec4508e75054a0bac163806b126614ac38f8423088e157418781e8815b0c9c45e804d0dee29a41328d5a809b05cc01c81e1064e22f401a8f0b1e12015c6eb8d1d1a26013416c8d631a6e28d405680af807234cc794800e815b34bc0ca85290ace1134672801c809b23640b98f0b064e22f401c8751119e1974056804d12660fdc4b840ad82e600e40f08327117a3c2c01a8f091a26097435e88cf0cba347469b8a35015a34b442181f6815b05cc69b84551bae015c721800d032a0f0c49985290ace1a2c05680af01621a941e081e9166218da38fc00b03291a46299872f1cde14ac2078d3287fb280416383f719dd07860b9839d1c0e0e741938035007205cc45e8a690f1a344c13187a3157223640b9839d064e24341fe88bd0f1a1e8c534825d007200d46898eef03c223522f2c1251d39078632e88d70ea2280471483f7126614a404c80af061602b40f083c102fa0cf478f43fd82e63bbc46743c3881e3612193c51707fa1d4446e81730ad20c9c2f286f70f223bfc46784fb0a2e0904463888f10f6228415282eb06ba290c16385791816067c03d8beb117216cc3e387c107861f7c3dd85e98236085a2f2c1730afe05cc1fe851711ba1d44467824100723c2435e8d1d0ac3235446c88c712fe19742b085b3012a0d022dbce4311aa187c38f457f8e023c22193c173073a381c1fe8327119e197446c432787fa24341ce85170ea2237412088c711aa233c46c84fb0c3e24bc35f897f1402025427d8341064e14822bcc5b7182d0ff628b8035007205cc107cd5f1dde1c14132820f1b4d0d062db87b511da205c5b28e5d0bee))) (q (q (ReplayFast.packedGroup 6 0x1d443228403080a13ec36a832103521d1c6b783670fa106a63a78c990ff2208c0fc40db80921e6445080af0baa0754721888f04b606540d480c10076060409580db126637c452b887b06ba3c0a12dc049111e390c3ca87991142078413886bd053e22f446c88d505a221bc17f86691a4e189431389e904b61a9c15b42d185b22a8a15bc33f16760ada138c1e111b22284109c0490baa1e4c1ad888f04ca07ee5c8886e83c3223c721863911b222843a8887b05d60a941ae81e119390756057821303f6065406e80df0076107c0ea4213809217541cd87f118a107ee05781fb0f0a1c0c02485d50a1507ee02488bd0f32228443d82eb1d9e1e5446c8751015e17542fa879306b60e7c605803b094a07ec3a382c7058a2fdc03e8191042237dc437421184f6065c5a583b283f701242ea879306b61e64450887b05d61d440fd829d154d07ee02485d50f2622f43cc88a110f63b3c1ad865b05d6302c27d88d50ea20a7464b8c27187e1d3c0c8816f0c4a35640fb8659115e0fdc29b41bd92a209a43c440af8092175405781fb037a233c10882130dee39b434588bc8427233c3a880490baa22042db42118072381477f41fb8e0a1e220dec0af009217541ce878c832b01242ea85851e46182429440af837a01243cc8795006a17540fd83a11dfe357c35e82671ac608440578195041f0124499806b18a6223c450885f06020cfc107421183f60e840de80490baa3bfc13382630d7a357c3ca8bdf19f20b6c19e82dd00d6083e0248c530baa235446c885f119e153c30f865d06520fdc2948559115e25dc02f89c883f706f402487990f2a07ec3a888d5111e21ec45088d9054a0d74175820f119e19741fe420f914221ec447835d1c8600d401c80490baa35fc4668d2c83f706f40248795006a17541ce8eef11ae07c60ea83f70ea223544678e1111b1075602485d51266109429441bd837a158c02485d503aa3bfc13382630d7a0e840de87510f321e545ef82db06760cf403580c11afa22f446a88cf11422364767886f0c3e19741948bed080a100c0f98b4110f22bea0eac1bd0e5222f443d80490ad217d43ca8799037a075435e85390ea209043b888d5119e228446c865d0c3e0ca420281f3184e173419041d5873a01242ea8792837b012401a80390baa083a0c5c3931c4105d62f58a3c82e71bdc75d40e187c21082056c6ad0d39013662c8c6c80930124026817301c205d42138a69031637041c880ad0352015c0de89331a2e37b404782d1097211b400781f103aa05ec109822b03bf1ae439a41d58c6a062478b41bd82e6109c53483910352015c01b804d0826130420c84bb1a6e16042c487bd1016269c06a896f0e6a18dc14b81df03aa0b5a0d4c0371099062e0b980e1009205d4213818b128623e479380d504e1062e0248173035224cc035817501c2109c0c58a68835305d40b9804901c2109c3c481450f2e1d441fb8413083e233c456897082eb0384024817302ea0e6c62888d7098a13242c08589126614a42c580c101ae01ac04785330b4e159c23e849f085210340b1885f13e6017c5f684ff15de14520bac0e102e60c64070804903520e2c53486f511b205d402480e1006e05cc0d4838b11ae361453486f517aa13142c0858b119e24cc035858901822fb435e84a5118e22b43a8887b115e25c40f98c8d0bca15120d4c04902e605d4499806b01c2062c534878d0dea1e8a0c5c35b191a21ea0bac0e1009201340b984130992130420f8419097629a451985810b120e2c0d4880b134e035c0ba896f0c6e1cd40c4829682eb01340b9800f122a202c1088ab71985051621381c114d10386024804d02e600ec0a28c47037a015c07083a3012e1e342f489330a5607ec0f8843f05aa0b6c18283bf037e04dc0ba80d117de18da070c1bd028a05cc0268049007607ec2aa817300920514026803b188e06f40fd80e1072a29a402b818b1a2e24ec34a812b0b0a162c42f8ec502fa017c31b83e50a29062e0248173009a00ec0a28c47037a03841ca85b314d21af40fd81f10852015c1fb818b0b16236446788c70cba0ca43a486210c46143c5cf8b4f15dd062e2078ca90b0a2d6c007812b01a211ac34a852b005e10fc0c5863683f7311c046818f12663c440fd842281c305140de8173009a012401d8c470bd20d6c07081311266108c0c7834190d6217a0f8c567111906f60a28173009a012401d8c4714e61be410b8395026204a40968f1316d614ac2c485850ace11ac2d3810d09a63a4c0c88c36831f0234604414582e60134024803b028a0604534878d037a015c385872103e2025c499852b0682202c0c7840f087e34b431b80db11760b6a0c7c9750846159c31b800d1b1a063a1a0c097126606046548e8916b618dc1f088bb18d907c60248173009a00ec0c08a690f1a06f43858721028a015c0f88d1712763a1c046863702fa3b120f8c1730092013401d81810f1a29a40de870b0f2e051439080570d7a07c42078d331a5a14ac06d843f001e18dc0c48e7483e30fdc467875103e21d2466888ae86531d4432141bd809225840248173009a00ec0c084631b9e34bc53481450652345c49d85291d0e02340958d330ace1614006867110161aec32b844d037a18da194c14502e60124348804d0076060423183a91b9e29a435e83f7083a105c6968a3b01b6) (ReplayFast.packedGroup 6 0x25a2435c3971869219e19c8333025a0e9a432c6c7191d08c619a8231020600ba171c29d05c521366648915001d0efe1df88ce9093083419c48438dba0dd449045098c421422416c41d09a714a42ec852d09a614a2411c67110173ba476f47f9826602723f8c38906651f46298852b082e159a3dec135146d1eae33b829503c5034606885868eff36741c483c68efb056c2af8ab28edb186430b84f10ac91d7e0e58530882b105456147558f323bea0eccf2b03b10a6611582988e6f1bbc5b545b78abe006c2db47299146012444b43a187420e8c6c8803a8e3f099421f81b311c6249c09882d68e0b01241308e370d461acc6b546f790be246c0398367058d1b863af8c7084a71ddc129877a8dab0c2c4a346bb8076177c69046b98b7e28b2358c039074d1a463bf873d0ef91a2e2d78b1884530ad415880f704521eca32acf1b0a1d18d600988aa8be725cc36d84b30c9117c63a582a105461eb458987cb0dba19122f5c74d0e92198c4fc87751ccd17963b5892a81d31b2c07445d585de1d440cd8adb06de0dc41528929107621b43e5429b8ea2066c17786630c8a1d2c16482c5024218843248ba5141a01dc03d8beb0f4e2dbc4784237846e0a6a2e6c5030b7e03bc28f83d708bd0aa65fb80770e9a0aa41538beb0a4516de278868108a116ce494865d0a061d4457e8401140e170428a45a7852a1a0453242cb8ebe0b2416582a9054e3a0a2bdc7670b7e2842074c5ff0c021b8447684dd0fb61fdc074845f0ae1141628286250e9d158e035852a8ac31e243c585df1b65145603d891d0c92191c3658b2c8933126424f86188a1728ec64e43439c5a0d0c6e94089811a02244d5800e89e70f8477386f31489134e29381331dbd11f66bc865688c71f145b5808d1ba910fe471841d036619cc76d82651ac6003c52b8d6113490f7e3638996845f2b7c087849f07be08bc017434389e600b414b431b86860c6a213cb2911b51096261821683f32d6402481f887fb224455f887e87f72b6c73082ca87c33b9c4d043bf9aea236c4758776874b014445082f7111e0a7c588432397ce34a419a431d833633a218cc3fb07fe23ba17fc7150c86135c26f82d1879e101a15bc8c10b1a231a138c5d91b79096e313874e848b3b7423b4217826607ea10ac3890075084e4b388e3071e249a107c41114c507ee2f880490be507d60fc81f50a2107e627e84fb116507d62c688c083e300e401a828903d2256c1e0405385fa0a8c02941e1897e132c30d41bd95ae14aa0c3c165048a087c0d28c4304f902be0c886548127045c08a82c680af04f44bd89c0809302bc02485d500ae34840494181889600ea065c6b110921cca049c0490baa02bc02b80931d0a2362049c0af00ae01242ea8093114232bc3c640939d5a0ea402485d5144217d43b88569122221ec06581e112a206f40358bf112a624cc2c4855919bd015e024879511b202bc02b8092828b13a453a405780921e6401c8181006e31741d284711142061c02b81450c1220ca02bc18103e2223c14f805683e301243cc81a985ee228202bc0490f3200e40c080370baa31741d288a1030e233c45e8057111e0d6c32e8751067e2eec15882b3172236ac61f885f02fa0164437826d0f4a0c240f581e3003606444e988ae830f060437f8212830311c437f80490baa248c6d78589182a38e2049c0490f2a23640578093030e01243cc81811141061e02485d5033e061c4d281a8830302bc04980490baa0604447819f030e233c45e8ecf00761d540fa874b03e107d632e81f506be09cc6d541f18d7a197404a82f7032a07c20fac0490eaa1af41d1811309f61d442fa87710ad224bc32285cd032231bc5e241f18d7a1974311833f05620adc0eac279044e1c5a0cacc0d032a1c520cfc7011dfd061e53983a1042d060602485d5121a0c72049c0490f2a02bc0c088d910f601243cc88a10ad201243cc8ead033e06a4035875105d6075402487991d5a15a40cf81a9111228ec17580490baa1ef4239806b0ea20b1c164835b0322066c53488650e021a6401d8d650126061c00741e185d61d4444781d5854a273a0d4c0490baa254c49985590c123324211419f8bea1dc4065c75110f6233c45e8ecf1142223c32e84fb06ba0bac1528c0b193a0b1c0d0819f00fa01ec5f58b950b9a12d4665809501960656246848f1cb90606024879511b202bc75680490baa29cc1ad86f90f321d4443d88a1111e0bac1528c9d032237dc0fd417587361e320a2c0490baa3a8c44640db9996292438a40af815e01242ea80db028a25443c481810076249c2628e71084e24cc2c4855b07362f420a2c0af01b6051402485d5032a1ca431681750af606a20cac0af01b60654740857a832b051402485d5182606a20a2c0490baa3bf43c4878d007638143778caf073e078206dc0af009217543ca879911aa236406d88cf0c3e197435f81a9032a3c8401d81d5028a0ca41fb820e83ab01242ea8f2101be07c41cd8c51098a132476988328353236446a88cf0d7e197430f88a10ea215a445e84fb0652101420186450352223c19181f48353236446a88cf0d7e187c3a8865d0c8a0644450857f117a3b3c194840309f638fc02485d50bea15a418a81a910f60e6c6288cf911ae1c2c31782db097e026c184855f015621bc7868615174a1a9c10a41a98c3e)) (q (ReplayFast.packedGroup 6 0x21ec03e819b053a0a6c162837f0ede1752190c8d90cba1d44086886511b61e6430e84cf09d21c74657826d190908fe0ab88d9064236ec086823f0f3215ec46d4321915e10044378021017a0c1c332887a863722f418d855f1a7622ba18ecd1f0bbd0c6e5f78157117a1ab446c875100ae230418d831d10ca2d0446d85a90f32355430b84e915be32bc1e2431d8ea20b74183830b10f60c74437431b917a140c50388ae855b055c07386a5114217d404f88bd0a062364467865d0ea23b3c494886511b60c8443d82ad178a330473f851f00d6157c201869710de3c340ca86cb181a138418d88290242045428a46978036239a32fc5930a1e12042b84515920a09e417b83b286372f14281875111da28c44098b790a2614442c983ec855b21ec49485030cba1d442d485c107861af43658a7118a223b41ad888f0ede0aac29188971462000c063803f0636164c28842ab880618ec6c482ab055a1ea2190c8bd1d9e233c32e89290bea027c281875105d6109c1e186cb0f961f1c3dc87e1028e0c8428a8c630c820b2a28ac9290a0601ec28e8515000a188432382c1058615ac1d883b304422da2190c2eb119e1974767809f117a1d445e28cc11cfe147c03580170abe0fdc19089ed10de006c22780b707ca014428944278b820f6e03e8bc4877f230446385ab11790abe7278427077d09ae1b68c90847f056415742099dd6236a0e7c20b04d506de46388a10286217a0dacd1f07461aea0cac65f1451053646d88eb1241037e3398213087d015e02480570d5a1e7406f804f01fe2fbc46d88c7111e227c14f8673032a238c4b386fd099200ec0da88e110be084c0a68305166a26c20dac1b306121c7c45e896306b621fa0cac88f11b61d4407f8b5510f60b943bc8adb0d7a06446fb40df80921ab402b804f17de1acc46c80e70d4a037c467865d0ea2236c463888f11d62ed4608871510be0a7c4d8834515a1037e467865d0f3a1d4407f86a511b623ac44f871717121de4136830b06b60d5a02bc0df117a1a943568bef01ce01240278057036a23643a885f501fe236c467853909f6252c32e86c7126a0f7c0ca87150e2e049412787c70f96209c3dd87f309c209dc5068401112e068a0dac6ad036a236206fc6b51ad22fbc41985d101be161423980d581aa003a0dac1b500ae233a0dac04f111e1a9435685690092013c3a885f501fe236c475865d0e2a265c665864912422ed41bb8bb90f8e14e46068401039d03fe59b888e81bf015c35a8d69009e01245f786b30d5a20cc2e88e9f1aca1a5c2c2803b01fa35743cf80df0ba21614006804902f62f442ad8eb70a52185422180ff0616227a0bdc52b0a62156421140df836a18c40bd405780ae037c2388695041200ec0db862b0ca5082606f86b51ac9037e02b80090d6a35a4027883301be08243518b5d047e00dc2e98d36847f00346d342098df608fc01d40df84123bd202bc6b51ad2015c0078cc91d8e11cc77a862b1dc9015e35a8d6917de03542c28e9f0b5217442eb862b1dbe1d441fb8bbf1179013e06f85a917de035c02486b500ae17446b485d70ba600ec105858708e61a547078a6110d62f5c19e895b07b622fc43e884d001e1ecc027484d9c7a05f464143db81be015c2eb85d317de035c35a8d690076161c239820b0d2a29844ad86b31c1e367419e8bd710d6174435685a911b221ec45088df109a013c0078e3d03120f6c45d484d917a1ece0358bc4881b3abc09f892280af1ab406f8bef0d66236446387510092236c2d480e70a8e2134206887b05ca32f4486858b0b2e1ecc1b4834919b225b4593805711d91ece18a80e71142232411287b2919321ec172829d1d8a0ad402888c8921b0a7430085ff0126135c5688349044a0b8c5a9440d81ae213419e88490b521032426c5a901ae2134486887b081b243c4a18eb5117a162c0868bc51cba151403583e5115e013c206490d8a8e1d4402488db01ce0a74172890d1362228442f82b3197a0144464858b0c0217fc04984d716a5243e06b886b00762a641cc810f06761a5c068490d85ee1d441b4829d13fa32f464b896d076230fc0b2813d16a121367578849041a04fc09a8d9d0d4622842618de712b638f443d817d13f9037e5f780d70d6a037c5ee884881bf2fbc06b89390d6a213406f800f15be043457f40df909a11c42c4810301be00bc230800e920313ec29c894a91f30fbc78048d782b6157c30a42718ab209c2468c5470a211d2615a8513172e2dca332c2ef0ea20a6c6bb866500fa1d243a5886d096a233654687ca919305546554855826a3b8217ac85510a20bd443a48c3883a194245ac8b511a922ee1b483ae917317b46a948b790be26cc46348b58ed623023abc8a110be21ec4638757111d22ce37f8701007522b62d78a6c90a7221458f8852815f0fdc05748a982060cd2048c091001d096613382590e650c6e18d8ba90f51229e0ad879b079505ce0b985de894301ac632423189422b7c11848a3911a1e2a1e0c3c1113a08ac199489d9b6e0b4a44dc28d1c15177e667844b0bbd18760ad855f0c39225e311874f02da191a23ec47d0ca1177e2ef803a9127348c68f8a390075224621e8e1a9103177c440466b8cd63102446c4cb03f522062f0803a90ff0c246f948798dd61bb401d46b1806e1ac224bc69d0d46125c23a4877860a) (ReplayFast.packedGroup 6 0x3a43a880e707660ebc08f887b069220e416f411f8d5a228444987a30bb631446d5888e81471a943568bef01ce015c45088d90cba091c46084fd04f609e43df87b90fd6028c36487131922048c2d485b114e2047c46341238d5a236438988a104f6197402b88c109fa0aa446385db14e2047e08f8a810d5a2364538835b114209ec13c865d0ea2225c0c281231376223a091c6bd0ea2314443d82eb141618f414e874e823f0d6c2ed81130d7a1d443a3876f111e31441ce887b00760bac16382c500d601cc3208271002a10e445740a397de039c45086ad11b209e4013882b0f7e1a9402b865d048e230438a826b1922028c3a1832907ee047c15488c70bb614a208fc4fd0b6215ac270842b0a1d028e35688d917de039c45086a500ae230413c87bf04d6324432e8715099e009c415882509fa1a1409185a90b62047c46384e10146055c30a858b0a1e0abc2ba40a38d5a236413c827310be0c0405141238d5a23645f780e711421a9402b88c104f21efc1358c910cba1c5426780271056209413d886f04da091c34282a9118e13842ed8429043e1e4c160858b0c2a055c00f8122858313f4287856f055f0f9c22f42a98b1a2c72135c65d0e2a205427e84d51996129c25483290e86188c310857707da1eb40208512848f236432e88c11aea236c475814d0e5a09ac38b413b91421ab446c865d00ae23045f780e70d4a14cc09d8d7511b623ac0a6872d0e2a1c5c1b6823f192104ee35688d90cba14cc450805711822fbc07386a5027615642ae88c7056e1e8c42f81b713de18142d485b10b5a13743c48c9114f504ee35688d90cba14cc450805711822fbc07386a5115e07d410f813b0b52176c4638221856e151210fc6bd0e021bfc38a8717007613540898c908277015c46086ad11b2197429988af03ea1ad435287890f261e8c62b855b003e04ec0918f0c8277228442f83010d5a1ad462b835b11b2087c09d83b304f6048c437421f8d5a236436486cb06b622845f780e711da32444828349075d07d627e8ae6824718c431581eb03ca0b3418740a390be145c5f780e716160464091805f014503c635680e90752145c46c88cf0ea2015c4608bef01ce1a9427e80f1118e0adc2a3850f055e1dc40fa835b043e1b2c3648a710b5215143008f1b022e0dfc1c088ed054a1dbc409850907d9087e27e85470cba143c1d487510e2a1c5c26b8247043e180408b89f316a5087e38b82470e2a135c4eb85b1171e1f2c409881d16ca188417f41f580ae0adc46084fd17de07d40aa88b683eb015c46084fd118e1ab45f789f309fa151c28880510752236432e80e70d4a217c0fa88af0a8a137c4eb84b70b62276c30241f58aba2c6c43d8c8d053a01ac7338ab310dd03c635680e9119e015c5f780f10f3235d40a686ad11d6236c02b8d7517de236432e87511182039c35281f510be153c1ef85c50b861c5438b8cad11da08fc482821f04420bf4666423f89fa164c242850e83eb0d6c35688eb11b6015c6ba8bef02b217d428b88d90cba1d4446080e70d4a156c0fa88af0a960f7c2d485c50b861c5438b84cf04da32b430a8b0b15be087c1108c4d1e3d07d646d855b06b6015c6ba8bef02b21d4435688d90d4a07d45aa89970e2a16a426782310c2907d62ad89f5011e36d400d8e5081e3056446c88cf01e235d446d88eb029a0d6c32e86a507be16a438a8717099e09b4286861881e32f4c6918cae81d303c445e80e910be150c02b88c10a061ab446c88cf0cba1d445f786a510ca236c49481f510f60bc455d80770b521704291823f11421e6416086bd0d961e3c1ad82a88583056432e86a50e2a133c30c82ab8b16234a11fc85f00ee039c1658641078507d635688d9119e015c4608751117a2fbc074886511b603c442f85430a06197407386a5125207d429085230b52170431688a107861af43658c5111da223c3b782aa83eb22f4074885f00e201d42a180571182233c4948bef0d5a236407386a503ea0d6c6c783910736228444783010ede140c32e875107861b2c476831f055600942c9889716d107d645e80e910be01c403a806b0a86015c46088cf125203c42fa85030d5a236432e875117de039c352886511b608fc38a8717012a0b0447687a90c4625f4321851d03e90b061208273110218b445041f591da1ed43ed882b03e908fe46789290bea140c35e86cb14e2158447687b50b5222043cc87db10562bf445081f5032a37f443741f589c211fc24385710ade1dbc06440f180ae231c074885f163e2302074c8bd0d5a23644678057047e0efc0fa80e90752231c15b80f081d307d411f88dd00ae0efc46386ad118222f428188d9119e19743a88bef01ce1a9434288a1130e1b844948c650af2100c6b880e8855b212400740e9918e230437084031252140c15b80e9078507d611f88dd00ae0efc46386ad013e230445e850311b21d4443d82ad11420adc28785451e362e5c1f681f518ca2de459087cd10210ab611f86ad00ae0ab20cfc039006a07ec0cf42ad860e237446388bd0ea223041578c6507222bca11fc8bd00ae230446786ad11b22fbc35986a5055a3b3c18d823f0abe0b0443d857b11b60c763cc831c8583236445e88cf115e1004281865d0ea216cc73f862107ce0b042b5850e847f01ac1d4815711b21d4411f877d10de0c8405c82dd060e))))) (q (q (q (ReplayFast.packedGroup 6 0x40407148fd80b223f207ec0b701fa396a486c1c31c8e1bb434e47139c6613ac2778713007523ae36688ec91cf0de45d648e18eba325a46bc821176123463a1897c919b1ab433e869b09721cc240bc027102d23266ed8c4e917f0e5c52d445f917e117a41ec7c3107a1aaa45fc7f711d922ee35e8264859f0b3c72d48b9915e231c2a88569117a0efc73f853f0dde22661fb8ac88ff726446ea8d43007504f609e8c908f231b1c3ac8cad0e2d1e3e01d83991d55034606e803517ce0cd475580d106b10bbe71c858684bb1d2c177829b04ba233235dc8990d762252343c55f1e2d14363748d1f036a143225bc1951105086e0ad855d0f1e326a023c79711721e42021c751054a23d452a837315f211fc60c84b7169a00cc02380430ff61d3c52e832b04361a1a14cc2570531102640f8408916f342c45e411b801a35ca076c325065603b408d48a789fa1634468487f8f32176c30b478f89e238543c781ca8ac7056c2b147918f2200ea109c677036631cc109887f1ba922966ea8998913b19e420b855d0ad521f63c587891c6e2b62436c3091329219606a8e5a90ab223c3b788c090a714e42a588a4909b08341028065019e11a40174843806a00dc383886690730b6c16a8309185920de1ad8e1e8c831dec3488747152116ce3ca85b314821bd43204833852a0c2c68a4829801e00ba40cc15b060a157c33f877d00362a74147808b07e600bc085810d03e200ec2748ad511ad204633e896a9017017c2a6c54d133d09f6656827c8f9b11cc73b8e731ad102b637380ac8e7302d405c855f00411c8e28e867d09d62aa439c8aab15be1c8a0c0c5db0f323c543cc8d2303010e4e3c58789072622023e2c6e90d391ece1138dd1178d1e7e774885487a70f4c5ab478f851a1e6c0ad88a707922b7c6ec476387da206420444d789ae16b42ff474188d63532154c5b105511cae3f6818481a3043c08580d108e6396a394cea51d2a0b52054c0f301ee02a238fc00d09890fce27683f308a51c4e0a9877e8e1f242c42444c58d3a1a8426284748e0f379c199407580ea01c447747058f161bee6a0878886431d6c19046bf919e236435f88d48def23ac46746d58daa383c2c28587098600ea36ac0dd122d1b2e3a885e487ab0e44183815b07aa0f1411a889c85e31e6477d82f08d7716ac2da87288d671d9c6d646659dca352439a44d18b5a163c26885fe8133105c338865708fa05e433286b311e614c45e8809902621aec39b8dca8d771d445d1833b111d1ace33286710cae11f40bc89ad15b23ba4411857510aa1d442ee812f17460cec42988868ccb1f142ae86648d2f1f142ae84170ccb1524338808d0a52132c6f2465f8f121e2c1ce8ad88c83220473d803a831b06340f2463d8bb614a476c8d868c631b2c556462d84d239aa290c5030b8201d4290462b86da2a2230ec58b0c2917ce2ee8cb484a3191c12886428be30db476844af8dba12ba2efc55d00363af44fa814f162e2b5401d45d5857a1d3a2e7c79b052a13c46a845cd89fa27ca2e1c7510a061d3a2d9c7951482166644087888af31d6c54245758bce2562153c73315521c3a12dc2a704b515c618489928ad714b4294808d1015022620e841f0111158e2af8c9a8a4f172466b451d871a0e3c01d4515852600ba286c8810f1d038e071812b0011038e5a4812b01c512be1b58920895325cc36d8c30894f3464169448798b60522242c2e5053a3062240c6db1261032e37384af01962d7223fc751180110e62e2836d0ef510ae0ad879b0da90fa63b0874b0c7e0b221eac15b060e0f221d2c681147d047e08f874515150e0625b82490f8d0c861b68a50863f1b3c1b58778863716a42938c890eed0c062dd8c5b0c010bfe151805905690bc6440878c85cf02440668e5a859b156c58b42cb918e137c46c42c18eb617320fbc76303ed08461738210855f14e42cc42ad96760f52139c5410b6509ae3a085f084bb1d2c43642478eb217ca10fc7511d7d087614e821c83eb152c0fa41958ea22efa0a2c769108504ee3ad89e2824715444bc411f8ec615e2078c25d0e5503660328eec81a71d6c647400f81a6003a066c0cd001d019606c800e80c7018c007403d807a003a005c00b00c9019e005806681c7002c07140e580160392004c00901c5026600480988137002404d40e98a9e2eca051c0570d6a2fbc35986ad0d4a2364467865d01d203c4450813b0146151c2a7854b118e217c457814510de3c3413d86bd11d6048c1ad811f1c3905160ab88a10ea2006c4f8887b028a065445985db0f260d6c2b182de832b35d446d88eb04121de20a2c15700361774046852f016e103c031810b0e0e0ab41d240a381e2228417b88cf01d204ec02b88c109fa1ab428b88d90cba1a94051859307d208fc0fa850f0a22065438e8715115e0f9443782730d7a23ac36486c70cfe048c10f87890f4617d40a2824704d6044c3da88370b9d09ae01d87050a51091e27484130891051627e85930a1e087c1ad848107ca07d445787510ade197c3a3876f0082223c48c8c51073a21ec01d82c5028a1bda10fc5a90bb63c6c463412391d61af410f40a38d5a2364467865d01e203a409d88a100ae2fbc07386a5048e028c38b86bd02460d6c10fca710f16176c3d141238d5a2364467865d0d4a03c438b86c90d961af45f788a105ee) (q (ReplayFast.packedGroup 6 0xd3c6ce846b12460bbc233806680af04fc02480ff00ae21ac11e80911cb6042c1918a7d065a0e6434f4091809203fc09f823d10d6021c0488ddb10be00ec45e8eb50a860b8211ec9231d5e11c46f34057914204fc02480ff041221ec11e83a300ae33c21d1c73d1cb60cde03582de847b042c1918a7d065a1a7209fc04901fe08f423886990d2a0cec19c8e37042a18b409f803b073216142c5810f156e25f430583371cb601a461783a2866f012407f8eb10322237c3a388db11422ff443d423d8b12012407f823d09961034177858b1ad204fc19d820b0aea085c1d18e5a847b081419c823d0d41034602480ff08e624e42c380d108ce0cdc60a44679ad2151c463433789960814739823d066e2fec48f43a5809203fc1d284611c710e962be804901fe083402b86a085c3034402480ff05c238e42be892285c3012407f80d10b160e94015810f0b3e04347078d931092231c43282e100761ac44508943010e38944f7885e874b012407f83a5041a1c3a1d2c0d10b161d143a883a508e2250c2c488bd0b520e8c5028e5a874b012407f803b0416242c70740d1809203fc2308467001a012407f806712720e9409a813301a10e9649c804901fe139c60a8d69074a07ea273c88d1ad23b1c3e68205047a09a419b446788e6003402480ff08ce019c49c85e70aea082c4358e8f0d462b7c4c3833688cf012407f846181ba035c239804f1dae3a3c01784610075019e02480ff00ce0b8475a8587042a1d02170c06b009203fc170821508e2250c2c484e711790b8602480ff00d60cec6a6820b092a16242d4857504a32f1445e406785c2119c128810d00cd119e1708e5b00a2162c3a2851084a3396c02480ff074a085449c82510676082c2ba425185c222f402480ff0e8a1d4472d8939074a085419a822f04a10e9649c805718bd0e8e23388bc85c3012407f87470b0e11ac2398e5b0daa014419e8d9d11420bdc15942518b52147c1fb88351cb5071e42f88a1009223040e388c7077e37aa0e3c04911821dc415d871110be17d42d9879510aa071c28688cf11aa094427883a305c20e946d843a38f2a0e8c54a42e18ac221ea128c8bd0a06150c30f8751115e1334330897304a2148431a41c78dde31ca0c3c1c7030d08b62b9878d045a0b4c1338ad8845b1e2475d8ad882830124460413d828204f20c9c2e1053a33a44038947032623ba0bbc17704591c7e7578a6b02021c7a25fc4cb097e18524c3c8b3185125f608783588e3f29f438f475582f21d5453b490f82fe1ea235dc037006a1e3a22ec7590e5a24720b5cbeb05461aea002c1a302d6001422e4907838a198c189899b13a10d2e1a5805b1b16020a167caf1164e020c1a48d8a8167023c58b8531083a37a458382db14ae02cc1678065181d234604f8af100d61f42152c751129e0a9402180011699074e33481d2912b104c01d4887844e309441e488585461eb243aca5701b121ce1c58a7290a32b445718602909b19143248621080d20a6127898490232d4c302418b8d362e0439a40478f2e011c0c58ad8808f1e5c65080468fd30404004474d825e3bc2011c54b05ee008c1a58c2500c20ae43a682a10546144c28883e701ea1e9c1da87e904f60612096c12102591e7e36388d10f3d1ebe1b68bb8836b06d43c6479f8d8e3014200897d120e1922303c7330c0e1cd23c2c7070eab243c19d46bb8a0e1d3a28cc3070e51131628c84c4896f0a54408449d853a11fa223c4f10cf61cc21c3c20b040a213401d846517ea20a210ac38704290e4e3cc875508960e4c381803a8887057c76043fb8b16128a1cac1cb05990d9e1b388ec85eb22043d142f38e361c5c1138489120908de3d787e683f3188c3d640db8ea212d406d41e78ea201f4163812d824a2f1205ac30b00c602d2094c6710f3e04b4683813115420e7c1ca81290f0a09a4377835b03f21d5c1878237032233540f384470886186a11bc75105ea0fec51d885110ea393443941f98ce204b4683839f14760e5409481310e061e1413486ef0f3e01243b8889d00361d4446f81f905e6237435d80b5096e0adc28783e50c6e08dc24e8f2b0c9e113235dc051130d0bce33882f30abe0fcc05b810d0b4912de0be81d719aa0fdc44284b713761aea442c885110512de25b851f13762252096cdf70ce219444068d9b02620e5446f812d0822221c028839f1476261e69282b2910f06b472d4885896e221c2d58884930737546ad497b8ce2105c04b8ddb07de3bdc1f14979831219cc6a248458dce1cd2371c301168e26121c1c033070518d63a884b50066211437186610802191c3a8874f02da18d465b49738cc227fa4b6c4b50d8a23b24afcda31101205e001881692b306841b282c490ff0d9c04983b08ccb02b437386648d1b156c0ad887e86070c0c34649538e022b624a8c5cf085615924a3c29d150d24ee01988029267115c2c9856e922f0a5460e469f922e1a7a38fc20d14d62ad438f48e186d22382497c75908721cb43e340e19dba03822ecc03b09d6176469f48a380ce39a240bc81707d914d629a8b9515d234d22b9c78d1a96228a08ec5af0ef6094c67a8573023a2612075c04101d60322495caeb0191249e2ec8d1a924b019419a491d8872094c476491788e200ea271c9570f8e138a48ac4e1004e20aa488c39b15a51fbe3f788ec921f) (ReplayFast.packedGroup 6 0x131c1cd809b0b52280c0248a9700ce2b246cd820d11b1026e035800918a216a412880491182176c0478085918e016e58f885e801301341cd800900b6021460d8eaa810b01240718029020229345ef405b8d7a0e6c16d81911a261bd438181f3119d0026026839b0092015c0bc800905b5015e19987e906750026024839b0eaa33e40268dc3119e1af446a81ed0402098c01d86f5099605d402b805b01360c1c05880ab0f4612fc4be88a90012259202dc04907361d5467c88c1011e217c1898799163e231a02bc8d90cba01241cd875519f2187c03581631182013c184830510be228427e854f0d2615fc02d8da905460d52026c39b009200dc01a804d026604ac3c2808b012e3144702878f066a05dc006875519f20edc02b862f19160c4c6f0867303ca108442384410c6d015e0e38312809b0e6c16d804d18a21d4c0978179067501361cd82db03221d4446a86bd009a03640d58a5710de233c3318e2a809b0e6c16a82db006a00dc006874d1de2381406780570dde193c32688e3009a2364437808501ce2a5c19983bb14f9021602488c1117a140c334839b05aa0b7416d819107ca0fbc04288af04f6285445082f1056d039e46b8636810b22f428183cd07ca0fbc4578ecf03ea03e4289805916e6073202bc037001a1d34702839b05aa0b6c01a870b037e1c843cb87270612075c0e3863707ba36fa027c04f116a0124713404f8e861cf40278d7510aa015c35e88b30df21ba41cf88cf11b219740738085137a0b6a042c04f1aea215402b88b30df20e7c04280e7119e1d14035812b012e0cd445e8107140e0fbc457414b811620e2083c04f1aea215402b88b30df20e7c051808501ce003446786e90e8a041c31b814b185a1a0c16d8cf903b6022c6ce83128297077433f806b012e22bc50388bc820f0cf40278d7500ae1be446786e911b2197435e87430e7a05f44de804f1aea21540738cf905ba292a073c0e7009e02146ba80570df2215445980a30dfe1d1408383e517e60fbc1f88e73115e00bc074854b019e217c0a5850f0a26162c0288110820f039c02780851aea015c37c885511660e7c46786e911b2197435e874306661a641f183f70651039e027885510f60cf46ba80570e02021400686f90386233c37486bd0e86039c08381db1b3a322c6868c8310de05f433f81d883b7021402780571aea22cc37c88cf0e8a11a455a83e308960fdc20788bd11ba0efc5164107809e039c42a808500ae35d437c88cf0dd2236432e86bd0e861cf40838d9d08d20f8c1fb8642820f013c19e8d7500ae1c04042800d0df2070c43d88cf0dd2236432e88b30d7a1d0c6458d0d19060ca4437817d07ee133474d808d1b7d039e042804f1aea015c37c88551166028c46786e911b2197437f86bd0e8a1d0c1f28bf307de0fc41178e73115e00bc27a80e9020e217c50a8329056e13342f0855b0c2902160278d7500ae1be442a88b3073e1c040738eaf066a02140fd887b03b6254c3c681371cb60ef419141fb97ce0cd416d82d5037e0c141ac832305cd076e02788bd10aa35d402b88b3073e039c757803d0df2233c37488d90cba044c35e819f8e861cf4322864314de06845f54085809e21546ba805711660e7c0738335067a3abc3a380851362217a073c04f10aa35d402b88b3025e04ac032804f1aea015c42a88b3073e1e340278d7510aa015c459839f14d6230437c88cf0dd2236432e81130d7a1d143a1873d0e3e112c1dd88c7056e25a42a3850f10f60ca41e78b4f0c8a135c48d406785aa0b6c0df887703ba076c39a87a280af019c02788551aea1cf434e869b0416039c450819f18a221ec02b89190f2600ec1ad84c1066e14c202bc04f01ce22846ba8855033e314443d82eb00ce1a7402b869b070e082c3a3873d03f60d6c1cf803b08de119426282c71c9201ac10bc0631cb507ee0278d750f26067e0278d7510aa019c34e820b15b2220434d84c303f60e7c5f980e700ae0e1c19a833d118222846ba874505ee292c0be863701a219ec45c40e7809e2154033869d041635d40cf8ad901cd067e0278d7510aa0e2c3c940e7809e21546ba80670d3a015c34d83870416039c43d82e51102130c0fd821715320cf46ce84690e8e160a073cc5114060c744a68ad90849019e02788551aea2fbc35680a311b2019c1a8839310e6231c2d480e70f06067c54c8d9b041b088445740e7809e35d446080a310aa019c4398393118e015c7258ad918d222f41fb853e80cf013c6ba80a30d5a015c42a820d00ce197c48c87a30bb63bbc26c8c6880cf013c45e8d7510aa1ab4051820d17de228417b80e700ae019c1ce8d2a80cf230443d88a11aea236442a87470e7a0344634835b073e0fdc03382c717ee00ec29f819100fa12946fb821110dd08361cd813f9a56034207fc12106fd03463c582f50f25024663b82f514e5019e3a3873d1929015e02788551aea244443d8ad3071622841758923001a083424b84c106b633c43a3873d01462a94684404f809203fc02b80dd00ce38e4106804f0d462984678823b08e208546f383a6809f015c02480ff00ce38e406e80d7074a013c4848c61005e00ec11c8aca80cf012407f846100af034402480ff027e015c70783350672212410286d51ad2019c01d894311ba0b82033c135026216245cc8e5a80af015c09f804901fe))) (q (q (ReplayFast.packedGroup 6 0x157c3cc8a9d098a02f404e810d071a17842768d54898b157c0ad8a9d0d1a04342ae801b1a621312181c2051ce608541818ec889d316bc2c6854486330c640a044e784161c0434e438795b2254c5ff4319870e128a0d0ca6f034218843d641a194de191432181a10631078e2ad81bc831306240d681e2869f056c25b821509ce0d3c52c44e782b611b427382c11b3a039401744e79d1e00ec17a8338896f0b841ce84b6897f31e4678869b05c20b1c16082150076367449244978d9e23aa208c8e715161ddc3668b5285cb0b9443d404b82b6157c02543418d363b8c160802e837b072c0de41f19202294c47640bf8abe2a743be8497097e02fa088c77713ce17fa072c0d71092044403182c70681012e00d8a9d156625e4025841101c902fe2ae801b098a132c05f803b092e042c0f844cb811a13162ae8ab289830b8419c44bf803619fc274855f153a2b5454144bd8ce6107c2b544b9994a00ea25bc46d09570b84254c2f10671129e2ad882c894316ec2dc87730eea1c6c1118cad127609f224ec2c1067102f605e87f90c2d0fbe363865d0ea20ca46c483df09fe13ec28084b30b760fba24bcceb1145124632e8bf88913035c1a042fb85f621ba240c87b0012223a23dc215066911e6027899688eb2bcc6354297809e2db2119c32d066d00b601c80370de219bc6cd8ac904ca1cd420d8233052d00a60168029071911ce20e83e28467269c119863688e319bc3fd446d85ce0bac017446b8f3612da234c2e705d614543cd8aa90e760854307446781ba0bd419b446589d60bc430c44418c4a1102115c22b050e219a230c86100751176032813688ab13c450744538cfa1e6c14a815312d61dfa220c62711f909160708337092a091215bc03b13563b942294155856e11044d140b582aa02d2153c0d91d561074095812f0a61015e14a80570f5509a633e82a70e6609a454f42ed83360bb2229c32d0675113e35486a70f75112e2d487d082ef00d40bb81fa889302cc0478e79085d0b4e652839703760c4c1694441885e1bcc6a144398ace14a2217c2f705ae00ea212c19511791086377866f0e09105637e8090881b257c3c6413d8aa2137c09e89d488031d4467943ef880e206c40f87a9033a1ed21eac61f0da624c20dac1b51a3e220209ec13d0c090f0671d89530bd10efe03d87a8877b189c31289e113ca08345e5804115dd0eee3108272876f0bf442f43a792b6260a1d2c1b9094d08fe2558c0d047e2ee21d1c71709121c6a1d0c7510ef5055e0ab82eb0c290a1627d8748850716ac142427d84fa0a0a0a6c04f0299097e337825e84770e1411d439f8dd62332106c76b04190e760148ed6871b15a42d243878ad216821acc56908f10d562b4847486a715a423d43418b0e230219cc58111810cde2c288c086633a34460432d9c72230206ac0d511810c8e23688c0860715f446040d781ae230206ec0dd11810bde2f388c085eb175c46042f18ba62302177c5d111810bae2cf88c085cf167446042e188e2230216bc5e311810b1e23988c0858311ac46042b7801a107423e428f8ece0b02142c58d0a69064e3ae819284c710bc4ce425d8e7e0972130c2e50939097e356866484af1d9c48e42518eb212a211ec75b0a4d08ee18383c0847300e4279422f8ece1172110c767125d043e08788a8842f140c35c420f809e3c0a106c4fd12650806336830283ff1d844ac41fb8fe2210a0f6c687089107763ac848083b71d9c21c41d98f320f520ebc6810bbd05d61c68d46809b17b4026412982ea04a20e3c51d0a31070e3ae8cfe838319c447c41bf8de210520bac679074105ce3cb817282c719fc14741618ce2083a098c6811d79041e01682848203156449340f987ba2242072c3ef089d038e6ea826481c3162446040c18cc2100443186290db61b7457240b1859a072c0d7808f06120b5a055c65d0c89026e02788d907be233a033ce69042d015e0f2830b003d0136209855d0a5101260708650808f1a0400d855f17d1002e00587950dd2011c27b8598808f002c3ca8a9280171ba4356869b0016115402483bf00ad002e37486ad0d361154026800b008e09843c985a900af013c02488c1056e13f42b740478dd21ab4026869b00ae019c0248ad9190e1e4c0238bf3007618dc098866f155d011e37487930d5a013434d8057008e13040e0808f0a61015e48c8cf1041600ec56c805680171ab437480470d360134024800b0f2613dc04d839b073e0cc4196803b02c211bc26084650a6216842628d7b0221026e374800b0f260d6c023834080171ab4374887d008e1a6c02680490bde2b642f6878702c2082c07881ff04be026c33d87350b42124423a802f06a6002c072811081372e0439a867d06260b4c3ab40678cf60124023855d00ce124425c8d6b17e6113c410863680cf157439a825704560a5c00d845108a6104c5f9405788de13047348530809b1ab43e24009873601244608751009a0024628806700ae081c0bc888115b20b6c46388dd094222f2033c39b01360b6c0338eab04be0cea033c39b01360b6c0c8800918a21d4446a80c100ce37f40dd886f119e198c05585b312062362055c5a90092230402782b71795019e1cd809b05aa00245018c51009a00ec44084c7097a02ac199810107760344564896f00cd02ae0048c511102231c026803b097a) (ReplayFast.packedGroup 6 0x167602789888b33013c3bc4589809e1e022c3c04f0ef50c9602783248343246c0d08775058915763cd855c82cf0d8c51281668b0b16a40704583885e0b840704581885e03822bfc04f119e09443e587f30f6a209446a8e45115a00144e841b5853e0a74447887b036a00222aece330e2613bc1058d9d066512062a08cda85631e6c43c87310e6613ac2ae40f7853a263407b82b08363013c24088d4812334240d881910366024441b887a89031d3c76a829d090113de0278cdc84ff013c57b83a918aa21ec14e8c191906263447680f7120a08a45d54167809e2284447836302cd09264508751111e0d8c14f833f14262c646d584f704920e043fe8c3f04fd02be45e887b10be087c0578ace8afb013c28185bf01a6252c11e82530dbd15de492803a8aeb0564171456f84160dca2aec28d00750cc6198813689ef013c2f84031809e00c465684f6890f013c24344438886377a1e2c3c50426007a293c88f18fa21ea1cac79b02b6226c1ca451f8e122744512824f17d513b60478c0307290e8602785c907420484407432d81ae1abc196412785de15642788a1f0c2a0cdc3cd81268983013c6dc448385de14aa22cc2ef11e50b8e1a882e281c71e6c14a830508b2038a22dc0dd08ce2f9c23643c5852a19dc4d742b5842a00ec0a983c480db0a7c02f854f09fa27cc2ca8593162a144c59282b516e22dcc3f18b7b102e01b40a4880a808316bc3b387770dae094c49e858d09fa229c3718bcb0ade0c0412d804108b623ba0cac5b5032a0fdc47f865088b3054c1c783c880af19dc02b8ada85c708541e3405785c6064402b437589fa27cc2ca859305c633dc1128c3280af05f402b43178ab21162079caf70c0a1b8c5a9829d00c203cc15942bd9c860af414f84c105fa26c428f8345068e0c5c1bb837513f625245a88af502d20fbc24188ca89832174260885a89bf0bf45e142bd9c861d4444588890cba187c15e8e2a8983187c1f7430386060b841ce40bd811e130405e8c03112913062ae88e4857b1b1c15e899689631d443bd835b136d124e26f84a086e710bc260833701ba00ea152c7690a2e295447a83730b520a9222cc5f3020200ea126c11516e20932195c7cb11da1eb44828593169d012e185804a81870a7c2df87511c6a141429a8b25041a189c47d8905018611643448b83065505be515816f038508de3b382bb075216fc11e8c6704a60d6c4c289b702e1029603d8c6a80e3004c2a680a5029201c411b444f89260d521b3c9050f860d9c47687ed058a065c0c240eb81d62d3c57543838c460d763d4835c833f0a7432e87510dc20a0c693840314120dfc0cf436585420a7c3a58751125205ac3e583830c8e1fcc57d816c812716c4049860086bb1f544768081128d0aa614e82a90b1a2c7c27e876b162a096c3a787a90f5a0a0c3ea87dd010232fc54384b101d5036e3a880db09da0f0a121c48f107a0d2454741f78ea213f412d829d162a1d3c29a81f70cce149c121835d06c907de14e8751162a14d427e81f70f4e15d422780da83ef0a7427e8059169e0acc2c9834903ed15d63d687a70f96113c60341f98a1207e43a745738b1a135c28787510b5614fc4fb8b970ac21d8a276ca8d19cd12c62d684ec827b16340fa813c88bf16341e8c5af09fa1d9c18084b10ac2143c2b782530e5a0f4422f4569815a329464341438b7216ec6ca85b90b761f0401987d910060ecc0a185f9173614422b3c5a90b760cdc5cd858b0a2115862cb8654845f16342d787670ea208bc0ed87db01d713f407544fb8ea213ec2da896307b61a440ca8747096a2a3432086de8a7323b43e587f70fe614e2271c6bd113105963b2875106d2311449086d9053a325c61d8c3f169a2d7c0b282e281d714440758bca808b18ac3a784e3008a180c0a18a3080ff2d9c693804500fd15166ca85d48a731d9415d8751065238ac1fb80050a7214c2169c0b30fa20b4c04b8dd500762dac20f8438854b2be4152806b013e1f4215ec5bb0b7224841f782bd049e0a7c4c244dd9cae37ea1d6c59709ba0eb20b3c29f067e059c4dd4539811e241a098c131072914d627e85951b8d147e360892088af36341cb8394834719740d14409853a14e419385090c461eb403d8e1887af13f43b385bf07be065448083210ef60c7c204436586ca11642de8c7f0aee01ec495436586ca147c1b34243853a30943b5825b084e14e464683d7187e01ec3538457041a164c606868f0b7a2da412187188a4f1b1425a896d0a3f1f2c3d4881d00f62e4c2914519824a20a2286c2ef0a510ece1d98ce1076113d609684f5076505be0b781a489ef0e8c27b448f891a123c4f241a38a72025464084fb12020c7c47687cb06be3624612862307861ea417f8b4f091e221a0b6c16d034510263da8003081113de48a871a87b717241ed44f58b8204545e244f387ce0d7a1ebc76b053a109c12d8b15187e07da1b0c8ed00b21ea21afc2a1110903163b780c506c103be1af8bbc800f05a43d280070f5209ec41f86310e2e0e8c355400380060f5c077432d865a037443c44c3873204da239cb5315c62a34111440180d610021acc47306b200dc2618a2289530c8c25444ed8b6223b21b3c36506cd061e0c382c489970b04350432d81ae0434563832c898b013c3bb410d858e1a6a05ec14f099502760a0801b02b6)) (q (ReplayFast.packedGroup 6 0x2e141bb885f0b12046440540ed80f61e6c177867d052a03b40ad855b0616185c792846c81db007c42f81e502fa27ea03dc79b05de287c03d82eb12dd032600086ad00f6145c2fa88cf115e223c0a28099004221bc72f8d1110f618b45c285d71016217a04cc6ad0f3619f414a8cb3001a1af40a985a506b62d5418283c880f71e6c1778a1f08aa0a4c2364061919e22bc45e8e4512e6235202ac8cf114222bc45e888f06c609242668145064236ac3308541052e26ec0e488aa808b367401781fd0e0d010614a846b0f363674134896f02b21194171400d8d5a0ac2000c751118e010400088db0b5e22842a388a70b1a0c0403080590ba21a2c2d980c90fb6095a000c8db00020114020866f03a22e8c44787a10cde26440068099041208e42cc86bd06850036337814308e20bdc006404591b6000433781d10002010438881c50492047445086290cde145c4c88ca5007610bc06e82d3066e082443d858b0b82166414e8b4f11a22d32020c041118d003606e86bb001a0912020c3a900021c4446d80450b5e151c453858d00be0f4442f8041062a0154140821316a9011646d83a9000219bc08e80451746223c088818b11aa22f47128e631a0a183c2d08253047a1f2c4c2829d04b601ec28287ac808b236c337804511aa073c293888f04c20a7407688bd1cc6341428281f10417096c1df40ed994a10bc07641cf9822073c0e8c04f1179073e1528de310f5062e4c88155042a0adc01a82f701d9047646e872f08c61552088c66f0dce02b435684bf0d36208476e863711d2113a076c991042a00ec06e80e1066e043c4584045852a19bc37386ad108a011425f85690c6e10f44dc40458cde1b9c1e04005865a00141a88d9d06820b043768580800b0114002408387520aec07684fd02390116041828d085d000646d88c70e2200040888ba30a8e3b0c46788a110de18ac11784af0c52198c022816502862354722861f144a29b41ad85a90a71050e196814282cb082470e414390d6160c105411191b6231c0008ba307523b0c467886f0c56198c32186630a8e18ac1d487110d0a1ab4088845f10f60cb414e819b1cce121423f8ce906b61f1c47687b50f8204343fe881f0fb21af40e8829b174a11e4324884d16c210b40748566800b0cb4041884905ae10bc48682150dda073a000c8db118e1c44000818b062a07142a388cf114218ac11784af0c5223b401987b50f821fdc3fa881f0fb2011428b814311aa391430f8a2502ca29b4002835b041215fc325866105a236341ec850f059e217a0a1c711114212bc0228315045e1e840e2832d073e050a022c62b117a38947318d050b3a2e5466084c50ac218ec0224143914212bc18a822f0a2e082c104887b0b0e0a74162814305bd082e435837300762adc1cc83348317071412440018002231a076c6ad070a0cb4086833b0d7a1a642c284c4800303b4000851911ba1c4434288cf117a3894682887b09f6094c15f82ae8003000407688dd0a3204461c287110d0a1ab422f810d065a1af438684c505821612076c00101da231a086c32d1d5e1a7434d8341021a082c17083510aed03b628b82950cfa233c315811111aa187c53688ad144a16ec1ad80ed10f60a7423f85450b5a1ed44e8864b09fe207c330840681db05d4076884b1b3a0c8c20c83f107c504462a387110d0a1ab422f832d022216a4041833701c212546ce4111898a044435e858b0ade1a72076c38518aa110a041c32d01c20b8423d4001918e000444788dd053e233c45e8e25172a131431d85e88003020c0e2888f119e2354722861f0a8e18ac6088145144a23d42bf80330f821f2c5aa86610fda1f643dc8001115d020e3568685052a19f4388888f053e233c2a3845f0c5630440a280330f821f2c3f687df0fb21ee404183050002062c37588790a3a31ea000c1c508520064000408390f62d5457c88f50b9603b2000c29f0a2e071415d81d710be26c426f89fb068a020c00081848c87235458082988a33233c7128a6d11a90f06356818a85332894536851913a1065669183c10cbd057e1c28c551bbe0ccc0af8299078d05d643b81751349013e027819481e7013c07944b1809e12c2061c04f018503ae02780ea86cb013c1b241f7809e07da0fcc04f03f10116027804480ff013c03f4545809e1512204c04f081107c602781f08c83013c4734003809e000a208c04f08210fbe02783ee8223013c08841a3809e068a1dec04f077905ae027816a800b013c0024261809e0982180c04f06010476027811c84b7013c12d4635809e1e421e9c04f07a509f6027827c8c5f013c49a4043809e010a076c04f01d911fe027847e890b013c242462d809e307a128c04f04a118ae0278cf4847b013c11e4629809e18aa257c04f095d170e02785c28643013c190431f809e0c7a307c04f12010c6e027831a8a13013c2844603809e225a123c04f048d094e027825287bf013c1ef4505809e1412157c04f055d0c9e02783268c03013c41d45ff809e365a2fcc04f1b5117c60278b2e8bdf013c4a445ed809e2bb22f4c04f1a4d179e0278ca68bc7013c4a545e1809e32b22efc04f193d175e0278c5a8bab013c6c445d3809e36022e8c04f17950ab602782ac8b83013c4a745b3809e2d1a2d8c04f151516b6027874e8b4b013c49045a1809e258a2cfc04f12ad) (ReplayFast.packedGroup 6 0x1864024885f026a1ab429d895107ca0074226863715822732023c5dd0ab2186a021c0050002011c064804311b503b6592886e8087233c44781450e5a010c450816703b61fba021c8cf115e120445e888f053e162c27e854b0bce27cc288862310be01440218bc110f50156447829f00aa236a064c8db00020014467888f019222841b1833f01970ec41d784fd053e0acc02c8e350a12188c3d485de819313f414f88cf0cf600342f288d480fb19ec27886ad10f2111c39a810101e200ea023c005008e01f446d80c7919e22f424088ae80fb236c03e8005119e22844478363053e083c062872d028a2c642b680c703f21f2a03ec8db0752011c00280010bea233c44788af053e13f42a585e70c3e235429a800d0cfa00844378e5f10f62e1442f805f01d2004c2a683eb049a137a023c07d008e02b600288db117a0d8c633407d808e000433d8005001a012646d8049053e015646788bd1b3e2352024c883118a034a023c8db000200b42ac8005111e0a7c33d84f1119e22841b1833f09fa36ac1d8826d0272185448988d50d5a21e4303402d8ab213c43cd8c9b0c2605640e5896f051a1152002c0050002011c02a80c9005a0aac233402d819219bc6ea807d00920bac236896f005a041c01d404980fa375402480550cde0bc4065407d9baa02b433784f100fa11b40ef8287052237340df83a680fb13c4076801d02c201f2076c4b90cea0bc425481ad0465032605680550cde032417a80dd01da119c07082eb0a3633ec4b786370c162cac0bb40ed82a2037417a80370cde13c42af81c102ae18544b782e708da2f9c1cc80ed108a11dc07040c98cde3754064802d00760124175846d12de041e14387330c1a1cd2024cdd50cde00ec02a80cb020e012424441078cde25bc7738606805b02b402a866f09d60bc406582eb08da25bc0ef802d01db08d411540cb80920ce2064c4f10abe070403ec1bf00f902b6056838908b502b63cd866f1baa02b40ac80c8815b1e6c3378dd5015a03264b787310e6613bc28a40ad8f360bac1a8846508c102663cd846b1b3a245a02ac66f05de264402a815500fa0374233824505d61b9c356834080fb19bc1d382b680ab19bc4c882ef08b2329401d80dd08ce0384175846d19f625bc75c404791b6001431c80010e22015402388a1117a223c1b18249067e2c645098321053e36ac1d8826f0702177c2ff87e100fa217c2828a2f136a243a03ec5f5013e01ee6128146808f000400280550cde011c02ec85f1142285c44740478ab6011a02ac5f50752010402a88bd111e23547318ecf00ba22bc03d885f00fa21bc1e2887b16aa276203ec05f053e27cc28287c9170e32c4038407b80aa22f4020888f00ba22bc7678e63053e23542fa806110de141471a8b3b164a189c61180990b1620c41f5807b0a2621ec02c8af903861ea403e819711d9026668589e507d6110203dc30702b61e6c232851d0e510186447804111aa22f43cd81c5078a245c43d8b55067a087414f850504b628bc19287b104321caa02ec79b0cde13c40df83e10076054c17a861905d611b44b78b7680ab223c02e8b5500ba21ec3378055053e116445782ef0bea1c4457c81c300d6064424185311ab603b42ad83f70d7a3754437885f0b12044c3368013032e23dc455405d8cde264417780e308e214740aa8153012e295c198405588b214cc42b804789a6022424140418f3619bc06580ac80230a74176400591b600140208011119e228445e88d5052e187c19385e905420a8c25783210a3e2fac01986630c961fd40b64011919e145c0208005000217d44508e4511aa187c00888af0cc211e419483ff095e1ebc51240118002156433d88a105de270c512887b06b62e9c483848310be049c18b886f00d6153c26f846d035e0a2c008818c8083233c00086ad00aa12dc438803b02260014020832d0bea1c4445088bd1cc63b3c14b84af0f821ed43e3882f10561edc02388af099a198469d86030a6e139421a83e71cca01d443d806110bd011e76788a100021ab425b887100760cb433d804702ca01841cc89451d5e0f94073404788523b3c2fa81c5008e006442f88d3128a0174245859a80c321ac01d82f502a2022c261404789e2011a020c6ad096e0cb4177833701c20bac23682c70682081443c8e1702f50016467800100aa01ec002806100aa000403d8041000a10a404c885910be22f4731886f1c8a235402f86630c3e22dc2d68945170e0a8c04a848b15dd02663cd815d02b6158c17882f508da041c01d407b8d5a12dc10a810d10f2119c173830308d9001602a800105de01ec002809910ae010446a885f10de22bc00986630e12289c26f404188d619f40208d9d05d625bc234409985de1e6c0ad8d3f0ab6185c27784eb08da367410a8bcc800b0bbc356832d000a1c34173833680ab236c00085f50e22032408c805510a6233c45788bd1cc6223c26686610a6e2cec0308cc1184617244478145013223b44378b25120904660648001023222844478363067e2c641568a128233233c731888f0232111446a41198f3619ec27886ad001a11540a982f5052611b430c40c980021c4406482ef1142223c124829f067e07144d88165059a217a064c00100f6032446788af111e391446a861f0cc20a7c71a84ff0a0219140ee819101da00844378e551626)))) (q (q (ReplayFast.packedGroup 6 0x12c27e8060803b003c0068005003a00ac01a8859117a00dc18988db18ce0d6c23a403789fa19bc4b381b311c6293c16d83f700d6343a01ac02b003a00340078005000200d446d8853117a034c2718578806b19bc01a84f10abe097c0e088a501160e6443a403592ce238c1848a4f14bd00ae007801d015900a663388bc803b003c006866f000a00043cd80e3005200ac0a9838f003a159401a8037021e0e3411884ef093e186c073813314ad00de0a9879b179e1db4097870c803b0004006800f0f3600a4015838f01c6007433784f102c200d408880d914ae0e9463a8ddf07f21c3201ac001001a038c014800f000a010446d888f10b213f445e802d91aa030c437402b8cde37544cc8d431592159401d841b098e3714309861b0e6204244b7402981c61e6c0ad8307113600a401b81c6805319bc6ea803b0ca62b2427581b908361cc4043896f00c61ce200fc8db16aa3922007c001001a00a4007802d003e00e4189866f00f6236c01586bd0ca60644450887b053a2ff2015c2090b49007e000800d000a00a4007802d0cde1774479801f0072010c1878979006a00ac356896f0d6e2a5c02a86bd0e4a01240f5863306b1015606788c31a9e396c08581fa8057007c021830f12f200d401586bd0dce012420e87bd054d01266a780651cb601a408288db026e0d6c2d24043873210fa015c66f1322230c50d80651a9e396c034810b00560d541fa86370d3605da01cc001001a00a4007802d00b9003e33789911baa00ec2388edf1dc226ac2a488c3194a3b9c7728021061a00e4021804912de003c19d40498cde1cd407c80e6808728ec4478aa3114100e633788c30ab6022405d852b00c625bc30340298002001400688db005217740a980350f3619bc4c88043042a114c01c89a302220d4c0238311056a0d446ce84ef093201244b783fa8093173442f4047812e295c22e40438052011c1d4866f0bea010444788d5008625bc016885f00922d5443d805700da21ba024c5dd02a6038c1c780971346295c0668136808700a4023866f115e152c27e888f053e00b442f805f0a26340c4fd402d806a19bc4c881e280531e6c33789911baa00ec2388edf1dc226ac2a488c30ca60f841468ca504b213bc010896f06ae3214188855b011203f2006c029001a001446d88cf114222f42df8c67052e1094262836b06da100c31d87cb06be17a2014c8db119e00a40168113001a010c0028001114222bc27e854b03ea14d439684af04421f2c3f087fd0f760d2402a885f0ab601242f9816480ab03a42798bba8053233c000867b09e200b40068043000a2284014805500fa0592014c4fd0ab2044c01485f310be21ec2a789f3053a16544d885ad0a120d24311872d095e0caa03ec31300f7025c1cc82d480ab177403d40298ab217740a8808d00361854014805480f702344aa405587e62ccc05b402d91b6233c02a802d001a001400085f5114222bc43784af03b608843f0854b03ea14d43dd834904ea060c1da8acd028d0156467802d0a2e003402180050002228445786610e5a12bc0ed82210f961f843fe87d70092217c2ab805505760d2c27e81f501d21eec1f3834906be26c202ac8a103b61cb4104887b05be161c14e806f0a120682024c8a1038a17d4388809f08ae082443d83b3053a01ea016c0010ab219ec278800d0086001401688cf00920c4c00e84510826103c01d8165117e2322024c07d038a10a4450885f11aa13f42a7805f0c3e27cc2d6859305420a8c14e8513095e1cb40ed8aef196e0f3c325402d919e0004006802d008621bc0b28663011e09c401d839705b606441338d2b1c6100b633d84f1026216dc209803b005a233c1048a2511a900b635687ce801b236c002802d018e00b41d48043000a00042fa800d0226114c1c4803910be22bc437805f09fa27cc074859507ce2e1c024880a807317740a9879b0ab6023469f8617026e13bc081838c801b00b41d48043000a00042fa88cf115e198427e854b0a6a00e400f885f00be03a41f3800d10de202c0098b8709be0454024c14900aa0d7c3f2400d8cfa0a5400688d50bca274414e819110f60c140f4403998aa02642ec8e55007221e43cd803b042a0a342ba896f0ab900b6000879b00860c5400284f10cf6233c01688bd1d9e16fc02486ad001a173c223811310de1af43318863174a02541fb80eb03da162c1f285631289012601688bd0b7e3b3c27e88cf1c8a2354024886f0cc61b2c10b8405080609ac096858880931e6c23585cf01320a546ce896f02b20f2c1e3830506b63922016c0470cf61e6c01680490192007410d80b91b3a0ee424d40c9805a156433d84f10f3611441f98413071a00ec146857481731e6c0ae815b10c2072a024c02d0ab21e6c23582950b4e0e340ac81e10ae9010e46d888f0086228419f8363119e032c00240438086236a023c1530f3613c40234043808600040a9879b0752044c01b80050bea223c14f88cf09fa012445784810a96179c45e86230c3e177446a85350d5a015442f855b011a185c297802919be046c211405580be03a44fd82b307d6089448287c30fc61fb40a4880b030901263cd815309e2011c76788bd119e01242c5805513c22edc356805110be173c223855f02ba21bc35e8133053602e4183887a80931e6c0a984f1008e22f433d85631936) (q (ReplayFast.packedGroup 6 0x4941bc85c70b7e1f2c00e809514de1eb446a85070bf1018600288bd11b6015400088d9119e19740018819115e15044bf83a10af6053465d805d80722352002c8db00021bdc02a809f11b2233c32e80030ea2145c27682e510f618bc23c829d024a0de45378005115e152c02e85090d6614d41ae832b00b20bfc11282b280bb17d400e8bb900af12cc4b840558002236446780030ea2223c14f8055117a015c46d814100ba21ec02488af0a1209ca02ec751063a003a02bc88f00aa22f400088d9119e000c02b8b550c5d015e0e282bb1032014c45740558006056c00088d9119e156c276887b1646236c3cc80490c79014e32e8751074205143cf403b844609f438d403986b60c541d482bb0072261431a86a50075010e021846d05ce08c418140498616027201dc4b71d4e00ec16080dd0e1901161c58bd2806306144c6402d8cba1d44363862f0e5a11e42e28985033a093c05586210f761f4c018802d109d010e177833701ae0dcc24e84ab008901062cf8524807f066c733829b01fe33a2018c65d0ea21b1c31784790b8a0df427b8199006223c4218864880730c541208d2b130a1af42d24037863a002200ec30b02b60d3c35a8bef08da0d4407240058616056c33f80be80071d44000801d118e233c42f88d905fa000c43d829d000a21bc0cd8ce900e601bc01b802911b500de1ef862b0bd617c2002c00310f600742aa885f118e0ea40e28029000900d635f8a7101460e1a016c7c30f7e1fb401a40058002233c46c82fd0cba231c3a888db0dee053400283df06f60de431584a10b6a1f2c2fe87b9103a0064016884c8007007442f88c70052000c15d8001119e236432e88c70ea20ea446d879d0dee227c5d183df0c56287414c85a91c4a057c46a8d9d01460b04265832f01c1000e00e885f118e000c014cb1f0281000e0e2801d0002236446788c70752236c37b814d000a0f7c50e835b115e3894425802900060b1c15e4035830a014c3d6402d8586029a014c38502ea212c16b83230832000c21c401d8ea20074467886f05f600a443d829d0336399c1648121006a050401688dd117a140c494825d0b5900b6014887b053a000400e82fb119e1d4401a81410a1221bc46c8e2311aa028c0cd82c91cce197446383a9005a145c0a0812110f60a7400088d9013e1d444478b050a8e00dc2c880f7068e135c0bf82b3007e0d7201bc36f15a200dc2c784d1102100de1b7883d120a21446658e12806b0bec4378001119e236414e875103360b24035865d11b61bdc23c86490b5224dc7124029918e0c1c01a814107222c2401488bc806b007400088db0dee227c23c8c551c4900b6273838b15b21e4c6e488b3029e02340c781371b7e337c27c89750632033c1ce802e8053100416a401d813e00043a883a9003a0b940168141118e233c46c887b053a14242a38029062a13f42c68b4f0b5a135c049819f070500a600088c70a8e236446781410ea20a74284809f0052145c27e858d169e16b426b8093070500b600e81c500021d441d488db0dee231c46788d9000a21ec32e862f053a0dec1bc84790b7223b42508a6f0bee17ec5a783ef0c421ea2015c8cf0c5e236200ec30b003a05041c88ced1bfe00a400489c51b6a291c04388b3007611bc051869a80531d44463888f117a0a7c00fc5030506175200ec00111b607141d48005115e02f400dce2501350016467800111b2197446388db0ea20b2c0a684a10135000600081a9000a0004006c2e51bc60bea002c00103520034002800102e60b92006c0010352001400082e505ba1e5c1c8822c800b001400082fb03520edc3cd829500020b94215891702b61c8a002c005076e0002002c001000a0b9400d88db05fa0aec006401b91b6000417280050352146446d86ad05f619f414a8b8b003620cc0b188dd0ea2231c467801d062a007c2c68082803b1a140d5871116ba117c00e401f870a1ab40868a4710f1007626589cd005e0b1c04380b4801b237471288bd119e22bc1d080c0800b000416e800503520b941ca83b6800b000400283b68017103c209851d1095001600082e50352023c00282dd05f6075c00588c70e5e1d4438888db119e2874368845e801721b414a867d011e10bc2988b070a3a132420c84bb0e6a25bc06a8066800b06a41728c0305f500063a88005001a00043ca86ef0cde1bec20640058002050400686ef15920fdc00288bd0a7e231a002c00d00021cdc002800b0282228446a88c7115e15444b0887b114e0164154400f828222f446a88cf0a06187c0d8400d8002002c0a088d5119e187c27e81b0800b001400087970016050427e887b11aa0a740068421119d003630f85ac800b000449f8001028213f40058009119e223c46a829f0d95000e2078a9a80031d4446d8001003a003c00288bd0412319a000c8db0752007c18a800f001a18e400287110002216427e88bd0b7e178c2be823d18ce094c63585790006261410588ec8003007c00e8005001e00340008099022213f445e8ecf10f621bc46a829d0b7e00a445785e70c4a189c29a820d084e0294611828508821ea44768a8d032e0de453f81ef04a900a62df829d0852158c2c583bd0981007e00e800f000a007c01583fd0052236a015c001001a0104002800f0056236c27e888f117a3b3c016402b80020034002800f11b6) (ReplayFast.packedGroup 6 0x760018001002a21bc46d889f002237741c2885f001622bc2ab80131016137c09c806b05b606ec3af81cb083a011c60740158006236c00088d9002218e43a881c51bc621ec14e8015117a3b3c2f483db0c1e190447680330fee1fd40b7888f0052235401b804b003a22bc633803d814a07d414740379d8a087c0b481a480530a7428286270f52069474840158006004400088d911b6378c43d829d0ea201044578667090a19042a580290d6614d42f381f511da1f1c48287b7002a217c76282251361005602088af0a2e19cc0e2809f0ab600e4253856b002a00dc37e83f7086e00f446a83e70c4e0d72014c00300220104457854b0002236446d8de310f61d443338641090a145c14e86730bea18b41ad8b55003e217c76289b102fa0cf401486bd08f22ee42cf8ccb0966340421a40458b5208ca021c30702b625a40e3823b1b3236740dc82e70952021a020c8f3082e1774411403b8ea2125c476804108f100e62ad84bd03c500de185867305120622014c6731aae286c40688c3124a136200fc55b0a1a120c20e841f011a39a40de8215040e3acc199817d0b4500463a888c7002221ec14e8029028200dc00f88bc806f00a40a088c700b600a40a0801110f60a7400182e50002236446387510752027c34b88af0aa20b2c333858d03ea14d426b8605012611ca014c003002221ec00088d9118e1d441d488db0052237445e8e25023e17bc32084c50f961af440e802d115e048c5ce8b8d0822027c03b8abb015e141c339819310dd00b645e8639085210945c983268053000446d801110f60a7400182e511b2231c31c87510752145c014855510be17bc32085b10f961f1c40e87fd000a22bc16586670aa6102c437803b0d7a37dc0c88ce9058a02842498122800b000442f88db05ca21ec14e87510ce2152420b80050d7a11f432b886f113e0be42d2817914f100a628b800111b6000c00882e510f6236446386390ea2027c34b88af0aa20b2c33385ef0c8216c43e587b9103a102c00a88c70b6217bc3a886410f961f5c476809f0a2e0ea41528029169e03cc0408c8c8053223c2f78b270b2e060c13f4011918e004442f80290002231c00880030aaa0aec46c87510752236c2f7802d117a38942d0825309622e8c4c28e63047900b600088d9118e004442f88db0bde000c17e85550c721d4428b80df10de19a400588af0596004c27b8553103e1ed42dd8b7f0b0d002e2a4800b0d7a16a423c40118006000446c88c70ea20ea404f8011115e154401681410722258445e85ab18ca048c5878b8d00d604545718db5111e2504076402d918e000446c8011115e199c165809f00061d441d488db0bde13dc01688bd1c4a2e342d08123022e2d4a016c0010ae2315444f40118006000446c88c70c721d444c7867111ba22f4731804f11b615cc0a0400f80061d440008503046d002e20b867113ba25ec2984005925a15240c886bd05921314035844a8007233c0018005001621bc0078011006e011443d819b043d0046007800b10de000446c88cf000a217c32e80030dee236c23c85a5024a00b443d8011117a15ec2e98038805b0bf43a8829d033617ac1238ce900de17c2008c8db00022364467800510be0bf437b85a50cba11e4092800f062a002c43780030bea1d441d482bb00221cb44c285e10c6a093c0e683a3044e00b42a785348023236c37b85a506b6049446c88cf0cba1d4402180570071003e005886f0002233c002885f00061d44447889f053e014c00788bd063a004443d400b80022364467800510be0bf432e80030ea20ea40248315001622f42a1805502821e6401b85030a4206d443d8e490b5a0dfc03b83e914cd0156002885f001622f42a180490002236446782fd0cba000c3a886f711b6053423c857b0ba6049401c887b00ee09845378a6707d205aa01cc8db062a2364467865d07520aec01c829911a9002e02481c500022364467800510be197400185f50752145c02286f711b611e42d285a9024a002c43d826114de21ec2d2885f08f2049400088d90ea23b1467b8375044a2ee40c2859f0fd6200401d400b808a236c2d2835b062a19743a883a905760c140ba82d5135212940358191130a153c26f8649001613dc21888ae8093233c002885f00061d44447829f0092050402988bd001e150c281831d0b5a21ec10f80771c19014e0a088cf0006060446a84fd0bf10126002885f05fa000446c88cf111e26fc0e2865d000617d43a883a90dee236c23c85a511ea05140928b55009222f42a185d300a61f1c3fe8827007608fc27040498b4a04942d481c50cba17d43a883a9001622bc2ab80490f8e00cc3f087fd0fea121c01d8263198d01262cf8ccb09660f5421a8223007f123441e400b8ab2002c29440058002236446780030ea20ea400282fb10de012418a80550f3200dc02281b510f600fc45e405580920c5400088d9000a0bec43788cf0cba000c3a883a90dee236c23c85a50b52049402a88bd0b7e174c14d829900ba21ea02ac55b18aa21ec0cd87ff19d1012600088d9000a21bc4678003111e227c14f81d910f6399c711837111aa060445e860105361b2412e400580022364467800300aa00140a08799006e01140da887b009222f445783bb0b85001602a800111b2233c32e80030dee236c00288bd00c221ec3178479053a))) (q (q (ReplayFast.packedGroup 6 0x6446a825b088200c200cc0070406000c00086f90122246426c4011800e000c0d4800511b621bc10181410002003445781f50a962284005887b053a309427e87510b5a23646418bbb0f66217c01c88c70b1a135c09e400f90f60a7400188a103521d440038639111e39f4285833f0031003600181a91142002c43d829d184a001446d814109fa1d442d680070ce2105c34b895d0cae217c76288d5032227cc0b4862519d2164c1ba806f16e50016005800111b2001c3b8800d0cd2199c43788af113a0104002400d801621ec00188a106d20a74003800111b206a46128c3f090a169447086bd092e06442a489050cb222bc1f584db07ee152c21a400b80022364003800d0016258446d400d8cd2199c4378df9115d002e15d800111b2000c45081a90ea2001c31c831f002a0044437827b001a1acc0ed84fd0f8e23b43e587b70fe6069c007853500160d2448281f50b2627cc00b400b800606a4000800d11421d440ed88d9063e1acc3e387b70576001c00a801110de09ec31c87cb0fe6069c00785350fc20ed400588af09d221a2007c54b0a9e005a006c0031142000446c80070ea20054008886f04f60034457800f10be0c4c02f8c3d1316080200cc9bb04960c9200ac0031142001c000888f1ca622ec50940098736002437c8018802309944718a4f087d003e0598449072e10ba006c00b000f00543a8800311be00340a0800f119e21ec27e829d03fe001c76788bd1252079c20487ca800f0034001801511be1d44467800111b219740a084fd001e0044051887b053a17e428485ad000e0cfc44784e7003600740fa8593115e27cc2ac885f009a06f200ec00d001e0004001801511be1d4446788d910f60a740a084fd0bf214242d68007067e223c1a48623184a197441e88fd0f7e26343f581851cce27a41ad8034800f188c14e865d190621fc15980590f52001c31881d48037000c00087a3032900660018001027d005600681410002000c3a8800f119e236432e84fd00221a1405180151d9e22f4494853500320cf419f8349111e0e6c27380d114d61af4459814b0226251401f83c28033000446c800f001a233c0a080151d9e14d445e89290ea2197427e8011000606a4051868505761dc400c888f0736139c06886bd1166044c1e182430e962af41b24019801a050427e800303521d4414f85ed018a03bc28482b30c460d8200ac00d0ea2000446c88cf0cba003c0a084fd0022000c05188930f46176c00a833d067e223c1cd8c51066a2f7c6e488b3019e04ac102869902f614ac298802f07ba184430484a2802b003400180010ea22364467865d028213f400888930f46176c00a888f0736314401a88b318da025c0c880ab0c921d2c1fb89b10a5a156c42f401580060004006875111b2233c32e800f028213f400888930f461a140d4829f0bda26ec062850913620acc42f8059016203b40034011919e003400086bf12e207cc31f81b0801f000c450400d91b6003c46d800d0ea2000400181a91142233c46c86f70cba18bc23c812506d6004473188bd052e068c04a87cb06be17e2008c00111b218bc2d4835b0cba17d428b801110be023c2ad82db130214ba008c0031142000446c81a90c5e0dac092865d0a9e017c00a8019002209e41a48491044e0ae200cc54f024a08fc1d18715075612344bb4015984a14d43a58251177100460928027120a2f6441f88ed14021aac665400d91b60034007c00300020824015400d801a000c0d4800111b61d442aa800f1142231c0db88d90dee18a418f8be5198a13746718ad0801f155400181a90002236c3a888a1118e233c0db88d90dee217c314831f0c56053469e865d09ba1f1c1d687b71d520062006c00d013e000c0d4800111b6228446388cf11b21bdc437865d0c5e11e42a383ad06d60db42dc88ed0f8e1374335801e801b000446d801b0002236c6c6835b0dee1692001c00d00220e4c001400d8006003446d800111b200442fa80030ea20ea400a886f02e2007445e85d3001e21ec242864111da1fdc7678e63004a0084633813b0079009645e83270ba612143a886410f96207431c88af1726271c01440218cd20a740108805005a00942478c0d07d60d3438e843b0392320a016c66900422024482859b04ee060c72e822903a610cc38e40298cd222f414e80210ba612143a886410f96207447688050f8e18e4214802d003e0094247823f069a1c5438e8c830eea061a010c0fb1671007e75082771209003e00088d911b60054437801d117a174c3a88171113e000c00885f507520aec1c28ecf1cc6003c11e804310be2514469805f0916162c5c3801f115e267c1f380f500e1007e1f286690ea210a4338801f0d9e17842d28717049e1a9458681cc803f1d4447689851026161c61085a507da16a446a86bd079a2b4c119401d8002236400a886f11b61d4400e887b053a1214320801f0d6613f4010885f1d8a153c074818302fe14d41e9832a8043000446c801510de1d4446d801d10f619042428669003e1acc47684fd02e2227c001801102b6156c34b88af0042152c0fa8535120a09dc0c1827f131a074c0e684cf00a210cc0c880b7142a0c6c30e401f8002236400a886f0ea2236c00e887b0c8212143348171113e000c00883a908b2007c457885710be3b140098cf7030600ec05488050699) (ReplayFast.packedGroup 4 0x7dc12180da801b309c00386390ba60c7c4708c2b0f95002600181a90002001445e8ecf1cc623644508751000e18e400688db028214d42b9800f10de09ec27a80110012223a008c751067e0a7c07789bb076a26c40a387e10fc61f1c25a82f2801f050476788bd1cc6000446c80031142001c13288e305b2002c37c83f710be223c46a81b1084a148c19f80ef0c4a189c2de8074801b0aec00181a90002001445e8ecf1cc623644508751000e18e419085d3063e00543e587c111da1f5c3f987e7001621bc13d81a7001a008c009800f120a123c26d8a28801f0c841a48183076a2f8403f8146801b001c3a88003000a398c45e8ecf0002005400588d911420c7c19085d30f9620543dc8315115e0f5c00b8671013e14f429d83130b16122c1d283ed079a01145cb400b84ca06cc4718a4f07ee33f2002c00111b2001c00288db0282002c334866710de22bc44e80410109002e00288db028213f4005887b053a000446c8003114206a43a885ad184a003445781f5001e2c0c3dd80110c4a096c22087a7131a006436184d517c900663dd836700f22f8a008c9051082071400088d9000622840038639107a301c7868a29095a1b92007c00511b60504001800d115e07d40d488a1001621ec14e8c2509fa1d442d6886f001e00441a487bf0fd6)) (q (ReplayFast.packedGroup 2 0x2352005c00111b20024334886f0006001445e8ecf1cc622843a8800b10f60034193400b800e002c00a4009800606a40008005117a23644508751001221ec14e8327184e309400885d306d20ba42ce88e104220032008c003035222840008005117a002443d829d184a309c7678e6311b2001c31c88db0282) (ReplayFast.packedGroup 1 0x751000e18e400080030352228446c8005117a3b3c004865b0cd2199c43788af0016236c0a0800f025221ec20a8c2703ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2311899 : (runProg 6 (evenMask 217) (s2311899,get4 s2311899 0) p2311899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h62 h64 h114 h122 h188
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have u26 := (R (R (R Z4061 u62 62) u90 90) u126 126)
  have u42 := (R (R (R Z4121 u62 62) u106 106) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2311899 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,Z1754,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z496 u3 3),Z4078,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1187 u8 8),(R u6 Z1912 6),Z2692⟩,⟨(R u70 Z667 70),(R u60 Z1394 60),(R u57 (R u42 Z2074 42) 57),Z2847⟩,⟨(R u26 Z850 26),Z1559,(R (R Z2323 u105 105) u125 125),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3663,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),(R Z1794 u67 67),(R u57 Z2502 57)⟩,⟨⟨Z532,(R (R Z4100 u62 62) u126 126),Z532,Z532⟩,(R u57 (R u26 Z1225 26) 57),(R u70 Z1951 70),(R (R Z2751 u113 113) u125 125)⟩,⟨(R u7 Z703 7),Z1443,(R Z2193 u171 171),Z2887⟩,⟨Z916,Z1578,(R (R Z2376 u106 106) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3820,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1829,Z2613⟩,⟨⟨Z580,(R (R Z4138 u62 62) u126 126),Z580,Z580⟩,Z1336,(R u71 Z1997 71),Z2808⟩,⟨Z755,Z1483,(R u60 Z2231 60),(R u57 Z2922 57)⟩,⟨(R Z949 u67 67),Z1634,Z2395,Z3376⟩⟩,⟨⟨⟨(R u42 (R u26 Z440 26) 42),Z4031,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u71 Z1150 71),Z1879,(R u60 Z2655 60)⟩,⟨(R Z627 u69 69),(R u26 Z1377 26),(R Z2033 u8 8),Z2830⟩,⟨(R Z790 u72 72),Z1537,(R (R Z2270 u106 106) u124 124),(R u57 Z3014 57)⟩,⟨Z998,(R u65 Z1679 65),Z2418,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3606,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R Z1769 u3 3),Z2473⟩,⟨⟨Z504,Z4084,Z504,Z504⟩,Z1194,(R u6 Z1921 6),Z2719⟩,⟨(R u70 Z674 70),Z1409,(R u57 Z2081 57),Z2854⟩,⟨(R u114 Z875 114),Z1563,(R (R Z2328 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3690,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1077 6),Z1799,(R Z2511 u50 50)⟩,⟨⟨(R Z553 u140 140),Z4107,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1232 57),(R u7 Z1965 7),Z2757⟩,⟨(R u71 Z720 71),(R Z1453 u157 157),(R (R Z2217 u105 105) u123 123),Z2896⟩,⟨Z925,Z1587,Z2382,Z3319⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3854,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1120 7),Z1846,(R Z2619 u179 179)⟩,⟨⟨(R Z601 u5 5),Z4146,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1346 u155 155),(R u71 Z2003 71),Z2812⟩,⟨(R Z763 u8 8),(R u26 Z1492 26),(R u42 Z2236 42),(R u57 Z2926 57)⟩,⟨Z963,Z1638,Z2401,Z3384⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z4036,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,(R u71 Z1156 71),Z1884,(R u60 Z2665 60)⟩,⟨(R u6 Z635 6),Z1381,Z2042,Z2834⟩,⟨(R u1 Z802 1),Z1541,Z2276,(R u57 Z3118 57)⟩,⟨Z1002,(R u42 Z1698 42),Z2422,Z3488⟩⟩⟩,⟨⟨⟨⟨Z141,Z3632,Z141,Z141⟩,(R Z1053 u69 69),Z1775,Z2478⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,Z1202,(R u70 Z1935 70),(R Z2724 u181 181)⟩,⟨Z682,(R (R Z1425 u90 90) u124 124),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2859⟩,⟨Z898,Z1567,Z2333,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3749,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1806,(R u122 (R u114 Z2585 114) 122)⟩,⟨⟨Z563,Z4112,Z563,Z563⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u7 Z1974 7),Z2783⟩,⟨(R u71 Z729 71),Z1468,(R (R Z2222 u105 105) u123 123),Z2906⟩,⟨Z931,(R (R Z1610 u64 64) u160 160),Z2386,Z3325⟩⟩,⟨⟨⟨Z421,Z4017,Z421,Z421⟩,(R u7 Z1129 7),Z1850,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z610,Z4157,Z610,Z610⟩,Z1365,Z2013,Z2817⟩,⟨Z772,Z1510,(R u60 Z2240 60),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z976 u148 148),(R u1 Z1647 1),Z2409,Z3390⟩⟩,⟨⟨⟨Z478,Z4047,Z478,Z478⟩,Z1170,Z1892,(R u114 Z2676 114)⟩,⟨(R u6 Z644 6),(R u60 Z1385 60),Z2054,Z2838⟩,⟨(R u1 Z811 1),Z1546,(R Z2298 u173 173),Z3211⟩,⟨Z1011,(R u114 Z1725 114),Z2430,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3642,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1783,Z2485⟩,⟨⟨(R Z521 u67 67),Z4094,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1212 u72 72),(R u70 Z1944 70),Z2742⟩,⟨(R u7 Z695 7),Z1431,Z2181,(R (R Z2883 u64 64) u184 184)⟩,⟨Z905,Z1572,(R u42 Z2342 42),Z3300⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3767,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R Z1824 u164 164),Z2594⟩,⟨⟨Z576,Z4127,Z576,Z576⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u71 Z1988 71),(R u114 Z2792 114)⟩,⟨Z739,(R (R Z1479 u89 89) u125 125),(R u60 (R u42 Z2226 42) 60),Z2910⟩,⟨Z939,Z1624,Z2390,Z3353⟩⟩,⟨⟨⟨(R u42 (R u26 Z431 26) 42),Z4022,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u71 Z1142 71),Z1866,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z618,(R (R Z4163 u62 62) u126 126),Z618,Z618⟩,(R Z1373 u123 123),Z2022,Z2821⟩,⟨Z781,(R (R Z1533 u90 90) u126 126),Z2254,(R u57 Z3010 57)⟩,⟨Z980,(R u1 Z1655 1),Z2413,Z3427⟩⟩,⟨⟨⟨Z486,Z4072,Z486,Z486⟩,Z1178,(R Z1902 u69 69),Z2683⟩,⟨(R u6 Z651 6),(R u26 Z1389 26),(R Z2062 u72 72),Z2843⟩,⟨(R u65 Z830 65),Z1552,Z2304,(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z1025 u5 5),Z1748,Z2439,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,Z1760,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z500 u3 3),Z4080,(R Z500 u3 3),(R Z500 u3 3)⟩,(R Z1189 u8 8),(R u6 Z1915 6),(R Z2698 u124 124)⟩,⟨(R u70 Z668 70),(R u60 Z1395 60),(R u57 Z2076 57),Z2849⟩,⟨(R u26 Z856 26),Z1560,(R Z2324 u105 105),Z3245⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3665,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1073 6),(R Z1795 u67 67),(R u57 Z2503 57)⟩,⟨⟨(R Z550 u140 140),Z4101,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 (R u26 Z1226 26) 57),Z1952,(R (R Z2752 u113 113) u125 125)⟩,⟨(R u7 Z704 7),(R Z1449 u157 157),(R Z2194 u171 171),Z2888⟩,⟨(R Z919 u3 3),Z1579,(R (R Z2378 u106 106) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3823,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1113 7),Z1832,(R Z2615 u179 179)⟩,⟨⟨Z590,Z4141,Z590,Z590⟩,Z1339,(R u71 Z1999 71),Z2809⟩,⟨Z758,Z1484,(R u60 Z2233 60),(R u57 Z2923 57)⟩,⟨(R Z950 u67 67),Z1635,Z2396,Z3378⟩⟩,⟨⟨⟨Z448,Z4033,Z448,Z448⟩,(R u71 Z1152 71),Z1880,(R u60 Z2656 60)⟩,⟨(R Z628 u69 69),(R u26 Z1378 26),(R Z2034 u8 8),Z2831⟩,⟨Z792,Z1538,(R (R Z2272 u106 106) u124 124),(R u57 Z3015 57)⟩,⟨Z999,(R (R Z1687 u105 105) u113 113),Z2419,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3610,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,(R Z1772 u3 3),Z2474⟩,⟨⟨Z506,Z4085,Z506,Z506⟩,Z1196,(R u6 Z1923 6),(R Z2721 u181 181)⟩,⟨(R u70 Z676 70),Z1418,(R u42 Z2124 42),Z2855⟩,⟨(R u114 Z878 114),Z1564,Z2329,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3696,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1086 70),Z1800,(R u122 (R u114 Z2578 114) 122)⟩,⟨⟨Z559,Z4108,Z559,Z559⟩,(R u57 Z1234 57),(R u7 Z1967 7),(R (R Z2778 u50 50) u62 62)⟩,⟨(R u71 Z723 71),(R Z1454 u157 157),(R (R Z2219 u105 105) u123 123),Z2900⟩,⟨Z926,Z1589,Z2383,Z3320⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),Z1847,(R Z2620 u179 179)⟩,⟨⟨(R Z602 u5 5),Z4153,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1347 u155 155),(R u71 Z2004 71),Z2813⟩,⟨Z766,(R u26 Z1493 26),(R u60 (R u42 Z2237 42) 60),(R u57 Z2927 57)⟩,⟨(R Z972 u148 148),Z1639,Z2404,Z3385⟩⟩,⟨⟨⟨Z474,Z4042,Z474,Z474⟩,Z1158,Z1886,Z2666⟩,⟨(R u6 Z638 6),(R u60 Z1382 60),Z2045,Z2835⟩,⟨(R u1 Z804 1),Z1543,Z2279,(R u57 Z3122 57)⟩,⟨Z1003,(R u42 Z1704 42),Z2424,Z3491⟩⟩⟩,⟨⟨⟨⟨Z161,Z3633,Z161,Z161⟩,(R Z1054 u69 69),Z1777,Z2482⟩,⟨⟨Z513,Z4090,Z513,Z513⟩,Z1204,(R u70 Z1938 70),(R Z2726 u181 181)⟩,⟨Z686,(R (R Z1427 u90 90) u124 124),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2869⟩,⟨Z900,Z1569,(R u42 Z2334 42),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3754,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1095 70),Z1812,(R u114 Z2586 114)⟩,⟨⟨Z569,Z4123,Z569,Z569⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u7 Z1976 7),(R u114 Z2785 114)⟩,⟨(R u71 Z730 71),(R (R Z1476 u89 89) u125 125),Z2223,Z2907⟩,⟨Z933,(R (R Z1612 u64 64) u160 160),Z2387,Z3327⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4018,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1130 7),Z1851,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z612,Z4158,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),Z2016,Z2818⟩,⟨Z775,(R (R Z1529 u90 90) u126 126),Z2241,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z977 u148 148),(R u1 Z1649 1),Z2410,Z3422⟩⟩,⟨⟨⟨Z480,Z4063,Z480,Z480⟩,Z1172,Z1895,(R u114 Z2677 114)⟩,⟨(R u6 Z647 6),(R u26 Z1386 26),(R Z2059 u72 72),Z2839⟩,⟨(R Z814 u145 145),Z1547,(R Z2299 u173 173),Z3227⟩,⟨Z1013,(R u114 Z1731 114),Z2433,Z3501⟩⟩⟩,⟨⟨⟨⟨Z187,Z3644,Z187,Z187⟩,(R u6 Z1065 6),Z1784,Z2486⟩,⟨⟨(R Z522 u67 67),Z4096,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1213 u72 72),(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨(R u7 Z697 7),Z1432,Z2185,(R (R Z2884 u64 64) u184 184)⟩,⟨Z907,Z1573,(R Z2353 u62 62),Z3310⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3773,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1102 70),(R Z1825 u164 164),Z2606⟩,⟨⟨Z577,Z4128,Z577,Z577⟩,Z1322,(R u71 Z1991 71),(R Z2803 u126 126)⟩,⟨Z745,(R (R Z1480 u89 89) u125 125),(R u42 Z2227 42),Z2911⟩,⟨Z942,Z1626,Z2392,Z3372⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4026,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1144 71),Z1869,Z2647⟩,⟨⟨Z619,(R (R Z4167 u62 62) u126 126),Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),Z2023,Z2823⟩,⟨Z784,Z1534,Z2256,(R u57 Z3011 57)⟩,⟨Z982,(R u1 Z1656 1),Z2414,Z3443⟩⟩,⟨⟨⟨Z490,(R (R Z4075 u62 62) u126 126),Z490,Z490⟩,Z1181,(R Z1904 u69 69),(R u114 Z2685 114)⟩,⟨(R u6 Z653 6),(R u60 (R u26 Z1390 26) 60),(R u57 (R u42 Z2067 42) 57),Z2844⟩,⟨(R (R Z840 u89 89) u113 113),Z1553,Z2306,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z1027 u5 5),Z1749,Z2440,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3599,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,Z1763,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,Z1191,(R u6 Z1918 6),Z2700⟩,⟨(R u70 Z670 70),Z1406,(R u57 Z2078 57),Z2850⟩,⟨(R (R Z868 u2 2) u50 50),Z1561,(R (R Z2325 u105 105) u125 125),Z3246⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3670,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1074 6),(R Z1797 u67 67),(R u57 Z2505 57)⟩,⟨⟨(R Z551 u140 140),Z4103,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u57 Z1229 57),Z1958,Z2753⟩,⟨(R u7 Z706 7),(R Z1450 u157 157),(R Z2195 u171 171),Z2889⟩,⟨(R Z921 u3 3),Z1581,(R (R Z2380 u106 106) u126 126),Z3317⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3824,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1116 7),Z1833,(R Z2616 u179 179)⟩,⟨⟨Z596,Z4142,Z596,Z596⟩,(R Z1344 u155 155),(R u71 Z2000 71),Z2810⟩,⟨(R Z760 u8 8),(R u26 Z1486 26),(R u42 Z2234 42),(R u57 Z2924 57)⟩,⟨Z951,Z1636,Z2398,Z3380⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u90 90) u106 106),Z4034,(R (R (R Z471 u66 66) u90 90) u106 106),(R (R (R Z471 u66 66) u90 90) u106 106)⟩,(R u71 Z1153 71),Z1881,Z2657⟩,⟨(R Z632 u69 69),(R u60 (R u26 Z1379 26) 60),(R Z2035 u8 8),Z2832⟩,⟨(R u1 Z795 1),Z1539,(R (R Z2273 u106 106) u124 124),(R u57 Z3116 57)⟩,⟨Z1000,Z1693,Z2420,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3611,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,Z1773,Z2475⟩,⟨⟨Z507,Z4086,Z507,Z507⟩,Z1198,(R u6 Z1924 6),(R Z2722 u181 181)⟩,⟨(R u70 Z677 70),(R (R Z1423 u90 90) u124 124),(R u42 Z2135 42),Z2857⟩,⟨(R u114 Z884 114),Z1565,(R u42 Z2330 42),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3743,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1089 70),Z1803,(R u122 (R u114 Z2581 114) 122)⟩,⟨⟨Z560,Z4109,Z560,Z560⟩,(R u57 Z1235 57),(R u7 Z1968 7),(R u114 Z2780 114)⟩,⟨(R u71 Z726 71),Z1456,(R (R Z2220 u105 105) u123 123),Z2901⟩,⟨Z928,Z1595,Z2384,Z3321⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3868,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),Z1848,Z2627⟩,⟨⟨Z607,Z4154,Z607,Z607⟩,Z1353,Z2005,Z2814⟩,⟨Z768,(R Z1505 u62 62),(R u42 Z2238 42),(R u57 Z2928 57)⟩,⟨(R Z973 u148 148),Z1640,Z2406,Z3386⟩⟩,⟨⟨⟨Z475,Z4043,Z475,Z475⟩,Z1163,Z1889,(R u60 Z2667 60)⟩,⟨(R u6 Z641 6),Z1383,Z2048,Z2836⟩,⟨(R u1 Z806 1),Z1544,Z2289,(R u57 Z3123 57)⟩,⟨Z1004,(R (R Z1716 u2 2) u50 50),Z2425,Z3495⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3635,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,Z1778,Z2483⟩,⟨⟨Z516,Z4092,Z516,Z516⟩,Z1207,(R u70 Z1940 70),Z2729⟩,⟨(R u7 Z691 7),Z1428,(R (R (R u42 Z2143 42) u58 58) u170 170),(R (R Z2880 u64 64) u184 184)⟩,⟨Z902,Z1570,(R u42 Z2336 42),Z3298⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3756,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),(R Z1820 u164 164),(R u122 (R u114 Z2587 114) 122)⟩,⟨⟨Z574,Z4124,Z574,Z574⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u7 Z1977 7),(R u114 Z2786 114)⟩,⟨(R u71 Z732 71),(R (R Z1477 u89 89) u125 125),(R u42 Z2224 42),Z2908⟩,⟨Z935,(R (R Z1613 u64 64) u160 160),Z2388,Z3328⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4019,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1132 u151 151),Z1852,(R Z2643 u113 113)⟩,⟨⟨Z613,(R (R Z4160 u62 62) u126 126),Z613,Z613⟩,(R (R Z1371 u89 89) u123 123),Z2017,Z2819⟩,⟨Z777,(R (R Z1530 u90 90) u126 126),(R u60 Z2242 60),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z978,(R u1 Z1650 1),Z2411,Z3424⟩⟩,⟨⟨⟨Z481,Z4064,Z481,Z481⟩,Z1174,(R Z1900 u69 69),Z2679⟩,⟨(R u6 Z648 6),(R u26 Z1387 26),(R Z2060 u72 72),Z2840⟩,⟨(R u65 Z821 65),Z1549,(R Z2301 u173 173),Z3231⟩,⟨Z1019,(R (R Z1741 u66 66) u106 106),Z2435,Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3645,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1067 6),Z1786,Z2487⟩,⟨⟨(R Z526 u67 67),Z4097,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 (R u26 Z1220 26) 57),(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨(R u7 Z700 7),Z1433,Z2188,(R (R Z2885 u64 64) u184 184)⟩,⟨Z911,Z1575,Z2357,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z368,Z3816,Z368,Z368⟩,(R u70 Z1103 70),Z1826,Z2607⟩,⟨⟨Z578,(R (R Z4130 u62 62) u126 126),Z578,Z578⟩,Z1333,(R u71 Z1993 71),Z2806⟩,⟨Z749,Z1481,Z2228,(R u57 Z2919 57)⟩,⟨(R Z945 u67 67),Z1629,Z2393,Z3373⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4027,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u71 Z1146 71),(R Z1874 u5 5),(R u60 Z2652 60)⟩,⟨Z622,Z1375,Z2025,Z2824⟩,⟨(R Z786 u72 72),Z1535,Z2258,(R u57 Z3012 57)⟩,⟨Z986,(R u65 Z1670 65),Z2415,Z3445⟩⟩,⟨⟨⟨Z493,Z4076,Z493,Z493⟩,(R Z1184 u8 8),Z1905,(R u114 Z2686 114)⟩,⟨(R u70 Z661 70),(R u60 (R u26 Z1391 26) 60),(R u57 (R u42 Z2070 42) 57),Z2845⟩,⟨Z845,Z1555,Z2311,(R (R Z3235 u64 64) u191 191)⟩,⟨Z1032,Z1751,Z2444,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3602,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1041,(R Z1768 u3 3),Z2469⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,Z1193,(R u6 Z1920 6),Z2713⟩,⟨(R u70 Z673 70),Z1407,(R u57 Z2080 57),Z2853⟩,⟨Z872,Z1562,(R (R Z2327 u105 105) u125 125),Z3247⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3689,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1076 6),(R Z1798 u67 67),(R u57 Z2506 57)⟩,⟨⟨(R Z552 u140 140),Z4105,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1231 57),(R u7 Z1962 7),Z2756⟩,⟨(R u71 Z714 71),(R Z1451 u157 157),Z2214,Z2890⟩,⟨(R Z924 u3 3),Z1585,(R (R Z2381 u106 106) u126 126),Z3318⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3825,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1118 7),Z1834,(R Z2618 u179 179)⟩,⟨⟨Z599,(R (R Z4145 u62 62) u126 126),Z599,Z599⟩,(R Z1345 u155 155),(R u71 Z2002 71),Z2811⟩,⟨(R Z761 u8 8),(R u26 Z1487 26),(R u60 (R u42 Z2235 42) 60),(R u57 Z2925 57)⟩,⟨Z952,Z1637,Z2399,Z3382⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z4035,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,(R u71 Z1155 71),Z1883,(R u60 Z2664 60)⟩,⟨Z633,Z1380,Z2038,Z2833⟩,⟨(R u1 Z798 1),Z1540,(R (R Z2275 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨Z1001,(R u42 Z1695 42),Z2421,Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3613,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1051 u69 69),Z1774,Z2476⟩,⟨⟨Z510,(R (R Z4088 u62 62) u126 126),Z510,Z510⟩,Z1200,(R u6 Z1925 6),(R Z2723 u181 181)⟩,⟨(R u70 Z679 70),(R (R Z1424 u90 90) u124 124),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2858⟩,⟨(R (R Z892 u66 66) u90 90),Z1566,Z2331,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3746,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1091 70),Z1804,(R u122 (R u114 Z2582 114) 122)⟩,⟨⟨Z562,(R (R Z4111 u62 62) u126 126),Z562,Z562⟩,(R u26 Z1286 26),(R u7 Z1973 7),Z2782⟩,⟨(R u71 Z727 71),Z1462,(R Z2221 u123 123),Z2902⟩,⟨Z929,(R (R Z1609 u64 64) u160 160),Z2385,Z3323⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4015,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),Z1849,Z2639⟩,⟨⟨Z609,(R (R Z4156 u62 62) u126 126),Z609,Z609⟩,Z1356,Z2011,Z2815⟩,⟨Z771,Z1509,(R u60 (R u42 Z2239 42) 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z975 u148 148),(R u1 Z1644 1),Z2407,Z3388⟩⟩,⟨⟨⟨Z477,(R (R Z4046 u62 62) u126 126),Z477,Z477⟩,Z1168,Z1890,(R u114 Z2674 114)⟩,⟨(R u6 Z642 6),(R u60 Z1384 60),Z2051,Z2837⟩,⟨(R u1 Z808 1),Z1545,(R Z2297 u173 173),(R u57 Z3124 57)⟩,⟨Z1008,(R u114 Z1722 114),Z2427,Z3498⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3641,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1060 6),Z1780,Z2484⟩,⟨⟨Z519,Z4093,Z519,Z519⟩,(R Z1210 u72 72),(R u70 Z1941 70),Z2736⟩,⟨(R u7 Z694 7),Z1430,Z2170,(R (R Z2881 u64 64) u184 184)⟩,⟨Z903,Z1571,(R u42 Z2340 42),Z3299⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3757,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),(R Z1823 u164 164),(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨Z575,Z4126,Z575,Z575⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u7 Z1978 7),(R u114 Z2791 114)⟩,⟨Z735,(R Z1478 u125 125),(R u42 Z2225 42),Z2909⟩,⟨Z937,Z1617,Z2389,Z3351⟩⟩,⟨⟨⟨(R u42 Z428 42),Z4020,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u71 Z1139 71),Z1860,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z616,Z4161,Z616,Z616⟩,(R (R Z1372 u89 89) u123 123),Z2019,Z2820⟩,⟨Z778,(R (R Z1532 u90 90) u126 126),(R u60 Z2243 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z979,(R u1 Z1653 1),Z2412,Z3425⟩⟩,⟨⟨⟨Z484,Z4071,Z484,Z484⟩,Z1176,(R Z1901 u69 69),Z2680⟩,⟨(R u6 Z650 6),(R u60 (R u26 Z1388 26) 60),(R Z2061 u72 72),Z2841⟩,⟨(R u65 Z824 65),Z1550,(R Z2302 u173 173),(R (R Z3232 u64 64) u191 191)⟩,⟨Z1022,Z1746,Z2437,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3651,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1069 6),Z1789,(R u57 Z2499 57)⟩,⟨⟨Z527,Z4098,Z527,Z527⟩,(R u57 (R u26 Z1223 26) 57),(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨(R u7 Z701 7),Z1437,(R Z2191 u171 171),Z2886⟩,⟨Z913,Z1576,Z2359,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3817,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,Z1827,Z2610⟩,⟨⟨Z579,Z4131,Z579,Z579⟩,Z1334,(R u71 Z1994 71),Z2807⟩,⟨Z751,(R u26 Z1482 26),(R u60 Z2229 60),(R u57 Z2920 57)⟩,⟨(R Z947 u67 67),Z1632,Z2394,Z3375⟩⟩,⟨⟨⟨(R u42 (R u26 Z437 26) 42),(R (R Z4030 u62 62) u126 126),(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u71 Z1148 71),(R Z1875 u5 5),Z2654⟩,⟨Z625,(R u26 Z1376 26),Z2028,Z2829⟩,⟨(R Z787 u72 72),Z1536,Z2267,(R u57 Z3013 57)⟩,⟨Z988,(R u65 Z1673 65),Z2416,Z3446⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4077,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1186 u8 8),(R u6 Z1909 6),(R u114 Z2689 114)⟩,⟨(R u70 Z664 70),(R u60 Z1393 60),(R u57 (R u42 Z2072 42) 57),Z2846⟩,⟨(R u26 Z847 26),Z1558,Z2317,(R (R Z3236 u64 64) u191 191)⟩,⟨Z1034,Z1752,(R (R Z2456 u64 64) u176 176),Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311899 ok2311899)
