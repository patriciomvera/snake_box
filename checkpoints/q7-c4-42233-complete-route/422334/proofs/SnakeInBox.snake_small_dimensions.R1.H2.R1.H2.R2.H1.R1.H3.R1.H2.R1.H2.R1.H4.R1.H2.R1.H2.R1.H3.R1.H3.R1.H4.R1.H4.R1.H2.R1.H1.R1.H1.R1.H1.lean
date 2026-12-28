import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s1866901 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053944579064430763) (lf 129206509478091) (lf 136904835915977)) (node (node (lf 29138736029715) (lf 524295) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163571348) (lf 102762974726248130400632900) (lf 1144045712428351662)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 50033349713947) (lf 139104127525053)) (node (node (lf 125905692565667) (lf 128656283091016) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021443) (lf 6913024067) (lf 3211559))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 7449485359) (lf 15906513101) (lf 131407546245291)) (node (node (lf 117110136348821) (lf 16644104312) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552530070) (lf 103367511432038939215151174) (lf 1007715)) (node (node (lf 14832345237) (lf 12080513076) (lf 14832345237) (lf 14832345237)) (lf 139100906021045) (lf 53332555817045) (lf 8523849841)) (node (node (lf 56628003282983) (lf 125358687682646) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 107598678076773038304280612) (lf 3473719))) (node (node (node (lf 1417373) (lf 11274616837) (lf 1417373) (lf 1417373)) (lf 97318457409680) (lf 14966972615) (lf 59930565189709)) (node (node (lf 118209782161559) (lf 15435874321) (lf 118209782161559) (lf 118209782161559)) (lf 66524279119913) (lf 1777753) (lf 7852564565)) (node (node (lf 35736342749209) (lf 138550679928886) (lf 35736342749209) (lf 35736342749209)) (lf 105015911309487) (lf 1135028616763703500) (lf 7584096321)) (node (node (lf 8486285992611741450374) (lf 15435874400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 118211393167559) (lf 1892455) (lf 3424585))) (node (node (node (lf 1319057) (lf 15435874309) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 5839151171) (lf 62129856929895)) (node (node (lf 6789122479188201341064) (lf 128653061865496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 119311441764553) (lf 16712007896)) (node (node (lf 12013854883) (lf 14362001472) (lf 12013854883) (lf 12013854883)) (lf 4362575905) (lf 140202699612367) (lf 3244301)) (node (node (lf 8560118005452542083208) (lf 139653412798566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107668906183) (lf 62129454243941) (lf 3473751)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (lf 11611234469) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 46731190542357) (lf 14228185172) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 119311307530389) (lf 7584210993)) (node (node (lf 1286173) (lf 139649252048936) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 122610379350219) (lf 139104060407996)) (node (node (lf 125906229469349) (lf 117661971955796) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 15504023779) (lf 3424553))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 8707854109071898132676) (lf 131407411962027)) (node (node (lf 7822230220957885309060) (lf 10200743953) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1515577) (lf 122610110882003) (lf 811059)) (node (node (lf 4228112407) (lf 102266795671606) (lf 4228112407) (lf 4228112407)) (lf 139100905971869) (lf 51133398294557) (lf 8523817025)) (node (node (lf 56628540203047) (lf 136353804124246) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 130307766132963) (lf 3391803))) (node (node (node (lf 9961593105864873607174) (lf 12483338298) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959857203) (lf 53331750412361) (lf 62129722662957)) (node (node (lf 7895918115861830975622) (lf 92369177608216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974297) (lf 48934106603545) (lf 8121147495)) (node (node (lf 88521290514576) (lf 116560715481146) (lf 88521290514576) (lf 88521290514576)) (lf 140200551866527) (lf 1135028616360984732) (lf 3219847)) (node (node (lf 89464347826477860678582308) (lf 16912449632) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007486173379) (lf 108203214755541699262988326) (lf 3244363))) (node (node (node (lf 1812111379) (lf 1089648) (lf 1812111379) (lf 1812111379)) (lf 93089501971846011145191444) (lf 14698586323) (lf 69826572574823)) (node (node (lf 7969822190145161576584) (lf 139648178307096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178115550791936065562) (lf 119311441666201) (lf 136904768684216)) (node (node (lf 29139809902627) (lf 15435874368) (lf 29139809902627) (lf 29139809902627)) (lf 13624713411) (lf 1004422578034032798) (lf 3211535)) (node (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (lf 7969930299079227113608) (lf 66528037642343) (lf 3391835)))) (node (node (node (node (lf 73733) (lf 3391851) (lf 73733) (lf 73733)) (lf 12685025453) (lf 1053955576194228418) (lf 1117020816129425576)) (node (node (lf 99516071190675) (lf 1106016) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091763) (lf 121510330671253) (lf 1007733)) (node (node (lf 10805813403) (lf 109963242962996) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 122610245066955) (lf 140203773386943)) (node (node (lf 8412526037914533249156) (lf 126458065109076) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125907571876035) (lf 15772475619) (lf 3391797))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 100949364644900102929465414) (lf 1062978719843958954)) (node (node (lf 30238650343447) (lf 12215001142) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 122609976631495) (lf 1728691)) (node (node (lf 12819112095) (lf 117659958689846) (lf 12819112095) (lf 12819112095)) (lf 1135011022027194524) (lf 105181121531399715726917660) (lf 8389599345)) (node (node (lf 100617059377319) (lf 125358956118106) (lf 100617059377319) (lf 100617059377319)) (lf 56630151028807) (lf 130307766132901) (lf 3277117))) (node (node (node (lf 1433759) (lf 13422862408) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 114912858317001) (lf 130307900350637)) (node (node (lf 84628054252200188107210772) (lf 10201071640) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297241) (lf 48934106505241) (lf 8523800663)) (node (node (lf 3422871587) (lf 125356808634426) (lf 3422871587) (lf 3422871587)) (lf 1144019321196298414) (lf 69825498701911) (lf 3482023)) (node (node (lf 101716168335525) (lf 15301738596) (lf 101716168335525) (lf 101716168335525)) (lf 8486430125394151096454) (lf 131407277777063) (lf 3391829))) (node (node (node (lf 14161191059) (lf 17046741118) (lf 14161191059) (lf 14161191059)) (lf 93091568025198314593222676) (lf 14430134467) (lf 140203773485287)) (node (node (lf 50031738740763) (lf 11274813480) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648939) (lf 136903762026649) (lf 8389615675)) (node (node (lf 55528357437477) (lf 16912449600) (lf 55528357437477) (lf 55528357437477)) (lf 14161600707) (lf 6510338081) (lf 3408153)) (node (node (lf 102815948431523) (lf 138555109113976) (lf 102815948431523) (lf 102815948431523)) (lf 8560262142083443753096) (lf 66528037642341) (lf 3162463)))) (node (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (lf 15906349229) (lf 14832738507) (lf 1925227)) (node (node (lf 117110136283283) (lf 15704580202) (lf 117110136283283) (lf 117110136283283)) (lf 105015642841255) (lf 990909030104334484) (lf 1007735)) (node (node (lf 10805813397) (lf 12080382004) (lf 10805813397) (lf 10805813397)) (lf 68723839311925) (lf 999920078253801626) (lf 140203706269886)) (node (node (lf 25841275035683) (lf 138552693194836) (lf 25841275035683) (lf 25841275035683)) (lf 125907840344261) (lf 15772442787) (lf 3522869))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695688745) (lf 16040730831) (lf 68727060930667)) (node (node (lf 47832447049751) (lf 14362001425) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542185) (lf 999917878962176150) (lf 8121131093)) (node (node (lf 14966579355) (lf 126456051843126) (lf 14966579355) (lf 14966579355)) (lf 69823350956087) (lf 139103053766861) (lf 8389402689)) (node (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 98530627489893313900199942) (lf 1062977070778040484) (lf 3342661))) (node (node (node (lf 139273) (lf 786437) (lf 139273) (lf 139273)) (lf 12148170899) (lf 6107603027) (lf 139104127590573)) (node (node (lf 101715094462613) (lf 119856968712216) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 53332287332377) (lf 7986667575)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 35738356260913) (lf 52232909938719) (lf 3211529)) (node (node (lf 128105521160359) (lf 128658296356966) (lf 128105521160359) (lf 128105521160359)) (lf 99135754527523827993837576) (lf 1044962122311188646) (lf 3539285))) (node (node (node (lf 12013756563) (lf 11275395112) (lf 12013756563) (lf 12013756563)) (lf 103915996995733) (lf 8043744303020015894674) (lf 140203773452495)) (node (node (lf 102815008776339) (lf 119858042454056) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276699) (lf 1117012018828214424) (lf 8255266907)) (node (node (lf 95119098552483) (lf 119860189937736) (lf 95119098552483) (lf 95119098552483)) (lf 8338874188302428700867) (lf 1859683) (lf 3408159)) (node (lf 129205167055019) (lf 58829979607107) (lf 62129453998121) (lf 3391845))))) (node (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 129206375243971) (lf 136904835915945)) (node (node (lf 46730922074131) (lf 1105984) (lf 46730922074131) (lf 46730922074131)) (lf 828761849185206420) (lf 102762974726248130400632852) (lf 7584211053)) (node (node (lf 981871590655615122) (lf 11275206696) (lf 981871590655615122) (lf 981871590655615122)) (lf 846779546229620890) (lf 104576584825608357357961290) (lf 16980476124)) (node (node (lf 125906229436579) (lf 13422690376) (lf 125906229436579) (lf 125906229436579)) (lf 46734412161093) (lf 6913024035) (lf 3227943))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (lf 4228243495) (lf 14832738501) (lf 130307900334251)) (node (node (lf 6641530511650192507012) (lf 16912449543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 828762948696850582) (lf 103367511432038939215151126) (lf 1007699)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 53332555816989) (lf 8523849793)) (node (node (lf 56628540153895) (lf 126458199326806) (lf 56628540153895) (lf 56628540153895)) (lf 8412670170696942895236) (lf 107598382910851810972958756) (lf 3506487))) (node (node (node (lf 1679517) (lf 11275378728) (lf 1679517) (lf 1679517)) (lf 97318457376912) (lf 16040714439) (lf 59930565189677)) (node (node (lf 118209782145171) (lf 917521) (lf 118209782145171) (lf 118209782145171)) (lf 35737953443865) (lf 53332287348821) (lf 7852564533)) (node (node (lf 53328528793625) (lf 139650191573046) (lf 53328528793625) (lf 53328528793625)) (lf 105015911309471) (lf 995415378645057692) (lf 3162371)) (node (node (lf 8486322024707362447494) (lf 15704342624) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 127007486189767) (lf 65427854647335) (lf 3457353))) (node (node (node (lf 1450129) (lf 15436128358) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 6107586627) (lf 69826572574827)) (node (node (lf 7969714099905612644488) (lf 10201464856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399019) (lf 136903762043093) (lf 16712007864)) (node (node (lf 12013887651) (lf 14630469696) (lf 12013887651) (lf 12013887651)) (lf 1597507) (lf 140202699612319) (lf 3260685)) (node (node (lf 8560118009301034123400) (lf 15704391786) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107132035269) (lf 66527500755045) (lf 3490135)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 12684992683) (lf 129207314800843) (lf 128108474212521)) (node (node (lf 46732801155093) (lf 14362402902) (lf 46732801155093) (lf 46732801155093)) (lf 93696104730989123407855654) (lf 121510330785941) (lf 7584194641)) (node (node (lf 1946378261) (lf 100067638165556) (lf 1946378261) (lf 1946378261)) (lf 35738222026797) (lf 122610379350171) (lf 139104060407996)) (node (node (lf 125906229502117) (lf 119860995244116) (lf 125906229502117) (lf 125906229502117)) (lf 97926681079912863791333380) (lf 15772459235) (lf 3457321))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 1237015) (lf 11274616849) (lf 1237015) (lf 1237015)) (lf 35737953558581) (lf 119311441748167) (lf 111830139851395718072385586)) (node (node (lf 6375596055) (lf 12214337590) (lf 6375596055) (lf 6375596055)) (lf 851282596235411612) (lf 53332555767885) (lf 8523751521)) (node (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47833655337027) (lf 128108474425541) (lf 3440955))) (node (node (node (lf 1302663) (lf 524293) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 62127843434569) (lf 110016824881924623630434348)) (node (node (lf 7896026205551489900678) (lf 98966247473176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136901614297269) (lf 53332287348809) (lf 8121147479)) (node (node (lf 1335331) (lf 117660227125306) (lf 1335331) (lf 1335331)) (lf 140200551833775) (lf 1826911) (lf 3227907)) (node (node (lf 89464347826474012186542088) (lf 17046683744) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127008023044291) (lf 108203214782563847118569510) (lf 3539279))) (node (node (node (lf 10134659219) (lf 16643981317) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337380) (lf 14295916739) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 98967321215016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559987) (lf 136903762043033) (lf 8523849851)) (node (node (lf 55528088969251) (lf 15704342592) (lf 55528088969251) (lf 55528088969251)) (lf 14161584323) (lf 1144036915530023070) (lf 3244303)) (node (node (lf 58827831861283) (lf 16643981424) (lf 58827831861283) (lf 58827831861283)) (lf 8560226109437932765320) (lf 62129454243913) (lf 3440987)))) (node (node (node (node (lf 172037) (lf 3441003) (lf 172037) (lf 172037)) (lf 15906250925) (lf 1679437) (lf 1049465172316979368)) (node (node (lf 117108257235091) (lf 15301927012) (lf 117108257235091) (lf 117108257235091)) (lf 101717107957927) (lf 990910679573217476) (lf 958563)) (node (node (lf 10537361557) (lf 116560312827956) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 122610245066907) (lf 17114710238)) (node (node (lf 8412526040113556504708) (lf 128657088397396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 117111747289283) (lf 15504007363) (lf 3424565))) (node (node (node (lf 40134926082057) (lf 3473785) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 14027448523) (lf 1071985919098699946)) (node (node (lf 47830836387863) (lf 524305) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 122609976631447) (lf 15168323762)) (node (node (lf 14966595743) (lf 119858981978166) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 121510733455565) (lf 8389599297)) (node (node (lf 127005338443943) (lf 126458467762266) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 128108474179749) (lf 3244351))) (node (node (node (lf 1695903) (lf 14228168788) (lf 1695903) (lf 1695903)) (lf 12282405043) (lf 114912791199888) (lf 139104127639757)) (node (node (lf 84628054252196339615170568) (lf 109961363914776) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101716973658265) (lf 66526426882073) (lf 8523800631)) (node (node (lf 6644097059) (lf 128655343566906) (lf 6644097059) (lf 6644097059)) (lf 1144019321196298398) (lf 53332690001951) (lf 3514795)) (node (node (lf 92919941079177) (lf 136354743648356) (lf 92919941079177) (lf 92919941079177)) (lf 8486466157489704943750) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 10403111059) (lf 1187975) (lf 10403111059) (lf 10403111059)) (lf 101716973740197) (lf 14430134419) (lf 131407411994799)) (node (node (lf 50031738707987) (lf 109962437656616) (lf 50031738707987) (lf 50031738707987)) (lf 103916399648923) (lf 136903761928345) (lf 8523833451)) (node (node (lf 55528894308389) (lf 17046683712) (lf 55528894308389) (lf 55528894308389)) (lf 15235342531) (lf 6510321745) (lf 3424537)) (node (node (lf 129204227498147) (lf 139654620758136) (lf 129204227498147) (lf 129204227498147)) (lf 1663051) (lf 62129454227529) (lf 3440993)))) (node (node (node (node (lf 1220741) (lf 3408241) (lf 1220741) (lf 1220741)) (lf 8707709976289488486564) (lf 15906480331) (lf 109412288176133265261609034)) (node (node (lf 99516339658901) (lf 917511) (lf 99516339658901) (lf 99516339658901)) (lf 105015642841239) (lf 990910679573102740) (lf 974947)) (node (node (lf 12684894365) (lf 125356405981236) (lf 12684894365) (lf 12684894365)) (lf 95509714830349899919622172) (lf 990912328639266970) (lf 140203706269886)) (node (node (lf 30239321546787) (lf 139652204838996) (lf 30239321546787) (lf 30239321546787)) (lf 125908377215173) (lf 8634112179769926238370) (lf 3359031))) (node (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35737416605737) (lf 13893198023) (lf 62129722712141)) (node (node (lf 100615582834835) (lf 786449) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 972895731106496662) (lf 8121131061)) (node (node (lf 12819095703) (lf 128655075131446) (lf 12819095703) (lf 12819095703)) (lf 34638576148527) (lf 139103053766813) (lf 8121098337)) (node (node (lf 127005875298467) (lf 138553095848026) (lf 127005875298467) (lf 127005875298467)) (lf 113812943986883) (lf 1044961022799544484) (lf 3211591))) (node (node (node (lf 401425) (lf 1089632) (lf 401425) (lf 401425)) (lf 12550856883) (lf 5704933443) (lf 1067481769849749676)) (node (node (lf 101715094462601) (lf 10201333784) (lf 101715094462601) (lf 101715094462601)) (lf 833265998702641304) (lf 48933972287513) (lf 2039929)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (lf 4362592305) (lf 105785658228184424664121374) (lf 3227913)) (node (node (lf 128105521160357) (lf 15435956326) (lf 128105521160357) (lf 128105521160357)) (lf 99135754527527676485877768) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 14161240211) (lf 12214255623) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 1744981) (lf 140203773452463)) (node (node (lf 120407194820755) (lf 11275075624) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 1794139) (lf 8255266875)) (node (node (lf 99517145063587) (lf 13422559304) (lf 99517145063587) (lf 99517145063587)) (lf 1613893) (lf 6913040483) (lf 3359011)) (node (lf 129205167022243) (lf 12175256455500821782594) (lf 136904835916005) (lf 3424613))))) (node (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (lf 3020251173) (lf 129207314784459) (lf 128108608430249)) (node (node (lf 46732801122323) (lf 13422362631) (lf 46732801122323) (lf 46732801122323)) (lf 846776247694688404) (lf 102762974708232082422267924) (lf 62129856946225)) (node (node (lf 981886983952629915) (lf 136350717116456) (lf 981886983952629915) (lf 981886983952629915)) (lf 855786745484361882) (lf 104576584825608357357961242) (lf 16980476092)) (node (node (lf 99517413531813) (lf 138551887888456) (lf 99517413531813) (lf 99517413531813)) (lf 55530505183301) (lf 7181459523) (lf 3375401))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (lf 7449468967) (lf 15906480325) (lf 130307900137643)) (node (node (lf 7822122132367603810436) (lf 16912539772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552431766) (lf 103367511405016791359471638) (lf 1007667)) (node (node (lf 1302559) (lf 138550545711156) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 51133398294605) (lf 8523817073)) (node (node (lf 56628003266595) (lf 128657222615126) (lf 56628003266595) (lf 56628003266595)) (lf 8412670172895966150788) (lf 107598678058756990325784612) (lf 3522871))) (node (node (node (lf 1679533) (lf 12080021509) (lf 1679533) (lf 1679533)) (lf 1466419) (lf 16040845519) (lf 68727060930661)) (node (node (lf 118209782210711) (lf 1187952) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023593) (lf 48934106603593) (lf 7852433461)) (node (node (lf 53330676293663) (lf 12482773050) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866551) (lf 1135028616763703452) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 917600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 127008023060679) (lf 108203214782563847118798918) (lf 3490121))) (node (node (node (lf 1712273) (lf 15704563818) (lf 1712273) (lf 1712273)) (lf 6863008549520194945170) (lf 6107586579) (lf 62129856929871)) (node (node (lf 7969822190145161576596) (lf 136349643374616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94905178124558541550665770) (lf 119311441764505) (lf 16711876792)) (node (node (lf 8338730055520019054755) (lf 786496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5033730115) (lf 140202699579599) (lf 3326221)) (node (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668906181) (lf 57731273498697) (lf 3539287)))) (node (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (lf 15906218155) (lf 129207314768067) (lf 136904835670185)) (node (node (lf 46732801187861) (lf 14630838362) (lf 46732801187861) (lf 46732801187861)) (lf 93696104730989123407855638) (lf 121510599237829) (lf 111225344864161882050265136)) (node (node (lf 4093878293) (lf 102266661453876) (lf 4093878293) (lf 4093878293)) (lf 35738222026781) (lf 121510733439131) (lf 2089087)) (node (node (lf 6641602578041397330052) (lf 14227865684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 112713432342723) (lf 15369789635) (lf 3522857))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 7449731143) (lf 1071986469458690218)) (node (node (lf 30238247673875) (lf 12080021521) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813353) (lf 119311441748119) (lf 1859795)) (node (node (lf 86441664369572614550798358) (lf 109963377180726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1135011022429913260) (lf 68725987057749) (lf 8523751489)) (node (node (lf 100616656707747) (lf 139652339056726) (lf 100616656707747) (lf 100616656707747)) (lf 56629748359235) (lf 128108474425509) (lf 3506491))) (node (node (node (lf 1433735) (lf 1089600) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 62128917192777) (lf 139104127639781)) (node (node (lf 7896026205551422750854) (lf 100065759117336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 66526963769431) (lf 8121147447)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (lf 140200551833759) (lf 53332690034775) (lf 3326211)) (node (node (lf 89464347826477860678582280) (lf 126459138850916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127008023109831) (lf 128108608643271) (lf 3211601))) (node (node (node (lf 10403094675) (lf 16644087928) (lf 10403094675) (lf 10403094675)) (lf 93091568025198314593337364) (lf 14295916691) (lf 61030076833871)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 136903762026697) (lf 8389615723)) (node (node (lf 55528894275619) (lf 917568) (lf 55528894275619) (lf 55528894275619)) (lf 15235326147) (lf 1144036915261587614) (lf 3178773)) (node (node (lf 102816082665643) (lf 16912449648) (lf 102816082665643) (lf 102816082665643)) (lf 8560262138234951729288) (lf 62129454243881) (lf 3490139)))) (node (node (node (node (lf 303109) (lf 3457387) (lf 303109) (lf 303109)) (lf 12684992677) (lf 5436448843) (lf 1117020816129196200)) (node (node (lf 99516339626131) (lf 15435874311) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091751) (lf 990910679573217428) (lf 958547)) (node (node (lf 12684861595) (lf 117659824472116) (lf 12684861595) (lf 12684861595)) (lf 35738221977645) (lf 999920078253867210) (lf 17114710206)) (node (node (lf 8412526040113757855876) (lf 14227996756) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 125907840311491) (lf 15504007331) (lf 3473717))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452263) (lf 14027448519) (lf 1941613)) (node (node (lf 47832447000599) (lf 1187904) (lf 47832447000599) (lf 47832447000599)) (lf 66524816023607) (lf 122609976533143) (lf 8389599349)) (node (node (lf 10671579287) (lf 12214599734) (lf 10671579287) (lf 10671579287)) (lf 35738356244535) (lf 139103053766869) (lf 8389533793)) (node (node (lf 127005875314855) (lf 128657491050586) (lf 127005875314855) (lf 127005875314855)) (lf 56630687883331) (lf 130307497435301) (lf 3350935))) (node (node (node (lf 1695919) (lf 14362386518) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 1728595) (lf 139104127639725)) (node (node (lf 84628054252200188107210760) (lf 116558433779736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280873) (lf 53332287332425) (lf 7986798679)) (node (node (lf 87650737709102135901454371) (lf 12483166266) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1144019321196232862) (lf 52232909938767) (lf 3547567)) (node (node (lf 128104447402149) (lf 138553766936676) (lf 128104447402149) (lf 128104447402149)) (lf 1646665) (lf 1071984270166999238) (lf 3473749))) (node (node (node (lf 12013723795) (lf 10200743943) (lf 12013723795) (lf 12013723795)) (lf 101716973740181) (lf 14698569923) (lf 140203773485263)) (node (node (lf 102814874558611) (lf 116559507521576) (lf 102814874558611) (lf 102814874558611)) (lf 103916399583387) (lf 977398781112287384) (lf 8523833435)) (node (node (lf 55528894341157) (lf 116561655005256) (lf 55528894341157) (lf 55528894341157)) (lf 14161633475) (lf 53332555735073) (lf 3490073)) (node (node (lf 129205167038635) (lf 139654889193596) (lf 129205167038635) (lf 129205167038635)) (lf 58829979623499) (lf 62129454227497) (lf 3514795)))) (node (node (node (node (lf 1351813) (lf 3482023) (lf 1351813) (lf 1351813)) (lf 1433647) (lf 14027432133) (lf 109412288176133265261609002)) (node (node (lf 117108525703317) (lf 1106032) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 1761367) (lf 974931)) (node (node (lf 14832378013) (lf 126455917625396) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 999919527894007962) (lf 140203706269886)) (node (node (lf 56627600613411) (lf 119861129461846) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 1876069) (lf 3408183))) (node (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62125695672361) (lf 14966972619) (lf 62129722712109)) (node (node (lf 118207768879251) (lf 1187936) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 999917878962077846) (lf 8389566565)) (node (node (lf 14966579351) (lf 12214730806) (lf 14966579351) (lf 14966579351)) (lf 34638576148511) (lf 139103053717709) (lf 8121098305)) (node (node (lf 127005875364007) (lf 139652607492186) (lf 127005875364007) (lf 127005875364007)) (lf 118210990497987) (lf 1062975421309026468) (lf 3375433))) (node (node (node (lf 663569) (lf 15301640197) (lf 663569) (lf 663569)) (lf 12282388643) (lf 5704933395) (lf 1135037413930401964)) (node (node (lf 119309428007063) (lf 125354526933016) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424628641944) (lf 53332287234073) (lf 113643491687329514818043960)) (node (node (lf 15235063971) (lf 13422362688) (lf 15235063971) (lf 15235063971)) (lf 4362592289) (lf 122610245099727) (lf 3178765)) (node (node (lf 6789194545579406164104) (lf 136354877866086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485861384) (lf 1071983720075411622) (lf 3408215))) (node (node (node (lf 7748434236364146507923) (lf 12214919222) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 51132995510293) (lf 1076488969238724782)) (node (node (lf 120409073901723) (lf 125355600674856) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221098) (lf 51133398212635) (lf 8255135803)) (node (node (lf 125905424130211) (lf 125357748158536) (lf 125905424130211) (lf 125905424130211)) (lf 46734143692867) (lf 7181475939) (lf 3457315)) (node (lf 837765199746654370) (lf 12175328513094859710530) (lf 128108608659657) (lf 3457381))))) (node (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 29139004497941) (lf 13422878792) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163456660) (lf 119311307530437) (lf 7584211025)) (node (node (lf 981886983818403986) (lf 138549740404776) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 122610379350227) (lf 16980345020)) (node (node (lf 125905692598437) (lf 139651399532616) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 7181459491) (lf 3408169))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (lf 11879702695) (lf 15906611405) (lf 131407411962059)) (node (node (lf 7822230220957683957892) (lf 17046757502) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855784546461073558) (lf 103367511432038939215052822) (lf 811091)) (node (node (lf 6375612447) (lf 139650057355316) (lf 6375612447) (lf 6375612447)) (lf 139100905971885) (lf 68725718605909) (lf 8523817057)) (node (node (lf 56628540137507) (lf 14362214486) (lf 56628540137507) (lf 56628540137507)) (lf 8412670172896167501956) (lf 107598678076773038304034852) (lf 3359035))) (node (node (node (lf 918828892453732484) (lf 12214902838) (lf 918828892453732484) (lf 918828892453732484)) (lf 3691421747) (lf 8781650092566125297862) (lf 62129722662989)) (node (node (lf 6715326495144419672198) (lf 16912449553) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974313) (lf 66526426882133) (lf 8523817079)) (node (node (lf 53330676293657) (lf 109963645616186) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866543) (lf 1135028616763637916) (lf 3195139)) (node (node (lf 1384489) (lf 16643981408) (lf 1384489) (lf 1384489)) (lf 118211393151171) (lf 108203214782563847118798886) (lf 3162443))) (node (node (node (lf 1204243) (lf 917509) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 14430150867) (lf 62129856929839)) (node (node (lf 7969822186296669536392) (lf 138548666662936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178124558541550665754) (lf 136903762043081) (lf 136904768684216)) (node (node (lf 1351717) (lf 15301640256) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 140202699579551) (lf 3162383)) (node (node (lf 58827831877675) (lf 138554169589866) (lf 58827831877675) (lf 58827831877675)) (lf 128106595131529) (lf 57731273498665) (lf 3359067)))) (node (node (node (node (lf 873787397950718084) (lf 3359083) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 981897982156300482) (lf 1117020816129425608)) (node (node (lf 83417800140907063963435012) (lf 786439) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 93696104703966975552176150) (lf 121510599237781) (lf 974965)) (node (node (lf 6241361941) (lf 12080119860) (lf 6241361941) (lf 6241361941)) (lf 33539064504365) (lf 121510733373595) (lf 115457101795695841518534718)) (node (node (lf 8412490009117514285188) (lf 125358553464916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 117111478853827) (lf 15369789603) (lf 3375413))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 47830433718291) (lf 12214255633) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 122610110881991) (lf 1859763)) (node (node (lf 10805829783) (lf 116560447045686) (lf 10805829783) (lf 10805829783)) (lf 1135011022429913244) (lf 53332555767837) (lf 8523620417)) (node (node (lf 127004935774371) (lf 14630518874) (lf 127004935774371) (lf 127004935774371)) (lf 47834058006599) (lf 130307766132933) (lf 3178813))) (node (node (node (lf 1695879) (lf 13422362629) (lf 1695879) (lf 1695879)) (lf 3959873587) (lf 101553901283135817486237712) (lf 130307900350669)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 53332287348761) (lf 8523800679)) (node (node (lf 2885984291) (lf 12483035194) (lf 2885984291) (lf 2885984291)) (lf 860289795624386718) (lf 69825498701915) (lf 3416479)) (node (node (lf 89464347826477860678565896) (lf 128658162139236) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7896134315035445444742) (lf 131407277777095) (lf 3375445))) (node (node (node (lf 12013707411) (lf 16912523388) (lf 12013707411) (lf 12013707411)) (lf 93091568007182266614972436) (lf 14698602707) (lf 61030076833839)) (node (node (lf 50031738724379) (lf 102265856147496) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 119311307448473) (lf 8389615707)) (node (node (lf 29140078370853) (lf 16643981376) (lf 29140078370853) (lf 29140078370853)) (lf 13624729795) (lf 6510338129) (lf 3375385)) (node (node (lf 129204361732267) (lf 17046683760) (lf 129204361732267) (lf 129204361732267)) (lf 8560262142083443769480) (lf 57731273269289) (lf 3342685)))) (node (node (node (node (lf 565253) (lf 3342701) (lf 565253) (lf 565253)) (lf 15906218149) (lf 13758980293) (lf 1117020815994978472)) (node (node (lf 117108525670547) (lf 15436144742) (lf 117108525670547) (lf 117108525670547)) (lf 105015777091735) (lf 972894631594852500) (lf 958515)) (node (node (lf 14832345243) (lf 119858847760436) (lf 14832345243) (lf 14832345243)) (lf 35738221977629) (lf 999920078253867162) (lf 17114579134)) (node (node (lf 1368103) (lf 136353669906516) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 15772442819) (lf 3506485))) (node (node (node (lf 79791760605864921497911300) (lf 3219847) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 14966989007) (lf 62129722712165)) (node (node (lf 47832446984211) (lf 13422362641) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 999917878962176198) (lf 8121131109)) (node (node (lf 12819095707) (lf 125356540198966) (lf 12819095707) (lf 12819095707)) (lf 35738356244511) (lf 121510733455517) (lf 8389533761)) (node (node (lf 100617059360931) (lf 14630649946) (lf 100617059360931) (lf 100617059360931)) (lf 56630687948871) (lf 1062977070778040516) (lf 3547567))) (node (node (node (lf 927837191354318982) (lf 14630821978) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170915) (lf 5839167571) (lf 139104127590605)) (node (node (lf 84628054252200188107194376) (lf 117657945423896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280857) (lf 66526963769429) (lf 7986798647)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 1144019320927797406) (lf 69825364451415) (lf 3383707)) (node (node (lf 101716168335497) (lf 139653278580836) (lf 101716168335497) (lf 101716168335497)) (lf 99135754527527676485877828) (lf 1071984270166999206) (lf 3490133))) (node (node (node (lf 14161207443) (lf 11274616839) (lf 14161207443) (lf 14161207443)) (lf 103915996995749) (lf 14698569875) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 117659019165736) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276715) (lf 1117012018962432152) (lf 8523833403)) (node (node (lf 88255274378863047984037892) (lf 117661166649416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15235375299) (lf 106389051217826615441096736) (lf 3522841)) (node (lf 102816082649251) (lf 58829979639883) (lf 57731139051561) (lf 3375461)))) (node (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (lf 3288719403) (lf 14832771277) (lf 131407546245323)) (node (node (lf 117110136316053) (lf 16643981319) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552530086) (lf 65426780905495) (lf 974899)) (node (node (lf 12684861589) (lf 128654940913716) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 1810525) (lf 8523849849)) (node (node (lf 30239724216359) (lf 14362083414) (lf 30239724216359) (lf 30239724216359)) (lf 7822338331541218279556) (lf 107598678076773038304280644) (lf 3424567))) (node (node (node (lf 9887797121271134814212) (lf 1187973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 16040714443) (lf 68726792478821)) (node (node (lf 100615985504407) (lf 15301640209) (lf 100615985504407) (lf 100615985504407)) (lf 31339638497305) (lf 999917328870719638) (lf 8389566549)) (node (node (lf 14966841503) (lf 136351656640566) (lf 14966841503) (lf 14966841503)) (lf 96114251527134608856825886) (lf 139103053717661) (lf 8120967233)) (node (node (lf 6715398561535624495238) (lf 15301640288) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127007083520195) (lf 1062977070777794724) (lf 3408201))) (node (node (node (lf 1187977) (lf 15301910628) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 6107619411) (lf 1957999)) (node (node (lf 101715094446217) (lf 126454038577176) (lf 101715094446217) (lf 101715094446217)) (lf 1116994424494424216) (lf 66526963769369) (lf 136904835801273)) (node (node (lf 11476983971) (lf 14227767360) (lf 11476983971) (lf 11476983971)) (lf 4362575921) (lf 140202699612375) (lf 3195149)) (node (node (lf 8560081976655523119240) (lf 138553901154406) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128106595147973) (lf 1908841) (lf 3424599))) (node (node (node (lf 1220629) (lf 12483354682) (lf 1220629) (lf 1220629)) (lf 846777897163571364) (lf 64327135043605) (lf 1144045712696787118)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221082) (lf 52232909840411) (lf 2072701)) (node (node (lf 99517413499043) (lf 126457259802696) (lf 99517413499043) (lf 99517413499043)) (lf 55530236715075) (lf 7181492323) (lf 3227941)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 128108608659625) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p1866901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad451c414d86661bbc4e486f51396053415ac51f0e0d053631a898d085626fc4cf86a10d321a44389854b088217c451189c7098e053415a86dd070220cc2cf8a378ea21ff2511c9bf0d421a4442d8a23146e18342d088fb031e05cc1428918947b10ac199899f0d621ab4350869106c611ac1b8898d0e0e1c4c28f81210a9605342f88a23146e167c2d0838702ce25ec142860d123205cc47d4a378d4a1a643fb87fd0eae1d443cd87d5147225ec3068a3711f6236c1588a3b816a0a3251cc6a30d220e1c2628480946f1a9434c84f30c02183437289c111f60aa4519c1a30515288e35286a30d32175437086e3138213041548a230fee1d5c3cd87db051a128405a83b311b613cc4bd4a2389821a8c35086990d22167c2d0838702ce25ec14284f31232236c05a808b0946120c416ca330fb517c62ef85e10baa27020a6c99f0d4a1a8434c86911176223c42c89c7098e17c415a86dd105a20bc3ab874f0f361fe4146828b0b4202dc05c8197029a00042ee87471446270250fc85b112210040fd8409080626bc50986f513960bec38a4a1390b6224420081fb0812100c4d786ef13920bc451c4409880207e40fa88bd1122216c2048a1f13961bac37a89c9135e03f407f80f700ae284c50580470c5614e42228514943f102420081f903ea22f4448885b146e272437789af01fa03fc07b8743143e284c0238515084e18aa51bc2f10e0e102445e885b022e282c1788704946b0ecc4bd4409946a102428e89af0dea1c4c4e54a3588020bc4204851d135e1bbc51c89c888130bc420081f903f607d420489af0dea1bbc4e589c9146e28d451cc6210e0928de3118704946b1c5450ac2f70d65102645e889110b6146c3a189cb0dd62724204853b008d0bc620081f903f622f4448885b05ea28544e582f113921bbc4d784030a3a1d0e2b1856100ad0bc650a89cb08020bb4178830703f607d445e885b064a0c84517804712ca1d0c35986290e2928962c886b28e87104c48c88bd1122216c35689f70c56267c32f8a1f0ce204944e289c10e061c5c28f853d0846152c09e898d146e1d0c3b4c73d138d1d0e51289190d461a8434c869110b6223c42c8a31137e28d44bd87690f1e1e5c3ab875310061d243eb85c7076a065c1538935034e06a40d1874311f6000430680850dc213042414a3785520aac1508934946b1a8c34883b3070e13143a4848114671d5c3e74a318b7a16dc304818c944b177c2f085b7137d1da6352869104d609b40b3808b0b7a236c4df84f302e61b9416c88fa8e931a8c350869914611d0e35286a30d421a6434888bb111e1d0c3a387450e921d743b48049076e2894135878f0eae28c63ed8803094217142608a2d8bbe1b82512c6a50d421a6434888bb10b2059c2de89bf0bc205d42e2803f100602343ab878f04d9288e3a481a913f5283e0008175141d285620082f503f607d445e889110b61bac37a89c9135e0c9402384098a72146c201c47708ea003a200c8bd10b6285420186ad0d5e0c0c200840913961bac37a89c9135e0c94191851b143714e402344098802285420186af06060c1435688bd1122216c1a48347143e015c3178a2f13921bbc4d785610a39100650a84030d5e0c0c18288bd1122216c51189cb06920d1c02b8401081628b2201ca15117a224442d8a1b139628c450f863308060c0c180826104c610240074403912222f450d89cb1462287c319862d142a216c517840313921bbc4d7840b00ae0d1c51283049463286c4e58a15117a224442d834906020c14358826104c6003c2018631145e272437789af0ac61472517c3251415100e45e885b081a100c516c9af0dde27241928323008d286e50a88bd1122216c37586f5139226bc50d840d14460c0c512c26104c6003a511c6eb13920c945124a1b8c62282c192853b06061ac428d4a15917a224442d8a15022a286c07e80ff1426289c50f89cb0dd628944e48a0b1445289e31686330432106c0234a1b942a045445e885b135e289c3778a1a942b22f442d8a1501fe03d44d786ef14522722515c9650e7a2712514ca0b0e09285642d8891142628a413082f9001e28544d78a2b0dea04e4510c7171395285645e889110b603f407b8a15081a282c31989c90dd62882514c85b1122284c45e82fd026e28a43168633083610240078a2b01ee102c0238057042e08cc0b24a2b935e040c37781170e0e2722204c8bd1122103420489af00ae1bd41a389ca945304dc45e889110b608dc02b8675087e272c51186eb0dea27244d780f71415289e4d786ef1392288c45e885b022a0c8c0238419135e1bbc38189c8944b22f442d86eb0dea27244d78323080a011a511c8bd1122216c318862f0b2e166400780ff01f226bc37a8a219396287e33b867500ad28763b4875f807e1d243af4a1b9416272250cc6610b8d285e3a18000942b165c20686309427165c2cc800e94230004507c03f0e8620d43ae4a0d90761e6a505c6550ca6011a504c40b0ac21452503c6af0bc528161e284b694070e1c4bd4a018daa17124ffc27f123127f60248747106e1da24fdc769009127e61b683690c5527de2388473001d17a606084ba8bc706d42ec44d789ae274c4ee85e113d5135e26b89cd0bd2274226bc5e30be2276a263c9f7098e2624266898c898f135c263899e93ef265c4d484c3138d) (q (ReplayFast.packedGroup 6 0x2842564c7a70b411f1e41a87c6865f0da420b83a4865b0cbc020832c958f11a428b4ac5836a078a561c421083a16da560c80f081d2afe211839e957b108c1d24ab5956a2aec47985f512f92aee2fc85f311f92ad655a89d0957316242dd4ab7857e00cc06b4ab5930617dc4814a1b8a76286a555c3c30ba91e46555879094e313945384ab3835a0a8a3e1c81d0f852ac60dd82a2905f1f444174aaf842a011a556c2d70dc52aae41c8786955320ec3fb47df90621f7a553c82d09411f6e41d87da954b0b5c3724aa389d61b92550c23f039d2a7e51f87f6953b0ecc2e24a9b8b161aca3f8c8350fe1200e401883b0f792a6615486e4952f0d9c1e8478d81fe0c123aac7550f191e264188788952b29745104a938af617122d3c57b0b91168e2d186930b4d218612d834505fd211600b801500221b9454386e1059e21142ef86010c0e2104425886710c2217411f86c30af6073c2d28a918ff21e1a547c56514452a361e285d495172a143b84a898466015a543c2cb0dc92a06540884a8f5f1ebc18d4a8590721e42541c7bf0ff320e43fc4785941a1e123bac7f50ee9294e3068a52950321643a0886694fb005c0098a7c94ff0e740234a7d88ae12123c5c25305960a823a8c7510f1529ee355878f1076207a53cc659008d29de2c485fb0ba929d627186e694e7138c3704a7188ce12ea537c4e70dc129b63018a6894d728343c74a6985aa1b8a3a7c74f1009299e12986b294cb0b3c3714a6384de1e663aa879894c3094c16382a28ea71d4c3eb4a5f89c61b9252ec4850ffb1ff440e87d494b709bc52cc7d714af1fd43cb4a558f7e1f4641c87d094a70b5437347a7946e1e523c1c55f097d09c6415878284d309a434b82708eaf1d5c3d34a5189c6293e2fd86e08f8b1d4c3e24a4d8c9a1c12525c4ed0dc110be1db84a1085e1712524c3c50bb1291e2768a458c0e1b82270c46709c212ea521c25305960a8a520c247055a068c13785c90f1e28fe41d8802946b108c0234a218d820e1c2d24a138af616824fbc6f908b21aaa407c41913ed1da623384e309711d262dd85b9084a0e7a179c44305e51d0e33d844300ad1c660fd86328d4715f431b861c881306bc30185d8880720ec40742f3846e015a0a6c14d13861bb44e484030e0e1a8c1798403029a270c37989cb0dda272437c89af117a224442d83250646011c38c851907fe102438e4719829a270c35182f30de6272c17787188d4705344e186f9135e1bcc4e58891117a1d0c1a382f30e29144e33089c085e7100c0a689c30dda272437c89af117a216c38383250646011c381841b0a261ac4179851a8a2705344e186f31396224445e86f9135e1da43a1867b1382271437689c908061c441188707064a216c19180470e06195c4df85e1084a18d4190891912ca0c1c2af899f046a158c2a5865f060a03fc2898a2b138e288449a82ab147a23ec50987570fb61d243518a3494271a9435086910f1e1fdc136859f00fe12644c6847d142528f615585e10d421a6411f81a302e6171c0e48a39900620ec3c24a21854e0a7c16880c88d471a8c34c860d0dc21b8c26084f3059e128c46d80b512691da6201814d13861bcc4e586ed13921be44d788bd11221da4204843f0a320bbc38349f788361c0a3b4c14d13861bcc5104403829a270c37989cb0dda272437c89af117a224442d85390a76011c191840308121c5c3a1850b0a1b07b4180440986920d1c02b44038806098c448885b04c2003c358814d13861be44d786f313961584203851d05f21c5a201c14d13861bb44e486f9135e14e445e885b0a76011c191840308020bf2201c409029a270c37689c90df226bc29c88bd10b614ec02383230de6272c4488349068a0d1c4b28057126a1d0c20183030a1a03fc19986f31396224442d89f7001e1da44e08a238cf21c4a3b4c9ff137e27142f0876893ff163c3594769938a18dc21586ed13921be44d78539117a216c29d80470a6a263428f86f313961a9435086990d221c4c32f8443138a1c143b48217070227fc2cf87f70eae1e6c401828d0b8a02ac1da84bf133d27de21583330dda272437c89af0a7222f442d853b008e14d44c6851f0de6272c1b187130cbe19e422189c1138a1da638286350cb2085c4df85e113fe27dc3b449ff85520aac4ff49f78d4a1a6445d888f10b227dc0d188fb14261d5c3cd828d015612fc4cf8a1f817202dc0d34a138d461a8434887cf0fee167c1c3897b0c1a1b8437184c109e60b5424189fd91b6022c48c49f78d4a1a8434c88098516171c312c7a10be3207440441a7834e06a4287c9fd0001100e0f882fb08061472204c14d13861bb44e486f9135e14e445e885b0a76011c191850f06061006106870485e310fc389414d85e22724200814d0c4a07d445e885b08120c9402384190e051026200814d0c4a0bc438289c885e3053420081f903f607d445e889110b61bac37789cb135e103420584050806003c02b804705e203fc131834902460bfa178c14d080207e40fd88bd1122216c37586ef139626bc2068743001e0ad607f8516829b10040fc81fb03ea1a8434888bd1122216c17884090d5a1ac44fb8403133e26bc37a86ef13962724509862b0c6a282c32689bf138a287c17f8349068a015c49a8965147a003c038846d131a05344bd83870be6167c3fe87510faa) (ReplayFast.packedGroup 6 0x21c4412481d90ca208a40cc85110411fd6431881e8fdb217c40e47b59086206202bc8490fe900f642b87ec805320fc3da4019803200a201dc019007900e600c8038806f006401d402180b2008201ac059006d00860108034806f008401b4007800e015a002c00500ad000e0018056801f227400748739116003a41dc889001d20e6441800e906321f4007482b914a003a414c891001d209e450800e904b229c00748239132003a410c887001d207e44b800e903b224c007481990f2003a3fac87f001d1fb6446800e8f6b21cc007404d809a003a025c04b001d00be017800e805b00b400740298052003a027c04f001d00ae015800e807f1ed401f40018f6a00023a6c8190e991d2e415874a8eff20ac3bf475b90561d6a3bdc8310ef51fa641c88208fcf20e43f447a990721ea23bcc83b0ef11d8e41d87628f6f20ec3f347778f6e1dda3f1c7f50fd91f2e3fa87e282ab20740aa46ab90521aaa3bec8270d551dee41186aa8ef3207c3554765904a1aaa218c7cb086105563be81548ec71dec0aa412d8ef204b201fc765007d1d863b0803e8e9b1d8c01f40018e9a00023a5c74b00011c662cc8718943f1b5c50f4acb8df62b2a52ac6c114a927de2be89f694831b5c5204ad18bee2c3255fc6c316b52af63608b52953f15ec54f4aa98bca2b42217c6d5085d069e01281a680f701e403d4a97800e2d123a1c6c116091ba612e8b828c83179c55444538d821902227c02f0e8505de00a8176835700940d543b9804e0ee21c5c017071510262ca8408806b004401a43d380ba113a01bc011006d023e009808e87a3181c37443cf805e2a5a00fc01f157d0e8e00f8abc873f00bc1e942f3805e0f3a121c02f07a1028e00f83a2807b00a401e406580ca114a00dc01b0145029600d80a4814f006c053406380c6090a01cc029007100ee014803a848300bc17940c78056031a064c02b0191032e01580ca838700b40e141bf805a06fa066c02b0199065600f839e8153006c054414980c6090200ec01d032901860308148838b00b40e241c1805a07021d2c01f07490e8600f83a0874f007c1d34193803a064a0c7c01d031d064600e8190831b00740c64b59882e2d62197c01f065d2e9e30486e6974b096c5c24ba3881614525d0c40b0c612e7e1e685dc888f102c2234815903a20523c9c8310f25204641c8810973b045c17f476782720bfa024c76700912e6e10681fe964b0ecc5924b99848e1b6405a82af051e2c2c25347478e8e00025cbc73513192e560ff82fc972707ec17e4b91877a12ea5c7c46f0d652e3630486e297171834374c4e70dd12e26267898c970f159438b4b1b88be262a1ccc3990b6d289e18282fd022a289a03dc07b16352e160da829e970706ec1534b818086010432d4b7f88d214d43838ac7166f145410c8115101e011a1a9c6970d2a1a3c05a8b3716fd0d461a9805106a12ba62ca8ae896ff02d426884a496fb14fc29e804696f7010c022832a96f3130c57c4b77850609fc08f80a48e931d2400f85ba95a315ec5684b7585622dce127833505152b3e22c84d5159d208641086aa901315fc4044a89805a2a2257ec4d508b22bf25b8c34d0e2d2dbe124824712512db636286c3131d2dae23384e3092927de1c389f70b3e28dc4124b69869a159c38b4b5b82e62d6c5544b679142015a5b2c13b097d2d8e005800d16792d8628b851906ea10425afc57b0afa27625aec1150a3520d654881ca8e9f1aac3a785c48ecf20d43b34b5b8f4e09aa5acc36908212a7e2e28a9f0b3d2c1e3558b0709412d5e00d801f09312d56124826a96a712043fe85a496831b545a04a558bc20e1c1eb8a5509012d461238a3a969f17842cf47d390621f4a5a6c25b0d651fee41887fa8ee720c43b947c190621f025a5c09905011e963db87a4969301e40804b478b12299a5a2c00b0796031c25f4b438ce21c4a5a0c4a10b8a2cfe2f887e0967b09943594b3b8bf6175a59cc467096d295e2c481890bfe16ea3ebc7d714ae09b2597c637165d2cde585828c966b00240068478966728343e74b31860e1c12597c57d0b41287e1468a1f05151dae3b58048965b095417f4b2b813e03aa594c2d101d12c9e3308b258afe1712591c24704d52c7603f8b1c9643171c58fc3330cbe1c5258ec37b092d2c6e58486b295531b0c0b98a128f372aa43cd4b1989d62a9258bc5fb0d012c5651f87ce9627022c1374b118346171a587c1a30d56171c3a7c74f10411e7e418879e900f20c44034b0d8d8205cc13587a714412c2e3f187f50f452c26004800b0b352c1e3ee883910412c1636a845707660e1c250882d09012a9e5538aec95ff1b6457f4b03847e0732580c6c515b52bfe05a84a295eb2bd41364afd870e120257dc30704d52be622b848095ef0b3c5624af58fb61e3a579c47702012bc632f871295df0b3c1514aed88ae120a575c1bb0bb92ba60dd85d895cf166c3594ae5849e0a32571c2cb04a609fa335c66b0b8d0f661bf83ab07b12b8619a828c95bf068c2e446418afa19041c4859e918b1e6c41d876e906f231445e874111691d1e41b8746943b28740244add810e09b23aec75d007d2b6e22b8ad98116120a56bc3870b3d285e52e859e8e8b1d1450b4ad587661282569c08b04d92b461c38acf8b3e2b363fe84809597079c0f585050a0603bc07983f907ea))) (q (q (ReplayFast.packedGroup 6 0x5cc55e4c7b8ce21c523dac1a30f690a6614c85dc98f318343734c7787120e045084c758986115c57f882d116931ce2bf8b4098e310f428d4869826e0d3a42dc741001d2136426885b0e8221a2099c13300c12b5636a8ad4940319845004c6f8ca2193c0234c6d813e0a02635cb3f0b91200e40183da98d30dc421a839e98cf0c9c1948046946b1c143818327065228d2557c7050e0616e40918aae98cb1e943554c6396ae14d4383870306460c94212804698c3115c264808b0fae121262fc1170605317617f820b06092e6e5968303045e2e6a597c1890b7122fe361857d117e2cba62dc34505f931660a686fd129d315e360838708b2315645f859e917b22f400280031045283e0b68a0e98a70b2c14f4c5184da313e52c848288c304d40634223851a088c14743ab88c20eac2524c4d836a0b3c0f04c4b810209341364a7f892a125c0918a7e943315fc50c4b058d5e2c12624c005000e00aa623c4bb08820f3a622c7a71819310e22c850498831ddc3f24c3f8ea61df2569c2bb15a50cae10c832a987b0f7c1b383a0987717d4597c173165d29e652c8484917f28dc3b2405b8cae29e2013c05b02e622fa011c0270046129261cc57f0fd130462c48c10982709746094c37873616da0cec583033a171a61ac3691867105c1d04c278eb61d821ebcc2707ad30c62348535092930be2798850985b105c28d4c2b8b7216f4303819498530afc5694c278fb61ef23ddc45709410ee63dd83b890af13cc42b4b29818213ac5944a0589ce2812612c43500c9308e453851a984313b46024c1f8b7a30764238630982f11dc12f86b28a47148c60b4c1b84ba30662cc86b2982f03bc2824c15827201f2609c1b7053d30462fe8a8c981f19343844add84920c4456e444988920ebc1ed4c0d8af6179c2d24c0b800a1ed2604c0051041301e1cd85be980b0e6c2494c03872e124a22ec45d010a120a600c5f10ec92f6e28f83070e0d198e38387050cb2286a2bac9c50cc6270a22dcbdb116a116c22e8746844b1e5c3ba87530f2a1f0c51b808b09b200cc1c38225156e15d41ee4bff8b1616e25fec15f03f92fee3ad819d0042072a522c4f314892fe622b89ac97ef1f5c5764bf58ef21fdc2d04bf389d62eea5f8c4e9078a12ea5f7c1bb079a2f7a02dc05900b6073a112c3870bee12043538a208443088411281c897db139c3dc4beb8afa26925f4c30f02de2d525f3c4f30f712f9627383f097c7115c2514be1811a09b25efc007000600b25eec58b0ca216f25bfc03307b913de1e584f696bb05cc2d14b378e0e1c0c59b851696af14d43838703043211a45ab8b7f16ba193432b8047022a047c28d8499087a2d625aec5350e0e1c0c10c846916ae2dfc5ae811f008e203c28d806d114d2d7610c84690a6a2d5c24a849909da10941d0804706d22d72334c5fb138219a44e24bdb8a5e14ac3af4a5b8116296c45a4bd988b611743a24ad992ce17ec4b448b589b22b6240bc84d116a25ac38287070a7e282a325c64b007e205a58ec7f9150a169458e826e97af030425c4bd5834206742874bd38b7616dc10b818c97a3030415047eb8c9a1fac5be87028cd7068c3354bcf93c611344c047eb8cb2162c3828215041616f43168631072e10fc56047ab8f561fac56582e4979b162c32687030e0a16dc2118bcb8246150a5e4c00d02ae1d225e3cbc7131a13144bd4bc78986132c4ba4bc587662d025e1c44305e52f06235839706f12efe2c485b6977b13c45ddc2d10dc92ee60798a108f731804370438b937e26842a689b080030e2c00087b8976f1edc2018bb5959618725d9c2d10dc52ec64078379084a108c3814baf8a3e2eb631a8702931714ac1c484808f931d2c3e442c5922e153448a42c1931a262c2a68988857b0b0416282bd11d50b0647882c1121d215618488548aaf2eb45d789af0aae267a5d7c54f0aa226725d6c9cb135a15344de4bab849e0a2a0f7c1ef0c5d2ea62b28567000d2e0e47885f512d9289e0fd8a2696b70e742de4b53846208d40b24b4583721772586c055087a2c16319884903f92afe37886ed12a52aa6017802b09752a5e09e80ca8cd715fc367866a914b22944f4863f13ad27de330861a914f04e408048a593d222644eb48a196be18fc2cf489d903a1fb444cc57d0b3d18e631c89e30c7e274244bc44d00660f6a449c5991123095c359488d809e012c2b6488b8de21bac4ad488988d6165c3594887827a0322441cb0b051d21e61c783e8899b133443c45138b26175202fc513138500ee02f803a82ab093c2be819b02d607ac14781550f41191632288ed05662322322c2c30562233231cc6390c8a273a269c8d9016a24ca266c4cd133e134c46d4163801a058c207863290ff125c090849290fb096423686b28ddf030c15044df8dde1bc44a644cd899a137c46b4863801209644314879938e26a426788e490e7010c0804871805e00b42ee486f927e20840af829e908f0564423486d91960b4448548658bc223fa431c09910bf0a0c1408215031d215e30086e690ab092415c817304d5214e27688518c0e1b9a424c62b041a18ca423c2090319210e36089f6907f179c55f483b8d822aa241cc471152d1d0e2628742801f21a4007483190aa21ca415c853107520a64268838904f211c418482590de20aa411c85b105120864368826903f) (ReplayFast.packedGroup 6 0x57c0e04a1f88ae130c58386ab076e0ed43d28a1e9aa70d2c6a94d558aca19d43894d538cee1c521ebc4c308ae17841d98387089a0f5c56a48c5846e19f2068c2ab0986091c05a808b028e320c46280d0993332646414d51906e001400380031049353e1f683ef083a0e926a6c13b0481324615c883e987708d45bbc83716ed2d562f68b54844b0afc1124af5848e2bd2450c61911412d461578b508ddf1b0c61d454584be1bba2a0c5410086151258ec6c316392d5636b8c90941f1b0c5aa42258bee089200ac015141d296e3628a5a97ab00945ea4cff8cc233fa3ebc6c50fad31863628c6098eb1b1463a4af5855e2bd20b1c6af02c5228635e88a099d315f46744b138d8a2c4a19cc6d306712d4636c8b5099730ae465c416f857205ba45ac6c51169148e37e85228893132c2244c298d8a30a2586c445161932162f58c8495af15f456b445d8d8a11725a2c59516892156361885499c71664671403d8ce200f262dc25b18b52f062c68bc097fb08b45fe4d0b8876342a410c1591041118603984609a97111438b47f5906e001400180070fe9352641b80050006001c4144aab955621c26a3c8370cf2113c54485d894bb01cc52e4871906e000c003800510e12a2641b8a8896ef00145bb4d458eee1f626a1c2d1185d35061cd84989a7f00240c18a2e96470aac5914d3d84c21aca69dc4670d6534e625586e09a6f00cc16181ce9a6b096c1a2829e9a67094c06082c9054534c6004801a9a5f094c5178cfd001232ba696c08b055e09b2695c09f05a60a0a5aac2ad02e62d743d38b549a5305640c74d2786421c22692c4ef0929348e0fd862c8f0711bc3c14d21835a0a7a572c33515c9347e0048157145d347616586e29a37091c1474d198936125423583a09a2f0a3c3c281ca9a2b002c00d4d1389da1ee2688c57b0b8d343e00e816498a7094c6294d0d82ae063a685c36f0485342623986b29a0f0b443734d058bf61b8a15ac4770569340e2fc8aa180660b0c5504d01881a14522f1c5ff0bc533fe2f5857f19c133f6141806b145d0dce1b9824299f70dcc1cf41d9854e07641504cf9832e077a67bc0ff060533d622b8bc499e70db41d24ad78d8217cc56b4cf181fe146a677c36d074128ee3f4879d147533b604f8494959317dc0b98ac910a933ae190825505f933a631b861a95bf1a8434c8ade986727e46194caf854632bc1504ce780160292671c1fb0c610c7e141827f023e338a18ec31d063e011a672c2570b1e0a0c13f85b90b76047c2128ce38432011a580c4c9160133862688bc495af18dc56b4cdd88ce337266fc58f0b793376271849299b7109c091804699b309546364cd786461c125dbc45b06521c1a31dc6930d2218ec1fa861a916306cc2eb48278df22eda394c8b1000a000c00388268e3f168c4b8872913e9168e38f873312e5005e00b80150b4531c62348c71158d221e03b888699ab091c155828a99a71ac414f82a302760322634c3f118d20fb2668c11f0035333e330891e999b1c5c44382a699972484637c90f0e822462633c3e5003d28d61418071145d21364268a3498c721346314c49909a319a5f7c84d1891016e426805a97bf21346374a29909a28a2557c84d155d29fe4268a7e966f213459b4663909a198a5bec84d17dd2dde4268bde8fd721343f54a27909a289a026c84d00992236426888c80972134025402b909a00aa027c84d009d00b6426802c95532134554402f909a00ba438c84d10e128c64268b7c945f21345bb4a1b909a286a505c84d1461011e426804688b721345054315909a28ba0b6c08b028e05b418a80d708b61d6401a4cc98246045c1804cc5884a0e8265fc823197e003a560c84d0d622b02661c21102912b062718aa8904308240fe47b58afa2af202bc117020500f62c885dc805300a44108cc3001d00a6426802914160ca4007864d0fda194c32a8635005a00ac017804d0032013c5218827198a1c1c29f8a1b024220ac1d28065007a2b043608459198e091412a8b0500ae197c33886fd0fea1b5c2bd85e118ae1fa440c880507d6171c30687b4998f0a0414282d5031d3316007881f0e56208a507c3890702283a110c1a10442171a661c73d105105b60b6824b04dd330605a80d0997f1d0441446a781161a9a52ec13501911a9e36185f7070e29743534315862a05d41344cbd88be1534250423b848612fa0b8c23b02e2072265dc3330e2d32e61848249107d32de06282a697c3070411a8be08d4f05cc35386a9144132d60a380d09967117c2a684a2989b180c6264cb1904a2084398800e995f08cc0e04cad846a0702655c321050932a62648afe82df0c540b7826a994f07e41824be1845a18b218bc6c5062e2f82652c12f0199328e30186e699431be456dc57f0ef91f5e04584c90fae2b6a64fc6e50dc2182416d422581161b141124c9d81a623141474b9983460ecc5cc46a782e617dc3534c9b88d2126264cca6b04d9325e0cb8882992b02e42514c938e76003a45fc5f5117d32463308c8f8afe2c3a646c16d0e950ce619c828a844b05cc112826e94f307840f2822702911a9e1c386c5144209bc3538a78991713ac644c2d90dc9310662080d2990f28dc5ae4c85876628062bf8a0095eb1b1422b84c901162bd457f4c838db228ea640c0eb01ce04bc0304c7f87da30941f84c7d870e)) (q (ReplayFast.packedGroup 6 0x27ea6fcc6ad0b1212ec25c844106e506860d0866f0b8d35662bf8d58995709546554a178d82285a6fbc46918e22d6428d4df58a6a11a433187030c9a016c08a811f18e2146c5ac84988b47168c4b7872313e537ce57c848108b22672128c2510ef1379e359825704b200ba6d8c6af0505324e2c485d50bba17fc0df417d8b1217fc0be87488d9b061414346c78d9a1b1c49e873b12692fbe04f8da2977316242ff85d6975303bc5dc46cb8ace15945bb46c78d961b1c6db473d8b1236c2364c25f04ba32fa094c13904b60c14094820b03fd1b1e36486c70d961cf25cfc71b1bd60a9c2e98b7c837b159c2b28b9f037a2ea4357825d1bda17725d4c1bd054e379c25a8b44973f097c00181bd1af91cf66f985650ace1cf4061825f00060d2c6c5473d9be615942b3873d0e2a0d2c5f78c928e7b37cc2b285670cf62ea45cf873c9be72a3c38b8dcd06960d345cf80030e7937c612e804a8d931b244e0873b13b537be29088b49b9b0d2c1a680068037125c43f801a940f18141df8a06878718141e143c7800e0f1c6e643c38cf20f0a39ecd490e7a003a6f6c3cb005d37ae0628dce9bcf32dc1538d7d1b9e37646f5802a996f0d3465b42cd859a00ec071481f9bce207a2f1c5890bc537ae1e585dc9bd3030c6ec481f827e111411b8003000e207a6f3c445027e08dc0024de5818611cc25f45d38ace03141a680510dd2174c6e684bf08e6012a5cfc1bb0b2a001433c8b9e9bc7001c00180051061378612982c71b95324e6db8de10e2615945d48c929bc3090433c8dcd192722f4001800519252df60de8b7d097d377e09080a49bbb078c0f0820f0291376e12982c7036137662ca85930055375e51780a51bab01040c74dd383060a0a6e8c1bd06960a7a6e7c6790cf635826e6cba908e212fa363c6c713961cec4f74dcb836a0a8a6e4cb6b19ba047c21280469b8f2ab455284f30c25371616882cf00712ce62718b389b87183427682cf0dcd37064f5896f0e82271a6dfc6fb0df225326dec7050e0636ee29e8c488403082c1004db982fa16ea5e1c8550d8615ec53d4b5b8bae2f0c2ec4615837606b430a448b89160c9c1948b5a89171ac41428db30916016c3844db7934e1cec4cf4db5860604dc0814db38d6202841424db18bfa2aaa6d7c3250646011a6d6c7070e060c9402d4dab87ea28725adc6ad008e016c5ad4da9864628c2692c103008e04dc19181f105f9336e0498d24906f20dc66d4ce5906e3392426c8371099318e41b8c62989320dc6244bef906e2fba02dc83700b52f7e41b8bde945320dc5144aaf906e2aba53fc83714fd2cde41b8b368cc720dc3314b57906e2d5a5bec83716f91fae41b87ea944f20dc5134005906e0012001c8370005001e41b8006975320dc5d44a31906e28c250dc8371435113e41b844e807320dc01c4037906e00da120c8370481011e41b804688b720dc22d4315906e0c5202bc30305fa04dc02b43c38786176a6d3c83716ee000c0038005005e176a299c8370a6e14cc0234da588be153456a4da388ce139424b4da1813e046c08e8c6d0d6212526cfc1150205312e15d8c4a9b3b20dc6248705042e0a12604c837000e30225b3c8370ac2158c5b34d998a961c5a6cbc7470ebe092c0b74d8b8e2a30ec1534d83906e28c432e4d698d5a10942138498863f20dc0c48b2f0b76109418f4d4d926a068c4e0431d906e0c72605c219042e0a1a3d7c837000e302a3b3c837054617646a685d68eab10fc237851d0f061454216c1171ad10d6611089c70e6a27aa110c7310e6625b2103c06b018d04a609f8766821b0ab40d186d70bce15ec36181730b4a1fdc4008a3f141a1d543cc8d110b920a2c1478221039209ac137842d0252081c1ac810d00921eba419c6af0bb2144c37ac235037d1a964fa86a18e5a25c226bc5330a3500a641b8bb71b0a3664326870108b6195408b81210a7e362c12a8d83165a0c0c0a682850552188c310822f03f6059c0c78cc7058e0b4c0e881db0052135c39d89ef0dea26da26bc9b90dea27ca014c333029a193431a834900521a842eb84d68d431a843488d550d4a16844e986dd8e7e259a014c8370006001c01446a5946e20cc3fb8a0d0d4a1a6434884c70dba24fc4d48c8311c9362e6c58d969b371d044a241fd8c6218ac11881fc9b33362c38283211b2f2edc6c2894f128a1d046c34d9592c6364e6c889ae9b1f18ac6c7862e9b231d044db4d8f8b32363611781fc9b171bf45db8d8505c2361c4d78d898e82258a6c3c9550dfa26da6c2c8370a7214ec6248a28976f20dc5db87029b0720dc1908a290e0e0484140471f8e3e27c2602c837073630142db85bb10fe109c10b80469b03068c2f785c8967f0ecc26886d5190a129e59f84a6982b1abc356813d182935fe21d836f081d29263028a489afb030c1534d7b82fa2d4a6bcc00b01911c7633d871c9ad304d46b44d778bfa175a417c82f0db935966b289189aeb10341794d73870e0ecc2f28a9e9ae3115c262883a921b2434127890a9adf10642084ae185562b826b6c2ab057223b26b5c13b069d35a603981009acf20dc38b8d4d0e25359639c890e9ac717942f089829ac320dc0018bee9abf15ec5a74ccf9242333c48e4d5d865e147428a8117084615226adc6f91ab3300459341b183620a7a65ac08b057632d26abc2cf060a) (ReplayFast.packedGroup 6 0x3524411c7391045279e1a284690b461acc1b6888d130b138c554492596b20da402743138e060c4a483c2530505239e5418b7e8c230ecc54f455d8aba001c0018aa88c1f0f7c302431386261a92302c36705e50c4e31f846903ee37dc09b81130c0a152c2b087110abe2a241898007000618440804313826e044c1a5831306ce0e3c1c9836d0bba183c68c84f1113b239c415ce09103b25b439c89c486270dec2ef804d00f20d64359849500f615e41f286df0c06217c189895913aa279c4b88925120e20744f643139aca3824189481d930a1b0c31b8ac88f5f0b4c14046058c7e37dc09b811308d2145420b83690c0918fe381863e8ddb115c5a0463f90561bb40fb863f0d491ca626a899e8c7f381c1978e1507fe0dec2ef834511421ca46a48007000635846a880a3103a1fb43c1863f1bc6227436c87f7147e1ccc60486010c1a003c3d787f51283068c50c482b8dda0cbc0fb83470de6250428d46ed83ee1bb4381882a8e4f1c9c4e249df93de272c39d89f290570cbc70a83ff0bbe1a9419788a106f621cc41548a18ac21454418c47508ee013a415ce070e3e146c28c800700062a246a886ad08aa11bc388882b106222f440e87ed0bba130c2968acd114121ce003800310e60e92376c7030dd9277636389dd0d9e27ca376c1f70dd9044e03681128ddb0cbc379851b0a2a1a9455f8e0700a21bb41f383e50de60ccc2ef834b0abe0d643008e0d00a20dec31c8b3f00f6277c4988b5f1bfe01ec37286b30202044c15482450222038c5cc4b3f9c522cfc5cb4b998d5631543d289371342320c46e4b3f9c52115c39b8960957f2afc4ac86fb13cd27c622b8b5493bf0db402646f388ea11dc02646ed81460e9c005887287ff0f7c1b380a283ef0ffc0fb88a5000a1bcc37683ff03ee229400283471bee250617787090d491c8e71989430dae2782376c3ff03ee2294002822f046e2a24234800d0dda163c2d9839b0c5a05943918b5904ae09746fb85150982383c08a854b0e1227c45a283590c1213c427188e7199638245cc48e7930a279c4ef89ab13da239c59f89409733276c4818983127a238c5cc89a6967f02d459f49f1895e0bca452c13f026e2b1a14bc2970dc91c8e2348009092a044c6fb47218c72387c4ea46ed8dda1bce2cc8e348ddb01440fb8469001a00246fb8101022618460218605941e0e820fbc3ff001a1844302858f0b661a840fb800501fa04fc28c8b59080a07ec0ca862d0bfa1a020fbc261046607dc0b246a1868e0d2400246058c2209841ff800d06f6177c1d2832f0146011467188a5027e001454481f7068e0d0430289f10c1a1a846938c231a1d1a8670386ed0de61c8435089ec8e431c8470946ed8dda38c43914e1f93ce18dc4f649f1827e00141a385a30ada11bc4f84c238d5a27c638482ef0a3518160fb82610c0216543028165003a349c2d148a593e2146407e8005068e1a92379c90913ea27844f489ef128622940d187f7147e2862376c6ed0de5184600680090c221ab42d583a5065e010c61185148c230ffc70f86110c0e382a71ac237045e18b2308c3ff1c3e0f7c006837b074a0cbc70a80431c1e01140048005020208dc28c862b0c22146c237856c8de71bcc4fa4e319c6238ce36786d3127138c634f869d121227844f48b551285184600481010a32001411b8e030abe146c5a284550e06184400e8e058c1a0d62308ce0716be24c40b385df02f618446e38b891c0a38c2703ce0713aa1b044cc4e3192b227544f689e70df618dc717cc55049e24ac716c7411269387e00680a3032a163c2d98043082e383e7078e15827e04dc28c4e0f801200145448101045e146c35881649c070d341a580048227044c08043ff80a6380c02a835507fe11a42b08e0e941f0f9424a431393c625544e889ed120624f431f8313141d0ffe0068e1f0b1e16cc70a83ff1856382a074c0e701d204640534e2b8afe171a710c6c71c4226a2714c99508ae269a712c9930afe26426a6cd4d11f5385e23784b69c2b389470b46a59c2a1a92713c3e507be12da712ce1f0b66163c7018053001a002438f8101008604543848e2398560d62710c6c70daa277270fce0300aa014c0068009074a0cbc021810106aa1c7e2b085188de71bac37989e68b47168c38f48c785aa09fa451c9d51146231c4ef890712822494086c24702191c8e4f7872313d938764f789a70aa2271270dc5950d6538664ed83b31305380e7018e179c2a1c0c352c6a513d92d7e5af89cf0afe273270ace130e421cd44e54e1393de1c8e391896c8ddb1bac37689e89c2326a42a889c69c171c0c1ac4e0384c2015400683450ac2380c1ac8e0b0b1e181c2d985fb0c121acc0e1846902ca065417d84170a31382e2b08e0b08d2383e17885149c1700342b08e0306b20d14130805506f6177c1d2832f0146011428a85190c021834356845508de0bec0e1816502ce00746e38e0b1c1b27b44b887411391382e5c48e059c0a382639b873512c9381e35e86bf131d2e267038e0917122352704c4c30992236a703c99f1312136446b4e0593b627444ca89c50af614b455e493192621b6436b89a2926324c436a89389c0727c41ff8daf0e1127c628c82ef0e110d661ac89ed13e2380639d89c8834f069c1454dff826a01cc0664dfd82e60ae40e54d0188ea34026fdc33b067a)))) (q (q (ReplayFast.packedGroup 6 0xbc603c82f1001611d41ff432f8242048c14242f180f20cbc1788720905f0b1c48342f180f20cbc29b80a308d216ac17686b3169214741788b58865f028c2d985ab00f2177c00f8c6707be17f4305832e8e67277415e432f884630ac28f8e171c420cbc15ec4c706f621344128dc11b6e0af43994825932a208e4c6881f8e82257a399c6b9105e2be2197c4231c4507be1278b5481ef0b2448340a380f207bc051813f0a1203dc19789f90e631114003432f83de01e4051850901ee04fc197853307ce14d43528535027e1584399432f88460e8c679800d161a001a051c079065e14d405186a487cf07cc00285991741028e03c81ef01460cbc1c7849107ce0f9439847338e663542398c53508d21cc43fa860d0e2608dc1a78d6b0dca04c409b80e305b61474449862710fa012a3fac53506b11cc61a6834b0e2619d42ae432f865e0e8c005847505f1028e21183a7186a0e8423485370a3a002c05147218a6a1a920f7c07903de1c3e29a86f390563832375c6b30de621f403a86ea8de7013406682570dd7038c16d45118af217745af43ff86d20be2196c25d04be013a17cc1910a390bb6029813716b2147215ac2370e2507be03c8423065e0ffc1d18cf3074e002c23a83e5032207bc28e82b5027e11d41aa813f00aa15b41a8829b971e0a6c25d42b588ea003400585611b9a1c140fbcc49167907be1bd807908460cbc1ff83a319e61a9455f8e070016064423a85df0a3a04fc388855f0ac22a246e685dd12622d7c390882b12b227544f689991356115c7174191822e028e09b810080f307dc03c8191014616ac71a82b503de0e5c23488a505f20bb4492804f0b4617ec34086eb0c590be623482ed0e22285431642ed88d22b1c17c8a9a856b303c191832505da011c20b863083df028c15a81ef0c0e168a0f7c1ef032201e405185ab1c6a0ad4453832d088a2c5c2d141ef856a01e405185ab0b66064468081ef080a30ac2d142b5814616ac0c88079056a1c44196862d0a221bae17b8a9a856b06441a48079014616ac71a85b303ee340415a81ef009e20942028c2b04423022189c31d0509028e0c880a308d20c4c3848323064a0bbc616804686271cc405188a503221bcc189892508d201e40fb85df0dd60f941c7804f0ada249455446eb914a24942a58469066630d4196851b0cbe111440f82fb000e354437586311032168c2bc85910fea1b3c387883d100e2a744c28de28e63028c45281910de60c4c492807903ee1c442b08d4913f2216c45e43138de6028c4528469032201e40fb8055046e0d1c1a08313065a30d41f283df19b6125410384e10ad91bce05181f700f2064415a8d01009a013c4528ac705de1c242aec82b1aa1028e0c8807903ee0cbc70a88a103de0c4c1968711088a001c0518c230c620bb438440a38146013c2d186010d010cb6315862f0d5a0bec28d4313846e27e402641ef8a2a146435682fb0c610646381819103de0e5c0fb88a500f216ac71a8313161a000c41281ef114a01e40c885ab1c6a07dc1cb8313161a1cca189c4691c6a2b1c1968101022a1c24412832d0a2a102c54141ef80f206442d58e3503ee0c4c09f8b0d000e000c0f78607001e15743818d508abb04fc001873118110c4e03c81910b5638d40fb8d0103de181c189832d0e0632c2196c4771746000a189c137009611dc28b41ef914e07bc0ca41918e0606440fb807906262294234832d0aba002c0018c71088a044c50786f28abb06440fb807906262294411846910e60f941c7855d111921ce61a851b0202010c0208cef03f9208e0c881f700f20c4c4528469141235440fb8079062622940c884691412001c399c00315051bce61986f307410cb623485150a2e30d40898a0e832307dc03c831308d208dc07b89f91866101402683e5092a0264114822f0e060cb4702819086270cbc70a80f7062620c428a8b0d088a33cc379c0451b1d0c4e1978873000e146c1d286ad03df01140fe40f7846e07bc6c740798e060c4c03c85ab01ee11a46fb863f85f21aca07bc1f7062616cc03c80f70c7e1bcc30388a70d4a228454f46f383ee01e439985a281ef015411782290de62d64450851b009a0bbc07b839510452496001843d114311dc67847338c7e0d1c450856116ce35243998d5091430d1c31f82b5124a22846a48d510e663022230c4bf096e13ac230460f8c1e266a453c41706d20652414c9c51382270c49a894111f501e63818078865b026404b832d1047086c023407980f21a92307c987098a26b2088c9e9130e27bc4d689e10766115c2bf8661168101e618985ab03ee04441cb84691bee37d435980791045044631f83130b6616ac0fb81110a961584388855f0e062d64544860f0bba382c30388290d66146c03c8113114e010c08a8c2b1b9a0994143889d85ae22724f3c96112ba25a4642896c905311d423b88239052208c412463f80a62d6470a435784920c24173411183ee04441ab847508ee1bcc025834e86af145c28a813716b20b7e02a834e82230c4c2d985ab03ee0d341ab86b108ea11dc016801900562494151851902260404021811502220654615828507ca182c07182de86af1acc28b851500f22492189c63f08d20c4c0fb8df701fe249428a82ef0e120be445289e7159a0d5c026836d08d21aca566c347153f22840038d511507) (q (ReplayFast.packedGroup 6 0x49a01fc03f0fde14c20b2c1fb02c9046e08c811b050109465ec82510e892cb613083028b4b16943d38b2295e709243bc4ac78a2a2bcc28c41ed83da0bf245ec00711792afe00480a4944f11a424948b9929e092448c405d84ba348202cc05d00b222e41d983da93e316641308a26924b3124384470f841234a2335c0c3077a00ba202c4050316286c6074405842a19342c58183189210140fe40bb817600aa2c0c2530b7a0a0c2c6858f12490f862c085c4825712fc1f084b8824f04ac09380d48c1f16bc00f45b386860d04002450d834619ac12386250671142e1318cf68a0f342c25f423b800e358411d44a79bca07dc25f43e5965a0c0c11781fe83ef16342c7802a803f07dc00f871706a10e9e026867c874b26342268974863b263447d89c313e224d2175c2eb04aa082418e42cd8af62a720fbc60f084628ac38782a506a2157c0fb42a58bf618041d341f78c1e108c515870f0a16141c28f801f06f6177c1a885610ac61c541528cf3074e0e941f2860d0016003400386f30cee286c426870516be1acc372850d104a0c1c0fb824505520b445638b3f113a1d044688c61121d0a961a885610ac6007c3078a2b0e2a30ec32f84230e1e142c283854b06f6177c2d585b30c0e26146158729048a002c00680070cee1bcc50d853b109a1c142868133104a029c18381f7157e2c5c15280ab094e1d044b0895d059a25a2253c99f12f62704166c6d5094d0a9615282a90dbe0b3459f874112c22574468896908ae33fa59fc99f1232318446d4b1793862b863a0896a957f2afc4d3470f8e1e183a566c72313c224244f489731286256c4a08625088d2b1e4d289a7134223dc4d189150c6e20fa44ec903132a27444e2889d1241129e59283b3094d2afe4f189db1c5238646394a9f96da244c360891a8e4f15842b183df000d1c9639287269457370439dca2b0e7e1cec4b6450d86461432541c4450cfd285612a86b293cf279c4b549f3932a269c49e8af511c522664f98899123d27ce44c8b5d1201018e031895085370a6c4f946ed876613143764a0f922605cc47a431d863a0bf2504c45715a9183e38186f28223183c08849f99276269457a88e093bb09845c9499984c2266207ec0fd0609275622084450bb926ae1238b54933307ec18249858b561aca492c549195d24360d18ae111e10446088899a920f23ac588890a914b1b7c14348a382e6311442a48a184a60b2c48386b302ba217a44ec173111b115c2618abc8e532f1c4bb8729131114b64f6852d138921ce142827f05ae0292223c1a316e90886110844690c71b24359483d96ee358415247f58882090a399c07300551cc670889f28e432fe44cd42c784a60b1c13f46eb93822a744bd433d8d620a9c5bb86eb00590ba617382e9066a0cec19e81eb1096220428746eb8d6206dc153463f92da0cd449e454980d600aa299c62b046218c20bcc17902c9146e028868081f703ec02543e384be37c21efc67b0e290cb64e986c312450bee25d806b15510be62cc81f30c610bb625d86b30186166401541138a2a044c28d421b96de2432089c139022507d61da84a0814703ac4318ca501cd01e629a83a280c70cd44b3401f803e018c17d847505da0db41b4807903ea14d405186a483eb007c03182fb08ea0bb41b6836900f2108c05181f50082335c2a441f594361a92051c47507be0cb2031c0a3003e01e4211821b05f216ac2d985fb0c1230ac234853300c607d217cc21b00f2108c00f8c3d074a0e8429a853307c61a941a3834905f20f9c205c003052322f442d8d48843701e421180a3003e0a442d585b30c1230ac23485350a661a94031c34700c6086c359429180f2108c051801f05c20dec1d283a108d2124429a85330c1a180414886a5068a20ac451429184aa0bac0bf8ae68147007c03c80a3003e0a4417d80790fea102a17dc36d06d211d43188e3513f20bec28e813f0e61102e03c801f0816157666b8a1a8817007c148847505da102c6ae44479c0227b2205c5a307bf0d1c2b08006865b18fc28e42ed827e0bb2189cbeb13410a4603c87f505210be62b08675088d0bae12a831283eb38d40fa862d0c62102c340429180f20a4400f421b85ee0bac10d42918746028e1ac8a1b0646198a00fc01f06a1006600c81dc803f0a4405185ab1c6a16cc03c842305f20af400f86090c0e30ac01d84690922123429a86b3065a0f7c1a78d6b0262038c64f4509929e366c4aa43df8dd60d3a196c34d065a157217cc5090e2218aa00fc07905220af43fa801e857b11d417c401f87be028c03c85df003e17f4305851f05791bae359889304b2012a1efc291014616ac71a807908de1acc17c83df091a14cc25c813b00ea0f9c01542f98016103417c43df803e319c1ef8e1685230a441a8c3510a6f0ffc4e2872d12c90ffe395872f12d90d464e589ef05e31d044b9429b93d61cac4e3429181460a441cb839106ce003400582f1027e01e4283854b0b6616ac211855f0e2215843598dcd151209942ee884d0a9204840918287113a0d62148c079053614d43528079053614d424684910a6e028c1cd82f10a0e16ac2af83590c121b9401d86b3052204fc09986eb069d0a6e17880790a0e028c2d985ab0846147c2ef801f18ce30ac1ef85fd0c160ffc2d1835105361cca1ffc51f0abe0af671082bd06b1) (ReplayFast.packedGroup 6 0x2a7c51c82d909e633c403c8ab5032235ca03dc96700f6259251cca9f043620946658c9b025628e43eb88cc9473209447788d1193623bc3a088da885b2bcc3c74079926201e44c8423b8e2610b438b8d550cee08ea4a5c94b0bde17ac481494b930617b44794939883616da48ec18319c923be04582af193121b62bf87789043100415988ca8e3f060c3a446a7914e14ce29988210c61184669487128a0f234419a88cc88ef093c1598ba288230afc353440185560abc468423b88de139c11d81370276141c28e43e7842a011a1eec25308ee11d46698c45145d0e9e16c86e6858f15ec1c38cf280f325244c789890af62dd200cca2b0de62d5c3798351003201e40bcc10f0cc61c5c3898b370e0611d4326805b0822231408a871e80f328ac00c860706a2184439486f30cc60c1c68586090c1e1c5c389865f0bbe147c50d8701042a2f7466f85bd118a31cc1d385790d5e10fc1448401195e0aa41688d5102f235cc09586d500f104ae1d2899e80f31ca403c812b129e0b1c4cf412b82560b1c1d2c74112c10b1e12486c508ae1f5c46988e10df63002095c94b11de251c09588ce80f31ca44ba88f513120e9446a83b300f105e648e88eb122a244448c886d0daa04ae1d9844d00f300cc4014019858e1bcc51583510e261c5c11b83330cbe1bfc2ef84fb00f2183430887290032086c639834f1ad604c409b8d9b0a3e14ec514830702562db40bc89db1322273449c89c1134625fc4b480d105562fdc1c3844d11be01fc5bc82d91a4e1f5401887c307b905e65b689310e5205e4412819183220e7e4b38741137d0646680874100f7257403d896082f327144d38983132a27441c382cd162a2de2095c729123a2484489891b122a244448c807b88ae0ecc2268a5480331bcc38980190e061c1c5bd8219178e196a00cca2b059e1bcc38b834d0e2608dc29c8a1b0032231403d843f0322147435686b102f20e9a00cca1b0a7608dc33a82bd08b628a41f38b770006330c10a801880f30b1c3798a2b06a21c4c38b82370c2604ac6c7821b126231cc1a7813719e2366c28f853b14520c1c03c8ccb09e60e7c3228741104a267c3eb88da873f259c4b0892b12be23c44b288d102e6115c1568a5a80f31bcc51583511b1e31cc38b8713046e0d3c09b8d9b057a01e4309812b05be0e7c29c8065058e24c4678821b0cbe177c37282a9104a31bc6b983e916da00c451c8741137e253c47d899f126a15ec51e885508ae29ea6cdc7130e06187c28c40fb81f61ab43184a3992ce24ac478857b034605cc0e58a39162133c6481895513b62744490896d19e22fe26c7c3510de628ac389861302560b1c38b8cf71a52231421f8ac70a3e14e403d81910a3a11546a88c91962e31bc6b98c911b0b366c4a74d73938235963a08968992309246ae8741061226fc47d86371921357612486fb12ce258447886d5117d35464818955124225b45cc82b90492326a69fc91b0c6e247a03dc07b1a4134a638b840b869a08dc33a8dcd1c06102a080c3a308ea0402693c6e501c213d2690c00b08ee104428e42c786a21bcc38b87130a62231421f8ac70a7234646248d21058e31ca690c6f314560d4429887130e2e231421f8ac71a32371c63982cb1a5d2b1e38b870317022b1a68cc5391436312410b87049a1f030c6574d0b8cc6043c6244d0190b222ec4bd803f133d33de2798bba99e730fc2404ac79c2a2b1a605c217181609fc03780a49803300454e461188de1842678ca6b10a9336e36a8d729963269c4ca89d11ae2260a652c2330389146e029851a9937269c4ca87d711c522462c7889098e71c5c38982df118916062d685a90b0131c62768a869007200c2e249f1815632ba323c2571a7d184638b842d0e2627c46aa8237047500fe22b86d5070e13141668611100a1924323803e96bb240c49e8b5d12da1e7422340a3813e0b5c27880a298cf0ae41248ad098c31f2c3be4a95870e0a0413f807f02ce2a52622c157005930d6165889304a622843598caf0b2e152201fc7d1007e2be2619c00b018d00fe01f848496eb257c4ba892f16ea23d2616c4690a6a2cda216c713085a1c5a087c6570a721c0a01fc10f007d10b63aa88c488031454216851c840309243628d5882f306b40bc820108011f2604687c8830319640c085bc9727276c71489e317262482611c95f121e2c4c4684411887e1042604c9db17f325b449e844712052fae4ec896b1276111c4804831831220ba1d3c47708ea20c41d34407934619844d342df80a60b7a080c0530016101c080851c97b319846744bc78e06116c30f8519022a1c1a5d1c33519052e864578014973325b41848920809f110c21f8379009d2e5e02980510cf903ee28e82f901f52e4e2bf8af28eab110c3aa49f78d5e16b413f483d8afe27da0ecc57b0ef104ae38b823708de27c409582410eaa358205fc83d017e094c0ec4b5d9c522d7449e4b7587662dbe22386251b012d9e2c58e350c5a20842de4af38df62bca5aec24f0fd101664608059116d2d661a5871493e3157c09d81370a3a04ac283404d868e27c40264b498abe1c4a3e4c08500290fee3e483fa822714d423487070e060c8462484250836044c64d47598af61d623f8c45b0a761fbe18a87068eb3284c00a859e8ab7204467445319b0a2eda093c75d0ebe1fc43ac855b006a))) (q (q (ReplayFast.packedGroup 6 0x19044818b670a3e1c1c1838bf70bca358c0b68b5c97ef190448188c31136167c3ac838718962d744c14b67960232c45aec3a711c515762ae870293eb0d1c1a48d488f9324f446187c916451fb612d82a11aae0a9a378c7c904d5101637886f713e90f760c4891d063b07940f08227038902966e080a5080a332c37985311a162d7a052c8190a12101441280a506a102fe47889411255029600c854b09f615842b186f30dfe0c7405280bf1995029648a8de3014a0d2c6ed40bf8a62342c0528a65017e25ec43a88591176017c01f89be814b342c29882530596371c69783dd1a321acc45087071612047c05240bf9a3a29945fb8875017e0d2c3f6431d89f6332c2988d0b13f21bfc5ae8859117624d418e89c496bb115c49884c316ce31cc6e38b5d0e822c5c495896711a21bec3608a1e96bb27443608b5c96cf21d43a08b6690eb27443608874863b093c4e1805f137e1bec01f86c1063a25ec639c2d50c1a1b8a5eec8dd15be24da5aec9e30df62d725b3c95d07ae259a56fcaff161611da50fc24f18c22bfa42dc2350e2910162028dc0885b259c56988dc880b1014216885b103122f65858b5090b70d442b185610de615e42bd857f10b62d9c45e485b8afe15ec2bc885b15be2f7450f8c29962e278a5eec57b17271d044e8485b9a92000c003800510b52d9e4df8a1f13852b7e4b58967143f193433b8e350e2910b621688199ae6276a3f6c003000e001440c83d70fd910b621686d513f3267c342c9610c1f1d044d3442d8a121014415854b04ce13ec12488250d8a1bcc1a885610ac610b4307812b06a21b1412484570d0a29146008729129627e46a4895d11e20ecc2628b41160e1f8432f85f10e2a2b7c1a5892a93f31d0445e897b11f60ecc5a08b2500be354c49a46858d8a1a143a08a1f137e33dc4fc468592ca1a146a44a1f8d8a1d044df893513f20e9c47d885514d6111a4fcc5e112f6340426283870d061f743fc8b4e8c1f269c4b689c51c52130c4fc8a451802252c5ee8b670c1e2eca4fcc875074e33dc678487593a2358c5c9442d8de61014412854b13f204ac202854b104a1bcc1a889f90ac61584362824908ae30a4331810f060e287c22b83510de61b14124874110ea236c45e8d5315a610b44e14c2988ae099c639896511a235245ed8c29125531ce22b82670e82236c45e8c731853354c5fb8c9093f3099c4b68b9913e62fdc4fc8c988d0b115c4b383d70bc225742798cf7074e1b9449588f11aba0aa40b981a312d619dc38a833317561e743d087f90ea217c432081c90d0a34425b3ce1916822c1c32f86fb0e2a278c3268b6697bb24f448189831c322c9240cc003000e001440c4b9393a2260c1c384c50e862f743ee4a1f92ca23446a48bdb12562fdc6a988f112d610b461449f98d8a092413388e31aa22b4c28f878f0e0619345c948758d8a092413389f3193e13d430386e305522a0463988db115221d428388cd143e1bec4fc864d0b162aba5edcaf517b631d264cc26713a2240c6a88baf197131ce1848af51c59300616c8b8c97ff19844c94bf7859e299427a86e494cb18345324bdd8ff22ebc2cf4bcd86120924569885511912f1e22e87589747002c0068264884310840324b378d8a34b2324cce9102a1d92297c6c5011a14bc24141758c9205d4509416d8d8a05b201fc6c1007d0ba637d82e8921b092448640bf9bb602fa083c009020d23be12388ee87bb11bc1ee45ab80122cda2c0c5ab0b0106f61a581bc825304fc09442cd8bca0b324a0c5ed128128e63088a389737097c6be47eb9bea1faa5a4c6711692164463d8a8f0e26159c438822f0c6638d420d8a891afe17721d3c60d09e60e9a0d3c6d5051a02e405b81a682db0aec0b64a1f8db2287a01fc5f3007d1eae37c87aa85d3093c17447598d861d625bac6d51801243636b890c96df15fc6ad45a58d8616925b6c6c517ed02fe16980be820f349408348ef8d8a23ba59bc25f1a1d2c9636b8b6e8b0316242c0450d857214321f2c25507c906f633d81bc825301440944b15808a3672564c6c315912c4612a8b9a95a71b145694aeb8d82336a566c6d516490b3636a82cc958f1b5c588498b8d82262a175c04505d5250636b89408823136c208417d801a05f20d0c57f03412a7636a8a9c94ab1b5c6c04a3d89b232d2419c00d106528263f58bcc898b1314504404d8cee0132253c6ad094d111e36b8446947308646e44a2788b237ba4f0c59515d5221e2c48d76906f109c6c147018b1e35ea353c4cb1b49135e23484d68303163c0c0466b8a6a289a313c2571ba512ce25988868c23086441b45c78c9a2ffa0d2c1a50b8d101600c8dc0835319bc0d48e2a857b162c32685b70d4e16e211dc58b0c9a10142dc419193c22b342f6890882f3106c32d410189ce12e433584b681f713ac373407993a224844718983044a240a00cc3510de6006437180790a620b2c639407980f2184437987170e2601e41a6824100321b8c6e282cf17661b8411d88c509ea10e41f5837b01f6198c08781790e02147c5578d510af204ac6c286e10982209458b8ccb1ae6115c37d82490d8a1b5467940fb8e2610fc563853b020101e637980190dc208ec26086e305521c4c38b82370666197c37f84fb126231cc1a781371b36147c29c853b14360af4514845b060e082c07d8627155e) (ReplayFast.packedGroup 6 0x1fc45ab86b286db164c1b64b5784c600b2467c1b31771141e28388ce8f4f21543d386ee967b1da46b38b3884cb01bc13248898cf61c4a40ec59305e50ed640e89ec85232d5c59e85630ac20ed45c88469076a312c5b085630ac222241484c4b84c2386a616c6030dc530661a583de982f097470d4c09836a37725fbc57d15912e9e15c88c893ff09744ff48898ac2158c003446189e2118208ec14b142104660308119023a1252298c00b001a099444443d38a6230ec1e94ba58126125a3c6c4ed14a50ed63c68b57076a1bca5d0c4f119111e363c68561167b30b4379478d8f1a19f438985630e23001c002c003000a0a421bbc34f0e2204dc28e8439001600341bb8b3c8f1b1e3438a834716ad1e363c684f10de62e16631866a8f1b08dc118878d0de611a429a81130e0e318c66884988f1b1e345ab4b6789da18343704b5796ae1bca5aec5611445051626785ed028922c612c86b28ce719cc458476785e628f20cac74917a606340228194854b06d416787671709007e00a82a5003d049e6eb885e81fb0d440938351002a2d742af856101fa18045b3800d000a0bcc33d8b4481fb0d445ae8561002a03f45b3cb6717232d840014b7785ae215a07ec59504c20014350867b01f92d9e1a88b5d0ac200545b38b61868e0f7a5aec351002a1c745ae8a230009046e08d806096bb2d8400a83510e3a2d745b3c00705212d8600a83510e3a288c001471d868e1c725aec01514460d425a7c41f00c90db633c83c90ba9036e2c486ad078a139c1b684bb0dce036c01c4b3795ea236a591c0510096098c1264b09888211142ea42a5884a0a92126c24d06092bae11582270bad2ace49089951c52274447189030822260a0f8c1f1060500be51e8a890482175a016c02d005e176243ac007000a21d2553c5d90baa08d433f48338c0606cc2ec4575877e20ca0dcc0791389057e2ba89ca81fb175c0dc815f01fa369a112c22512c929f61678ba48f6b0e1c3da4a3d8bb230ec2ea49398c060bcc2048a3c8a33175c22185d8882f14645b08417127128f6179802d0bb106c616781b0943315fc30e4a0188ae32a23c6c2630f19276610b819292eb00345e948c18c261b82454c78f16452276022841b1415225e1238b36912b16ec10b85b688c30b645d340198c1a03ea00ac01506a2157c00c86f30abe1c4c1da8717024e0d144628241087e118243ac02f005612fa3fdc2af16250ce606082d106722f423f9c94f12ca24d422388fa8fe3163c69e42259256257446888f112ce243c12382248f9b03146b047c19552031c5c8446188de118428e476f84c2306220ec41d12ea1364469441d89aa137446a40fb85b203ea1f7c3ef07da107403247599812255236dc967126e111c47e45e585ae03ea2bbc94f131a259446d891906122b4a1eec60905aa0f722aec9bf138a25ec56b89c28a632ddc6ee4517859e31e2285c94b13b623fc2fc897e88fb0484054445d859e2e3221cc51d1ade145a1b6c3ed06da353a217c74113c506c612d83410361105615582b111d50fee69f892087c324dc49d863712790f4e11581e2876f030455943b58fe2157219cca890545029661f88b480b3248449e8bdb11c5005602c83390db6029400a86f304aa0c8438287071702286c68c820d0a1621ca1c0c457154d0ce600a85310de509a63948d431711093662e81fe84970b6c37141a184b60a7a0bac6a9067105b636a83b507c1005600a80598db6029402c86f2828b0ecc44b41278ac60d2438b40d192be1d044ca40598cc6043c6d7401586a2005401fc96700472e4c4df401599961bcc36d80a50aba1fc45af863509f6209400a896912c225944b6896b0daa17843308aeb12ba008c47886ef0fee28fc68880bf032e096c1a28cf7199a2c2460b402392d225b44b5866115d6257426184570bc21b543068a65074e1b8c49588d10552091c05a808b17b6285c2a5837b0e261c5c5cb82410666231414684390f460fac3ba803101a500564128b5f0e1a1bfc54f80151382267c0a68859111e22ec4e2805f13861b542f08457007e340401188fb047e1bbc45f87f70ff2092c1268a3f0806206c500883d0d1a0edc1da841507f5008e4cf84570bc21b5445d8859038e183453283a70dc624d446d8b890552091c05a87790fd231546ac87f70f1e1dbc3ee8389076e05d418b812717c500563078825153e00543f9874116be276c4f180230a3e1c1c18380d100b2240c15c81730c8220fc40082470f3224f41348cf70116238a068c8751306152c5788aea80b329941d3893d11c627cc068854b1975008e26184571ae2008c48186410fee1ffc4008a3f0fb61d4c3cc852f08ba179c48186d51186226c43384c308ae2a7c44e8389070210bc0d08d9713f61f340a2855307a615da011ccb116ce29941d387d9127a238c3bb80b5147900562618b5f0ff61f4c3b987930f821f7c4038a7d0bca005444a88c113b21bbc56b88ff12fe05b41d388de802b130c22b852f14fa1b543208b4f0bc2008c1c385a1002a147c23e8707060e016445b898111e61d640b68a19049a234c0cb826d05b20aac69a892c80b30e1c320805911561d640b6824d119209b467b8d6c80b3183453286e3055209b4126824717410056580845d002a016445583a71151179626184570fa614bc53e87930ee61fec4ed889b1186)) (q (ReplayFast.packedGroup 6 0x136429086c108b22aec1c3844d09021f543e18b7f0e562422098c3870bee136422688e715ad046e16b825316522f44098811a854b180c1298de11bd20a92380c58914ee1bd637a85d8805b178c1e581b50bfe162428c8bb9173600b412e86e90e021f32446c423050a0cbc248854290fb250c4d6899b11d225cc4ad84c915bd21ce1fb866d0c35082e30881230b2e16f42118369008e082c318487188d60e5c24c86110b7921a600189b6845f119c43e88910d662854554839703fa08ba29dc53b0289204e02085468feb15a446e430d83d20b92185c30d06151f264b2893511b611dc4a7412790be01ac0934755931a280c29384808e431c8400183778eaa0ddc4c4477b870e285a3aac37716351c9e6a280d68c93119c25d84b7027a19220f8c26103e11c96361826c8cc7138c2338662879f138c2338b6714e61b945d086090c060b54167859f079e198e6238768879f138c233864900a604f41e78b388c93081c0638495001614f41d0459f88ce125c00d806b001615b63b487f5097515a605a86d9099e32ca2b1c4f108da2e922afc0c101d114ee3de87db0d4d14e60ab8b5a875b0eb41d8850e8a5b263c4d88521137d149e20e897b09b6236a0b5c3b502d62a921bac07f10bd05ae293816b13c6094c168854d093a13ec2ce84f309e2260c4ca85210e86276c2c886b3166a217c048809b08f2116c1ba862b0ce20d42293c16b13c6094c2a683a713062a9427889950a421d0c4ed859108a7180c152416b893a05ac3e8851d154905ae37c857d04a60b4422f854d093a219c44d88c30fba1bcc5dd8cf7155a2ef4260851d1306177c4ca87cf0faa1a9c3608521070e114c54a87b7146e276c44683210a0614142cf860312aa0fe4321890302d62ea228ec4fb098213cc2788983132a0e1c36085211be50eee09e847487330efc1c883ea871b011c02d839886331abc3588378800f0e3400383bb063111d62b480030ad9115e3828451884e150a1bbc45908ae267218cc45107d503ae05082d709e23684075429188b226f2117c6b11805058e15d83190a4e1f5a015c4b7097615942b380750056358433b816283fb162c5ef85bd0316060c0fe8419008d05e66f684be826f000c14d80030e4a277a087c18b0b7101662ff8b2e800b0d1438b40038522000c515801518f619c42c88713045e21c2001c291000a11bc2af87130e2e08dc09b80030cc61d52002c6f30522001402c8a2b002a2d7460c871080b3158c5b84005852228ac00a8b5d19ca209400287170e26197c33d834f10d2043c0bc851f143614ec29c87271a4214b402c8d19064e1c1443986350d62091428e83f306ee2c5c3a08961128a259c22b86fb0d8215f432443779c5225544f189d10df61b042be877b1026186a02cc291002a2094393852d0cf60d3c0258c6716ba332c54f837708aa11d402c452d83661d0466f41b3975a269a02cc21b00b225844b5894512ce25b465d86fb0afa24e41d380a511a1016610d8741134e25544f1889b127a27445cc86fb055615f45b686ab19e61e643e44005852228ac00a8c6716ba33942a58563000a0d3c65c8059036614b466fc9610db224aa633c4c10f721ca2296c825036625844b589451256259c4b686c112ce15f412786fb08ae1de450f87f711a22ddc64a41b3904a06cc3a089a71c5225544f1893d13a22b7c37d857d11c62ddc29641b3933e253c49a89c3137e115c37d824f0db21b042be8cdb0ef22ddc3fb855c80b320941958ccb0a3e1c9c02c8b170e8225844958bdb08ae234465d8be703650166195851f0e4e269c714895513c6274402c86fb0afa2f9c296cc670a591c9e4cf894f19be115c5f38cda800b158c5ae83df0e4e0012672c2910cc703f45154417865e21ca087c5fb0b12198c08784170c222aba66fc935049e1ca44cf8935138626fc50184570db21bec2be86c119e505e6381870702f2385266dc99f126a270c4b288db137e1b6412786fb08ee1b042be8c648fe71f2c25247838f520d5a1b7c7f3138104de237813b026e0dbc3c1487584ae2e3a001c00310e91bc63e88a850de21202418c0911061262e2ca885e88a7262c3fe8452977306d45dc406380c624da669cc9512d533462ca81af0a31280e4c68a03137d33364a78935066a259264ac95d15ae259a2a9c55319290c2e185875e8ce71bec2be8b068ac316443018672845f0a4400a85910cee158c2b0855f046608bc017803d0c6618046ba4af3928a2bcc4874b839706259a633c1b315692eb636c893c8a5b1b044e289a70986260c0d983871206319c65a893d049e1b646798c550a3e2eb42964c6792da2e64633892099831bbc4b34cbb8436251448788f112ce24ac37d86d9117d32e614880150ac615842fd8589005e0f7a65ac2cb04a637420d9c603036532c65b0894e86571c1c1958702915b27044c6897b098a267a2aec55d13190dbe1b7851c836f0d2c0db825d054d009e4568027115530f6544802f187a177221dc60b1b7110e62fe858911290dbe21d836f087107b61a381ec9937051c1598cc0993316243594c91877e0de263cc5790d65318e4cf82cd137d317601d80e09723016c0238709042a16e2195cb81065505e610c817885230a44515404b8b26165402541b38cf606cc2eb881d903a176a5b0c93516e62592438c5610ac621c25abc589072e) (ReplayFast.packedGroup 6 0x2f1e2f3876117f631da5d8c4d319311e6e15682470c821e6c5194b938c4a2b1a554c24f18ca2eaa52dc6ad0c5a10fc318482d8d5a11c4237841b8c5a18cc20d840e89a711cc2388cbe89431284252854d09a508fe1a08ca6839308fc2fa81c881cf13c416b809f01cd0b1e360824f058d15066058a5a8993098c684436d971600da0ebc98315fa27420d8c961121e24ac63a88d080bb075c02e81b1059e1f6a0d8c05d06da075c1a887db036200143658d3480bb03f42a0836d104a132415881d70082147c4d78919126a1164167845d0cd21b943ea8a370aba0174240c34506a10db60eb88250902147c1b68935133e2994167845d12f630b44df874313810db60eb882d06da180c61686e105b213d2416ca650fb724f41ebc74112550db640c872901fa0ddc0eb88250902150428f8aed0d0a1d0c1b6898f08ba24f21b6cad507ae1f844c787410be2182455489e683af209424080fd0a82010428f81d706da0e9c645872906ee332c1d38c8b105a0b643ed8aed93061d044ae45618d8a1f441ef856115d91f6e3628b8d131e0e1c6f987cf0fb61a1456a8b319aca276a4c7cb9312cd20b61448931135e24644e089c5133e25ec362824707661d0c2f58b6f137e20b44e1436d83ae209407e85410082147c1b682b10992263c4d78c59123227044bd84590d8a091c36b82c70cd226fc3e786090ef22aa42bf89c2931f2aac6658289048e263c22c8b019b22258a4c7c6c5116a1f643a98799131e0c1c38286351602260c4ed8b75107629344e84b019ae61d044ae8ba5107629344b34aab8ff6236a416c60914110db6412848101fa1504020851f06ee20b41b687fa8ac318d459886f083eb1e743ee81f5034d0f7e3fc87d1178d0db63428bdb1995075e14480fd0c0630b437082d9178613d41a8856106da1c5438b83df0cf211d409c81d7086f09841f5cb351c35075e2a08b23049a164c1df86b10bb22ec40eb85431b5e01941cc83c397021c121b6c349068e1c4433c8cd10786288c220843706da324c0eb83a307d515863018671168615842c88c7b027e2aaa416c919133e236c580882d19512f0e1a88bb9951e2a845b8c349068e1c42550ca8f0e2e0f7c2b387108ecb1d044c6405d84b601741508545095a32fc2cb8b4c890320942a580fd0a82010428f83510e26001438b823706660d2438886790cea2a841bb8931090226bc62c8919126a27044e289c3133e1b14123857f0d561d943d285f116a2321446d83a712f512061bb82c50d8a2ee45b8848111b2153446b448186ee0e9c6008729071612041c389790a9a25da5b8c6c506ee1f3c3a98a3f16ea2dc41d3874113cd2ee636288b5174a1d4c5d6c74116e92a8615884c919162a8456dc4591b292a86550875319961b145ba8b71175a26bc62c89351382270c12386d715b52dc646c88cd11be2dc44704bad8e822e96362896912c624ac4b586d7172b15fc12386f901492dd64db893d13b6278c5b8c2470dae3282550cccb0cd222d43fdc8d10f131d0447146698d8a120c240808b1406300446d44c9856213046448526856318345374097812e32fa0e1c2470ff501ae3b48e27092e01ac00d4175899231045f1404d8bf2071c3c485fb009a1b7c27584e311b600cc4b282c315422c0c0b38d2f1a99013602689cb0cd217ec4e085f9038e201c3cf8965150e24d46a682b102ea2b1a026c5fb0bf2259411f804d150e24d2026c9651382071c403879f0f120a2436b81a305620dbc41481c904aa162c54d816708e211cc0268cbf03860592596c1fb16590f4e6ee805107a528d6236846b197e1ab421dc39b0875242625d8909096d275638881bf13a9217610b818e836b1ac451a403d8b2219c40da803c8c3f164420d8d7f0c3d005e00b885c96db17540ea85dc954f37b42ea804f154d2d966f685dd151204fc5b2461f8c3e17525aec6c1058d2cbe1648bd09653055c0df46f78dee1bf41f1c9730006258a0dacbfd0c6500b65dc802d036a178c120813b05460f2c1f1465180061944316862b1b1a01146bf46518006193c3288d7f1b1a18ca3a7c4bd09720ea422a874e9637159c2b2871096231b5465e4aaf88be2dd2554c58b0c9a1c0c2db8a9f88462aba507c98311c60e9c481498f95a6225c495442d869a1c42212c267153e0c241358425179a283a212c42d131d105e5ff8994841b26844b38bdd12a1082616f8d4b0e29048651880470e12026e212849280af2c5451840418082015c036c00306a1010619087050e0e109c1f28255001201045148047162201b458a404180820484663405786421c14383842707ca095402b820d1462011c20b812102b2331a048c25506420b5c66c827f050203f404d8091155208240238705084e1c1a554c255064236d467543e584aa0c843828707149a016c32c8117065e060c1f24a9596b60dc42ec4a5b864e1c1251ec97d0c6e26024efc6f91871275e326858b183d17fe2ff85890bb11a2602d86590c9a0c945ca455988b61c2219bc52108b2296a0a0c787100a07243448d10825b1bf40788141066e15640598783025926b61248bc2933b05cc58e49879616346a4adc45f117d24e624b842316d50c7e129831e921312d409e8a3c8f9b1d044b3445197021142395ca6d0f9a1cac4eb47cd963224243e6872b11d124265f6872b130d239e0dd81268f9b))))) (q (q (q (ReplayFast.packedGroup 6 0x8de37a85d4804b009451541118796379a012c025104a1b04088420b88ae1c1a0c8c329078504464b38111137d05e66aa8d5316d21c42088c741046d009641286c5004a332a02cc6530415009601286f28087162416a818900b207941098178804b00940888b190085044668e80250bca04443714179831229e2088c2d5055200940218041046e1a54349868f1a1607f437084c109ce04442c4850b021e0d4404a854b162e35cc3a08aed0cc22344495884b110222cc4a288f112c602fc22680330346201440688030fce20443d283b10a460f2431d8bab0ebe37ea088c02500861b84273804d09a6044413986b28223009402186e109ce013426081fd1a160b5402082370d2a1a4c34785b90e9216ec31a865706f60d9c62487010a16043c383851f0a6e064404a854b162e35cc3a08aed0cc223444258881116625144788963089a209c3de8b7e812b07f402081790e250136006858f0e3d010e021858f04ae060c197832900b621342de40438bf6005430486070bbe010411b88250d1e010c15482cb03fa149c1a88b171ae61984087874115da2344495894511e2258c05f804d089a0cec402880b066620443e28d990c762dfc23f8094821f0dbc3128828809b08dc41286c10d2e1a3c4b58ad911e2293405f4043804a134c2fd80150c12181c2ef8041046e209434b86950a4e010c2c5858d0b5216b42c089f71b6215241838c4900fe104c381851f0a6e06441048373097e152c2b38711043a2c5c6b9809510b222ec4478ccd129e25ec47d89af009a1eaa04ac6610d2e1a54349868f0e822bb4468892b10962204459894511e2258c05f844d00660adc0d18805100632743f38811076202c429183c91439010e01284d30d66096465f8259012a010c13c8ddf0e0d010e14380430652016c38140958b6209dc3824043850e312430883950b79009629b8025133e0e9411b4025822217ec68e81110bf6010434a8d0b155a00942ab887c804b16242fd810f149e2ab427a838d0652010c37182a914da319c0fe8d0b008208dc5e587070c6a147c26287010752025428a80250cbe175c38a823316510096347869509421f9454087a50fba20443f3835f06661c5c2a5854f004a141a2a7c6950d261a4443d88af125224cc5da893a804b1a5c34a86930d1e1a4405a828f004a1d04459894512d62ed44b145158d2a1a3c46d87c9126a1e8c05a87f286bf1a5c34a868f09421f943d2874106bd131659a889086bf2344641892a8223010408881fd06a209a65fe820904772314389813f08e9044622e826904a60b2c00a8041046e07f468e85df0c0e16040888bfd14ce0cbc1998b35060e0ca4657805b01561c0c28f823b0d2e1a54347884f116e22144a3897b12f226042a68cb30fbe1eaa11dc6950d1e35cc1d984a50fc217c46428b168223155c0884237938a209435f89ed0d82274436289210d7227ac1af823b136e153411b8b19134d08ee2a580410006005470e85890bf62e3c2378875021e08ec12c8a0514362a9c4538514846f152c020854f0a9a27bc4d3871303fa2f8c0bcc717046e00e426282cb041235ac33e85890bf60fbc44888b102f1131611b86470dc6134c2fd8b9717aa0d3a1afc4c5104a1b044e886c512421ae44f586bf13da238c33685fb002a26dc290879f0c8e181c4c18609120600cc4ed85df008225544b682c30dca07f427a89e309a60d7c5eac58114cd0d7e4b689031136230c43386970d2a1a3c49e863f06be2fe23cfc6071306182448180330bf6276c2ef804112aa226c46188670d2e1a5434782a9059607f44b6893d0c7e2fe44f1835f83460d7a336c825098a238c35f89ed0d8a248435c89eb0082255444d88c310ce1b044e886970d2a1a3c3368983057a278c5ea89db002a26dc29086e305520b2c16a896d127a18fc481850b17f2068c019835f8f421e7c3a887ab06be07325eac8250d7227ac37188250d8227442c486b913d61314336803711c6136435f89ed0d8a248402089550d2a0b2c16a896d127a2b7c4d3835107de22444588ded0e0119b641286b913d61b1449086bf13da131447184d90082255434a86e11a3a139c49e896d15be269a262c8250d8a248435c89eb05ae1afc4f6804112aa230c43386c113a21a54349868f0d22342c0fe8b19185e26dc4f18729134e260c2908b8d155a240c2ef85fb13b638642628cf50fba1f8433687e70be2310c28185c901e203cc1fc8bd4910702d4441856897971c0c5e58704981f163c0c64c0b8c4a38aa526c6251465181607982e688f3095c12c8cbe87cb07ac1d643c98d261a4431e81e70c390cbe382870700b616c4197403180620fa204ac0030b1216e455c865700b60d9c62487491bce02541e28478812b096404a828483fb0f943268bb7149a213409181fc821f196408741958b122f4c37182db17ce1c040ca83c90c092ffe59a87f087df162426984710e3e139c60883c50cf20fba5fec7170e2a2e5c5fdc44508e92f8e3048a68908f153456f420b8b16193452687030246011c10a820b185514ce2c586310a66211c6d7805d181d2f7e2c885fb057a171c32680411b5e16dc38488a700ba30725eec60301f5194e3298703101e108c4eb438d8c0e0e323d6c7e30f59098e1318cbe97b7110409e871097a300342ca8b5a979b2d5c5e949758a3217645ad860512e9) (q (ReplayFast.packedGroup 6 0xa464db86f913c508e603c81db029e327c46284a90e2508964a6894f12a2251c290883a83c72594227892a83b72e1c38b81e309a61ac435684a90ace1c4438a86e10dca2d4c0ed82da840b24d447d89c3135627120f1c47308e21c5c2b3856509660cf203cc0791541071670183cd13c101e62698a8f1c06071416d86e50dc617ec5a48bb900f20e344df89c30c6e271203cc1c508ce0b6c37185fb0436209403c87410449073619584510a6d071626986031a7210220e1c6d7004a142c0e181c50afe240447089b5123e0afc5138b331465071636b87e90ef220143e78ac7120e232451388f8838700944ca88f5132626445aa892e829f03ec3f5814383fa016207dc3cf0c1203ec0a181c50b1a070c01b814f039a19342e385b7072a0da429941c388e200340058b8b09ce0ef416784b7097604f43e0414f879e20941e78143002a2b6c0a741778e8226ba0a7c60901f60f3c0a18015038a163401b81cd029e05dc6658aab144e258c5138d9082ef053c1e7860901f6050c00a81c50b1a00dc0e68819185215fc2938471004a271446d8965135e017c4bd891901160aec62c85eb090a0dec2dd85b702ce18d40e187950be2205430d83f306f20ea459386d708ba24d20a7c3cf0c1203ec0a18015038a163401b81cd103230a42bf8471038e16743e787d908061e640f189c511b6259442c88bb135e017c48c82bb18b2070c0b385b90c6a016c50c861b040a053c0bb877f02120fd43b041c39232070c5898935169a22e20f1c3cf02860054580860901f61fec0a181c50b1a182407d8037039a14846658753079e0054012845d175a2e920e6c60907ba0b5418f41c58286078c0e681c5166107463a089da839b073430483cf0b16171c0e88c451716132415e41c5838a0ffc0f141c5828611741b681e3039a0f3c00a860901f60ac411c86e303a21d242c781c5194a216a11cc0250e46250c4cd89bd11d20a444f489270a422e520f1c45d0c120f3c0a189c1039a065c07d836d126a1b5c0be89351232091c200857714d632c20e6c3cf0286005430480fb004a07340f1836d0472086c4e0894f0aee26344d789350dae1e3c22c86fd0ef20ac42bf82bd1385078e07d82cf171600dc0f18ddd0452304c5cd8cbe84731f6c30480fb02860db420081cd0472086c1e78015004a0ac415e83730852059c3a48579089e332c01287891b220dcc22c8521144e02943a986d71ae62dd2227c8d1121e258c4b48a2708b21b5c61f4401904210044874429843610a4468890f066e258a214c21b0e820f4e4db88e3066e24821b6c60901f60f7416a836c84730f3c41241cd879e05f602e8dac82870f3c2c481cd0992050c65f817d035e29220a1c1cd177201041e7860900ba162407d800d08e20f2c2898279169a176441981430b122f7c3268395158622742144143828619fc0298838839b162430480fb079e08e42ec8a770bc610242698279006e010c5b181cc847308e430483cd0b122cec07d83c5006e0f4c16783cf07961d240c482bd04362094227852711b625944a78577199a24644e1808b0f1e1e5c18486fb0eae1d4c17282e703ce07ac1a8897b111e22ec42c8025000626bc22c8669090a14941be8ba8889f0f3c30480fb078a16241e5874902ce062411c83cd167600dc1e982a9059e209410d835119961b84001844f0ace02543a089b7066e238a11cc3c5079e162430483cb039b1d240e88c2c82871b2c54140958b3a259427588d109c6257c273896d00061c4c4b18717012a243c51387d50fb228dc3cc814312d22b642d88bb91a8e1b8c4a2813b069a0aa412482db184605f40b384d30e920f2c25f414389c6025438b87130b921efc3c3877112ca13ac46884e712ba257c01284c112da17040a188c513ea016430482bc828717ac2e0800312c6243c51387d90f321f3c045852108b211344598881109610ac6aa896b174a15fc22e800515e623c44a2803316fe0afc55b8be907b60e0c56e81430eba170c0248239039917264b6896509d62344273895d0982257c01288b31102212c3e887e71022172400a896912c611645138521121e120c57e80410112259c4a286f706a202540fe854b0ace15944b585030a0a2b2c388866101e2286410e863d0b5902562758be3012917263e887f912ca139c4ae896d09d623444af80250b8216c42e4806d12c6289c290890f15fa259c56c804d09a61acc2ebc25304b237b411b45c989ce1f444b284eb006e23444ae85c900da258a2e4c60312be00945138521121e2bf402189668b6316242c88cd28b5b0fdc6d545a992e61b444b045838b2231ec3388b43027e11d41048b0d088227822b0c3b318d62b522a7c4e3094114de3828b7b179514be19a8aa88a2b2ea41ab450791aa116446c44a1896e12ec324813d040e125a23fc52f0c9502161c4817302de0c5c1378561010a1e1c5e34457922e1164489441191a2243c208895e80fb01f465f404b982a012a162c91512320b144878adf11950f0e27f835687631c5409f87128723270c4d7897b108626321c6c4e71386246447d897b137e25945fb894e86e736fc4a986fd13690a46148899a86bf317427a433b953e1c0a197c025129226244978e25143d09e62738601078a2814222890884ef240c139c8fb0e8223c2027ccbf0e221cf41c8804e82a3160c3f481510b91) (ReplayFast.packedGroup 6 0x192c3ad8a13004220d20b7c6c3057205bc3c88170810b27b44b6801b09e60f5404889db019e230c44d8867093a0f141e98921067600944ca8e29002a26dc1d38a0f19ee35b449e824703461b8452285df13a233c41b682e10c3227140868521071202143ca8797146e1d443a9864102e211fa1e2c3c512420f4e2798aa4878b0cec4ca84c313890cee5de8a4513a21b0c133801b09e60f5404889db019e24f41d38a0f170a33c42f389b708be0db412fc16b06460c54518870282d71c1c29f8a28817b01b44db409186a20e3400180bd0122361c11c8c7b068a09e2048c0bd105627b41c68be70076097412f89d112da240c4d38003136e117c461889b10ce0cec31a87030e0a147c183816b036624f413c89e30afa0e544908aa5012227144aa854d0a3a18fc12787d30f550e5612381730ef222a20b5c82b13da1c1405e825d13a2000c4db89a705a22ef45d989c5179605ac5bd8d35068a174438a433b97ce0e3405e825d156a27444c18903000626dc4d3833b177a2eec4e289950a3a05ac1c387d5190e248219dc0bd071a2f9c01d825d04be2ad44e889831206269c00189b708be06cc49e827913c615f419c89210146271422889948673091c0b98bf484f316443388c7b1686160c1d8834713aa11d421e871884bf274401286c3177a028c490425d8bf62ecc5278c010bf6162452284f1155a06560ca8bc912e9058e27886e4817b090430189030bf627442758163044a177c05e8351000626dc4c1806b127a230c44d886717722a945a486b31542255410d8d870dca24844f18ba306662e64154896d02e615f442a85a515a22b243c7837b070a0dfc4ca86430eae158c560835702962ea2120c4eb0dc102f63008bf104f202f46ec4225872a173405e84ba82c713ac5ee8aa305ae293c490890308ce265423789b708aa17044e8817302c62fb44c18225156a0e1c29084d516922af42be89e282c725b42e089ef17da1cbc112406b85a2030403586b11562134a035c2d109d62f5c2f483cd00d604fc0b186af067101ae2a2806a82c713ac2f483cd17ae04fc19c824104ba097c5b2406b9bda12d4374402f827e00ba00dc6c713d6006c4f786cf0da21b4c4ed89a7127a180427383c508a6138423380c3072a09e200dc6c713d6058c4ed86d50dae269c49e84e7003612dc54389208037058c4ed86d5134e119c36389eb0dae24f427385171206000c34789c514e62ef45238a8700d62744490896d0aca159c0b987110696354c39c89ed00e62d644aa8c3b10aa2e6c3ca801b146e0dec60641638d8e27ac5f681630d8e27ac53281b282c71b1c4f5816309da14320b1c9030d8e27ac3008003136e1a7c4ca84c9134e06cc4b6850d09e6238c4e282c30a42347449083d31aa2058c0b989ed06762742286c6c70f7227aa264c6c717da27aa229c6c713d61b4c2298517127912de4ca8003136e1b1c4f584e70d3e2fb44ed86d70dc21b94158893d0c0e0aa44818bf313a2238c0b983371389114e36389eb0d9e1b4436989db134e24f430080db878a036c57484d304f1114629083870bee2b3a227c09f190108ae3578b4b072905260a480550456207457541938c060b3c0c944018802233448582bb125510a627882d9194509e613c8a8c841f180c1678b8b182e00dc0c9cc4d158a083c0c94415859e328a204c0030d490ef619386df0a810ede12b85d6872b164c2ca8cbe847301b411c438d85b230b21bcc717144622241a4871086772ee402085fb06e616245ff819517a6096c60c83450d120cea1b9cdad1462196466b407384b60d140028715088a2e5c33e8d8b0462316c182832500e6040a1b6c6d712da24844db890313c6105412389df034614342bf879d100a27bc5908a3286d3243c1238368857f01e426986b105a20afc1db803a86d323c45aa896a867b1b8402c8612844b01e42758c8904490afe275846708e60b442af4225844a270214bc7371389089603c88fb044a0b4448c84eb149e25944e2897b0bf224d42338a03137e05cc14b85a50afa270c3968b4913950a5e4e289650612253c5dc872d13950896551807980f20d420f1c3051b3e0bf20edc6b10d5a114a0e1c09511a22e9c4654095812a0afc15d88f0812b243c16188ea80f31154269846f08ce01e40ed83330de620640e18e03068a05e42b285370e2618d432f844303c60a5c04a8373004a20946658527057a26bc4e1894f117208942bf85770f2a1e3c40a87570c360c7e27e8356857b1d0415e824912a90a5e14b84bc857b1d044db88e312aa2e64148ca2714b22b4a112c96511b6253c45c83090116313c56941e388a20caa0e1c46700f211bc379881908aa134c0ed88251996070c07d822503c61a8402e8d550e0618d41488935048e0af2148cb5f15da0a443a088d112c614845d24291936e24f44e886d7048e358c62b41e3904a2064012821b0a6e18d415e8aed03c61d044db893d13a21b5c6b1829083c7259c2bd81e2857b26bc4bd8935138a26fc2f586d7052315ec62b42258de6070c07d8467104a149c03c846f1032115426981db047235543508d870a6e18d411286f70dfa05da11ccc2906e60a4437c8d890299070e3798ccb08ce01e4237881908aa076c19982db0dca1b8c25486130e26053c11c80950cbe0b7c0e1814d0e820a420e1c025040a1d0449e82470385))) (q (q (ReplayFast.packedGroup 6 0x16f2236ca31031614fc02d84910b7a060419c43478e261c541a38b1a889718940b84431936e03a45138920820334546988100840f081c61983a1092d0ebe2258665075e0fdc2aa843088a7117c1f3445188be0cbc01283e6884715ec554441f92da240c00d89ad13b51046208895c880b0b7c1a78a890cf61772038c6b310be06d40388dd519cd0fae12b83ea87cf1b6451d43e5834614ba1e9c4fd05cd0f462118cee878f138c16882cb0b3d0f1636b824714f6225a1cac9e101860a742c985dc85331abc14c41359512176a005c3cb0d91002600581350011002e399813500150a961688856841f0a94107402d859e00b21c4cb490b0505ae183816a870710a45bb8084853f0b2c129829f148604ec6bc437d8596094c0dd837c8703094c60b86b30b2602621bec29f148604ec030436d82ae06321b2c4790d650d3623d8025090a3514069433d82e21aa456340a389d6028a19dc0c30cc501961cd842100ca30dc2df8045181d0ce62c68098865f05ac6dd8bb6862f13c4373408f92b2023c00184de861b11e414242fb8916060c06042f9849e1d2c3a3876b1bf60c32176c4e308e90aee06086b2856f1c9c24141f58dae07d2150c6c10de10a46498832e814701ac051427f80063622136c6c30729098e361833880e7000c03942018df60802015c003005505062f08140814b1b1405242598db2287a11fc6d50ac107de012875483e71b2417641e38d8211420dbc8b90aed00f6338803c835b1b5c3cd41a98afe21ca0b8c6d7146505be3608afc82a3133c64d412f8db2154a08dcc67098d040e0638b228203134c17d40ff89a6040207cc25b047d03d62358c0281cb281c36440c188d6030204cc099197d032607a8cbe818f03e465f40c3818632fa049c093197d031607f8cbe80df01bc65f407580ea32fa038c071197d03062368cbe80ef01dc65f406780ce32fa005c00b020500260048102814f0024063406180120322027c25300c2013c2b3856515120a842a281f714cd013e129804f014e0a840628c3b0e35029e1a68a88809f029c323825300c2014c02a80c10782129c6f2804f145e06240e040c180aa029c323825300c2030467e829d03122e7c0e040c1814e014c323825300c212e45be8caf171a13e2053c25300c22cbc0608d33069a0d2c1e38a890d9612e40538b7d09d603940e08831197d039630a891c80c31ab4358846708e6134c238812f05460a840db81ad188a380c3658061036a029c01d811b02dd029e1e084e90979018626986b1025e0a8c1508171069a11cc1a281ad08ce054405380610352038407284e9007506a6001873b1372265c491896f12ae271c472830904920a420b8c6b1025e11cc1518471188a06a413f817083531ac409782a308e611c4622811f050605c60a88a2a82df18543a4415187a20afa097c73b095a134c23380c10c8e04bc062802508e211cc35888e5132e248c0b7895702a225ba0b7c00305120d1443781e282a30aec045800313720c24124826d0f2e1d4c51389c6825f214415f410d80d22a6a085c4870dc103a600788e281cf258c22c895e81b31074293898c819b191446888f1056e24aa05ec94f126a259446d8adf133d024632686f2811f1014445895880d309841314059893a15344348e1c807b1644424803c804314fc02d401988d62d8a007c00f132a00644c180cd138a13ac4d38025012200544db852113b60ecc2608b110fba1f445bc838306fa0dec2a6874313a21f943d287e10be21f9c54286d50702116406788c31136219c4b683ff13de30044a589030de60164621850302a2042c03483f30e8a00843b6808f04ce02f415c89d7127a2fa4039895480b308e40148058819b0ed40078995012200544db8459004a00644ed86e11776322455285df127a0cf41b640bd92da240c4ed81a319aa2c7c2e540a381820b4401d85ab023603a2007c0bd001e023627886e0801f177c27d896d001e2ef449e808d1242091c04889db0dae13c400c89831186226c4338ba11206184c2d786f301460dcc3f587050f3a1e844aa8d8713c60c1c3d485f10c7e15fc1ab82e514aa06a407880f307c9003e27886e5105627b45d08903177a24f42788019130602444ed80a30f3a1e8454285f1001e1a4c52a83a91c32269c2338da301b212ea051c93d13b61b5c3ac83731181003e41589ed011a24845de893d1742240c156824709e2003c24b807f04da09bc5cc817312aa0dcc4e8400f89e220ac4f6866b011a24845de893d1742240c15680190122276c4a58563048e1154235836d001e028c24d807f013a09b41838558814711ac29e8a310caa0be40f98a5b081d023616b8162810b027c16b84f1007603ac59580e7025e021458c80cd014609641ce8c6d07ce0a0a042c0e705ae13c4595812f0ac62fbc0664031848e15ec15685e713390086282850302160d945084019905602144d380191632248200cc085134e0064481896d0572099c00d84f30122276c06788c3113633dc37286e1148a24f42ef89d119e2091c0d186c30af605cc170810d00da0dec4db802106da115422c8995163a368c40280d90b4e0ea45384021848e068c0b788c311360b84086837b13da05cc2bd86c305720f5430c825f132a0e240108109062e0234514845b0f2a29046d787030ea20ea420f80311bf9008646188670ec2) (ReplayFast.packedGroup 6 0x1eaa0c5cb1904ce0e7c24e8c290c6e09dc06c818b11b6078c0e7418b8e82280c2ae87ff0f8a1a1c5bf412f8cbe0d4438a871300c22c6c1a380230762009c08c84050b261abc2fd8b450c062c6406685090c02177c097898b01320364112818b08b21d920c5cb1901b21d040c5412f8de6197c1a887150e26018458d8023004e04645a284d3046617ec28886031632033430085df0dbe128425d80ab025d089601280e9120627144ca8033028e148422c82b6825f2c6406c8277104a116409780e913a200cc1c3834c825f2c6406c87410d060e7c5018a1682330f2c25885cd06c9009e379865f06a21c543898061163608cc1a385650c02180c01d85fb00460ec410d832b025e0a6423384e30a7a1b9415482db044a177461e83cb096a125c08c807f029631bc379832b053228c410185090cbe1c54199806d0bbe08e4137874112ce258c4b58637004d09be47d89c3137e1e9c4b240278f9a1b0c13787950f1e28dc3a88757002e2264013837f070a0abc43b851511e10abe3778ae084df1b0c392826f061205cc478429980da0732097c00f03720b6c4ca82ed0dc9018630085fb0c06008c379865f06a21c5419983b10e2601b42ef823908ea01840e4812f050303a44db89c5134e248413fc93d117a15a20e4c98312f22604479897d12ee28f4496891108be0a02097c3510cbe1bcc1d8871308ea008c03085df06a2008c30185fb13f201b411c828704fe08e42ef806d0046180c2fd89f9050e0f5c2ef80230c0617ec4fc823900da0a1c09787cc823313c408c809301c504be2ef83510cbe1c541d887130046180c2fd8475085627e436c845f047201b41438441066604bc480891f055a05cc12382990a22065c14587a10ea207244b542998db2177c11c868304c504be36c845f0996197c389854b0cce18dc2be8299108222ac43b88eb0d86091c3be877918aa1f2c3fb837f025e128c2d0876b016e323214cc57d0c6e1b6422f826318dd0a1e4d788fb138626fc49a891908be18dc140c57d0db2098a135c6c308be0abc12383e6847b245c465890b0ad22c2c641406180820822011c65f06a20ec438a871300da177c5ac834516361c442848441004633dc00782d1177a1ca4390823d0c0617ec4f08299031636242ef8729047a180c2fd818b00c22bb20c5c8fb138626fc4b2898d140618dc2be87a7142e0dd448c4061847a17ec3018b170d061d04412896711e215f40f140238cbe0ec45ac87131636152c03685df004611745328603059e2d7c37284c104d601840cb8281033235cc33089b503162692140c98313b626dc0c589a680c3094c577829f096601842cd8a6684d7083c32f8715068a1c4c5ac8b1b0a12152c0368ccf04921b0c11e89e313b626dc4d38e1908be1b54339423d903201263308b1680471bcc32f8715068a14243898b5916360ccc2a5806d0bbe012411e826b0046333c12482811136219c46180e913c6260c4ed8903136e27144d38b991c3200cc268845f0d4e0a0e3f087df0f861eac2b983da8503066402f8d730cc224044da89a50a762382011c5c10bf6008c56c426b8e260ec45ac871108822c6c1658a8709ea08fc309816b13c2030211fc58105f6299a11ec6010c0e083e4e689cf0cc22742024c6f30cbe1c541a285090e262d6458d83b100da08e42ce80490c02083c1658a87032213b41de8d2f031e34340308a42841f333c6148407041e198447f87a712d1083e4db845f083d01262ce871307622d6438884410e2a0d142848b1b0666152c03682390c26278410780c102d60cac28f8c290092260c479895d0f4e2442024cc2904ee1674024863707f6226c43388c3136e25b44d38b9910aa092422f87930f5501262be804912da2b244904049847a258c4b0890f009209244ad423d8e821e9c48c420f80da13d454381cc839f244c46a8b19131103ae16b84f101d6113a0ccc97f0cc226020c5c45f047d05ae1c088a0823b10f431941018bf62efa00fc591171e11e41db840d0796007c18c402d805a083a069c2cf185902fe2ce8ad90c1202fa04ac095031629fc24b8281072e11e204ac28308de0a1a043c6b50d6e1aec4b889670652243a03cc54d0aa20f8a032c39b0c0e13b41f883ed086a0192024c59d038e2e0c4b6890f02e6234404a869d1102212c459895d082200cc03c89610b521344001896312ca11340698081010e04043c387bf039e2dfc1ec8049047a0e1408e80c0820305cc34f868f0ff22a14377873504d625ac0b589708093243c0e3809502e616745c1803312da11340698087010201fc2a684d10d3e1a7434d868f0d32220442588b316fe0f64224837b070a126428f873512e228c4101875d0e9a1f1c3a287b1020209ac183831b102e1bbc0f587f70ec61edc0cc850501e20122080c69d0d321e543c78a370f6e1bbc1fe850281a7134434f868f04de1e543cb87c30eea0f6c24f80d280f31b1c4b7869d082223444ae80330b3a071c5c1896d121e05cc04a869f0d3601e42718b1d12ca1efc26e844d16fe0f6c1bd83a910fe040424b43ef8bf6119c1f7447380d23262237c6af10e211e2194c32908db28c4193846c86530bec237805b01420ca424c85b5072e0c32237c47308de09f619c85bd04fa1c2a19cc58f067111ce17d849908df0e74492446d8a7e28c402d818b08da0a143578479072e)) (q (ReplayFast.packedGroup 6 0x95c515835102ba1acc22a8003030605ec0b381e30bbe18040138017166a209458c8277169203640828061136e27144e889e30a421ed2030c741061a2a442ae401794560d4412b815d0d66078c300802702f600ec2ef84550006010401485090e1a05fc0ab818302ce003469d80eb14620cbc6de806106fa0334383863504120d3413d82f3049e1b942ee84c10cf61c44092834f12ca25b44b1896711e225ac46889610afa00cc2b480b50db201e43ee8d170fce20440cf85230c361fe4176827f0afa005c2d083c90b590d3e1a6850906a2000c1a78365863626da1a7c74111f6267c18687850f910c6e07489a7108e2712186c7411a06236a0f1c00302ba055c00685d90dc2146425582f31a262cd2047ca2b011e056602086f2811f28ac2e0817f030605ec186825714560d440ae86b30006055c0c1815902f6003459a808f148612b4543408f86a2000c014850904120c6c1a6834f06661b5c0f14029847200a4047434f8af600fa1a6c7db12690c6e1a880030e2e1c5458d84a90cee1b94379819104f6082a0f1c6f31632033401c802508aa17041a8800302ce2094178827b0e0e1c1410583a30c6a10845c0882d0cbe19dc58d87110e2e04ec18d8ab503c6093c554877903461fdc2d088fc83c724cc49b893511da078c496431b89ce2f941f485df07521d3c2e2824f100a24dc3fc85a0861b1bcc518870704f61b8c37284ed0c250bc637186e509ce184a15ec633087a106a047c2bd011d0bb6447889b0e8222020c3cc07030e28c206bc0d7123101c616586b10d5a01c40938cae857b137c37e89ba828f180c01ac5910ce200be2ea8147005d004613f8011184e00d215bc6ad15290abe2368499073a0e5c624830c852b34ac0bd80c084ff09fc461408589e22a1c04242838116136c55b427f91661d0445d426f802a180c370426b913e21ac287423d8dfe1022119c397090e218a114c6d512d108961c78d15092d03160628302843b1fbc381413f801a166409f42178a6a1c22107c215023e011a103c60714dd0816129857508f1025604f809483af059c55e41cf88ce138c59c84bb027a081a0ccc031100901c6165825306fa01c209fc62d0c6210fc20740d7840a2702059c607073629d406f8da2815f02cc057850e80eb015402884750e3901263dd87dd0fa22be2017c713005e1c52009c0750092035c009865f06a20664379800304721c4c38a8333027e1b8c23a82a900aa110458482090bb629dc2bc85950082065c0df838d0396073c6c4845f0749073e0e581d70d2e077411e86c31362073c46e41dd93421b0c48a41d783960e940eb81cf1b11075e46888cd11961b641238c6519a9073e63781cf0fca15a41eb41cf8f4a2d441eb41cb933e24d44d789bf123209ac46d419986a20124009865f03171c4c38a834b027e1b8c38882950882176a0afc2d1062d052e2dd815717a5051e2208712826b1abc2ca85930132262a098c46709c62dac1e8849680eb012406b80750026197c09882f102bd04c637087130e2a0ec454784af02690126098804901ad04c66b980d780ea27bc11c865f0026278c06b83b482431f8c3d140d7800626dc389871507621b8437182a901ae010468e82d512da14241a78209127a240c119847514e612bc01289950bb611644ed857f0dae0f9206bc6e109821c5419987130a961b8c1d889c5000626dc074800f1186219c44d892101ae269c23a80ad08be11041a28295059e25b428485db12060c2412489db023213b44c18e190a161a9c0198282823326542908d5081af24844e28003001e0d1c5398995057a25b2058c7851605029e2c985950131004e00980758e1a0ffc0af405f9702082a009c013014e004c379865f06a21c5401183b10e2601d423a82df0082333c036833300be02b607489b7138a09fc4d340758026008c379865f06a21c5419987130bbe08e41a38b1b0a120874053807501f6181c08c812100be226c43388c3001e03a44f18903138a24f4066803309ba051c2bf8447049e2c940d1879d0f421e8c1d487a90ea21dd40e580d501ae059c05580b1015a01fc1d6814b03d605a426982e5124212ec18388a48243004c40c40758026029c03a805f001d029e4b6896b0cc225a203ac013041e2d7c1a886f30cbe1c4c1a385090aca008c1d8806d0bbe08e4098860d09ce00e437282db0322062c6de8467084228e43838121042e206402f801b120624f43ac81a30f4217c42d383a907d2138443c888d014e01d20c5c0cd004a062c40c805f0036240c4db893d08b20f92098c6f30cbe0d4438a8713163608a41198347002601b42ef80370c260f3c012829905aa07740b381310317105c4c841318232083c5af8a210ffe1d4c02f89b7138a04be29081d680bf1d0402f41198332260a009c6010026009e576897a80271bcc32f83510e2a1c4c0308b1b04660d1c28486010bf6180c011806d004e2c6408c8b450a22134c2a781051b26004c12783e111da24dc49a81e3125d04164b3896d11e225ac4b288d10262257a009c6f30cbe0d4438a871300c22c6c1a380230762009c08c84050b261abc5a284d3046617ec288806d032204143018b19019a142430083330a96177c6c9812f002601fc42f8b1500fa1b7c66380ab09420c1c06c818b1136230c07489e3120627144ca8033028e116429080d50ee6) (ReplayFast.packedGroup 6 0x15a405a87dd0fca1f9c40887a50a460f24111837e8243236c05dc8d10e8203a204bc1e90049015602a80510ecd02363798a2b012e048405d808d016d031649086c313a102de01280dd14e607743718d13006e04d415480c505b606bc4ec813b0e0e08640a4819700da02da0a4c14903bd04ee06280250a6a28c405b821319f104d615480c5004a1c0c3828535146202dc10a821119f20b6a046c025011a28aa05dca2b004a02ec16b8316817728ac0128d13026a02ec04b80570d660edc05d8a2b012e04d402b86b308f2048412b823706ce009409d849904ea1b8a09dc0bb1456025c02b86b3004a04ec13a848f0dcd04ee0128a2b017601b404b813500ae1acc23c812104ae08dc1b383a9092e130428f80cd0082142405080250d2a1a4c1978dbd002618d4013834d027602f461480cb11a2212c4b6896311e20c3422680330f7a0f6a09dc079066a04ec3a080588277267c1a988da80b301644d34057804a1abc2ca85930132015c0128499198a1c0a09aca691455048605d8097145600940908a6902d5048604b80ed81da332a081c1931b8600da076c0dd0d86263a05dc025145602ec68980b881bb26fc3618918818b24dc361890a816f1a5c34780b70d86245c44188ca816f246c46e80b7016a261a05dc02508ce28ac05d84ed074613c4125802508ce28ac05d84ed074613c406682b7032e130423480a10d2a1a3c020850901621f6c06280cb8e820d92062c02508ce11a434b868f11a2258c4418960816303344e2897b16c2236c4b288fb006602c205dc6e1145502de4d887f5126d025e51580250176042c5158097011a009204bc025017628ac04b848d0dc1025e012858901760e6c1cb80b704fa28ac04b83cf05b629d204bc27d004a162405d839b072e02dc200839d172228ac5ab85090d6601b434a868f16b60ed40cb8161012e125426082c5069a031405e8741074a23444b180b5130e15a2062c68f0d2201e43a0833516e60ef44d740bb9456162401285b7112a16ec32b8a3119ba02ec2c480c108d6055c6898b5a817712641078706816f02e4431408f8b26165435782c90176372c09a4047810e25bc4d4859113ca1654012859301321abc13e86950d2224fc0238385011e255c1908cd919561ebc1548905031e1c3c42e82eb06060314384833301da02da047c087004a0e1449f89a90b2227942ca859301321abc13e86950d220cd404780ed019608ac14287af0552241442e8709042e02de28f89b907f20fdc2828121016d032e0128c491ad236f2047c335010e00943568385135216444f285950b26026435783f304fa21ac34b86950d1e1a4403e80ab01960c1c624853d09ae023c4dc84a30fba1f7c3d483d304f5032e05580870b2227942ca80250b26026435786ad13a621ac34a868f0d2208ac14287af05520374482818f15ca1254618815504061e7428f89b90fce0fe41fa834f0a09011e043896f0b221654012859301321abc356804700fa032c09d81030632255a023c08712de1654012859301320c644ab8321019232ac11582dd030a28c40238d690e110c6604388e5127e26a434a84770f461f2c1c284cd15fd09ae23c86b107e6009429e83930932124c18c8c91013e13da050c0871b8209ac3798025014209ac0128a47065a0d421d6c58915ee2bac604432d8de609ac19683ad004a11841e785df0d2a1a3c34880030dc21fac371845d06e61304154850904120ed416282b500a20ec433e858907461acc5d18b5b032e1d046588ccd135e02f41dec79d09fe1e0a15ac4750e220ad438b42c5858a242a1dac9210c7e02b21d6c02508c20f3c2ef86970d2a1a3c468896512da258403c895d09ba17ac4b4858907461acc371845d06e62e8c154892b16b602d464b8afe865b00942ef826b065a00e4032850b1a0a1624012803900ca0b6c05c86e109c625d414986b2865b00942ef808c8303126c24b8a3103020302059c0b300c909ae043826b065a00fc01285df0d8624842f98a4b122109ae1358a2a85170a2c2fa88648517240c2f389da84d7177c0128a2d09da29a455a40b98182119c0dd82b6816f1a5c347828b051a066c0cf80b7017209aa1d1c1af01810abe157897a8697037c01c433992f623ec2fc89c4855f17bc4e041af835e2f420f4c4ed03d108861a5842c83d300941cd81e9092e0ce460241e9804a1ab406081830b75021e11081e9004a028404386bb123109f601280a184fa009423680a0810f009439f808681430284385427d98920e7432b827c8143016c01282fb01420aba0f4c6b70dba26fa057c1e903d602ba13ec02505f611b413e8498855f0abc2da8498855f36cc05082ae871f28d46a0410d8fe204340814385938e26a4398854d000626e2018c0310f390e064ed857b13a10cf6504860902850bb63038a0884ff28fc506833c82ff05fc0ae426b84fe09aa057c2ed04fe02ba17cc2ed04fe0be21bfc27f05da16b2185c27f06150dd6176827f07bd07d613f81f4854309fc17682a0834f09fc0d3400185da0002128c2ed04a10ba613f82e8869f0bb413f8ba8861b0bb413f882685e70bb43a3427b84fe0bb43d541e385da1d2a0bfc2ed0e8905ee176827f13f5059e176827f0ed5057613f875c827f0bb413f8aca80f3259403c8960811f13042638ced099901866718419027d005e379808f1032)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c2fe8589186e037c02d8657007231fa06fc489146a17f41cd858902c200e406f8c2f06b1060e1cd80c103062ae2111c58f0875080e101830c843f1bf42fa857d0c6e1b0c37787f710021fe420187b7061a1e6440d86a319d2148c2b98be90d1a087c1bf41db9c5a24f20e2c57f0dd906f633b8b1a813b091c111405b80b602740c0418987ea1494281402b873a0e5c1cd8467000602442c586b3031200aa0cac5890bf60652005c1bd0016071438d41bd837a2c6a005c6790cf637ac11087110dd2174c2698cb7001612fa027ccb51636013c11086790389013e1658253005a1e2c629804f11cd071611081c5079a134c1ca84be80d708a44b0402d83b601ac01641778bee05da0fbc55d0ffa07da115ca030909089e23d80d90e820acc23d80250e72383412786fd0a4211644c1831b01f6274410b89db14da24845cc808b18a1085e36b8b5c83b31bf406c82e10436076448c89111226115c10b891a83b31bf4170821b03b2086606c88d311aa237428388db042f14845ae41d98612100437e82e104360364412802508b2022c5698c510f1e076429642138e8204846658825004e0d740db88fb15160a0a0f4c61307120caa0bfc3f907ea07ac0f3817e833b18dc37788bf0fee117c2318465147e100c549819d035207a2108c57b161d06d63f48140823f094c167882f15c6047c0da8abf19ce2b9a0ccc57b03322b1a018c247006205c2101c571050504d6276813483e313cc68341e985e60ee20f2c6d7058d078633d8a731636173c59c41df80a20d2412641dd989616242fd8bcc80b301644e24115822a00220eac9c3134a06be2a681a786a2000c6ca41a586f2155a0c9c97b18c627020c4cd7f0486110c31541078a7a28c429a8daf020e07c20c3c45f18b21fa20b6c16d034d061667b8613176505ee199812a80bf017c382417789aa31f2081c1db182e040a0b0c8950b6e0fc40b08ac30cb905862db83f107da193c61240438312182416a81e103ca089c0218cc315c60c72050cd530e26028438b41578fd60cf20aacb35112504ee2c485390b7103b64e486bd137d028620580a0812f0e6c1f683f1086a33ec6348c0480cb0094303809700c902563a0800e804300843794093811a024c2c68a0a811b13c416b8094807b02344b34021804a00f4197802101d904ae32f810f8e2a0d42050c51b06a9021e2258940807b00f45158351021e03bc0108bfd066601b400980a1004a1a5434980ed0082142416f8a871a3a1304276861302aa021c4e280e9134e016409d89da810f009451584ed0982004c01e812b010e01e40b08157136615344e0416192f215344bd415784a61a5c34a868f0d220ecc166880510161ea43e584a5015629840ea88c7060e0b9c27f8176810f35cc0508087004d05564e689a10716021c4be410f8042043c076413f9b521c0a087c351004a28ac59e803d079e152c271806d0026028434780411b7a2a1c28486351472043c383851f027e1d04349868f13b624f44818b9317f104fe01286950d261a444b1884b1256205c4b488f1158e20143f38811027e28620a4c78d1b8d04d61cd88531842181c634849b146a0d2a010c02106a102ce1e78065016600e205fc025079e02fc4298dc500c902fe01284e301e21b92010ca2b00da09f401e80a1004a1a3c52383730fd6008448c89af12f602fc1e78a5f021e03c609a8397078d02fe515803d1382259400985090142009434a86930d222ff4077899f0666082454e8bbd100a236c3d483c319c100865158021004a1fac0098a4700da00f405f8a390292016407889b30a9a268a0a4ca2b002600f405086950d26206407880e9134e04ee670898281e3009c07883a481df08ec5fe40bf807a2cc401e8a2b004a291c3f5837300421c0c6148a31042a09f407783cf09c602fc3318df90b7902fe0128a2b167a297c15484e314e61424523803d07e602ac25a8bc1026a332c64f800f0fb604ec3d085f10e8202fa09dc6970d1e2434147413588ce0f1c4ff833a81df1a1401e8a2b00da009452387eb06e6142401083070a3e30a45188203002609f434b86950d2212745fe833301e225e4488884f12ba153413d880701de14143d6835681e3127405086950d260ecc2658b4100b21d0403c4021804a1c14010870681df0fd41fc80a10d261a3c078834f01de0dfc33781a48227182c29f805b030d027e0228812810f1a543498bc4807b00f40438dc0811f2b64046c6c3121d015e3a0890e807b02342fd80ed004a28ac04685fb0c0600f402b84e3022218040ac802509c61bcc066802502260cbc09a404784ae386a01ec057004a13c41ac808d010e015c01284f109de0fcc13e81490c2e027c14d8047011e1ac412a847904d612641b38c49124a00f409d865a811f009414a86b2808f09f4012805709ca13c40478046829309f4012809f0a7a28c4624861702770b4c366405780ae28aa04ac09f012a189c060405780ae1b92088c16b06fa030202bc08d0c0618042fd802505520b2c16b86f30082044c197813508ce128402b8110826b004c2848695069a009c1a88209056a04940908135138a25b426e80ca826b009c05086970d2a1a3c3488b17026a23ec4b289af016221644cf87c9199a0fd41fb819f09a22b7c3ce817b09fe1ea418582e6826b1a5c34a868f0e82258c425807912c2) (ReplayFast.packedGroup 6 0x6cc4e88075120502061238741162e0e7c47889610db2256a03ac45f0afa098a025c8f1198225aa017c60314d200ba024c4e308ce001c24b83a106ce073a017c6f300da00b41e78429000a100430183731a261b8405b84c10092012c1a883790d0a332c0168429000a0d341238a810e1a0f3c30183a3001201b46ca81c70b8208e417086d9024202d42b480730fca15e463c87770f4a00bc034828d013a346c5fd836302a604940d5878104e20bcc3d9808102a20cfa025c54b034901266ca8009047200141a689c3123226fc4cf88db048e15f436c80b5039601cc199854b0e2e155a016c005069a20944158e0d00820d445dc83790a9600b402e838d0e0e0c1c0248919166e267a024c82b1c1a010407e8d95000a14840d88ccb0e82027a016c351104a20ac70683790a962ee408d802d00ea002402080fd1b2a11640128239000a0d340df806100be0c9409980a9001e2f9c55a803b0392031c29080c300fe032407180e10dbe036c36c8049075208dc2ed804b17f501262908049070e1f3206dc915134223dc1898176819314842a5845901562f6c09e8dcf0a22032448a89a102ee23da064c6d900e6091c02b40c7850e267a061c4590a42120c3ea8a370f9a2b5c58b40a982660b6c54b80a90dc61b94300835e80c3097416d8d0480131bcc0048351068e031c0de87168013002428f821c80a3257c29089648013002407e837700a201040128005069a20941a88ccb02ae0874382805d060e09e4498881900c2027e02c809e80c301841cf409f801e27ca030c57b048e01844b0896511e2130c0d182ad02e63144150814080c31d040a6826d11f501460308041001203f4002834d0c6a0c5422d864d0212027c10e851f00ba045c06186b300a20c0c22a84d30666188414083510e262dc413c854b085600746378d73073e06b44208247035a23ec0d688f511ee23c426182ab06ea07d2061c0c308b6087408b83150c420c041a880c78cea2dc2061c45b00c20c5404f83510e2a1c4c17b811d16e1027e35780c880c3018418a845b165a045c10e4061801203f40fd80610e05026e706823d0a8d01f6213809a80e7117c63084a28013097c379400789c624e2002c06d0de60d441a2800514fa001c12f8072800b0d441a2800704b601f406180090e2a0014518825f088a043419181ed0e21002600380c3018201f41a8834504b6027c06381230146314c3c58009060a08b40e08a250499031e1a2825b18b6218408b8009054e08b40e08a2503fd030e03e800704b6041c37940a382460cc203ec3510de60d140038715000a036c12f81e10cf22fec1dd86e9025101de214810280a7270c4e0899f0afe1baa00ec28b13a227342f688fc800f1bcc00381df000e007412d802d06a20d1438a8005021a2fea016c0fd086d001e0038481021d001e07e801d00ee014c01681d300fa0704003848103420b4427a86e0800f03f4003807d86820392003c1d3003a03f403b80530382120412d8007054d01de59a8c1a800f03f407281d3005a07c401c8053003a096c52e80f913320bfc3148daf0d6601dc2598007000a146a029c02d006a0d42016c02d090231ec1a84051973a082a016c481043a03f40e980510d5a16642cb8041005a061423e805304b603e4314810e80a7087412d807d022e116c514854305de0bd440782a70c5e03940e0405183a603f400e825b0d662cd4028821d0902096c1538be10382116c0fc8cc880a303f400e8b35005a074c309807706e20dac051805105a21b7c6e28d7907d208740298b4e814703f400e8b3500ee00b40e98343030a35e2028c1d301fa096c07c81a103f20702016c0fd02ad007600e814f04090076051802d03be028c273802d0082074c07e801d01be2d343b7859701fe030c0f983c1022a01441a180c70fd904563888d530ad5037e09b84d303f604e42d9806101ca036c340401d8caa0c5400e81830d5a134c23881fb01be27742d98c5b053a0f0425e81150579060e18a845b04b62d343b780c98b2e188c0648302814708140c180a2840b2f0c0efc07306a1028e02082bf169a074c05180fd04b628943b7859701861c145e58325101e02a403e82ef05ea0a9c656862e8307010415f8b4d01fa096c0c1861100be082c3118c5e83072f0c0c141d38de60174069818386a2036e10e8072805b180401680da830334c468a859b057505965af8239137e27040e5899f0bc22e84143416184a60a8c68f8cae82731664691413789a607ec52d41078a7e041a08ac4450a3615aa086c13903bd03e617e8305064a0022072c25b046208d407c82fd022a0a9a06fc26102c9016e2fe8589186e0e6c55c805b180a13b40b0822301be19340c080e50b4619c4239865116d903962fe8589186e037c326805b180a13b42d185fd0b1230dc06f805b180a13b409b816104462894338861f119e1cf4072810d1609037e02d80df08e606062fe839b02c22ae41df818103a617fa072c1610bfa0e6c55c83bf0302074c2ed40df82c20e6c52b82230bfa162461b8439106e0e3c06f80e504c905862fe858900b6058410286b28303016c1cd85fd0b1230dc1cc8c91086610820b0c5fd0b120e6c55c8bd302b6037e2c486b300b70e6c21c85fd1572162461b8a3503060db4443805b01be060424d8a47106e19c42d140df89da28aa02dc489146a)) (q (ReplayFast.packedGroup 6 0x270404b8350811b021464588da810b026c46d8965000a142447d8085004a263404688b912320c2415c83510006365404086fd08b218d405180a909d602844e080d7107e055c4df40a98146001428483510006365437e809b011a021407488db133e025c4e0838917ce065419c82868147028c046808501360d4400180810c6a001445c88db05a22ecc5f98cf70bbe025c4e083891a0a0e444df40a3811a236c34d80a3069a1b5c36c89c1133e13ac05040a381360d4447d8965011a246415c80050a120c2445c8085131a236c1688bf319ee025c4bd89c115a234144df408d86a2026c46d808d16ee0ce44bd82d7010a263401280e910b2001428480031b2a1bf422c838916323414009855d1386267c08d83eb137e280c02f87f70ffe18dc2be8c49064e100c3a9877b0826063c30d861d15f201fc1fc81e703d614a407b815d069a1b64128408d8136236c4e083511632025a042c8db014602140468b770291028e46d84f111f6026c4b2800512320ae405189c106a2025c5de849d08ce0d346668031001a291c4df40a391b613c4050c8fb01d2028452789be8143259448c80050a121e9c4e1809f87120d4204dc965052e383204bc8db0b820014074809b0f3a1f74402809f012e0dba04fcba118020e9c4568193013b152c578409b933e1fe43e88a8501362e8460083a7004a1ca44c68a03137e357c5d78af8813717044b28003000a142447d8097005e055c6e389bf10aa246204bc8fb0bda267c36a85c10006365422f80050a1233dc1688bbd030a25ec0128729131a050c1d980131386014c1008b6f1016246412287cb098a27c42524093800a14240018d950dfa024c4cf89c111f625ec45c891911b6117c36a82af00660ecc26889ad137e271404b854b01422bc40ea80530afe2dbc402880300422044345883c812f000c6ca845f19fe270c41581571c19024e0e8860f0e82260c07480031b2a1a9c3f085f10f860ecc26586d508be001428486fd0e7238342858903124226b401989d107b6055c5e780131599021e0018d9512ca23c44b4895d12c21a9c3f087c312da2ef40a288d080df127440c800d00de0d32040c0050a6d01f60018d951032001428486f3004e332c1248bf302f2070c090801309ba01bc012882515021164513808b0a421f3c3ec8c510eee0c1c1848b99162e1c14478857f0c6a080a037ca5f14e603c4309405b8596297c3728d1d05e205842568bd480ab03a41618902801b003402a89f8805b0f3c01640558de60f3c13b40418e82240a017c00504d100b639a8e0c80571b5c404400d838e0a2400689f9000a119c271802d0b1602440158d3b10fe125c2de815b045e14c4037402d89c62302006c289000a20ac7068269038e142c00981a30dae0a240028509001a2fe460589e2801b138c54c8013000a1424127800915c2071c539861309c62a64233850b03461b5c0028509049e0a24715880d0f4a0ca414780ab00aa37e45b140098512270c6668086800b016c002834d0082091c017800d005a00244b5896911e20ab44b6808706662ff41a8405b800a0d34020824704ce00bc016800d1262002402d802501fa0ddc6ca807912d625a44b2895f00a2277c0d88805074e279a02dc05b09da13c4017800d005a00240368d9500e7258403c896b12d225b4468895d08be33fa02dc005069a01041238267005e00b40068931001208e44158e0d00da36544b0807912d625a44b2896d08be15fc37282d911a2133c05a8cff00e6257402d803c805f00bc020c6f30082332a017c26706a2000c006802d001200143798bfd066602b43a0802f104a0dcc0b2402f86a2000c0068005005a00245fe8333015a1d0442c899f10322c5c2bf80ef0856004c1a682ab048e3654498847b0d8a00bc0c389bf0f3a20142f0816c80eb13b43038096805f20ac7068041000a00340018009005a2ff419982811b2a08e40be802e80b7044c09a400d80b600340168009000a0d34009807508ce138c3798a5f0082206400e82db1996003c1cf819904e501d602d800d005a001403a882b1c1a010416d82f080eb1bcc4128041001e03f46ca802500b600b40048239000a0d3422c80d7103201a63a0836880b7016c02ec3cf0de5016e412802d103220ac706805d008203f40168009001a2d7c11c8005069a0ac46458707060e332c36b8d9508b2009412383c5043100360228207001a03f46ca8025005a002411c8005069a004c28586f30082332c40c82470dae016c4ca89e312061164647405b804a208c22c802f06d1011607d86f2805f00bc22c8822805f00943a080d6801b119c271802f001a0e5c07a887f00b601141b9809a808b125c022807d0125016e271802f08ce0e5c24b887f0b1a285468a402f88ce1fc4017405589c6119c2b6402f88ce00bc2a484e3092e01a44c28a72805f138c233802d0ed212ec2208a47048500b6017815900ea18d4040802d0bf6001402d8101072e29cc2c4813b12ea01540df4081810201d431a80090c721c14706408180ea18d40168009010218e409f8e0c810301d431a8159005e00b42c4805b0bf604042dc839d072e083c10a818d1b5e04ec0518b6a80eb01d42fd802d00b616240ac802f03ba119c15b810b029501d60368bc3005e00b46898ab50012056411c8005069a365466580750102031a03ac9e3134e) (ReplayFast.packedGroup 6 0xd44001800100121bcc0078b1902ae2edc394851f1046007e3a0807b1ae5000600086f3003e03ec2fd8589076e2fb4528804d1761007e00086f3003e003c019846709c60f3c5f6804702d6012425083cb013100ce00f8a6d0de62744000800f17da260c4ca8387004a03a400484dd10ce00142848ab5120601b46ca852108b204bc3ea87d306a21f0c0278b4916fe017c1a6863f13c615bc183824f04f5007e0008b19006600040048bed003e29b4029c0270e82041200fca6d0066000400f8d9500122d24395881e806700040198bed08ce138c52f8a8701350006000802992c2183c0044001893a00a403683771b2a0024002850900a62e241a88a6d0712000427a8027149e2a1c082834d0e820c6a000c351000a0e24009806d005212741f58d95001220942908a6d00a604845c485090dfa0ddc01281af07aa180468e834d0196008c12c8a01109625ac4b385850fba161c38087d10fce0efc6f9818900ce0002029c00f16ee01b46ca8029093a0024002825d06a2009c4128741073e14841c4816f12d61f5451b8c94805301b40148005013d00a601980290db20d341658d05006612741be80c101a605aa019cbbd070500a60048029099e02ea011c45f0ad22b7c3ee896b12da20440114029893a00a4055803306fa37840608b47022100ce014834d016a0482014ca6d093a00a4129811106fa162415d40299b2a002465987e50f4a1f7440881af000a14241a680cd15ca25ac468896d0026008c4b383290de5008e22f86fd0afa33a4010825880130014284885912ca0214067802311f60b0c02989c50012267c01482cb069a33343e4824f0db202d43ce87a30f4a1ea43ba87cb0e6e38341a880031b2a025c37e820907120ad44e1812500ca344c4bd8339016200cc26883ab075e066c0cf80d502ce0d8430281e280cb0d440298029059600241a689c5000a14244b28023010a033c4cf87c90e6e383404b83890006365422f87a30f9602d436c898d17120fac66d84a50bf60ea4380402986a2259401188fb000a14240018d950dfa00244cf845f12321bcc01489c30712055c4e089bf0daa26b2014c965004623ec4e280050a12000c6ca86fd0012267c22f89190612014c04280cf05b622e416180390f4e26fc0148065148e181c4c681b7167e1e3c1bd808313821b5443640838b122f4c59a8c16805325940118053010a033c16d80090126020c5278589052606ec15d84f480132714029808512ca008c47d82c3019e001428480091172246416d8309005227041a880031b2a1bf4379817913861e9c4df820701e202fc4c681b701b20204109845913fa0232014c35100a6008c04280cf0012002c16d4009938a014c04280cf004600e4002850905960d34666824f06a21bcc0018d95005200245f683890112270c0098191137e0284105898d0aba0c1c22c87f703ee100c3ab809c80130014284805305960d341278ccd138a02144b2802311f60b0c4e08d4d0dae002419781fd004a26344df84590845028623382cb0137012413a80a70d6502262fd858907de0edc64c405380a60d42041c5fb0b122d6c14f897480a7001428480031b2a1bf40298085019e020c4158e0d0dc61b944e284c10112139c04d8d0516922a3c55089bf1386004c2ae81f700be0ccc11087f7060e0d342018757049e02761e98ce8813726344158e0d138a009400285090006365437e808512ca008c47d82c3019e2704309814f138607bc1a6805b1172246404081b713fa084c184808d8c6a1e543c78c51102a1d5c18f883c8113020c4158e0d0dca1b8c00285090006365437e8053004623ec04280cf12ca267c27a86070c0226fc4e080970daa26b448c8d2f04a6005e0b08017024d020e37284ed14be267c37180050a12000c6ca86fd010a259401188fb0586033c4e286f3010634141c489bf1386004c2be87a7123204441a68ccd0f92093c229879d0042156a041c023010a033c4b28613012e08fc049405386a2000c6ca845f08b202244cf40238046014c046808306a1023601283cf01d9020e0018d95011a014c011808512ca1bcc1e7808308b22632044ca5f1319020e00285090006365437e89bf019e21641e782b1138a263461686e312f6036450189c10bbe15ec04d877b1076357c4fe80830112147c3fb8bb70806270c009861d02fe20f204dc2b112f60f3c4c689c5000a14240018d950dfa18d431b87031386147c0bc81e503b502360298023010a033c00282d501ba20ac70683cf131a06dc4fe87970ea60d440018d950562116406c822a80a70114011c99f011a270436a8085019e25940028509138a026c16783510006365437e845f0e6e383422e8a650dc61b944df897b09ea177c260857b0766008c45c80dd155e02745834023933e27044bd83b30bbe000c6ca845f000a142437e870d138a1b5442c832f1b7a008c4e180ef00a618d42158805101620443e586a3107a12941fc80ae81370d44046882b1c1a025e00285090006365437e8965010a0d34159824f199a27044cf80cf005e055c4df857b08a2072a046c99f010a033c4b28859000a14243018351000636540a386fd08be270c37080d314da13041a68ccd0f9222e448c80bd016a1b643ce87a3061204b447785550f521f2c4c682e505ce2d9c0f580f312f60eac17c408591b602141c6808d0136))) (q (q (ReplayFast.packedGroup 6 0xd4400d83d50b82005c000807d0011006e00b800100120014284801d0d361a741a880031b2a007c013801b0de620946658741040e212c4b38b3d02f2152c009832b009625ac28f80470fed007e00b82cf1716009a00ec8250de6170400b8001079e0074059806f06a1007600b83cf09c617041a886e10c26005c1e785c1003a119c27180010012001428480031b2a1bf45de81790386004c19588450a7e08943648181092e0dec00f8ccb0e820e7c58b8249033a23c200fc001000a14244b689211206274406288a2802f00cc00782d1002e00ac00a83771b2a001428480290492009400486f3104a35cc3a0852112c201ac3718cf70986177c4ae801f0766055c5b78b16806700142848017005600546ca86fd06ee00a41248009104a048440c85210066029436a860f00d500ce015881906a2005c2bf857b00660b3c22e8a65009a273a019c6f3103215ec2bf8015000202046ca8009000a046458b8091073d00ae00b8825002e00ac014803505a2003c39485c1001200141a8802707fe00cc3a086e304ba000c6ca838915761c840288ad911e225ac2be8c7c806b00ac00b80010012001427a841506a2293c1c48053156500ae0d380170012017c00b8825054a005c4158e0d171213ec1bb80050a121bf4300802904920094000800914ca070c08c8a81005606bc1a881210e8200d445a87d7066e23c4040801312d61f3c18781690c6a0c343db85850a0a06241a7402b8492235c4b0808b0612314200bc017005300046654017806e005c0148dc30002002400285090492009c5d0806d08ba365401586fd00761d041cf896100d601e401e857b076600e201dc0050a121bf400089a700b238641c080c50daa00e622f8b06806f005c40c80299b8610a401b8028806730b46b94029859e000430183ad00ed005e5de8017000200142848039038600a401986f712d2243c478896d00d609244158e0d06a2000c6ca808708be01d401e89670af622fc0b986ab102e1e6457d40338002332c0048351008200a40008039002e001428480031b2a024c37e845f00ea00844ed89d1003626b2010c7410011005e1a88d13177a00842fd85c1000a0e2400480031b2a0004002850900261bcc0f4851f0d0a06bc22f80171096243c56c896d12d615f431b804b061a1fda015c02b009e235a015c4cb00550086000815f038602e40018d950012001428480350dc2004c379818b182e306433c82210e223664092802106561a1428f845f002e212c48788f112da259c10f896a802f00040048017000a14241848249156a002401381210e82219c4f1890313a221540b987950f261d4413d835b1a6d00862c4823317a5005e02b89208003005c0008021074e0b5c6178dc68043005c55680270bbe00840198013002e003c0008009104a1d0440c8b171632258403c81c48043005c0758ba10075005e010804900ba0024019804300da000400b841d00b636544b4895d12be039c028896b12ce25b431b883a80b701b40048d9500b6017e290882480b700840008017008600cc0368009083a29a42ef8d9516be0014284882508b2009c0908741044e27441a6838703ae047a021c02105aa005c01b8609123a010a027c4dd12ed012601082d5002e00cc000800906a22e3453480031b2a2d7c00980270242177c03988190e82269c02c845f19c1008601086f28057133c4694021802e00cc11c800100120014284806d0a1600841a680cd049e0d44017849d10320034012802b01ce25ac4788b5512d900ae0028509049e004c19a8041034600ac21740218042094c165801700023474309858105f61aca010c01700022a1c02d84f4802f005c3038d1d002e00cc0008351040e00ba00bc0170041011e31b830c8043000440c4017800201b46ca802108f6011c165825314ca005c697404798e601b46ca802108b211ec012803304720d3436b800116be0014284824f0d561e940098009003a1d643a08064804300846388824804313ec01982390002001401082d50f1a294c5c588d509820ddc160829080430024010804111e100860248021069a00040198047069a1b5c0198239000200142848805101a20443d28beb0eb22f6436d4049869a068c36b80050a12093c01982390002012419a806312d60a2c009863f1a22019431b880508c611943d4881119d21a8c0d4850105c60ba2024c0cd000a14241a6824f006600040b887a10be2011e5af8013003a2b1a019c009008e03440008047002a365422c8033009e012437982ed000a14241a6824f0dfa00940048c73003a206436b805f12ce23c4032857b034604ac1998aa880bf1b5c002805f0a11019636b8967042223c2019c04f0066012463980cc809f00142848049069a093c0008047002a365437e803300121074027852108b201ec03380710566019203dc033006e011c00080490de60f740a140658002011c00a8d95009e116400485210066107402480050a120d3412786fd004a019c032807192d2257410b896680cf365446f86d7043101961a680050a12116400486fd044e206436b805f8e820e041f28902809f011c412404980920b2c023803306a20136372817909e901260008047002a00cc379804905da299400a815500e230d2024c03300020b2c5c5805a808f0cbc379403385ae058c16b8001006630bc1d38dc68067) (ReplayFast.packedGroup 5 0x2d436c8079000a0d44379806d1b2a117c65982090fc20ad42f883b10cbe00544b4800d059a083200ac0010026243c005800308020d3400389610db2234405a8009099e32cc3f287a51a36065c03c800f000a142430181470746008c4b3858916c62d6a001c351001e004c00183a712b9000e0018d95000e004c4b0800f00021bcc1c68ba1180202044b4895f00a2259c31a8d70802700240008007000a1424005835100061d041da400f86a2001c0058001001e018400780050a12000c6ca86fd0002001c00583b504360d34009890f12c223c44b386d908be22fc13c896a8027000400380050a12002c00180210769003e0078001000e0014284800b000635cc1da400f80160d3436b85c1000a14240018d950dfa000400383b5043600243798ccb0e8200344b088f112ce00f422f81a3055a15ec0b981b4801b000c003800b02ae00ba003c007008a003a003c00f000e00342e080151b2a005c000800500160d3400485090a1620ac7068157002600644b6899512060154218863f04fe1f3a00cc6fd004a208c22c8068801f00342e080170016000400782f10c26090416d400f991600142848007001a170400a8d950dfa005c000800b04360d34004841d001e257c073805100e1003e000800500161424003800d0b8200546ca834d002e1b5c0ec400d903200342758007000200141a886f31692293c14c400d801a001c00b8001000a002c10d800905b60d444128b491a0a014c0dc400d86a2051c3798003000e000400280fb0399001e02e835100160d34000800f121e23c4156800d12d225b4271800504361b845278b49011e2b640258173000e200403f8a62801b005c24e800b069a17040068350800f119c2718017001600040028131000e125c00c83a0801f0024007874100ba240a007c00b0002071c010800f05b6297a00bc00100160024158801b1a26007400b8a5e803b002c1a682b111e2000448782ad12da006c23384e712d220ac2f68e0d0166259c018817b0331006e15880050a120d440018d950dfa139c005834d0002006c48780e711e220ac70686e117da081c04085df12d2259c31a86d70af6098a00dc2b109ce002c00080090dca005e04a82da8017002c004847b003a00546ca852108b220ac706801700020d4440c8bf30242020426c86350036009c03e883b01f600fa00dc00b0002332c23d801d002a3654004801717e6048451387d90f321f5451b835102f20014284824909ce145c10381c3084a012c4b6400b802e0d44005801f003635ca00fc01b13b600761a8800b002d006e00b801b003a01744ca401d80360074010895e803b005c01680088037)) (q (ReplayFast.packedGroup 2 0x1428480090002002c1a68007001e071c009890f12c201e4001840111a200344ae801116ce257a008c0b50db22bd463a808b0a560c3c188801102e90036009800311a2002c000800700f22584487800f069a00241ea800d12be13d463a852104de3652006c3d5000e004c4b0800900062344267800b069a) (ReplayFast.packedGroup 0 0x1456))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866901 : (runProg 6 (evenMask 217) (s1866901,get4 s1866901 0) p1866901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  intro h64 h96 h112 h120 h122 h123 h125
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866901 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1054 u69 69),Z1881,Z2681⟩,⟨⟨Z424,(R Z3953 u96 96),Z424,Z424⟩,(R Z1318 u122 122),Z2138,(R Z2857 u120 120)⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),Z2294,Z3204⟩,⟨⟨Z878,Z4108,Z878,Z878⟩,Z1701,(R u57 Z2502 57),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2730⟩,⟨⟨Z466,Z3974,Z466,Z466⟩,(R Z1371 u123 123),Z2191,(R u57 Z2923 57)⟩,⟨⟨(R u70 Z677 70),(R Z4059 u120 120),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1514,Z2330,(R u64 Z3266 64)⟩,⟨⟨Z905,Z4125,Z905,Z905⟩,Z1742,Z2563,Z3577⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3905,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z2002 71),Z2759⟩,⟨⟨Z510,Z4003,Z510,Z510⟩,Z1390,Z2223,(R u57 Z2954 57)⟩,⟨⟨Z745,Z4075,Z745,Z745⟩,Z1571,(R Z2376 u112 112),(R u64 Z3284 64)⟩,⟨⟨Z947,(R Z4141 u112 112),Z947,Z947⟩,Z1777,Z2594,Z3654⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3927,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),(R u57 Z2078 57),Z2807⟩,⟨⟨Z574,Z4027,Z574,Z574⟩,Z1428,Z2251,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z832 65),(R Z4092 u96 96),(R u65 Z832 65),(R u65 Z832 65)⟩,(R u64 Z1603 64),Z2422,Z3375⟩,⟨⟨Z1001,Z4157,Z1001,Z1001⟩,Z1833,Z2648,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1089 70),Z1890,Z2688⟩,⟨⟨Z434,Z3958,Z434,Z434⟩,Z1322,Z2147,(R u64 Z2868 64)⟩,⟨⟨Z633,Z4047,Z633,Z633⟩,Z1482,Z2304,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z886,Z4113,Z886,Z886⟩,Z1710,(R u121 Z2516 121),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1144 71),Z1952,Z2739⟩,⟨⟨Z473,Z3979,Z473,Z473⟩,Z1375,Z2197,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z703 7),Z4063,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1526,Z2336,(R u64 Z3271 64)⟩,⟨⟨Z916,Z4129,Z916,Z916⟩,Z1746,Z2568,Z3591⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3912,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1223 57),Z2016,Z2766⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,Z1404,Z2227,(R u57 Z3001 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4079,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1576,(R Z2381 u112 112),Z3320⟩,⟨⟨Z973,(R Z4145 u112 112),Z973,Z973⟩,Z1784,Z2618,Z3665⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3932 u120 120),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1290,(R u121 Z2096 121),Z2811⟩,⟨⟨Z578,Z4031,Z578,Z578⟩,Z1453,Z2258,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z847,(R Z4096 u96 96),Z847,Z847⟩,(R u65 Z1673 65),(R Z2430 u112 112),Z3384⟩,⟨⟨Z1019,Z4161,Z1019,Z1019⟩,Z1847,Z2652,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3803,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1097 70),(R Z1901 u69 69),(R Z2695 u120 120)⟩,⟨⟨Z450,(R Z3964 u112 112),Z450,Z450⟩,Z1349,Z2161,(R u57 Z2915 57)⟩,⟨⟨(R u70 Z661 70),Z4051,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,Z2313,Z3257⟩,⟨⟨Z895,Z4117,Z895,Z895⟩,Z1722,(R u121 Z2525 121),Z3564⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,(R u71 Z1152 71),Z1979,(R Z2751 u125 125)⟩,⟨⟨Z480,Z3986,Z480,Z480⟩,Z1380,Z2207,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z720 71),Z4067,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1533 u96 96),Z2353,(R u64 Z3275 64)⟩,⟨⟨Z929,Z4133,Z929,Z929⟩,Z1752,Z2580,Z3602⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3916,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1235 57),Z2038,Z2786⟩,⟨⟨Z550,(R Z4019 u96 96),Z550,Z550⟩,Z1411,Z2232,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z806 1),Z4083,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1582 u96 96),Z2388,Z3335⟩,⟨⟨Z979,(R Z4149 u120 120),Z979,Z979⟩,Z1795,Z2627,Z3708⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3938,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1295,(R u121 Z2104 121),Z2843⟩,⟨⟨Z596,(R Z4035 u96 96),Z596,Z596⟩,Z1459,Z2265,(R u57 Z3112 57)⟩,⟨⟨Z858,(R Z4100 u96 96),Z858,Z858⟩,(R u65 Z1681 65),(R u64 Z2445 64),Z3433⟩,⟨⟨Z1035,Z4165,Z1035,Z1035⟩,Z1851,Z2658,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3823,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2700⟩,⟨⟨Z457,Z3970,Z457,Z457⟩,Z1359,(R Z2168 u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u70 Z670 70),(R Z4055 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1494,(R Z2326 u125 125),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z899,Z4121,Z899,Z899⟩,Z1731,(R u121 Z2532 121),Z3570⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,Z1170,(R u71 Z1994 71),Z2755⟩,⟨⟨Z493,Z3995,Z493,Z493⟩,Z1386,(R Z2219 u123 123),(R u57 Z2949 57)⟩,⟨⟨(R u71 Z727 71),Z4071,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1541,Z2363,(R u64 Z3280 64)⟩,⟨⟨Z937,Z4137,Z937,Z937⟩,Z1768,(R Z2589 u122 122),Z3641⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3923 u112 112),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1252 121),(R u57 Z2070 57),Z2797⟩,⟨⟨Z556,Z4023,Z556,Z556⟩,Z1421,Z2236,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1589,Z2395,Z3352⟩,⟨⟨Z986,Z4153,Z986,Z986⟩,Z1823,(R Z2644 u123 123),Z3715⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3946,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1301,Z2112,Z2849⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,Z1466,(R Z2275 u112 112),(R u57 Z3122 57)⟩,⟨⟨Z872,Z4104,Z872,Z872⟩,Z1687,Z2488,Z3462⟩,⟨Z1045,Z1869,Z2666,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,Z1884,Z2682⟩,⟨⟨Z425,(R Z3954 u96 96),Z425,Z425⟩,(R Z1319 u122 122),Z2140,(R u64 Z2861 64)⟩,⟨⟨(R Z628 u69 69),(R Z4044 u120 120),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1479 u125 125),Z2297,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z880,(R Z4109 u120 120),Z880,Z880⟩,Z1704,(R u57 Z2503 57),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2733⟩,⟨⟨Z468,Z3975,Z468,Z468⟩,(R Z1372 u123 123),Z2193,(R u57 Z2924 57)⟩,⟨⟨(R u70 Z679 70),Z4060,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,Z2333,(R u64 Z3268 64)⟩,⟨⟨Z907,Z4126,Z907,Z907⟩,Z1743,Z2564,Z3578⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3906,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1214 u96 96) u120 120),(R u71 Z2003 71),Z2760⟩,⟨⟨Z516,(R Z4007 u120 120),Z516,Z516⟩,Z1392,Z2224,(R u57 Z2955 57)⟩,⟨⟨Z746,Z4076,Z746,Z746⟩,Z1572,(R Z2377 u112 112),Z3317⟩,⟨⟨Z949,(R Z4142 u112 112),Z949,Z949⟩,Z1778,Z2614,Z3656⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3928,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),(R u57 Z2081 57),Z2808⟩,⟨⟨Z575,(R Z4028 u120 120),Z575,Z575⟩,Z1430,Z2252,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z835 65),(R Z4093 u96 96),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1640,Z2424,Z3376⟩,⟨⟨Z1002,(R Z4158 u120 120),Z1002,Z1002⟩,Z1837,Z2649,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1091 70),Z1892,Z2689⟩,⟨⟨Z437,Z3960,Z437,Z437⟩,Z1344,Z2150,(R u64 Z2873 64)⟩,⟨⟨(R u6 Z638 6),Z4048,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1483,Z2306,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z889,Z4114,Z889,Z889⟩,Z1716,(R u121 Z2519 121),Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1146 71),Z1958,(R Z2747 u125 125)⟩,⟨⟨Z474,Z3981,Z474,Z474⟩,Z1376,Z2198,(R u57 Z2929 57)⟩,⟨⟨(R u7 Z704 7),(R Z4064 u96 96),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1528 u96 96),Z2340,(R u64 Z3272 64)⟩,⟨⟨Z921,Z4130,Z921,Z921⟩,Z1748,Z2570,Z3593⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3913 u96 96),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1225 57),Z2017,Z2777⟩,⟨⟨Z525,Z4016,Z525,Z525⟩,Z1405,Z2228,(R u57 Z3002 57)⟩,⟨⟨Z792,Z4080,Z792,Z792⟩,Z1578,Z2382,Z3321⟩,⟨⟨Z975,(R Z4146 u112 112),Z975,Z975⟩,Z1786,Z2619,Z3688⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3933,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1291,(R u121 Z2098 121),Z2817⟩,⟨⟨Z579,Z4032,Z579,Z579⟩,Z1455,Z2259,(R u57 Z3106 57)⟩,⟨⟨Z849,(R Z4097 u96 96),Z849,Z849⟩,(R u65 Z1675 65),(R Z2432 u112 112),Z3385⟩,⟨⟨Z1022,(R Z4162 u120 120),Z1022,Z1022⟩,Z1848,Z2653,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3805,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1099 70),Z1905,(R Z2696 u120 120)⟩,⟨⟨Z451,Z3966,Z451,Z451⟩,Z1350,(R Z2164 u122 122),(R u57 Z2916 57)⟩,⟨⟨(R u70 Z664 70),Z4052,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2315,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z896,Z4118,Z896,Z896⟩,Z1724,(R u121 Z2528 121),Z3566⟩⟩,⟨⟨⟨Z161,Z3862,Z161,Z161⟩,(R u71 Z1153 71),(R u71 Z1988 71),(R Z2752 u125 125)⟩,⟨⟨Z481,(R Z3989 u96 96),Z481,Z481⟩,Z1381,Z2209,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z721 71),Z4068,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,Z2360,(R u64 Z3277 64)⟩,⟨⟨Z931,Z4134,Z931,Z931⟩,Z1754,Z2583,Z3609⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3918,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1246 121),(R (R Z2061 u112 112) u120 120),Z2787⟩,⟨⟨Z551,Z4020,Z551,Z551⟩,Z1415,Z2233,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z808 1),Z4085,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1583 u96 96),Z2389,Z3337⟩,⟨⟨Z980,Z4150,Z980,Z980⟩,Z1798,Z2639,Z3710⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3942,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1297,(R u121 Z2106 121),Z2845⟩,⟨⟨Z599,Z4036,Z599,Z599⟩,Z1460,Z2269,(R u57 Z3116 57)⟩,⟨⟨Z860,(R Z4101 u96 96),Z860,Z860⟩,(R u65 Z1682 65),(R u64 Z2449 64),Z3434⟩,⟨⟨Z1037,Z4166,Z1037,Z1037⟩,Z1852,Z2659,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3827,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1105,(R u70 Z1941 70),Z2721⟩,⟨⟨Z459,(R Z3971 u120 120),Z459,Z459⟩,Z1360,(R Z2169 u122 122),(R u57 Z2920 57)⟩,⟨⟨(R u70 Z673 70),Z4056,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1505,(R Z2327 u125 125),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z900,Z4122,Z900,Z900⟩,Z1733,Z2537,Z3572⟩⟩,⟨⟨⟨Z189,Z3881,Z189,Z189⟩,Z1174,(R u71 Z1997 71),Z2756⟩,⟨⟨Z503,(R Z3999 u112 112),Z503,Z503⟩,Z1387,(R Z2220 u123 123),(R u57 Z2950 57)⟩,⟨⟨(R u71 Z729 71),Z4072,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1545,Z2365,(R u64 Z3281 64)⟩,⟨⟨Z939,Z4138,Z939,Z939⟩,Z1773,(R Z2591 u122 122),Z3644⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3924 u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1255 121),(R u57 Z2072 57),(R Z2802 u120 120)⟩,⟨⟨Z561,(R Z4024 u112 112),Z561,Z561⟩,(R Z1422 u96 96),Z2238,Z3052⟩,⟨⟨(R u65 Z826 65),Z4089,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u64 Z1596 64),Z2406,Z3353⟩,⟨⟨Z992,(R Z4154 u120 120),Z992,Z992⟩,Z1824,(R Z2645 u123 123),Z3716⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3949,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1306,Z2117,Z2850⟩,⟨⟨Z619,(R Z4040 u112 112),Z619,Z619⟩,Z1468,Z2276,(R u57 Z3123 57)⟩,⟨⟨Z873,(R Z4105 u112 112),Z873,Z873⟩,Z1693,(R u57 Z2490 57),Z3477⟩,⟨Z1048,(R Z1874 u5 5),Z2675,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1063 6),Z1886,Z2683⟩,⟨⟨Z431,Z3955,Z431,Z431⟩,(R Z1320 u122 122),Z2141,Z2863⟩,⟨⟨(R Z630 u69 69),Z4045,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1480 u125 125),Z2299,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z882,Z4111,Z882,Z882⟩,Z1705,(R u57 Z2505 57),Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2736⟩,⟨⟨Z469,Z3976,Z469,Z469⟩,(R Z1373 u123 123),Z2194,(R u57 Z2925 57)⟩,⟨⟨Z686,Z4061,Z686,Z686⟩,Z1517,Z2334,(R u64 Z3269 64)⟩,⟨⟨Z911,Z4127,Z911,Z911⟩,Z1744,Z2565,Z3579⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3907,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1216,(R u71 Z2004 71),Z2764⟩,⟨⟨Z519,(R Z4008 u120 120),Z519,Z519⟩,Z1393,Z2225,(R u57 Z2956 57)⟩,⟨⟨Z749,(R Z4077 u96 96),Z749,Z749⟩,Z1573,(R Z2378 u112 112),Z3318⟩,⟨⟨Z950,(R (R Z4143 u112 112) u120 120),Z950,Z950⟩,Z1780,Z2615,Z3658⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3930,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1263,(R u57 Z2083 57),Z2809⟩,⟨⟨Z576,Z4029,Z576,Z576⟩,Z1450,Z2253,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z840,(R (R Z4094 u96 96) u112 112),Z840,Z840⟩,(R u1 Z1647 1),Z2425,Z3380⟩,⟨⟨Z1003,Z4159,Z1003,Z1003⟩,Z1839,Z2650,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1093 70),Z1895,Z2693⟩,⟨⟨Z440,Z3962,Z440,Z440⟩,Z1345,Z2154,Z2882⟩,⟨⟨(R u6 Z650 6),Z4049,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1484,Z2309,Z3211⟩,⟨⟨Z892,(R Z4115 u112 112),Z892,Z892⟩,Z1720,(R u121 Z2522 121),Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R Z2748 u125 125)⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,Z1377,Z2200,(R u121 Z2942 121)⟩,⟨⟨Z709,Z4065,Z709,Z709⟩,(R Z1529 u96 96),Z2341,(R u64 Z3273 64)⟩,⟨⟨Z926,Z4131,Z926,Z926⟩,Z1749,Z2571,Z3595⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3914 u96 96),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1226 57),Z2028,Z2784⟩,⟨⟨Z526,Z4017,Z526,Z526⟩,Z1409,Z2229,(R u57 Z3003 57)⟩,⟨⟨(R u1 Z795 1),Z4081,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1579,Z2383,Z3327⟩,⟨⟨Z976,Z4147,Z976,Z976⟩,Z1789,Z2623,Z3690⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3934,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1292,(R u121 Z2100 121),Z2818⟩,⟨⟨Z580,Z4033,Z580,Z580⟩,Z1456,Z2263,(R u57 Z3110 57)⟩,⟨⟨Z854,(R (R Z4098 u96 96) u120 120),Z854,Z854⟩,(R u65 Z1676 65),(R Z2433 u112 112),Z3412⟩,⟨⟨Z1032,(R Z4163 u120 120),Z1032,Z1032⟩,Z1849,Z2654,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3806,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1100 70),(R u6 Z1909 6),(R Z2698 u120 120)⟩,⟨⟨Z453,Z3967,Z453,Z453⟩,Z1353,(R Z2166 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u70 Z667 70),Z4053,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1492,(R Z2323 u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z897,(R Z4119 u120 120),Z897,Z897⟩,Z1725,(R u121 Z2529 121),Z3568⟩⟩,⟨⟨⟨Z163,Z3866,Z163,Z163⟩,(R u71 Z1155 71),(R u71 Z1991 71),Z2753⟩,⟨⟨Z484,(R Z3990 u96 96),Z484,Z484⟩,Z1382,Z2214,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z723 71),(R Z4069 u112 112),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1535,Z2361,(R u64 Z3278 64)⟩,⟨⟨Z933,Z4135,Z933,Z933⟩,Z1760,Z2586,Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3920,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1249 121),Z2064,Z2788⟩,⟨⟨Z552,Z4021,Z552,Z552⟩,Z1416,Z2234,(R u57 Z3013 57)⟩,⟨⟨Z814,(R Z4086 u120 120),Z814,Z814⟩,(R Z1584 u96 96),Z2393,Z3339⟩,⟨⟨Z981,Z4151,Z981,Z981⟩,Z1799,(R Z2641 u123 123),Z3712⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3943,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1298,(R u121 Z2107 121),Z2846⟩,⟨⟨Z612,Z4037,Z612,Z612⟩,Z1462,(R Z2271 u112 112),(R u57 Z3117 57)⟩,⟨⟨Z863,Z4102,Z863,Z863⟩,(R u65 Z1684 65),Z2450,Z3437⟩,⟨⟨Z1039,Z4167,Z1039,Z1039⟩,Z1860,Z2660,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3830,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1110,(R u70 Z1944 70),Z2722⟩,⟨⟨Z460,(R Z3972 u120 120),Z460,Z460⟩,Z1365,Z2170,(R u57 Z2921 57)⟩,⟨⟨(R u70 Z674 70),Z4057,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,(R Z2328 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z902,Z4123,Z902,Z902⟩,Z1736,Z2541,Z3574⟩⟩,⟨⟨⟨Z190,Z3883,Z190,Z190⟩,Z1176,(R u71 Z1999 71),Z2757⟩,⟨⟨Z504,(R Z4000 u112 112),Z504,Z504⟩,Z1388,(R Z2221 u123 123),(R u57 Z2951 57)⟩,⟨⟨(R u71 Z730 71),(R Z4073 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1546,Z2372,(R u64 Z3282 64)⟩,⟨⟨Z942,Z4139,Z942,Z942⟩,Z1774,(R Z2592 u122 122),Z3652⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3925,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1257 121),(R u57 Z2074 57),(R Z2803 u120 120)⟩,⟨⟨Z563,Z4025,Z563,Z563⟩,(R Z1426 u96 96),Z2241,Z3076⟩,⟨⟨(R u65 Z828 65),(R Z4090 u96 96),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u64 Z1597 64),Z2419,Z3372⟩,⟨⟨Z998,Z4155,Z998,Z998⟩,Z1825,(R Z2646 u123 123),Z3718⟩⟩,⟨⟨⟨Z417,Z3950,Z417,Z417⟩,Z1312,Z2135,(R Z2855 u120 120)⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,(R Z1476 u125 125),Z2285,(R u57 Z3124 57)⟩,⟨⟨Z875,Z4106,Z875,Z875⟩,Z1695,(R u57 Z2493 57),Z3483⟩,⟨(R Z1051 u69 69),(R Z1875 u5 5),Z2676,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1071 6),Z1889,Z2687⟩,⟨⟨Z433,Z3956,Z433,Z433⟩,(R Z1321 u122 122),Z2145,(R u64 Z2867 64)⟩,⟨⟨(R Z631 u69 69),Z4046,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1481,Z2303,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z884,Z4112,Z884,Z884⟩,Z1707,(R u57 Z2506 57),Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1142 71),(R u70 Z1951 70),Z2738⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,(R Z1374 u123 123),Z2195,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z695 7),Z4062,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1525,Z2335,(R u64 Z3270 64)⟩,⟨⟨Z913,(R Z4128 u120 120),Z913,Z913⟩,Z1745,Z2567,Z3589⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3910,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1220 57),Z2005,Z2765⟩,⟨⟨Z521,Z4011,Z521,Z521⟩,Z1403,Z2226,(R u57 Z3000 57)⟩,⟨⟨Z758,Z4078,Z758,Z758⟩,Z1575,(R Z2379 u112 112),Z3319⟩,⟨⟨Z951,(R Z4144 u112 112),Z951,Z951⟩,Z1783,Z2616,Z3661⟩⟩,⟨⟨⟨Z368,(R Z3931 u120 120),Z368,Z368⟩,Z1269,(R u121 Z2093 121),Z2810⟩,⟨⟨Z577,Z4030,Z577,Z577⟩,Z1451,Z2257,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z845,(R Z4095 u96 96),Z845,Z845⟩,(R u65 Z1670 65),Z2427,Z3382⟩,⟨⟨Z1013,Z4160,Z1013,Z1013⟩,Z1841,Z2651,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3801,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1095 70),(R Z1900 u69 69),(R Z2694 u120 120)⟩,⟨⟨Z442,(R Z3963 u112 112),Z442,Z442⟩,Z1346,Z2156,(R u57 Z2914 57)⟩,⟨⟨(R u6 Z651 6),(R Z4050 u96 96),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1486,Z2311,Z3237⟩,⟨⟨Z894,Z4116,Z894,Z894⟩,Z1721,(R u121 Z2523 121),Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨Z478,Z3985,Z478,Z478⟩,Z1378,Z2201,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z717 71),Z4066,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1530 u96 96),Z2342,(R u64 Z3274 64)⟩,⟨⟨Z928,(R Z4132 u112 112),Z928,Z928⟩,Z1751,Z2579,Z3598⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3915,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1229 57),Z2034,Z2785⟩,⟨⟨Z527,Z4018,Z527,Z527⟩,Z1410,Z2230,(R u57 Z3010 57)⟩,⟨⟨(R u1 Z798 1),(R Z4082 u112 112),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1581 u96 96),Z2385,Z3331⟩,⟨⟨Z977,Z4148,Z977,Z977⟩,Z1794,Z2626,Z3707⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3936,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1293,(R u121 Z2102 121),Z2819⟩,⟨⟨Z590,Z4034,Z590,Z590⟩,Z1457,Z2264,(R u57 Z3111 57)⟩,⟨⟨Z856,(R Z4099 u96 96),Z856,Z856⟩,(R u65 Z1679 65),(R u64 Z2443 64),Z3432⟩,⟨⟨Z1034,(R Z4164 u120 120),Z1034,Z1034⟩,Z1850,Z2657,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3817,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1102 70),(R u70 Z1938 70),(R Z2699 u120 120)⟩,⟨⟨Z454,Z3968,Z454,Z454⟩,Z1354,(R Z2167 u122 122),(R u57 Z2918 57)⟩,⟨⟨(R u70 Z668 70),Z4054,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1493,(R Z2325 u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z898,Z4120,Z898,Z898⟩,Z1727,(R u121 Z2531 121),Z3569⟩⟩,⟨⟨⟨Z164,Z3868,Z164,Z164⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2754⟩,⟨⟨Z490,Z3991,Z490,Z490⟩,Z1383,(R Z2217 u123 123),(R u57 Z2948 57)⟩,⟨⟨(R u71 Z726 71),Z4070,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1537,Z2362,(R u64 Z3279 64)⟩,⟨⟨Z935,(R Z4136 u120 120),Z935,Z935⟩,Z1763,(R Z2588 u122 122),Z3620⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3922,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1251 121),(R u57 Z2067 57),Z2796⟩,⟨⟨Z553,Z4022,Z553,Z553⟩,Z1417,Z2235,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1585 u96 96),Z2394,Z3341⟩,⟨⟨Z985,Z4152,Z985,Z985⟩,Z1820,(R Z2642 u123 123),Z3713⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3945,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1300,(R u121 Z2109 121),Z2847⟩,⟨⟨Z616,Z4038,Z616,Z616⟩,Z1465,(R Z2274 u112 112),(R u57 Z3118 57)⟩,⟨⟨Z868,Z4103,Z868,Z868⟩,(R u65 Z1685 65),Z2457,Z3439⟩,⟨Z1041,Z1866,Z2663,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3833,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1113 7),(R u70 Z1946 70),Z2729⟩,⟨⟨Z463,Z3973,Z463,Z463⟩,(R Z1370 u123 123),Z2190,(R u57 Z2922 57)⟩,⟨⟨(R u70 Z676 70),Z4058,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,Z2329,(R u64 Z3265 64)⟩,⟨⟨Z903,(R Z4124 u112 112),Z903,Z903⟩,Z1741,Z2562,Z3575⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,(R u71 Z2000 71),Z2758⟩,⟨⟨Z506,Z4001,Z506,Z506⟩,Z1389,(R Z2222 u123 123),(R u57 Z2952 57)⟩,⟨⟨(R u71 Z732 71),Z4074,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1558,Z2374,(R u64 Z3283 64)⟩,⟨⟨Z945,(R Z4140 u112 112),Z945,Z945⟩,Z1775,(R Z2593 u122 122),Z3653⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3926,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1258 121),(R u57 Z2076 57),Z2806⟩,⟨⟨Z567,Z4026,Z567,Z567⟩,(R Z1427 u96 96),Z2242,Z3098⟩,⟨⟨(R u65 Z830 65),(R Z4091 u96 96),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u64 Z1602 64),Z2420,Z3373⟩,⟨⟨Z1000,Z4156,Z1000,Z1000⟩,Z1828,Z2647,Z3719⟩⟩,⟨⟨⟨Z421,Z3952,Z421,Z421⟩,(R Z1317 u122 122),Z2137,(R Z2856 u120 120)⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,(R Z1477 u125 125),Z2291,Z3158⟩,⟨⟨Z876,Z4107,Z876,Z876⟩,Z1696,(R u57 Z2499 57),Z3491⟩,⟨(R Z1053 u69 69),Z1880,Z2677,Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866901 ok1866901)
