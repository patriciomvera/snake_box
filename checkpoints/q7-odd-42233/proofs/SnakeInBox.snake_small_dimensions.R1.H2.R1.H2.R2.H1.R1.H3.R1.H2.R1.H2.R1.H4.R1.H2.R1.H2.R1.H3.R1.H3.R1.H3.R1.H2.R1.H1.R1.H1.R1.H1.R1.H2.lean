import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1496338 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3195139) (lf 286727) (lf 286727)) (node (lf 102815948431523) (lf 1187926) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 127558718357668)) (node (node (lf 927837191354318982) (lf 3473719) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 91882494649641645491191824) (lf 138550545711156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 6241394717) (lf 3391851) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023577) (lf 15301640278) (lf 66524816023577) (lf 66524816023577)) (lf 5839069209) (lf 9372022478413690945710)) (node (node (lf 88253503491431971867082756) (lf 15301640197) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956087) (lf 9298154428528259072156) (lf 14020102025498824900700))) (node (node (node (lf 73733) (lf 3293453) (lf 73733) (lf 73733)) (node (lf 4094042157) (lf 17046683665) (lf 4094042157) (lf 4094042157)) (lf 44535120453701) (lf 1908841)) (node (node (lf 84672462880915) (lf 3457347) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959857203) (lf 105565599039546) (lf 3959857203) (lf 3959857203)) (lf 62128917192783) (lf 68726792429613)) (node (node (lf 4228128799) (lf 3539315) (lf 4228128799) (lf 4228128799)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (lf 52233044189211) (lf 132507192107217)) (node (node (lf 30239321546787) (lf 11274616839) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866551) (lf 123710025195679) (lf 1720445434923434078))) (node (node (node (lf 1630343) (lf 3277083) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 16643981336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 30238650343447) (lf 3490135) (lf 30238650343447) (lf 30238650343447)) (node (lf 101167217803412) (lf 119859653066816) (lf 101167217803412) (lf 101167217803412)) (lf 5839151171) (lf 139104127590605)) (node (node (lf 8191210140627843104918) (lf 3539325) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723839311925) (lf 139653412798566) (lf 68723839311925) (lf 68723839311925)) (lf 1810525) (lf 958515)) (node (node (lf 8486322021408760414342) (lf 15033171975) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 141300197744829) (lf 141302345490593) (lf 70927023808625))) (node (node (node (lf 385041) (lf 3162411) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 136350717116456) (lf 11745452199) (lf 11745452199)) (lf 14027432139) (lf 1925227)) (node (node (lf 50031738707987) (lf 3514795) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339772813337) (lf 16107044936) (lf 31339772813337) (lf 31339772813337)) (lf 14295793812) (lf 69826438324327)) (node (node (lf 2886000675) (lf 12080685108) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 123709890978005) (lf 2040039)) (node (node (lf 128104984289447) (lf 196625) (lf 128104984289447) (lf 128104984289447)) (lf 6644359235) (lf 7181459523) (lf 141304359002361)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204361715875) (lf 15033573472) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172895966150788) (lf 61029942616163)) (node (node (lf 401425) (lf 3440955) (lf 401425) (lf 401425)) (node (lf 106114751783081) (lf 12214403126) (lf 106114751783081) (lf 106114751783081)) (lf 100949364644900102929465414) (lf 62129722712165)) (node (node (lf 10805813403) (lf 3309933) (lf 10805813403) (lf 10805813403)) (node (lf 136902151184565) (lf 16643981398) (lf 136902151184565) (lf 136902151184565)) (lf 6510256153) (lf 62129856946225)) (node (node (lf 125905424130211) (lf 15704342533) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 69825498701915) (lf 141304224653533))) (node (node (node (lf 1122437) (lf 3244303) (lf 1122437) (lf 1122437)) (node (lf 7315365933) (lf 12214255640) (lf 7315365933) (lf 7315365933)) (lf 4899512329) (lf 62129454243913)) (node (node (lf 29139004497941) (lf 3342663) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405347) (lf 119859250413626) (lf 3691405347) (lf 3691405347)) (lf 101553310987325458780586000) (lf 132507057873101)) (node (node (lf 6375596059) (lf 3424633) (lf 6375596059) (lf 6375596059)) (node (lf 103366643761306) (lf 138553498501216) (lf 103366643761306) (lf 103366643761306)) (lf 12765570287955625001034) (lf 132507057856721)) (node (node (lf 56628540153895) (lf 12214255623) (lf 56628540153895) (lf 56628540153895)) (lf 9371810785588751548574) (lf 1144036915530023070) (lf 14093889002892771967038))) (node (node (node (lf 368669) (lf 3293473) (lf 368669) (lf 368669)) (node (lf 4228259887) (lf 100066832859176) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 136905372803303)) (node (node (lf 84023517438318590189256710) (lf 3293529) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796951) (lf 128655746220096) (lf 31339772796951) (lf 31339772796951)) (lf 102157552558725185994768402) (lf 8855504637150434525356)) (node (node (lf 53330676293657) (lf 3441023) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919622172) (lf 139653681234026) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 51133398294605) (lf 1666395640378834994)) (node (node (lf 26940786663461) (lf 15435874311) (lf 26940786663461) (lf 26940786663461)) (lf 106115557105825) (lf 1013431976714698912) (lf 70927023743041))) (node (node (node (lf 385055) (lf 3309867) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 102266661453876) (lf 16040452263) (lf 16040452263)) (lf 14027432133) (lf 61030076801067)) (node (node (lf 120407060603027) (lf 3375461) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023607) (lf 14227783764) (lf 66524816023607) (lf 66524816023607)) (lf 6376054855) (lf 69826438291535)) (node (node (lf 11208532131) (lf 12885426181) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 121510733455565) (lf 1892535)) (node (node (lf 8560118005452542083208) (lf 12080021521) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 59930162520101) (lf 141304224751809)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1053937981860438178) (lf 15436226662) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47834058006599) (lf 13208364209916567371814)) (node (node (lf 1712273) (lf 3277119) (lf 1712273) (lf 1712273)) (node (lf 132503030833321) (lf 123157516910646) (lf 132503030833321) (lf 132503030833321)) (lf 14966972619) (lf 68726792478821)) (node (node (lf 10805813397) (lf 3408241) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 125358956118106) (lf 1531963) (lf 1531963)) (lf 6510157849) (lf 62129722499121)) (node (node (lf 125905692598437) (lf 16643981317) (lf 125905692598437) (lf 125905692598437)) (lf 96114251527134608856825886) (lf 69825364451415) (lf 140754468700348))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 12684992683) (lf 14227767320) (lf 12684992683) (lf 12684992683)) (lf 58829979623499) (lf 66528037642341)) (node (node (lf 99516339626131) (lf 3457359) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 128655343566906) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1008921229322190992) (lf 130307900350637)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311931) (lf 131956697071716) (lf 68723839311931) (lf 68723839311931)) (lf 122610379350171) (lf 141303419314353)) (node (node (lf 88859811120685952352403462) (lf 12886007872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1581121) (lf 6510338129) (lf 17114718399))) (node (node (node (lf 1286289) (lf 3309861) (lf 1286289) (lf 1286289)) (node (lf 7449468971) (lf 116559507521576) (lf 7449468971) (lf 7449468971)) (lf 5436448843) (lf 132506789388457)) (node (node (lf 13745439023113) (lf 3490139) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579666835849238) (lf 139650862661696) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 46734814781461) (lf 1957999)) (node (node (lf 123708011454623) (lf 1105925) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472891) (lf 138555109113976) (lf 139101174472891) (lf 139101174472891)) (lf 53332555767885) (lf 8121131061)) (node (node (lf 57727649128485) (lf 16107044871) (lf 57727649128485) (lf 57727649128485)) (lf 9445602264933595545760) (lf 1153045214430625952) (lf 70926889590849))) (node (node (node (lf 1302673) (lf 3375413) (lf 1302673) (lf 1302673)) (node (lf 35737416622121) (lf 12080300084) (lf 35737416622121) (lf 35737416622121)) (lf 15906480325) (lf 13355938164705535279146)) (node (node (lf 120409073868947) (lf 3539301) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953542185) (lf 126458065109076) (lf 35737953542185) (lf 35737953542185)) (lf 6510272597) (lf 132507192090831)) (node (node (lf 1351717) (lf 14227767301) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 139103053766813) (lf 17249018089)) (node (node (lf 32438613270563) (lf 12482723857) (lf 32438613270563) (lf 32438613270563)) (lf 55530505183301) (lf 107598678058756990325784612) (lf 141303956250849)))) (node (node (node (node (lf 1597587) (lf 3178765) (lf 1597587) (lf 1597587)) (node (lf 3288703019) (lf 16107315312) (lf 3288703019) (lf 3288703019)) (lf 56630687948871) (lf 131407277777063)) (node (node (lf 5570207763) (lf 3440961) (lf 5570207763) (lf 5570207763)) (node (lf 8855234388183685070992) (lf 131953610063926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16040845519) (lf 62129722662989)) (node (node (lf 14832345237) (lf 3359091) (lf 14832345237) (lf 14832345237)) (node (lf 11584825526706189451290) (lf 136354072559706) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12691900401952093700120) (lf 111225898279995991730552880)) (node (node (lf 8412490009117514285188) (lf 17046741118) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117051) (lf 69825364418591) (lf 70927023726687))) (node (node (node (lf 581639) (lf 3293463) (lf 581639) (lf 581639)) (node (lf 15906250925) (lf 15301640216) (lf 15906250925) (lf 15906250925)) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 810733704834072708) (lf 3227987) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (lf 6107603027) (lf 132507057823949)) (node (node (lf 14966579355) (lf 3416479) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860077) (lf 128658296356966) (lf 68723570860077) (lf 68723570860077)) (lf 122060556427418) (lf 9445818464107209818288)) (node (node (lf 100617059360931) (lf 14228185172) (lf 100617059360931) (lf 100617059360931)) (lf 96718788228421268288241712) (lf 123710025212113) (lf 70927023841401))) (node (node (node (lf 1679517) (lf 3408169) (lf 1679517) (lf 1679517)) (node (lf 11879702699) (lf 125355600674856) (lf 11879702699) (lf 11879702699)) (lf 6241787981) (lf 1080992019110461608)) (node (node (lf 3825410069) (lf 3318163) (lf 3825410069) (lf 3825410069)) (node (lf 855785096552431766) (lf 15033172040) (lf 855785096552431766) (lf 855785096552431766)) (lf 102762974726246480931749908) (lf 62129856897103)) (node (node (lf 1335331) (lf 1089560) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 68725987057693) (lf 7852564565)) (node (node (lf 89464347826474012186542088) (lf 16912449543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4765294659) (lf 6778806307) (lf 70926621089889))) (node (node (node (lf 1695879) (lf 3522869) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 126455917625396) (lf 62126769446957) (lf 62126769446957)) (lf 5436465227) (lf 130307900137643)) (node (node (lf 2214830107) (lf 3457383) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 138552693194836) (lf 66524279119913) (lf 66524279119913)) (lf 6510272585) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 14630469637) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 139103322218701) (lf 140754200363192)) (node (node (lf 10994520702001000833058) (lf 1187912) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681079912863791333380) (lf 128108474179749) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 129204227498147) (lf 14630469649) (lf 129204227498147) (lf 129204227498147)) (lf 954875284410613892) (lf 129757741613220)) (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (node (lf 97318524526761) (lf 139650057355316) (lf 97318524526761) (lf 97318524526761)) (lf 6375989319) (lf 129758144315562)) (node (node (lf 4093878293) (lf 3441003) (lf 4093878293) (lf 4093878293)) (node (lf 106115288719541) (lf 15435874390) (lf 106115288719541) (lf 106115288719541)) (lf 8120885273) (lf 1974385)) (node (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956079) (lf 9298167940976408625308) (lf 14020102025498824900668))) (node (node (node (lf 172037) (lf 3326221) (lf 172037) (lf 172037)) (node (lf 7315267629) (lf 17046839422) (lf 7315267629) (lf 7315267629)) (lf 40136939708425) (lf 62129454243941)) (node (node (lf 1220629) (lf 3178821) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 12482838586) (lf 3557187619) (lf 3557187619)) (lf 62127843418185) (lf 110016382146554406048989228)) (node (node (lf 6375612447) (lf 3252619) (lf 6375612447) (lf 6375612447)) (node (lf 104466222637226) (lf 128657893703776) (lf 104466222637226) (lf 104466222637226)) (lf 51133398278171) (lf 132507192074449)) (node (node (lf 56627600613411) (lf 11275395112) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 140202699612367) (lf 1720445434923434046))) (node (node (node (lf 40134926082057) (lf 3293467) (lf 40134926082057) (lf 40134926082057)) (node (lf 1433647) (lf 16912449560) (lf 1433647) (lf 1433647)) (lf 129207314784459) (lf 132506789404901)) (node (node (lf 47832447000599) (lf 3539287) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366241058964) (lf 123158187999296) (lf 103366241058964) (lf 103366241058964)) (lf 5839151123) (lf 139104127590573)) (node (node (lf 1318945) (lf 3359103) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 131957099724906) (lf 68723839311901) (lf 68723839311901)) (lf 53332555817045) (lf 811091)) (node (node (lf 8486322024707362447494) (lf 15033491552) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691323553) (lf 141302345474257) (lf 70927023808609))) (node (node (node (lf 647185) (lf 3195179) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 138549740404776) (lf 12819226795) (lf 12819226795)) (lf 13758980293) (lf 61030211084331)) (node (node (lf 10404368998033204142098) (lf 3162467) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136309) (lf 16643981384) (lf 66524279136309) (lf 66524279136309)) (lf 120960574849172) (lf 61030076833839)) (node (node (lf 3422871587) (lf 12214255621) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 123709890977997) (lf 2039991)) (node (node (lf 128104984289445) (lf 1187864) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 7181459491) (lf 141304358904033)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 129205167055019) (lf 15301640209) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964839556) (lf 61029808365607)) (node (node (lf 663569) (lf 3506491) (lf 663569) (lf 663569)) (node (lf 132503030849705) (lf 116560447045686) (lf 132503030849705) (lf 132503030849705)) (lf 14027448523) (lf 68727060930667)) (node (node (lf 10537361557) (lf 3342701) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280873) (lf 16912449622) (lf 136901614280873) (lf 136901614280873)) (lf 8120868937) (lf 62129856913489)) (node (node (lf 125905692565667) (lf 15704563818) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 69825498701911) (lf 139104127525053))) (node (node (node (lf 1220741) (lf 3260687) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 12482723864) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1663051) (lf 62129454243881)) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691405331) (lf 123157785346106) (lf 3691405331) (lf 3691405331)) (lf 101553901283135817486237712) (lf 132507057873069)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (node (lf 104466155389082) (lf 139653010145376) (lf 104466155389082) (lf 104466155389082)) (lf 12765570287955625000986) (lf 141303419347153)) (node (node (lf 56628540137507) (lf 12214919222) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751483038) (lf 1843297) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3457315) (lf 630813) (lf 630813)) (node (lf 7449485359) (lf 102265856147496) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 132506789404841)) (node (node (lf 100065692762246) (lf 3359067) (lf 100065692762246) (lf 100065692762246)) (node (lf 11437260579666835947558) (lf 131954281152576) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1744981) (lf 9298240007368015970476)) (node (node (lf 87045020344130017658339344) (lf 3473791) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557187765) (lf 136355548954736) (lf 106115557187765) (lf 106115557187765)) (lf 68725718605909) (lf 8389599349)) (node (node (lf 31338833174565) (lf 15436144742) (lf 31338833174565) (lf 31338833174565)) (lf 141300197728417) (lf 1153045214564941984) (lf 70927023611969))) (node (node (node (lf 647199) (lf 3522861) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (lf 14832771277) (lf 58830516477995)) (node (node (lf 120409073885339) (lf 3391845) (lf 120409073885339) (lf 120409073885339)) (node (lf 31339772715033) (lf 119860995244116) (lf 31339772715033) (lf 31339772715033)) (lf 5839052823) (lf 69826438291503)) (node (node (lf 11476967587) (lf 12885991488) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 139103053766869) (lf 139654621610166)) (node (node (lf 8560118009301034123400) (lf 12080783412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 111063963566275) (lf 107598678076773038304280644) (lf 141304224686305)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 1053944578930204834) (lf 15704342545) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630151028807) (lf 13208337187768711561254)) (node (node (lf 1204243) (lf 3350935) (lf 1204243) (lf 1204243)) (node (lf 132504104607917) (lf 125356540198966) (lf 132504104607917) (lf 132504104607917)) (lf 16040714443) (lf 68726792478797)) (node (node (lf 12684894365) (lf 3441009) (lf 12684894365) (lf 12684894365)) (node (lf 34638710399019) (lf 126458467762266) (lf 34638710399019) (lf 34638710399019)) (lf 8120967193) (lf 111225898279995991999184976)) (node (node (lf 125906229469349) (lf 16644087928) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405495) (lf 69825364451407) (lf 1153060608667254972))) (node (node (node (lf 73735) (lf 3195157) (lf 73735) (lf 73735)) (node (lf 15906218155) (lf 704536) (lf 15906218155) (lf 15906218155)) (lf 50033081278531) (lf 62129454227529)) (node (node (lf 117108525670547) (lf 3178833) (lf 117108525670547) (lf 117108525670547)) (node (lf 93091568007182266614972436) (lf 131953878499386) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1080978823360118928) (lf 139104127639757)) (node (node (lf 12819112095) (lf 3219847) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504365) (lf 136354743648356) (lf 33539064504365) (lf 33539064504365)) (lf 121510733373595) (lf 132506789224625)) (node (node (lf 96218610196643) (lf 589831) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260913) (lf 6510338081) (lf 17114587327))) (node (node (node (lf 1679505) (lf 3211559) (lf 1679505) (lf 1679505)) (node (lf 4228243495) (lf 11274993704) (lf 4228243495) (lf 4228243495)) (lf 5167996997) (lf 136904835899561)) (node (node (lf 1677910037) (lf 3178845) (lf 1677910037) (lf 1677910037)) (node (lf 11437260579116744491030) (lf 14227767368) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241820741) (lf 62129856929895)) (node (node (lf 123708011454621) (lf 1089543) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665325) (lf 139654620758136) (lf 103916399665325) (lf 103916399665325)) (lf 68725987057749) (lf 8389566565)) (node (node (lf 57728185999397) (lf 16107233392) (lf 57728185999397) (lf 57728185999397)) (lf 9445602264933595480224) (lf 6913040483) (lf 70926889525345))) (node (node (node (lf 1695889) (lf 3391797) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 119858847760436) (lf 62125695688745) (lf 62125695688745)) (lf 15906611405) (lf 13355938164155175485482)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953542169) (lf 128657088397396) (lf 35737953542169) (lf 35737953542169)) (lf 5839167561) (lf 132507192090799)) (node (node (lf 29139809902627) (lf 14228168788) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 123709890928845) (lf 17249018041)) (node (node (lf 58827831877675) (lf 12483436602) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 107598678076773038304034852) (lf 141303956250817)))) (node (node (node (node (lf 1597603) (lf 3195149) (lf 1597603) (lf 1597603)) (node (lf 3020251173) (lf 16643981329) (lf 3020251173) (lf 3020251173)) (lf 98530627489893313900199942) (lf 15638257831)) (node (node (lf 1812127763) (lf 3473729) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497287824) (lf 136351656640566) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8781650092566125297862) (lf 68727060930637)) (node (node (lf 14832607389) (lf 3391859) (lf 14832607389) (lf 14832607389)) (node (lf 11584834533905444192282) (lf 138553095848026) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12691900407449786056728) (lf 111225898279994892218925104)) (node (node (lf 8412526037914533249156) (lf 1105937) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691372719) (lf 105784551419033653416149022) (lf 70927023726655))) (node (node (node (lf 1122439) (lf 3162395) (lf 1122439) (lf 1122439)) (node (lf 12684992677) (lf 15435874328) (lf 12684992677) (lf 12684992677)) (lf 12175328513094859710530) (lf 66528037642313)) (node (node (lf 954848892909928580) (lf 3424597) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103915996881045) (lf 12885491776) (lf 103915996881045) (lf 103915996881045)) (lf 5704933443) (lf 132507057823917)) (node (node (lf 12819095703) (lf 3441021) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860061) (lf 131956831289446) (lf 68723570860061) (lf 68723570860061)) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 127005338427555) (lf 704519) (lf 127005338427555) (lf 127005338427555)) (lf 96718788228421268288241696) (lf 141302345490653) (lf 70927023841393))) (node (node (node (lf 1679533) (lf 3424553) (lf 1679533) (lf 1679533)) (node (lf 11879702695) (lf 126455112319016) (lf 11879702695) (lf 11879702695)) (lf 6241755205) (lf 1117020816129425576)) (node (node (lf 1269787) (lf 3342687) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 15301640264) (lf 1515577) (lf 1515577)) (lf 121510330671253) (lf 62129856897071)) (node (node (lf 2617548835) (lf 11274616837) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 68725718556749) (lf 7852564533)) (node (node (lf 89464347826477860678582280) (lf 16912539772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033730115) (lf 7181492323) (lf 70926621089857))) (node (node (node (lf 1433759) (lf 3359031) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 128654940913716) (lf 62126769446953) (lf 62126769446953)) (lf 5436465223) (lf 131407411765419)) (node (node (lf 1946378261) (lf 3506535) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 139652204838996) (lf 66524279119897) (lf 66524279119897)) (lf 8120967255) (lf 9372026984762366017742)) (node (node (lf 55528357437477) (lf 14630821978) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 139103322218653) (lf 2072701)) (node (node (lf 10994736874783114616866) (lf 14227767313) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 130307497435301) (lf 9482770504547611443392))))) (node (node (node (node (node (lf 286739) (lf 3227907) (lf 286739) (lf 286739)) (node (lf 129205167038635) (lf 14630920282) (lf 129205167038635) (lf 129205167038635)) (lf 1026932878448541828) (lf 1062977070777794724)) (node (node (lf 139273) (lf 3359035) (lf 139273) (lf 139273)) (node (lf 106114751783085) (lf 102266795671606) (lf 106114751783085) (lf 106114751783085)) (lf 7449731143) (lf 130857655943338)) (node (node (lf 6241361941) (lf 3457387) (lf 6241361941) (lf 6241361941)) (node (lf 136902151184567) (lf 15704342614) (lf 136902151184567) (lf 136902151184567)) (lf 6510256201) (lf 62129856946281)) (node (node (lf 95119098552483) (lf 15435874309) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 1826911) (lf 14020102025498824769596))) (node (node (node (lf 303109) (lf 3162383) (lf 303109) (lf 303109)) (node (lf 4094009381) (lf 11274616856) (lf 4094009381) (lf 4094009381)) (lf 5436416071) (lf 57731273498697)) (node (node (lf 29138736029715) (lf 3195205) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187603) (lf 116560715481146) (lf 3557187603) (lf 3557187603)) (lf 62128917192781) (lf 132507057873125)) (node (node (lf 2080595991) (lf 3375481) (lf 2080595991) (lf 2080595991)) (node (lf 104466222637210) (lf 131956428636256) (lf 104466222637210) (lf 104466222637210)) (lf 52232909905995) (lf 132507192074417)) (node (node (lf 30239724216359) (lf 12080021511) (lf 30239724216359) (lf 30239724216359)) (lf 7084410014100092207262) (lf 140202699612319) (lf 1720445434923302974))) (node (node (node (lf 79791760533807327459983364) (lf 3178785) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288719403) (lf 17046683672) (lf 3288719403) (lf 3288719403)) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 47832446984211) (lf 3178841) (lf 47832446984211) (lf 47832446984211)) (node (lf 846777897163456660) (lf 125357211287616) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107586627) (lf 9298240007368016167116)) (node (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810925) (lf 136355146301546) (lf 68723570810925) (lf 68723570810925)) (lf 68725987057755) (lf 811059)) (node (node (lf 8486322024707295297670) (lf 15301640199) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744817) (lf 123709890896033) (lf 70927023808577))) (node (node (node (lf 385031) (lf 3244331) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 139649252048936) (lf 16040452267) (lf 16040452267)) (lf 14832738507) (lf 59930565173291)) (node (node (lf 87421711769747) (lf 3195235) (lf 87421711769747) (lf 87421711769747)) (node (lf 35737953558569) (lf 16912449608) (lf 35737953558569) (lf 35737953558569)) (lf 120960574849172) (lf 69826438324303)) (node (node (lf 6644129827) (lf 12214902838) (lf 6644129827) (lf 6644129827)) (lf 139101174472861) (lf 139103322218715) (lf 2089191)) (node (node (lf 6789194545579406164104) (lf 11274616849) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97322144410151951708749891) (lf 106993846205060452603936802) (lf 141304224751857)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 129205167022243) (lf 15302008932) (lf 129205167022243) (lf 129205167022243)) (lf 43435608825923) (lf 56631493189671)) (node (node (lf 1319057) (lf 3522875) (lf 1319057) (lf 1319057)) (node (lf 132504104607919) (lf 12214517814) (lf 132504104607919) (lf 132504104607919)) (lf 14966989007) (lf 62129722712141)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184553) (lf 17046683734) (lf 136902151184553) (lf 136902151184553)) (lf 5704851481) (lf 70926084202545)) (node (node (lf 125906229436579) (lf 16107044869) (lf 125906229436579) (lf 125906229436579)) (lf 69823216672815) (lf 69825498701903) (lf 140754468831452))) (node (node (node (lf 1351813) (lf 3293455) (lf 1351813) (lf 1351813)) (node (lf 11879686315) (lf 12885426200) (lf 11879686315) (lf 11879686315)) (lf 50032947060803) (lf 66527500754985)) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 125356808634426) (lf 1482805) (lf 1482805)) (lf 132506252353743) (lf 139104127639781)) (node (node (lf 6375596055) (lf 3473785) (lf 6375596055) (lf 6375596055)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (lf 12765570287405265141786) (lf 132507057660081)) (node (node (lf 56628540203047) (lf 12482723847) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588483047582) (lf 6510338141) (lf 17249067231))) (node (node (node (lf 630829) (lf 3178789) (lf 630829) (lf 630829)) (node (lf 3154468903) (lf 105564391079976) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 136904835915945)) (node (node (lf 100066162565254) (lf 3391835) (lf 100066162565254) (lf 100066162565254)) (node (lf 11437260579666835947542) (lf 136352327729216) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5704933397) (lf 9298226494919463764140)) (node (node (lf 87046200935750735069642768) (lf 3506559) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115557187757) (lf 138554572243056) (lf 106115557187757) (lf 106115557187757)) (lf 68725718605901) (lf 8121131109)) (node (node (lf 57727112241189) (lf 15704342535) (lf 57727112241189) (lf 57727112241189)) (lf 7121298999747529801888) (lf 9445746397716005126304) (lf 70926889590897))) (node (node (node (lf 647215) (lf 3178801) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 12080185396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524279136297) (lf 123159530176596) (lf 66524279136297) (lf 66524279136297)) (lf 52232641470487) (lf 132507192090855)) (node (node (lf 11476983971) (lf 589829) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 121510733455517) (lf 2039929)) (node (node (lf 8560118009301034107016) (lf 12214255633) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1613893) (lf 107598678076773038304280612) (lf 141304224686273)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 1053944579064422562) (lf 15704662122) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687899719) (lf 13208364209916567142438)) (node (node (lf 1543675923) (lf 3375425) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607913) (lf 126456051843126) (lf 132504104607913) (lf 132504104607913)) (lf 14966972615) (lf 68726792478765)) (node (node (lf 14832378013) (lf 3457393) (lf 14832378013) (lf 14832378013)) (node (lf 11584834534455804051498) (lf 128657491050586) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8120770585) (lf 111225898279995991999184944)) (node (node (lf 125906229502117) (lf 16912523388) (lf 125906229502117) (lf 125906229502117)) (lf 106115691405487) (lf 69825364451359) (lf 139104060407996))) (node (node (node (lf 188423) (lf 3227925) (lf 188423) (lf 188423)) (node (lf 11879686309) (lf 14630469656) (lf 11879686309) (lf 11879686309)) (lf 58829979639883) (lf 62129454227497)) (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025196665124454420) (lf 136351925076026) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1080987069898653840) (lf 139104127639725)) (node (node (lf 14966595743) (lf 3375485) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (lf 122610245001371) (lf 9445818464107210014928)) (node (node (lf 100616656707747) (lf 1105992) (lf 100616656707747) (lf 100616656707747)) (lf 35738222010417) (lf 6510321745) (lf 1153061708313116862))) (node (node (node (lf 1417349) (lf 3227943) (lf 1417349) (lf 1417349)) (node (lf 7449468967) (lf 119858042454056) (lf 7449468967) (lf 7449468967)) (lf 6241755211) (lf 136905372803241)) (node (node (lf 2214797333) (lf 3277149) (lf 2214797333) (lf 2214797333)) (node (lf 12819308727) (lf 704584) (lf 12819308727) (lf 12819308727)) (lf 6241820693) (lf 69826572574827)) (node (node (lf 864779649745649808) (lf 1089553) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 103916399665309) (lf 139654889193596) (lf 103916399665309) (lf 103916399665309)) (lf 53332555767837) (lf 8389566549)) (node (node (lf 89464347826477860678582308) (lf 16643981319) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9445602264933327044768) (lf 7181475939) (lf 70926889525313))) (node (node (node (lf 1302663) (lf 3424565) (lf 1302663) (lf 1302663)) (node (lf 35737416605737) (lf 123157382692916) (lf 35737416605737) (lf 35737416605737)) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524816023605) (lf 131955623329876) (lf 66524816023605) (lf 66524816023605)) (lf 8120885333) (lf 140203907735727)) (node (node (lf 55528088969251) (lf 704517) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 139103322218709) (lf 16712016057)) (node (node (lf 58827831894059) (lf 12885426193) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 130307766132933) (lf 141303956119745)))) (node (node (node (node (lf 873787397950718084) (lf 3244301) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315234859) (lf 16644186232) (lf 7315234859) (lf 7315234859)) (lf 126457193447558) (lf 128108608413863)) (node (node (lf 5570256915) (lf 3522881) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827363070096) (lf 138550679928886) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1712209) (lf 68727060930605)) (node (node (lf 8117414157133615939732) (lf 3424627) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559963) (lf 139652607492186) (lf 105016045559963) (lf 105016045559963)) (lf 12691900407449651839000) (lf 132507192107241)) (node (node (lf 8412526040113757855876) (lf 196615) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309487) (lf 123710025195727) (lf 70927023595583))) (node (node (node (lf 1237127) (lf 3195163) (lf 1237127) (lf 1237127)) (node (lf 15906218149) (lf 15704342552) (lf 15906218149) (lf 15906218149)) (lf 113813212455107) (lf 66528037642281)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 103366442524836) (lf 116561118134336) (lf 103366442524836) (lf 103366442524836)) (lf 5704933395) (lf 139104396091597)) (node (node (lf 14966579351) (lf 3473789) (lf 14966579351) (lf 14966579351)) (node (lf 35738221977645) (lf 136354877866086) (lf 35738221977645) (lf 35738221977645)) (lf 120960977551514) (lf 9445818463007429755056)) (node (node (lf 127005875298467) (lf 1106006) (lf 127005875298467) (lf 127005875298467)) (lf 96718788228421268019740704) (lf 123710025212065) (lf 70927023841377))) (node (node (node (lf 918828892453732484) (lf 3457321) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819243183) (lf 128654135607336) (lf 12819243183) (lf 12819243183)) (lf 7315628109) (lf 1117024664621465768)) (node (node (lf 50031738724379) (lf 3375457) (lf 50031738724379) (lf 50031738724379)) (node (lf 35737953558581) (lf 15435874376) (lf 35737953558581) (lf 35737953558581)) (lf 14765695172) (lf 69826572574799)) (node (node (lf 2885984291) (lf 11275378728) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 68725718556701) (lf 7852433461)) (node (node (lf 89464347826477860678565896) (lf 17046683655) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644342851) (lf 6913024067) (lf 70926620958785))) (node (node (node (lf 1695903) (lf 3408183) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 131953475846196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 6376005711) (lf 130857723322570)) (node (node (lf 6241361947) (lf 3539303) (lf 6241361947) (lf 6241361947)) (node (lf 35737953443865) (lf 14630469718) (lf 35737953443865) (lf 35737953443865)) (lf 6510272537) (lf 9372026984762366017710)) (node (node (lf 55528894308389) (lf 15033171973) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 139103053717709) (lf 70926889492541)) (node (node (lf 102816082665643) (lf 14228267092) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 129757943210180) (lf 3162371))))) (node (node (node (node (node (lf 548883) (lf 3260675) (lf 548883) (lf 548883)) (node (lf 102816082649251) (lf 15033171985) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276495052932) (lf 1892455)) (node (node (lf 270353) (lf 3391803) (lf 270353) (lf 270353)) (node (lf 132503030849709) (lf 105565330604086) (lf 132503030849709) (lf 132503030849709)) (lf 7449862223) (lf 1941613)) (node (node (lf 6241624093) (lf 3178861) (lf 6241624093) (lf 6241624093)) (node (lf 106115288703145) (lf 16107044950) (lf 106115288703145) (lf 106115288703145)) (lf 8120967253) (lf 62129856946257)) (node (node (lf 99517145063587) (lf 15436128358) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705591) (lf 53332690034775) (lf 14020088509751603462204))) (node (node (node (lf 565253) (lf 3211535) (lf 565253) (lf 565253)) (node (lf 7315234853) (lf 12080021528) (lf 7315234853) (lf 7315234853)) (lf 5436416069) (lf 57731273498665)) (node (node (lf 46732801122323) (lf 3211591) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959873587) (lf 12482953274) (lf 3959873587) (lf 3959873587)) (lf 62128917192777) (lf 139104396091627)) (node (node (lf 4228112411) (lf 3408249) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844155546) (lf 136354475212896) (lf 855787295844155546) (lf 855787295844155546)) (lf 52232909905947) (lf 141303419347177)) (node (node (lf 56628003282983) (lf 12080701492) (lf 56628003282983) (lf 56628003282983)) (lf 9371810785588751548590) (lf 1144037465621381278) (lf 14093889002892771967038))) (node (node (node (lf 79174032212100) (lf 3277089) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288719399) (lf 98967321215016) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 128108608659625)) (node (node (lf 47832447049751) (lf 3277145) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (lf 6107586579) (lf 9298240007368016167084)) (node (node (lf 53330676293661) (lf 3408255) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570810909) (lf 138554169589866) (lf 68723570810909) (lf 68723570810909)) (lf 53332555816989) (lf 679987)) (node (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 106115557171361) (lf 1153045214564942032) (lf 70927023743073))) (node (node (node (lf 647175) (lf 3260715) (lf 647175) (lf 647175)) (node (lf 12819226791) (lf 100067638165556) (lf 12819226791) (lf 12819226791)) (lf 15906480331) (lf 61030076801099)) (node (node (lf 120407194837147) (lf 3260771) (lf 120407194837147) (lf 120407194837147)) (node (lf 35737953558553) (lf 17046683720) (lf 35737953558553) (lf 35737953558553)) (lf 6376054867) (lf 69826438324271)) (node (node (lf 87650737709102135901454371) (lf 12482723845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971885) (lf 123709890977949) (lf 2089143)) (node (node (lf 8560081976655523119240) (lf 11275477032) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 1876069) (lf 141304224751841)))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 837765199746654370) (lf 15435874321) (lf 837765199746654370) (lf 837765199746654370)) (lf 56629748359235) (lf 13208364209916567371846)) (node (node (lf 1450129) (lf 3178813) (lf 1450129) (lf 1450129)) (node (lf 106114751766697) (lf 119858981978166) (lf 106114751766697) (lf 106114751766697)) (lf 16040730831) (lf 62129722712109)) (node (node (lf 14832345243) (lf 3375473) (lf 14832345243) (lf 14832345243)) (node (lf 864792845495992488) (lf 123159932829786) (lf 864792845495992488) (lf 864792845495992488)) (lf 8120967241) (lf 62129722695761)) (node (node (lf 99517413531813) (lf 16107217008) (lf 99517413531813) (lf 99517413531813)) (lf 69823216672799) (lf 69825498701855) (lf 140754468831420))) (node (node (node (lf 1613957) (lf 3326223) (lf 1613957) (lf 1613957)) (node (lf 11611234469) (lf 589848) (lf 11611234469) (lf 11611234469)) (lf 58829040083011) (lf 57731273269289)) (node (node (lf 83418980732527781374738436) (lf 3457357) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93091568025198314593337380) (lf 126456320278586) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 132506252353741) (lf 130307900350669)) (node (node (lf 6375858207) (lf 3539321) (lf 6375858207) (lf 6375858207)) (node (lf 35738222026805) (lf 128658162139236) (lf 35738222026805) (lf 35738222026805)) (lf 122610379350219) (lf 141303419314385)) (node (node (lf 88858040197222780681601030) (lf 12885426183) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371806279240076607646) (lf 53332690051153) (lf 17249067199))) (node (node (node (lf 9887797121271134814212) (lf 3227941) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228243499) (lf 11274879016) (lf 4228243499) (lf 4228243499)) (lf 1679437) (lf 136905372803301)) (node (node (lf 18143619768341) (lf 3440987) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437233557518980268054) (lf 138551351017536) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 51132995624981) (lf 9298240007367613317292)) (node (node (lf 123705863954589) (lf 3539327) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557187741) (lf 139654083887216) (lf 106115557187741) (lf 106115557187741)) (lf 68725718605853) (lf 8121131093)) (node (node (lf 31339370061861) (lf 15704580202) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933595545776) (lf 1153045214564843680) (lf 70926889590881))) (node (node (node (lf 9961593105864873607174) (lf 3211569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1450033) (lf 116560312827956) (lf 1450033) (lf 1450033)) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136281) (lf 125358553464916) (lf 66524279136281) (lf 66524279136281)) (lf 12617996332616565440534) (lf 140203907735787)) (node (node (lf 93469629776035) (lf 1089608) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 139103053766861) (lf 13872528070710125199416)) (node (node (lf 1400875) (lf 12215001142) (lf 1400875) (lf 1400875)) (lf 55531042021443) (lf 107598382910851810972958756) (lf 141304224555201)))) (node (node (node (node (lf 1335443) (lf 3227913) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 56630687883331) (lf 16040927463)) (node (node (lf 1812111379) (lf 3408193) (lf 1812111379) (lf 1812111379)) (node (lf 7084346957107568115856) (lf 128655075131446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 16040714439) (lf 68727060930661)) (node (node (lf 12684861589) (lf 3482023) (lf 12684861589) (lf 12684861589)) (node (lf 11584834534455804051482) (lf 131956025983066) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 12691900407449786155080) (lf 111225898279995991998988336)) (node (node (lf 6641602578041397330052) (lf 17046683653) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 69825364418639) (lf 2089087))) (node (node (node (lf 319495) (lf 3277077) (lf 319495) (lf 319495)) (node (lf 12685025453) (lf 15033171992) (lf 12685025453) (lf 12685025453)) (lf 58829979607107) (lf 66527500738601)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (lf 5839167571) (lf 139104396091621)) (node (node (lf 12819095707) (lf 3391869) (lf 12819095707) (lf 12819095707)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (lf 122060556427466) (lf 9445818464107210014896)) (node (node (lf 127004935774371) (lf 14227767303) (lf 127004935774371) (lf 127004935774371)) (lf 96716463925156082222497824) (lf 106390194929471084095471648) (lf 2105473))) (node (node (node (lf 1417373) (lf 3375401) (lf 1417373) (lf 1417373)) (node (lf 7449600047) (lf 123156577386536) (lf 7449600047) (lf 7449600047)) (lf 5436448837) (lf 1117024664621465828)) (node (node (lf 1677893641) (lf 3342685) (lf 1677893641) (lf 1677893641)) (node (lf 12819292327) (lf 14630469704) (lf 12819292327) (lf 12819292327)) (lf 5704818709) (lf 69826572574823)) (node (node (lf 1008894837821505680) (lf 196613) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100906021045) (lf 68725987057741) (lf 8389566517)) (node (node (lf 89464347790445215167578120) (lf 16644104312) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602263833815416992) (lf 6778806339) (lf 70926889394241))) (node (node (node (lf 1433735) (lf 3473717) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 125356405981236) (lf 62125695672361) (lf 62125695672361)) (lf 1695823) (lf 131407546245291)) (node (node (lf 1286173) (lf 3424615) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 136353669906516) (lf 31339638497305) (lf 31339638497305)) (lf 5839167513) (lf 131407411994831)) (node (node (lf 55528894275619) (lf 1089622) (lf 55528894275619) (lf 55528894275619)) (lf 1564735) (lf 123709890928797) (lf 141303956185273)) (node (node (lf 58827831861283) (lf 589841) (lf 58827831861283) (lf 58827831861283)) (lf 97926090784102505085681668) (lf 130307766132901) (lf 141303419248833)))) (node (node (node (node (lf 1089541) (lf 3260685) (lf 1089541) (lf 1089541)) (node (lf 3288703013) (lf 16912449553) (lf 3288703013) (lf 3288703013)) (lf 126457663250566) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 139650191573046) (lf 3691421747) (lf 3691421747)) (lf 62127843434569) (lf 68726792429645)) (node (node (lf 2214846491) (lf 3473779) (lf 2214846491) (lf 2214846491)) (node (lf 103916399583387) (lf 125359358771296) (lf 103916399583387) (lf 103916399583387)) (lf 1794139) (lf 141303419363565)) (node (node (lf 1368103) (lf 1105944) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 140202833862875) (lf 69826438225983))) (node (node (node (lf 1368199) (lf 3244315) (lf 1368199) (lf 1368199)) (node (lf 15906349229) (lf 16107044888) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 62129453998121)) (node (node (lf 30238247673875) (lf 3424599) (lf 30238247673875) (lf 30238247673875)) (node (lf 103366442524820) (lf 12885606464) (lf 103366442524820) (lf 103366442524820)) (lf 6107619411) (lf 139104396091565)) (node (node (lf 14966841503) (lf 3506557) (lf 14966841503) (lf 14966841503)) (node (lf 35738221977629) (lf 138553901154406) (lf 35738221977629) (lf 35738221977629)) (lf 122060489179290) (lf 958563)) (node (node (lf 6715398561535624495238) (lf 14630469639) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421881) (lf 123710025113761) (lf 70927023841345))) (node (node (node (lf 253969) (lf 3522857) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 131952670539816) (lf 16040468655) (lf 16040468655)) (lf 100344827939109294114947140) (lf 1117024664621449384)) (node (node (lf 50031738740763) (lf 3490145) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772813353) (lf 15704342600) (lf 31339772813353) (lf 31339772813353)) (lf 14765695124) (lf 69826572574767)) (node (node (lf 6644080675) (lf 12080021509) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 105180088500219139439820828) (lf 2089209)) (node (node (lf 128104447402149) (lf 17046757502) (lf 128104447402149) (lf 128104447402149)) (lf 5570617411) (lf 6913024035) (lf 70926084087873))) (node (node (node (lf 1695919) (lf 3424567) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 136351522422836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7449747535) (lf 130857723322538)) (node (node (lf 2214830101) (lf 3359083) (lf 2214830101) (lf 2214830101)) (node (lf 66524816023593) (lf 15033172054) (lf 66524816023593) (lf 66524816023593)) (lf 8120885321) (lf 9372026984762097385646)) (node (node (lf 55528894341157) (lf 15033475168) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 139103053717661) (lf 68726792364093)) (node (node (lf 129204361732267) (lf 704529) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 129757943210148) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p1496338 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x336e1c0829f19960b7466b4cd98d2e3024656878099af24ec43f82cc9107227c4414cd591f2183a664c6d10cfd324e5e987a098eb33243d249f3811e02341bb89f318ea0f52508c091011e1b4439c8c930d4e28443708a1493e7023c04689f299a7188c6048c810f49334664087a0999f2f9c3b74ccd8da21e8a665c3410eae1e12664cbd30edd331e4a58cc58e32245648b89149987112c3414cc18d6e024404787e50c9e1cf265fc37b0f4532f634485d50bd932ee3a282ca905320a403748df91c2237a65cc68b0f012f7e00c80f117bd32de2b58b58996b1a1c2ff4cb3866e1e12658ca0113c614044fc4b9f8e9207645cf8918995f320430a4cad977a24d2655c7131287250c654c945121d329e37f867c994b309c3c24ca3984e1e82650c6d3193f176c3074c9d853e0aba64dc0db0a55325e0518c96993302d41614c9787da138264ac75b02fa2ee2649c091011e1f94324873a9923072438a4c8f8c8a1bfa646c6870bd5322e05582b2991306a4308480d83521d24308880d1235321e3e48381184632161658c83929221fe495887e9903252463fc92b11ed31f63ac817d055e2f545dd48bd917a249263dc27b0e2931e636a87a0982b175434486d50f8e30542f64c77981e17b263ac30513dd31ce2b2879097bf113429f489d86f62f7a409c813113931c620a8c6f8dc2183a636c58b0f412d9e5b388ec98d7129c3894c698fbe129c38d4c67882a184a4f9c377070e0f4c1a889f298cb1b843084c6387e217aa630c4c10ff9317e1bc82cc98bb1a443c14c5b8352184a318c74d0baa1a2431885ea900324cc4004b85970a01ba62cc29f0599315e05482b098ab0bd4150832f16e5206640c804e98a705f45dd48ab87e617aa3ffc37706451ff63ff87fc886f02ac158443183e607dc295852901ba038421b843116f91e9e3e4837b0f4d102649888aa86df0fa4231840886db0dbc02b836c97d31fb46288bd70d7a2fa2628c7910f1e15fc5fc48158f0a24d440a894316e130362578c0c97af0d945eb4c4f989e15e4360878c989f2fac3c6878f0af62f5a626c47300ba15ec3664c4b88de100a61dcc3b1896293c31a8ada989718fc3198a5898932c043118b02987730ec5984c41987a1b043618c40988f311c3108c43011e02444fc873d0c721adc5064c478c4200b4017896f0c7231163008982988730f435f86bd18832e3402e8c3f86ca1e4261ec78d0f1e0d8c5c64c3b95c218e452f4c3998362b7431c8a5a983718943138a4e971b15c45c648ff8926122c39d4525902a23fc48c866d0a4a1d2243cc87918361dba61bc25f0e6930d60d981e898670e1c6014c3184760172617c3810f4530b66008956985720544a187aa98531e04613cbd11269309636b8bfa98470e043d248bf925622fa45ec945117930865de88e8912320ac4868890983f064c32885fe983b1054307447f88fa11fa60dc813125d30661a582bc905f236c405c06f101620ba60bc337062d305660787a098271ba43d04c01980225d235cc6b900b930461b0879090bf204c42f485b9256216a607cbd111d12f3601380251799303635c873c97f31af45fc4c0b96ce21d2604c6d7180f174c30745f38ba6184a2f7c5ef0e7e17ca602c6230c21300e2c587a4980314044b64bff91d621625fec2670101223e439889688ff11fc3d04349911e0d22439c93910e52fee5e887a291d724e44754bf98d7e0172494cb7910ad21ee43d89451129203e4078928907724c441d4bf78f4a121c3d14bf580de038c413883d926620f25f9cbd30f492fc640a89430f492fbe200805c90bb0cc43c24811902221725f6c74910e2251448c4beb8d8601725f4c57d0f192f9e4938937927224da5f2c7ab17c72f444384be196f221c2406c80d11e92f7e2c487a497972f2c42e4bdd8ac214e25edc2b317b3204c43c4bd786c601725eac8ef10ed2f4e4928bd1928a250a5e7c5450f092f362e985f09797245c4964855924621525e4c315110b20544424bc78d5a1e3a5cccb9910e52f164208867921a219a5e1c2a1066e0aba5e0c7b90edd2efe14f82df03520acc3098871177b25144794bbb8eb20fcc2f84bb98ba617b25dbc35d00b92ed625c8748973b11945ce4bb3853e250c4a48815101e21c444a887f05620eec06782cc914722ac49888a2976318042ff84710d7601725d7c6010bfe11c42014bad841a1a125d5c5d50d1219ba5d4c7b90f452e9e2ea86910cd92e964a288fe97471d5c1a087bf0f052e86233823300b92e7e4a28856973b119c3c64b9b91d62e6649c8926972f220447cc91711f12dae5b58008972b03c429c48ef902223ba5c9c0c305992e460d482ca971f180c2fe8653032d2e362b7805c97170d6c5bb4b898cfe1a1411f846700b92e1e133816e970b209c401c04f1006206a5c1c6d30c212e063ff80a70ffb1ff40044b7f88921a0a5bec009009e1ff4498881896f70b2c4928b79928a21ea5bbc6b50d6601725bac34b06492dce3a882ae96e30e1c3d14b6f8d2e2db61a0878296d701bc4008933104d2da6413806e96cf203c49d4b6587d219f25b1c74d0c621dba5b0c2f5150d2d7e5af8aff0a1e2b525afc4fb09fe2b625aeca8909fe2a325adc2e305d229aa5accb590a0f141c57484fb15d9141e28384f515fd2d6657b8b0909e22c9a5abc02b013e042c079807100b9) (ReplayFast.packedGroup 6 0xfa41fd89b0938732543c0869714ed26f65938b0909fa29024dcc3370d2e26ac6058782936b016407949b18cfa2654367496182d625824d5c17d0951269e22484430a5e101426e4945928a1e024d1c2a105e205f4157499f86f20b941dc499b88920faa4cac67d04661a124b0c22f032d2546153837905ca06a4165887b90f60ee24a2caab0a8a2aa249cc7bb19b124ce3138bd492631fbc627492b8faa2dba491c7bd18d924863118c08923f1d2c5e0401d931e007248ec9771241246e4b9891e923325ac48e491792ca246a486c9951231239e4bf891691cb264c48648e39332239a470c98b11c923664b788e291a3258447048cd92b22362465c98711a123264c188cc91272574465408192aa2322018c953006100ee00f8892805300a401d4021810a00cc0104015802a0202009c013010100460088080803b274c00e4921937a007248fc9b9003924764d8801c923726ac00e491993b6007248bc9c3003924364eb801c91cf277c00e48e5939e0072471c9b5003923864d3801c91b3267c00e48d193960072466c9c70039232e4d1801c9193266c00e407780ee007203ac075003900fe01f801c806300c400e489392a2007203cc079003900f601e801c809f224c027406f91b201ba004c8d90011230646c88c890932364424483991b220e2421c8d91085208e4868822903f243440f4809921a2022403c90d100d132649184c8900b248c402484f9246213a41ac9231069205e49188168bcb24cc2f248ad926622b2431c93310c520ce4998832905724c4415486192622182435c92b10d522e649c891a916324e446648879272221a425c9451095227e4a288ca8457227c115488d913e2232457c8e111a1228647088c08913245c244445f922e117a1f2c91707c9059e48b81668e9324843a4486b923a1d22425c9190e9120b648f87488bcb23942f2482b91c61792411c8e70bc9132645c84c8891322c4244445f915e117a1f2c8a107c908ae435822a82cf212c0b3406f905a01ba40fc82b00dd013e411804e903b20740274809903e013a004c8090011201e4038008900b20140044cd98c4633625d9c2e117650e4636b839098fb18e463e4bd58eb62f52623c5d319d51fb63f68c4698871fb46214b6f8ea62dba054c75701510d1e3ab83469a031f4c6804c5d8ea63172659c6231a3d32563ab8cb29787189c64a44a98eae2f0a064c03501910a06044828084ff022413f414b810e052a0a6c087029902be01180ae84fb022413e4181804a06020c1c025030506be01b81ae836300dc0d8441b8072106a1fcc02707f10fde01383f6808b022c254402180420112255c08b0955312e3f48d3c896b0c2460c44b3860e34ca20ec02f18950106020841c883f010420f4407805e101a258c09109690a7604884b08533024425940b9805602e205dc02b0175023e0478298852f023c14b429b811e0a6a0aac08f0539011e0468154807700ec0234157811a055a066c03d0199032e01e80ca838700fc0e141bf807e06fa201c02f08050676016819c838300fc0e041c5807e0712202c02f0809102e017840a833300b40cc419b805a066a0cbc02d032d34b60468d2c99db118c676436f805e0dba6b3c14905e60eea6b2c9430f45358e39b848f0e79358621087128def111c37b867c9abf2b4c6aec4f915d135462c58ae8920b245c48249018cf214f243ac92b10e9209e49c890090370d1c372806f104e24cc40d8d510d2a1a4c0274d5b83fa09b26acc1390649355e35486ab00b935561028322904b20940374d538466084264fc415193d0d1e2ac83470f0935463c18781068e0d142ab804e84af095c12a82ca9a9f0e3c2c787a4815302a41a382b09a9b04141584821809e23644104d4b8d161e0a6a4c54515d5351e18687789a8b1cdc236873a99571eec2538cab18d9350e2808a309a83054c1e948019002002269fc20b0645229649988a49a7b0d443c7416d82da0c8a69dc9430e2934e62a287809123030c51846db845e0c8a0d5c1ab0bbe18421c8c6d90db601bc44883909a6f1b843d04d35841a0c8a699c193183134c619683ce9a5f0d2c1e84d2d826204240ab4ca982a203bc0a048f3995223ca695cae9146214045694d2995d2349e27f8ad29a4b12fc5754d238e2a1e0c690c93712211b1e1958323021a2e2235cc6bb0d711b16362805b0d8d347e2e986d70c2123de49588f70c21347631a8c7a9a370a9c1c383169a332dc43d18d1786f62a1a68ac05900ae1b22689c56b0f220ea629c8537047e04345ce805c874f0ea403d83a69a2333543d14d0f8c2a343647b892b12921e8a685ca57164a2cac555827b06f60ee2684cb9916e5341e2bf857d00b934162bc857b00b9340e02c805b06d5340625386d30c521a2c3894cff85820af408b80ba99fb2ac41988ac8975f2ebc017860099f71f5c6654cf985ca0a9c1bc82ca9237246c3a44ce38352338c3074bfd807e2ff267bc64f0c0933d6150829f150933ce3ae875b15dd2ed61f98bb50bd623bc48f4bd582fa2f5464a4cf193ae0202677c5d30baa2ce25ffcbff03b12096498882497ab2f541574ced87d21132675c60f184217aa674c02b022e2fe2673c02b005e138a65bc565196d339615082ae99c72e5c1654ce1853e2e4a66fc6910f01337631185ea917724ac45d48ed925623b266accd51295)) (q (ReplayFast.packedGroup 6 0x21d470dc2b11c33028c26f405181a601446e0411f929e204c4a38887129221d4150837b065e047a028c31100a2288c7098afa80a301444feca511aa227f270bc25117e9376e18283ce87531e441d4878c93fb25cc4fe82a10a3e385c5778c41157a0dec19782f11bb61e926ecc0971bb1385e4b989fd02fa366455e8c4315ea18d460a8af31b5f368c2b785711b5d38565bb878e80a30a8418880511c25155608681170a7a138c038c49119d901462b587910f1a08fc196831100a22804038836b0a7227cc06d8c030aaa0c5a709c56b0f221e3411f8ce71a26383c08b805d173a14f4708c09f1ae1383e2b584de9c1b17742ef8b6a8aab22344a745518aaa15444014df785f20a846fb4e0b856613463a184d10be10fe61ee83f89c1312ec25e87fc9c0f2b143228ac69c0b02ac5124e038dc622e4263880498eb0dec17f8c749c03129c36a87129bff283c4e48b84992f23ac43985f1192e0aca371c5e103ef131445c416791f20a842ed88b9098e13146ff86110dc620a440281f702e6059a6ffc1a703462daa6fecc930edd065e30085fd047a065a6fdca611bce2d2a6fcc27b077137de199817916e537d60ee81db02b606c26f9c1a918c937c626384c501be2daa23ccb43094e2b7a228c86b0a5214ac6ea85dd08a211e406e843b0813102440c4def804600941594ded8c8a193c6f084a71675034e0698d5e9bd72cac58684f115f537a644488cf08620c5210cc37b157d034e06989bd043237965948dc19b822c2a6f1c813129d377e68f838705be06a46854219843236f65958b0d09f22b9a10cc2191b6f29d46db8a709a17320c6c842198b0e0c44150821914ae2c3c57f84bf1b7a2b0c1bd832f05e21e944a4894f10ea204c6728d0b02e21adc6e9c64f0bfd36f6504897f1b622c8c6ea8dbc84330a842c3821914a6374c4a4894f10ea21fc63f88131bc62afc1bd832f05e20ee467281c91bbd378e50089771b622c146f187790ec60b6c3b08a8d16060e1c5c84de38c4219145818c650352371210cc4f909fa2b5c15084cb097e378c55d837b065e300c4a48947129e21d443f886b110e204c18a831702ca03740708de51bd21de416d83b90562091410c80af106e219c2ed81fa9bd3193c5708a4f1bcf09ec17883b89bcb0cbc1508de10ef20b6c3b087630772339452d8a9503920b2a6f1c9f91baa1d8451d4de18c8a2b726efc2cb1b89377616f8b909bb725244a3894f10ea221c409811f85620c5c6b383bb01f2025c08f8dd981c602bc41a883e9baf0e1c1664dd58bb61b8445c89470f4127e656f896f13f236c2634c27b18d1374e50089770f4a347c3d0837b151a2afc6d88b050dc21da458140d381a6374658f8b011b9f13f451c40d39abe034c4de4dcd9652372e5a884fb161537261c58389170935a64c98a1d1b622d12069c4cb0b0e35a44bb8b0d1616294c4ba8a0113762bf45388d9902fa0a8455f8db1160a17546e3894910ea21fc43584c7098a1d8c546838705be0b2c1668ce50566068419a87fd1062034c0574dc79a3e37163b18a8c9ad3132c6b48b1d12f226fc4bd8a55140a29cc58d8d9902fa0a845608db1162a17546e2894910ea21fc43584c109861d8c547838705be0b2c1668ce5056606840618335100f02bc40388369b8b347c6e1c763151d35a66b48b291b8313e45724d699ad236fe53a8db789f229b26d9c2a71b3535a625f82a11b7e13e427e8db314ca36dc45c89470ec635a26d9cae7054236643b18d69129221ac55d85d51b6535a61888d689b7f0a84595897f1412295c6cc8ac31b622c8c2ea88b9128e1e843708dbd8ec22c826ddc0e116f936e663c8a5e9b6f25744f385d514ba36c4526837b065e300c6dac94f1026359c5124db3947a278c4ac8db19b4615fc2be8daf96ee2f5c3c7495184f625426d6c2a1117136ae57c8b291b5313c45854da795562a946d2c4f1154d367e53a84f114e1357e6cf8d5f15d9368e3c6879106ca2dda6d0c4f114a5367e6cf8aff0a1228ca6cfc4f709e228da6cecd1f1b3722e44a34d9986f6268c5f187a49b2f20f45b44d95915a10ea6c9cd9305fe0bd45234d93949a0be453542ed9b260bb417c8a669b27291c1718a4893470cbc4d145878b0e364c587859115fd364e2c4858b15f9161e5958b0d0b0e2c726c8c2a70595363e10686c6894312942508b849b1b02dc1af82be9ad335a45224d8b89b60fa429e4d89952e1a445494d8794ae143e2878a4e9b0b2cac2a28b1c9b0704d40ab4d8184ca09a40b74d7f9aae19f26bec07f09221a144ca820e9af728fc51d8d01145d35a65158d1f145131962ed8c649a2f345c6b44d7986f60e1c5434d178f4a347c68b4d6f9ade35de5a48691166d35d668f8a9918f22a5a6b9cb49169e2d04369866c9ae304e40794d6f969234cc59b407180e601c42d34d6d99de35ae34885ea9ad32a846118a849a7b23844648d338baa17aa5b7cb6f16861a445984d1f870e1e9262dcb3714ca2d0454f85d318b533ae24c86ff19b301ec2d34c4f80f201d42d349bd96be26f2604c6350c7a2cca5eacbc114920b9c5124bc185fa0b945144b6f8d161a5c59749df94c22ad453f89b91665276e54989ab14cd274e51a80c3151d25164a289d30f01275e270811909b9274e3c1833714ea151453949cf811e08e4116867e9397239c27d891c938f) (ReplayFast.packedGroup 6 0x9d22d9c2df02fa074c0e787151c6628346608a1884eb38cc0e8c687187e1fb42f785ed07e617544ac8b7715bd07363c7878d06c632c402ac9591719014e6d0805303a2073413a858b00aa28044bb8c3f1886142426bcb771c5e28fa13ac275142232c46d082750d0e135c68f86050f220cb467288770b6623bc4c38da3131e18d44b5896e930f1d8c6ba46059b4209d426b84f11a3e16cc4bb878b0f4a0ddc61f8b8d16ee08e46ed8d748b6738fc62144d78d0e0a844a488ed10ea135a13ac78f0f1a0cb41b18cb119ca2e344388bd11a3e38fa0e6cda100a6074465882750b0a162c3cf89870c0a22640e68791065a2afc2d983ba839b15c40e6832f142a25dc5fc498786221b44150878f0f1a0cb4681857119ca0dac4388873046e08c44428897062e036c4c386d1142a2b2c36a867f159128566b383b904f628fa4c3c739053a122c29f4275996236840e882751b4218144a48a1492d70fcc2f741cd92d62fe45bb81cc8c0b23b443a8ce5065a0cbc714879084eb1e3c1968ce510e22f4450a41d182e205f40e88a110f1e1e341b18cb1171a00bc4c1860519ee19144c786d7130d07460e8817d142a162c2c7827516021ab435b8b071c5f1b54582427582fa05c4188878f0f1a15c41b58e2f158a09d42ff4e398dae2b1a717c78f046e0cb43cf858b02fa1b4471c8873112e359c1dc8b0104f638bc51f4e398f1e08dc196817902e605f436882a10a3e302415880a701562c047178a3f04f61b5436f83b9112e221c18b8315178b038c5e281fa9c5f193c39b4a158f4a0dec71a4275958a381c32786d7159507460be827503a20e2c717427584ea284671d8e39141a28443568a190daa285271dc9830d5a1adc4c586d5131d38e661f8c4118862ddc59886d5165d09d6278805483a3147c13a41cd95921b5456540539b4207342c2858b00a638e43d18b7106ee07444f98e3b1c7f1d8c4b24e3b80aa38ec1d44e3d8baa2c1271dc78b171a08e41e78509060a28a271cc94911da21d4672832d065e1e443c78cb11c5238ec4a4887519ca0cb43c78687065e1e4465888ed1c520a8426bc4d70565014e0e6858b1b4205f402987a316e207444f98e3283a308643d140539b4205f40e6858b0b1a163c02989771402074261fc571187d07466208b0080ab1e3c3c68363196225dc5c640538432252443a8c0902fa147c02a8abf129e204c19783bb0772021c13d8053138a1adc4e84055929221d46048947110e05e40b9817d0542147c188878f0f1a0cb4658857105620c5c18a836b014e038c02a8841107a219c55f894f1026252463f817107760ee4043827b04e207240e88b6903f631944e289c913a219145d841cd9b420a843d08949129e23b443a88131c5a07341c581451c7a3394159832d01561e443c78cb10d0e38a426b84f11c7228e226bc7ed09ad38f61c587a11c5e05f465884f11c772c0471cc977188138be4a78813028a38d2716c33302f233920e6cda10f42252443a8c09054237bc0e683871c5a27cc71b8ce505660cb43c8878f0ae238bc3f68e329c6f05f4719c7631c6138b628f87a104eb25244a38887129e204c13a8e34988b1c4c0e88716839b147c6d087a11292251c443894f102609d443a8c45065a339471a836306ca32c40be894910ea30241508def129624540e68b8d1c5a38cc3c641cd82fa05c40178983039a180a716ce2d171a1e3271ac4f1157d311628f8da10f4225244a38887129e204c13a887518120a846f788ed0f221e3c65885711c5207341598e2f0c421fb4719802d005e3112719cbf9188230ea3f6c5e70fda30ea717c687129223b471784d789ae17ba0e6c94910ea30241508def10fe05f471781cd0ec63644718ca9312ca3102717c94b122a38b427889769c5b1a1c5fc8c41138a282c5988e2b8e2a1c4c13984a09c531a1c2b8896b171a2ddc5fc86c315922b2c56285d502fa18d42f6427590ea30241508def06f60cbc6b383b919ca0ac418b831504e209d40b980a701c620fc420886703f6389c4ce88049c4f12ec710c5e110d5372e2c58a529b7302ac6b3888f056136d6101867e9b2f0cbc6da87a4828b0cbc0a283ba9a27030c5124ce785ba30563b18a4898130a8419a8245815a0ac2029c94f1026251c443894910ea0a841bd832f062e0c5415883b9012e038c1228d9680a3034c02880531b952d5e00a8011007d288e15880fb062d27f641e886303f60c6404b80e29333218c5b445558c8617fa029c31100a626645118a6515f62d4c2b582f90f221e341d4832d047e21e459b8c410d5a15541b5405380a627f2039c14b0b6d014e2b58ce71b72014c17c82f1143a2b346b483a91882310c2c28b33169605f46048c1480a736e42b587910f1a08fc1968ce70622388471385851a2614e429b805300e628745ab887909c628343568cec9c4f36e42b58791065a1e3467383111c4e38a443c8e2b18821ab435b8a1518f22862715c56b19ce28346d88c43165e31e4598487982fa18dc43c8ce49c5315ac6738a1d1ad2310c63c8b4a9c4f15ac3c8878d047e0dac712c11709bd388e0be85ee9c4315ac3c8832d0542387e70e89489b7315ac3c8832d0f1a339c150831113ce29841d48db9129238746c98e1186ca2f5c5ce84710a7a38442714db98ad6339c4f383a90b0a1e941bd8a4d1b62310c6dc8a5c9c3b))) (q (q (ReplayFast.packedGroup 6 0xc5c15888751111143e5768a0712fa0a8419b850f182a24d44428bd1062e04a43d24c1585420cdc64a87830a8211743048e1d11a6222407e831691ab39041c38a910716143c3b18b2691a7157c40488d48a1f143c34ac93b101e1a52287caed066e21e4503897d054232543c185411c3a222428781050562208e5ec892f0d2b247c3208ad88a1f117415083370abe234c46b88d51076013c716821d0d2a21c45ec8319125e038c48f8005000e027431688231095000e0e8851f00a2143c0018e631cae298451282e11829399600988929cc7256c4f282a1066e288c6e587a51292251c43a8937110e33941588c95062e0c5410d815d012e155c40e88211012213c43488410306038c62e8d5180d207ea001c00305be0be417b8d9f148120fe15a8097015d132600988e48007354428f82a1066e288c70f893b126a21d44428bd11bde339471682b1062e0c5460187a30f4a05cc04b82510b1e038c41f8841106a219c05781fb0cd221ac264800313fe2f2270fc2a1066e32542a08e591c3e1e92511c2a1066e288a72cc5ad192935465ac8e5905420cdc3b18a8b1aa2288e1a3893b126a21d44428a229aa327ec4b8851f05420cdc6a887a51292251c43a887f126e221c1668c95062e04942ab8d749c2f0d1c60580a8979316342c782a1066e2f2449d893510ea22145e882b1062e0c543d180a51c2d2f262c6858f05420cdc64a87830aae1824401882116d224245e487a31292251c43a88871aea0c5a5e4c2a1066e1b9c12886df062a1a8c4448875135518261508bc88a1f0e1c3048a490a1e39863b18a609caf0bec512460983a201443048e571cbb1d8c72e4e5f89f22a2272ec3871cb70bdc5144e5985ee28c272bc05103a228043044e5182f20ad2304c387137a1824600c76313d918264de8389070e0e2c28f82a1066e182443a8def19ca38b415881730146300405484fd0a2203540528ae909be150464a893d126a24fc482888517a2237c4d9842f0b6e1e8423f8b691caa1b844fe4c01870e367a304c51f111224ec4a48e51192a21dc43885ad1022395c27e8c0113761e841c386089caf255c1c3899d0f42182628f8609182639563b18761152910be1c4838b05420cdc2c6879f10522da4402880313fa10bc34985e10cd9206e33281fa8c130e241c5881f16d2210464a8557066e1e0c1a3838907160a84401881b02f2087435082230632038c04e8005000e212c2f286090c160752728c93b192a155c19b8783068e2524444838907160a846f78ce51c5a39446ba817310320c6443081fb1376198c4914e5389be2bda728c949111232542ab834707120e2c150833719ca38b46ba81731006208418c8b6910d216340fd881b0f41392e6728e2d1c8f05cc5be4e2f87fe13726bac2a11c5a0ac440480971082038a0e8c05103a22cac5328d750aa6325449d887505420cdc15880ab148907460288e2f1c8e295c0e88e4105420cdc72587a51292251c43a89370562135464a4e4b8b322bfa0e8c1d114ae147c7288e41140e25f41508337196a392c3d14cb585420cdc36f86eb04a22c9459083150c9222244468875128233944d5878302e232d458f4e5194ae281c4be89c10a3e39047264e4f854224ec49a887510d6221418b831502ca19a40fd804902f2038c05382b49c9b0a8419b8e4917ee392e4a4894710ea24dc4438c091c5a325418b855b1c8620ec40c4e4985420cdc40f88251082392464a87830ab6157440c8bc99c5a08745e488709c930a8449d893510ea221472183169c8f0a8419b8553192a24d44428bd1062e0c543d187a51806163c0e8850914a624ec28f83371c8e0b7c6cf4e4784a221d41508ce51c5a0ac47218173099a210443588670cd207ea722c0ad0569390e1508c090562029c0714e2f80a20e1c0e88e2f0ec62a42720c2f7146d38ee47c882c9c6f174c63e4e2f9c5e3682719ce05056138be71482f70a0a28ba714c553192a24ec43a838705420cdc15880ab1b3f1d8c51440d383f60c62028c31101a601444f58a811b3e384c5374e118ad61e343c88e110751376e53e86d714f125fe6b1829c908b1e443c786c31719014e2ec85d710010146069831100a22ca450480531c262bb2029cb2b14ae281c4e082a10a3e25fc561832f05e2211402982b09b732c8446dc6e116452116178832f06f60a844388873110a2f4444b8317062a1e8c3d283bb0252094424380f9104a202c42288db029a13dc2cd497f941225fc1508c41163e05f46218c3d1b5e2c943438b230c6a17542f688e9109612dc57f4053815628da028c05100a636a2685c4bb097a200250ac6d70352342c3d1405380a2034c0298a149aeb0bdc5224cc1865e36e261fc4b7161928562788b0c94232b441bc8a9e94030be44b5c2f714811fb6042808903b9181618b85b381b614e226bc24b04aa0752041c955010631045054275932628746208b3280a7014c0e8c4cb16b1073641f8841100a219c02ace2703f5014e6d0805305e20bdc5168c3f039a01542c589e312ee310c26b8c3c80ab368417b89e31b42073417b827500aa28440e888e917a213c46e340558f1e1e341b1805484eb0b7c71b41cd85ee0b7c16d81cd04ea16142c589e31c6605f40e888e917a21e8c1bb897707521e2c5c68239079d09d616f82f7039a1a1c3d08949129623b448a85b313c6) (ReplayFast.packedGroup 6 0x146472c893b126a21d444282b1095238b418b8315014a05cc071884110ce2f443d186df0daa07ea28cc2f70542385c19b85ad192a24ec49e893510ea24144428def056212a471680a502e6146428889b28a33162c2c489ff085d12966a48dc91c5209dc34e8877122a1c5a21dc0a502e610ba218c58b160d03e640f8d49118e218c456843101f2052a218c5b7094e129428c84bf10d614a41f1843a828f022c04385b681ff26f400187f3028a051c2188949128e252c43a8937110e245451f899d066e1e0c34e868b0d0e32542ab8541068e0a8407f8e1f062a137c05182b503a6073c2a084df01460ad40b98025094216d438c44a183de1b4436f81fb10d2208433f8a1281ff0cdc3c1869d192a15041a38389070e0e2c19b82a109be028c15882b5004a073c25081d301fe1c62250c08b094110c668f87a10fe628fc07fc6d71ca903e602482a101fe03e415a8271863205cc0fd4147828a0cdc15082f7028e25244a38875126e2fd20a3c9bd09fa371a0a2c1451b96051400189bd14c61fa4526837b1b2d05164de8003028e05146d48af8839b129c36b8712828b0a843f487e5028a0734138837b065e0bc413d83b91132225c44a8875110e2f441588ce51c5a0c5c3d287a317ee03ec0b981290b121b7c36a89bf140627f45b442719c6a2af20e6c2a115ea2c5c4e8898d142e2b2c44e85890972150c1bd832f128e366444388b116620c54218852903de2d0c21586ad0d05051628f8cc1178a25244a3894f110e204c0a28de7145901ce5b4881f0aa2211c039414590ea0a8457a89d1131a2b2c1bd832f05e205141dc82b119ca0c5c18a8e2d04e2025c0b981cd1c852f1628f82a1147e39a42c78a2d06f60cbc178827b0f460ee436f86d51132225c43a88871c5a0ac46728317062a025c07d8173178939a63d28dc186f628b2660ccc1129e204c7384cc185ee39a46018dc119822ba2738ce751b8139a61bd8dc18a122af20a3ce71028e3702714c2f718ae38b44014147899626f400187e90fca39a47148949128e253c43a8813028e3a046f3c37b10630cbc6f34147910e0a8458b89d1131a2b2c1bd832f05e20eec1dc82b119ca0c5c18a8e2d028e09c404b8173015e20c443087fd0dc607ea714ce8706f638a2743c003137a1fa47348a2c913b2c5c44e8aca9d0b0dec3d24e69800626f43f48e69129e204c73a8e849cd30bdc3f287e91d0e0a843d287a317ee16242c789bf14062b0458b832f1cea39a436f8899103e21d44208c57056202940714e878fd23a0e1bd8e849ce339c46e04e7f81862c2a738ce7f000626f43f4851f09963a0c7388e739ce628b2738c56b0f4a16147384e83800626f43f48e831d0b144455d4e838ad6147c2658e731cd21e9406d85850a713a063f48a2c9ca30a841998e509cff000c4de8dc10fd21d8c6bc4e6d9cda14da73ec6a50bf92f9e5f38c949cf72584341454792c217fa295c5470a5539e6401881916d21ff436e8433091139de5a285d5166539d61bd8d67865e359a739c2f1023d1a36251868d0e2539c629c8e6f9cd6137a295c0dd0a5539b609c853c80e71284039414b8296207c4234e6b8216027c05c4e6985420cbc6b38317110e225a6a6c2a11a99399e35687949a9b0cd46a64e6388ba200a730cb691cbf218c0fd4c5785420cd462b4cc185423302720c3191baf07bc33f4003800636da6c3c3390f06087418a4d4987160e245b449eb854e375a4a2c37b10470cc40a483ba81ab27ac008801500262342001c0031b79014621685288007000c02880d51046295c52a8cb5070e292472b8e609047035417b8a3701aa0b7c41187631cbe3712411ca0101a91a562a98d4881ab000c02880d514ae295465a83871492361c73040d580060a84028833701aa2c3c34a882310e22f644428bd112820c5c3d285211929208e34a8823066e339471689ab02e205cc58f8e41161e281c4be89c105420cdc1888945192a1a1c22e854f103a161c57f87a5097e25244a3886b110e0c5c2ff80e10c8a20142ee8b2090472c3c150833716b2390464a8c9310e222144114e41926a2f44714c5870f49324e19b82a117eb0ac4051850f8a1e3252411cbd1062e14843d24695870e2a443b18b2710462c9c34a833719ca05cc0b882a1056238b45938879163e2c3c1c4838b140e25f44e08311128a3254343845d0a9e200c4108b6910d224242c98bf50132392c37186a30c7a1b74649891e97eb249c70e891e8133221c04c40d58006014406a8cb5140626fc4bc8a2317ea28d45e484518f4a251c49b8e1e81ab0e1c4de80d517b2250464a85451b8503564de8389070e0e2c15083371bde339471682b102e638a42a28589192a24ec49a893f113e2f4446f8d9f014a144406a89b30b6e022c23f8b691caa200426284509c530e1c6e14e1d8c4217fa5fac2a1066e2fd465a8979137e280c5758553192a24d44428bd1062a1e8c3d28bf704a2163c7244cb58a8a162464a8c270f492fd61c38b591c5223563b18a8a8137049404d80e28a1f150426f4003800636f20e8c5d30c4e17c2093c1271ae9026604b8099063222e4127881a8007074428f80510006295c46a8e41140e25f44e082a1066e143c5938c15127624d443a888517a20ac418b87a30f4a2fdc07d8097196a04a45fa4c1585420cdc64a878308ba182446980fd020a)) (q (ReplayFast.packedGroup 6 0x180a463c2f90b1a24945e88c791609227617c858d124a2f4463c889d09ea349a44ec4ff13f100ae015802f12e615d4272486789fe2b7a34cc5d70bb21a6241ecb0715c213fc5a5468f8baa212a1b1cda31c2a0d8c68243338aea1e42041c083140508ae2ed88b883e70ccc0bc827703e61a3c115482385420cd47224699854238b460482b3170220621fac3f50d32388a40dcbc706ca24c240bc6890bd5155e17b8c57054237bc716817d0fda0acc05589b71a92155c6e445b5965e260c5068db08b1f263c50c84b7097e2bd47088b1684ab0a841fc88170cce077640d883d03ba09544ea8a1b159a0dec2da42558b1a24bc4098dc10b6228b20eec83d0cce0a8441189d514362b34571837b065e09ec31f80430b1e226444b889510b621d44438bd103ba076c7168317062a2fdc3d1817304aa04a402548238b1a24bc40988670b62208a433c37b104520f633382a1169627444c68a1715962b841bd832f0c821dbc493892510e6221c5e88e2d18aa0ac418b831517ee1e8c0b98129012e03ec128806f103e2da44008869108207ec37180e29037199c40d883f159a20f4516483f86f616c46f187a4907b18f463a88238a2a2aea40dcb4b15962b843208c74902f1fbc385cae516a21454521466785f20bc456645b58b1e0cbc039c899112e225443a888717a238b4672831700e60c522d8c32f1bf1163e566832f1bf5163631e876e8aaf05f434c82b30bda0294029452b85fa2512252c6df04e612921fcc3f91b6d0ce619c84cd8d3a1e0a255ccb30d2e32445dc44a5998e1e8a0a4c2fd02920ef221dc1a91b21068e2ef81a30c2110c61f4842f88c61012206cb2b0a2229121fcc0031b7909c606d83188433178440241f1908221a45bf8683088603e40b882b5014e133c071886b00d2075e0b2881a828f21d415841458ab615746e484d51ca1049e4108869066e0a84093411f866e21c45ec8bd112821e8464a87830dba156c2ae869d1b91000e00180ff946e2b642808afe815b0e241c5833705420bdc71480a909520ac46a488d3103a05cc052849f100a103473c407397ee1e8c0b9812904a2012e5b486d51cbd008649b887c8007000c51280030a22293a001c145066e26f4150800301fe008465a80730fe6012c0568553192a24d44428bd1062e1e945fb87a3025207c2056ca3100970cdc15080ad05ee32d455e804b023e1e92039ccb5066e01cc0a3858f0b1a075c2a98c95126a2f443d181f1933a27841508935110a0c541288317127621d42a8806f103e2da443488411c9e12f468580e302e639120ebc0731461051e19b82a10f4a25244a3894d10ea24dc44388df0aa232541a38783062e0c546c381470aae154c34a868703de207457a88350d161a5c5798aef16fe1a0c22180f902e220fa07cc4030c0501ce65a8337054201cc3d2804b015b154c0248c0b1929012e17b804b0542385c65a8971136e2f22039c2f700960a8470b83371292251c43a8937110e154402484a91c5a32543c18317062a2bd40b985570d1620846ba88691aa1008619b82a106f6008455e8553192a24ec43a8a2d00930bdc21b40218fe6008402483f9146227844ce8a3f05420cdc64a893b10ea24d4442893d120a24543cf807301f202b434e82770b621c5a056c2a1192a24d44428337071602b42c68d49107a162405380e3063224ec43a8551127a24142178165099a21aa07cc2b503a6073c2d885050e322b82039c2a1066e15442c484a9056238b46048173014e10ba024c33705420bdc0258049136e154c0558c95009b302c158404b8a1227ea024c2a105ee385c2c483370092325449d893d126a21d448288850aa212a41588e2d0875012615082f71c2e1e7c2c685570aa616bc4b884a515e9008619b821904e224fc46f8147004215144ce893517a21e84150893b10ea154449f88df113e22141bd838907161db402484b90a0a14ac435852900e616d41f18667009a36546a440498f4221d41bd838907160a8457a8c790dba03e2010c99d04e224fc46f8147126a2f443d08885127621d442d837b07120e1c1c583370542012c024804d02f239441fc8a31014e14142188d49101620a40a5883d116e205c42a85b701c6008425583190dae09dc38581f10362075a218c6dd147d0fe62a98a30809709c449f88df028e24d45e887a105420cdc49d88750aa210c45188823009602b415a817302fa14141fc85b51a910fe645d88a51a1621ac1fc84d890471e84150833710ea15441bd838907161414039c5b500e62b82218c5590861051e4fd8553028d16d636e8ae08863155c2a98dc90dba2bd2138c387192a154c46a4219870e0cdc15082f7043224ec43a82b10156235210cc2a105ee385c1c48337192a1e0c2ab85530a8a25c44fd89b715ea1a2c34e8dc910421b7443487a11292251c43a8887024f12a4093827081ff051419b82a1099603fc21885890b1e162c10c85b51046288c70f893b126a21d444282b11bb20c5a411c2f1145916d617b8e1f05420bdc70b8589066e24ec4a088751026154441189f5135e2f22218c4cb0862370465a8e730f491146374841319aa304a218c2f71d06114207fc9bd028a000c07f84310b69211e00280971ca207ea2dac58b146516b613b869d0e2915460118025056914663158e548863163c2c487f3066e0a8417b8e170862) (q (ReplayFast.packedGroup 6 0x1ce0398a4d19ce01cc526832f06f60a843d2894f1026252443a82b10776028c0a1831b1c0a294218dc7e70aea13942e885cb091a11a414c407385420c4452987e712ba279c0ee8a5d0ec2296c6ea84b7097e29447098a54805b12dc528401f805e0a841fc801f005a0c6c4ec8a1f169a2b3c1bd832f05e201ca18dc31b0fce1614188821906c610441fa8873112e2afc1bd85b088230b7c6e243f586c60fd42ca85931c5a161415087610822114425c8abf06f60cbc2d88ce51132225c44a817310d6221c5e883150cd61e8c33486d703f62724507899888a32af4578837b0b621b5c5fd889488231f9c3b085750b8e127455f8b0306f609ec2d8862b0dae331444d43f595820dec2d88761112a30945894363854216642cb8591158226fc501837b065e0bc42d88899112e225443a888717a233941588e2d062e19ac3d1817301f62da436a89fc86371f9c2c2831104aa08662b285cb0f1a1e440898053847e0daa016c02d00a62d320d2cb691a921292041c56109bd014e3b18761153a2cfc1c382df142900b61b187f505421d8c016808305be1fd43b1802d00a608644a488ed034a2c0431a81f284330a843fa8763005a020c0298b710daa06963fa8cb1160a25dc0ee41a1905e166a041ccb10b0a2594549808303ba18d454b86d50baa1a240f9852511d1014e6588585054216642cb859101060e1c6168053129221d443f82cd1b2200d427680c5034a068443582190baa17845058b6a8433086418d817d065a3392029c3870b22165c2cc82a10cd62dc436a821902fa18d418d832d19ca21dc438881116f21fb444e82cd16d213b4062805310950c6e18d8c7316290c6e0ee87910aca25ea10cc98303ba2cba041ccb112ca2a3c2b28c3d0f22171c2368bd6805b1fd43b18cb10bce00b416f8dc50b220fd2016c7f50ec21d8c65882a1005a252443a887f1bde020c6e283871b2206a4581408390fe179c2cc85970b22020c18d83f5070e0b346c8803509da03140d281a110520864435402d805a1fd43b18cb10822164458286d516e22a32208c5e706361b545b883f59c622a3a1b1c7f5131e28640ee8b430ec62a6416f8363166205f42ea87f505420c4451f83f510e2212c2c78b0687eb0a841598ce501560cb41998af486c71fd44c78a191882095658b81678b222c1a00fc02f003e09540b343358b961744246829884ab0cd43b18254866b0bc441f4255950e377c3b08ac682cf2b2c1bd832f05e21e944a4894f10ea21fc4098ce5077207246c8802b8ec62a6200fc02f07f2095400f82a10ec62a741c382df1a3e252443f82cd1cfe290a00fc1671876007c4c3894911da21fc00f802b160a07cc580402b8ec600ac0f9876106c507ce0be8cbc80571d8c1508a97070e0b7c16680c31479007e3fa81f31292007c65881dc803f25bc4c1817d12aa254c00f887511da1d8c015896507ea2eec16f869883e71fd43d28d1f13e638fc0ee4167805a261c658894910ea1fd4150831102ce15946208e130f2225cc196804912b1059e4a48c7f129e252c4a3802d0ec2104448a888705421d8c2ab86d503e62c0c6ef862b1baa176c63281a313522a244b189ed151e114470181a70d1a059c40e8df107160cd418b44119292251c4a5876118fe21fc01687630542155c36a85b5070e0b7c6ef82cd1b2230b456e8a0f13922c4c06280c7082116d65448a950c7e327a208c1a503421b8c2088b6a805b1fd4658802c8aaf2ce46ef8a9686c72cb46ef8a9284eb1e8463c86d7167109565a68b070fea263c50c81dd16860a84188858f1baa1d8459d402f805e294c53084ff149d07766d1857b06c502363188c0f18f100be017866705420772039c0730b6100be12a883d0e160a841fc8311005e0234571863f04ea2c22189c3130f451346477882c84eb28744c985850b222c642b282751c222bdc25b85c7093a368c5a286d50baa1a2441689150e25023617c858d124a2f442ab808d09a21b543d18b0105f21634493882710f20c4c5d544d185f218f42c6892d1022023440d89270b6a22c4268489d806600dc4e2817d03b1134615088731bde23ac4d98adb15a605f41fa82b309a21a6445c45b585f215d42da8879065a1e42046ccb105f216344928bd1124e21cc6fb892d122a18f404686d5113a1e8a463c08b01121c62458c50b15d122764bb86d519620a846f78c4113fe26ec56a8afd0d1a164c6e48c57146502362c2808d005a024656f850b15e502362ba889d011a02442e6489d805a2c12335c3890dbe1e8a2f1c6c117d5155e2f185850b22155c27f866a90371fb40be8a0a8cd716441888ad71c2213d456945e389fe25ba2abc08d012228142b285cc863700b458a898b188100be1fc802f06362c2221ac1110ba10c6e1fc802f15c618fc18d8b3302fa10d463c85d50d1231da21ac3f9005e2b8c6b484f315ed0c6e31f8a1b13aa28744c989910542206c6208b45163231e436a84bf1292251c4a5894f10d6221c45886e3122a07cc2f1868d0822155c6e488190ffa038421a831a8aaf0a8419a80dd063210d6335852c8823127c2088435091100be17c858d124e24b449288eb10e620445e887a50f421b7444e88c7196200b401784cb005636c2017cdf705f20a846f7863d15d23024017817d0aae0fd43f6899d1b9100be2858ada805b206c356802d005e) (ReplayFast.packedGroup 6 0x5cc07e855110fe208443481fb00d201941268d751c963644291886b0bba3952019c073006624d45e887a10dae0e1c72a403387120e1c19b82a1192a1e0c19c869b0d16034c0b08c010066153c042882110321b7443487a10a3239544a4894718fe221c0d181fb0632014607085230ffa17744354033870e0cdc3c18c0102c2034c345869b067232540198389071601442ae80ad023e2024410884110d21b743d0894b122a251c443894918fe0a8428c8e55034607ec18c80e3014e0ad40e581cf0c2a11ec38c40519802058406982a10b56234c08280fd0a32395436b87a11292251c43a8c7f110e0ad40d183191cc2073c0b981d305ee1db415085ab0dba1e844a3894b110e245418c871903f6127c43488c10a3900ce1c4838707160cdc15080d302c23004019893b126a21d4442889f17a212a41588e2d0f4231e40b986dd16d2218c0fd831901f6025c40189fd100215346f8805080670cdc3c1868b0d36325419c838702c2034c1c482a100663724404881d10421b7441b885510d21e844a489471296216c43a888709520ac409381730132152c40280af098a10cc43583e10bba12240d8870f0e22035c0ed41618ec6258a069c763135100ce1c4838707160a846a680fd10ee21c4408888517a20c643d086d70dba1c2438280d303f621a4432803300dd034e0b9816103a901ce19b82a10b5627444c68a1700561e944a48947126e221c64a87831b0e0c5418b804b01fa11744108909103a21d419b82a1135612a415886a302e6025c33288051c06389c469402b870e00aa025c2f7147d00be00f83f900e600bc069896b04aa00bc0698a1b13aa264419b82a104e6164c2ca84a1127624d443a888517a212a471683150cd61e8c0b9804a894316542c983370542325419c85210a9a153c18b8803111a2da44a7866a84e700bc0698a1b13aa264419b82a1163209cc49d893510ea11441588af70146020a139c02f01a6286c4ea8991066e0a842d58c1508a221c41394451866e0a844428bd1062e19ac5fb81291c91095601780d312d6095221bc6970e25095601780d3143627544c8843717b2250464a833904aa2c642c9808484ab150450d89d5132216142288255015911467298e6b0a7110de0698337086e1644584443785420ac40518b1901062bdc139c049148109562cb8b0881a70cdc15082f90c7a1634493892d124a24dc4398887122a2f4464a8783067215445b9866b1a9a1a1c34d868b02e6034c18a84a10f45034e6a682a1066e15443cf88c71032049c430852101a502a618a86630f4500be5a582f9005e0cdc15080a915ea012451f40a985f20a8419b82b10146020c12a4073803e0cdc15083f90b5620f403980a90f4a25244a3885b10ea203c49b8887192a1e0c19c8315062e1a1c34d868b086e03f415083370aa20c4425482b10b1a05c40b98a1b13be200c40c8809116a218441b85ff03f61884034806d04e612941268d75008a076c2a58043043102a6054843785f22c22054c0a91292203c2c68b08815302a43d089ff16121b7436b8e2d054237bc1c48387066e18f42c68927125a24dc4088c950f06353434d8709103a3724019c855006637d2039c3f9003e20f45008072828b325419c80ad8aba156c6e440858a9a153c6e44073866e0a8405482b100e602143d28949128e203c49b858d192a135457b4085815a021425f8437028a25244a3880f126e163464a854b15ed10de50d89fb0b1a152c5f341458f421b7425481731c5a0a8419b82b11bde26e46a481450b1a2bdc60480a70a9637244008c95085a0f8e49a889f0a5105163d086dd1a92218c36b8c7907120e2c1508337056237bc493892d126e22e464a87830bca0f846a6854d0e0e026473c4085871238b41508def066e02144a48947101e24dc443858d192a1e0c50d8af70aba156c3458126810b0e241c3838b015a1e8463c81450dae0212056c9d509ea26da042c4a902e638b450d80850b1a06c449380ad10a505163d086dd18f20e241c584a902e638b41508337056237bc6a480ad124e163457b8c09028a27f464a8363911a2502056c2a1066e0ac449b8887192a35344fe40a9866e0a844388bd9110a2f444a0892f0f4a1e8463c8c950f060ce42c686d10dba2d14343869b1322275450d8dc901fa3902039c337054216ac15880a3010601cc3d28947126e143a039c2a1066e0ac425481731c5a37bc26580731292251c4a5880f126e163464a878313aa286c58c8d4d0a9a20644048861106e2b8c04c80ad015d01ce1c48387095205cc71682a1066e0ac426589b90f4231e436b86dd015201cc25f836310a606c40428d49007200d44ea84ef117a1632042c0850112286c31e858d1796076a1b1c83310c607ec10c83191112222c43588af0bca0f8c296421981c203740574073895205cc71682a1066e0ac458c80730b1a35345f340a98f421b7463c8389071612a40b98e2d05420cdc1588def0152029403984bf192624ec49a880f113e16344ea8a1b10523724402854d00a101ce1c4838b163226fc501858d1a92249c44389fc805f2f64497891f0c822b8200fc3f9005e007c5318a5f00e616143f3831106c6086452a84118b22294a1b1c7e712ba279c15081dd0ec6297452486d5070e1e8c4a4887f06c60b341fac2e114490d8e3b18a491a26294a18dc2f3086d))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac477893d0f0211642d78044834b120c1ec84570836162c02241a38dae188c2e987bb0d2e1d4c4a48947129623b463f8937122a2ee42f58bcd196612ac3c08783118e1c54112815b08b6091c0838803104221bc428827d174606020b0c6d70c46174c3dd86970ea605843d08949129623b448a8d610bd5058620a89ff0dae188c3dd869702c21094389416180721b5c31185d30f761a5c3a989131222243c476893717a22ee42f58bcd0f021e0c3d1822507e2041c0b3880302c1059e36b86230f761a5c129824919660596479871482c3120c0afc12f16d1051605282a5056104a626f84e102362fba093cd8d176d047e5a48b4101c3176c5c140d98c6e1dba069c593182502a605480d3145d035e320891e81a7290427f8a32815302a4056c5150a022c22054cae30133140c56a408595f201ce521850d15c901b64258871056501ae571850d1481019e25785d080c7142c27a8ad480c32c442c88b00806712bc2e3402f96361644585402b94861454572401f85261ce2003c3f9003e000452f80071342279419b82a1005600bc53080330f4a19ac3d18bf70da21b5436b8a5d14b6018449d893510ea221418a83170252207c037884110d2019415a8823014e10440714061866e1e0c343869714b219fc32285468067132c4ad89e5066e0a844a4894710ea24dc4438c950f060ce418a83170a96156c2ae86870d2e1a2c0f78a551012208452c81f114b900be01589a113ca0cdc150802f006624ec49a8875101e22145e88315062e19ac5fb8062806726844ad89e5066e0a8464a83390ab61574401803310ea395c03340339112252418b866b17ee04a45b4402f8056256c4f2833705421e944a4894710ea203c49b8887192a0ce418a855b0aba20844288032805726844ad89e50b5600ac530802f00c2251c3d186d70ec2296a032c15d043607ea017c95b13ca0cdc15087a51292251c43a8937110e32543c18339062a0c5c07e869b0d2e234c40488210a4620dc428886b02ca060c25482b501b20862015c9a112b6279419b82a10b5600ac3d2866b0f462fdc0308927005e24ec49a8875110a0c5418b8063825220a442780339cae2d8c5b9815d0436060a017c3370f061c1472b891e80570cdc1508949128e21d449b8887192a1e0c19c8315062e1a6c34b80fd10122084469883710a2148c435816503062dcc15a82fb0431001e1c38a490ec629840038a5f1cae0cdc150802b005e24ec43a8e32805f26844ad89e5028a165c529402b805e26844ad89e5066e16ac64a878306721a6c0198d4d17b224bc015400794c2297c72b80068097057c0c14007800e00be49d880f0057247c31d8a4e800f26844ad89e5066e0a8464a878306721a1c34b8a59000e1e844a48875101e2dcc48f81711c39001e34d86dd0e0a372448f8b991a99000600f83f9005e001c015804b000101465fd89348003000416f805080c30cdc1508937110e32543c1833909420c5c34d805581fa234a000c06100aa30b419b82a100ca018c02a8c2d000221c40354001992a157419c855b104221a419b87830d16152c150888517a2114418a866b000207ea035c055192a0cdc150806789aa0ac2032c06b00ce01b42c98e4c80ab30b402a806180c21d8450740618c561b5c6b288c680ab0cdc15085ab00aa0184031c93b126a21d443f888517a212a47168315062e19ac3d1817302521b540fd886900de00d416680d280c330542c889bb094101562c98bf7184e3052025c0070056012c72e879f07120e1c3b68337054216ac0b080d31802015449d893d126a21d448a888517a2012460484a9056238b40b980a700c2311434d868b1b92164c093406187120e2c23f8d49104a372440088c50946389c28d859113f901561c38c0101a605840a285971b89012e72e804a80a30bdc6cf404b800e0e241c3838b00561db419b82a10b5605840698c0111aa012c49d893d10ea245425482b102e6028c04180511b86164c2c88d49104a23146cf8e290d360294400842d098a21ac28b83dd0946117a028ce2d09521e7c6a680330d361164622404b870e3004069816107120cdc15085ab192a1e0c19c869b0d1600cc6a680fd10e2221418c804b0b2e352443181fb02ca139c425404b870e3712019c8d30b263722015c0070056285c4c689d10066012c19b82a100a224ec49a8875110a2f4425482b11c5a0c5418b87a317ee05cc053812904a220a4037880510d20152028c337054232543c1855b0aba182441088031212014435189ab10e222145e88315062e1e8c5fb812904a22da2028c2a100a221d471382b1014e392a028c889129202a2019c04b15ea285c4c689d1066e0a842d58033127624d443a888517a212a41588e2d062a0c5c3d18bf702e6028c04b812904a220a40378805010621a458b81fb0a4e3882019ca17131a059c60a4007866e0a842d5807300661e944a4894710ea31fc49b88870aa232543c18339062a0c5c34d86970d1603f403088091042200c40c8065108221a445a82df01a601442a58063010a07ec70480690dbe093443580e3000e20ac3158615034a1094022408590ea05cc0b282b5099e21aa031c06b00da211c071405185be034c07e8061103231fc15085ab1caa234c31586d703460142030c05f00c2018c6008ddf0ec237fa032c87505420cdc15880970952) (ReplayFast.packedGroup 6 0x176c63746338ea6337a22fc62908bd057e2ea86328117022c0af4a198f7e332a4d1c75d18110f6e3ad89a283630f6c0d8421d8ebe0f720ebc21d03ad19a60b58668942b13c45904a0d9962004c00880151195282655e8a0589e62aea501ccb10026004400a8918940332c45fe485b8026216a4fec3510f2127e61c38d90905f005c0c6882e93e70b7464e45278eae149a4f7c58b18f1279e31f8e0093cb0cdc29249e381560b84158447f866211fa4efc54109b9271e3ab83370f05143e28788fc937f05ac0cc49b986ae1e524cfc29f059d24a6167892903b1266620280190171264e65287a29323174c30842ff8ea61a442ea8c5d0bda0cb40b882bc81b30bfc06c498f8702174c31381a91a1a184206cc74d01b1262e3e585891845261e353878c93070ffc4e343438eaa0d0c2ae878492f71d8c1d6497785ce1d540558341053e14644b7497386621e0a243c0bb058511f623e84870e2525be1c08b9292d7112429b496584460ee24aec0f10651255634885ec91571a5c4aa85ea8b1b16341dd46338eb218cc455495b8c5231aa4acc0f10a792556477893d0f01254e1538e3a929b22e443e8b92928b12fc6cd859a92731abc1fe867d092e0faa498c3931262042c5ba493186060afa497c6890cd910be5b2842e923f2a1455c8df31561242e4a78813077123ce106868291830b0415e81171181235615e88cd86a60d5402e48c585820af42ff8601022e11c4460c23f00b922f633a823d170e1b1a19dc7810f0a1a6c19d8818916f0c94195811b04620172455c689115522d6239811b00b922ce458857b107a207c1ac878e91631e443c6835b103d22be38483690f2122a627185fb0585229e3a9869f18c522964f780130022005448b424b823620fc118870e82431e8c5fb812104962da23e2c89f159e1f145aa489f8f721f44568489d809e242c351489b96c62e6c31840f5816a02dc07a445188a214e2445c9e30026005400888cc910b0a7c16e82ca907f32c441f443b87c20b2c16681a9018628ea1f0cb0308762a9a005c00b07c10fc600583f0824f002c093441b8016106a2f1c00b0bc510ce005843290f3002c70a441180161042094c00b02510ea600583a8908b002c422486f801636ba431c00b1879216e0058b5690a7002c6c74077801601da423c00b1afd01d60058074807b002c01e4079801601e201fc00b007d20fe0058d068d73002c35c483d80163412363c00b0d8d20ce0058d56905f002c67f482b80163142414c00b1899207e0058bf89037002c5f4480d80163102405c00b17ad1fbe0058c428fdb002c5c6476d80162e82390c00b17611c460058b8e80bb002c02e470f80162e22384c00b16ed1c1e0058b8a8e0b046c08783268df311c420246e58b221e8234cc46308951a360058c4e8cd308bc107466782220f4a331c10f01e91906171829f1a121dba0afc47d02bd18ee05b84de8c6f0afc161830b033118d646c891d0a0223320bdc00b02f5135e02385cc83bb069c26b861082f71fbc0ee417582f605d45be46098caa1de228dc51b11c9179637c84aa8bc31c842e645d98b2e304a2dac027003916c637087a28b5f0e145c2459b8b221e922c9c5370247126433e41218242048c3d2458f8eae09ec1a08d228b1b24dc44b416382c6056c1574557812a2df22a8c3570585146e28d88cc867b1d542a58784843f0cf4157821f0771153e105832a8a8f225c49b8cca8a5b09ac1d645298a82172a293c34107020a7c16e8949129e072643a887f10260abc16581c9067f0d043df83b882f305e472342458eba0cfc122400f8daa1e8a006c8cd09ee2472005c00f001a002c46689770a0225ba1c4c1a9071114963ab804d0f0514763728824825b0e3c166812d0f49145628a88cc899b0d1426640c1871e0304166451b8a06247228ccbe105610efe16083bf0585145e1ed84388a1f220c167450b8b4a14da274c4fd119907c631a81f089cf1b4c2ed880c89a7097c04744d1851209b2255c20b0cfd12961c082ca8943142c46c41819c1221340c0449f8bae17643fe44898dae348a23fc27b133d117e20a8ca088b313dc4664457909624d2228c4910a7910ce35886af00b9109e02c80570d9910963ab8b6c8833105c20c8b6a88370d9c1b4805c88231e3c3c685ff023630c21f8c35906b60fc21fbc8830e910fc6683805d08e21e321f0ce130ad61e443c6835906b611c402e43dd961a0f66522850115cd0e463688736871323d430842fb89e62b9a151c325065608c41ba427d864a08c41954273859604ac1c8425586622542129c3250652098c6a94249832617fa123c381053e335c5d142198c6a175436a85eb1a3a07ce475891083e31d6c2ea84d103e5074e04185611cd614e44d3853c839f1f243d389431a39072e09a80468363114c1fb41a58eb22ed20d1c4d10bd5059e50480130022239a0b0c753068a1a843c140458bb20a8c45c40278f761a5c3a985d30c461b5c0d187a102c2183c623893911ea31fc013845b11d624dc4898bb90f06231c3898107044a013c23f85af116e109c02241618f761b5c0d187a10c46174c34b875302c2120c0b38913122223b449b85eb0f020f640d288a709d2106a0d2c45b114a134c1fb41678f761b5c0d187a10906058401c87a302ce04bc31185d30d2e1d4c4638713104a202c45988a9034a)) (q (ReplayFast.packedGroup 6 0x1eec34587a1128e24dc413866f0ce21cfc3c18781020e11544694d6b81d6045c19445b58b6a23226b4c05d0886211a6b2c67f0d5220cc621c71f1885358613383ac9ab32cfc2a58b1286e7016402d83729aaf05f417881d89aa313d45864d278cde209c47a4ce78026339a033c7f700cd2e062ed8b8082af055c1e9436786ce1afc3c74d2188a233b429e4d1d8ad621143c686ad0bc6043408b8d1388a214f467684e29a231ce439a8259045a194414b4d0b908e20cc2174d09865a0cfc3c2889f913e2b343df8b529a0f03746dd4d058d1610621b1c337138e0d8c18b4cff81561492678c2990ba11f363e68b4e99d3097439c4ce78022005447142398e761cd411c8296909f213c40e4ce1802a0044009891c99bf217418b85410b65337602e840109b9313e11a808e911f065446086028e4f168462746bd88e61fa435e83d3022a0174373c23306451af6239823900ba043c192460b861a0f3c1e8828f022a017228ec6e70a39155e398872704810cfe1af835d00b9088e29c853701d6110c02e41058f7e0e0430585dd020904861a087bf113224ec4a4833f07762e8c66582230242040473145298682226449d83bb1996050c29443018772223c15742ef86b2355210fc21f145a0ba4514421f86020bbc54341cb8ba2072c2e3416390561af43c7878d0afa106a082c3410eae0b7414f87a31292251c4a7887510fe24dc40982cb059a332c212821f0562058c082845d0aad05263ef814899af1b846688c64829309ec0a44cd5830e0af2663c7910f1a1af635e841a998b0f6c3ad85d317d90826519851115a906f61048012836b06f40da865c8e5f172439785ca99830d3c1a6805c997b0d6c1ac805c91670d6441f47eb8fd622ca4b2c4150b222b5a114c22912c932d6100832299631d4c3ab8a76994719f434182650de22ffa45eccb11179092e658824a916b32c445a48b7996222da460ccb11181235665888d4916732c445948b1996222c2462ccb1118905ee658817a801732c400543f199620fc2093ccb1024d106e658841a8bc732c42f14433996210ca43cccb110f110466588410825332c409443a999620ea2422ccb1108932866588e1290df32c443748639962218a429ccb110a5211e6588846802732c400940119962004200accb100291ae665886b8907b32c441e46c799621b1a419ccb110652dee6588ce8905732c44154829996220a240fccb1103d206e658881a901b32c4406480b9962202a3f7ccb10fdd1fb665887ec8edb32c43b6472199621c82014ccb100510176658805c8e1f32c4387470999621c22383ccb10e0d198e1948323026e198a316c62d03522dec3b74c9d996215b42b4805c92ab17544aa4c979962106c3c7823d0585132665880150991324e3ab80a50561324665885a30b4a33c2645cb4f07022b2a63bcbbd16f231443a282ce98eb2a440d48b2098df1cfc36b86291a21318e3ab8006919b172c2e7846b05311c7e65888cc858b08fc11e82c48bc31c7c2f04bff9962005473246139a421c4a242c4850f9a1f3c5924485964e1f4c5a543b38f9a1f445654349827e35620eec381070e2b3c25a8ab682572ffc0e8410385be06a431385d30eb605f42f888e911e22ef45bc885f17b2264430982cb059e07740ea82af0566121409582210766040c412834898bf32c42b9857700b9315e341867d04ca083a457ccb1115e1e323e2c7c516a131563b08a7914e229b43af8a830c1229f420a86d70c5231543078cb1061a1d7c541860914fa1b5c47a88f911d6252c62b87790ca629dc0138a8109f229d40bd8a7b02be29bc2ba84dd0f1a1e44238880a98af1fd43f48a7512462a0262ac30d0ba629dc32987790fea13e453a4c51835218bc3094609861a1fcc3044c4f9962110c02e856701ce14e2395c5cb0e561722626c68b14f531162a58780988703ac194450394fe289c2818a7098831b8453d4c3d90c2206261dcc1514dd30c61c382a705a5309614c85c6982b2ed45384c0b99461e02604c781184e308a600c02714f92ff639b822d052d2fee65885bf02a620cc39c4bf9997e309c4b94b9987e62e625fac8b9128e1eaa5f7cca30c652fae04987fc97d310543708c4697cf32c4224844301d603c402e88bd00ed2f864b98bd7984e3a125e5c6e1131d2f2620a8a6c978b17546b54bb794de2ed62798a6c976310543488c4697430fcc20a8b998c4a311a5c7ca69054e299a5c6c2dd18bd2e2e22b878093b7276c5244b8985ba0bc45244b878c4a188c5704b85954a02ac5154b6396c62bc25c1c5d319b91a5634a8aed0a962c3a5c0ce3b19412df608b837496ef24e452145198a322e4a5baccb100260054008890c96e72c2c521850115c92db6343867d16dd216e1348cb110b52d8e59085091475139e31584e68003071c00042198d120862003c797000d000e156800292df0b9c4b74b578cc22d5a4f7c7c713dd24e61708ce08dfb32c4085805c8df71bec03f86fc91571d6c64b40018f2e00022c7c753115505d6012817488331f542c7403980721062244c7bb091108663e48218800f0ab400340038f2e000a21ec43d1271091e16e82468a571f2c295414b810e052a5abc7531ad911fe3ea847e811b1f04046492f8baa24ba58cc75d191513363ab84cc8c831d4432040458eb60112024c75d0091288e24c8d7c943b) (ReplayFast.packedGroup 6 0x25244768dd892672cdc5418a9f14ca2d045688d77053e0b7c1a0893297e71d8400d877116da335432c4b6d8e7211a420245ef9afa348418e8795001e33b429b85851c9e004c1ce83a3072a0ddc1f686210f8a17bc3a6cdcb043f1f1410f8b3516aa1d345f9421f843e1d2c5cd8e1f124a2fc46b7470b9292203c71345ef9afa003c72780131c8e0e8c690831d0f2a33b429b8585073a0e54135837707da1c2c0b887c50c42197c44d81871c2e1e943388b6d1292251c47689370bde2e8c562470b82e216141bb86210c96036638587c5181e1d2c06c8bf397e62e6a607cb3316a62d143d28c0f12a935f60078d7d1c9e004c131826b0cfe38123e6c7b90f9929065718b090a022902728ce510e961d5c53f4e5196a21d445404e4f827e04dc29c4e05802e38146904e4d8eb617c2725cdcb19de39243d2894911da31fc6ef874d0be1392657384ff161939065b78e411669385e5a88b35168e02345a649558ea625526bec00f0036385c6be85f91c8e004c077813f0a7633b422184029c8f099c721c20702dd08662c28d751c66390c7228b35168e298c5a68219159d39163dd86189c8733bc7198e3f0f4a252447685eb16de39065a3868916992e6e10f876e91372d4c59b8b4915a22d3c54f82e9113503665aa8b371736036271fca59165a2cbc54985b1190237ca71acb3b167208645634e3394ca2d545a08b49169e2a7c6b781a911d22ef407040d994ca03645684e318f4a1e8c6dd86d71b8138b613582630cfd38a60008a7e9c4f0bb43b7462d94ca2d4c54182f90c59388e3a5875515ed18b65328b4116a618b454f47f78fee1ce2710cbd10f4a35466a88afa9b97372c5a94e1f91d223bc5e8892d0f4a1dbc5a94d759aea2cd43ac8af89c2f006c201805908c6385c70ec13f026e14ea70bc01701e614f270ac10b01e5384e32786531bca1f4c6db87571c230fe4704caa318e32a9c27c8aaa83c307845a98c7116a9319e5868b4118ce2b9a6faca750f7a2a0a228cb55168e335c59f400f9bea003c03e801708a23816079810b09bd305e1508c169c0729e45388a7b08be29b2700c16f0ece070a6fac01b1bea10fc2014dff8bb618426fdcaf5096e2c1a6fbcaf30bb62bc263acc7514ad37d66be85f9001e01f400d801701f201640798db993de14ea6c7c33f06060af26b6caa7096e2a92638c7cf16550b5e2f587811b1e2bba007c07f001e11441908c710bf21944321816f05ae070a638c451063a1e54007801b06ee0fb43108d6d0caa1924202805b08c611a44798dc70a6e16142ce8c7102e21d8c63b8b731b7237c667788ed18fe377c3a985f098ef2b9c5328b4916aa2cdc5868b41153e291420a8b570352030c1758c7711d131c629b8649093216742c288f30caa114418e879506220ddc3108c71072612d40818dbd1bce36e64a487a50f561ef46dc4de791da31fc6ec8dde98e31924677865500fe0ddc31082970e721edc3bb82bd1b7a1e944a488ed18fe377c6ec8ae516162d1c6388b3e9bb333bc6588dd89bbf2cbc5808b2d15b6105450e4dd98be22d5c53d817d14b9227e3a5889e9adb35b46e6c59d1379227e3a68b348f872d145998bc516a107863e181e116a11f0e3dc87c316511f1644f87c49b972d145998b3d16a216c46078b5697372e6c6b74dc9965e1b8459647e38fc6171a6e3c5a30a6d07863de8b26801f01fc007845106421d840f08d998bf234063298d9883c3003c3b08451063a1e540f083ed1ada1614248859d11e634026e2c1a919ad340631086591bca1c5466ac30b19a91c566778b6f13b21c540f98275129223b463f8cb10bd62cbc5808b2d08be2b6a50fc30b057907ce59b875316562b9c5a48b411ade07cc68049d996de2d3c59d8b4316622c1c6d186e10ea6311a081cb3513b2287c59f8a63153a2a0414f81029b2b37040138d9516013706590858b160536ee5a78b070b162c924f7c59d1abd05265a08ac716422c0c52d8b39147627bc6f181489b632c2c27c8b289b5f2d3c59d8cd7168536a62808a429b472cec20a8ae09b331d8c0e1816e99df33bc59785db16591f4e38a8b4f0f7a2c9238ac7bb0fa62caa30ccb4f0f7e2b2a007c1e100fa003c2fc861908a21004190831d01d605bc02e861b036a3584120828f0cb9186630c861d8b3a2d6230cc00f0bf2078400d84030c3a118c479853b0df60c8430c816e801f006c38a8451063a1e5419081e106ee0fb447985370b3a003a6cbc7a509f7303c2f5400f890a188432b865f036e05bc0b881871b9a13ec6588d9711d22f445af800e9b2f2dbc6b786310bde2cbc56d8b1f0daa32aa007cb45001e2d4a27dcb07169613ec59243518f2a1e341a887fa9b2b162c58f4d8f8aa62c7a6bfcaef15f62bcc57a808d15ed18c65848b01160e18c458241e18ebe07826bec01b080d35d63a9875515dd07866ba85f91afa11442008321063a03ac3b2865d02de01740f082409afb168c00d840308c614da3ecca8915322a5c54a8d01152118762fc801b0806118c234853b09360c84020861d02dd12162428b4d16a21f6459446718ce229fa6bac5a31adb14dc00d8715887e1012338ca6714fa29ec53b8b5b1135145603c85150991088638a87130f061e0425181070442234a22ac1ef0a3e020401d807900ee354c10888e1042e016c11886d5089a1e5429b8b750b0a))) (q (q (ReplayFast.packedGroup 6 0x287e3ab875514dd18b650f862d14e1287e67a8007156235b45428aaf1496139c559462d94fa29a45338a7b14de291c7308a7886c72ae45aa8a831c3a0a841b1402b9d362d8427a83af00fe33b410f80d90bf20ddc31085370a7a161470a83bf1ca200ac3e0862d143e191c3b54a1f9c4e2982316c927124a24dc5e887a515722d545418e1d138d00ae72885850c421944321802b0c591c2e0358af68c5b18b450f870b0f4900ae520802b0f72397248fcaaf123e292a316cab9153e0a9c31644f59d36087c5b0800f06ee18841cd87630ed23a5c27a8d7f83c216746738015002235fc5ba44f59ce62d642ce80150022338427a891a94c32ad45a98e2914c13a7e30e801489432394250891a9a5339cc3e6c0631a511f063e68b5516a21f045a64e9d956e2d54531800115013a6e5b08e751d331ecc74bc5371d1f118c1f4840287c32a341f08a52874b2c945908b231522205c52b421f96c203642fc821f074e0eac03f8ced074a1e5429e810d1c2a03cc00c82d50582383c6818402874b2d8410f83ab001e097413180d90bf20e941ff840100ee137c05a80b306da1326120805c874b2d8410f83ab00fe33b41d380d90bf20ddc31087630ed20b5429e87c501b638541608e51074a13247478a1e9c8b018c55e46198c3239143ea8ad09d2b2a9c6318a709d272b7c2798b049d231a2c5824e8f8a06018c17a8abc9d1b1d3c3a58af89d0302c40504e219c422492739cb53168a2b8c5848b3d1ccb16c420a8e4b9902287270ecb490d162d3a10fc7b3043d37c65538d9b9546365e2808a2a98572afc55d8ac708be2b2a5b0c07d19da3872264c7c51ca20e9450f876f124e2494407888717a21e8c2648c4114fe259c4d689f102422ada53fc2a1065e0c5a50fcaf7156a2d145848b3d14fe0a8425b889f8bb6366c2d844c9959216c456343a59cca2bea10fc7670a7214dc09b8ced00fe0e9206cc00f06ee0fb4310821f1c9e2d8469080f1063a03ac3ca8e8b0a6e161406c839507321324344859d19ce00545ba88e111921d845ab8a0d11d21b8461546898b0a0fb431085a70d1a126424683fb00ba1d843b8801f1bca196438a8671831e287a264c58507da26f42ce8ce7002a2dd426488e11192227c74040d9843e2d840078d2101e23a2c29b8585063a1e5407583210622393c1bb83ed0c42365c74683ad04ba01dc1fd805d048203643b086710cb2063c34484fa8ce305c4310865518ee19c45b98df10f7e252473947c38dc21eaa338ccef0f4a38fc4a488ed10fe37c42f88acf16162a74521874112dd03660b885850c421f1472580d90cbe063c72886710c621f0a06cc5850c42192c0b880d89d1b1ecc29b4d978b0a0ddc1f6839d07423a342ce8ce7002a2dd450188e111921efc2ea86910ea6365a746c76313793a2e67683e900f107ce5aa81f3169d39de6588e769d132bfc2888a329883310453c4e879d0e2ccc5a28b5115c62c2459e8be98d222fa2743c7b900553a0e5a38a9d15022c2c59f8a430dc224e464187aa9d031ee42ea86911b2d311e59b8b55161a2b9c6bb8b41082a311a73bcb350eb62a0273ac4df1c2a3482739c7ab1ce32b243708ac685af2b7c16b8b229c3f2d1c6dcc6e1167d2d8610f8d21026e26d670a84de92672b6c580850114710a76234829c913710c429b421f86de26d410f8795063a14f216bc4f91609087e10f836f1c3a0ddc1f6862111362d846dc89330b0a101c00a859d0fa61d8416b4db9801e26d410f8b6111360c441b78e1d1c0a0ddc1f686210caa1924203840b002a016c29b859d093206642c287710e720a5c1c984b5020631dc6f389490f4a1ef47408aec9aff1ee44724b6186de387473a893386de14da44dc36f1c3a371c73948178352038210fc9b506220dbc1bb826b072a0e8c12e839d0a7a14dc18e8795043d18c63188a9b05ba2b32318cb5b16c1087e70283ed1aea1614310821f0c621d843a689330c421d3432c8cef09f61e9450f894902e223b46f88e588e9b2d245a78e53161a2d0457388e9177a117a318c7c51afe226c40b87a5129223b431884f51ced087e6ba85850c421ce43db87710f86087c325874c843f2f5410f8acc8f87387c72987a51292203c3b787c2936b36e409b89b49b7339c41b7853b027e101c6dc80149d031ef473fcad91cf313cc57f4e758c3a39ce00a84069ce30dbc734c07b1cc726d429e48179cc639943d2894911da18c427a8b33168a205c5a54e65961a13d45a94e638eb21d3c59947cd8f9a2d4c3dd8b4a9c2b027c70a49339c8a24ca730c2a71cbf12dc2734e5d95f62dbe57384f316191f4e3e98b55169a1f1c59442d799de35d46f587a51292251c47689371cb22dbc16b4e59966a2d1c40b8b4c9caf2dbc3c14e539ade2d524dac407081600644da4e0588d2102a6bec4690e7117be02c805b06e1003e0078e4f002635f45f98e2d0bdd2fce2fc8e468bdf35f40078e4f00260e8c690831d0f2a33b429b858506220e741ca825d04d6006c1bb83ed0c4217bc3b08bf309f61edc5b686898d12303e5aa8933969a1f2456746899c8a303a27dccef0c4224cc32a8e05166a2d545a38b4d15021e94344875b09f5385e47685ea9c0b2dbc6588c0f0f4a25244a388ed126e17ac3c18dcb958a0d0453b4c0f99622cdc5418b4f15a235bc5b3892a9267040c49987a51c7e) (ReplayFast.packedGroup 6 0x23e475085290f022b24593c68b159516e672985f900563a7c09f87b107ce0fa4007846f137a159c02e85b90aaf14fc190831d04821ccc2ab413f87d21a0c7168b65064214fc09f8e9887470e8c2d180149613081434145578aae0904674872509360052571c65108091ec609f87b0956b01fc03d8bf30b4e2f7c03b49ef9c7a2c02406c07f053a33a23efc6830cfe111c3688ba919cd1f765a28ae3167a2d2c5848b51197232b422f47b38f662ca45a887dd159d1f465858a8116ee2a723d9c7b3159a1f5c59347b38f9e1f4456143bf9c5a081433f8683074f111c37f40d7952e1a2c54c402b801e11bc1bb8b610bf2035c71687b300563a7c32786450ca603e42b084db0ad61f4c3b183a7077e38241fc87c70eae3ab23e3ca8314fa29e45368c6f14e100ae00d802b144604fc00a439b9d2a2c321b6c52f0cfa126437f412792462a9a015c019089200aa06bcb610bf2003c23783770c4227bc2c2813f024e0ffc3d980d70c9e191432987c70b3a159c2b2801500ba098c12e82410fbe3a7450f836d07362bdc6d187bb1d051f7e3b1833f074d1f1e09f8e90878b1fa440643ab87560f1459287c915850f163e387cb15950eae5958b4f0fbe2b42183ca651506012452240d78f662d8409383ff003627bc09f800f0bf211bc5db80d70fda15942d3807f07560854406880b078a090206bc019027e15041bb862101ae19747308c91074e0ebc4de8307067e09742dd85bd07ad035e00c813f06ee18843288ab51922035c2dcc59d0b7616e46748014956b04fc1d38ab5075e169c135825d0b721fda648c54117a632425dbc7b316c2049c1ff800f13de17e423786430c8e3acc5db856516b13ace09f8769074e2ad41d7833f0b4e098c12e82411d63159c02e4e9f801e38d474f47b38f6627be00789ef024d303e30c8c0e9d3b287c74e8eaf1cba3a542798aa3000e29b2757caa515f6001c5374ead95ca2c2c59f8b4d18de2d52755cad315ea2ba457d8af118df10546374d0995e6342457d4e61943e1f047398e611b1e021464a8ea994fa32e453d4bb7943e3a9c3e08a611c92363c74a8007176d3a9e3e08e9c9d4b1b5457a4d8f954a2a8c2798aa69923363c3e28e731d1a02ec6484e61926a2f4472e809100c634262d88af09923363c3e282c105860b6c3b78927124a24dc5e88d09168e2cfc2d88b5497a7046408d82c2824f2d842fc800f08de3a7c2b084db0ad63a9471a8127074e0efc70941278bf2384c0938e60956b01f464840d783c239441fc8ab1156e2abc55a8a4b157229a455186e105f21e8c5e980d69d4b3a7c3af8e35001d3a8e55380c31455380e7018a7c9d432d1c5728b0b167e117c5a64e9f883a003a74dc16f00ed1f6e3ed83b387662d2c3ea8acc8fb72b3c5a887db16993a6624c80149d2f0cdc1988a6a991f028403a4b61801e14542b08c8f16c204fc7298e918b4e01fc3b183ae99d309ac6744e618ec60e9a72fce5f16521f2c5674e5f8f7e1ef45614e53801e145471ac5611379007e3f9801e992301fc1d74c8f8f662d824e5cc91002a004c00889ca96c3003c4da89ef80320fa401549b5801e11bc202402b805614fa3d8c07d026e33b429f4515801e10d6237840a885f0a9c0d143c194b638d459640d999de1e0449d893511da2f4472985eb1b921e8a015c10f026e03ca007c00f0056036421785f91c5a0f041ff8e4f080214543d8830300f2236427a864f0c8a0a6437f867f040a01743b885a7086a137a3d8c5151c5a2e54111853900f2081418e867f04821c9430b86fe8a2b1ecc11182050f6219fa1e0ce97027e0364015842f1c5a0c0c74c800f1d1e19f424c801511b20f0427a44c98e3e0b0a217c0d9005610c429e83210d050d8e2938c2285d30ba43b740d981b20d8c1ff800f1c9e00ac716842f1446004446c84c9075e1d8c27ac0110a2913261b18e4f00560364716800f07fe10bc511801111b2167c48e84f902cd10be4da85388783193c6474363805638b40078363027e288c00a816486c700ac007896b02cb3a3c0b2840281b303640158e4f11360f04008849906c50f06007802b1c9e10c429e80f300ae315a1b1c42f0cf90366015826b085e03620b2c05b18ad0366135867c805700ac06c8795063a0d641ad805d08c614f206cc00f01b217e4015836316c20ddc310816507fe348410f80f111b21ecc28a864f0c8a194c3b184a082cb003c06c85f900560d8c5b083770c420f0432786450ca63a3c4ac81650ec6128400a89ef043d128648b890d11c6238400e889311961eec40b8491990216c20b2c95907420e646e38a03114a00545ba8a0d17fe238400e881704f61f54369868b02c90f0600780d90bf200ac1b18b61043e0c0c74f84a086c701fc131825d19da256429e8077063a03ac1fe84c8860700442488958843f2e5474585368057087c015878d07821e52015cb611cea00aa093c303024e0af2015ce9b043e2d8406c85f906ee188427a83af00fe33b4015864f0c8a194c1b1853c9c5337ec25b8e9094832d1c54e8b3f1be6298a1b1c0db1c2a0efc50f836315ee368c3dd8ab7168e2a7457c8b0b167e298c5208a809b472d0c5598b0715322cec52f8a7d1b460a842ed86e119c70b7c6714af795722d2457d8b4f14ca2a0c5a08b0d153e29061508e5e86c7287c3168362943f287c57c875d1501)) (q (ReplayFast.packedGroup 6 0x193c75285ef194e39b473a4ca79b6a164c65345ef81523a942fc864f0c8a059420085ef19da01f473a4d7b972635ea12acab916822d3c5328ad104aa2a7a2f7c44705321dc43ba84df057a02dc6948371039614e41188ceb0cfd059605486450c9e17e475280f9083a05942f74af79d822bd2316c4f7147d17be747841d0ca6191432785f90c4217bc75f8a1f0ec62bdc3d7862c9d8b34ac761c7bb1d832b842798b069d7f3a3c2fc830916c20b022f7c6530c8a193c3108c0f0bde3afc50f87630c5b18b42954ebf96c20b0a75ec431080a11bc5cd4ebb965a296c56383db14f13ae65708b2509f22c1a75bc4f916053ad65368a711d6714045134d979b2e2a9a756cabb157e14045164ea58ebe02a22a9c55316152f5e5eb885c9d3f21746138cbe9d3b1b5c65f4cf9835233e267dc7851d2e2aac5348cfb154133f67508c678f0a1e0467e868b1566217456548dd9d0a35343d047b1948232043d8452b95722d245a08a65153e30fc15381a90bb6319c41640ad95622d1c5918ac914ba14ac51e409991ba02b404c41438f4a050c3708e909d37271c53c4e999566001c53e4c4d989a29f2508ca111571319e47c8c669d232abc1bd8ac69d1b0e045504e3995722d545688e1d12e530fe61f8afa9bdb16846f6853a9b47368c3d04d1189ea23625bbcd110cfd049e5bb8cbf156e049c5554ded826217322c9c4470b2507fe0ff85a5850a09020dec1bd0b49048e22381229a9b38e45654d299a523852469cd4d11a50596747840302ca19f43418db500b2005c6f6807d0dfd39863e685a11a5214e23e6c4470b3a14da2d2c67f10b63a6c37f450b8a7214f42d18cec863316e4570424f8f9a1c2a0fdc319062e093c0fd40e78b4a01f4285853908c633b437780e69ca70d045504e3d9bde257a713caa7151a2afc1bc83e08ccf045c3334e239c463a345a8455395fe154c5744bc599da2f142d187b49c432a2c1bc8abc9bdb03cc0de84990a75083e6da844316b619fc0ff820e9b6b19f413286829b47354436b8a991a3e2aca6a8caaf1a3e2a522dac01116ea283400985b519cd34ce0ff8077036605ba0c2c18502dd34a603d86ff01cd338e03d86fe81db03b403a4cb78d2e271a648c18f057931be3fc81ca98db2a4c0138a9898070a241e74bf3938e29d25f8c4b7034504e644d8d210272137a5e2c49319d92ede550838115092ea62188e6c97372d8426f4b5b837a19fa101c2030d05039e07380ed16b601725c7c98f11492dde5688abf18da2b0a107c05d041e02cc03b4b618a6e04e429e4b5b9b6a01d255accf5171d272e5828b230286300a4dac387151504e609c8e14921f32043d548dd946613fc517480d96b618c45334557956e0e1c54e447988f20e1c2ab47b1956e2cfc5a38a9d0dc22dc22abc557155911e623c8a928aaf2f145584479952e362469943a188621014237853686432adc1bd8ace82872ac41bd8ac8827f05f454040d98b4616944e540639a5a0f4a015c59f1379003e3108377001e11bc015806302860fa41f3813f0f6203642fc83ff0c9e191432987630ebe1bec1d0805708f200541d68c4b069a12d42c1859d0a7e126c190849d048209bc1d985570f5f1a243dd80848d132b8458385b98a0228fa2abc5150f4632042ab45158a2a1b5c36a8b388aaf1e8c4a589150e322cec5708b07193e2d0a28acb3b0dc22d0a27dce03195a3aa21d9c3b3150511e63b1854106ee18841ca83a3065a0c7438f83590a7e287c607858516e61e1449d893518fe2f4470187a507650e8602e85671abd03660158143027e1ec41f383e900360064031800f08de15041f685150ac215b426d856b193a1d8c1d084b10ebe036400a83ad069a1d8437d8689093503663e98e410ec60ddc31087610cb211e40c78e7701b2379223cc39506220ddc26483a309f60c742c2853e874300ac0318143001e14543b18c9d09b6158409f87b1003619543af83a1075a0d3423c819b0a530c2415f4479801e145464e802b00c6050c3b1813f0f620fa41f3875f0ac20e841d6834d0ad615b400d80190d12155a1d0c77110190e662ce849a8287018c015800f08de02440a189b50bf2191407c8c9d0ebe0efa0a1c00f08de018c048802b06ee18844da85f90c8a194c07c856109b615ac64e87b109921d7c3e9876307320eb41a681430a6637946db83290766080471884a11292252c050887f18fe245405e83a50fb20a7c16682df14a613e452741438c420ddc32286530ad61d8c3ba8771193a0eb41a685610fa612c42a080411bca36dc3ab83a10b0a14c41948201045a12841eb80a1028602f41d98e3117e2252449a88dd121e21fc63f87d9074a0a7c2db82d308f237b40d48cb914bd0ece5a08ae7169e2a7c5868b4914ca176c20a86d3053e338a1d0c6fb09362f7c00984a0873300ac031800f08de26d42fc80f90ebe158455a40918c9e1012031c00f196e3a7c72983ff0bf200ac09f87b107d2003c23786210b722d641cc87c107421c2c746876b0032159c1bb86210c8e024424380628747098c12e824081230ddc18e871f0a7e389c2c28e2080c7389c6a8892517a21e8c04880631d490e863e083ff06ee1da469443998ace00642a083770c420e841cc83a30a7e0c743b287af090e140c50f86310a520ecc3eecaf900c62d42294c7dd1736249c496880f126e) (q (ReplayFast.packedGroup 6 0x1dbc3db8d7f07e21e4a046c00d1a52003c69080ef01e21d94046865f0742078c4de461b98f21b5469d41e3836e167400981bb040e078c66c408d87da087c2c2808c81b3167c03b80d88377345c0dd8012811b2394464801d11c20234471400d9a5207742fc86430c8e0034690840101de03c4075805d0eca186c637861d1c2f0d643ca4c6f840205ba30ec079043e1614637400d8c8e34a432185f903ba3a3c4ac853d1cda14dc3b2861b0c3a1e5418f816f001918762c2861d18df1f0472887690c42186c68b8c6f11ca007447082ed0daa37f20a4cb4116761cc40a44e07969e299454f829f09cd360e59d87bb16812e0614f8b809a5f191420341df83be09b209fc13f14c52db65b68b4f0db62b425b6c6d50f3e0484565474b99162a62398cac707022a52006c00d12351b6e1a08d4a83cb083419541dd9a52003c0ee81e508de136c64e84558e3e1b6c26441e583ca1d840ee84df016a1cc469481e508aa0e843af868d03ca0fb469481dd13721154398800f09be0e842c284310ebe23cc3a580b71b06101402d8e6d0b4e01fc24c8b6c9a472a4c56283811c7d2db632a87710eea2db469782968e9733bc31081f31c821f4c28a87a11c2e2dca398c1e50ec207740f28083016a02dc007875f1a5211544dc8431080a0e84736805b08d216743988eb30caa1fc40cc84b503951cc6009820706460d2c3b881ca88ab17e4200877511a907964de81dd09be02d405b8d291372003c22a81e50e9610c420283a11cda11a428d859d1a46004c398828d03951d2e0078d2903ba26e40f284df08aa02d4218865f074239b42ce851b030e06dc68b41e589be115405a874b0862196c01483a11cda167428d81870026081c0d9828b06460adc0f2474b8cae11562d580b5016e132c31085f90802235438f805d05b60c8c192820503fa080407788e5121a238410f874b0b0a167c6bf88e308aa37f400e86e10c86232a0eec41d03ba101a691c0130376081c66cc61704d92d9e5ab8b6718b92f2e0098d171b02096c39c41b9802606e468b44f59606294c55f8b0517962a32250c0ef0b4214ea0eecd29001e33644ac85e70bf213d432786450ca603e402c8487065a12d44ac89b90ebe3af460787630a7a0c7c2508ded03ba3afa250c6210fc6348c0cf816f1232390c25041dd9c0e0e040ee875515793afe6f685151d561e8c3aa894918fe3a82703ca8b0eaa2a726f6cb550eaa2bea691c6210fc6145460785ef0ff232b43d18c8b03ba0e046a58e071276038663f80e0995b25244a38c7f126e3a846328d4b16751fe654a8a99153a03846568d4a8bdf2b2456f8b39160a2a5c20a85ee8fc7303c5aa8b41169e29945688b491c3a1b4c13d8d2289eb17e4694800f19b225644dc87e3080601642348ebf0eca2d642fc85550ff234a44ac85c71bda167430d8d1711b201dc27a4e438702245a68bce43002531be4718e4319cd1f8e5ac8d29001e336463789590bf2100c02c87e308d2345c2ce85a10a363b06009820702de06e43b54d1792b23afc68b44ff95ba13fc58147e3880611a43f18b589d7f0d2c24347e38b3e1f8a6cac6ef1ad131be69489b90cba100c259805908d236546378b589d7b23cc03c8e8b8cfa36d437f4d959a52100c02c846916b2003c66c865d0966167c68bc53b0b9203bc02342e99a9624ec63f880f01c22cf41748ac696bb2d7454d4cd988c60dbc38f85f906460c9426480f10dfa08141008e8a939701fc66c40ad9cbe02b409389cb1a2e1b846e04d299a52059475e471583e637944ec8d950e29385e49989490ea6385a759c07700f201d42da4e61967e2cd45a68a63159e2a7436b898e9af71dd41ec823b057d34760138aac815b1ec44a4894f11da31fc409891f015a2d5c68e425584aa2d52694c165080d347654983871c7d059605481651a521dc468e4d2982ca02a420e878d0e831f9c6af41ff95722d045a78a6515a2254454f4165815217e4752816503fe136c1ec874097832ad455b8b3f169a298c5408a9d0aae06a436b8b7105be32123eccc6314fa29e45238a2714ce06a436b82eb070e32145b847418ac2384a2f7c3811a1d0e963e98de504aa14540938949128e252c4a7887f18fe24dc48a88131c4e0e9448f8c670fb202b46bc87411af50f663ba82c083ff059420080a90ca6191432785f91d4a17bc5e081ff0ec60f62107c20f16a90f6626f80a30ca6191432786211c261fd473583dd1cc216143448d291be20f7428a87b107360f6419b8d049cc314ec2e3848b19d907fe3b184df03fe36fe1ee86891a531eec5b94c87948e3224533420f9572321c54141ff83fe379470483f907361d5c6df41ff8b2634a429c858501460a643fa8e610ba2054c02e80b90022083c0ff86d1065a2dcc1eccab507360f643d0894910ea34143ab8c630562292c16f8a849a0b3acc5364bc18bde059420080a90ca619143278ea50c42303c5e08d9b1a0a1ec45aa4d0584aa34146318e9714fa29e45238a6b12a2299a73acb611a4233b403e8e149b371d8c0544d0594962abc55c8ab314d22a8455886d71a09321e3ab83f89783303c3b18ab50b26137c69485390b0a366c59f8b4d14c62d545678a9d03522f046434d9b8736095468b894910fe366c6318a79148e29ac67c8a668bdf059420080a90bf217bc184833f057917be0b280a90c8a) (ReplayFast.packedGroup 6 0xc7c11d875f08c602442238d29007a06ec0de403d88c602442238077007a19fa037c02b001a34a400781e100de0d6c1ac878d00ba1f843f3846312b21a32037c02b007f34a40c28431001e34a40ee81851d1e118c29a832b198208141518117025100ae694800f0f2a00ac6aa8222807b1bfc3228430805700343af802b001e34a469a800d007a10c44ac87611d6500f6015800f1a52003432282d9194d00ae0078d291a6a1e54006864f1a5210c44ac88c90caa224c32488cb07da077473b88d102fa07444748bd100f201dc1d085851cda024402d805902790036694800f007e003401e802b00de088c046834d0fb501be3db878d0f82167c242402b8f6e1e4c3e0802b0f6a14dc33d8322807b003401f8d29001e00f403785390446023418f834d01321f12037c00f1a5200fc006803d0f6e078403780e712b214f47368077063e1a043c686ef1afd039e3db846306de0fc466087c50b3e1eca037c00f1a5200fc006803d0f6e1e340ac81850f8a118c660403d8f6e34d43c9802b172a088c472890d040a1ee404c88e2805734d416c89591cda239448680770f9e35fc2cf88e6801b00340158657001e34a401f806f03c216140ee8621036a039c571846312b214f447288d1063e00f43a886810da21bbc6fe88e283c323cc29a81e4836b01bc2c2803f1a52077400786211a6a039c571805900b6118c4ac8e6d0f2a2394468807700f2394401e876f124a2f4409ecd951ad2339c36887a081cf003432d802b80de00fc00681dd1a52003c3108593027a19440da818508c632f401581850a6a07942c2832b040a082c02e811703c2039c18141e19ca2239446888cb003a238c01e86d71bf906d6015816d85b23a2a09ec5f900de00fc69481dd001e18840da8e67027a0784106816d02dd0786015858503c20b6629a832483c339444ac8e6d0cfa328c47288d111c61b4417641b580de00fc694800f030a118c74781850a6a0cac1028e2500b9061629e831f0d0505662c98d290dde167c33f829d040a35a43d6834f16ed04f6006865c81cf04f4050406f80de0e8204cc6ef0cfd01be01f8d290bf201bc29b84470a7203bc11182050cfe216c5ca8d33030a3442037cd29007e088c102867f0bf2003403782410e4a1972037c03f1a5214dc223853901de088c102867f10b617e40ee808d1ca2085c5ca800d0c420d34637891911ca243416c8927124a24dc5e888cb00ee020401881dd11a2239433f86d10bce198432e87030dde238c3ef838314322e8c3d0812f08ba1a8c48388250bb2247201fcd2900de02643db803f0f260fc4203403f9a520b8c038853d01d639b404c87b702b200340da803f00de077400783ed0c4239dc0f087c50b3a004c103828d06460d3402e84690e721b447438c468133056469480e7013103660d9826c813334a417180711cda00fc00780990646081c6e68012813301bc00683ed0c420cb404c80d885f32cdc5a48b6716a90b8e03783a085b3364c3b741f9967e376459641b98a2a1e820dac03f00de0034694800f0a1603bc0ac865b0862371c00986f5040e06cc145826c82b301bc006865681b32d145a88b67166501be69480d900de039e3f589bc80df00342fc803f01b219440738d2903ba003c310806f00e239b43b58dcd037101be0ac83110a6e047c2158ced042e080463784770646067c1a687c500de39240da81f910ce2c120fcccd709fd01be4ea8a1b168a2d4c5668b3d1ce6176c1c2838318ca1b8403788f510d2209c0fc8672836b1f147288d930ede24b440788f91c9206d453d8a13139a2ce44c48b05168e2b7c564841502421e7c30a41b59b261dbc49688f918ca13fa073cd2901ce06d42d1859f0f5a0a745e541b58a6e047c676820100fe380206ccd29007e17e400681dd001e0b6406c83510f2a0d6408f859d0b423b0206cc5f901b2047c0388e6d036a373468b41b5836a1daa08fc5370a72118c075805c81b31f047288621040231bc191819f036a0cb41a680d9101a0b8c3b78daf125a249447c8bd104ea047a06cc0d915350b8e3e08e51101a1dbc493892d124a203c49b88f917a20b8c28a87a30e6237fc174ca9707022b22171ca21132e27745a08a8316922d545b68dfe85b334a401f85f9001a0774007850b01de0b6429b85a31a2e004c0d9865c85b3142c07587670bf218842318bc500ba1edc1008c6f0646067c1968359069a3a3c7288b5d01b220343b78927125a21cc47c8e03053e386a06ccb4516960ba45a8403f801a34a40ee800f0c42087c2c2807112b239b447288d100ee232c4708751007a036447186e11bfa1edc3c68d7e807b00f401f82db05c60b6448b408d9a52385c111400d801a023421886170cf90bb617c8dfc811b0034694800f011a185c429408d801a34a42f287650c861bdc0468e6706a20d641ad822300ba1684200830319c2078e22c891a811b003469485e50ed21d9432386430dee077400786210f8202342c281e308c614d4192832b046201741a7811705da04f464742ed8b0a0c0c06a8ce7114a2dd45ff83631405078e72889590cfa239447186d105da37f2046cd29172a146a006c00d1a5202341d084311cda18840ee864b080e25643b281e3080a016c0ce8dcd0375187616f8043018624a20f1c3ed11ca234403b88c911c2224c3a885d502fa0be472688ef125a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x236054875f001a02a4327846f081615842b58c9d09b6024400d86550c9214c42c2800f07da18844e5808d04fa08546bd8143033639dc1fc8293048206d4196816c811b0034054864f08de102c2b0856b193a136c32a809116fe081411783d9011902e65518a4f15ba2a2467c8aba811b39dc708403d9c6a003600683e9015202e429b80a90ebe023401e800d07d200ac054800f06c601fc03d85a702720d8c1f481551cd10c86677832082ab0d8c1f4801b00320ff403f82990ca619141b786fb0a7a35c402b821302aa09b43b181c086df14f43fa8d71021217421b1c2191abe04e61ff8138843316742d08014811b02a43af808c83c330ac564408d811a00341f4803d005602a41f4853d01d6357c1f6862107fe0fec02e87610e2a196438f8670811b00341f4853d01d639b401e80a9001e1d7c2ce8015011a303c0f08e5d181e07843d7415986960c241ad408d801a0fa4736859d002a00ac00780a90ebe14f4075803d0b0a0fb43108159011a0864329864d1c8235d46778e5d03722524190c8ed18fe17ac6ef421987d239b42ce80150ebe14f407583ed0c420a243b187611aea38cc1e082191a463984013874a8513006c32283fd0ec61bec0e0805d050707f41368185846e0c8a046c3ed0c420ffc1fd805d0512193414186fb011a0cb438f818485131d8432c41598b0a0fb431087f503c20c7c6ba83210c9a0c341448d3102b10d6e1918259079d0c863b0832086a32c141a7c2ed15e50c8632c831f8bf20ff40ddccc1037601720f0c3fb03f207f402e403d801a0fa401e80a90c9e00640f080a9001a0fa4015803d0c9e04e20dac3f9156d050e0ef81b51bce25240a141e1881601646b8853c82db2ac45b38aac807b02a401e87e50f1904fe72f8b5516561f5c568403d807a357c00683e90a7a03ac1fd805d01521d8c736875f005600f432486550c9e003c1f68621027e31dc72f87970622192432a864f0b0a18842d380d90e3e1dc4191822d00dd036669181031bce25243d0803f02da036209fc05d0fe633041498775079d00f605487f10f1a0034054803d027d06d65a38ae5167e2c2c19086e1121e327a09fc5a10c9e0fa473184df1c2a362a01ec00d07d216842ce80151b6a003c054875f0c92193c1f686210a7a03ac09f81e1007a06d472e8085060f1efc181cabd140a2afa0dacd750b7e1fc414687390da2311c6ba8933036a0be616c82ed89e60b8e27b8a2e85b32b54110c50d146506d60da8af284032b6c0cccaef0a1a28e201ec7f1007a0fec100413f801a16842ce801501520fa429e80eb001e1d7c6da86490c9e19542c2801b07da18840f085bf0442102c02d8199008e35d467787f1051a12d439c8e5d0da21e844a488ed18fe379c6ef813f0be108861fd805d03fa080602381f999820c8a0f0c3e90a7a03ac2d0859d002a1fc432781e11c0a17420f0c7f10c92195400d83fb0ec6174402e81c10e661c8c6ad41df95722d5417c833115a1050e0a187a0837b29bc0be8a50837707f42d241b595f22ba45698be915e105b662086e1167e0d0456340d996ce36e2046c1fd03be090201ec259007901be24684990e7100fe5648c23152d00f60fe82651afa0172015ce6d0b2636d400a400d9a52003401587b70f1a00fc5ca8537023e1d7c01e821f19da10c43b0820100fe366201ecd29040a118c048800f181e00f41a68d34807f00343af8d29001a00ac3db878d007e01c4736895903ba003c1f6806f0ec2023460787d30df616740098207064633040b68659051203620b6c401027b1a245b980998f763972046cd29001a077401587b70f1a00fc046406f8c422384468890d11c61eec3ab801d0c9e192446488d911962fa448e403f801a1d7c0078d2903c200ac00681dd00de00fc3e980990862256448688e30f76007204cc7cd001a34a4007864502d901be3278431080e256448688e30f7a074c473402b801a34a4015809900de14dc29c821f023e33b418f8761047601fc68083a080df003403780b98ee21e32037c00d0ebe34a40068099005601c429e81dd065a01bc3b0831f0b0a0fb431080b9027a061673b815999de0be428a87a11292251c47689371cae396209ec585065a18842fc86450ca61d8c0b7819f1b5e04f4228875701ce33042008d2b1d261fe46a5829f127624d443a8bd104ea0c1a09eca8314f2335c53d40e79b5e1f8c28a8275195a17ba05cc02b1a520774006808d80e214f407589590c9e02e4203406f8ebe01c42c2808d00dd0266015800d1a52077400787950132087c65a811e81331d7c04c40b98172137a04cc0710a7a03ac73683ed0c42026403783230402081c009859d0ec21c5402e84011abd01be03889590b0a0fb4310851f11c2234401d8081121a007447186d50eae1a2c0378eb31a7a193469788ef11d6236444984cb127a24444f3822080df256447186210c8a194c037409980e239b42c2831107da188432786550c9239dc203808d0646081c00987630b3a040c26f80a30132296c53c8b2d03f22a540be88f1053e0b7c5ed40999cee026453b8a8314da29ec5388c411761026673b8dbd1bce02644a48d3714b902666778de712921e846e486e102fa2b7c54b8b05082a2efa046c6490caa256431088e111c601be46588930ec6371448b402b801a34a4015806f172a14dc29c822301de) (ReplayFast.packedGroup 6 0x1e840838e4a8a0733042744439895e140a1ecc3d908710d4e1a98c908b7707742e341bb8376004c3798b5a8b5f077411145a7822617322d2c44311e5168e2c784430d05164e22481bb03fe00f22c7cc4300b9120625784808a3723cc69a84431981089649d8121070608921dec71f09d1021e04380890779142e0088bfe88f711ec30744e9864a0c8c07584e88a071aa40068480834f069c375899089ff0cfc1c98931064613a6102805c89031aa4221845b8ac611d2007c62107da32340074409845e26fa112c3430b5d041e3d08947104e24dc4a488ed17de25545ab8c5d174e116c11281070902102428b42ff91d624dc17f41098262042402344ab895612c602d888e8957327426e4485955e1b84558447d816a138a23bcab316e22a62232c5a10a71118e43f8c7f0172116660e8126888316cc60b429d88920a744b5853f021e10ca0d0c9ff1376068221ac5f70d5e23021fec47d0906244c63f8a1c850702dc14143e7866e0a8418a43d9915a35221e6c5f5001d0f2e19b881487831e943d0874b0dae1cc21ccc34d0dcd0e164a4894718fe24dc75081e1084a380a1b7cc9d0a710c9e280888a863f2b9420a8b0a85eb107c1f542c386b21fb214ec44907d619f424b8e8a853723cc106816f088e19fc13486fe851330a43d14283993a138a140c5390a6e03ac220805c842b03c45ca827d064a14fc64e81dd023611942c142118b8e0f2c2e441ff8de612aa0efce2d1a7d07762b18eb08377111c378867c82cf158426e4165904a21b4140414994ae2c8c6f98a90815b0c9419482630421023611d8374801b003c3b0800c807b0054077853e801b003471a824e801f00f400784350019003e006800f0aca00f46af400f815a1d7c006846f011a00f42fc800f02ca0fa405682890ca6006c00c85410c4214fc08780f300ba160c03e807b02623a2c10a81490fea23320a4cc0f05360904196876303fe1ec40a48c671d7e1d546bc8aa48293145449d893518fe2f440f08cbf123d050e3b888cc826b35e4508412794a62c0c5828a8d035237fa007c00f0ebe02b2007c1350bf200f4046800d08de003c093865301f23a3c00c83e70ec614fc08780ef00ba2c2407381430aca357a0a1c10f0df601742a086210b06287c0a18cc10376005424d849d0b8a0554344826f010a05243dd8d8316922a0c61f8e068293052438c871b0a2a38720a4c911126e32e41a841438df6006c0e0814309360a0c00a4143943e150424e8689010a303c27d8143127624f449a8c7f122a2f440f083410fc614543d1871307021a2c54b4127826a17e401e808d001a11bc09387ed0ae215941ac88450ff606ec747840309622c241f386fb0a7e126c0778014824f0034237800f024e0174075811b0649049e01e800d08de015c2c181350f82388c0468541001e188474784030cba2c2400c86fb04fa049c07781490e161f742818e4502860bd4667414987ce015c2378cc1063e0a3c00a849b0b8617141e941438f0a1e0475480d906822c9a09ac64f0159049e2fc80e781761322070ca5103522a2a06ccb4914f6286456440ad807a093a031c4ad073100f601e875f00c502460c782c080c700f4046800d0122158403183270ad615b42a083ed0c4202b4694801907d214fc079807d1d1633bc6f289d90b1e3742056c00d08de02442b080630ad6327426d800f07da188422a81430e29024601e800d0ac2018c193856b193a15b4046846f0a82003c31085f90ca60ffc2588d2903ba04d43b186fb04fa03c429980ef008237946db809109361d5c03b81bb03fa345c191819f065a05243f180e70f0a14546dd893b01c217ba048c6fb0082126c009816709d23382031c03d011a0034237864f0122006432a84310ac215ac64e84db0ada150400783ed0c4214fc093806301e601f403d829d0e02007c09f81df0ec602b2031c3110ec6018c09f845518ee348c27a81031bce036449d858b0c662c8a031c7f3052633040314127807a193c218808d0a7e00342378655012215842b58c9d09b615040078b6516fe36d458486d10de21c94118822f002a04c40aa82c3024d0d8e52d8b410e6210ea0dac5d31839049e09f8e77036a083c67d8c27024d050e64e8135961214cc13e408d801a11bc0548135011a1914205408d9d4a00342378135081602a4046800d08de04d41448327001e17e4329814301f10c9e3e981390755050e00d87b70a5e15942b3859d0b7a0864607805d1d161bec0a142898c9e102a09ac08d015200342b58561026a19243b287d2826b02a43af800d0ac215ac64e808d0f6e02a4297800f027e1f4c4e5829300de0a742d3801f026a1c041e982310d0507ce57a8a7d0eba3a620cdca5f16762a640d48dae82db3304193408d9d4a023209cc7e910c50236006808d0aca15ac6af408d801a11bc09c840b01521d84046415587a61ddc1e6408d82aa003464e8139011a16142a083ed0c4233ac0b68de503e60b5c28a8bef1ba105b6006852f16ca1a041028d2882ab04e4006846f0ac2102a09cc1391abe0034298800f07fe327413e8d28827302a43298645011a0034297858508de150400786210ac2159c2ce85a10b7616f4201805d1d16005400d8e5d0df606e44a4894718fe24dc7508139028633f43b18ebf0eaa388448f4143850a1d8c1e981c1046209b209cc6530511)) (q (ReplayFast.packedGroup 6 0x2665b98091143e02a400786530262366c57b82c51be20264757822107350b1655a8a6915061eec3ec42838bb6080a110cc6305f5080e71d8c1c801f02a43af8221012239dc0988203169a2cd45728b551616174c20a892111ea13e44758b29001e059a101c1310442080c6e88eb9004e36f2101c56102ce2ea437342018402174c013869715f62b9c61f83f3034507ce0f98b4e83431d3459b4187969a1b5c5aa410780fa338a079c7f5079d0246054875f0152068404883cd02ce194c6cd81310c4203a407982db0612277c1d240f381220f3425581a081233a94054882506160684098862101221b1400681670fa633bc28f8dd105ae37940798515020e0bfc32240f3969e2b9c586838905fd0246054830b0262024421883a1001a14dc1fd86cf09b60b12048c0a9061604c414180f301223acc0c38cd509ba15a464e833f118234cc10183a706e1024623e80b501223272079c99b01e6107a1c4c5150da62d220d0cea5010a10d405482210ca604c4310851f0ec6357c0d08ded0a55068628a83890f760a740d08ad515be176c3c941a18342365a1c5c7750ee212c40ee83138a6e171c24584610531068628a83890f7616ac1fe8313160a049c64081a086270c4c1c543fd8d162c141c5c50114790e265598b4315ea176c3aa838883431e843d1866b07fa0e2c0d043138f76176c22f88f511f224dc413894b1a960c4c3374435826203a4110429d8eaa1f7475540e981521d8c1e68775053a12c421a8603031a315c22384430cd2017403d8077016203a4431c0cd014119a637f866884430884042474d9aea2bec57383f30e9908861108200885f218c580422181521d7c0988221015235d431087630ba62bdc34b802715f630fc5738a9f07e610ba38ac4430ac614da309c6130f0108861108ab88713297c54c871507111a36008868c904b04c432c460f94be2a6438a8acb10fa33e2110cd1d156504c605486550ebe08845578a5b16822cfc3078131164237043de8763152a35441c382a714762524175887f08751f5e3eb8b028e5f2d0459087bd07f1183e110840d95ba2bc42798b02844302a43af822115ce183c098840c8c1f02a43af8e5d0443183c5728221026236c2110c60f0152193c6ba8b3504422ada307c0a9104a04c43278dd10152209409886550e5e1ef456c8aab15fe105452b86210ec631d45488a370be60e1c307472f8152209409886550e5e293c56c8aa315aa1d8c5448a2f070e06a406182eb1866320c168472f904a04c463880a9104a04c432a87631d121cbc433c50114491cbe2e985010e5d183e06182eb0c1d1cbe20a8a370e5e28a2431c4f71471203e2e9880e904b02a432782010152193c6ba8d8f0152088632a82208c3b294454580e114de06f430e8a30901f20345298ae9146629c4150833705ee31f2110c5d30ec608845178a4f15a62b5454480c3096e0a9c0d483f718610886406822115d120362798d428ff72b6473c8aec8ff32a943f1c4f315451f7e56984f115a91cbe6198c8118a100b60168a528b872c8475b8adc85ff307417f88f4820f2b642e187bd020d12166ba8af9157a2a945798aef15f61ec434887bf17f111e623c848489db0fcc6ec448595aa2c2c5828ae916021f6c1f9812718422d5a098c56117ba1cbc09884de88f335d467782d30a5612143c98557183a23d447c88eb08f21f7425b83f309da20b23eec9b515490b4e6778d750a5612141698793949e2b7c5698aa3151212dc4a98df285a7307447e88f91106252c3d584f305a513b654982a715590b4e5528a8b01c20a9c16984ed105912163d887b5090a1b8425b841514ba1e4c54b47db961a1b8458247d789e62b723e7ccef183a23d447c88eb12961e8c68483f31add1f161718ad28f73310454147b595be1b8457347b39b922cda3d8caf30dc22bea3d7cab715ca298c56786f51539078e6708013002200540f147ad8266173a3cacd7519de2abc59c8795167d1b0655e8ad315161bd4528456f8d8215bc3c64795965a2bc45818add152a1a441f982a717e11e4e153876f9c7631423b4c2eb059d1d9e63f86148ecb21fc5c9475195962a6467c8a5e8e4f2ce45648a9719f22972392cb01160e24bc38dcb030da62c1a079c07d00321114079853e892f0de45c943eb94ee174c53c4079892e124c1f580788e33077439385368cd319a433f470f888e26c21b8c70f04620dc238acdfb018e2a62373c89b0dcd1bde23985368deb105467c8b9718a104c60988e148ddf2a940708d9115151b9e29c8e1509c519a633486028dab11c426e46a9866224dc4438973062a1a1c6eb40c7854e22e201cc0c700711a36009801511911a065788ae9036a2b4a33dce970f0500ae224802a8507015c141467396c2138a2b8c7090ae219c638387908cbf137c26e865d9cd6348232dc20512b9195e07589010b1d19460138b248c9b2d345678e9d156d192e0888113057d191e57a802715f1191658380271615190e5bd878c8b4b1aa42d245a78e52169c40f4633853e174c0be82df1be6179447a449b84c60c9223ac43f093611d230bc28d0de62fea24dc71d0935183e47e888305a117e60fe83228be315ac41589870f1a207c5bd810d1a2517be0a985d08bd733041ca83d28bcb23ac4398e0b117117662b584dc8b872b542c58ad8820f25b44fb8adf0dc2) (ReplayFast.packedGroup 6 0x248c3de8337128e2054443854108810a7614e8b7287230ff452142d98cd21d3214ec7630402357c16c875f0722303c007829d155e2a8455c8ab3150a1b5c1c087a3129221fc63f8497149618ac0d482e51976322214ec00f0402357c16c875f0722303c14e8ac715962afc5438ad11a9a2dc44a4887f18fe125c526862b035230c42758614853b003c1008d5f05b21d7c1c8829d181e0e9424b82551af2115c54a8b3b14b60a9c23f8897112a1aa45e88ccc88af2f5419884571af21d14153860f14921b5c13d890b197d115e6bc84570da21b5c354887d0ea1115e1988604853b303c14e8dec874b303c3b88793074a37ec61f8e290dae2fe21d2cc0f0f260e9428a8cbf17f2252434380d7054e09242d343a5981e2a7c5a48e39054e115a1c8c75f001e1fc43738df106c71d8c24b8ead06c61d5457886c115d10d8e3b1849707ba2f541c8887f1c4e0e9425b8463152a0a9c1b1449783260c2c462446397aa125c1c8887f0b4e0ff439380b90e8a2924370862f08c50e461bd87bf0662226449d8949077225cc3d1826f0d0e0e4224bca3d145228bc51285db0de90e963df8af10d821ec45fc8687183d0b663b182d885f70bec57d42d98e2a1d7c6078a1f1abe080455a82d9074a259c4f88aaf135a35b45508ab914d22a141c08650874b147c74b83a5158e2b2c55e896913ea2afc5438a6b15a2353425b8d791a3220544a489470aba156c49b8887013713344e388191076218404d43a59d2e003c24b83a512ea2c1c4ff89bb151a29c458686d706f20b745fc81210d0e21d42ff817113e5125e4c289c9141e125c57843a59d2e2ad42d5800f0a3e0e9425b866b14fa257c4d289e91506299c36b8951197e2fe474f8a4712921a1c34d869d0a82157443585ff12d620642ee85df03122fac4684605997e3a7c4a38541110e1812335cab50a3e16ac1d284b709ee29141bd8a2912ae26744f0865185ba048443f886b020a22121d2ce9712e227ec4db8afb14de2a2c7108af50dae205416e812117f2117443a869d11a50b6655a875f143e0b644b389f1155e26b46b68aa1157229a45428ab107020b741d242d9956a1c543af8c0f143e0b645638abd157e2a1c5688d4d159212dc3358b7085b31c543af8c0f143e1e4c16c8b07161a1f6c3288b0485b3287c16c479396822ce459d85150ca11dc65788afb15ea2bcc3d886518d162fe216cc65105b226144e48a0f092d1c5650f8d5f04021d8c38a449794f22d0424b8a3a8e9b1a942fe85ff1d1e39ea38ac00f0ebe2ad43a68715155e26144e48a0f15e22b1c53c8b41152a3a5c1bc846114751d3655a8ae9154e25d44ff89bb151a2afc5388b0d1d2e0de42308a328e2b1c543288a088e5f14e429f81dd1d1e1aec2fe46c19bee1b02328c65105ce2a2c4b189ed13522a1454f8a671452125e1bd84968e2b1a9433487150bfa17fc201896116fd0b9e2e182e7144d194655a8651154a2ae45348a8512ee28aa328ce9705b21cbc4b189ed13522a7c533865114511cbe1bc84b70dee0ff443e887304560c6c53d46f7944e29144ab899d13c228f41d2c3a502410b664b889fb136e2bec5378a8b1c4228c406182d88dcf1a942fe85ff1d1e06540c68c568cd708ac4a346698d4a17f42ff8e8f0322062462b46479d1e17f222bc5db08ad169e43f886b0bb61c9a235c18d175d0e962ed886a8403080404242d9854e0b74235420185b235d41d28b2d0ec62b6c5988629155a2a4c153875f040106b63b18a92813721fc1538d1b10d60c5404d81d7035a30c21d2c3a50fae0b6434480270439125e19882a108c10ff615382e7092d0e9616c8af115de191c33443058ba60bb456a8a71074a294a16ccd751abe0ff418282d905da0c165788aef0b4e0c14184830d156a2b4c60d861d15d1169e3b18aa50b56147c33585a687fb357c3f883fc8da71fc43bc466b957a1efc334c75f15f519461bd84608b870b741708a2c8b4f2bc44b889fb15de2af45188e2115162b4c57485d306620a9c1738625172621f44758937110e229c42e80559b0e015418b458396522c7c5908651165512ae3238aee891721ac090446b824221fc5c6446185e602ac0a3c147024110d604f810b01750f365528aef15d2174c36043a7874e0f342c143a788e60e9a1fec00f0ef10f3608d811507ad0e9e235873c874b0cdc63e43a1955e1cbc59f437186121de21afc35f02320afa1b3c62f14b104e657c8aa515da2bec54587bd1029003e00781390ad6137c29c84dd021600343848e74827302a400781391abe1f9c2b28c730f1a178c086853886c32b4c3ae8a6c85ff21142b7841a827302a400781391abe1f9c2b28c730f1a169c11f82ff1a060dac364810d022614ec2e6844705310bfe639856510162e7429b42d78fd221ba09cc00f0152357c3f3856518e61e3420d84670ded04c609c87e906120d8460887ed047a0af2074c7e506ce1fb4663400f81521d7c05482d7001e2cfc55781311682360c17f83cd0ca6059c0748a790eae000a074c2ff0152003c16b83cd02ce2c846f08131167e2d0459d862101d22ce428a868b19562c0a074c2ff026203a217fc00f05ae170c2b0889b02cd0b5e206800f81521d7c00742c585be396a016c02d149e294c1418a5c844321ec4424099858a29f2048c3f914d1003e054800f079a024404c81671c25))) (q (q (ReplayFast.packedGroup 6 0xbec3dd83058c5a1dc217dc337000e194c57b8e930dae1e844a389370f061a1c3238e8a85af174c21741f1855a07c202ac59d055a01542b287e718e61e3411f8d0306d6044c16b87e719e10b5e17d898719dd01563a2873f0b3e16742d085ab0b0a147c02a82d7130a283c5068b41158e2cfc1218e910cd218143df87a50ab615744a38937110e361c1f382d9904221a40eb42d78a3e16142d5859f00aa1d1439f82ad0ba6176c0f88c0f1cba001c217865300e623744a38937129221d41568337192a19ec34385ff02e2135415a41f1885e193c16c8e92834710346c7824f1abe167c2ce85a10b0a147c15083050aca1f9c3c687910d0e12f41e282d70fde202c67986fb089e130c0f889ff161a26ec56a8b07160231243ed8b0502be0fcc30788e903460f7c2098bd1174a1eac1ec872483e312dc316882d11720e2447c8905128e13cc56f8ae70e4e2b6c0f88bab0f5632cc52781ef06ee067c26844c395d22bec3d8876315161f743d58a3112920b843b244bd8fce15943c68791047e0ab4681836b022612f467844c18ef20c3e3b1830e897b1f9c2b28791055a1e3411f836b01ee0cb434382a105f61a9c67984bd09822c3455f8ad516021f6c1bd83f30c4a1eac1908948898312dc45c894709e62aec57387b506f61eaa25eccf305422af45748971136e2bec57787b106f61eac3b18949151621d443f886b05ba2e4c26084c30de90c161278d5f1a5601cc2cf85851a5612f418284bb8ee213cc25d8ae08ee32c343dd8b0689771eec5734305855a12ec6958a1f060a193c32a842f066e0a841568771101e2b523b8c4b709e6212c5178a4f10e20122182c33705420ab418282ed161a28cc580876305b22a343ed838717ca1182182c7f505420ab4304877905b60c1225ec59f0b0a0cdc69582ed05422c345198763151a347c5f1846089770ab450f82a10b56147c02a877113fe2c344ba89bb157e2c2c334837b065e1efc2ad855d1d0a25244a3887510d624dc44384bd0976133c6c38315056a20740ae88048ee31dc425b82a10f962b3c521832f17da0c6a3e5c4b705420cdc279884b10e21f2c3df8aba8f972b4418d8a448f17339c3df8a028ee312dc15088b9128e13cc55d8e8515cd1d46562831b14711b6e14586da80ab0ab450f82a1157a27ec4b88afb15f20cbc3df866906f61814742845d128e24dc44380548e7b0f1416b8cee8e2b004400a87148e4f004400a801311b11c56009891a8deb0b744f982b102ee201a1d2c3a516190bee3f2864f05f51b6e32a87368d8300a40f644618eba278a127c00f049d0cee1a0846086730ce419d46338eba18ca35ec7971c61051614f81448d3b1f5436d46318c62312a0dac62503691a6e315881687131c0c1c442258f7e0892230c75508c11a664638e2a8c3b189430e45e58eb6179232bc65700b9041601b810484430b74110466b80ae16ba095c627025505163ae814482cb02240b24181804a06021adc39506b519a63df8bd68ca3394475345b5802a16d2318c78b0d79185e33c8be68c1f1d645cc46058f7e2f822e0c05b192d16ce3df8c088b4f083445e4001855a00022ccccb113850c6e3ae831a8b2f1d645d045538b82185a0acc39502b1069e31381a688ab016c22a44db89b639d228cc4cb1c51145e3aa8c44854b0a9464944f185422792266c75d10450e263038388826b0c4409a42e787620b9a231c2ad0c61114e229851687d30fa434c4457847e22d21d4c09703f5003e0078d5f0fce15941d444418eba36b21e5cae9157a28c41fe8a8a874f25fc39e43a5957e1f2c57f42fb8ade1adc208429d91222ba214acb970c29080657687bd15f5026604c862f0c52297a04ccae10c56293a007c00f053a02641848d5f03eb1fd43bc41398986318204dc18d118902663b18a1f053a080404d8085156a04e404c8b0315d22a9c5838a8d14e228cc19b80ab05c20ac44388bd10ebe2c3436b87bb16e1026609c875f052a1f8c0fa8c55013107d600782950fea2ad419b81f505f50a565788afb14de2a2c57a87dd14621eec36b893919061e8a0fac1f50f76351c3ec41f595320a5451f4139801e2ad43af82d902722ba45538a8d14e22c345198387066e02ac17082b110e22de430483e082731fe43af83dd156a04e40fa8a79152a28ec19b8295870e05120fac75f07ba04e455a8bb503ea08ae27b8a2883eb0cdc25b800f0fea0e1c0a28a3d045621f43bc860905b610ec512414581560b8428c4139956a2bc44b889fb136e29bc54587dd15e61ec4518833712720b8443e887f10e6221c1158949028a12a41f384c10f5605740fa85970b322daa04dcdab1b4e0a543af87d3143e026c5818553160e2a345388b0d0dae0f2a04dc3a5052a1d7c3e98a1f0a3e37ac09c84b709e225f45038a91164a29d436b83870f46251c443893712920cdc40a855d0ab6026a09cc7d3143e2bb45378a8b15ea0cdc61986d70272251c2a088870b66346a1d2ca1515e10a56100800f05b22d8c55a875f143e0a545558aa71ada2ae455887bd0b16375214ac75f143e0a542a98aff151a29c458687db0f7a0f2a14ac00f04020a7455a875f143e0e9425b8deb143e0a541fc87bd1bea2a445918a37070e08ac43e8938852b1fcc14a830d074e14dc29c88ff1a5a33b41eb85fd021a1ae21d2caed15f629bc54587dd0f62) (ReplayFast.packedGroup 6 0x1e420f473d96822c345738597166d1c960138ac48e2314543d146f59292251c63f893703c23a846658e028dcf24ec2f28c7f151a117c54446b396162be457284b70c52080a354c5150f4625244a38c7f126e0784750867b9746380a334cabd15962a1c56487550bca352a323c8e111b20074465891d1232238c48b847f882a18a423f464583ca0ef413e832b0c7f19e4388462d9abe068c607807d01de1d8c29c853f0a82158c0ee88b71d1e04cc0a1860f1aea02c405e80730c4a39040d085e50f0118961df820508ae0ca2307c601047a17f22f2c93b126a31fc5e885e503c106865a081a1170e2cda2f2c515185d16c60778464817b2a7c05e8a948b4b0a7c16e804c8b3f00f4077821503ca01d201ec07b00fa00f20d1c7e70aca31cc0d18cbd08da171a2b8ca7915062a046008a768adf31fc6444451967e298c54e81a908a115765328a9f166e316c16f817d053e179447a455b956e2b3c5318cf91539154e24380eb0937126c19445058a0a2b6a0a4cb2114ae18bc0a4450595ba1ed4527898f151113563178df289a32be459a8ae507e6040a261cb3515ca2d1c3128bbb097b308463240d98f02286406c869114ed00fe01f87310f4912ae50f8a3115f229bc1a08bb2894b1f7c2828d5c893f0a7c19d403f9a6e00fa24bc7a30b62036470f4491958a2a4c67c8a5889170b344f58e8c8137194c185809a890b026459d8a5b0c7e2b7223fc3810922287223ccac714d629343198ac8889f0b741728a46887b0b7462c434386861cc41a18d3705d110be5338a97152a28a469b8be316310e7e1ce839f0b690f7e65283c086eb08fc1ba43d98ae2068a1e6cca706c614f21c8cc850f450136026878486db1024191436b888e14f21b1c0eb08650d0e28a87a88673083417f8d650de2004c07783290b4a1c7a17fc6f304163592177c35705fe196c177807700ea25ea17fc7ed13721acc32b40b181622bc217dc05900ae1b2a16cc71f00ba03ac05642d78e3e235415f8195086a02b2169c41518a10b0e35784431b6a3a2c653836d087a14fc0788ebc84f3194c24b424f8d5e163a124c603001a17fa121c64f1cf907c614f886a839f29441788a8b01c20a7c25241bb8ade32f20d1c78d05861e3a01ec4490079064e14f838105ba122a0c0cae915e22af45778a8b0f622b4c1c086250f9d031618487f503e1024e00787630b3e1614049840d0262397406280e98c8a2c02062c0bd070e0a9c0588d75096e031416b81e90f7618b2062cb35030e174c5fa40bd98da2a72058c4ab15f5024e098800f0b4216743b183090fea024c50680b10f2a188436940938ec634ac007859d0262167c18487f50b42024c5808ce115aa189405884790caa1b4a058c28d0de6154c1eb833f08723512049c00f0b3e3974279813106121fd4007859f0b3a16845448727070e1b4c14686210caa0b4c2a98439067e0f5a02fcd8f001e167c2ce8585187603a4049805f15e22b1c5a08b3f06f61d543df86690c0a1e942a08687129e204c0588b3b0f2600ac745844301f2064c52d876308fe2a52058c09300be003c2cf8b3f0fe2193c0dd866106c5024e3f382fe80bf1d8c0d185db0376003c2c281810b3e303c46e8947110e24dc4a4887f0e8a1cfc2ce85a1026a0f2c02f89ff12ea2afc5858ce110ba25cc19883431b0e090c2ad82d90629017e2c2859f181e23744a4887f0bb616742798adf0162017c56783911539017e09a858511ba251c4438937129222fc43f87450e7e361c02f80928163194c05c40938bbe177439f8969135e27d45438acb012603143fe88050672156c2ae881c81271d0c277860d1861017e39f8887126e1d146c387430b0a147c42e897306620d0c35485410ab61a1c18a83170dfe00ac74585ff01b6090c2218195031a075c02e807710d2218405880930142210c05e80e309de017c30688191862258a0ddc00f0b3e1fc432786e706c62d1a0d1c7630346003c2c281810b3e303c46e894910fe0f2c0dd8abf16162a343aa860519f21a1c5298653049106ee27981bb0eaa2b920ddc4b7181e0daa0d1c00f0b3e1fc432787630dce0d8c24b81a28303003c2cf8e5c81d330ec007859f0b0a06045788b03158e2d0459684b70eb206ec59f80e90aca1f9c3b18b3b115e2a543e48cef03d106ee5788b2d0eb2003c2cf8b41160612dc2d0859d141a283c4c289c90b0a19a430287bf0a82156c2ae86870d2e1a44350881916762ce40dd802b00ee1d8c049849f049d060661d800f0b3e161417d83cd01d215943f3878d115e1a1c6778e5d0a2a1d8c09a83d90f5626ec55f8b01160e2c1454689490f921d6431181cf054e23b463f8dd50c362ee40d5827903010f6625b84f307b21d6456d43d9826a1eac4a4886b054e2a221e6c00f0b3e16742d085851aea0f345868abf16162c0467086050f7e3a1432286870d2225243f88b0510fe1bcc36d876314a633e454643cd85da0bea1b5c1e904550bee007859f0b0a2af45748afb15de0dec17d80e915ea1f24669841515a50bee00785a10b3a1c542cf8afb157a16146ba8af9090a12ac30287f10de61a1c36d8763079907a61538d9c8137064c04d81ed03d2096c0e2424f955e2a546d98d5083e3193c3bc41a38f5e2c2a02ac24f1abe068c6c7859f0b3a161402a840d0e7a1cfc2e985db1a5639740f882d700e6)) (q (ReplayFast.packedGroup 6 0x1fc400e802d00fe12b41d680470ace077435c8d6301ab08b40c240478b9a042429c402d9abe003c00e802d0ec61fac0238079016203542b1856703ba2f7c07c40d58fe22e5406a8553031a065406b40f3972a081c0fe80d7850201da06ac71f06aa12bc26b40798c9e01463f884c0808f357c32787f10052026c019828b181a00ec2b380eb0a7100ee145864f0d72017436d819110b6079a019ca0316ea338438a8ce7114a222c4bb80d4805b1fc412186a50b2610740198402803b193c6af80ef0e5d003e6af801d00aa017c61d8763001e024c0988aad155e2ae45598027156d003e6af805500be30ec18487f5001e16842ce8585078a00a4417809b090a34ac0168e5d0a2a035c5b9803b00a209bc02380f280a339741768b07160a1dc4345861a807734ac72e85150df612140e0832d06ba084c01d826f04da011e1bb81430f5500ee3aa8e5d05da2c0c5838b050d161222016c02d0076011c12e8e2d07ae054c219404787a20f3c0a9825f04b210cc33f403b875e1bfc4e783ce805b0cfc1ae84430d5e315a00ecd5f003a16742d0803b0fea1d8c02885bd0ac615942b381dd00f216d40088b7519c21c545068ce7114a011c14780f9096e1d540164079850a17aa028cd5f00761fd44fe815b1abe00ec3fa89fd003a1d8c2c2805101ae05641ca8d2b1cba14543fa8a1f020a01e408084850d121eec13a8143929231fc0d14101861a300a06bc5a10b3a02c667083270e4d01e672e832d1a563b140dc8947126e0682028cd5f00761fd41618cc100a212d418484b302b2065462782bf00ba04441eb4051807600741618cc11abe16842ce83cd0a063a3c29a83950652004c102863e8077357c00e85a10b3a161401d85410a6215940ee8c0f00a216d46ba80b100e62dbc03c83df01030cb424d4079873e09f2028cd5f007615940ee801d0ace158c29785310b4216742c285e70ec6014472e807902861c7c24d801080a308142198682807701443b180811cba035c05882e90075035e00e8585010239743b180511abe1f9c3c686870a2a34ac499815f12920d0c06b81010b2e2b1c3e48b3a82bf34ac4768e9315ee057c1718ad4810301446af808102b702c403982e916dd040658387c9157d035e57087c9157502063f383d880a300742c28d5f0bce01446078763037600ec72e8515078201e44a4894b04f231fc48a848503360784093834f0d1631ec52884f3149d01e650f803b181e0f0404080791292253c06b845d189a1dfc43a887f10260a7c33483810a4e221416e89f302b60eec0438def0452060c080884e83771d8c6af8051003a16842c282c3079a3a3c29a8645075a38b424d8687065a1c7c50f8e5d181e0f044a389370f0602120d1c2ed024d068657b8d4b1d2501e60dc8949128e31fc49b844480a31f9c0dd8790803b357c00e81a3016201e40d082ed01d1007603c8d5f003a1fd40d183130ac60774141828f0a821d8c16b837700a10a3e1868653051e064436042d799821fd43058399064608b44b080f30eea17fa141c309105e0b5a028c485143e04141d982830a2a37ec3dd80511bf61e0465c851915e50a0e50f828316822d247038a8285070844206802d8a2a121475a829f005a2ba46fb820315a500b614f802d06c62c1c5a1828315c10d8e14f84e71d2508465468a890a0228a2082ca1f153a2a0414f8b3f16aa2d345a38e1f0bb61aca03cc01d1abe068c0828211016201cc2a0856303ba330403c8397072a16d41bb80b11aea0efc38786870da22bdc39e87bb051101e60ee865b1a6a01e2108cd5f034604140588073003a2e544b58eb304220e5c1ca85b5088e3af45d686870da21cf4174c16d09ee03a60748b0284232e544b58eb31abe140c28d8d3508da084214dc29f08c105b651d8a3f004e28e2082cd5f003a1fd41618047020a111c612410592d62e5475e83630a75011e161856703ba10cc10283bf161214cc0b6401d9abe068c607862d0ec600746ba80b1017a01cc0238e4119de068428a87250e2217944a38781104e150429b842b0cda2ce45a18027165d011e023856303ba0814082852d075a0efc31286171361041627488b708ae14cc3414047972a14dc3e6822300f2004c2d381df04760a6a00ec7630c5a357c0d1801d008e00640788215172a14fc1d6856300fe1132023cd5f034618b43b1801d028614dc74780470716287c1748b41161a30fc5738b4f16922a7c0828a828717006c0c6838b175d0ba6747842b0076303c50f808105d21aa4388868701ae1dfc4a486030cd221d463f817113e6380a174c5150e621d2c17485db0d1619b4481890518fe24f4222c67b03c1011e6af81a30ec618b400e8143181e011c32341438076303c6af85410ac6159c0ee80f9143e020427d8b41161a30fc5738b4f16922a7c082c629082a2e0207cc19501cd020601d8c0f143e1bd438887310e960ba43738cb8808f14e429b821f050203ac222860f008e050a01dcc0f16162cfc5aa8b4d15ca2b3c5a3847f153900766af801d075a38b4018c6b10b5d00761618d5f042a13a41de8765003a07940758433011a03e200eca1f181e234448d890d122e236400e803b0062232c48e89190102238c31486d7082a12dc1c08193020a343a3b2c44912d6077422b8b088e4b1cc43a583810e4901e6759844912d6158c20589b11336) (q (ReplayFast.packedGroup 6 0x1bcc677876309a205140808105024e30e403c8a9280270044019800f1abe1fac00e8d750622004c2c2804706ee0e74133826309a205140288621060e1e944a4894711da21fc49b8015010219fc03a810081032bc455e81cf14dd0056310814500fe107c3438783065a372c4ae8015020213b408240158872102c00a40778f4a309c3c14047802616140088033001e357c3f5801d1aea0c443f884c10c4200f43b184d1028a0c1c0808105007e01d44a4403d841619fc016c83301d60caa009c0110066003c6af87eb003a35d418887f101aa18840098377073a098c2688145005a1ca404d867f020204140ac8075007a01dc44c89490d421a4434f87bf089e021c5fb8989139a089453d402d873a05141bb8ce90d0e04c4080810502b201d4016807680270354310801100fe107c019800f1abe1fac00e8d75062208540238733095e3814009876309a20514080810502b201d449d80770f7e02042a080d8810301fc079826d0382006c226853680ef2b1c5268a6b159218cc543407591da31fc2768dde808f1fc402381dd03fa0a1c39c8457064500f6677807918720fcc6f38479005b252449d87bf084a1ee43d1401580f601fc4cd86ab00ee067468b401390a6266c03b4011806600740078d5f0fd61fc407c803d005a1d8c008872300260eb410a80470ac6159c38f836d01cd004e38e800d0e4601f401d841f0e0204cc19c84391336172438f80750cb60772008cd5f001e0074019802d0ec61fac07c803d0c42020425784ad02860eb40088b750f16280c00a801319c21c9c5068ce7114a0ef41c08e6511c1050e38f80ef0b620ca42b381dd081208145ef848681031fac3f88143075a085404080470e72158c2b381dd02b708f407341438fe21eb40778081064a09f4195873906aa07743b684a0805b357c00780f9007a1fc401681430e461d8c3d683ac828700b46af800f01f21fc43b183ad0266173c1888033003a003c6af87eb01f200f43b184d1028a00b41d683770c4235d439485b10a8207740a18101020a05641f98de71d5a1f5c49d89490f7e125a0a1c2050cfd01e65808ac5130227145058a77096e064a016cd5f001e1fac00e803301f200f43108d75062200b4368803b0ec613440a280790de20404082812782b213b44748bbd09e6049a016cd5f001e1fac00e8033005a02040a14159958a1efc691414596822bec5738ad1166e2a7c5418a650682113c14f8e368287357c0a184ad03c5050e6af80f90fe21ce4098842706ea0c8c0a0cd530eda006c00980638082018a098c66b106500b60078d5f0fd603e43b1821501de00b2082cabd0f7e0602080cabb0f7e141207cc59d0b42078a01ec033003a003c6af87eb0fe203543b180f9075a01f407781010e0200f419c84071c9e01d424081dd0e3e196a080c239095e1c7c1948bfd046604c207ccd5f001e1fc406a8033003a1fac10a808101f200ec05884ad1ac61bc4023842703ba02ec22a40f99a8a1cdc38f83bd0d9a109c11e848681ab00cc007805180a2357a046cb0b15f22cfc59a859715c9020606a829680f31e2c2858a030d1a2e3c506403b80fa167c3804033801e357c3f886550076003c6af87eb0fe21d8c32a80330b3a16840f1828b0052007404683770a5a358413186db1a8a079c343823d00ba03ac194832d1cba01e455e8a8b15f229bc14e824680f304140408078811b1fac3f8828b0caa023436d8d4502020a8c195820b084d00ce6af800f0caa00a43b187eb006601ec14580f9061607ac0f68d610366063c10a807703ba0a0207cc00f00660a2c03d8d5f0fe219540148763003a1fac07c852d1ac21b6c6a281e7047a04c60ee82230d9903e600780331abe1fc401487eb01f104266bb873c81f30a2c32a808d0db6351407c810181d601741ba85f881f322dc29c408d80f601fc132885b06560c8c0f380eb011900ce6af800f0fe21954019803b86161de2019cd5f001e1fc432a87630fd600ec1d68033095a011c2b381dd0522358c1198375064500ee0078d5f00fa00ec38080ef0caa1fac3f885b10ace0774148873704660dd4194403b9abe003c01d837701de1d8c3f585390e3215041028329065a087404d807901022af4537829d01af1efc66d408185da020204dca8d05da2a2a040c97513fe26ec55f8a71093e28ca03ccb0b15f22a040a28a42807703bc3b187eb042a00b60658141029e0a8a00ecd5f001e1fc43278763003a16742d0802d016201e401d852d04ba098c60687370d76163a01dc03b01d610d435c845500ba12bc61b8c0c80770c94195871f04b23032016cd5f003a16842ce8763001e193c3f587f10052026c019828b181a00ec0758081001e357c3f58763003a16842ce87f10c9e00a404d8033005a0a2c50f85851cba03e406b852d1ac21b6c0f581e70d0e040206bc00f1abe1fac3b1801d0b0a1fc43278029013616842ce8033005a397407c828b181a00ec0758567143e035c343853d06563a3c130860103d604060b882db02021d143a3810912e227ec4db8abd1516064c5374109820a0a7c60a410584562a32080ca1f01f2040455e8a8b0f7e0e042558c22820304040828abf14e228cc3df8cfe820b281425b838109ee1bdc51d4101950e1efc21740f9959e2a741c08e8281af1fc436d8265065500b635281fe803b1d8c007864f1abe) (ReplayFast.packedGroup 6 0x59a132cac3152228dc1fe8aaa84c736145aa426195fa13f451a425f96021d64574423986520c8c09b852c844b0ddc1918134838308940e08ae8826b284409a8bb6845b364475182d08457274c57e4229951e0e04560422583823492111cacf0a962af2110cb0b0f7e2afa072c0e51d0108560d484130db21852109c4f11ca61492103c27d16fa0c9203ccc23070201e44a442059522162454742039a322edc3d141ff9bc6359a0fcc7910d6a20f20f6cb410c561d5c54f81a905be0a7c51089dd0f02184c49d887f04e62a7c5a081eb8352267a0f1c40f08262daa068c29f11d223c45bc885f17b2267c0ec80d10565078634a8b1b1652150c57c41cf894a39fa0e4c78f0f1a0d6441e41478682051a0e0c4b9096e2bf2074c0e9161906ee24784990b9d06ce1848d8c836312e458e41a38fce1e3c3c685790835068615f88d5016e08f402e419d868209ec3ea8547077104861a087570702286409081c91281066e179838112de064e43f8120831f2aa44e38a7283172a144e38a66830b045c2f1418194560a6c534416d97a6121a0afc33119bd056e13d8a6280a71e44029878c828b21f44cf414389222ab20a0cb35180e2cfa09cc1b11146114a098c1391171049e01481e6823b062c2ff410996722c1456f82d314b9014e68a8052820b0fc43c840f9969a298c63d8ace81e717d400640e797e62aaa06cc2f1144903561a085a4819728ec58180c58a022b7204dc36f193a39ba049c4f9145d02363a98b00810f2b1c5168abf157629340408a86810b3aec557400b80161762026c7570099020620a81a905d6030c2878c508083010453b407990fe10f203acacf07022a72031c7610079017e5868a83153e24e4522404195de01043a84055840a1aac33f405195a237e453240478fd227f2020ca77053e2a4a01ec75f001d00ee3da8adc806705b4521402d8c5631ea00fcb41169e2b4454f8a8314ca0d0413d81a9044100766078b3f16aa2b3c54e8a8114c6061c227829f002706a41c840118c561062007cd5f001e004402a805f187603140498d8e8023357c0078011002612d41a58309057e007421a83290c12102200ec34b096a06340ca843503ba02b429e8e8f0485004e008800f1abe1fac18887f1143e004c1cb8393072a00b430484d103c603e402380330de204c400f801c80670054677808100f200ea016cd5f0fe2193c0f1859d003a124c0168d630d761ae40ee81530bc10076256859d0e760a4c1e181dd0b99004e0078d5f0fd6287c008801d002618240428763008e00cc36886f319de005401d8080802b30e400a8ada807733bc02080630fae13b44748bbd08b100ce0078011003a004c6af86090fd61d8c0238085051a287c3f8803b0c4200f467780330d0e02041a8808700a201d40cf81ef04d9021e37087d680a30104677805100c61f5c25e84ec80c72c0425b806281032d045868ae7150610542ae40798fae1b84749406396022cb453b80631525014659c8b050b2e2cba019c28d0fee12bc019403b851a1fc46a2873b006733042f585bf0b8a03cc1914013851a357c3f8864f0026303413281f8803b003c6af87eb143e0044188801d0da200cc304876309a203e401d81e3095a124c37880510c421c74006845b19820d4419181ef008e01d40844047951629bc14f804680eb33bc03a8041120619bc6778d890d222c045968a77096e018e14f820280a3003c6af87eb003a004401987f10c121d8c07c803b03c61bc4677849306221344368802d1ac61a1c028835100c6240c33781ef0645018e6778c7f00c630e4340873d00eb33bc63f8063187201d4020406396022b6c5968a9305a62962020c04114d9014622b85368067357c3f8864f0c121d34380859d092600b46068d631982350435c402d8526077429b401d801e357c3f58011002600743b1803301f208540658ca903c6007c2138141005a07e2023cae915e22b4c30e8aee80832b745448adf15b618cc527402d80b6158c016401f895a1fc400f800d03ba0a042e6804102a611d402e40338872140a00ecd5f00261fac3f8876301f2085400e80cb1952078c256873b0e6a0a4c0ee86cd005b0a0421f8062803b03e42cf81e3095a04c439a40139abe1fc43278609002612bc660801d1ba62584191401d895e330435d86b90e5a07740a980eb0cce0472009c73b0e6a0a4c35c81dd0bdd00460078d5f0022004c00e826504d60c8c38f8355095e158c3f881ca803b357c00787f1003a00cc009876300221fac6ba802d06ee097413180470c420bfc02884af0e521c7c2c783a302e201e472e8cef02b204040828bbb11d22f445de8081010e1efc3cc8ac7183a2afa043c4f309e9020618387a480f333bc57c8b3f16aa2a7453181a9098501460078d5f0fd60044009801d00661fc43b1802d04c6097402382ff0c4235d46748687084e014403c85851cba0564080810507e60c844a48307007d01e6131807912ba121c11e85ba80f31c7c18e845708ce14ea028cb551c3e0232023cd450e6e1c7c2c7895d00ae056a016cd75008e0cb40168621007a021472e8159060e040408283f309ea2d9c1a7402d9abe011c38f84af0059011e192832301d603c42048486805b357c3f8873b0e6a0964143802d084e07740e5401586ce2cb2009c0110066003c6af87eb003a35d418880130da2))))) (q (q (q (ReplayFast.packedGroup 6 0x21c0358ad314a228c453781bd01c20bdc0c040878422002432a80870333293c4338a52810f05ec2e98ab500fa06a40438ad514da28bc061875b05be0fdc167408782f6174c55a8087144e02060408a70810f0024324817b0ba62ad403e86550c421d6c0be82df033228ac146881b010d06660d4818180862e7a0bdc0891265049e1bc825680fb01ec03e81c082372c4c25c8af080fb1d8c40d804100f6002432486550c4202243f28109157e2c0456a8a8d14a62c0c5538cf900fa058c53841098e8e1d0c25f8ad714aa28d454780811625011e56b85011469006600c881b001219243af829f02361d6c00c86550c4202240238d5f02f633bc2958127105a23d44a388ef123e042400d8add14b6314c57840718fba2bea023c07b0012192432a80890fd6011c62586310d0e1a9c1bb8070824f33bc45c411b8032022456d881b033101f63ad888111f2204443e88eb0ba606a4628817d1aae108c0e84019803201ee00486490fca17c401e40198012195432487e50ebe0f7402f8041026a01ec00c807d129221fc05cc26509f202e203ec7e510561eac08d86d10496261a03dc82b0aea190c142405f81be0532020c7e5048a20aa00cc135154e2bfc51983a514e22afc54681ff1845003e03e807b0e01002600c86a70fca049c458875f198e1d8c55a80890f222dec26f806b0ec233bc00781c10e92220c5ec886b1292207c1b2813502260cb4020818100be0f2c08d82ed0e5629c455f8585001106065428181154901c672e801519de01ac45c89470ff606943d980710f550696035882d11de17b40de8da10a1228d451e8a2f0baa18e40d241b183622bea093c0190d7e20fc04486a71052357a08dc75f0b0e1d8c3b087ab02361b845638e551642262c589411b952e2b24591898b1629006e1c387c280331f943c680190af215f46af40198ec61d843af87e50f1a1e3c08d808900ba106c4058cbd046208ec11b8135156a1cdc6b186d104d215d42b2806b03821de416d821d0036049c00c89490f56018404285d30e9222e444188f5017206d47134085960616445894019956a21d400c80848037096c0e287010036330a134c7e5074d022635b864f0fca17f4044878c84b709a412d8736822b233402c811518490b4e239823d10661ae4366407385d6004a035cd2b0e9e01cc035425f89260fa2039cd2b0eb201cc56d80731a5613cc12f407385a634ac16b875500e50b8e00d846a85af357c3f381a305860da42f142d39a561d745138d2b0a1a0d82161c78f0f221b0c41e42b38b221eaa151c08115d107b63528dd283cb250c3d0410d894e07b2028cad106821a1c3528433169e18642128941102601441bb8d35021a079214bc6f10de602c2148c3e30f0109fe31186d908f61c4a056c07d0159091e4e98ac1048e2a3a12bc2a707ee3642129c39d0a9d091665e87e50afa22c2117cae115ca2b6c0138adc826f0ca41918137075907de36b86e483eb1ef42c48c0a839315b401e41bf82fe137c71780b30c6906be2ee81f682ff317c66e416b8bfe17f40ca840100b905a605b81438aee137a092c477169d01c659b8b1f0b122c4201ac0b709c500260b58cf3001201c41768a328013170c0e08797026a33d44358749111225245ec88830f5609146f780350916363c12b832f062e33940a1812502fe28d451989e1001228f46f4851d0a922062004ccf517b20cbc0a188830b561984004876102d101c627b807113dd05ae67981c10f2e04d467a89a913da258c5498a8b150e28a4542833b05e602ac1978a9d056201c4438868f1d2505a65578ac7152a0ff451d414d94662b542868ae881bf20343e240c982d206fa01bcc9d0ce500d601a8037133e26a205dc30903e9022623784108013223453f80df062a1d74672817f02ee268c2e9882d11f2204c44183db00120194166886910ca2184424885510da05340d783b7077609fc3868c04801300d42e98813111a1d74672817f02ee0ac405382ad1c7a268c53f8315105a037c03288691072212400480c9029a105c1f783b707ca0224216882080e305ec3f38071065a072467a814310e2143455180bb1575050e18d829b150d02ee5bc850d15120ff456a40718f2215ec43c401990fe21ac2e98142802f0d5c05d8017003201c40b580b50c6e016c20284e0815b01fc1d6407182d602ec1ab80b51932065441f84de80af02ec00c801700ae1f843f48063015a2e544ac847d05de01c205dc0bb02d71d0402b40bb817626e40b585e3016e15440d0c5fb09c905ae0b580bb00ae26e43f281a10daa1b220d0c63b0e1105b626e84df08e21bf20b5c0bb1372015c1ab805b0ee6068205dc05706ae1e240568663017620fc1178773057902ee0b6816b045e02ec08c8773057d02ee05d805d057e18dc23787770bf9015e1ab879100ae0a44056c56b00c5015e1ab878f0f2211cc056801700ae21e402e8253013e170202bc057023218da148c3570f1e1e4423980ad0cc608cc41f805d02da04640b58636815b0d5c3c78791178e178c361810f17a6063405641f998261ba424186148393072438381f8851f06a43d1839112921d142b7428d85423312145c17d1155066e14f819a828f1d5c1c082dd053e051a142c57509bd0a0e3fa828186e239aa13dc11b0b0109d605b88a884e7162c7528a9e84db11c440540f381e6) (ReplayFast.packedGroup 6 0xb407c8ac10a2e2af2066ca6314a2145c52a40b980d62cfc54a8ac715e2356404285b2816f02dc2bb81a1099102b635780350e3e10cc0568325021e09d46af40ad806a032435786ad0e3e03346f286a5181e00c4219868706ee02b4075820b0cf20eb409d80e50c6a046426480b7017104662fd82f481d703241bb86af006a1ab438f8de50d4a303c01884330d0e0ca40878275017302e41ee40cd841a063469a8e47026d032601a82790d5e1c7c21986a503660c2425a864b019102ce0628a3a8137295c2c48a5480e72d5455b8b3f14c6290c2ab8a9d054e061c039407d9ab22bc201ac6ad006210cc35286870ec609e401a854108ae04645e982bf0bf60c24607813504aa275c57b807d00d602cc14480378dae021201ac03108661abc35686a50d0e00dc46085fb006a192c13c809b067e03260ce83d7039e0f4205cc06b0d7a0784614409b80d61d8c607813504aa01f40598585010a161c2e4849d15ee026c36b8203128e252c49b89150f061c4c38b862b076a2932059c06b0ec6368c4a389371b1e25cc181403784f21d8c356803108661a9434382db06121dd43b98c0f026a095401b816915ee01f404d849d0b8e17441718a23029e16a203ecb3f0ab6320c03e409b80d6026c55780850c0a2b1a04dc6d7040625244a3894b10fe24dc48a86ef0e26145c3158a54806f1ab43528c0f04aa04d435e894910fe02e41f040318866032401880370136357c0e4863a81371d8401bc0c9137900c675286ad0d4a00c4075809b006e194204dc0311d4a1ab435280c90fa6394404d8aab006e0fe204dcea500621ab472886a501921f4c01b820f0142144c53040378d62033464e809b006200dc0c481b702de19e45cd40378d6200c40668037193a10cc31a80b309bd033606680eb0e1502ae55c8afb148a299454182f7015613c2075c761013503360648506813703245af8ea50d5a1a9406487d300621a1c04d8b4d169e2d2c5598a7d138e24d45e88dbb0ec6368a04dcea50d5a1a9406487d300621ac434380eb013616144de83dd0ec6368c4a4894710fe24dc70480cd0aae1f42066c0cd1d3503ae0648d5e819b1b5c0668947129624dc48a89c701ce256c53640cd8f422dc43b181bc8193024405440a1944e318c515403788920ffc01b4091886602840488761007a02dc04140a18d621abc37e808300c5024635881dd0a7216143b18761007a020c219811101461ac40ee87cd00623a9435786ad0d4a1a1c14c85d10ec21edc3fa83dd026a02443e38a8114d6181453440919b4633d409a80171292084c43f87d0806300c40918062806300c4064843301d63a9435886ad0d4a1f040fc81dd0b421674058820b0a7a112433a849b0d8e094c6b5832d140202445a78b5315062a7c05088630c69028668b81710312190431e8a64812300c40fc85a10b3a10cc07586b103ba02c429e8449041619d43638a010d5e126c660832d1ad6094c75280c90d5a394435287c10b0a07d45a68a81153a2b3c23180cd014218d468b81710312056c04841f982462d620fac6870cf20cac1948377065a01da091c43301d61ac464e853d0cf20ca46b58128806310cc07586b106de018c0188b58819310cc07586b103ea19e429f86b103ea19dc21980eb0d5e1c7c24d8ea5069202c4091836b092a12cc27f835f17a6032418485f70c3e1daa0fac24f0b45048e75281230d5e10cc38f83bd0cae046415f82d50159073e12e8c4e837310c40dc41c58a8a07d20dcc9830df219f20b2c29f0ba60b7c313828a825b189c0d4885910fa23d44a381d5025a069c0fc81648327064c44240398ba6166c4a2894905520aac43f8c7f05a200e42f941a58f2215fc43c413982722c8208fc11f0caa1fc43bc80630616069209cc8db165502360468b0a823f018c08f830b034a1d8409c411f8ec2047c09ccea500ae03a42c184fd0065047e08f80630106059c2b084db1a42027c09c8c9119aa0b641fd863482730694031411f80ae1b14031813902ce0034041856109b63484077809f03720c2c15d83530e3e047c1fd859d005218d461a80b08373018c0d28139838a015c75287d30ec2160c1968e4119de018c265851f01d2373c3a98783127624f449a88ed18fe24544828bd103722d245a78b411ae6117c5c1827f027106e62c581b8838b015c6f24017802e28a453382f3150d070e5358381150506f654882731519069604181670ac219720cec7f51abd05ee5688b2b14ca31a4573405780c6015c2ec84db1c1d015e02b856b0cbd058e13381c2803301ac2d583f91b4a0062070c60714d6291c5418ddb07020a3a06cc29f058e181c0358b89070200741c8834101c206a44c9854b14a9024614f83810f920c02026c06b156a024406c83f9170a013206cc1cf040102466fa80908113360c59f408786e60f1c13d8cf080fb193459f407b8a960672019c033148901060208a2d01b2289a020c04105ee0bcc526404194d60bf4523401980d63aba00bc2e70b8629aa004c7630012192406580190fca058c00c801705f2002432a808915de2b4c5288a8b14622a942e982a70545006617c80090c921954310817b003201045698a5115e22a2c5188a6f037a038417b8043053e0a74494401980fa01ec0048649010e29e454a8019010a06063af8b40810f2ad40bd82f900fa002432a86210ba6)) (q (ReplayFast.packedGroup 6 0x37c204fc3310ea60de42e98607054e06a421d80ab10fa220408488eb110e204457e8ad513fe26ec51988a7062e1314263804301ba027a040ca6714da289c0408a46819b152c3ea885c818f031c54440c9858a289c1758a66816b140456d40ab8352049a003c00714d5029e3048a48814316343c2409f82ea076202cc059095e11bc0e5409b801a059a04ac29f02fa059409640938c4e0a7c0be82af10ee21c447c8b7919121e6c5c8408f8e6e358c380408b8116024c280808e81272c143488b00811f2b7c3488ada811728f43488a38810f17fc0b58195031a02da03fc7e70aea13743c8826d0f1901ee3a2860d059d01de08b870880e710cc0b5407185d60342035c7970201017e3b8839a80a33a94653404d8b421c62020c7570d3900de05a8634806303c431a402d813e18d2010ca31146a0cf452140138026017a00fc6a50d5a004c3af813c802700b401884330d5e1ab43528687003201dc3b1875f181e004a00cc0ff041213f4049401396e60f740098a71151a2c1c55f8381006d004e0098591048e29ca009c3c1128e24dc009850114da109455d4013944e109451640118ec60064008875f0d5a00c401684330d5e1a943438485003e01dc009808900422d545408a9d14c6061c14f82df03522e44440887f11f2252430a87ab12ca2c2a010cec51cb9004e03b806b002601045a08a83163a299454f8afb0a960a7c16f878100422e42020c077081a004c03b80410dae2bda020c07700d61fd4144854100a1007e00c875f0d5a00b435287d3003e004e5aa8a81167e2a7453181870025007e3af86ad0d4a1f4c2428019005a007c39f8757150629e46ed8d0d190d007e3af86ad0d4a1f4c242801900220ec4018802d0d0e0fe400f80410f4a25244a3894b10fe24dc48a804d14ea2c845488a57053e3772026cd39162e2c4c0e68ad6808300c42c34019808200646af401f803e2d5200cc01900820ddc008875f005a10cc35686a50d0e1fd40a9804d00e20254039807b0155013635886af0d4a330469a83d3032e023c26982591d1e1a1200cc04106ee00443af802d00621ac421986af0d5a1a9434380191982357c0a98155011e09643fa870500a100661bb80710116013400c815302aa023c03f8299022a17442c28541010e025604a84bb16a902567618556810f01ac03980ab1852368a00cc06b0fa60062026c08b065a09ec089809507aa0b6c04387d303c201340394087810e174424685ca812b1214137808f00fe0a642e8806b0fa6083c1d081f3091201ca045c06b0f6e1fd400cc3f900322aaa03dc0a109ee3a52020c0110ebe1ab4018802d086603dc35786a50d0e121403b87d30082083c5e0807b127a24d448a8bd11b460814097879f01360e1c09285ad12ce26b434c8aaa80f7039c0c5818f1a720e1c3ab8a6880831a943578433002201dc1d8875f005a00c407b86ad0d0e010203bc7f50aee01460a98334808312143e98041169a2d5459f8b1b030e2b940288b2880831f4c1888485003e010453e8a731bb629b453a80518b1207946354041890a1d5c0288a5714be01045274051890a3ae43ab8051161e27044be8a0716422a4456c86d7071a0e3c03b854d00f6200c5b480d31902085203dc75704ee0d142444077871a1e043098c0b127a128c04589150b5a200a028c04115ba2b5c36b81c4808301042a284f915f9010625387810c2624d449f86d70dbe1b743cf8bd111be272454a85b71a9e14440a5401f8fa62d3c5418a6515ce098c0868b2a80231ab4018875f005a1ac421986a50d0e303c242807b003e1d2c09a80c900ea00445328ad105e21094028893d122a02dc0bd40118d5a1d7c34386a5006200b4242801f00ea03243a58c0f0e6208a436b8011149a2a1c55d81a9157e1b9420a8cae803f303c00e801f008235345638a6b149a2a1c009c29f05be004a020c01f00ee26344e88a17167629f452f8a99008206a40c94077803e01dc5338a49152a1b5c20c4077889e00dc0708a78806f1d5c5d18341126a01dc5e880370f4501ee2428c0f019a025400e80a715062c745328a9f15a22bec16f807a814f007460780a701aa2a3c5338a4915162e2403d40d5981e029c22780d51bb61b5c14f89c9141e261452d807d0241035660780a7089e01ac144807d01b20382053c06b1a9a2b041118288812b01ac064809500ea029c39882290dae004455e8a4d150e2aec11185170352184c49d84210ecd025604a807580ea2d5204ac0c9014e025439840c98386299a04ac6d7045201ac0088abd135e25a45268a870192088c28b862b071a0a7c0d482df18162e2c309893b0bbe177404588bb10fe200426c8095133d004636b838100222922053c06b13ba265c5108b4115062c745328a9f15a206c457d854b0c560a7c06a837f08320df45c580a70db23832066c98d13a2285c5a68b4f14fa28fc54c8c8b1596127c57a40c9958212e455e402d8ebe00b205bc577037d02b65ea8a2d149a0bac5434035831a05ba016c763019200d413c86af006210cc35686a50d0e02b405b80e507ba08a401680b98b222a341c08abe805b03943a580b90dae303c1e08947129624dc48a8303005a0332072c06b181e2bdc0728b5516822a7c57d8ad1163a29945228b0d018606a45ea854b05a200843c040e581721b5c3d18947129624dc48a80cd0c56) (ReplayFast.packedGroup 6 0xa52000c21d10e624dc19b875705421e5c010802300020ac405184df0a823254001c7bb06321dc2000c00300021fd4010876300461e5c4438937066e1d5c3bd82ad05b61de43b08007017a0e1c17083e7147e07bc3dd8599138e395c2a086870d0619fc26e809b04bd001e3fa82db0ef21d8c32980048003008c0008873126e0ab406c8acb138e1a5c3438ac5000e1d8c00b400781b21d5c15684a902e217fc329800680470084001800110e60cdc3ab82a10fe2008c0128ac50c9e1de416d84a9056205c40518044804b000c01087610002008c5638873066e1d5c15085d311720ab43b18017157e0ac425f80a301062b02011c00300421d84094888710e60cdc3ab82a1055a1d8c304800509520ac40b880a30106008c4d58045162201044e289db1a360e1c01283e6808b193c0a18720808306bc3718b2d03da2ce2012c8730eae1d8c30480050562025c07d8173014605c46f7893702f220142a688650f0e1a1c3498065049a0944165887f12921eac6e9808300c1008e43983370eae0a8400282b1095237bc0948887126e292451289a114b6295468d8387014a06bc1f3821b02ba341c3fe854d109a1e1c34f8182800b0ab406483f51491000e07f8023000204a44438937066e1d5c3bd82a10f7a0d1c4e387850d0e11742a080050bce01040b88025044e33dc0f6882110a2000c0e38609030603c40ae82711a41010649b8757066e1ef43c28541004221cc1508044800b24dc3ab83370f7a1e144e3845d068e008c3818129110e0a840458661000a260444e8d87070e06b2002c9370f7a271c04586610eae0cdc3c2845d068e2f3c0118021000204a40b0804112f22b04410880910d220dc002817d0c122952002c4cb110e21cc19b87570542339415a800505c2370a020c9370f7a271c0458757066e1e142a08023004221cc1508045126e1ef44e38757066e1e142a081610cc211741a38bcf000204a444382a1004a05f40bb85e910422024434884103f6036c29c858500921d8c02040498eae0e1c0f483e7013a0122020c0a7150d008e3cb8129110e21cc49b83370eae1dec3e989c70f0a1174020802302c231745928a3f131a2f3c2ac882110121d8c43488411532346c1c382e107ce12a4152804980ca01a40714041926e1d5c19b877b0f2e1f4c3c28541138e1a1c01088730542010458f80030ca617fc0b880459c320ad2020c7610082008449b8757066e1dec3cb87d30f0a15045e78261054221cc4e38687024901063bd8797045e13e4074402180c61d8401040238f7632da010c87300422bac51a80e51b8500860108d2b00021e5c49b8337067a1eec1828337126e0cf43db854b0542008c56288730c1229640248a38804724dc19b87570f0e1a1c439864f0bfe05c467282db0ef1008649b83370eae1dec010898515e22724589807d02361e1c348869f0d4204a44438873066e0a8422080450bae17a468381fb099a30f2010c7570542174c0e088b88003221c49b875705421efc5d1837b14321a1c1f38c1703de000401185e7011600843b0804115e200f42e9812715d501063df837b110e1d5c49b8ba30046179c04580410542057c60b80db1432150429e85e7134d010649b8a1917461a1c443837b07ce07bc00080230bce022c2a0867f0d061bc41f484dc804321cc19b82a109960c6c01080e10079008649b83370ef60082011c0010e0624dc50c888706f6305c07e8ba308ba1a1c3ab82a10f7e361c0948873066e1dec0118def09520ac4410817112121a8c330808b0aaa010426584cf007a227c03e4041926e2e8c00087030eae0a84443837b0f7e361c50c845d0252305c07e8873004637bc41089090d4612a41f3866510a205740c181c7009e235c49b8a19110e0dec60b80fd174611743df87570542000c45c85ab0a46157a011c2f305ba367a000c9371432221c1bd8c1701fa2e8c22e83e70eae0a843df8d87025221cc19b81210046025c410881d10322144434883510760004025892b0082339417980af019a133c071806903ae22e2020c15d0082060a025caf5063628fa020ca1901fa0dec3df8757055a0c440e38e99008220c4032889500d21b7c5e880e30a421e9a000c9371746286422e888706f6305c07e875705421efc6c38129066e21cc1f381210046207441a882110a2206404b84cb015e0bcc254815d0002060c025869713a204c458341218eae0ac415a82f105e600940ae8a3f104224ac090412993ee27fc28089e0824f148c45c412589be028c15a81710491012e2f4804a82470e546da84430a05048642881828233046445981a4823319c43c641158ac216c2089c7d91781043e11d811700b902e63d080b90f4504360d386eb07063432042c0e900c202142c88027163502e605c8228820b04fc00483aa820319fc3418493089503e66c086fe8017002c01e40538aea1f9c03f84dd020a014a07bc5750fce137419981a308e2106a078cac10a8a2b3a075c76101d614540c0875f071103ae28a875f169d039e0c38b3e81cb0cdc14d40e18dda19fa06ec2c1032a04a415f40d98ef61d7c6074005815e00141d4407594f229ac523879714fa1f24315807481ab2cd43dd8b3080eb29ac53c8a67089e038200ec0750039034e5828b0314a62a342ed871b0d16349c34d40d180ba317c2e3846909b902ae19683370646))) (q (q (ReplayFast.packedGroup 6 0x1dd4184830d004e032c3af83dd16e6000c00f87610ebe0f74003819900d206a42428b73001a00b456a8a3300be29c4021829f0eae0e441bb802b02e225840ec80ab10b221cc157402b8ec218042ff840100260e64365402780160c3403f875f07ba1d840158a5b14b2297c0138a628057002c186807f06121d7c3b0857105b601a40748033018600ac0628069053e001c3af83dd03520b3c43e887f02ca252458881f7166100ae034829f0ebe0f743b08089005606a402b82ce80171d7c03f83dd0ec2002c01ec0e9045e1404019400b8fea1de43b08653019606643b0875f000e01fc3fa87790c42194c3b183dd00162dcc0018021007a00b417d85f5160e034c0bf84e103de12c411f8e6b0652017a005c07f0ebe36fc005400380060f72005c00b038e1fd43bc87610cb2002c3fa87610026032c01ec7790c42001c034875f07ba06a4010802d12ea2bf45838ad51466165436b82eb0086010401e861103561d141c88377071a0e1c0438df1017e01ec494888102e2204430181db080209bc66083ce807b01a43af83dd11fa23e442f8883129607640ed89f90f4605c41378df106ee00f2020c06903521d7c1ee86151a1e23f41bb838710be37c40ec81db02e209bc01ec603079e1004660402d8b22011a010c0690ebe0f74006801f8dae1a22006c1a90f42252443f8c7f0c2206ac30a8745001a25d456a8a3305d60e44060807b071a02fc043400d8352105451784eb0ed1002e0cc87f50ef218843af800700fe0f743b0865300160034010801f16762cb458986970ea600b436881070f42302c033894b0a8224542e3849d086d00b63b0875f01d212fc1ee8007004206e426e854118be0a442158994804303a42c88085162d007e3af83dd0ec21fd403f87790ca608bc074801f0dae16e200fc75f07ba1d843fa807f0ef2194c11780e9009a1e82006cb3f005e039c18f8cd10281002e3af83dd0ec208bc074800b0f7636a2005c75f07ba1d8411785b901d1001e3af83dd0ec200f400587b7001a00840168041181e001c015830d003e1de2015ca5f0f76298a00fc00b0f6e1d8401e800d00421d7c0168041181e018c3e6816701e6026c3ba81b9086211c436786ff173608fc1ad4007801a00b40208761007a071c00380f30cb1001e006802d0082002c3db8761007a00843af8089038e0264607806907ba1d8c3bc80bb05b6074c00f868900561eec36b8ab50aae0c7c003405790fa059406a402d80161d7c1ee802d0f7a03fa016c00b0f6e1d8401e800d00422dca00dc165028900363b08057001a018c6f2805700161d7c3b0800d00c61f4c082860900d20f743b187bd15fe295c63a802d11fa220c00d879d146e00c606182eb05a1006e01688f912961d84006806300161d7c1ee87bd164604e459080570fa600f464e8105052615a40e487b700d21eac00d83771be222dc077834d02ad00b6005875f07ba1ef43b0800d00c6015c3e981050c121d8c0a48ad8801b015c00587b70ec200f4034875f07ba1d8c0168031027e303c110808302ce047c05184db07da348418880ef0862005429b85850b3a02c403080590dfa07f4143800d0e3e0894343806b0f56252463f832114821d4c6ef406b9c3e1efc738400d801a1de415c82b70481018600a8e77020601ac3df8159158e1054030404b8096025201cc1290071021e025812903c501460258129028d00fe094804b033500c600587b70ec200f426e84df1a4200c4006828080631d8401e84dd09be136c690816d047a12d4735402d80ae002c3af802d0fa6193c3b0803d020a1edc26e84df0ef234841848e6a805b015c0058761007a1d7c041816701e63484141808702161ae4607400b8ec200f43af87630032018c041816700a2348426d80ef01161a1c0b6823f047a08cc191800b01e638bc141802d1ac205ba005c16707da002c1ee811f02c631bc018821f0432161400a8395007e1144691808f1291022e3b0803d0032059c03180511a420fb4041800b0ebe0f743b1809b0506021c08f8431002a14dc6918585007e11444a4808b011f1d4c1904087821638bc0bf811d005901463b0803d0032059c0318041010e023c2188050811f021c00c80410ec2018c3e6803d02ce002c3af84710d9e08fc04786ff0cea09ac2748b9a811f006402087610016021c01e81b902cd00ae3b080630f9a00f408a80b104160104041800b0ebe00ac0288e2d03be048c33f8443040e043c07c802c810f0064020876100c61f3401e81670106002c3af83dd0ec602440798401004a09240438961021e19fc37f81df1be22ad408940418ec200f40b38063011e02440798e2f080207b4012808712c20102047c761007a059c03181d3086205a47368297108d019620085fb118101364a48c7f0a0206d451c400f8bfa10041ff80410bfe1fc43af8761001e013462f817f09be35ac0888064809b1d7c3b18761047608d411c8323072a023a020c761020219fc03182970082047402640559a16015462f84dc80fb193c35c816a80d31d8c1084067893216a2032c1bb0b52172a031c561007901862e98a6b149a05f45df404b809626ea027c7f10026090c39a84ad07d219f2005c7e70015012e4ce8501136501262b98066808303b423240258bfa17fc2008189032202dc02e4023831206440df402182323282003cb910352) (ReplayFast.packedGroup 5 0x6a4056841516e631443a988f511d62f342808a2d146a002e1c087bf021a00e2002c7610196002c62f82170a82000c0048e7700d21d8c00f80170762182400d84bf1a0a0a7c002801d145e28e451284150ba61dba00ec29f018602d42e9874911060b3c28081a9149d005e001800b0a82317c10b801f001201a43af83dd0ec2005c2e983eb13022cd4562803f1471005e3b180170016317c2a08003001239dc3af800700d20f743b0801d003629ac5168591097e0a7c4a6886b06ee04d44678c9b04f900760048eb5070239dc14f801d018608ac52187bf128900761c080d70039007e0048e770ebe01a41ee8b01161629c451982e100422afc1108381003e035c1a080cf0141008603482e10ba60024585875f0e060f741d8860914a606a40be8627009601c4049877d1785002e00180091cee1d7c003806907ba1d8426e84df07da028c005802116062c0455f8a710c1228cc52981a902fa189c03881d080431d843b1875f07ba01a400380030012137c051800b003612fc73b8e6b00422b1c5358ac5002e28b414f85d30186009c3a4402189be39ac3b0875f07ba01a4003800300121374051800b00361fc40108e770c12341425f876101661d8c0028069053e00ac0618a25147205f42e9806c805701a414f802711861d2427785d3082a2b6a013c069053e1d7c1ee8bd911060ac416689eb065a0ddc1928df08037000c00380690ec61d845888b13158229cc3048005045629540d4801a804316142c885cb0b8e2b040a984af1331002e004801f001600bc2c8897900a229ca00fc97516160144538400b87020024005801d0f7e1e9403c894914e629e445f84bf179213ba00ece77167e2cd458d8a810ba612fc14f83f70879002e00480c300161efc521400b818630b41c080090f4a25240058051144d002e73b8b3f166a2c6c54085d3097e07c2001c75f00161d841ee80030079003662f86d500b9002e00182850fce03dc2ba878d0f2201dc029400380060a143f38575058606143c640038006001c3af83dd0ec61d84607800b0ca609e40128687002603ac1c280b88017000c3af8c0f000e01a41ee87630ec212140058b03160e2afc52986d707020b940d480b9072225243a288f680171d84001875f181e001c03483dd0ec6003400f8075003a002c3b084850ebe001c1ee8199005a008200fc0030ebe303c003806907ba1d8c0b480dd02fe02b402d84b1032a0ffc03288d5057a00dc6f88135046200d41538101033e03ac1c8400d8ec21214001875f181e001c03483dd0eea0c3c0b48073033203ac065802d0019002e3988ac714b62c4c293859a80071d8403f800b05b6)) (q (ReplayFast.packedGroup 4 0x56001860900d21d7c1ee83871be2003c1bb87630fe20034002864f0da60b6c0038761002228cc5298043035218bc0ec81db02e209bc02286670e410046084841510ce14043b785db1479003e0058003000a193c0038761009e00440f68961001d00363b080ca80170014001816900f900163b080cb0006001400a87f1000e002403487630ec2002c05d83090c42005c0d4800d0a520af40b8840900362b5456d8ae5145e04242e9875305d600740ea826f079e0f5c1bb813304ae03d41948df0803b2b54034876310b2215c0638b791be21ffc018401b8006001400a800b0612003415e840902e201a400b81a9017618840b4800900362c04585808d1466174c02182eb03b204ac42c885707da23ac5de84dd12aa18441698cc9160900360b480030fe2001c3af833f06ba0124068800d02a20f2403785a8803701a40d483090ebe001c1ee87630ec2042420a8501148628d451c87530b22174c2f9876f11ea23ec47e82a711d6228442f8df109de3064164817103a210a40ec4017800600140cc80158caa0c2c369400b833224cc03481a90ec2000c00a8763015a1d7c003800907ba006c00b8b7315762b5c4b687530015006e3b08003002a1d8c00280ad02d2002400380690ebe0f745858abf0442263c27a86d100aa027c6f840178ba6) (q (ReplayFast.packedGroup 3 0x130401280130d7215dc26f8023022e04442e8872b095a1cb42c285a903ce0d240cf8df1026a08b4741887d00023ad2006c00b1d6a1d7c0348007000a00343b180030c1200245b980150332193c36982db07ba1d8414f8757172221f4440887f000223e44a48df1001e004456a8ad700760aca00ac7610ebe0f740348007001600343b180030c120e1c6f8800f002e005447e8eb50eae004456a8adf0212176c3a440118022294c26a8b04802f0a7c75a401580061824034875f07ba0e1c6f8800f0ec60034005801514f6176c04040159106217c0018609001a001432786d305b601a43ab801515aa28bc52780c303d5) (ReplayFast.packedGroup 1 0x2a400c80030002037a001c14d000300340058003000a193c36982db0fe2002400380690ebe0f743b187610052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1496338 : (runProg 6 (evenMask 217) (s1496338,get4 s1496338 0) p1496338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  intro h44 h61 h76 h100 h107 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1496338 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3319,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1035,(R Z3996 u107 107),Z1035,Z1035⟩,Z1736,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3577,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1187,Z4061,Z1187,Z1187⟩,(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z648 6),Z3803,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1394,(R Z4125 u107 107),Z1394,Z1394⟩,(R u44 Z2232 44),Z2858⟩,⟨⟨Z866,Z3925,Z866,Z866⟩,Z1541,Z2380,(R Z3179 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3378,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u6 Z1071 6),Z4013,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1800,Z2647⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3627,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1223 57),Z4077,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z2019,Z2771⟩,⟨⟨(R u7 Z694 7),Z3841,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1468,Z4141,Z1468,Z1468⟩,Z2280,Z2888⟩,⟨⟨Z900,Z3945,Z900,Z900⟩,Z1573,Z2412,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3446,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z4029 u76 76),Z1105,Z1105⟩,Z1883,Z2667⟩,⟨⟨Z480,Z3722,Z480,Z480⟩,⟨(R (R Z1319 u89 89) u122 122),Z4093,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2078 57),Z2796⟩,⟨⟨Z735,Z3879,Z735,Z735⟩,⟨Z1494,Z4157,Z1494,Z1494⟩,Z2329,(R u57 Z2918 57)⟩,⟨⟨Z948,Z3963,Z948,Z948⟩,Z1617,Z2471,Z3269⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3517,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1148 71),Z4045,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1935 70),Z2700⟩,⟨⟨Z599,Z3763,Z599,Z599⟩,⟨Z1378,(R Z4109 u100 100),Z1378,Z1378⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2817⟩,⟨⟨(R u1 Z804 1),Z3908,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,Z2356,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z984,(R Z3979 u76 76),Z984,Z984⟩,(R u1 Z1656 1),(R u57 Z2505 57),Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3325,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1043,Z4000,Z1043,Z1043⟩,Z1744,Z2595⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3593,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1194,(R Z4065 u100 100),Z1194,Z1194⟩,Z1979,Z2754⟩,⟨⟨(R u70 Z661 70),Z3816,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1414,(R Z4129 u107 107),Z1414,Z1414⟩,(R u44 Z2236 44),Z2863⟩,⟨⟨Z875,Z3929,Z875,Z875⟩,Z1549,Z2385,Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3385,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u6 Z1077 6),(R Z4017 u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1814 44),Z2653⟩,⟨⟨Z433,Z3651,Z433,Z433⟩,⟨(R u57 Z1231 57),Z4081,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2033,Z2782⟩,⟨⟨(R u7 Z701 7),Z3860,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4145,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R Z2297 u61 61),Z2897⟩,⟨⟨Z907,Z3949,Z907,Z907⟩,Z1583,(R Z2434 u107 107),(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3473,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1118 7),Z4033,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,Z2678⟩,⟨⟨Z496,Z3730,Z496,Z496⟩,⟨Z1325,Z4097,Z1325,Z1325⟩,Z2086,Z2802⟩,⟨⟨Z758,Z3883,Z758,Z758⟩,⟨Z1505,Z4161,Z1505,Z1505⟩,Z2334,(R (R (R u57 Z2929 57) u59 59) u61 61)⟩,⟨⟨Z952,Z3967,Z952,Z952⟩,Z1627,(R Z2483 u108 108),Z3273⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3524,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1155 71),Z4049,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1944 70),Z2713⟩,⟨⟨Z613,Z3775,Z613,Z613⟩,⟨Z1382,(R Z4113 u107 107),Z1382,Z1382⟩,(R u44 Z2175 44),Z2823⟩,⟨⟨(R u65 Z821 65),Z3913,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2360,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z1001,Z3983,Z1001,Z1001⟩,(R u65 Z1673 65),Z2548,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1053 u69 69),Z4004,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1751,(R Z2616 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3610,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1202,Z4069,Z1202,Z1202⟩,(R u71 Z1999 71),Z2758⟩,⟨⟨(R u70 Z670 70),Z3827,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1428,Z4133,Z1428,Z1428⟩,(R u44 Z2241 44),Z2875⟩,⟨⟨Z884,Z3933,Z884,Z884⟩,Z1558,Z2394,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨(R u70 Z1091 70),(R Z4021 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1860,Z2658⟩,⟨⟨Z453,Z3684,Z453,Z453⟩,⟨Z1292,Z4085,Z1292,Z1292⟩,(R Z2059 u100 100),Z2786⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1485,Z4149,Z1485,Z1485⟩,Z2306,Z2903⟩,⟨⟨Z924,Z3954,Z924,Z924⟩,Z1587,(R u44 Z2440 44),(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3495,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1126 7),Z4037,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1909 6),Z2686⟩,⟨⟨Z529,Z3739,Z529,Z529⟩,⟨(R Z1347 u59 59),Z4101,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2126,Z2806⟩,⟨⟨Z775,Z3896,Z775,Z775⟩,⟨Z1511,Z4165,Z1511,Z1511⟩,Z2340,(R u57 Z2950 57)⟩,⟨⟨Z964,Z3971,Z964,Z964⟩,Z1636,(R Z2487 u108 108),Z3277⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3563,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1168,(R Z4053 u107 107),Z1168,Z1168⟩,(R u70 Z1950 70),(R Z2724 u61 61)⟩,⟨⟨Z625,Z3783,Z625,Z625⟩,⟨Z1386,Z4117,Z1386,Z1386⟩,(R u44 Z2224 44),Z2835⟩,⟨⟨Z845,Z3917,Z845,Z845⟩,Z1531,Z2365,(R u123 Z3083 123)⟩,⟨⟨Z1009,Z3987,Z1009,Z1009⟩,Z1705,Z2565,Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3372,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1060 6),Z4008,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1763,Z2627⟩,⟨⟨(R u1 Z377 1),Z3616,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1212,Z4073,Z1212,Z1212⟩,(R u71 Z2004 71),Z2765⟩,⟨⟨(R u70 Z677 70),Z3833,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1453 u61 61),Z4137,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2247 44),Z2884⟩,⟨⟨Z894,Z3938,Z894,Z894⟩,Z1564,Z2401,Z3219⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3428,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u70 Z1099 70),(R Z4025 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1874 u5 5),Z2663⟩,⟨⟨(R Z468 u76 76),Z3701,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1309,Z4089,Z1309,Z1309⟩,(R u57 Z2070 57),Z2791⟩,⟨⟨(R u71 Z727 71),Z3875,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1490,Z4153,Z1490,Z1490⟩,(R (R Z2325 u105 105) u125 125),Z2909⟩,⟨⟨Z935,Z3958,Z935,Z935⟩,Z1609,Z2463,Z3265⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3509,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1139 71),Z4041,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1920 6),(R Z2696 u100 100)⟩,⟨⟨(R u44 Z543 44),Z3756,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R Z1369 u89 89),(R Z4105 u100 100),(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2142,Z2812⟩,⟨⟨Z792,(R Z3904 u76 76),Z792,Z792⟩,Z1516,Z2345,(R u57 Z2954 57)⟩,⟨⟨Z975,Z3975,Z975,Z975⟩,(R u1 Z1644 1),(R u57 Z2497 57),Z3281⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3570,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1178,Z4057,Z1178,Z1178⟩,(R u7 Z1962 7),Z2736⟩,⟨⟨(R u6 Z635 6),Z3789,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4121,Z1390,Z1390⟩,(R u44 Z2228 44),Z2845⟩,⟨⟨Z856,Z3921,Z856,Z856⟩,Z1535,Z2369,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z1025 u5 5),(R Z3992 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1716,Z2583,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3320,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1037,Z3997,Z1037,Z1037⟩,(R Z1741 u100 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z315,Z3579,Z315,Z315⟩,⟨Z1190,Z4062,Z1190,Z1190⟩,(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3805,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1402,(R Z4126 u107 107),Z1402,Z1402⟩,(R u44 Z2233 44),Z2859⟩,⟨⟨Z868,Z3926,Z868,Z868⟩,Z1543,Z2381,(R Z3180 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3380,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1073 6),Z4014,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1803,Z2648⟩,⟨⟨Z421,Z3632,Z421,Z421⟩,⟨(R u57 Z1225 57),(R Z4078 u100 100),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2023,Z2776⟩,⟨⟨(R u7 Z695 7),Z3854,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4142,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2283,Z2891⟩,⟨⟨Z902,Z3946,Z902,Z902⟩,Z1575,Z2422,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨Z161,Z3447,Z161,Z161⟩,⟨Z1110,(R Z4030 u76 76),Z1110,Z1110⟩,Z1886,Z2674⟩,⟨⟨Z484,Z3724,Z484,Z484⟩,⟨(R (R Z1320 u89 89) u122 122),Z4094,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2080 57),Z2797⟩,⟨⟨Z739,Z3880,Z739,Z739⟩,⟨Z1497,Z4158,Z1497,Z1497⟩,Z2330,(R u57 Z2926 57)⟩,⟨⟨Z949,Z3964,Z949,Z949⟩,Z1621,Z2475,Z3270⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3519,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1150 71),Z4046,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1938 70),Z2704⟩,⟨⟨(R Z602 u5 5),Z3765,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1379,(R Z4110 u100 100),Z1379,Z1379⟩,(R (R Z2168 u105 105) u122 122),Z2819⟩,⟨⟨(R u1 Z806 1),Z3909,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,Z2357,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z990,(R Z3980 u76 76),Z990,Z990⟩,(R u1 Z1659 1),(R u57 Z2506 57),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1045,Z4001,Z1045,Z1045⟩,(R Z1745 u100 100),Z2607⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3595,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1196,Z4066,Z1196,Z1196⟩,(R u71 Z1988 71),Z2755⟩,⟨⟨(R u70 Z664 70),Z3817,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1416,(R Z4130 u107 107),Z1416,Z1416⟩,(R u44 Z2237 44),Z2865⟩,⟨⟨Z878,Z3930,Z878,Z878⟩,Z1550,Z2388,Z3204⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3386,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1079,(R Z4018 u76 76),Z1079,Z1079⟩,Z1852,Z2654⟩,⟨⟨Z437,Z3661,Z437,Z437⟩,⟨(R u57 Z1232 57),Z4082,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2034,Z2783⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4146,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2299 u61 61),Z2899⟩,⟨⟨Z913,Z3950,Z913,Z913⟩,Z1584,Z2435,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3483,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1120 7),Z4034,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),Z2680⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z3733,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,⟨(R Z1344 u59 59),Z4098,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2117,Z2803⟩,⟨⟨Z760,Z3884,Z760,Z760⟩,⟨Z1508,Z4162,Z1508,Z1508⟩,Z2335,(R u57 Z2947 57)⟩,⟨⟨Z953,Z3968,Z953,Z953⟩,Z1629,(R Z2484 u108 108),Z3274⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3534,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1156 71),Z4050,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1946 70),Z2719⟩,⟨⟨Z616,Z3776,Z616,Z616⟩,⟨Z1383,Z4114,Z1383,Z1383⟩,(R u44 Z2179 44),Z2824⟩,⟨⟨(R u65 Z824 65),Z3914,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2361,(R u123 (R Z3050 u107 107) 123)⟩,⟨⟨Z1002,Z3984,Z1002,Z1002⟩,(R (R Z1687 u105 105) u113 113),Z2562,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3339,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1055 u69 69),Z4005,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1752,(R Z2618 u59 59)⟩,⟨⟨Z368,Z3613,Z368,Z368⟩,⟨Z1204,Z4070,Z1204,Z1204⟩,(R u71 Z2000 71),Z2761⟩,⟨⟨(R u70 Z673 70),Z3828,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1430,Z4134,Z1430,Z1430⟩,(R u44 Z2242 44),Z2880⟩,⟨⟨Z886,Z3934,Z886,Z886⟩,Z1561,Z2396,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3413,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u70 Z1093 70),(R (R Z4022 u76 76) u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1863,Z2659⟩,⟨⟨Z454,Z3689,Z454,Z454⟩,⟨Z1293,Z4086,Z1293,Z1293⟩,(R Z2060 u100 100),Z2787⟩,⟨⟨(R u71 Z720 71),Z3868,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1486,Z4150,Z1486,Z1486⟩,Z2311,Z2904⟩,⟨⟨Z925,(R Z3955 u100 100),Z925,Z925⟩,Z1589,(R u44 Z2442 44),(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3500,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1127 7),(R Z4038 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1912 6),Z2688⟩,⟨⟨(R u44 Z531 44),Z3742,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1348 u59 59),(R Z4102 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u44 Z2128 44),Z2807⟩,⟨⟨Z781,Z3897,Z781,Z781⟩,⟨Z1512,Z4166,Z1512,Z1512⟩,Z2341,(R u57 Z2951 57)⟩,⟨⟨Z966,Z3972,Z966,Z966⟩,Z1637,(R u57 Z2490 57),Z3278⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3564,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1170,Z4054,Z1170,Z1170⟩,(R u70 Z1951 70),(R Z2726 u61 61)⟩,⟨⟨(R Z627 u69 69),Z3784,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1387,Z4118,Z1387,Z1387⟩,(R u44 Z2225 44),Z2836⟩,⟨⟨Z847,Z3918,Z847,Z847⟩,Z1532,Z2366,(R u123 Z3085 123)⟩,⟨⟨Z1013,Z3988,Z1013,Z1013⟩,Z1707,Z2567,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3373,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1063 6),Z4009,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1768,(R u123 Z2629 123)⟩,⟨⟨(R u1 Z379 1),Z3617,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1214,Z4074,Z1214,Z1214⟩,Z2005,Z2767⟩,⟨⟨(R u70 Z679 70),Z3835,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1454 u61 61),Z4138,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u44 Z2248 44),Z2885⟩,⟨⟨Z895,Z3941,Z895,Z895⟩,Z1565,Z2404,Z3220⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3441,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u70 Z1100 70),(R Z4026 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1875 u5 5),Z2664⟩,⟨⟨(R Z469 u76 76),Z3710,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1312,(R Z4090 u100 100),Z1312,Z1312⟩,(R u57 Z2072 57),Z2792⟩,⟨⟨(R u71 Z729 71),Z3876,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1491,Z4154,Z1491,Z1491⟩,(R Z2326 u125 125),Z2910⟩,⟨⟨Z937,(R Z3959 u107 107),Z937,Z937⟩,Z1610,Z2464,Z3266⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3510,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1142 71),Z4042,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1923 6),(R Z2697 u100 100)⟩,⟨⟨Z580,Z3757,Z580,Z580⟩,⟨Z1375,(R Z4106 u100 100),Z1375,Z1375⟩,Z2161,Z2813⟩,⟨⟨(R u1 Z795 1),Z3905,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2346,(R u57 Z2955 57)⟩,⟨⟨Z976,Z3976,Z976,Z976⟩,(R u1 Z1647 1),(R u57 Z2499 57),Z3282⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3572,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1181,Z4058,Z1181,Z1181⟩,(R u7 Z1965 7),Z2742⟩,⟨⟨(R u6 Z638 6),Z3791,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,Z4122,Z1391,Z1391⟩,(R u44 Z2229 44),Z2853⟩,⟨⟨Z858,Z3922,Z858,Z858⟩,Z1538,Z2371,Z3158⟩,⟨⟨(R Z1027 u5 5),Z3993,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,Z2586,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3321,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1039,Z3998,Z1039,Z1039⟩,(R Z1742 u100 100),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3589,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1191,Z4063,Z1191,Z1191⟩,(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z651 6),Z3806,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1408,(R Z4127 u107 107),Z1408,Z1408⟩,(R u44 Z2234 44),Z2860⟩,⟨⟨Z872,Z3927,Z872,Z872⟩,Z1544,Z2382,(R Z3181 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3382,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u6 Z1074 6),(R Z4015 u76 76),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u44 Z1804 44),Z2650⟩,⟨⟨Z424,Z3633,Z424,Z424⟩,⟨(R u57 Z1226 57),Z4079,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2025,Z2780⟩,⟨⟨(R u7 Z697 7),Z3858,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4143,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2287,Z2892⟩,⟨⟨Z903,Z3947,Z903,Z903⟩,Z1581,Z2424,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨Z163,Z3469,Z163,Z163⟩,⟨(R u7 Z1113 7),(R Z4031 u76 76),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1889,Z2675⟩,⟨⟨Z490,Z3725,Z490,Z490⟩,⟨(R Z1321 u122 122),Z4095,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2081 57),Z2800⟩,⟨⟨Z749,Z3881,Z749,Z749⟩,⟨Z1499,Z4159,Z1499,Z1499⟩,Z2332,(R u57 Z2927 57)⟩,⟨⟨Z950,Z3965,Z950,Z950⟩,Z1622,Z2476,Z3271⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3521,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1152 71),Z4047,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1940 70),Z2707⟩,⟨⟨Z607,Z3767,Z607,Z607⟩,⟨Z1380,(R Z4111 u100 100),Z1380,Z1380⟩,(R (R Z2169 u108 108) u122 122),Z2820⟩,⟨⟨(R u1 Z811 1),Z3910,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1523,Z2358,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z998,Z3981,Z998,Z998⟩,Z1661,Z2511,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1048,Z4002,Z1048,Z1048⟩,Z1747,Z2610⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3596,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1198,(R Z4067 u107 107),Z1198,Z1198⟩,(R u71 Z1993 71),Z2756⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1419,(R Z4131 u107 107),Z1419,Z1419⟩,(R u44 Z2238 44),Z2868⟩,⟨⟨Z880,Z3931,Z880,Z880⟩,Z1552,Z2390,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3388,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1086 70),(R Z4019 u76 76),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1857,Z2656⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,⟨Z1269,Z4083,Z1269,Z1269⟩,Z2045,Z2784⟩,⟨⟨(R u7 Z704 7),Z3862,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1481,Z4147,Z1481,Z1481⟩,(R Z2302 u61 61),Z2901⟩,⟨⟨Z916,Z3951,Z916,Z916⟩,Z1585,(R u44 Z2436 44),(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3488,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1122 7),Z4035,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2682⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z3735,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,⟨(R Z1345 u59 59),Z4099,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u44 Z2121 44),Z2804⟩,⟨⟨Z761,Z3885,Z761,Z761⟩,⟨Z1509,Z4163,Z1509,Z1509⟩,Z2337,(R u57 Z2948 57)⟩,⟨⟨Z955,Z3969,Z955,Z955⟩,Z1634,Z2485,Z3275⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3545,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1158,(R Z4051 u100 100),Z1158,Z1158⟩,(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,⟨Z1384,Z4115,Z1384,Z1384⟩,Z2183,Z2833⟩,⟨⟨(R u65 Z830 65),(R Z3915 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2362,Z3052⟩,⟨⟨Z1003,Z3985,Z1003,Z1003⟩,Z1693,Z2563,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1056 u69 69),Z4006,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1754,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z370 1),Z3614,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1207,Z4071,Z1207,Z1207⟩,(R u71 Z2002 71),Z2762⟩,⟨⟨(R u70 Z674 70),Z3829,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1450 u61 61),Z4135,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2243 44),Z2881⟩,⟨⟨Z889,Z3936,Z889,Z889⟩,Z1562,Z2398,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3415,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u70 Z1095 70),(R Z4023 u76 76),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1866,Z2660⟩,⟨⟨Z457,Z3690,Z457,Z457⟩,⟨Z1294,Z4087,Z1294,Z1294⟩,(R Z2063 u100 100),Z2788⟩,⟨⟨(R u71 Z721 71),Z3873,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1487,Z4151,Z1487,Z1487⟩,Z2317,Z2906⟩,⟨⟨Z926,(R Z3956 u100 100),Z926,Z926⟩,Z1598,(R u44 Z2446 44),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3501,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1129 7),Z4039,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1914 6),Z2691⟩,⟨⟨(R u44 Z540 44),Z3746,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u123 Z1355 123),(R (R Z4103 u100 100) u107 107),(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u44 Z2130 44),Z2808⟩,⟨⟨(R Z786 u76 76),Z3901,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1513,Z4167,Z1513,Z1513⟩,Z2342,(R u57 Z2952 57)⟩,⟨⟨Z973,Z3973,Z973,Z973⟩,Z1638,(R u57 Z2493 57),Z3279⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3566,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1174,Z4055,Z1174,Z1174⟩,Z1952,Z2729⟩,⟨⟨(R Z628 u69 69),Z3786,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1388,Z4119,Z1388,Z1388⟩,(R u44 Z2226 44),Z2841⟩,⟨⟨Z849,(R Z3919 u107 107),Z849,Z849⟩,Z1533,Z2367,(R u123 Z3087 123)⟩,⟨⟨Z1019,Z3989,Z1019,Z1019⟩,Z1710,Z2579,Z3309⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3375,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u6 Z1067 6),Z4010,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1796 u100 100) u107 107),Z2630⟩,⟨⟨(R u1 Z386 1),Z3619,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1215,Z4075,Z1215,Z1215⟩,Z2011,Z2768⟩,⟨⟨Z682,Z3837,Z682,Z682⟩,⟨Z1457,Z4139,Z1457,Z1457⟩,(R u44 Z2249 44),Z2886⟩,⟨⟨Z897,(R Z3943 u76 76),Z897,Z897⟩,Z1571,Z2410,Z3221⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3443,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1102 70),(R Z4027 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1879,Z2665⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,⟨(R (R Z1317 u89 89) u122 122),Z4091,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u57 Z2074 57),Z2793⟩,⟨⟨(R u71 Z730 71),Z3877,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1492,Z4155,Z1492,Z1492⟩,(R (R Z2327 u105 105) u125 125),Z2911⟩,⟨⟨Z939,(R Z3960 u107 107),Z939,Z939⟩,Z1612,Z2465,Z3267⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3512,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1144 71),Z4043,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1925 6),(R Z2698 u100 100)⟩,⟨⟨Z590,Z3758,Z590,Z590⟩,⟨Z1376,(R Z4107 u100 100),Z1376,Z1376⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2814⟩,⟨⟨(R u1 Z798 1),Z3906,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1518,Z2348,(R u57 Z2956 57)⟩,⟨⟨Z977,Z3977,Z977,Z977⟩,(R u1 Z1650 1),(R u57 Z2502 57),Z3283⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3574,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1184,Z4059,Z1184,Z1184⟩,(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3792,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1392,(R Z4123 u107 107),Z1392,Z1392⟩,(R u44 Z2230 44),Z2854⟩,⟨⟨Z860,Z3923,Z860,Z860⟩,Z1539,Z2372,Z3173⟩,⟨⟨Z1032,Z3994,Z1032,Z1032⟩,Z1725,(R (R Z2588 u113 113) u122 122),Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3323,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1041,Z3999,Z1041,Z1041⟩,(R Z1743 u100 100),Z2594⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3591,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1193,Z4064,Z1193,Z1193⟩,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u6 Z653 6),Z3810,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1412,(R Z4128 u107 107),Z1412,Z1412⟩,(R u44 Z2235 44),Z2862⟩,⟨⟨Z873,Z3928,Z873,Z873⟩,Z1547,Z2383,(R Z3183 u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3384,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u6 Z1076 6),(R Z4016 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u44 Z1810 44),Z2651⟩,⟨⟨Z431,Z3644,Z431,Z431⟩,⟨(R u57 Z1229 57),(R Z4080 u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2028,Z2781⟩,⟨⟨(R u7 Z700 7),Z3859,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1478 u125 125),Z4144,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2289,Z2896⟩,⟨⟨Z905,Z3948,Z905,Z905⟩,Z1582,(R Z2433 u107 107),(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3472,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u7 Z1116 7),Z4032,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,Z2677⟩,⟨⟨Z493,Z3729,Z493,Z493⟩,⟨Z1322,Z4096,Z1322,Z1322⟩,(R u57 Z2083 57),Z2801⟩,⟨⟨Z755,Z3882,Z755,Z755⟩,⟨Z1500,Z4160,Z1500,Z1500⟩,Z2333,(R u57 Z2928 57)⟩,⟨⟨Z951,Z3966,Z951,Z951⟩,Z1625,(R Z2482 u108 108),Z3272⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3522,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1153 71),Z4048,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1941 70),Z2712⟩,⟨⟨Z610,Z3771,Z610,Z610⟩,⟨Z1381,(R Z4112 u100 100),Z1381,Z1381⟩,(R u44 Z2171 44),Z2821⟩,⟨⟨Z814,Z3911,Z814,Z814⟩,Z1525,Z2359,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z1000,Z3982,Z1000,Z1000⟩,(R u65 Z1670 65),Z2541,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3333,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1051 u69 69),Z4003,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1749,(R Z2615 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3598,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1200,Z4068,Z1200,Z1200⟩,(R u71 Z1994 71),Z2757⟩,⟨⟨(R u70 Z668 70),Z3826,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1422 u76 76),Z4132,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u44 Z2240 44),Z2871⟩,⟨⟨Z882,Z3932,Z882,Z882⟩,Z1553,Z2392,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3390,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u70 Z1089 70),(R (R Z4020 u76 76) u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1858,Z2657⟩,⟨⟨Z443,Z3675,Z443,Z443⟩,⟨Z1291,Z4084,Z1291,Z1291⟩,Z2051,Z2785⟩,⟨⟨(R u7 Z706 7),Z3864,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1482,Z4148,Z1482,Z1482⟩,Z2304,Z2902⟩,⟨⟨Z919,Z3953,Z919,Z919⟩,Z1586,Z2437,(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3491,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1124 7),(R Z4036 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1905,Z2684⟩,⟨⟨Z528,Z3737,Z528,Z528⟩,⟨(R Z1346 u59 59),Z4100,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2124,Z2805⟩,⟨⟨Z769,Z3886,Z769,Z769⟩,⟨Z1510,Z4164,Z1510,Z1510⟩,Z2339,(R u57 Z2949 57)⟩,⟨⟨Z962,Z3970,Z962,Z962⟩,Z1635,(R Z2486 u108 108),Z3276⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3546,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1163,Z4052,Z1163,Z1163⟩,(R u70 Z1949 70),(R Z2722 u61 61)⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,⟨Z1385,Z4116,Z1385,Z1385⟩,(R Z2196 u59 59),Z2834⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3916 u100 100),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,Z2363,(R Z3074 u59 59)⟩,⟨⟨Z1004,Z3986,Z1004,Z1004⟩,Z1701,Z2564,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3353,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,Z1760,(R u123 Z2625 123)⟩,⟨⟨(R u1 Z373 1),Z3615,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1210,Z4072,Z1210,Z1210⟩,(R u71 Z2003 71),Z2764⟩,⟨⟨(R u70 Z676 70),Z3830,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1451 u61 61),Z4136,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2244 44),Z2883⟩,⟨⟨Z892,Z3937,Z892,Z892⟩,Z1563,Z2399,Z3211⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3417,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u70 Z1097 70),(R Z4024 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1869,Z2662⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,⟨Z1307,Z4088,Z1307,Z1307⟩,(R u57 Z2067 57),Z2790⟩,⟨⟨(R u71 Z726 71),Z3874,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1488,Z4152,Z1488,Z1488⟩,(R (R Z2323 u105 105) u125 125),Z2907⟩,⟨⟨Z928,Z3957,Z928,Z928⟩,Z1608,Z2459,Z3264⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3508,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1130 7),Z4040,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1918 6),(R Z2694 u100 100)⟩,⟨⟨(R u44 Z542 44),Z3749,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u123 Z1366 123),(R Z4104 u100 100),(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u44 Z2132 44),Z2811⟩,⟨⟨(R Z787 u76 76),(R Z3903 u76 76),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1514,Z2343,(R u57 Z2953 57)⟩,⟨⟨Z974,Z3974,Z974,Z974⟩,Z1639,(R u57 Z2496 57),Z3280⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3568,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1176,Z4056,Z1176,Z1176⟩,Z1958,Z2730⟩,⟨⟨Z633,Z3787,Z633,Z633⟩,⟨Z1389,Z4120,Z1389,Z1389⟩,(R u44 Z2227 44),Z2844⟩,⟨⟨Z854,(R Z3920 u107 107),Z854,Z854⟩,Z1534,Z2368,Z3096⟩,⟨⟨Z1022,(R Z3991 u100 100),Z1022,Z1022⟩,Z1715,Z2580,Z3310⟩⟩⟩,⟨⟨⟨⟨Z35,Z3376,Z35,Z35⟩,⟨(R u6 Z1069 6),Z4011,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1797 u100 100) u107 107),(R Z2643 u113 113)⟩,⟨⟨(R u65 Z399 65),Z3620,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1220 57),Z4076,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2017,Z2770⟩,⟨⟨(R u7 Z688 7),Z3839,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1462,Z4140,Z1462,Z1462⟩,Z2276,Z2887⟩,⟨⟨Z898,(R Z3944 u76 76),Z898,Z898⟩,Z1572,Z2411,Z3231⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3445,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1103 70),(R Z4028 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,Z2666⟩,⟨⟨Z477,Z3719,Z477,Z477⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4092 u107 107),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2076 57),Z2794⟩,⟨⟨(R u71 Z732 71),Z3878,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1493,Z4156,Z1493,Z1493⟩,(R (R Z2328 u105 105) u125 125),(R u57 Z2916 57)⟩,⟨⟨Z945,Z3961,Z945,Z945⟩,Z1614,Z2470,Z3268⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3515,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1146 71),Z4044,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1926,(R Z2699 u100 100)⟩,⟨⟨Z596,Z3762,Z596,Z596⟩,⟨Z1377,(R Z4108 u100 100),Z1377,Z1377⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2815⟩,⟨⟨(R u1 Z802 1),Z3907,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2351,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z981,Z3978,Z981,Z981⟩,(R u1 Z1655 1),(R u57 Z2503 57),Z3284⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3575,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1186,Z4060,Z1186,Z1186⟩,(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3801,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1393,(R Z4124 u107 107),Z1393,Z1393⟩,(R u44 Z2231 44),Z2857⟩,⟨⟨Z863,Z3924,Z863,Z863⟩,Z1540,Z2374,Z3178⟩,⟨⟨Z1034,(R Z3995 u107 107),Z1034,Z1034⟩,Z1727,(R (R Z2589 u113 113) u122 122),Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1496338 ok1496338)
