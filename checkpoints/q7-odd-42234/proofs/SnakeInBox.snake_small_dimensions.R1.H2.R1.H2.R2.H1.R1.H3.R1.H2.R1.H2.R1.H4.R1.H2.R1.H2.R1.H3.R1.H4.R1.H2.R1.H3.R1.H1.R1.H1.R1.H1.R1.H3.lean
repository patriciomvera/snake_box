import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 92369177608216) (lf 548883) (lf 548883)) (lf 93091568007182266614972436) (lf 941365585509941392) (lf 13651122103079349665842)) (node (node (lf 117110136283283) (lf 125356808634426) (lf 117110136283283) (lf 117110136283283)) (lf 136902151184537) (lf 123709622509781) (lf 70926889590849)) (node (node (lf 6241394717) (lf 16913318012) (lf 6241394717) (lf 6241394717)) (lf 106115288670369) (lf 53332690034775) (lf 3391797)) (node (lf 125906229502117) (lf 99135164195684672269221896) (lf 15571148998) (lf 3457381))) (node (node (node (lf 1613957) (lf 98967321215016) (lf 1613957) (lf 1613957)) (lf 105015777091751) (lf 102762974726248130400632852) (lf 70926621139033)) (node (node (lf 118207768879251) (lf 17047224384) (lf 118207768879251) (lf 118207768879251)) (lf 33539064504349) (lf 136904298930377) (lf 141303956119745)) (node (lf 14966595743) (lf 13356277955) (lf 9371954918371161129118) (lf 3350935)) (node (lf 10920940896786378424328) (lf 8560262142083443769480) (lf 136904835916005) (lf 3449251))) (node (node (node (lf 1679517) (lf 102266661453876) (lf 1679517) (lf 1679517)) (lf 31339772715033) (lf 103367511432038939215151126) (lf 1153058409375531192)) (node (node (lf 84628054252200188107194376) (lf 15705210964) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 103916399665309) (lf 53332555816989) (lf 3383707)) (node (lf 123708011454623) (lf 125907571876035) (lf 141302345474257) (lf 3424585)) (node (lf 1417261) (lf 5436448837) (lf 8389501029) (lf 12482723845))) (node (node (node (lf 10403094675) (lf 116560447045686) (lf 10403094675) (lf 10403094675)) (lf 101717107974297) (lf 53332287348809) (lf 14020102025498824900668)) (node (node (lf 50031738724379) (lf 136354072559706) (lf 50031738724379) (lf 50031738724379)) (lf 140200551833759) (lf 121510733455565) (lf 3490073)) (node (lf 29139809902627) (lf 113812943986883) (lf 59930162520101) (lf 3473751)) (node (lf 97318323159184) (lf 14027448523) (lf 1135037413930598572) (lf 16912449541)))) (node (node (node (node (lf 1597575) (lf 105563317338136) (lf 1597575) (lf 1597575)) (lf 103915996881045) (lf 6107603027) (lf 8121131061)) (node (node (lf 117110136348821) (lf 138550948364346) (lf 117110136348821) (lf 117110136348821)) (lf 9150449853405433495704) (lf 123709622509769) (lf 8658034785)) (node (node (lf 10805813403) (lf 2081002) (lf 10805813403) (lf 10805813403)) (lf 9445602264933595545776) (lf 140202833862871) (lf 3522869)) (node (lf 127004935774371) (lf 128106595147973) (lf 15503769766) (lf 3408241))) (node (node (node (lf 1630343) (lf 109962437656616) (lf 1630343) (lf 1630343)) (lf 104465954168982) (lf 121510599237781) (lf 113643749955258445950812216)) (node (node (lf 100615985488019) (lf 123158724870216) (lf 100615985488019) (lf 100615985488019)) (lf 35738221977645) (lf 8265118743802991411352) (lf 1157563659344150720)) (node (lf 12819095703) (lf 1613893) (lf 53332690051153) (lf 3473729)) (node (lf 128104447402149) (lf 113813212455107) (lf 136904835915945) (lf 3187075))) (node (node (node (lf 1695903) (lf 117659824472116) (lf 1695903) (lf 1695903)) (lf 35737953542169) (lf 119311441649815) (lf 2072795)) (node (node (lf 119307817394327) (lf 119861129461846) (lf 119307817394327) (lf 119307817394327)) (lf 139101174472877) (lf 68725718605901) (lf 3195149)) (node (lf 8264866511433774596240) (lf 125907840344261) (lf 123709622460577) (lf 3162443)) (node (lf 11879686315) (lf 7315628109) (lf 8389500973) (lf 14362001413))) (node (node (node (lf 29138736029715) (lf 125356540198966) (lf 29138736029715) (lf 29138736029715)) (lf 136902151184567) (lf 48934106505241) (lf 114852675792886373586534460)) (node (node (lf 87421711769747) (lf 15436873824) (lf 87421711769747) (lf 87421711769747)) (lf 1581121) (lf 139103322218709) (lf 3277083)) (node (lf 55528894341157) (lf 127007486189767) (lf 107598382910851810972958756) (lf 3391835)) (node (lf 3557187619) (lf 14966972619) (lf 860241) (lf 12886007872)))) (node (node (node (node (lf 873787397950718084) (lf 119856968712216) (lf 873787397950718084) (lf 873787397950718084)) (lf 103366241058964) (lf 5839151171) (lf 7852564565)) (node (node (lf 7822230220957683957892) (lf 117660629778496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1414163272303001626) (lf 119311441666201) (lf 141304359002361)) (node (lf 10805813397) (lf 9445602263833815416992) (lf 122610245099727) (lf 3473719)) (node (lf 1035920284480454790) (lf 128107132035269) (lf 7047258153) (lf 3506545))) (node (node (node (lf 1188989885655097348) (lf 123156577386536) (lf 1188989885655097348) (lf 1188989885655097348)) (lf 1515577) (lf 120960776315028) (lf 141303956185305)) (node (node (lf 6715326495144419672198) (lf 136352864600136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723570810925) (lf 12765570287955625001034) (lf 3219847)) (node (lf 1318945) (lf 55530505183301) (lf 106390194929471084095537184) (lf 3178821)) (node (lf 128105521160357) (lf 120410416439491) (lf 128108474212521) (lf 3416479))) (node (node (node (lf 1450129) (lf 15436513332) (lf 1450129) (lf 1450129)) (lf 66524279119897) (lf 118761685827734) (lf 2089147)) (node (node (lf 119307280490633) (lf 15705227350) (lf 119307280490633) (lf 119307280490633)) (lf 9298023808194401632412) (lf 53332555767837) (lf 3326221)) (node (lf 1335331) (lf 8412634141899923931268) (lf 9445746397716005126304) (lf 3391829)) (node (lf 11879686309) (lf 15906480331) (lf 139104127639781) (lf 15033475168))) (node (node (node (lf 46732801155093) (lf 138550679928886) (lf 46732801155093) (lf 46732801155093)) (lf 106115288703145) (lf 53332287332377) (lf 17249067231)) (node (node (lf 981871590655615122) (lf 17047486560) (lf 981871590655615122) (lf 981871590655615122)) (lf 11806492703664571351072) (lf 139103053717709) (lf 3227941)) (node (lf 99517145063587) (lf 127008023044291) (lf 130307766132901) (lf 3408225)) (node (lf 1482805) (lf 53331750395977) (lf 958547) (lf 15301927012)))) (node (node (node (node (lf 565253) (lf 15704719384) (lf 565253) (lf 565253)) (lf 1396180759429439538) (lf 46734814781461) (lf 8121147447)) (node (node (lf 47832446984211) (lf 15436611648) (lf 47832446984211) (lf 47832446984211)) (lf 1548349) (lf 123709622493337) (lf 141304358772929)) (node (lf 14832345237) (lf 5570601027) (lf 140202699579551) (lf 3359035)) (node (lf 1333122668064743460) (lf 8560262142083443769540) (lf 8121032777) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 136350717116456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 66524279136309) (lf 1761367) (lf 140754200363224)) (node (node (lf 13745439023113) (lf 119860995244116) (lf 13745439023113) (lf 13745439023113)) (lf 106115557187765) (lf 1810525) (lf 3449251)) (node (lf 1297071879269613592) (lf 97926681079912863791333380) (lf 123710025212113) (lf 3211591)) (node (lf 8560118009301034107016) (lf 1053962173398221003) (lf 1117020816129196200) (lf 3539325))) (node (node (node (lf 1812111379) (lf 17047126068) (lf 1812111379) (lf 1812111379)) (lf 66524279021593) (lf 53332287348821) (lf 1144052859522465978)) (node (node (lf 7969822186296669536392) (lf 123159932829786) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 140200686117047) (lf 68725718556701) (lf 3211543)) (node (lf 11476967587) (lf 1630279) (lf 6778806307) (lf 3539285)) (node (lf 15906218149) (lf 14832738501) (lf 139104127639725) (lf 1916933))) (node (node (node (lf 99516071190675) (lf 116560715481146) (lf 99516071190675) (lf 99516071190675)) (lf 136901614280873) (lf 66526963769417) (lf 140754602934462)) (node (node (lf 1946378261) (lf 138553766936676) (lf 1946378261) (lf 1946378261)) (lf 106115691323553) (lf 9298167940976811344028) (lf 3457321)) (node (lf 125906229436579) (lf 8486466157489704943750) (lf 129757943210148) (lf 3514795)) (node (lf 31339638464533) (lf 114912858317001) (lf 974899) (lf 2080903))))) (node (node (node (node (node (lf 1161964990027153412) (lf 98966247473176) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 93091568025196665124454420) (lf 1008921229322190992) (lf 8389599349)) (node (node (lf 99516339658901) (lf 15436562490) (lf 99516339658901) (lf 99516339658901)) (lf 136901614182553) (lf 119311441764553) (lf 8658067553)) (node (node (lf 4093878293) (lf 2080998) (lf 4093878293) (lf 4093878293)) (lf 141300197695665) (lf 123710025195735) (lf 3424565)) (node (lf 6641602578041397330052) (lf 99135754527523827993837576) (lf 15571148966) (lf 3539301))) (node (node (node (lf 1122439) (lf 100066832859176) (lf 1122439) (lf 1122439)) (lf 101717107859607) (lf 102762974708232082422267924) (lf 70926621139001)) (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860085) (lf 123709622395033) (lf 1157564759124410592)) (node (lf 10671579287) (lf 13624713411) (lf 9371954918370892693662) (lf 3375425)) (node (lf 97318121824421) (lf 8560262142083443753096) (lf 128108608659657) (lf 3473785))) (node (node (node (lf 1679533) (lf 105565196386356) (lf 1679533) (lf 1679533)) (lf 66524279136297) (lf 103367511405016791359471638) (lf 1153058409375531192)) (node (node (lf 88520954929301) (lf 136353669906516) (lf 88520954929301) (lf 88520954929301)) (lf 106115557138605) (lf 51133398294605) (lf 3211529)) (node (lf 106113677893785) (lf 117111747289283) (lf 123709890896033) (lf 3457353)) (node (lf 4094009381) (lf 6241787981) (lf 7315693645) (lf 12885991488))) (node (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 136901614297269) (lf 66526963769431) (lf 14020102025498824769596)) (node (node (lf 50031738707987) (lf 138553095848026) (lf 50031738707987) (lf 50031738707987)) (lf 864796144299327646) (lf 139103053766869) (lf 3522841)) (node (lf 55528894275619) (lf 118210990497987) (lf 55531981545509) (lf 3490135)) (node (lf 105564995944592) (lf 14027448519) (lf 1067481769849749676) (lf 16912523388)))) (node (node (node (node (lf 1335443) (lf 109961363914776) (lf 1335443) (lf 1335443)) (lf 103366442524836) (lf 5704933443) (lf 8389566565)) (node (node (lf 6641530511650192507012) (lf 17047175226) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9150449853405299277976) (lf 136904298930391) (lf 8658034753)) (node (node (lf 10537361557) (lf 138555109113976) (lf 10537361557) (lf 10537361557)) (lf 9445602264933595545760) (lf 123710025162911) (lf 3359031)) (node (lf 127005875314855) (lf 128107132035271) (lf 1908841) (lf 3441009))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 101167352037526) (lf 119311307415701) (lf 113643491687329514818043960)) (node (node (lf 118208171532435) (lf 125357748158536) (lf 118208171532435) (lf 118208171532435)) (lf 35738221977629) (lf 9150593986187843141784) (lf 3162371)) (node (lf 14966579351) (lf 46734143692867) (lf 53332690051105) (lf 3506497)) (node (lf 128104984289447) (lf 120410416455883) (lf 128108608430249) (lf 3219847))) (node (node (node (lf 113260302041222) (lf 119858847760436) (lf 113260302041222) (lf 113260302041222)) (lf 66524816023605) (lf 122609976533143) (lf 2072763)) (node (node (lf 119309428007063) (lf 123159664394326) (lf 119309428007063) (lf 119309428007063)) (lf 139101174472861) (lf 68725718605853) (lf 3244301)) (node (lf 8265006124671624773776) (lf 125908377215173) (lf 9445746397716005191888) (lf 3244363)) (node (lf 11611234469) (lf 14027432139) (lf 68726792429645) (lf 14362386518))) (node (node (node (lf 46730922074131) (lf 15436529718) (lf 46730922074131) (lf 46730922074131)) (lf 101717107875993) (lf 66526426882073) (lf 17249050861)) (node (node (lf 102814874558611) (lf 15705309280) (lf 102814874558611) (lf 102814874558611)) (lf 1441222253865304120) (lf 123709890928797) (lf 3178785)) (node (lf 88253503491431971867082756) (lf 127008023060679) (lf 107598678058756990325784612) (lf 3277149)) (node (lf 3557187603) (lf 14966972615) (lf 1657395038865129552) (lf 14228185172)))) (node (node (node (node (lf 73733) (lf 123155503644696) (lf 73733) (lf 73733)) (lf 846777897163456660) (lf 6107586627) (lf 7852564533)) (node (node (lf 7822230220957885309060) (lf 119859653066816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1414163272303001626) (lf 136903762043033) (lf 141304359002305)) (node (lf 12684894365) (lf 1597507) (lf 140202699612375) (lf 3506487)) (node (lf 1035927981061849222) (lf 128107668906181) (lf 66527500738633) (lf 3359091))) (node (node (node (lf 1188989886728839172) (lf 125355600674856) (lf 1188989886728839172) (lf 1188989886728839172)) (lf 35737953558581) (lf 118761551593620) (lf 141303956185273)) (node (node (lf 7895918115861830975622) (lf 138551887888456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723570810909) (lf 12765570287955625000986) (lf 3227907)) (node (lf 35736342732825) (lf 55531042054213) (lf 106390194929471084095471648) (lf 3227973)) (node (lf 6789194545579406164104) (lf 129206509461699) (lf 136904835670185) (lf 3441021))) (node (node (node (lf 1712273) (lf 15704948788) (lf 1712273) (lf 1712273)) (lf 35737953443865) (lf 999917878962077846) (lf 1925339)) (node (node (lf 119309428007061) (lf 136353804124246) (lf 119309428007061) (lf 119309428007061)) (lf 106115691405495) (lf 68725987057741) (lf 3391763)) (node (lf 3422855203) (lf 8412670170696942895236) (lf 9445746397715736690848) (lf 3424597)) (node (lf 12685025453) (lf 14027432133) (lf 130307900350669) (lf 15301640197))) (node (node (node (lf 46732801187861) (lf 17047142454) (lf 46732801187861) (lf 46732801187861)) (lf 106115288703129) (lf 66526426865737) (lf 17249067199)) (node (node (lf 981886983952629915) (lf 15436906596) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691421857) (lf 139103053717661) (lf 3309861)) (node (lf 125905424130211) (lf 127008023109831) (lf 128108474179749) (lf 3440993)) (node (lf 33538661834773) (lf 5436448841) (lf 958515) (lf 1884295)))) (node (node (node (node (lf 1122437) (lf 136349643374616) (lf 1122437) (lf 1122437)) (lf 11437512781245968695318) (lf 64327135043605) (lf 7986667575)) (node (node (lf 1252047979033059346) (lf 15705047104) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 35738222026805) (lf 136903762026697) (lf 141304224751841)) (node (lf 14832607389) (lf 6644342851) (lf 9371954918371161194702) (lf 3391803)) (node (lf 1333122667058069512) (lf 7969930299079227113608) (lf 8121032745) (lf 3375481))) (node (node (node (lf 7379454313395251101828) (lf 138549740404776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737953558569) (lf 52232641372183) (lf 140754200363192)) (node (node (lf 84628054252200188107210772) (lf 123159530176596) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115557187757) (lf 53332555817045) (lf 3482023)) (node (lf 1297089473536073756) (lf 97926681115943859833552900) (lf 141302345490653) (lf 3342663)) (node (lf 102815948431523) (lf 1053962173263995074) (lf 1117020815994978472) (lf 3383707))) (node (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (lf 94298575369917379513745432) (lf 48934106603593) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 125358956118106) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 140200686117023) (lf 105180088500219139439820828) (lf 3375385)) (node (lf 11476983971) (lf 47833655337027) (lf 1876069) (lf 3359063)) (node (lf 15906349229) (lf 15906480325) (lf 139104127590605) (lf 1917061))) (node (node (node (lf 117108257235091) (lf 117660227125306) (lf 117108257235091) (lf 117108257235091)) (lf 136901614280857) (lf 53332287234073) (lf 2105473)) (node (node (lf 4093878299) (lf 17047519332) (lf 4093878299) (lf 4093878299)) (lf 141300197728441) (lf 9298167940976811278492) (lf 3506473)) (node (lf 99517413531813) (lf 1646665) (lf 127558718357668) (lf 3539297)) (node (lf 93089501971846011145191444) (lf 123709085573325) (lf 811091) (lf 15033573472))))) (node (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 93091568025198314593222676) (lf 1008921229187940496) (lf 8121131109)) (node (node (lf 117108525703317) (lf 15704997946) (lf 117108525703317) (lf 117108525703317)) (lf 7084382990303170461848) (lf 136903762043093) (lf 8658067521)) (node (node (lf 6241361941) (lf 16644915320) (lf 6241361941) (lf 6241361941)) (lf 141300197630113) (lf 123710025195727) (lf 3473717)) (node (lf 8412490009117514285188) (lf 99135754527527676485877768) (lf 127558852591782) (lf 3309933))) (node (node (node (lf 1237127) (lf 102265856147496) (lf 1237127) (lf 1237127)) (lf 105015642742935) (lf 102762974726246480931749908) (lf 113643749955258445950943320)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860077) (lf 136904298930329) (lf 1157564759124410560)) (node (lf 12819095707) (lf 13624729795) (lf 1843297) (lf 3408193)) (node (lf 101716168335525) (lf 1663051) (lf 128108608659625) (lf 3506553))) (node (node (node (lf 918828892453732484) (lf 109963242962996) (lf 918828892453732484) (lf 918828892453732484)) (lf 66524279136281) (lf 122610110881991) (lf 2089213)) (node (node (lf 119307280507029) (lf 138552693194836) (lf 119307280507029) (lf 119307280507029)) (lf 106115557138589) (lf 68725718605909) (lf 3227913)) (node (lf 123708011454617) (lf 125908377182403) (lf 141302345474209) (lf 3490121)) (node (lf 7315234853) (lf 6241755205) (lf 7315693613) (lf 14227767301))) (node (node (node (lf 84672462880915) (lf 119858981978166) (lf 84672462880915) (lf 84672462880915)) (lf 106115288719529) (lf 53332287348761) (lf 14020102025498287898684)) (node (node (lf 1270046982634954770) (lf 17047437402) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1144019871287689374) (lf 121510733455517) (lf 3162395)) (node (lf 29140078370853) (lf 127007083520195) (lf 107598678076773038304280644) (lf 3539287)) (node (lf 3691421747) (lf 14966989007) (lf 1135037413930401964) (lf 2080773)))) (node (node (node (node (lf 1597587) (lf 116558433779736) (lf 1597587) (lf 1597587)) (lf 103366442524820) (lf 5704933395) (lf 8389566549)) (node (node (lf 7822122132367603810436) (lf 109964048269376) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 123709622509721) (lf 70926620958785)) (node (node (lf 12684861595) (lf 17047683192) (lf 12684861595) (lf 12684861595)) (lf 9445602264933595480224) (lf 140202833862863) (lf 3408183)) (node (lf 127005875298467) (lf 128107668906183) (lf 8121032805) (lf 3457393))) (node (node (node (lf 40134926082057) (lf 117659019165736) (lf 40134926082057) (lf 40134926082057)) (lf 855785096552431766) (lf 121510330671253) (lf 113643749955258445145505848)) (node (node (lf 118209782145171) (lf 15436677192) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311925) (lf 9150593986187708924056) (lf 3187075)) (node (lf 14966841503) (lf 55531042021443) (lf 53332555735073) (lf 3522881)) (node (lf 128105521160359) (lf 129206509478091) (lf 136904835899593) (lf 3375485))) (node (node (node (lf 1187977) (lf 123157382692916) (lf 1187977) (lf 1187977)) (lf 31339638497305) (lf 122060287959238) (lf 2089195)) (node (node (lf 88520954912905) (lf 125358687682646) (lf 88520954912905) (lf 88520954912905)) (lf 139100905971885) (lf 53332555767885) (lf 3260685)) (node (lf 8265006124671624741008) (lf 125908377247941) (lf 8302034753247350751392) (lf 3342667)) (node (lf 12684992683) (lf 13758980293) (lf 68726792429613) (lf 14630469637))) (node (node (node (lf 46732801122323) (lf 15704965174) (lf 46732801122323) (lf 46732801122323)) (lf 136901614297257) (lf 53332287332425) (lf 17249050845)) (node (node (lf 102815008776339) (lf 136354475212896) (lf 102815008776339) (lf 102815008776339)) (lf 11806492703664571351072) (lf 139103322218701) (lf 3211553)) (node (lf 88255274378863047984037892) (lf 118211393151171) (lf 107598678076773038304034852) (lf 3318163)) (node (lf 3959873587) (lf 999913480378728646) (lf 974965) (lf 14362402902)))) (node (node (node (node (lf 172037) (lf 125354526933016) (lf 172037) (lf 172037)) (lf 1499191) (lf 6107586579) (lf 7852433461)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 172627285393434) (lf 123709622493385) (lf 141304358969569)) (node (lf 14832378013) (lf 4765294659) (lf 122610245099679) (lf 3522871)) (node (lf 1384489) (lf 128107668971721) (lf 66527500738601) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 15436415016) (lf 110512261243017) (lf 110512261243017)) (lf 31339772813353) (lf 120960574849172) (lf 141303956054201)) (node (node (lf 7896026205551422750854) (lf 17047289928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 95507501207548606221221916) (lf 12765561280206010400794) (lf 3326211)) (node (lf 53328528777241) (lf 55531042086981) (lf 106390194929471083827036192) (lf 3342661)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 1117020816129425576) (lf 3473789))) (node (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 66524816023593) (lf 122060220711062) (lf 1925307)) (node (node (lf 6789122479188201341064) (lf 138552827412566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 140200686117051) (lf 68725987057693) (lf 3227925)) (node (lf 6644080675) (lf 8412670172895966150788) (lf 9445746396616225063072) (lf 3473749)) (node (lf 15906250925) (lf 14832771277) (lf 130307900350637) (lf 15301910628))) (node (node (node (lf 83417800140907063963435012) (lf 105565599039546) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136902151184565) (lf 48933972287513) (lf 141304358756543)) (node (node (lf 1286173) (lf 15705342052) (lf 1286173) (lf 1286173)) (lf 141300197744829) (lf 9298167940976811344076) (lf 3408169)) (node (lf 99517413499043) (lf 7896134315035445444742) (lf 130307497435301) (lf 3473761)) (node (lf 29140480991253) (lf 6510223437) (lf 974947) (lf 16644104312)))) (node (node (node (node (lf 1220741) (lf 138548666662936) (lf 1220741) (lf 1220741)) (lf 11437512781245968695318) (lf 102762974726248130400632900) (lf 2039929)) (node (node (lf 87421443301523) (lf 136352327729216) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311931) (lf 119311307448473) (lf 141304224751809)) (node (lf 10805829783) (lf 6644359235) (lf 8265145767599913156766) (lf 3440955)) (node (lf 10920940896786378424328) (lf 8560226109437932765320) (lf 7047028777) (lf 3408249))) (node (node (node (lf 1207006484530167812) (lf 17047027752) (lf 1207006484530167812) (lf 1207006484530167812)) (lf 35737953558553) (lf 103367511432038939215151174) (lf 140754200232120)) (node (node (lf 84628054252196339615170568) (lf 125358553464916) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115557187741) (lf 53332555817037) (lf 3514795)) (node (lf 106113677910169) (lf 112713432342723) (lf 141302345490649) (lf 3375433)) (node (lf 129204227498147) (lf 1679437) (lf 129758144315562) (lf 12080021509))) (node (node (node (lf 82814444134824463330082835) (lf 105565330604086) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106115288719541) (lf 66526426882133) (lf 68726792364093)) (node (node (lf 7969822190145161560200) (lf 15436824666) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015911309471) (lf 123709890978005) (lf 3408153)) (node (lf 93469629776035) (lf 179225227747394) (lf 57731139264549) (lf 3408215)) (node (lf 8707709976289488486564) (lf 15906611405) (lf 139104127590573) (lf 16643981317))) (node (node (node (lf 99516339626131) (lf 119859250413626) (lf 99516339626131) (lf 99516339626131)) (lf 106115288604825) (lf 66526963769369) (lf 8658067577)) (node (node (lf 6241361947) (lf 1917158) (lf 6241361947) (lf 6241361947)) (lf 141300197728433) (lf 9298154428528259072156) (lf 3522857)) (node (lf 125905692598437) (lf 44535120453701) (lf 129757741613220) (lf 3391845)) (node (lf 93091568025198314593337380) (lf 123709085573321) (lf 811059) (lf 1917073))))) (node (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (lf 101716973625493) (lf 5839167571) (lf 8121131093)) (node (node (lf 117110136316053) (lf 136351925076026) (lf 117110136316053) (lf 117110136316053)) (lf 9150418326558640242840) (lf 119311441764505) (lf 70926889394241)) (node (node (lf 6241624093) (lf 16913350780) (lf 6241624093) (lf 6241624093)) (lf 7121298999747529801888) (lf 123710025162959) (lf 3506485)) (node (lf 100616656707747) (lf 99135754527527676485861384) (lf 127558852591782) (lf 3285391))) (node (node (node (lf 1368199) (lf 105564391079976) (lf 1368199) (lf 1368199)) (lf 104465954168998) (lf 102762974726248130400518164) (lf 113643749955258445950943288)) (node (node (lf 118209782161559) (lf 119860189937736) (lf 118209782161559) (lf 118209782161559)) (lf 68723570860061) (lf 136903761928345) (lf 1157564759124213952)) (node (lf 14966579355) (lf 111063963566275) (lf 53332690051161) (lf 3440961)) (node (lf 92919941079177) (lf 181424519471170) (lf 136904835915977) (lf 3539321))) (node (node (node (lf 1302663) (lf 116560312827956) (lf 1302663) (lf 1302663)) (lf 35737953542185) (lf 122610110881943) (lf 2072811)) (node (node (lf 101715631349911) (lf 17047388244) (lf 101715631349911) (lf 101715631349911)) (lf 139101174472885) (lf 51133398294557) (lf 3178765)) (node (lf 7084274890716363292816) (lf 117111747322053) (lf 141302345441489) (lf 3539273)) (node (lf 7315365933) (lf 7315497029) (lf 8389501005) (lf 14228168788))) (node (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 106115288719513) (lf 66526426882121) (lf 14020088509751603462204)) (node (node (lf 1270064574820999186) (lf 125359358771296) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 1144019321196298398) (lf 123709890928845) (lf 3244315)) (node (lf 55528894308389) (lf 118211393167559) (lf 107598678076773038304280612) (lf 3359067)) (node (lf 3959857203) (lf 13893198023) (lf 1135037413527748780) (lf 2080901)))) (node (node (node (node (lf 1597603) (lf 117657945423896) (lf 1597603) (lf 1597603)) (lf 101167217803412) (lf 6107619411) (lf 8389566517)) (node (node (lf 7822230218758660702340) (lf 116561118134336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 172627352576050) (lf 136903762043081) (lf 8657838145)) (node (node (lf 14832345243) (lf 17047715964) (lf 14832345243) (lf 14832345243)) (lf 9445602264933327044768) (lf 140202833862815) (lf 3424567)) (node (lf 819747502366670982) (lf 119310502125705) (lf 7047258185) (lf 3482023))) (node (node (node (lf 1188972293469052932) (lf 119858042454056) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 104465886920854) (lf 120960776315076) (lf 113643749955257345633878072)) (node (node (lf 118209782210711) (lf 15705112648) (lf 118209782210711) (lf 118209782210711)) (lf 68723839311901) (lf 1794139) (lf 3195139)) (node (lf 8191210140627843104918) (lf 46734412161093) (lf 106390194929471084095537232) (lf 3547567)) (node (lf 128104984289445) (lf 129206375243971) (lf 136904835899561) (lf 3391869))) (node (node (node (lf 1319057) (lf 125356405981236) (lf 1319057) (lf 1319057)) (lf 66524279119913) (lf 122060287959190) (lf 2089179)) (node (node (lf 119307817394325) (lf 15436791894) (lf 119307817394325) (lf 119307817394325)) (lf 139100905971869) (lf 68725987057749) (lf 3293453)) (node (lf 8265006124671490523280) (lf 7822338331541218279556) (lf 9445746397716005191840) (lf 3375445)) (node (lf 15906218155) (lf 14832738507) (lf 13429788191944442740780) (lf 15033171973))) (node (node (node (lf 29139004497941) (lf 136351656640566) (lf 29139004497941) (lf 29139004497941)) (lf 136901614297241) (lf 66526963769429) (lf 1153060608667254972)) (node (node (lf 837756402579759250) (lf 138553498501216) (lf 837756402579759250) (lf 837756402579759250)) (lf 1441222253865271328) (lf 139103322218653) (lf 3277089)) (node (lf 88255274414894044026257412) (lf 127007486173379) (lf 130307766132933) (lf 3375457)) (node (lf 3959840787) (lf 1712209) (lf 958563) (lf 15033491552)))) (node (node (node (node (lf 303109) (lf 15436283928) (lf 303109) (lf 303109)) (lf 1396146674501828630) (lf 1744981) (lf 8121147479)) (node (node (lf 47832447000599) (lf 125357211287616) (lf 47832447000599) (lf 47832447000599)) (lf 855787295844155546) (lf 136904298930389) (lf 141304358969537)) (node (lf 12684861589) (lf 5033730115) (lf 140202699579599) (lf 3211577)) (node (lf 1333096278779002888) (lf 119311039013001) (lf 57731139051561) (lf 3424627))) (node (node (node (lf 6198790635083801870468) (lf 15704850472) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 31339772813337) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 1253401) (lf 117661971955796) (lf 1253401) (lf 1253401)) (lf 95509714830349899919622172) (lf 999920078253801626) (lf 3416479)) (node (lf 53330676293657) (lf 97926090784102505085681668) (lf 106390194929469984315408416) (lf 3162439)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 1049465172316979368) (lf 3506557))) (node (node (node (lf 1543675923) (lf 138550545711156) (lf 1543675923) (lf 1543675923)) (lf 66524816023577) (lf 1777753) (lf 1794235)) (node (node (lf 7969822190145161576596) (lf 17047404630) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115691372703) (lf 68725718556749) (lf 3277077)) (node (lf 11208532131) (lf 8412670172896167501956) (lf 6778806339) (lf 3490133)) (node (lf 12684992677) (lf 15906513101) (lf 139104127639757) (lf 1884293))) (node (node (node (lf 83418980840616371454885892) (lf 109963645616186) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 101716973658265) (lf 66526426865689) (lf 17114587327)) (node (node (lf 2214830107) (lf 136354743648356) (lf 2214830107) (lf 2214830107)) (lf 106115691389089) (lf 8265136760400524181660) (lf 3424553)) (node (lf 125905692565667) (lf 8486430125394151096454) (lf 129757943210180) (lf 3490145)) (node (lf 33538930286629) (lf 6510223433) (lf 974931) (lf 16912539772)))) (node (node (node (node (lf 1351813) (lf 17046896664) (lf 1351813) (lf 1351813)) (lf 1396180759429439510) (lf 102762089264516544363790356) (lf 70926621139049)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 33539064504365) (lf 136903762026649) (lf 141304224555201)) (node (lf 12819112095) (lf 6644392003) (lf 9371954918371161194654) (lf 3277117)) (node (lf 1333122668064743432) (lf 8560262138234951729288) (lf 66527500509225) (lf 3424633))) (node (node (node (lf 1417373) (lf 100067638165556) (lf 1417373) (lf 1417373)) (lf 66524816023607) (lf 103366625961301253300994070) (lf 136904768684216)) (node (node (lf 84628054252200188107210760) (lf 15436775508) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399665325) (lf 68725987057755) (lf 3547567)) (node (lf 123705863954585) (lf 117111478853827) (lf 141302345490641) (lf 3408201)) (node (lf 102266125508770) (lf 5167996997) (lf 1941613) (lf 12214255621))) (node (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 101717107974313) (lf 48934106603545) (lf 14020102025498824900700)) (node (node (lf 1269787) (lf 15705260122) (lf 1269787) (lf 1269787)) (lf 140200551866551) (lf 123709890977997) (lf 3424537)) (node (lf 1351717) (lf 179226167271490) (lf 59930162520133) (lf 3424599)) (node (lf 106114751766697) (lf 8707854109071898132676) (lf 1135037413930598604) (lf 16644087928))) (node (node (node (lf 117108525670547) (lf 123157785346106) (lf 117108525670547) (lf 117108525670547)) (lf 136902151184553) (lf 66526426767385) (lf 70926889590881)) (node (node (lf 4093911069) (lf 16644882552) (lf 4093911069) (lf 4093911069)) (lf 141300197728417) (lf 1826911) (lf 3375413)) (node (lf 125906229469349) (lf 40136939708425) (lf 128108608413863) (lf 3424613)) (node (lf 93091568025198314593337364) (lf 123709085556937) (lf 679987) (lf 2080913))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7fa3a4c7490ffd1ea649a86248e9319343fe46c7807a1b1c3d48749074d27a612889e88d7304dc34685310d7218b23bbc7790eed2b5604a821a8d831b04385821a95a71bd40cc46b78f5e1adc568c72505d5288651087ae959f04dc2918acd958e14c2565c5bf0af12b261518662958f1d6c3b74ac58c0624a42e0893495871ee44d081fc9583021c06e4abf938e1dc255ec26f01b52aee34484790b322ae435c862495731a241fb84790a5d2ade0f281fc9563019c55846bd8d7a1dda55ac08104212ace0538a3c95630ca42194aaf8926287a556c46f12b12aae247863e955301c41004aa788da2a961fb852e8e1f1e843874aa3814e099c06d4aa18c0e11dc0388a650c552a7e05380da953b181c23b82570c511af653f86bd0f212a6e10e8a978ec61e7e3bc87128197034c06580648d731ae43cf45238c362a5a28ec51d0c9e148a54cc75b0f3529ae30a8a6a952f025c2204a9586661072549c6830cbd2a46203841c951f09e431d4a8d880e1082545c9570acd250e0c685848e5b18144a146bf8d7e1cb2544c56d0ccd2a1e1fb86830bd52a1604b8a8383da086a540c263041529fe34783f70bd50cc619885648f5712e419484348db71c2c3dd86da86ff110c1bf80bc8d5f1eac3574a7d826e0bc253dc1c305e129e60f2821a94ef01bc0ff4a7585360bb2539c24b03ce0a6c49f4a718b561602537c6c7007929b627f8550926b24d43cf4a6b880e29a6038842094cf164c19985648d5b265c2b246ab8d5a1aaa532c7a513361082531c07103fd29862fc85ed00e2059c126820094bf1ea43a44a5d86460f341aa4a5b82ae088c10742cb831606da164c2cb059129661eb83d30aed295e132822694ab0f641a74a5387b20d52528ca51105216444554a518b3a163c4194a4f916a165c47d4a4d849a292e01680c09493235c24288c6948f1a0c4858a458c8a2432521c27d028a036a520c2c7041928fe1b48580947b121c2284a3b86d6114251cc7c513bb181c4ee4a1b82fe083a384c7091436189a4eec45d13b928de0c3822a946b166431247438f1e1d0a519c36708a5267e3048017002a18640f2899f0c5128c62df8576945f06341154a2d8a0214c2515c62d1453263c3ce4a27869610ca512c27b0c75288e249863e94431ec437a475f8f421d7a3adc7bb0eb5287e13d863c943b186410c4a1b8d7e1e9a509c019002a284a50cc3f70a69285e207850109651d463a887b10ee1285619083769427133c20f4a1184c618fa37ec6bf0df91bde3d086f6941f18bc3314a0d869615da505c2d9136118be31787028adb18bc3a945698ad217bc2b64a0985a608a2503c18b0b0528162b5877d0de9280e15189849403062c4ce46b98d721dca4ffc7570cc61af43db49fd8dfe1c663608719051d27ee380872493f309d431e47018f621c024fbc503089d1df63d8877c93eb1e94370c7790dc127ce1a3842e8e471c2c3dd872293e31ae43cf46e58f521b92393c79f0f421c9a4f7c5b31319109e30c868113d9107e20f85f1084d27b6301862893d7122c22749e98c1218a24f3c3a9064d27963f2864d0fb1278e163825d0615278630b862893bf098c31e49dd803200544ee4981869a01120cbc197130218b24eec4070845276e131822893b30a7433146f98e0a067435dc6bb0df1275e14e82ea93ab0d0c21745dd8bba01124e9c5a904fe18ea4e8c18b139f099411649cd86e211524e5c66313931e744e3c7b10f5d27162d085809387122c4e0c6a10c7126fe242863e937b062c11549bb890a18e24dcc5a10c7d26de13a863a936b251437f49ad891626b24d9c7e10c8a1f924d8c25d045126be24089ad8a12113a4c0c9810df126ae2cd819c9353120422749a784e2082a4d2c609133d268e10089a18d7e1c22164c2c90089267e3ce87b10e0208024cec25f0455266e35e875693331a7431e499788461e063c0878f0ea9265610089938eae26463bc8706931f1ec43a8498d84f218fa4c5c9510e0926260bf820a8a27144c22a4987869615ea4c2c4bf0cc5260e3a189818f1e1e8a4bfc69d040b09a431d41fb83f617cc102497d8d821c624bdc69d12f309a431e496f86d625ba37dc9750df525de2d0863892eb1af43a24973893618e24b8c36b0b0925be241845092db168c2c2496b8d321224284855292ab2554380496984c608aa4b3c1e7054607f24b2c611066615aa4b1c695094a18f24b0c34d08560844162895f858601124aec485089d256e2bd857907b60d3a4acc6070c49255e3be89558f621e724a9c15f0af9254635d8780929f025c10d47378d5a1cdc1ae4949800605a44a446c9928e24a2358c03d0d621b22355c6ab0005253603680731297000c4a4c03d0d561ea4363494784321e6c4a2c7bb0e15250e2c68566928317642eb8044927f18240fe493d8b8224ee156866092730dac226493781be019c03249358cbe18be35c87b28c5b18bc2f6862c92670dac2c44931814e1142497c36b0b0124b61b5892b83161612494c6050b1a189a493c0870865249611f886a9247092c42e492190ba0954411491f923e232c23c88a4923f118c23388a8923b217c23388629237246442e824b107d246611c823f1085245e47f858d11e52456466846311cd244e4898915116e118c45d491588de117446549139186234c22c88ec9223189430286071179) (ReplayFast.packedGroup 6 0x7640c14b9184ce2e3e0538228971b0a7c0b2893e97172de431c4b8987ee22ba5c3c015002e08025c2c42304020ca45c1c15f0af52e060c78b7f801e055c4ad4b7d96fa22ec22d88a896fb116423088a296f712ec2104b798b42240a5bbc24705d52dd61a588b496e70d141934b71893e2dbe137863c96db02541144b6b96d2243a5b2c49f16c92da6323890896cf169c31c437d919a140446d431d863a10741be83c10e612d96140863c81ef016c07b80e480071564001473186721cdc398473b82720d7635a86ee80070d74001873a96c70cd420e4b618c8a23525afc84b0a0221225aec6ed02712d6e207844096b32d6412a824b10412d66413824f10852d5e5ab8243049e20fa5abc8210472208a3e3c29b0f8d2d5647888d70a0223925a9c5170a3200225a8c3e507d60e825a7c591104d2d3604482c504192d2e5a5882304b220125a5c245048620025a4c259005a06825a2c8f1097e2392598c8fb0b2a20f2589c3eb07d20c9a585c029004a114256bc8eb097e237a28fc81f11e220f445a847b07ee00b41c2451b8a3e012428d4ac995922b5c23c847f10252b5e454847d10152b26476881b08f622c24b0c34707351fc619f839a8fdb1fc43f6493d8b22166c47b404d809a006a3fcc7f9104608f440047f984a608ec40247f38b8223d23f8c7f1119611ac40947978f2e1fcc32f47f78866046421747f5815a08a23f9c6610546213425f884a8fe3118c23e880e8fdf021c06b47d780161f5a3f6c8ed11a6119440d47eb909a212423188548fd30a8c2e087df0c5e19823f1c029004e16223ccc1590f311f7e0b389668faf02043eac20f041a075c00f47978f2e197a3e8c49b0f97169c31f47c783ce091c0b381fc8f8708ec17547bb89361ec62d6863e8f4304dc12982f08f33072c0c1479790fe12fc43e47958d0a24f2008c7cb00211e4e3e387968f0f1f0c3ca47798fc61e4a3b4c7d10f0d1d9e3ef87788e431f9c3b4404b8fae1d9a011c7d50e41006e00d8022806f006c01b4039803600e2004c0090095001e003804a800b001402540118fda00423cbc7eb00211e563f480108f271fdc00847878fde00423bcc7f500211da63fc80108ecf1fcc00847218fe20042023c047002100a60148010804f009c0084025804a004201ec7210079000e39080028d6b1e1c35a46b38f321aca378c7990de11b563cc86d48d8b1e6436246018f4218023b1c7b10f2901763d8805c8e5f1ec43b4471b8f621c6a366c7bb0d991b8e3dd87668da71cbc37146d18ef21d8a300c7970c011b363c9860080bb1b4c02e403d8da200f2365c6cb00791ad6366803c80071ad400146b38d66000a385c2450e1500860108960958b181c56b4aab8cfa2b12550c251154124f6305893c94cf183c5984a558c362c4a529c61114cd291e1338b0a942b183c564499f8472267a213c23f084d259e307896680ef005403b416f802e05ba0b5c01702d505b600b816c8673006419c433780320cda018c013006100be009802e8067004c0194075802a01d2202c5ad155501460288b44880700a450a4401804229521bcc02114a50dde3448a4686eb00a41bc435780520dd21a9c02906ed00ee01083528047008c01d405380a610120f0c0530805022e0298400803b0074045408f803a023a046c01d0119024600e8090828f01440f0404f809e051a0a6c04f029900de0118036829f013c0a74039804600e20a4c04f029102c601280b081670094059418f804e063a05ac02501690d3e010834e8127007404941e380a2078a0a5c04f0295064e01381928323009c0c8435580420d521a8c02106a106160108356803f007c0c24183803e060a1dbc3cd076d2c1e5848b0694bb008452e4b478b5e18fa385c61908d6025c314879b0f761c2c10f4b458392078a5a1c13704920bb25a0c03501b52cfe1fc839a967b0dcc2c44b3b828a155259cc7af0c512cde01a80dc8e071e843814b358346160a3d7c7af0f392cce20788b68f1f143433c478d8f461e3c3c68a8686770e141c3831506752cc626a876d8566198a367c03d0eda1b3a597c1190a992cb625f88b88d5f1abc00147338f321cca595c03501a92ca61ac8580964f12fc32f4b25812e20323d7c7b10f5e1982591c651118d2c8619483ef07352c7e2d7863a8c8316cc3204b1d881e22e23c4c9c70f1117861a485768bbf177c02185e09637062c1134b1990e6186c46b4b17831a08ba2f1c041007e178a58ac129025a2572589c09708d2110a588c955127d13be27984f1008913b627684ef00892c3e22c8a90961b083c105811701192c2e16b80a304512c26327865711152c1e472865110f92c16442829d1135256e4ad80210af52c0e3438adc960307b410c47958f2a180257fc333114d2bf6013804a952b11b42048a9495f7079c0f2885a95f3121421843b786460eda57bc5c10cbd2bd60f381fc95e707944a7479f8c1a1704199865f0ada10723a9c7a10ea51dfe3d0877e8dbf1e8436f47458f3e1d12578c3850f661d063d0874095df120c49c4aed8f661c3c10d47158e5e1c52575c27d060d2b7e2e087b115bd2a962308aa495d311fc5724ae78312160a572c9c90c592b8e2d0858295c311fc3164adf8f5e197a56ec2ad0c1e198a56dc78f0f192b66303859908e62b5e4ac8991945210723fec17f0b4a15ea3abc7571322)) (q (ReplayFast.packedGroup 6 0x934616881e803720f400d87e911f5006e41e80e7121a0a8c3ff88f10fce006c382870713421c043a186e10eee1ee43928a1514ce198425c84cf0b7e231c5ff88b501f2115c617847b085e147c40f40f9897223c426788c70b7e1ffc3f380f9103e127c4c3842f0a3f01ec0428345069a1c840228177185103e647884cf107a03e45248a7d097223c426788c717fe22d441e802d016e149c29580bf0b3a10ec28f40f9897223c426780f9118d149e47884cf118e16fc26984b90fca172435a86ef0a4e207c24f8bf5116a0fdc09c85348a4f03e424d8631116a15dc2ce8be881f310bc5fa8be90b3a22d200dc83d01ce243415188f103ce07fc03380f9118e133c6078a15103e1ee435f852708ae116423688d7116a1014140801b1141149e2678a150f661c3c0f382a3107a303c40f896702be149c27f8be70ea6079c0ff806d177e1f9420e860106520c6c2bd8af50b5a2faa293c83d099e28545df8bc90546079c3dc86bf0f6e1ddc60782eb184503e60f3896702be20f4073890d11e21c2445a853309fe03e4293847b08c2285440f88d70f662e644ae870f15a903e641e80e7121a259c0af8709009a196c35380e7121a259c0af82a303ce07fc0338709116a23c41fb859d0e7a127c40f80f9142a1ecc3a08be90a5103e60f3896702be0a8c0ff80670e1222d42ce84b9086a2fa439f89c701f11cf64788987086628543d987b70e821ddc5f48537103e04c414080dc8a6720f4073890d12ce057c384804d0cb61a9c073890d12ce057c15181e703fe019c38488b511e20fdc39e845708f6261c40f8a15050203743db81310eee14ca39ec0e7121a259c0af82a303ce07fc0338709116a167447883f7082e1f9460484b909a613544c3849f149210d440f8be900d21cf457a875b1841261e25c84308e1316b44c340e7854623c4127870917fa23ec46380e7142a1ecc38189f112ce057c59640e791e2093c5fe84bf01cd30c6580887297cf101c46b849317ce113c56acad510e52e6e35d819885e31b14365401b907a1ffc3d082f11736207c09880dd182a006a617c45715f210dc46b834b08c222d2616c49f18572de431f4c2996f215e2613c93912052f460af8bd0984b102420e4c238fca0d72610c35b1815307e1a58c1a983b019c21a4c1b890610ba60cc6cb0e660cea60bc90f180319244724be986520d2c60088b489c7138c218409b82ce2fa404d4c15894e1ec2609c9c70e1930460f387188c5f18bc50a4c0f849a298a606c62f03fd302e208843c9813285455f852e980f1d6c39e4ba584922e92602c4070879300e2d3892e8f97129c3e54abd814e124c55e476f8dc61dba5bbc29b16ed30061fb8bb297ff126c5fa4bfd899e2f644e48a1487eb0fdc5fe40e1898203821aec5310a5e04e41fa835c96870a6c5a1410188c20fdc55281010a69038607084b297fb16745d94bfb824e01925f7c535078614c25f6c10b00c200725e2c71b0e492e7e0168385173e0e1a5d7c5a3125d29de0b082008543079c1508a76974b079c5e24381870221625bac2a5051d29f614e8a7c87032dac15181e707022d145f64b2d8c52189c23c858b130e22d24fec46311ad267e2678b2c8e3b045406e438197de20f44638381046a093c1268873121a2dc440f438197de20f447884af03ce2dac15189fd118e039c48681e705461c6407cc2a303ce07fc03380f90fca285425c84d315f210c421a88d708ae127c24d8329103e22d4034802d15ea10441ad838103ce0a3a073c8c705461c2447d80e713421ee43d38a150c5212e44cf40e7918e0a8c38488fb03ce07fc03380e7142a1ecc4f88b750c51039e15181e7118e03e43f284b909a62ebc38e80e7052114a65d2890287031c743a0875f070214a421e4b7588ae11e45ba8432933f115c23c8bf5116903e60f382a301f125f623e89e88f7f267c3df40f994ce1ecc3d6870312fa03e25fcc7b70eee14c25fbc7070dc202f25fac34b085d2bd657a8bc917e705844a54bf1868a10ba073c1e7179207fc35a80590dd2039a5f7c1e716d60a8c47884cf17db285438cc7190f592fae19788b497d301b41014be789262e5a206c40d00da10825ecc46f13d9026e2ac85570d5d016e02d809a8a5b1c1c370899b0e0a1d0c4a8807108e200b41998bd9149a14b41c34be5938a0dc44ad4be3806206725e2c29b17892f862538bca97bf101c46b4a3b814e28ea5eecbdb031a11542888bb89477124451d4bdb831a0dcc5dc4bd98666165c20e85fb12c92f5e18d876297ab10340368a6497a710745e8c3290af92f3e1998568979b123c5b34bcb8b5a18e25d6c28117592f2614f816515e92f1e2538b66978b01c45a18bc393f607fa5e0c40708812efe0f382a1177b01cc0ff4bbb84ce20725dcc009000a009a07cc1ff01f20a425dbc02d033d2ed62ea857c976700b41c3470982ce16543848af49763059c2b44baf8e0627c40ff862900ce115c2184a6594ca18a25d6c4930c792eae2e889089753134426686b0971b093c0f38b8c883308042fd84190ad52e9e2cd8626932b01c44ca8a68974b16842bd4ba38816103435543f1899a0fc25d0c3f708f614ba534c47114d1105620a86b2973f0c541af4b9d8b3e22aa5cdc7a10f86207c13788729733121c5cbc0a7089d2e56033829b03fd12f625e83f187e214ba5c9c57b0aee) (ReplayFast.packedGroup 6 0x11f43448cb49a5b02b40324d2b82ae007a694c255185d349e2e28a6e985f18146174d25864a0d4a691c5bf12a5348624c8ac09a3f09645db4d1d89b2198a68dc60d09ae0cbc20e4d19847e087a68bc4431a2b0d642c44d138da602f2688c5a10c75343e03881fa9a1b099458d4d0b82f20842684c59d1a0f00b412981a08f5317042c687a89463197c1948a309a0b057c0ce4d03853a1982680c5a5125533fe107805f16192dee2048b7a835b08bc0d6822899fb181431289570ad533ee2e0856512a233e63da865e94ef133c33141e98c1207a453b4cf781ba036c02f80b499eb021c2184cf38ad617f41004c4d874231341d14cf184ba0832677c29d10b533b60c8822a88030464200800d01192f165e2828e99d7181c3a989f1084617dc3124ce5841e082c08b8ce499d3082c160c2bf05820112673c20f041615e42bd811707b633960ed804499c716a44c64ce18cbe198c2e382a714dd337e13c827b006d29ae22f8a6a99bb1214217441587ba046c02244138826105266dc60b0d061fa266cc66f19af10d42ba82108663182c2e583308b0b0d942c24cd58d2e274a669c12b016133464878ccf8d022282622c019002e15a2605c5830b020d940c6802892bf17bc6224315862a302a3edc7db12bd0b3e3ed82ce8e7b1f6c39e4c238fb6308a2eec7db0bb9314e3ed8c52987f1f6c61f49818fb626025edc7db17b52f763ed8bdc808f1f6c02340258fb60092013c7db004d2c2e3ed8b0a80531f6c01447e38fb61f8a277c7db09dd13b63ed84ec961b1f6c58642c98fb60b22022c7db008925063ed8940999b074c0f141cb839606fa665c7630f3a18aa664c11104192c4611c861903ca2c443134cc78fb6009c0148589009529b6106821104f2007a334c2ad0cd1252619a832d129102ee2208a6d0175331613282d31635330e04b80ba998312845b34cbf9452108a65ec071132d2fae3508bea8c5f18bc4b34b9b8c5a2e6c3d149978c26165c19989970e7d32ee057822e9973051c187473f82ce1cfc2fe8964996f04dc05d4cb58b1a18b2659c40f0a021102658c6970c7532be2678a90995b1a7431d4c378b5230da655c2d9163532a62c4822508a9329e053848d13ed278622e89e0994b0bac3308ca3938e1c925e0c1410a991c46016870d0e221c4c4c787430dc21b445488bb3017e2f0425c83ef14db04c45364ca1812e087a64fc60d098a198a64ec409098a1082648c1e51921326e154816503f932663cd89451601325e2438432992b251c31446d98d621b6235bc6b715b92fce0b28bf2977b18541558bbc94eb08cc53a4c9382620bb2648c2330431323e08e80b4960716a431f46c1812e1b023f3c2ad0c1e01c426781ff0e061ecc581437f880e117c03886150eae07fc37f87070eb61b841bf47db8fb61f9a296c0710c2a14b239fc1670b2e1cfa646c60f181a1982645c18f0b0532260c78588990f162c2bd4c8580b20392101c2b104051c7e54c8442856f0adc35a871e9907135c32f49b5936a07fa610c4a5184131f62048c7c99030a044b147db8c9a1f6a63fc1e504310ad635a871f056931f60388c3897b319fc5ec4c7b8d9a1e6a63cc607151931de2808aa498eb041c0818a8c98e70fbc2f54c578a02315a638c169055224fa2afc9c70cbe263c3b1855f08392a2e304859502ce2a2c3134c6f891631b635089f898d702940a54c698aae1564355452d82ce14b41004c6783c606e239fc3330c2a259410085fb0e7d3196141863c98c71544318854c97ef2fdc100494f8c36253a630c0dd01b204740a547518ea214c2073c68301ce2a9262fc5b30c7d252e19a832d1295317636687ac98b7035462cc1210295315e3478aa498ab12042184c538baa174c0224c5184f6313e043820c9277183c49d42cf859a0b3c0224529880e117c2944757880e117c0388757084531361908374989705fc2bc4c498c160ab41238167188f1dfc3818567188b17f40fe4c438242013a620c26304c21fb261fc17f0baa174c105820f022e01123fdc7fb000e00143b446018ab207a4300494982c625222e6c60b056217343304c3d8ab207a43b14c3b84c6089a61cc615054613140ff899308411046208835b088530de0c5826d036926062188433023626024afcb4d12bd30d62d88035073d30ce2b8857307bd30be2ca8626985b0d1c60d4c23800e00240124c21828a0372608c45107d6100a604c47f08d2234a5f5c49712f12fa602f801c93d311dc03889e917cf25540ff4bbf88ba2f025dcc58d10652e7e128880082db05540b64acb82be2b2a596c6a116c92bd6350897895ab074c0a34aa3828a153a531c24914c5299e57c843309ce26861c4893986420d423ffc54f0aaa0f94045473f9326108a39ec50b0a0e2ee22eec5db0bb91c2627484308d8705142468aa28a670cd42e18bb08a57130c20e452980e2108a293c4891271006e00d885889ab11ec5cf44d38702135453784d30b8e197a26ac4d50a3f0a9c3314381854a080e2e4866081f314bc073cabf0cbd026e129813705dd00c62d18a0c80370e040f387e5107a2dac15180e7121a006c126881f01f223ec0b385910b8219843d9877f0dee1c0c5d8856704060ca4033851f118e0ccc04d86c30062066a28fc49f086503e641e80e7121a006c28f80f9118d147e47882a3099e304450a40f98462))) (q (q (ReplayFast.packedGroup 6 0x38440d3820e9c27383c0758261013e08ac11482e115fa062c03c80651c22384c1b4804c9c2701e404f806504c208ac11482e10316002c708804d0b02168c3ea4e1181aa042432780f29c1f03ac130861711ae240c5c78d53014e062c0c68a2b004e01e451d8065009a049406a8bdd05ca316e0a180f29457240c30b88d7014e17dc2f68371147a28ec2288455118e22d422b848d09fe04b44788afd17ba2c4c4728329097610744c78771157103ae13086170bee17b432888d712062e3c6a980a70316063416982dd15fa2f745ed8e0f107a22844728a3d118e03ac3908a3b08a2115445a8457091a2c4c2cf88f106521a3425d8a2b083903ae6a98261171e0b745ed82d30316029c03c8a3b08a21154032804d091a03ac62d4e0f8462235c41e8b8f04aa0b4c4504e0d920620f442c87fd11f5382e447887910c222fc662882a9c1309f40a280d69c0f07540a34e0584ce2822664c9e304ba332238fc45d080e1c7c6e54e038106083225ac4c50969380616282c3008927ee17589fb03f937fe242844c9bfb16cc24d826d0c7d37ee12f8ce49bf337e4404823f100937e612b824510b937de40c82571135310e2aa8c430a9537d60c58d309be719344684df18b4e32b26f7c68f013537b60b9857a9bd705c41054de98f3a379e38d828e9bcb06340c385b89bc7168c51f4de1831a160a6efc82d04aa22426eec1c305d5376e305860f109d1d2647684bb11c110563a4841499bf1d2466f4ce58e923392674c74919d1339e3a48ce6859f1d24167473d8e921cf22eec7490bb9314e3a48c52987f1d2461f49818e9226025edc74917b52f763a48bdc800f1d2400340058e920012004c74900112d4e3a48b5289df1d2427744ed8e9213b2164c749059100863a48020806f1d2401b40398e9200e2022c749008925063a489409bb3071c15a4c7b880e181c63d89e09baf181449f82010ad6040c1e386ca9bab0da42c34dd38e922bf40028009000e00a42c34a9f84d62a7a6e8c74909ca13840224dcf841e05c40124dcd8226313a6e5c45d12b11f6e04387da9b9309ac5c74dc783b208426e2c74909de17926e1c74902fe312c2bd83db19c928d62398a34993308fc64c4dc18a9e154c1ea808a99331a1430186191932189a160c74905811f6e3a48c4f041e1f6c6dfc1d702360b426decca31a0536ee0418273041936e63a485a7073a0e6425380369b6f0a7464f882f1b6b194c41b4cb5996a18b44198599175e20a26d9c44d08aa12440584db18c9a23f26d7c67d0d0623b26d6c44f1b57017c0584da98e92139c275804499a333444854da78e920d2c5fa85770af61fdc1ee81d900890ed61f38325076936962d4858292e316ac4b84da3815a08ba6d0c00d016536160918d849b3f168c2c14d9d86ce11326cdc245107d36660a285529b2f321425a4d958156011a6c9c40708b61e7a6c8c08b0a95363e0c481b49b1b122c2264d8b908207b441f4d8988b214042974d878b8222026c2c06301dd360e421883f100621046c0c23d14f935fe0948d7b8e9235ea6bec167156d35ee0028c22933f267c45d84c511b1308e3a48c229af3028404880dc9aef0f841e581e09aeb02942274d7388e204dc3a88a68996f01c41248cb6829b052c0a68111006a036205dc1e5080e025c038845f046e253c3868713131e1b843688421097202ea4dac9b5129d34961ba8355873e0e841e9835499f700d40dc4c9b815e113a549c99f15250c762fd831c8f53182c3d44c398d0633ea296c24d0a592f962048c3893d309444f446b98b422f922f7c47d0d7113e611b8c9a89eb13d402084f8863b17bc18e455f8c22157a269c68309a533ce3098cf28f5319f43d44cfb8b1e33ea39fc5970e7d14b62cb852c9293005c4a44b398c062ce261cc1e7187127a630a89e8932b18544ca4a658c0e29925eac61517a931f60f38c7c988f184c62347578c2a1d5a545c24f151529f63438a7c974b18545d24be5975e2f925fec67f17f91fa630987e88d73095c35c47c38d0a1f0a554c6151551326e30d8af28fcf09243f342038c1e080a588c609162119a63078668987b091c64d46018c261802299c5910a65303e3098c3c94d3185453443f188da0fc218fc615181d000e18f80029693167c5a44c7988ba31e264ec60d1939278630389e0977f185c5df440d8c2a10323e3c6130f8d1c26240870883970f9c692415982b2072a6b8c7190f2935be1cf83e3074535b63a48007000a002402547878e92001c00280090f0d28fe51f87e29ad716a45034d698b56281a3f1c749000a002400387e29acf09bc135882d0c2e20e257ec74915f935961378c149ac70d2c21a4d6184ba0b641134d5f85323576033820c9ab7133c5874d59801605e45864d578c1e0ab455bc233156d355616f82269aa7029c130822a9aa3002c00e46f98c2a00b437c8aa89a9f2c3467f800b19d935363d9865e990f057c6434c8d854632326a5c071046e07fa3e1c29d0f8535260438277041d2b0e1568ac29a8f183c15186609a8b070c0cc4d4380ce1b840604d418dee067a5b2c69716c934fe2318cb29a7b062c053822a98930ab462487b30cc134ee0c382269a7309dc24e8087166d34de00581571619087e3b28715043d2bb60f28aec99f7182c19984cf19f534d63d18adb0bd534ce35a86d700ed34c616c8a569a5f) (ReplayFast.packedGroup 6 0x185c46b801f025a0a4457e822512062f74472818b00b611442c0881f0c2e235c28388f108fa20f412c84ff120617dc2f6858b0d1218b43ce87a3131e1cbc35d86d712de0e4c4638b1309761c84210893709651b5e2c5883d103e0a565db88b4852300440d0c589120504ce45a881f15c21e943bb86e108ae1f9430e88f1095a04dc2f7841701822fbc0828d3280d70014004872080b70044481818d003e185c46b899d06e6112c117812d000d007e00889030c2e235c00f8b5306e60dac45a8133107a167c00889030c2e235c5a9836b116a03ac40f801f06e60a44099883d005a05444b088a104ae11fc1ac88dd0fca18642fc862d0f3a1e8c3d3871b0d761d0c35f806b07060e140d083c10dae0b744458295051e016c07d86d88daf240c30b88d706e6001a099cd7f140101ae12b847f0c5a1e9c35f87a50dc21e8c3a186bb0fca235c0f8802d13ea0e0c1c280bf00ce0ca41e08133026e23c40d08a6f0d6a1b5c5ba806b118e12042194b758d560cac03b41a19bba0682148c0eb0022207c00f861711ae240c5a9837312c2228412b836b116a11fc1b888dd0e4202b4500883d0b3e0a443164b53803e004448186171952235a572c0ad08a926760c6858892c30b5c4b048dd80222da446e496195fa09746bd822a91bb19f4487476b800e1fea336c18d0e410dde0578d7a85db1a2c450401f802203ac40f861711ae240c025883d003e08bc11385890b06025412e835908920dac45088b50d1600b423f88a10b16096430e862d0f461e943a186e1070a02fc1f78131026e23c42a685530cda1a9200fc81f05da012c41e8e35044606340568bdb0b0211342c5845706ee007c3ea820f175e057c0cb88b4803f115c04a883d103e019c4fa88b50906378c00f8cfe86ef207c1768e3517b602b422682230c3a19ec345867d06ee228448788f1058e29042408cc901190bb6025883d015e26c422a88a106d622d4345802d0b3e096457080fd0f4500460088e17015e282c17686f18c9a226a176c01105c2385c057822904be08c450580eb0c8a0bb2354c6f10d950bb617682e10a321a2c057861d0ed6205c41a8e3b0d5219e23b5c0af0a32113c22b84550c9a193c32882ed05c21a2c30e836b0cf21aa44d784db89b6201c4008811101a0a742cd8ae5193d136e41b83bb8b3618b414888ae85db0b8428c868b015e187440e883b0b3619e4354844f08ae122431688b305231e8c01680fd8d76067a025c25f1635004607586170bf217b45cd8a0b1c220b7c02582ed101e1f24467889110f600445008257006e386432288d5053a23741758725138e1c6c4ec8d0316ea0a441e480fd0d6a1dac1dd8369114a387c57043bb8776162c2c043bb8a1a14943168ae108ae11dc45288b709b60ff43f88961095e0fb432683ba91bb0a742fc8de885db012c70882df1736282c07585091c820bb23fdc37106e600140144677831a144e59e800685db26bc40b8899110635b445f825705da144c46e86770f0f191448047198226013a33bc5f90d020a7438c8c9e85db0f9c32289010d0226bc45f8509053a2b4414e85f90bda271c38d89d9193e0a4425c88dd01be12da025cb9b01d6185c33b88cf1ada145c505889911d21a3440b8257026e11f430e8e13106a097c4ce818708aa0d9c1b688ad00961664316844f0f4e12b435f808105da0a6410646779736282c07586170f0e19dc40788911196095c5008e13105900460048005000e004233bcb9b1c8219dc70847879c72390428b8b530ff61a343c34e4188aa38fe1b987e29c73224434688ca9c232e6c30b822f1c7219ec71f8afd0cf2145c70888ca9c7f19ec3c7c78f15f938e65cd822904be08c41178a0b01d6185c71c8e3f15fa14343268e3511a138fe40b8899106a19144808e3b8c2e233c4d788bf0a1217b4328864f089e220c46e8489053a131445686630b3e2ba271ccb9b0452097c118822f141603ac30b8e3b1c7138f628b8afc9c772bf428b880f112220b470988ca9c732e6c505861d1c6f19e432286a89c6b2f6c22a4e3387520fb41e983269c63145c6bd4e2f8b3620d2709c47d0b36384c6f74e2d836e06d4715c1d103c52e6e6d88e17173638a62c48e2786e635ea712c045069a10ba6dbc0410222022c2a64b9b9c2e02b40758223044a062c0c68c2317b6009428b85810c8a1944326867917361f546db8aef161a007e046803f003d36de30e85ba93eb0964016862d13ea02f25cdc517089a115c33d85810b1618745d788af1c4a120434c8b9b104e200441588251076095c65a89c91b6d389635484ad169a2dcc1a283a919ca01125cdc4570cf6120434c8b0d02be065c40482551735065e12c802d032d388e1838e2183a2051a70fc58b0b26167c466882d1c3b097c6e14e1b893236a42184e198d022d82707c179041d03ae0758e0f014e385a708c67f16c103ae70780eb04c208ac11482e11c2206340138afd06de385470bc6171be533960c08ce50af938565a984549c271c9c31640eb8c2e233c7078261171e0b846b68517173222fc16c8899014e354c70880eb0bee17b45cb845508ae1244246836d039622b447480270d1a061c0ab8835009a09542cf862d0f3a263c70980670106108407784b9097612dc46e4e1384260354089814a9c23383c07582610016027c03c822b04520b847098ced00ca)) (q (ReplayFast.packedGroup 6 0x6340d040eb8022216430b88d712060154047881f04a2016c1ac837306e20dac39088b5031a11fc2cc862d0f461d0c0758a57045e20f404a8449005a27d4558838281d70b5c3f1408f814e28f4133810880ab016c463808f00aa0ba4481861711ae03d405380af103e03ac41e818b167a308a075c59b01d503d617489030c2e235c164883d0b3603ac40f8267045604cc5c740eb8022216412789030fca185c46b85f90bee17b403884770c5a1e743d2898f0e021b842108423063e298455483c5020e070c36586b10e661bb407a88b5149a03ac09d40f591f60dec1b585a30672250c189872080ab016c008885912061f9430b88d70bf217dc2f68055015a0b2441e824f0b3603d440f803700e211dc316879d131e1c04210842301260c7c5308aa903d20f14083832911e2070c47d8a6f0d560cac45a836b0912168c1cf40f5815a0b24032800d001628ec1338e05148e01341d880d517ba316a049c5f70bda03d2047c8c700b6004442c89030c2e235c2fb85ed00ce024c478846f011e02b4164883d049e166c316879d131e03d621080eb899e12ec60b408f80ce231c02d89030c2e235c008808f0122029c51d826701ea22d42cc83f701d61154084c371145e1c82075c61711ae029c702888b016e11bc174801110b2240c3f285f70bda13fc075883d049e18b43ce87a5131e1c043bb8421179214d45d48b5c81d7099c69e409380b6240c30b88d7002217e4049869f121e03ac04780a7091a113c22885070a161daa075c067118e216405681090592207c41e825108ee166c316879d131e1c0464e831f05462c1a02dc9030c2e235c008867b00b603ac344868b11e22284049c513001602b408482c9012600fc0888117028e0c3416b80050ff6141c5724513811e02440538a3b091a051402081190a26113a164c2651379042605682c881d70bb407589030c2e235c08480a7059328ec13386c3137a0132084c61711ae120402d867b1206004408482c90316099430f83b11a1a08ac0058129003a001c08881190a0e153a30fc00d06e20074226804102220464289c507011615521d8c22b015a1c82164c81f0022185c46b89030cf6042445a883d005a1204311861f10b2187433e890f09d210bc1648583031a1b6439e8721015a113a164c5bb0ade0d34164866e821325bc57780af0a0e35ea02dc05b021220f21c9c5a5140d0426481861711ae062c08480af1c51042648189bd04ca0bb202ec3710b11016e31186210c3e004442c89030c2e235c02d8095014e02bc056881f0212063457e8bdb0e420e4c47d8513118e01c402e85f70bda0ca41a08423116a1d640168d1280bb0654008885912061f945c983270b460ec445a88e50cfa0174336c90f0c96222a289c3450866120407543938bea17b40b38ad30efa15ac194832707662422150caef09060f943f841098c2e235c02d80a7103e240c04a86230c42004442c85f70d1219f4478890f0e12231c038810911f6265c49988b48213004442c89030fca185c46b86490c962394445805d116a0dac4b6405d80e2188c31085f90bee17b401680bd0dba263c380842108460a845e481e909860cac53786ab01c6017202dc1951206185c46b80110c3a016c336810911420a2c346822b11e2063439e89cd0e410426481861711ae04240c68b1705ae144a084c05b0cda240c30b88d70e420dc422a84510726042411746d98bea17b419483450db10e4e30b88d712060dc440f86230c3e004442c861d0bea17b416b80090b022c4c28383e906520e4c25688b516e600b436cc8fb02ce28140ce466d92060bb41338229045604ce515866c80b70654481861711ae002c032813300b6228434688f1091a113c22881270ff5016e133805b045504ce00589030c2e235c0998da3024a0a563fd85888267004430b88d71206207c00686230c42187c42c85f90bee04cc22a836b0afe22d407589a9118e01c437c89970523057c4ad88fa8267002c084c73d01d71a24478405b8cf608a4504812517ba03cc01f810d0212007e0a383108023185c0758011103e235c481801f00b604cc148812d0ff50a462258a01107a09641b588b5005a167c23f8371088a2c2c11789b10e7a22845ed88f10d1a04dc0938ae100ca350c3d241338022185c46b805b003e13fc48180eb103e07c42fb85ed0522012c41e82950e4202b46d1845113621cf422b88a111e21a3409b813312de231c36c8005024e145403288e500ce12ec3a884208db313fc28888e5175e12ec59885ee852b0044481861711ae016c148804b107a007c0758295012a04ac36c88b51af6141c1f48b130b12160411188dd0faa23c42cf881f08fe019c4fa867b0d1a19fc450890f13c604440a448dd96e615cc67f46d9803e0a5409580110c2e235c36c850700111b6600f86170022235c14a84470256240c075881f0522012c41e8259006e23c400486d788fa240c30b88d70bee17b41f2851116261fc44728baf0652231c47d84bb132234ba14ac0111206185c46b805b0522012c41e801f01d608bc22889b111421cf414a85808267207c47881370d1a115c12c88b50b3e00b457081970f4a1e9c37086bf018202fc53d8132852b207c478868d08ae096427f858b0bde18b43d186bb0dae0a52099c05702651b5e4b78393118e2c4c25d87e30a2a2392148c0eb0022) (ReplayFast.packedGroup 6 0x63a289c64f10c9136e2d5892e89ab121c67a44ad890e0c4c043843107b213bc167844782f6084a1f8c44d089e0dcc0528d7a8023186400888730777193443643378d1609541754313810e325a148ca5d0739058628c8e3c81db2bbc4b785191c61032e4c7841c80bb17d42f681670acd01562d18da68023004430b8df300a9004614880550022017433c82e11c8219dc112809280bb146428b87e28023017402a801101da0a4433886730cf619343288645015e016c58b844f045211542bf845704620d641b8836b10a6032c41d859b111222cc316879d0f461c043a1816114e6065c5dd889e82c322cc41d815f02ce23e45c9895b06522e641c1802d1039032e02a80ed052219ec3398671015e113c22b82290462032c3d989f10c5a166c65a40cb80aa194432688850022015407682910c9e193433d86730ce202bc22a836b10a60dc402d857f162e28546a385bf0fe62e4c2bc818300860d3c4d78ad6811f166c418405d8022015414886710ce6193433b87fb00ba032c22a844d0b02009c04a80a710a603b4047824f173d023e2c584570cf60154076864f0ca219142f6862d0f3a271c0478801104a20bc41d8c7d054620ac4c284811061023e2c5867b08ae18b43ce8701138e0154326864502c21a642448481011e0eec40e408f80aa03b432286510cf60c4c326864f09b60a8c449808f111d0c4e43c8b0710ea22240cec4c515b905862f685f90b1619ec22b862d0f3a1c045c387a30e861aec4e3877d06260154326864f0ca2191414886170c3a06742d188af095a0d140b0833711090586477881d07ee13540cb89f50e72058403486ae866f17e42f682a3142a07fc25c8c1c833b17b40ce88db1102239c50188f8833b17b42fc8b870bea059c0fe819d0ad6159c6a283c71bae1ccc19b88070fbe207219bca61005a0cda1d8c67d12010d7e32888828657029c246844e863f220c186c65511f90b7625d8a68852b029c133822c81db03b4148cdb100a90a2e2418d9c83d30b84004401d88661fdc00e41a18a7a14ec21740ed8c2e01540d0818b1a6203b444841658b563752076c05502ca068430b864511aa03b40ca81e91636359c4078a070496162c2d285ab119a2294574879483d3059415680550342185c0c585f905be21ec2c185a51ae223320d0c18b00b619dc0c5809282cb004402a81338c9a214a093c2d91b910496004836d1c29042617080a9045d03d62d5892c81db19f45b040eb86e200a2065cae50a2e0012049c05b052901761178da300ba0092047c5f90bda327c0ff8071103901be23b84731015016e1708cba80ab004442c89030c2e235c02a88a1049601bc02d80a7015e02b440f808f031606345ed8afd107a00dc390844d0a22141c2c08b1309fe2394478858b0bde1b5c25d88b5118e00b436c408f80b6240c30b88d7015e389c0d0405b8c2e235c037844f1206114402d822f025a38fa02dc9030c2e235c037845106d622d41b8844f0022216402a88a10496016c30e818b031a2f6c39e883d0e4204b409388f10b3e08a403284790c5a0a2c033879d00f6263c04988c680df004442c80551142092c02d89030c2e235c30e845700de0dc41b58449116a03ac41e859f0c5a1e7438080f5031a2f6c2bf8721011e08a41458487019603b444587c7052229ca047c5f90bda023c092888b172a019207ac45710b22284125836b116a20f42cf862d0f4e1afc224822f011e2ddc44540eb9206185c46b806f0892004442c80551142092c02d818b045e023c445829b05d60a6c2fc8bc4811f0dcc16e87e280df004442c80551142016c481861711ae01bc04a80a7088e207c07584570496185c46b808f116a167c016862d13ea1e9403886e1118e02fc240813711e1023e22b824b1206185c46b85f90bee17b45778489118e23c40388cb70dba1b844c787010f4a108c5308aa90c5a0ca464388fa80df115c008885900aa2284125805b1206185c46b808f11f601bc45a849112de207c46380f5107a2cc453089550c5903d62d5892a80df240c22b808f11f601bc075c83d03161622037c05b0b2601ba047c61711ae115427f84570022216402a88a10496016c48187e50bf217b42ad8d01107a023c51d8a3d091a22d446388f10b3e18b43ce87a30f4a1c0456d8777187a2ef41f886cf0f0a0fc42cf8ab914fe133c2e7408f9206340441e861711ae115c008885900aa2284125805b0b3618b43d186bb011e2ebc45a408f903e2edc41e406f802221640b3824f0c2e235c2fa862d032e1e7440f877d014e28f44b288c680ab016c00888591206185c46b805500de002c056896f059222d441e8599049e023c1ac87fb148e0b5c40f822f08fe2b84016857f0f46065c3a18167070623ec1948b92811f004442c883d049e185c46b8903015a25bc45a8599082e016c3f28ae5147a114427f881f08ae120407a406f8022216430b88d712060154047881f04a2105c02d87e501d601bc4b7845108aa0b2445a8457090213fc41e859901eb2b8401688f10f461e941fb87430eee2ecc29a852f026a0f140cb816502ce3062037c0eb0022216430b88d712060154047881f04a2016c3f28095015e03d439083130b12062c57e883d006e0a842cd88b508fe27d4570802d032e01bc03487a302c2059435586af0e8629bc39c83f306be0e1207ac90301d6)))) (q (q (q (ReplayFast.packedGroup 6 0x2252754c8710cfe219a753c67d120d3a9611a8854929301cc4a44ea3830215f2750c8d11b33253c40c43c982fe3662171c04905c504360eb810d008908b61e283c8835b08b405181ac9a5f220444b8c9910d1036e08f812901b52bde57b8d2e9a2709c46894e2991e638a457b4e9f82060ad274ec1df060d3a6e14e8de69d33231422e88d4997732ec70a4e979a6219824a4c06d12913a5623e847711753a4e2ff8aa89d23213423e880283a7075c0e981b29d1f226412588509d1b117446b4e8b91d2118c46745f786261aac2fb896c82270444089820c8d57127467a41ef974607bc35544198efa1c0420c87629d13002c0464e8784e205ec0d94d1b90f6079c4244331866217ec68d4e7583ea108a493c4571cea249a15fc2bf1c3d3a164468473111d249e22b892715913a0e13e8145062107760de81dc87930f242b24d1d85663472740c4d918ea198a2e5c3350b96159273fc363005101be037880d08fe228a672c04319c937ee6fd8b0b1c7939f612a8257100139ee04084349cf3027c0124e778f3a271c330890e8c2f09cc30b4e7589ba10ba739c6250c5a180c41d825910390ac615886629cc310bc21a808709553976730846f1cb939c613a87d49cdf22ec1fb88a29cdb22bc23c88ea9cd700a401284529c630a744454b9591d61a3c44d452d972a38c446145158a5a215a288c5110a2914b645988c5107623e4477852d103939a643384cf10c132ee65d88ea9ccb22bc41b88d110a6230440c84071cca32f2733c90f11e21a1c4504e6588b6117c40545158a2a0022731c24310c1398645184791175397e176890c9cbb11cc4544921924208fc12188269347119c44847838f06079411a89a29cb706ec0ae40d38422034c1054a2f945e22fa72cc9010c1a22fa72bc8610c1a21c272ac90f0c1a231a729c8ad08ce233a728c90f16fb222c00d860f10b12dd636b8b7492472df44528923116d38a645f8e291201393e50a885898b734c462d88409c9b028c6bd4e038cfa380a70bce17181211ac4524e4b893233d2116cafd1af608b2724c3eb06a5260e4c18bb280c7018c0124e47911221fc26788789c8b04ac09184b697bf2f7c4634e43921a180c48749cf804a009c4e74e4190b2092c4504e3d84be082a71dc503089935c66b888d31186117c40d4d719ae222dc235880c98b70ab443a4a6194c2316c485416b8d5205aa5f3c60917ce189a71cc05f004938c630288bc9c53133c4744e27847209444024e1f82f6082a70ccd471099362e47d860512192bee57d8d8a9c2f203c233880a991f23b440d847111851f5e06e87d7191e036270acb050cc5360e6c1884c9c2709d41064e118b4e23f2701c68b113d37a633f8681112927e634b89f89bbb23c434788a09bb723c44638859114235cc40f4dcb9b9622126ebc8c5080e2352644cc89121d372e50a88529b93084410582610119368e08c811b0421367602482e69b33097c1074d7f9c02188a6b8c47708ba203a6b6c8ed0d1e22726b3c6991b3135166a28d5b8cfa1a1444e4d45913e1a2c4854d4384c2083a699c29d111d34c6151829d108534be44089d9112d344e700820c9a032ac46804997932e23dc305890a9a03271c32f890699a30b041084ccf847e189a664c6090c0a213a65fc869048a20525c3cb87121a30743134ab59c022ad265dc4cf118132de65b88c50c2a215a65bc60f0c1a211a65ac46708ba228a643cc87118d2dde5bb890e879b0f34191834e992f38041084c898d0a2282643c8b508b6235a62dc6070c06231261eccff0455308e00d8c179bb6305a5f7c48117dd3076439823910b1306612e87d4982f23e4309885697df113c5eec44d1af602b41b6802897930e245e2c32106ad2ef63428842977709dc1064bb78b523222491c46d1195246648c886f0466227248cc91912452ea6447823f10c12e7e6e5847311492e6e478868912192e56308860711ed2e1e008890c96ef19f448640ef80c203ba5bac89f0d1e23ba5b0c915121d2d763f9866096a7193c4844b318022231455688ee962723146e588d4872322bc23988c0830b0e441e981849617010402182d080770e24190803a95d3225c156884e83bb05d40ee4ad395a6180c3078854888b11141ab4ad39216182442b4ab98c0a15aa558c7f3120d29ee6fc862694c3180c30688c294af340c45046cd8d9a23e430888c481df042c0774a03921a280c4874a3d8c9e240a517c45d119d28ae4ac8607197d024606c80db02220242504ce01140b09741054a038cfe23c24fec01111fd1b7636e88bc93c7193c4e6c653121126a631289978c06181447c496d84e6313a30cc61919a1250e5ac862c926f23fc4ac88be926709e46f5492d84f2082a495c8f1118e116446b49158d0623c23c2c78511ad1fc62d189028f0b23c46ad88c68ed7245447b473991e227f448646f98caa242236ec4cf11cd1b66105821104ee023236bc6850d062252366c60b0c1a22f2357c6af0d9a203423288ba8d9b116422f88128d5f232c45b8471101d1ab66d7890b0d1223ba346c01110de186c469467181ba2d1c026466f802211bc34686288c4705fc13882128c43142c283806b800e01aa30fc6110d591866667890c8c2f01147008e028bf305c46c745f787b238022f7c40f0a02118c21e45cf892a01520f7c1ef0d9914f62c085890b4a) (ReplayFast.packedGroup 6 0x3e7e3b1879d0c493e762cc859b10513dc61998a2a927b24f45dc88389edb3dc47b688b09f3722c419988f69ee316347b84f99847e225a148cd7705213e5e0fe8f9592aa18a27c9cd0310f13de61258f7915b93e463d989f10c493e3e466859110592d3e5a788969f1b062c6ea4f8b96b218a26e3c5c11075246e20a8dc69233246448d88549bdb16c46f64d9b9c4e366c4014f898b463cba5a0c27d16813e1e0bc857c9f0b04dc11e8cc29eeb3dd44414f838c1208021e0c3c5078214ba7c0c365064d3dfe01b839c85f70bec17f8cf69efb06045da4f7b84c208a2551c499154505de0bb85789e5738047954f798f6627c43144f09800a3c227bbc2771b853dd642882a312013aae2cc88ac9adb3aac6b64f739bf218a27b8c59911553dbe3ce86289edb163c47b4f6b8b1a23e27b4c833048621a270cce1910fd2bae09e8aea8b2b164c2ca88289ecf0ab45f340e78c16039a716c18b1c593d9612388009e53127c794498780ce261a7b1c11508613d8603d84329dcf222444f88ef10e2207442b8ee711a93d7e24f8c64857f09e415f4723929e1c8c53e4f5d893616cc31c49738b5a25ca606c60f18193d6e4ad8b930306010c1a74f598d3618e27abc5bf0aee2ac27aac029004e161a7a9c27b0f953d46089814a8f131e242f54f4f97be3ce27a6c3eb0b013d2e47d858f11693d2646b885910e613e440f4f4786e636327a2c36f0b0129ae4638a6b11ad3d0e3dc86bf1e7d3d0614087ca9e7f0bac4504f3d86d236e2790c009000e3c8279dcbcf115d3ce646388b510b220f440f8cbd11f53cde1b285809e6b03ac2c043e787ce16024b1c27b12c5154e1f185529ccb399447a4f33841a011408883109e633cbc2bb83d10089352e0f28d4a9e5f15ec0ec85769e5b07941198c0c9e5706041084f2985062d1a793c5c111f53c96226844f014a0d9c6bd4f2387ba1792790c029004a115278fc193036d317e2478c5e9e17029c1378f0a8a2b231440e851510ae23e441d88b30bfe32f278ec03d1e371cd419c4f199e32228c238880a9e3311b423d880c9e2f0a0c51141e187420e7c1e981e09e2b09ec5114e299c5224025d2c8f11bba222c5d288c69e2709b462f4f1184da2c7a787c23304762082786c17d0af128de0538a369e172bf41154f09804a009c1154c0d981a198a783c639050212a260ac281182924b60bf892c9e0b010401f85e49e07101c2678ace99d309e46e14ab7858233a410681810106011253bc615121e0ab453b4993855a18542bc85770652057c6578993156d19a64e38668826b04d42984f01894e3b162d98ec48f6312843d84a31899e263c4e38a31195d3bfe13c85b30c753bf62918a971d993bee0bf8cfe8c8309fc3204bcb89422f2a5d5cbab11f53be62b6865e94d729ac40f4ef7903e148c4394ef585062c7a779c3d703c13bc60ef817d19f5352e30a8d4a827f128c09f854e9ddf185403984d108413386039842091bb0e0467043238646237205dc615017526d60f289b49d7f002c75f4b9f80222e7a4fac47f13e9065e2cf81969b770b146dd4caf88b232ba294c6150a5112b613b84ac896b102425a4a358c0e28d276ac5b3094e3b52388c45f0e211066309841891bb0c8446e40bb8c3602ea624c59518913b8e12e8ee2843f186c10f41ad84ee06b24dac61513693bb63e082b4962700445894e73802239ca53dc01114f52f9e0088be6973f2e7c4ac49f58b3e27d20cbc47f032d28ae0088a2a9b6f04646db4671982a19c263dc01118f533f60088cfc9673004459c4a65802229925eac01117a92b660088ad8958b00445624a638c2a298a2e5c60b0b9534763078d1c995f18346574ccf8022333a4d4c011135132f623a8cbc8e3f004438f42a186ce0a8251ac0111469362625d8d88991b079c64647a980221ea2545c01115152e9e0088ba693d300444f44bfd80222ff255dc01115752aae0088aaa95430044550491180222442743c1df1d0d17be00885ee8cdf181c33742dd88120b72775c509065537161ee8dc4985f00446174d29802234a24bec01112f92f660088bd8955b00445564a9d80222a724f6c01113d918ae008862a8c530044314495980222562313c0110c4d18960088624925300444944ec985d23b22755c68b1d5524660f889189dd309745204e178c3a385a222c3eb088918862848620880310b4200441583b6105262ec1e70c2a133c62e8a1499f709f467d4ee796861c8c27c4ee5866621da592cb25116d1f9e3f388c69dc705fc71e82fd85fa06e2770cedb02fe3b7e0c981b48fcf228442c890f111623c43f3881e9dbb05fc71e4edb82f2339a76cca150ada29aa4dac071046e26d276bc4a51dab0a0c3214ec99d9208f44014ed384f63052768c6a1094a0a043214ecf84c618ea766c1ed047a253a765c11d009d32f61268cbc9d9308cc11b88089d8f22f442387e91055043661c85fb0f3d0186030820d041e2c2c086410b83ae0112030c06102160232762c2830c7d1f9e0f387e69d87093440f4ba59142207c5d288589d83210c347884c9d7f02b46764ebd846a09344024ebb85ae30ee0c88c3a9d73137424b842e9d6f38e43ea4eb5866622d2759c6851a050b9609482e49d63057c033820e8faf021c13d849f0fad087e52a80970482087a5b7c4a516dd3abe0ab80269d5b00340584eab8d12)) (q (ReplayFast.packedGroup 6 0x1ac04a827d006a0c942c282d907de34ec4e781ad018a0cf41b0839a871302741bc80c905f216cc4fe8a3d0b62162c035809504fa00d459b8ee9026205141bac375118a244c45e8d2511850de60358378813b01ac04e8379810e10cc35583d91a25027606482f90b6627f451e85b10b1601ac04a827d006a027467b8131028a030c4898a410d5a34e41ba88b7118622e46598a9913510dd64898d390d5a14b41ba88e111a61d242808acd19650dd64ac879d0f36271c3ad8fe106ea23542e08a9286eb25643d287770f361d6c3ce898f0e3e32cc1ac88e3133e32bc5908536864b1ab448988bf121a235c5aa895915322efa04ec2f90b6616c4296858b019201ac04a827d006a012404e8129027a04ac59b806701060314021837906b20e241c58375064a0f7c27a84ed1ace27be5bb88bf121a1c7c46b44f5917e244c25c858b147a13d46c582c708420c2c4c7867b0d261e74312890c87bf04a4062812b0b1602542a68e4507be3a744f7864d0bbd3a76322894112110de609480c500ce0de471c833d07360f2c1934585922614b4356858486f304a4062812b0b6616c429689fd0b16025400789ff189a244c356837907360fbc6bb83d51c8a161669c858513521e743cd898f0eb61b6445b8cb311711b666c58fd30841161646188e111a632cc5638d8886f327fc489800f13fa025452e83791c8a1b6414c85848db305c436c4d8b8812101c4644d3991da23bc4738d25933e1ea2626c3ff07360de42a649ff82e20b1c36c49ef922614b44fe86ad0d4622fc474890d06162ab414c8fd885f30324035827d006a0be402480a5014604f47708d3913de003c69249ef85f201ac13e813d166e38e401a80c901063a741cf83250092029462680a31dbe05ec02283d51c8a04a4104830b0cf60ffc69c8ee113de14b448989030c8a19347ee890085f30324035827d006a3cdc59b8d8b1af60d9c5a8836113fe002c04f8193036e0c1417c867912053cde064806b04fa00d404380790106030c79b8e391d3a0e7c1b08d7a9e6f003c76d800713fe0d9c1aa4e9d9c720cf4700804503be3cda064c06b0b5603246bd83691b1601e4503892f016903262d5827d006a17e4035809d025204f40238b3706ca020c1d0839f07a603167008e9d008901ae0628fdb019201aa7ebc3691aff0fe41ce468d9fae35fa064cfdb0922127406284a3094e115c04a827d0c9e37d434680c904260a641638e010b0a3f5e1a487fc8b0b1ab45308fd91fae23e4485858d1351032625384911fb616ac6fa868d04fa00d42fc80c9093a128c22b817f1fbe0a641638fe3034616127f1c64f0b56025451f82db061e193433d89071faf14b44cf8fd70f661d7c7f087a911c2234c65988ec9fc3236c4738cb311993f7e062827d041916166ea8d7b013a16140234fdb84fa03147ed820c9fbb267c7d088fe9fb7240c327803504fa03147ea8491093a128c2538457012a0a64163852d13fa245c35689371fb31e743cd89c70eb63f5c46a88ef1966238a7ebc99f0cc53f561e485b11dc13f4e4cf84bb11c53cde0db8307044a064a6c5c27d006a2cdc1d0839f02860f4c223ce01088e01124ffc025016a05c40c381b480d709f401a85ab0bf201ac79b872080d73d4c13e85ab1b86362c01a8fd114820834689890f053201ac1fc836907420e74251849d09220ca44788a03118e1e1426789fe9fa3027409e8b2a9e5b09440f580691f0533662d1857694fb29f424d834b0fed29f6044803f1fa229f466c8211086213bc6d487f70ae61a9c31c4cd994fa022401f898094fb3f444508f2d103e02240208457092e1214478813719b23f4c43983c904c620f410689e304a60b3c16088e516aa243c44584bf0a621dec35f8a7c9fa73f4424b8cd913c63f4a66cc089007e010433d8e67059e13bc66c4fd3892e23c420b8a49090a115c7e888a11e5a207c044804111ca2d542078fcb159e243c25c82cf19b218d41064fd184ea2d32796cf29009a3736044827b093e373406e4f21881223925d2c283160527de22780a51e411d6610b8b031479085e141827f04f21d6432b8ba504da09fc3ac8657114209e442c887303ca231c141881f11160a6c53186ff136a235c4a289f7012a085a3acc27910b2231c30a826d10e60a0c40f807104fe228411888e50eb223c47ac890f055a13146448f2c8eb318e4177c67b10b2228440f88c7026e0b743ac86bf05dd33a62d98ce89f9f1f444814fcd8bae24227e5c525087223945aa84bf159d1ade15686850d6d3f261ac8a549f8f21f46a3884a9f8b221c64688549f8709143144fc180aa21127dfc5a50b013ef6448845d111d00ae01583869d6b231c75a88fa9f373e6c4614e9b9d361e7250ec79b128a28727ddc79d13c13ee62cc8c989f6f16946254c7395b631ca7dac82704b220227d9c4670c49320e2e38c829f63230422e88d09a6334c44204faf88ae2d9c4914ec79d8e21e2332c8c510f22184415829d0f86328c3324fad8b522a3a10bc233042d3eae46287a911793a5674a880d08de204a7d4c8811112391c3d44f21800a3c827d3c79d138e38a27d2c23f16013e8e67d815703253e8655889171f22197a791cb01110931ee2bb8f2f1e45086e11c8c7a81331b2c359809904353c2603c83c883d30b840f48f0898f7079463d4f7b81463dea0b2c18b02c9) (ReplayFast.packedGroup 6 0x253421143758c8e243a1b0c5a912050d561bd877f06aa3d2c1b0890e86ab231c23a881f08da23c41bd8c8708ae23ec381869b06aa2eb419288a086c3231c23a881f08ae0dec75a88fb0b82240c5d88ba510790d56309869b16de2eb46328873114235f441e4325855a0a6c336417782ee0112182c4971eb10bee0c0804485cf3bf443941ef82ce16442e08c46835b1c0c3a98249118e18546a58a6300e221cc2ff81e703f6222c0af865711ca0b7447884a1035a20f40b388fb0b5a3d6448784c5084a0ca42bd41ad89423c4a09ac4c10269034e4cf88e311de12ec46240cf9e3222a423a8812818b13e423286db1f0902762d4863a808f0ccc308877d131e2f3c75884228077231c5ef842280530d941a0839c804f01142ee85e08047008c13e85ab004e01e47e88a3e804f02740138045004609f401a85ab0bf2011c7eb802906ca00ea023c5ab067a3d5201dc0471ba500a65388022804f008c2d580c4804702740118491093a128c13e803500760b1c0138395071a00a4223804500f205ec74389ff1c7a064a014c27d1482033c51e82c704fa07bc03c89ff198e033c16380090752034c03c8cc700120b1c13e81af06221a4c28d83ec804f00ec163809d0046127413e8035004e077c022802900f2033c4ff8cc7035a07be5b4869305b60c2a014c27d1481009e01d80291dd2009a014c09d19f605ec022817104fa00d40db803b058e01e475780290359061603c8cc68077240401a827d030a019c7ea8023094e245c25186ad093a298401d864f117e24344748fa7155900ee01a827d030a019c7ea8023094e245c25186ad0076115c24e8491165604c469c81ef13521e943bb82e685f3231446a88e3097628b2173c99f0a621ea41be41ef9a721ab453088c311c2242c47b88d30b821d242808bf9164d06b619e800906c235fa0c2c27d00d6240c0118491093a128c25384570c9e298435689171a72061448588c5162628a436c41859a72245c3568a61030a26a43ce898f0db222fa0c2cd390d5a298446188e111ee170436c856d164d050e267890e8053068c0148192819316c47bb409d807609f40418143165501ae2d88dc280530b5c575402784fa00d47d181b6804700ec13e803501b2290c5a08067010e01e4098813d00d6008c04e8007019200a40c28a3d004d0616014809d00762d0409e803504fa036404385ab1f7e00241aa402783c216c42d98026805300ec01a827d01b201e45a0813d013a001c00480288193114c1b18e6a813b008c01d8a330192027451e80c9871200d42d5836907420fe402280c582f6077c67d409d80762d0409e827d006a02742d98f131daa0bec18289331e3d0276035803b168204c401a827d01b2021c0338a4313fa03147bb802793fa244c53086ad1a72245c013809d06e903164898a610b1616c41ba86ad1a72009c04ec9a90f3a1e6c04e898f0eb61b6445b88b9087617ba013c91314c2230c47088d30e921b642808750804701ac01d8b41026200d413e80d9010e019c52184ff00462d441f583e50b1616c42d585b3147a0e6c29686ad0652009c28b89fd122634e449b809d8f3a1e944c787770db214c44cf88c4804f1ab448688bf11d211bc7908a2a804700ec5a0813d006a09f406c8079148614740038e7f006a00ec5a0813d000e290c28e800900d600d413e803b01b201e40438a430f261da4013877912e2354c267809d0b6216cc0118767014311bc3d4409d9dc20d52035c03504fa00ec06c8079010e0e244ff8cc7168204f40358361001101ae01a827d0076036403c8087071227fc6638a4300d601140bd8e8703be282467d85ab032501ae19e839b1aee0c9a01dc06b013a17dc05080a7014a0e2401d89ff004a0d8c6d9806b019202742fb8389007602844ff802506c6029405380351af60f94192403b813a029405085f705f216cc2d8806b04fa00d406281ad007607bc3568b7706f214240c28d66835b0274052806b014e06b432a82e6835b35ec1b383ca807701ac17c85b3019202742d885f7014a028451e858b04fa00d40f78379030a00ec52e8d7b035a14b445f890d07da141c4748aad0f3a34044cf89068797145c22641ef80d60e2404e80a70bee032417c8a3d0b6200d4007836303de0c96192839a871309f40418143166d07be0c2832707960f841dc40c5813a0294050806b04fa00d40f7837906c60e6c06283f91af50316035827d018a2cdc0a18446818b09f404180c301890de601281711af60d9c1cd83f91c02082a0f7c09d014e0284064827d006a07bc06181431b9e003c192c33d03263a1c02241ef813a17dc17c85b114ba00ec0c283290b6603244fe852d014a28f42c5806b04fa00d459b80670106031419e8e3902a235ec0d68b77117e243419286a311d20c2c2378aad057228ac7d48ceb0f3617ec204840b0f66238c3e681ef09a50c962838c4c835b145c1f6409d81920be42d98a3d0b1601ac13e8035013a028c04f83790712019c04180c307be0c9427a84ed065206b45bb88bf121a235c22e8d8b145513d61fe8d7a89db00d413e806b05f2027404f83790712020c06183df064a16cc2c580c9012a0e6c1ac89ef035b359c16c850d03590f7e16389ff1b9238e40bd81af008a0c1c19e896106c22cfa192c3890186020c033809d06f2027c06482f90b6627f451e85b10b16))) (q (q (ReplayFast.packedGroup 6 0x178c03c80e71bd6331a0d4c0d316ee06a4488840911b61b6c45341a99f56230a0d1cb7715fd039e0d481710046017c2968c5304e216fc1b8836f134e19340af865301ce16a45bb85d881cf057c2c18005034604f4188867b0bb23b4407345d98816175c2ec491192821da47b6891114561e744c78c9d12ad06a613881a904152bfe20585d71281255e57f88da9283242c4628447145506be0d78b34835306a42c0476991ee2f0c3cf88b08bc709c410645d992163a6445988f9118a3dac4888957179d175e48688e5118e22d475a87688a5b010401f82c50106188c2f3405f80be0e3c2eb85d90c2d0f467b68910835306a42c4438f8c8a2422046c1af0621017e163817104e216fc335808d1482082c03e805f12820b24322864b071e0f442968b35061114b608f8d9d1ba50f4659a8310811b0b1c138820d02e2023432383d10b4a178a1e8c2c704e2191c1068dc307a10e3e1c7817f0a5a057c2c585ab120a23ec0378bff0f3a1df475a856897ff18ac385c81f048a21ca1e8c5e301190e3e2d4838e82e30e340b886451f990e3e34e89b682e30e341ed83dd1cf61ff413885bf0e160a641e8818902e2177c6d2842f08ae193460985ab036a0e3c2c343d18e160a641c683db0ffa0f741e88cc71f022ffc21780870412115c01c82fd0b7e177c3268c1285fb09c42d482fd136d311e4b0804a98272ddc4cb890d1eda39dc4d4470b871a0f6c3fe83dd07a209c4106820b189e02040b88cc71f020c9c385842f06b20dbc075858b0b5206bc22b85df095619343298b77000a050418382d7121a26a43cd875b116a207c472887311ae103c52a470b84e2082c0b8820d01020e341ed87fd07ba0f442df8f81064e10bc07585df0c9a1c2c24b8c118ca6039e5aa88b511f623c4487851b01ce235a385c38d07b61ff41388c4f07a20834040820b02e20c9c07585df0c9a2ddc4cb8a07121a207c439870b11ad0e361388b4d1c020e32603c79d138e197c4874bff84e20834689841507b610d2580cb011826340a5fdc4c5118d2fe60a284a316812aa6463883d103e216479c824d1d251cfe038847502ce08d40f28aa913161cfa5efc8c717a713144724bc3918613144704b4f9562372c7e384bf1c310f0e1e185ea925f193440c45e98d2e0812084c58b140e193c5288c0b125e28fc08482e1015208a44ed823104d209bc5a78bf90cf2194466084ff0c8a18e45ba8c1709362f445e18bd317be102c0698ec70bd235cc4244bf98c9e19ec34a8691182e2f445e18bd31f1e17a65ef84bf08ca17a25efc8150b2220025e9c8e70b2220c25e1c8db0b2220ba2f4c50117861edc3bb85e90a5d2f4647c859110752f0e49f8ae90cc504267b6893d0316059408480048a33145c28c8004977f163445e4b3f84c22e3a595c42f08620d1c04480449643191c44d4b1d8112310a589c157031d1bc637888a095d737443554acd85c23e34002414d806a2e5c0538a9f0242053254cc59314eb11e43124a6388c614c252ec50903e21a542458f470c7218f46e085a9050a0bdc33c40fd8b3a03f2521c6a10c8528ce2d687bb069625cc66f83a30a822ffa516c6950c7128a623589ec93ff20dc136886c93fb122c7ac49ef85c200124f5c3db085d275e131820c939f206446f886d08ca103c56741e196a207824cac1ed129d25c67038310927f1a0c30585c1164d24de6838bd117651f3609b847b0a6d0ade7c1893f0206071c15b43c1878210723c9c98f17a5078e0ea81e28ef712ec20489948ef31a2450c4769898a2b62004c77b0d7e37ba003c501159d00160038009000a331a3b3c49509d22fd23a8c43307b22be20a1c143118d1d2622585808c3f121413d8dcd010e187c06c80dd0d3a31aa391c27b157a2e3c08f8f508e3f1b6447246db9172236447180d302191b6632688de8d7336f44eb44f787b208446d1842d09ed1a4e43988d7118e207c450888b08be3bf2320c26d168d12d635084a10c8101664e586268003000402c83a7096919b628085138a2621ca30fc49f1b9a278c1898cf507b213ea2fcc9c506e22ebc2d086b902ae06947ad451d90e6222c0f6851c8bc3222c2cbc65711c916162078fca8a3b23c44508873121e235c40f888b0ff21c8a28dcb45121d13e6734887089eb38c445044ed97be193c20544d39166207441d8871118a235447c8447005a29542cb8c070705134642e8cef10e1102e2058d8b116d130664e8423088f22cc19988f888770ccc30f440b9b162c72201c89f098a223a1efc50b13d502ae0558bfb089d0e561c48403009236aa14dc1e505360e521e5c2c1068e0c4a1d0c37d090a18fc13f86a713750df61be869116d10e565e18a74871b387c0224389890a0e221bec4851eba26ec31e8f5f0b5e16a413c826d003a0df41c4cc1112b90df6242837d009204ac2018dfe86fb36ac0588431001a13c41a8401d8866007402f800d12ba39242284379812e186c2328cb286ab1a2c494422d893e3d82036c8fb0c2607c41bd89f10ea61dfc3f288c71d6a0d54486859308e618ac60e8251103e08b421181f900e601b455c8bcf18d2170c693422d918e184c3a9877f0fca17ec5ef840912ca23940b1816903f2329c5d1841f11e213441168a6e86ab0d541bd8eb5118e23ec30987530efe1f947a58b69121e0cc42e085650ad217ec2ac855702d2) (ReplayFast.packedGroup 6 0x146c5938abf18ed01fe49b88b51116079c2ad84170c7219ec03f883d02ee16fc5d58c530baa243c3fb860f0546351c2ce83290f661c0c3a081ff086236a447886a707ee1f8c40f847b176507fe03380851d8607fa0bbc3750af2057c03f883d0c7219ec44584170b0a207c3f188a1048e18bc25c8431010a01ec0bb458591160a8c307865b0af2057c03f883d0c7219ec49b88b503ce09340fe862f0e0a1aec0be84e58ca6146a0bec6a11a12228203fc6390cf6222c20b864110e613942bb8579069a0d140af817d02e60114663807f086212e4279890f0c5e1c844a044e58c8221cc31c867b126e22d444581e70ab616fc5d58c530baa243c30782a31a8e1ecc3db87b90e061ddc35f858509ca10c4033808503fe250611b881e926f126c6d345858e1e1c0c48784171e5216145a38b1f092e2924242867b11e2146c5aa8aa48b0b207c44582a30c1e079c0f8823104da09fc0ff88731142019c6c08f4915f236a4478407791ca1a1c232858480af02fc060805700ed24ce1768958924f002c605491b8f6627c43134911855a343a453c49f04f6021c06c47e3918e127c3e64721918e127c39087cd850230aa390c49f0c7213ac32d86a682ef10bc5f8834d18a605dc3904693850226622f5c59d0bd616fc49b44e389762392062c7cd118e3f3c34988590f9a231c6fe88730b66126c31c869d11420df458c88d70fc623c4141881f114e138c03380c4914f23c446b8097046607944728a9b06f11f362d9869310b21f8c47884170f9a09b4141827f042e21cc40f88a1091e01c406288d68f9b192420b8c5f09da16cc3f18b550f9a32b4450469384f21a4c04e89028d2709e43498fcf118d1a4e34d827918be1a4c3248b548d2709e462f88d7080e105c34e869312051f3617487cd12051f8e34d84a10c711f3620b809d0f9619ec34d88f10d26376c25d8c008d271f2c62f864b0d260b9650082e500951da631a82168a1f143428780048e9317ec20488d911c6229c61c88da8e331dcc3b88753138e13046af8c9e8d8f0c5c36345e78d1e179a384c803109a3b0442185e710891b6e47888a11bba179e1fb87cc8bc7125c1f4843117e2176603f8cc68adb15b464e43b384c633b40948c3a859f124c31b84851ab2168451e86311d7e353c75d8ced198e06042b98449064e052465c82d9059d05260898148859f0b4c4b083b30752388432c82cf1e65175e016857184a6067a2b7c0111f3d0bce1798718839f0d2c6f641bb8a162f020c4c37101e5056e02181bb05820a5a079c4510e921132055ce1711a6206c23488b0812703cc40d807908ae015456488b107ae30241f48043030202ac04984330af615f44938081039d024e079881b08ae01e402a88b1181202ac56483d701260624212409380f20d14079881b08ae01544588c0901562b241eb83e90302010c2d289e3012502ae22b807900aa2b241eb83e90302010c329865518a62ed47db80ab0af103ce03c84570bae168c2d28ac91c2e0f5c1f480430302056c3298655176a02ae1a2856f01022ad4055820f051203cc696456f998e06f42ec43e99b5238920adc3e900f2175c2d18e171592169402181810afa278c1a2809382b61c2464b8cd1041e084432c8289039a26bc111815d0125056e02180791592115c040842d198e17640ad858906e6022c296c0050a16113c08e854c87d3115c03c85d70b46385c2b785710a5a10bc49380811b8a0f740e7c1cf0bb2331c0758327089a0fa41dc45d982ba06342bf845119a611322ebc07908ae01545648e1707ae109462981898a5a02040c4452d8862246c6e244258af215dc0c0834d00890f5e04484eb0861062622b807900aa2b241eb8cc702f23b6c2bd834d0b02160c1b9818d0312001404582890a16325c0a0842d0a990f5e0078f3485fb142c002407985ea35c403c845708a21134095828e85eb3a54647428f8a0e00120ecc5a51b8501e66b8836b00df01bc40d88c308ea22c202fc0790ca609c42d4863f08ae26dc33d86a10d2e017c0b881d90ba6010c49985bf14da019c46386cd01a6239420484210ea61ecc07341d980f2017c138820b187e07642f340e7921e395432f407980f2017c0b885bf058a314c32986cd0b5226dc17a804b053209c431f84570cf61a8434b80d301ce10e4247803905fa057c47d88b514921c7c1998409083a1d544a8858f179d039e5aa890f081619843d9875f16522c6421e88d680f3017c2df80230a5a314c03c85a9136e3c5c7688697182101e603c8e0107ae10540b8805f0a5a314c2df865301cd06a662287d281cf0ae421282990046039c0d4828f0bb110963268b76851f1b3421283d10f3a1df44e3871b0cc222cc47c888914a617f414744259216238420487688353019c01184570352175c458845b08da234c47681450a9a142448641a988ae230c72e8cb5028a153470488b70256141c3f140e78532008c07385e3035210944618e5d196a05142a688b70a12231a212c0230bc606a436685d7121623847cd8bc30cc210242b684248baf178c0118e5d196a11cc0a2854d1166229c45284090a12175a0d4c6cd0db6176420488e10352238a2ecc6cd0bb11b6e7b686cd122225040d488c28bc719ec59d86ac81cf3db422b864d01cd176646188c503531ebc1e841a3993a131454440e7834612340d4407984e2)) (q (ReplayFast.packedGroup 6 0x2d7e47088c3121615b62b68c9e968f2cfc0538d5305c2049457e8161089e114c71a8493168e06447848cc6968f379476d445386ce12442294b3b80223462261c40909860cbc562444b800e239443988c7114213140f28233089502ee42b88c511aa21c405d881c964b238c477850111a929ae32a87d6926f16bc49b440580ce327203fc65311ca17442df85ad080a126c32a807e880b359440f890f0c1e231c26284051912228432f82ad035a1eca202c5ad1aca183c1348205080a19ec77c8a6a819f3c6406788ba8d6f091c35b46718f72019c35f8c930ce12c5e6a087b285f3119417c485d8c9a240a2f1c4eb0bc51fe63fc8809104e090442e46358a9a18d42a8417d82fa207a0a1c14311e129a62678a689587222c463881f107a21641268071191928963278a25155f2f1c7a086a6944b193c486499191d225f440b48a79db61f8c10647d780fe21623c2c59b10551cde0038784880f1174203899113c11c8e0a284a30a991bae2ff85f308de10822aac50f0cf115162318011180a2c3c531831502721cdc375450d82e23eda048c0a704de013475f87230121042e2a785550a1a022a05ac08704f601346e680b5045a1f5c1a68c4f0216083a116c545155d02d6453827b093e2b0408e822d062602d2507c0871a851e0605383888623388418843cb8796313a390c78117610b5616a830a8c3f25dc77a85a117c2127c512872116fe160a2a2c27b092633d430f8545158107f650781fc8feb0dc44e2444b95862b72075c26f09262e5c498844b0fea03aa225c49312620dcc5cb812d1e1503ae075844b162d2bfe0968dd295ab021c6304acf91f6182c4874ac78c9e243a336c8670cda218a54dc49f174929fe45088f114fe22d254bc26d160517c62f888688b0b234440c85851d41148e29a8ac70a4529b648788b511f62986236879e948b031c6e041ef848e1e5415681ef0f651c7647888c711ca207c38e8872936f001402481410a163702027c04f023e370208ac11510123d944014115822a09341248826822b210c1298820809f370408a804e8f8f034c42588470e12215c6988abf193d1ec640e88ef14d223123bdc89f103a23bc2f388b286fb0df4475471d83ca1dea1bec37d1181138e27188c6834b06944db437d9032237c16e885285df0dc42c041a5938a2b8c1b5837d0b5e0dc44ad817f1e2e27f40c581a5013a32b43488649114221cc76488e505de23c235ec815100220243e388028d1f235c20788e48be320fc4118861100a32f442f42e79116207c17388a080cb019466340a99116079c42c402581520092298cf21118d04566e08041022a36421d4c0af014e02b4112818d17b600146638581064633941938147075238040228113060d0a5e347883c839307242f881c9104209444008b5916ae08c46da86bd171e20c4417882d0a02118c00888210c121af414b85311076191400d864b104914c63d98773097e14c43318a1502620a6404f8824852f118c008875f16da32ca0e4c82104a22d645ab82310e3a1a6441e409f860e051c01f81c9052e195c5238e05013e03c238ec801028a1af418786cd95aa0c2a35ec2d9107907e60fc84228d1f191433e883a8be31a2441845ed828a128c2aa43a58d7a179a17cc5010d1d001e0ff8607000e29145304007800e1b3432382f8872f00dc0f042f9800e07fc30888f483d32d7c07ec64f10b1001e0ff8615000e32dc004c64710a5001e0ff860d134e03f40038f531201001e07e8007134e07fc3068baf1201001e4d381ff0c1a20740f4883b01fa16b446a845f1536227c1cb88ef16ea04dc0038ecf0d4e193c00482f8800f2dd40ff860d11de227c40e88d508be17c472b890f0c9e238c0698006872f269c07e85ad094228b472a41e981fa16b44d3827902fe3c045a387b1080a356454b81ff0c1a235447784571e02207477f867b04f217c42f6889f0d4e04dc32782f911c6034c3b987710a021d7c3978acf087a32cc2588e5706b202541d28e3d13b6333433a81e903720e5c1f640fd8e3a2bfc07e85eb82fe1ff44ad845b8642160220dcfad007212a435081d481fb269c53680fd0cf62bfc0ff89a70c1a22cc2f588d508b617c42f688e308361c1447780d30a0231dc3b9875f087a0d644e2441b83fe18344d380fd11662bfc2f588d50e3a207420d8a1109521a5472a441b83fe183441d802d0b3a116c2f885ed1cae271404b824106b2110c3b087650e861b4c20d838281fb07fc30689a710762bfc45985eb11aa1c742f88ecf0c76289472b89c5046220741ac8a55005a03f43b04aff83fe183455ac9a7120117ae4d38e59153607fc4d3860d0e3a3c5401c81d5107617ac536c64f1ca9075613c817f1f6e06e40ea8a6c8bd707fc30689a71536227c459871d1e2a207423a8ab515fe23bc5ba80d307ee179c3b987750dee1d0456d85ea95ff122c5164ab5934e3952552c63f0c76122c3534a9b934e1c7413a8a979962395238ec9a703fe18342d089008107020c38e4a8984a600b407e4a6d82fe319a0f0c1e10899294e32388d08d1f1a3c56749b78c8a240a4d3c64516d1106e20d80bc92c309d46f84957964a110a4a0c64d11811f8e03e8cc68e432e4c31d8285178e27147ad836f17891c1613d84a5137107fe0ff88c08c831a844db4585952e0de20ffc64d118d05de48788f111ca) (ReplayFast.packedGroup 6 0x18f2094c1290c9a02ec51685a9106d04a610a8a8f098204a432688d10d2a330405d863d135a14247a38a4514b904a642489ad0a1204a47a380048983065410a84c11e1e201411a8c811085130632688530c8a10e43288bff0c9a0bcc48387df0dfe07bc4a2889b19023a821abc1ef11350bce32688f48177191405d411f8e22253a05dc64d092e230434a8db1151e0d5c28782db000a02ec13a82d9023e193455885f109423eb4528848b092e13b400384a508ae1304033820d041e0a641798e0102be2c4c1fd85890aa20d6425c84d30cce1ecc400877f0ebe3cec4558a5510d113063268907023e125c003848b09da115c6d8864d09421a5405d8fad0c9e237c26087530f661d544a8874f0eb62a3c1ab827505b22ac42f88a51098a200433382990416057c5898f3b0b1222ac7e4886886af36c405d84a10d2a3eb408f864d0ca2122c24b84ed094a115c327835704c606f43ea80671136237c5588a5117fe001c31b88c511462034415802d188a1bd42b8463789821d4c3d98907105e2ffa1abc69508ae122c24b84a509422a3c3288db10c9a02ec7d6811f0e260d6431b83568e271fe444d8ab117fe134c14e8685188a2b4231bc6371b621a5405d8fad094a125c5db85891626082c10781171d110d5e171858106ae003c645411f9b6202ec3268651151e128424586951a221684322826304ea16041718dd315fe022c5e2811f18f618d205dcdb10c9a2a3c25084a5092e122c34a80bb05b235ac08a8e651a22088457145f18c9a30fa05dc0bb1b621934245849709da128425286950e26027440085f11cca090411b88208e2719446d8864d0916125c40088d108ae08c431b87129003193425288188e2721b457d84ed0c36025c4a787130da21ca65948442817736c43268651151e122c24b84a1094a1a5468885a10c8a3124171808b017620043944c498b42274c5c0408b94b2022a622c9c7000e3acc44d482f898a1a144ec48059d7a200c120883e9003196c5ff84570c9e08c431b8c45100a20044e98c5b1182214c4da881890032084417882b18fa2002622c64f032a310a5c0cb810b05310e46f88c11032214c41b824d18f90c2e0a0830b061e0b0c0a34a8f8d2a1552402c871100a2194430882318fa2a3c41f4c3f89162342394c65117fe1294245880f092e22dc32788c90942229422b86951a2208c463e88491f5a09d4131882d1122218c54487290f852b5613b8ad49877142c64d4c3984c2313a06cc07b01b1048609080048edb132c3b64aa39b522a8a550c409154130ae008840f08ce332a1b6c4c515890d0e1c68265136234ec05780ad000a0db41a189e6824709ac69e4063868e10ca006c2d70009002e00681230015003603181230019304e24083730899304631289c91a39302e233887a9813126421b47cb84de1f2a521c9110ee111b61348a4283c3123c5e6836b0d42078401b827f16050436236810c9583179c54487749383125c4e049698af210940c081790bc50bfe6a0877285f3103c17c414b84c61f4454d849f16e2021c5078c51009a03640eb8dcd1582028c02282ff02961a6c58541bd84c606344b4415d9d7236a432c8175037a05724b4c22712d202ce09480b29803125c6368cdd07ae310c1e98a2097ff222c326888496cf126c5b3418382ae060a5f8c8890c8e22125f0c36b1c750246249809097b716b450643e387460e7c1f18ef314191a4e253869285530aa44444419893e18fa0b1c1630832303a5e1c14504ce0c3a5e0c45d10f52ed60c5822e9757102456c473d9aa61cf419542a98f82102420b8007097610843318103083a197c1e381c714de1b9464284b281cb1024259800101c905a62e282a902d2257c3964ba584962e3e1aa89c90f290536135849102992dfe01a826b0bff16ac71644198bf617fc20c4b5f8b1a21a2586cc5308492bf62418da695cb2434326890495331a642f64a9582e2312a244c36b091203ca549c1810692185a518c02501d303a40324a2181160f8c283844c8133186c04c49f58c063e82048c0eb01211f1e5ba87c689a7375c26949118c1a28c2167cc6f059d1a1e0038e2883fb183c0fe452388ca148a1e8c6871e050a6e30e83d080b3180c02c403b800e00ea119c233053522c63018f7891271a047b34779800e2a4a303c6031891130e23984c2880f181c203475984922442308c64f0eb10ea63088a9486ef11e43bc41618c1a320a092cfaf122503c63028a988103020466340e981d2331a056c0ad198d01ee03d8cc6801b0034078400b801603c2058c00b016102ce00580b280fb058403e8125044b0ddc11441cd9076065c45941cb84a60662092c2e115f901f65a38d59009201f41b38ae51bc62c340bf819080fb2d1c6ac864f00fa02540568cff044a331c0af817f0c9a0db40c8844d0c8a194433c8f4508ae271433d858b07520494033820d0532072c47088c31072227440d88b11216327c5108d06839739cc3ce87a3138e1aec0e681cb110f20ec44f8d071165072e00381ca839b20344088c9f1039049600381251ce61e743d189c70d7607340e5ce15039639f40cc82d1905e131441541cd903a20ec4fa88b28397100c4494125913a221c485829d16bd01f65a380491ab208a40928a0b08aa38d416f81cb19da05fc1058d59198e0f2403e864505a237ec0e685bd11f9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16042248c0305de1114249848b0b0626fc69b89090c8a194403080650fc6053c339812f0ff510ee5ba898f0ea61dc43d9865f0ef509ee038843a833f0e1437d819e8137074c484889b0c9e013c04d828304f6124c41b88530982241c56b86b689831a4431c409b9212013c5ca88eb1136206404d88530ca213045a18bfe81372064484804f172a23ac44d8279106e026c260c8191212013c475864f11be226c47e87250e56271c3bb838f120e2b5c49f85e711ea2ebc457441184ea32c20e9c9090c8a074a1facb5307af214c41b88df10da08d40f2858483a72d4c47e85a1156216a470881d3120e23d4457883707ae0f7c40c8909009e2d9456b88eb11821d2453043df87ae23d41ef8853049a1fa41f1cbff0ca224221efc8af12120f5c30588df009e27e456b88eb0cbe1ecc3db87530eee0ea463b88c1090a23421ebc683072a23aa1e8c49718d9074e0e98395809e24220e9c8fd0b422ac4708858b16ea241c47a88af11be23ac0e9893e871324545f58b76859f16842bb426391ca124c40f8457090a123c249848b07120e5445a83b50652001c1fb88c71d6a14c419780fb09fe098c3b987b30a6e1b6c331865f026209a414c85bf0afa15dc318831084c720f42ce802d090a231c1fb849308ae1d4c37b874105ba32741c2885900ce0d641318d5913ae083c0af84551a1202b44508327059e0b1479840fb800e2e843b889c70e5e198c32f81c7003212cc25880fb0d8d0ed600388c7081210743aa8743103e0fd441e43a58db622d21cac48b11e10e2632d84850916050a1adc2e90c3a1864302858d0c490bfe16c8267028a1b345e142fd858e0c4410542f38b3e096431542cd86f611cc14d42bf84e61fba158c20f0302260410642858c06078e590889e83a70fdc3c441b38cb6322402786d681730d6c18d841101720e0a0d0c34b0b5a126c1f141938c0637a44e58624831313bc16684ef03020844277818109e61774216857c82bb18247ca81fa81fb17143964051897e0ac200ec859107e20844218f0f1006014442a80fd02ba002442b8ad30d0200740c488490f4e1afc3ce89c7002219444208d8318b62a0c64f8095135e211a0c4c01119410576028885510861a2c41f880300a2215438a87a710863c3c4108d29153a213c423859b12862b8422b8fc081fb03f44254051850a20fc4218f0f104221440ae884910b2200c4218051108a00b4327804f109621342ce8189090a211c25d82ff0e110626027884d0c9e212c4dc863d109e1a4442b85c1097e0e920aec83f1086200c028884510b2193c027884b109a3b042078501026e0fdc29140518b4e1f4431f863b108e115c24784a1109221340f4885907a21a4442b401d9006210c54e88471a52213c41f8ccf1ee6167c74885cf1089002e045848b00160074028853b09ce13ac4ae8dff17d224e421940518016022c66e8c5500a20c841a880411aa238e41c483df0ff5045648788a101e703cc47d401d80a2122c31e89bb022a00741368c3b1c7e16da08ac48b14cd007624589bb011600744d083950082010c1b982fd02290076245863d1376002c045801d0b520dcc4db82848017022c245804f001626ec31e8c0113be09e42738da909d216dc0c489a106e215fc2198081040e396c0ae418989163634228850b02b736ac75683510865002e00580518c423632005c04f1206122c028818906e6002c66e835107a614b2005c48b03122634508869b07ae31b4045804f09ba14ec2738da912ba0d440058433010236b458a815b018e2ffa028c48b011600e431982f3034210cc2178da900a230ec0c985b7182600120c9ce1f03a6061c5f740519d72139c1da848b07ae25740058da90d36013c319867b18da00e46d68049162a13042db881f06a60afc0bd800f17fe064c0d984d303c601442de44d390e62ac448788a1159e08f435c44c19b521a6c02783710afe02040ad815c85e7022c4d084e707a6188424583d718da25747658c628117022c02782f306af1c1448142f3809e1be4027890317fe122c0458a1f0d363c54179804f0b5203ac063c90f114223ec439883d05d6328c3e1408b8116013c5b4408b809e031c179836101150bce3508bac8117022c02782e3921e228447d885901e707bc41e40c7809e122c04589c313fa18fc37c82311912305c5ff890f18b63d0c7938e968117122c179863905c603cc1b9808b018e14ec4fb40c7891618fc079837305fa122c22780c70c690bce2d082e3809e240a05dc509089a154c6e0404f8c9a1a5405d804f12ee23f208ac0451b52152c1e9842e809f02ec34a8651022a31b44b189df05c60bcc284804e85e7045434a80bb13be0eec08a80bb18da193444d864d11a204544b182f309821a543288bff0176277c1718c6d009e13fc32683568983193c32288d5081e238a179c69501761944179863d046219345ff860b0fe61a1435c4357925e3bf423488ae85c71a5432880bb022a31b4516863d0b4e0bcc118878717fe226417182eb8c16170475942e3853a1ee435f868505d5013e33c82e3009d0456326811511f904a620788de822b02ec34a864d0ca22ffc09485f303ce2bec4bc8b6f152e1914421811515621542094c64d05e602ec34a81290982134c4bc864510a60d5c48345518ca2215c5de8c5b1949134e09483ba8983193405d869513fe) (ReplayFast.packedGroup 6 0x231c554898b179d011e41e808b036600ec637885902ce122c2e0860b00fe22d42ce804d165a0a0457a88c7184221cc5e780670f0500ee04581b30b82156c03f88b5107a16740268047094a2cb41408eb5190e30840338c6d00761c8442c40479212195446b807f103e022c0d9883d0cb6156c5ff804710b23d3c0548167049a0e244b3887316321b0437f40479206022c0d9827511ae01fc45a881f08d220f4016867b0b3a1704305855b12120f440e988c709da031c0de80470faa194c37a806711ca3274262875303361ecc0af866705322a02063c8d70b3a21cc58c81ed0482025c08f408b80fe22d42e0860b12121be406388c70116235c6c9814b898a045632988e4811701fc045807f17fe22d441e859d103e2b0c0168c6f11423acc1298b16818f125c37c8bff00fe22d441e859d0b82182c32d855b043e228408a80c71d66216450887b30b6e1bdc0a585d7103d087e24b86f917fe20f46368af5165a216475e87e883c3231c32b8bd31b2501fe48184a103c201fc4bb41e18942169c7ac821f03c211b408a41e1843e12842d38f59121e21cc37c811517fe270476881e10546231c40f89b511ad087e25085a71eb2242442c86411422031c110407f8d42228433d89090942169c7ac890f137208c403f8859142228cc003821f0b7e1ae4110c65517fd087e463800710e63b4c40f8cd9065227141ac836b11ae2c64276809708be110c3ae8765131e1c5420e8ecd098a178203fc6a11142242425085a71eb2243c10f8d6500fe207c66c8bdb0af20ca4463815f0eb21c1c4cd8c030a52235a10fc4a10b4e3d6448786a111420ab430789b9046219ec43986f903ca2ffc35c8acb13f507be30e8a25147906864b981a1182a1a9a0e9c3d118da128475a41a192e61eec353827f006e0682092c21f0f21033e19482ce80c311d413d404f872a018402788d080c32424067806111fa074c092886d11fa067c06781ef05063354475889b0c9e206456b829083df074c47e8061019e049432788eb033e1f444cf81ef1e0221b41108501052220420f7c8fd019e335444d4125959a09b458d410984d214bc1f78db91e7a0d640068b6d087d033e5a9819f019e018402788fd03a6242444d86510d2e10445ff8b67024a2f1c62140cf906e23ac47e806105be3d4c084819f0cb6074c06781ef0b7e2ac44368853132623020f7c10905be033c47e80611ea6067c0f7819f1212193c3bc87b30ea6267c00386850cb6018447e81d311ea367c0a78329161e194433241ef83de3d4c42940cf833e018447e80cf1ea623d40f7885285bf0424484864f033e2b5c475886d10320a4632782f911bd088634289ce82130ba40cf865b00c223f40e981090c9e1a9c5b386391d9e195c25387e68213067c34282e90cb6018402788fd03a604243478b55168a1a9c5b386391d9e129c6ed4109833e1a14174865b00c223f40e987cb006e0b9c16f82e1000a378c1b48dd502122ac411087d10c76001c65d82910cea1ed463983ec85cf23f403081d30f96067c34282e90cb619442c08583147e2ffc1b2818d004a0a744ed82e7019e2d3c3d987b90e061afc47587a10d790b9e0cf8bff009e1abc621426f959a012a0cfc38f120d04a640f846505cd033e24d805480c3013c46889090c8a241c47588af11fa0184484864f019e074c094889b11be067c30d886c833f118428084bf18ae1dcc3af8b29087904a602789090c9e04a446840cf921219140e9804f00c2033c27689090c9e2dd447580d3124622bc46088df120e23443cf8c77148623d2067c8af11d601840e981d5033e033c40c419f80c2226a067c1d311fa075401c80cf106e11ec1fb88fd03a600b4129819e843f094c016859d026e11ec1fb86e112ea1ddc0608bb30bce019c3d5419f8b3a16041ac819e83ab09bc20c412f91ae1a3c5aa8522819f30dc1368e2b0595018602781d300c2242434b8f071961018647e806119aa2422030c1d311fa026c0278061138a0d64067823104d209d4097864f03aa232c4338813115220c446c840f043d075613482750c9e026c1eb414f8af6055c5c9412f916a23c440f883d11ae21cc58c885907ee11ec2ce802d012e29e43a28384819f074c097409b85021062030c819106e013c0e98061121210442f483f51099018647a81d3013625fc2f4806111e1026e0f888eb009e0fd2030cab100c212bc1ef890680c3018456388e280c3093466d83e2809f074c030814f009e23f403081d50502074c0f0809b04fe09d45a980cf12121914328851518862ffa027c8fd00c2075414081d304d2078413f82750136013c4e088fb116a207c463887310b21cfc41e41d583a604bc030409b83a6018404d814f93761a5c484409b83a623f40308583013604be6588908813709d42fc406191fa074c04d89bf00c22ebc4dc8a23091604bc5a98645034a239445088c7116a23c440f883d09762b02097c8fd013601844dc848b03a6288c5d780391a2226fc353864f01a6194409788e311de227c40e88c50ef622cc204877315821d4c41d87b103aa1f1a097c8fd03a6026c0308d111372122c3538651137e193c069867b14462ebc0038e150f6e1ddc44d88af11d6179c40c40618136074c31f88fd03a6124c2458c03013626fc003863b00c22d4c48486911562034c21d837c80c323f404d81d30c76)) (q (ReplayFast.packedGroup 6 0x216405a881f007622d441e88a116d203cc48185a1121201fc07dca7d161903ce01d8b691cce243c05a881f008e20f447d8a4f01f6170407940fb91e2231c276814314d9033e484837501f620f405a881f049a22d4016811f0b7e033c3a386fd0b3a240c2d08d050af1033e05a881f007623c445a804711ae118441e859d07ee2ecc0678902823f183c32d804711ae22d401d8b61019503ee41e80b5103e22d402388d7007623ec323890f0c2609344788b610b82336c584817681e722d4478883d1142049453f40b5921200ec079811f016a03ec0238b190c8e1954728411f807603ec08f415b9212191c478890309da231c0a186a70c3e29b208fc0470076053a079c047007603cc08f814f920613b446388d7116a23c44848b69121e050c53685a112221dc4553814b8ca62d5208fc03b01f72da45b040f380762dc407980f996d21a9a079cb710cf6075424f804711ae22d401d897b1212243c48185a111f603ae56785c10197194c0bb4091810e0ac2023c04d0076011c2498091118e03cc06580eb0f022acc55e8b970fee0fac62c8353001a003c0c8829481e719ec5d68ddc81972dac02680470122231c1168859107a21cc11a84931206032c45082811372242447d87e90441032e17489030cb601340238091118e08b442c8493007603cc35389768123240c5b4841701f6228441e804700760244439823b019603e40a1890f0b421fd478a895b10b2057c15681e503f903ee02380cb09261f3207cc67b175a399a065c03b16d2243c48a841700762da40a1890911e2194c2988a6c817b01b43d9408b8ca614c2023cb690076243c48a8047011600ec05e887303ca231c40f8071107a09040a1890f0df202fe05f8bfe811700ec5b0804710b2273429888e5011609d401d8143118e23c445a881f08f624241da8a6d0652356448187f5059e174c6298e010fc6384a05ec0470076050c487808b118e23c445a881f107a09a405e8eb5065e24245b080cb10b227346ac88e50a62098c07d89b909fe0ecc5ee8cec8197243c40f81f1049a01c432a8bff015202fe1518c0c817b011c01d814311e222d440f847b139a0ed4472408b808e00ec41e881f114222d4484864700ff23c40a18ac0808f20f445a881f005a00ec478847b090a011c03f84511bfe025427f80bd114204dc04586df0ee623c46ee8a18817b37fc27f848508a200ec47888b508f625e4134869d0cf6243c1fb80bd1372267447d8acf015a14442e0851b01f102f642e890880ff01fc481408b826e094c05f407f808e01fc1948359090a20f440f803b116a00b4478847b12121674329838311ca191c3a1890f0a361dd405e83a511f609a44dc407f86b2121441e88b5103e00b401d88f108f633743fb89031212194c4728647121e167427d80bd07ba0b3c47d40479206011c2ad8485007625dc4dc89090c8e05f413a86a6808f121403f80471bfe11440958dab0ea1011e03f883d149e23ec40f8873048222d4016803b11e211ec1ac808b008e337427884e1121e239405ec3f715e224fa023c359090a23c445a881f08f60ca41ec838315f21d1c3a180670da61dd405e8095089e13fc02389088117242432986470a3501fe045807f097224e466e408b890a37fc228812b02b501fe41e8a4f103e21cc1208485116a00b401d88f108f60d6448483f7070a1d1c3a186d30eea240c1b883510866019c05e8095089e13fc023cba10c8e2d8201dc07f116a20f4484803b11f6191c48780470d42228404584570916125c252863109da001c463881f12062a243aa80cb023e15dc194814b0839032e46b88590b0614a4194814e8117242401d88fb00fe022c00780cb033606cc42e85d30b420d3c0a78ae28367066c0658909007623ec03f89030b420b3c2bc83cd0f3216f20cdc9090076032c481817d91f6168453540cb811600ec47d811f02f230a2045c047121200ec47d808b023e05f432980ca82fb29f44b483e90c660604158857d068a0202065c8e5121200ec47d86470116243c4638531098a2de44638007023e011c01d88fb00fe22d441e85770af20ca40af8357103e05f423a80cb0de9047e02386a1114219ec484803b11f6191c487807f116a20f42df885d18a6194c3828a7d11ca207c00388c7098a2a2467c408b921200ec47d807f0116217462985d50b42178c7ad845b1725022e02386a1114220f442c8247121200ec47d8647121e022c08f819b037a06cc2cb41bd9212191c023883d0d42228442c86b7121d066e48786a111422164156860f0cf602a40cd857913c618cc47281b315ba19c460641b389721314463834500f701ec218419b82be27ea08fc03b11f60b3c481408b903e242432a808a818f231c32b807108ea15b4472408b9212191c48780470d42228442c883d048e01fc45a8bff0116231c038847517ca0452045c909007623ec5bc87d6808f00ec47d8047092e2e2a023c03b11f6011c2458b8a808f01fc45a88c7008e207c23a803b11f620f446b84ed0116228406388731632240c04b85a115121d8439440c791ae22d4463881f107a240c2d08ecf0b062a2442c814f0eaa0ca4294408b807623ec0458b790409022e03f803b11f6240c2d08b80808f00ec47d84a5171500ee48483750ab601fc45a883d0b3a170404581b3007631bc023800b107a21640b3855b116a) (ReplayFast.packedGroup 6 0xfdc19d41ef8b82239a0b6c1c50d5205b20ebc3610c71075610b864283a73d3457f41bd8546079c6f341b38cfe26120b6c56102d906c61a584950865068618c8bd68333010c01f84fc80070c6c2588c05077e000c39841399236197a094c46f155a1e744c7840d158a3bbc4a5412588e622d205fc64f121e2d8432b80be824300ec41e824f121903fe4398243107903ee0f986ea81eb127415f40b186d6240a045caef12de04ac058405597360154018808b0f3a23c448785c1138e390c0cc408b921a16342ad8e4311e226a449480f1155a115c23e8739116a231c40f85f710b22e1c1278b99156620f41b3803502422a7a018c8fb006216fc07d8125011502d62418313183610cc3fb8037010201141b180b4811703ec47d890f006224242df8e4300aa24345cd88c7028603d43d980ff0fe223c4463846f0b7e15dc194808b158903fe2c5859b107a312c07240f591e227c407a81b281f7243447888b508f22e6c721811f0f461d0c1fb859900aa1a8c018890f121204a419483870f4a1ddc3ce88fb0b92171c2df82e90fca03ec32e853701fe1ad43778139005a20f40d085790b4a240a0d0c9c702fe039632a80e481f724247218b9b11e2243445a811f0f3a271c32980fa8253243c2e485c70b7e1394478890d1c8622d408f87a50eee1e8c35d879d138e0fdc23c88fb121e0ba43f285370262198c14c80ff0d6a1bbc09c85770afa057c0948b49107904a60d8808c806323ec5cd88f1025200c4463890f1c8624340d081b3955a2f642c5859b120620f43fe8a07183900c647d8129121e390c5cd890d11e227344728b270f6627c408f88b50062115c39c8c1b0fee13ec0de8124806323c44868b9b1c86243c4e688e5164e1ecc4f8811f116a23ec09489ed0c4a240c2cd80311f1238340de804504a206cc3fb41bd8082314c48441b3893a207a0cdcd350c4905de2bb8f2f0bc904a67218b9b121a23c40948143069622d42cc890f08f21e343124129921e390c02a8b9b121a353407ac32911e227c407a834b116a047e2cc8a7481eb27c43a988f1118e1cdc2378a35083e2ab45ec88b500ce166c481883d0d1a03d460e40559736243447888a116d2243c08f88b5025201540bb88fb03360d2c463814301ce1ecc4f8866f1266109c12a858b120621cc503883c8337243c721890d11e2066c0d0c79d138e06620cdc9ed049609547064199964e064e4e688e482ef2e6c5b4811f116a04a402a8e43121e2284486835b0f3a271c75988f1164e2c1a02ac90f121a23c422b847d08de1ce440f88c700aa23ec0c9834702ee1aac25c8aab04620f2c3ed417782ee22820c9c8a1062605de42c8e41171d015602a89028253047c45a8b69121e22845cd890d11e216fc2e0890911f604a422b847d08de1ce440f88c7069628345fa83130b1612e442c8e41055a0162094c90f0b8217242e385bf116a390c48681290ca6050c46388fb121e22843f288e50a6222c442c81770b16166c625883c82ef18940c98ac50f3a0a74157898f0e5e29bc3658c9d0dca1ccc6cb8317067104a648785c111f616fc092c0311205047e5b48e4311422e6c48688f106f6166423c86250f3a1e944e38777025223ec0bb85bf0332216408f89e30afa239428d80fb06522aec1d28299024a2d5440f88c709ee135208fc8f108f2166431287a30d7622840af817f023d0666721890d11e211e4312879d138e243c15689e301f505de48688f108f22da47218b9b0b3218943d18adb06f629fa094c90d11e211e45b48e431736166431287a315b6243c2e08a86824b12ec5d5411f907a09540cc41178b82181a084c6cb0d8a2f8a07dc51b0cc6243a074ce4d04510396727888a819f075c08b80448137237c03bc4c5118101761ff83490745011e6ca80e880772424323805d008e16b448480cf0af2057c01d809b107a243c5b0814300ee2164072881f049a18bc11040e59212026c4878b610b5a15e40af8d6503de30542254077808e242432980771ea6240a03bc03b008e0174484809b118e23c440f84710b5a033c2bb8341069215e40c0804502f21f8c487814316c20ca40038531083a1d4c3d986630532384c4eb86a700ee123c5c540cf8076011c02e89090136231c2d688f10b7e21742e88653155e243c5b081430a62207c3bc8baf08e21ecc3db88d716aa1d4c3af877714d21cdc77b885906523b3c08486a6813716b40d085d11419017648189090c8e017406782e280bb011c2d3803b00ba2f341b5848f0d3a2abc1cb405d808e169c41e88fb019e21640b38613007623c43f288d701f61a4c04d890f16c2231c49584ed028616442e0865f0f661eb43bf87530dc6017429985671dde10345468c2316fa18042ab86570d6623945aa86e70e96039207dc81f1212191c41e80cf10b2093447d803b121e2d843f480f98df22ffa067c8fb008e00ec47889030b4e3d4c40f8c0311ae033c232896104ea243c5678b610fa2170446381430cbe1ecc3a98a8d00ce39c469b8582819f011c48185a70076033c07c8ece81e7191c35340cf920600ec0238f5300ee195c324851c80ef207c46b8873114223c45aa868f00ee04a4325890e816b0f541cd407f947a138a023c03b008e02d4067885900fe03cc075c909116a23ec46b8647121e2d8407540f384ea240c2d089b9121203ec254407f819e))) (q (q (ReplayFast.packedGroup 6 0xa5c0be8273041608340bc8181030a185c41a83410b460d9452c839901a20e720bec17b02fa380401182c5034a314c41b41a58692336441a417d80460b1c41d82991056001c4198bb912b21e744e38dc70cc105ee24e8063810e25b40318e0082b71d744e381b2829f2b34113414b8a12149a0a1c2d90cf104fe34c82fe826f1a2408f412f84d628da08cc50b027d0456430845d10c5043643c8889193e21f2079ccb5114a11cc45b40eb83d22132072c58b0aee245a065c57b0642256a063c51907e100ce30584d716c5004e00982f10065031634c80ba817f1314548405d828a099425185b117f200d459b8ef1014601740228119000a0ff45a8872280d7097c03540bd8d3202a616c8554813b021c6a4817b1c3501fe0388475149901b619f842e80c3180c0de824f0f3a189a02fc00b00a900ee0228da913e500e623b807114c9002e01c800b0942018401d84b511420314487805f055a3224463809d11ca327c3d981ad1d8a207a030c03b0072002c25a88a1018a243c02f81f1094237f4644893711f61704762893b0f661c3c4818c031e91017e01d800b0072128402f400b807200ec00580610b5e2da403687690d422a94484807f10b221744c68705083501fe030803900da2424005803b0b5e1da403f881f094a2c0c42e407f807201b435088a100c22da448782ad03e2002c01d85af0ed22a9464388d70cf6231c45a80710492031c44580a918fa32343ab88e50b7e0ca41678a3c80db01840368d11120501b6030803b1e2221cc01c85af1dae207c005807f0916235c04b8b1916d2243c46388b5046209e413f885911420794156837e80c3002c463803900763ad448185a900c208c413c8283042e09fc1368859103e122c450887303ca235c192875680c300ec48185a90072018434d863a80c3002c01d89030b5202f4036806110b102f601c803b0a6213b4245861080db243c00588fb0b8202f440f80390076240c6b588730b52001c45a8ce31f5a1904245867b1142235c58c823d03c22c0444540618016231c45a890f11f6170405e881f08ea00e401d89031ad621cc2c785a91d6a001c036823700c201c43d985f508461e543a788a1128a1a8403f848b15e6235a05ec03b120616a400588b50072129476b8ed119c619ec4508859017a24ea03fc1d50075002e01c80cb0d42228434d890f1212125c01d80bf131a2164005879514d623ea005c03b0072125c05f863f04da21cc4c6885901961a84450869b121e01fc3d987031aae057c2bc80390076125c05f863f131a2164118826d10e607943d9870f00162c6410c40cb8072125c0eb803a80ff240c03f855b0072002c46b85bf092e00ec54d85a9152e2c0c67189c1060a207c4398b19046221644508c89121e025c576893a80ff00e424b88fb1212314c42e8a7d02f900e601d88f1007201fc4818a9b0b522a5c5818639103e0e84439827f0cf622843538137018a22d41fb8649025d01fe481803b00fe0a0c01c8b0280ff01fc40f40bf86c200ea04eca3d0b52184203fc8f1007602fc2d4807f013902fe01c803b042e18fa04ec09d007223c401d85af0b6616a447d88b5147a01b447287730f660e9449f827f1332243a04ec0390076017e42c8ce3120500e6478805f093e207c01c88a1026e377424d88b5090a00ec48483f7013a09b44398653025d0276481803b121200e4079809c807300ec48185a900be126c242803910b22a540754039920600ec13f85a9195a243c02f849b116a127c40f841714921214478860f007223ec7a585830b822a1c0c5878b10e62c64387809703ca08dc10e40398072240c02f89090076274c33d827f0b5232b424d88b5082e292405f8b350af102fe2df80ca8073240c02f8909007609fc2d48cad121e126c24f8039103e105c5248485059606e44398b19012e02fc42c81e5046e087438681bd0caa222a05fc05f0936121401d817f01d5017e02f84a7091e115c05f88fb007603140a1890f09da235c003890916c2170432f87b30ebe240c6b5814b1ded02fe01d805f018a243c05f8ce910b1017e02f849301ca00ec0a7867b0441017e072803b00be1a74110405f807200ec072827f118e243c0a1810d0b5e02fc58f885912123b8c770805f1895043648788b511e223ec5b0810c81cb231c0038457007622846ee80e510b2056c13c8771138e2da4487814313b2198c44582990cae24b447285310e3103960728493034a1dcc46b8ddd116a231c478890907ee362408a41a5916a00ec03680bf16d503966ee88a1116a231c478803b095203943b9877100da271c0d28a7682b7056c01d8d6b1205056e11684931bba056a116c8b5103e278c11688f081cb207c45a88f1007603944398d6b147a08b627186da81cb207c463807111e2228409b8ddd000e08cc445865709c60e9205fc22d046a115c072814f10e6079432d8143118e08b42d78f17103e01c411b80bf11ca1c7464e815f0ea615e43d985bf01cd039632d8143118e08b411a84570c1e07c42d7826d029e288c1c9881f147a01c429884210ea61ecc0728908846b196c24d848f094e231c0a188d7103e3b6407c422d922a19ec788887303ca16bc31c8bcb1dae125c24588b5103e231c46b8b19046e025c1bf82ad114208864e98902843f11fc4c182f281af035406b84a3009908162e088bc83fb) (ReplayFast.packedGroup 6 0x12051c61d0fda247c01a826b08ae036c0518bb5119d036601a826b048e01146b7833f036a061c73c80d8836b06d40e881b6848f0d1c1fc83a2848309ac59b423d8ca22ffa11dc04f15c904d62a3854906210386070876f0269013e005864d009d08de443881c846b145c1454233800e06042b98da9086908ae04084308443021c13b8a1a8433113c6db8be883c3193448341d785f628220dcc415086906b60448ea3008906962cc8844801318240044199893a10da0c2c575004105ee1ed85751411056e40a846b119904b63f9865e8233197c3d9870f1e9104467138f96821b04440428287003d040e5ab88391d4a21ba073c849081e212a071c595173a20ca068c4a31efd02ce11580b3044d02c66d484951655000e001849100aa02c41b580c30a121132061c00300aa12440588be1034a17dc0688baf043102c651e800300aa06942fb80d10186380405880e3030a039c34c821881cf06940a284910bee008c13981ad0231038e24885390a7e0462058c00300aa051405840c3800601540a283ff016325ac48140558006030c02a80b10006124422640b1800602c428c84911e49015628c8054819b0d9c00240c38c92038c16380030922008c139861d1482082c06680c301ce0d9c2298b1316a20f941cd85730b1216d2073c0e3027a0012071c02300061914163849104e6192c10580e301ce35d4710812d060d039e2488521184d038e6ce8e228007039c32280d102b6039c0bd80b706f608cc00180070c3a244c314879d0e5e271c4c7864f05d2038c081865103c1040e003861d122618a43ce89c70c9e034c20581f105d22c9408687c9116e23244658a65193e1de408181611bb1043600386290f3a271c4c7864f01a607c417482210cc6197c0b081b881c71e744e3898f01a61874489840b000e004414681ed021a038c592865f07020a9c2e38199044227740eb42219172140445d4199800e0882071c28d021a07b43d287770f3a271c069861d1226102c003801101c6197c1c082a70b8e0664110c7c9116e075e01e8735044106664c780111472171c003803d06ba1cd411088ba821b1e744e380d3000e04343318b2501c71e943bb879b0eb61e74397898f01a6102c00388e311aa23140eb88ee8007193c0bd840b000e008c139837b002205142518699046a07540cc879d0f360a6470089c70e5e1d6c1ff810d1ace2a640f684ff09721d8c33188e311aa1f8474c88c50966101c07180028467039c0bd802304e619ec11981450946066470083ff0a1e359a0ccc64f003e0664287854e846b0ae416a42338c3a1ab210ec61d0c5230bc3b540e781ce0872110c98f083a157c0d083c7067108765b4805483c321f443c82a910fd075e070854480ab187402a40e782b60344011837b139a069410e83bd044219ec0f081f105d207540eb828d121e2f7c0ea879d138e263c00386630cbe039c11681b90f0908b62cd882c837311744ee81b881cf001c3f2890f118e235c073805908ba06e2110c1a5043a0ffc02189cd028a056c068802304e60dec30e85ed09ce2ddc00f81d50572075a10ece0112da27340ad80d100460dec139861d16ee07540eb8ab7043323944878217918e23ec0f4c4c51555075e3ce88d7138e18745bb800700221f94472890f118e222c2628c9f02c2101c1c08aab03da0a9c0d08f1c83ab001c0ea8ba71059075600389e10f0a189a0adc1d502b506e663a8dd882b7056c0f4850f10e5056e0f484a302b621c413981d7042e034410c8059053225b40a280230372066410e8d6710e508762a0801e837307a425181450372153a10cc1e902b621c40ea8865098a078443041e982b607a425c86ab09f107a60ad887101a2075c10b8059053207a210bc0230b36208a0f4c86704e6056c43880d112da21842378bd90f3a263c10c851283af19f4438415b82b60694344886682b70b1c068827303aa2194520896d00ce218407a81a510cd03d620484bb08de2992068c0d1048603d424e81e90a26034412181d710ce25b4430846f000e09cc25d84090b361a244ac879d131e108410c887100ce290207ac27301a2090c0ad88711482019c0eb886701ea25b4430846f000e166c34489590f3a263c10b8b7b10c9056e068824303ae219c07a896d10c211bc139867f02b61e744c78219042e219210ccd5d1939085e068824303a9056e068824303ae219c0ad886081eb034412181d710ce0a6470082c7058621c4754860303d217dc043834715d603d4431866d086e219409884b903662afc53141e981a2090c16388710c06075c754829910ce218427c86630f6627c40adc59b155903d60688243058e21c430182c30532075c43380110bee03d45758863012a2194231815b19650616251814504e6082c106818102f2061430b833d06c60ffc19383cf0a99075e068824303ae21ca0f0c08712da0b0c70d41d7894606940a2802304e6193c34c850f1ace153c1ff8e0112da06b20eac64f10e506e634c8872835b066400f40d1804605ec41580d108ae1174237882d106205140d681b9107904660a2854f02320a3a0dcc6990a12153a0d6c0d1004605ec415846f106206940a2845d105a09cc41e864f12d61a640cc83ff1c02007a0d2c145004609cc34f82fc81a3008c068817d9076191c41b40d181a205ec01188331b6a0b443d440d18046)) (q (ReplayFast.packedGroup 6 0x39602780e48157013c0554079809e01e2037c04f00dd024e027809285eb013c17a42ff809e3db217ec04f1ad90bee02789f485f3013c49e42f3809e3512178c04f1cc10bbe027899685cf013c5bb42e3809e35c216fc04f1ab50b6e0278ad285ab013c71b42d1809e36ba167c04f15910a2602782888597013c35242c7809e20e2160c04f11d90afe02787dc8573013c44e42b7809e21ba158c04f12150abe02784aa8557013c46942a9809e244a14bc04f11850a5602785b88523013c47f428f809e23da145c04f0b750a1e0278916850b03c442f4283938e193c38f8c5b036621fc0de884c8503340c593887e839f073c26a40998aae156404c427f837a1e7213ac27511dd09ee25f88ea8137013c3278d7104e227b43ce89c70136198a13cc04f0d5909de027867b0aaa1ab213ac04f1216235400d8cb284e3013c48241cf86260f640e78d49095a0b046df426d809e0a1444e426b893a369a0a7c58b0726062c44b8593029e2232134c9e30e3d099617588e681b3191406c408d811a0c42131c3dd13d508b630486288017002c486422b849631c20fbcb3f13de029c28b845283a717ec2b18a2a839f021c5dd41a783162cf40068d0c8293097459f89b1060e02bc0a4418f84ba089a070c17f01c1060e2be83291455057651581f51571046624c82610121045e23f8a4a80af00b402b406d80da08aa087c271022d0436577896f18aa142c6d5410393aa08aa070c5a50197032c2c040db809a1b0a041c023093a020c35540cf83ee198204bc5991f6501c6310832a80c716c46d3403188ba1a0426b824b080e27b41e386690f3900a632786d8804f1a642aa401d91b6193c47d40138012001c2d188c7175e13b4439881f10b201c4005890d08ee07946cd80db128a3d22004c5a3141a0d2c2df8afd0b9e369c22b849b093a00243fe81cf00261744629801d005217646b1864d00c500761c98008802700240e7834b0b46369c24d85cf1f1228342ad8dc51ac6004c01485d90ca2009c01840138012168c506834b1f1237146b181cf003a004c2d181d31b4e12741a580090ffa28347c48dc51ac62fb4033849b08ae173c57e85bf1e62009c25b86ad15a619645668de307760b6c0678ee6805300242d1834b0af60d9401481a70b0d004e00485a3141a0d2c7c48dc51ac6073c009801d80823c142ec8649003a3e02009c5a31b4e12741a580090ffa28347c48dc51ac6019c0ca849b08ae173c57e857b02be16fc1bd855b008a009c5f483bd0d5a2b4c5da8afb0062193c1dd80cf1216215c46a881d11de22244718b251b360574207809717ee038414f8012819f033c3d98796819f1d7c4f880cf1b36234c47088ed06f2206a067c6291f89018e5018ad30972301c08c822c803b0f9c1dc40098b46369c24e803706963e245068029021e177427784350bb2191449385a315fa369c24d8a0d021e17741a58f8909de10d404481030bb612742bd815f019e00743258afb121a002403140cf8112033c335810c821f168c6d3849d006e00a41a5857b141a060c0bc8263161a022421a8415021e083403285830446063a014c5cf0696168c50680291f020f8477942638b460d2c2bd81791f1228346e28f05086a3cc47c080808307168c1a58f890af6060c6cf40639cbe019c486820100c625547c541b983720832129c2711b8505ce0b985a51b1d093654a82211bf109263018247897e2aea120c8710c8a21ca116c90b10e23f0c40e421d8462370c73e8fb483f723a423e8e8b08f2205c0a688ac83c3217447e41d18a02298a0dbc85300e220620dac3a71b2d055e1b98ca882371164602831d1b11045e4c487fd06923802084c64d0fe5036e3a786ff170903660f0890e81a7231447780d30751028e0ab8190801f003c1b7853c810b2344235881880c7006c3228767116a119c46b4055849e059c4d28c2e8037187400d846311d6193439c401b8c3a1fb4489891f08ae006c04280630fd633d402a8087086612e41a58a5311aa020c051882c810700d413b808315a9028e466860510c6224411f821d0f3a271c4ec80d8810b1a2446540639196218c0f2823900c6233400886890d91018e304834b08661fdc0338da70b6220b43448ba70f3a1c0406d89531f05006e4658689010a20b400d889104aa187448f89130fda018c3f58609174e1e74380822d0f92115c08b84330fee028c46680db021215f40af8a730c9621ea08bc8cb0d120214416801b1122187448f89130fda018c3f5834b11a2233408b864711a9018e22b8cf5188202440438c4f1a861f54219811b02ea0d1c022401b8c3a244c3f6891f08ae006c03187ea803706d4466861d010a08b44898457105a232c344824f185e1e743be88d10e02059c0f8860505d21f2400881b7065215ac2b485fd0b861704326801b056d06de0f886050866019c10086551a3506d630e87ed04ce232c3448085105a244c48f84570696024421987f70fd6019c304824f174e1e7438080db021215f4325815f1a360802084c8d5037a036206dcc5311a10366468865510f5028e69487a30d761e74380877d0c0a095430e87ed016e247c1bd891300ce021c3f5816702d208040fd85fd055604242e18a8a810b247c04285ab119d0216042861d12261fb448f845701460362042c61d0fda247c4898457010a3d8c12040d981b2) (ReplayFast.packedGroup 6 0x74e2ae81d2860f11bc47442e184be05fc03e8d531879076612f81d885ab0a6c11b8958857b0b5411f82bc85ab2184237886680eb13341e04017832e01d200ac019002a005c67987bc856f0adc3de426d84da1f2215ec88f08de225215dc409098e338215cc23f10be164c43442ab917e21444f4881685432dfc0ea429380e2207a144c23f10e50a161c8844c84ef155c1b3426b8c42149a12bc77d131e1d8c73a8964849700447d2422d832a0a52057c409066a14aa056c96f15de0dac51d80af133a29c41ce80ad006e0a8208fc24b023d056e7b98a7b0b1a056a0d2c22d034a18b211bc2f904de0a1a119c79b128a228440f887311163b3446b42298bde2342029c3d300a506662c582ff1c3a3e7206ac08701a9061e11480af000a34ec0818081085611244f341319142095441e40d5868e0662059c187016500ae1fb89750eee31dc29a84b9026210d406a8329005508be11f8869050a219a078c2b9112e2254078888c83bf0634059413d867e3e02052c13d014900d624880351af2077a113c64d04e1088e39d853682e705142518172843b18844fb41cd839a08720b5c5650ad215640e1816a819f1df44e380cf0ad107e63be898f03f22f3a0c7c18f047608e40c44173806a2cdc5a081731c720d9412b421d800a029605281df89222d020edc1df03b63a0a0e6c0350b620ff42518b3716a22cba0e5c2bb057a0fa20e4c4bf0f51071631083a513ed063e1dd831c831304cc42c416f83e2093c0e441578556094440741558b6209aa03dc45700f602aa0a9c20d042205fc144414f86920d0470088a703ad04761a28576816b1694786406589060d2c60d8f870fee062405a80430745016e322864d15610096099864d0c8a00945588baf023a019402d800480cb055c59f8093009614642df8005015e282c22a857f0af2057c0328270823b055c59f851900920dcc33b85890b02115411180ad00fa0c8c71983a519ca01145a682d4804b1914326813305c2012c138802500922ac46f18277120e234406f8f9d0c0618943cd875b0f461aec3ce89c7002219440148837115e0dbc40c8261023a08a40a78678823b180c0148261045202541da88eb0d3204641dc40df803602ac08c80f2804b19343228025156101967ce821d05e618b43d186bb0395009609982e10096193432282710ca2063c4ce85890b02001413b858b0b463dec0498e730f3a1e8c4e386bb004a282c114823113ca019441d88b306de2072032c71b138e156c00885bf026600a430183710992132c32e81cb02be07142be86cf076e1bcc04d816f16e602040aa815300ca1d8c06f840f052621ea012c0051ef6162c32282770b7e00a411180250256047419183270cf215f41cc815f1c420f3c0e6822704120c1c0e5c89b106e072c40c42278ca21914014820d086a0a6458581b3193e1a6445d418f800a16fc025827100523dec13b8093066e2f147ab857d0b1615fc0af8e73031e089c117879d0f46081c09589c70d760b5411b823306e212e4262843511810cde2d18cd91b3e0d941a48579031a060402287e314610b86326827105c20b6432886450c9a16fc0998ab11f6e378c46882f3120e180c582889b106e22bc19b8727012d055e4f7851902ad0efe40983b5101d0ef63ce89c7077301dc1b841cd839a20721dac0111a7d0ece22e8959098a24d2062c48d01890ec628c80af17b90eae1288bff037a2072169c5931ee1047e08f88988237140408d40b988d202e204fc2d3013d09362d2824c80a3183c02843a9813a020a1d2c50718250e8e25784fa874312bc32c439d895e14821ccc4af07710e5e270871e872b141438f43918a061c7a1c7c4df0e3d0e2626e871e870f0eac38f43858cae1c7a1c1c6530e3d0dfe0038624813317f404c411b8976046a05cc5f501710bee32d82fa86fb183474042678c2a304204fc267013d0dd616f8af685630cac34342838c060a0a126ce1d0499034e25780d28273180c09c41438d32050a029ca2100a507360e682b082d3092c0b442979f560a5a147cd2f051d0dc616f8e148077125401d436f8b3e347a08bc259022d0d9e00a894c8367180c0d9421f8b3e087a068c0d107310d8e306882e859b105c166436193220a421adc01717e50d5e00c894a82d7005c0b543538d0222c21a8c24b11250afe59882b084df16ac137416d802e05b2097c12f0e79056e0ad828e856f1efc15f4115822a0ada1a7cb5f056d0cf65df829686773ef415c43399ed60ac2197ce9905610cae1d88290864b3a9c13843219cda09c218ecc1d00150c661c882708583394c148408f811e0b02176cdf704e10b1e48e82b683930724163426d93ba0afa12bc3411869053e27f809516b5047e08f8e030c8a0bb208fc231009e2d6442182511012390469e8891031609b40a78d5510ea095c4468fb30f3a06f40f140e796b2013c11880e7049609443048895101222640c582fd04ae223408f879b0eb634f444888a10c9e1c7c68a85ee84af00d42ff40eb896e1c7a073ce4101ce21145ac804f046221442d58acd1635039e075884916b2013c0738cc907263a3a075c84304ae200c5ac804f0462029c4de8e8e81cf213423c843901d62144073879b026d039e21c8b590022013c118875b01ce110404a89bc81cf039c3278e40862f397414d404f809e2462182c04f1cbd)))) (q (q (q (ReplayFast.packedGroup 6 0x32cc07b81d0805f02bc099802f02d20d843ce81bd063d00be55a802f015e04cc0b488350b3601841af40fb85b22e42017cab511d2049c14680af026600a408d818f00be156c0ca80b702d20ba40da84bf06420adc314879d0f461e944e387430eee1db459380510cc6171c01e86b50d961cd43a686e90d8a00bc07a8b230682055475581fd114a14041ae40f58c521e74397898f0022102407a80fb083a0d1e6cb81a183420e9a1a0c55b082e121c0318eab03fa22b2190c18f00be115c2378b2300c619541904127815e046c4748133031e05a40da8127065e18a2093c029097e04cc02f845708de11e4093832d80c622fa093ceab10ee0a8c02c411b815e00a409981270ca22ad400d8169065a0d0408d88e88683006c0b481b51d560cbc312411b897e156c008815509da22fc44181bd142a31743ae87710f661d4c08d88ce865b05a414381eb0f3a271c0de82c7910224fc43f403380660b1c19681bd0e1a092a19cc1b51ede0cde4e38c9f05dd0cd625f88ba836f230440c8477110a23040db8be4865f1e740de88828073131401c42ef85de211a196cc0b10ed0c9646b8325118d0cae46788bf064b11742628352863b2ad445f8899102e131423b8352860f2e340be42f396d6222c46388d7037a3eea177c129037a21e2173c9a707410b6e4d383aa84eb269c13a40d3934e034a0bbc9a702ed0b4e4d38dbe8597269c20142bf934e375a15dc9a709a10ace4d38f74852f269c14b42b1934e3d5a154c9a7065d0a7e4d3832a84f3269c1584277934e0c9212bc9a705e5093e4d38dfa847b269c7394239934e0afa115c9a705dd089e4d382e683ff269c72341f9934e2ac20f5c9a7135107a64d38b0a836b269c16d4169934e09e20b3c9a717a1058e4d382ca82bb269c42b414b934e2072094c9a7118904964d388ee8247269c45940fd934e2352073c9a711f1033e4d385de80bf00746d88903003b269c02f801d0c9a0b9a02fc01d0cfa067a00ec01d0c9a23d400e813312521e7402f80a9837a08f2052c6511109017e06c801d934e00541778859121e23ec2c685c1155624a43ce87a3138e2b6c33082b30786269c48789290f3a06f444589c704061e6c4a287010efa1f942c6801100be2aac25c8ba511421704537801d107a331402acc7f10e500763f2816717622a2c19485fd18d20154796801c8143171c26481388067268c446401d903e019c6044015802a089c0058015814222fc05088f3134e0284143801d04f200cc054801501ce063c0b780af00521314067879d062e2ab41bf8225014a0aa2067c9a704f20bbc56f40af934e017a00ac9a700660a1c13c82ef060e0052054c9a7120202864d3801d04f2028442388bd118a0cf45d280a9031e0cdc0b7824f0472048c70582a9037a1e744d440a9934e028446288bd003a22ec55584bf0052231a050c9a7003a09e405088f90dba239c427846f06a6225c05789a711f21b74473827905de2f645fe879d17fe271c32a812c8143269c00e82790066028405480e7015f063c0b78cc517fe06f43ce81d3062d02a64d380a1003a07a405440a1934e007401982790142063c0b78251103a048c6b481f88143269c00e827906720afc3ce88ef0fc200cc17780a1015300a402f40a18022058c3978701131e1df42378409097603d415d80af17aa2b140948949065a03f44af86b3053e06d2019c9a710ae213426780a0803b07fc4d38033015223e44278ae9023e23cc4d3889711f20bcc00e84c500b20d4c17c859908ba07aa054c0330152033c0148133023e0492067c851156a2e9445040a9934e00cc17780cf0266047c05489a70052102417982ef0672227c313879d0efa1c040b4815d08e60cbc0a588b2819f269c01982ef10b22dac054c58d134e047c179801508e62e94555888d0676100c19f4033806602a447989a711f219f401484c5026619343288ab11b961ecc4f88121134e23e433e813913c20c7446640a980661a6406780a9031d04960f48ab4824308c40c78cab02dd033e019864d005207a40cf4033920623ec4d3803310b20b9c092818f02de331409089a705fe0bbc5cf879d03f206f46c38ee5019d07e64d382ff173e1e74079801105de22cc2238dd703f20b4c12b8c0f0b86171413b4125934e00cc17f885905ce0bbc5b58125002900ce42c81d3006623ea0f5c3351199074e0c78d6902dd00ce019833f03d22daa019ce8d10b2269c17782e716d6163400ac6290f3a263c38089c70b9a00cc3be801503a500ce2fe803283a718a43ce801102c607aa019c5fb0ab2155c019836703a63e0a039c2b309b201cc6064105856601640828be683d725643ce89c70b9a1df413385cb14de2e8c2b781eb06ae08ac67e433f8722149a187c14105ae0c3a0cdc59b0c4a1e8c35d83f7005a087c194819b1a4626aa112c813109a2a8445d400d801a0892074c2cf0349033600680e8814b0cfc05280cc867f12444984337901a0944423433589b622aa0b9c27d02e50c8e2cd8824824304841288123103d0c762c5848905fd0c562048b328433120461d83a5000908061d2848115de08620dac6e70e9606d20aec6290f3a263c15d877d00220804607856f03d60d5c0ae422b83ea28aa03ac4bb083a004428085ef18ee0c5403a8730840317f4314879d0e02263c00880af0456303c2ab83670402) (ReplayFast.packedGroup 6 0x1e7425c806718aa0a0a017c291156a00bc00e890310a200a4195890310a20074156802f0026047c0148257036a22fc18e819d098a1ecc02c89f11d560174775814c805f2ad4481801310a2047c02f865104ae06d444181bd0f3a18a4313805d03f60734755401d9132004e00982710c9a002c009c02f002604cc09080130c9a09dc009864d033e00bc00e8013006a1944099864d005206d4034807f00ea025c3ce862903aa05cc0794097938e0bbc2628dca80eb06d4171862906721e74151807505dd01fe0348013006a00bc32886990266193401485090a4e06dc0a2848d017501d601c880680d300bc00e8013026619340da800900d23e7403a862680d3004c0da8133006a00bc00e8009007a1a64326850f00d202ac31480758f3a06f405240699546076c05a403d8d3212041d289b680272dac113802f036a004c01e818f10b2235c0e9816f116a331404b806184fe222a02ac39507fa1c8a01ec22700ea00f442c881f107a166c030888b00aa231c01c838480ab089c42c801311ae00f440f8a290f3a271c10187a50dc21e6c3ad87a30e861aec03a883d0b3611ac3f2802f003a00d429282e9036a002445a80a903261db435886ed027629345a4806903ea0d6c05c8c2a807b216403f80750026089c00881b50fca235c41e840f174e166c030879d0142263c4e3872f04061db401e86b50e9a1ba402a88c708ba131464e8c9f080e365c0f981a080ab089c0da8075107a2e9c2cd879b128a0184445802f003a00d40088055093205140e5809e80ff216403a8227107a166c03085e080eb216403a802f0026089c40f88d714521e743cd81bd128a222c6628f4880eb21640178013003a00d40b98393044e004400ac1b5116a21cc46b81e5128e025a009c013031e00540b78858802b00bc01a839304320052009c859044e01d403f802f003a06d400988b50b32189c3ce81bd01f1036e2e4866103862d22054c5c707e604e41e2821e80ff21640178035003a2ebc0548075044e00440da87e5116a21cc2cc81e50c4e0284082879d138e1cbc0de8203007a1ad43a686e900fe231c20484c508e62b141a38a64815300d4246802f050a0dcc10e407f891a071203ac859005e00d400e8051044e01d403f881f0072231a03fc02f043200d203ac02f006a00740288393044e149417481b5067e3e74313879d0f4a271c3708075015201bc4f288b501b6099c0e886ed107a04ec03f40db805e007401a8051118e02a61c883890402315203ac81f00a30e4c51d80da806b00440da8169006a0574028818f0482079403a801b192901d601a815d00a209040f2802f031e00740928011036a2ebc0918947026d014601a812502ba05a40178051029609444be801d0f3a1e8c4c786bb015e00a416e81290012048c0a5839306de05f2028c02f006a04940ae89b302d2004417481b5016e01440918479026e1e743cd87a50e021d6c3bb80af00520b6407d80fd0a0232cc1bb84bd0202025439d8e0517e227441834051806a057401781d3005e00d40928169036a00742ad8a3b0726002400d80fd03aa04a415f879d0f361e944c7875b0eee2dac03a8028806b05a401a818f00a200bc057813301d20b3c0d280a90f3903a60c7801d005205a40da800905ea18a43ce879b0f4a263c4e3872f037a1d6c3bb8baf01ea204c01c88ba811f2c9c32f84c5117500d602880af026605a401780e9011e03dc0b78cc5006903de00d8169034a1e740de89e501ee06943ce89c7040600a40da876d0f4a1ddc3cd875b037a1cbc25f811b164d023e05782d9026600bc11280e9003601440578133005205a401781b5003a18a41c980090f3a1e6c3d2898f138e1cbc0de875b0eee03d4047812681d302bc16c8051026600a40b4802f0c9a1944686816f003a2ebc074879d138e06f46e584bf10fd0146057813302d20ba405b815703fa063c13e801b00a2219c0f28169003628740d2427d805e07f40c78157016e02bc0998169018e06943ce81bd01ee063c0d2879d138e04cc1018029036a1db43d28777056e0ba425f8b270b8e1cec29b864d1711031e22b80c683fb00bc057813305b207f4112cd0d02dd07f605780fb0036055c05b813302d20ba40d2879d037a03dc028c029036a06943ce89c70eda1e943bb84bf00a237cc28089e506b9055e0578133005205a401781b506f6055c0c7801d0ab600245d7801b09da18a415b879d0f361e944c789c70e5e06f43ad87770eda080c07a8867119622ec0b0821b098a107401e831b1e35055e0578133005205a401781b51bea05bc00e80091476075400d879d0f361e944c789c70e5e06f43ad877701ea03de328887e81eb1db425f8051164e198c2e380f514261f1207ac03d14de1d3437280f501ee22da01ac251036a0b6c0ab880b0f3a025a017cab50cfa00bc01a818f017a240a0f3cb1102da198201ac30d006900e6204803883a3080c0b08d1d0d6100d642881b503a200d402f81b51106233c0de879d0c52278422b832d058100d60da803503a30cbc02ecba7106900d602f802f036a017457d8883056606f43ce86290c4e115c7558063006a0aaa02ec05f005e06d444182b303ce06f43ce86290c4e115c755805d00c60aaa0e6c49500c500d613e8145039a00d2017c02f1569049e45d84c50449046e2e38a6f0dca37cc07bc011142e)) (q (ReplayFast.packedGroup 6 0x170440a88cd06f221a202ac0130906022c036864d021101260098037009202c4021838c8093078432687f301da00a4301801b13da1e744e38b2711d500ce00a8013005200941378055006602f403c8169024100ce00a801304de009402a8d61031a09745058237005203b43268eb7027a3684024812b0732050c02181691a5600cc07b40558026282c6b080290202025c05481690036048201bc0130c06078411380550b7e064c01b8009019e000c08640cf8026078401b8009032601542df82270c0605ec067810d81260432067c0131f12097408785a30012180c0668a3b0c2e0da40ea8a590f3a03444e3808e806f004c0c980550b7e089c30181e1006e000c0678079021b27b43ce89c7029d033e0098037000601542df822703c205c417c80af027212e4086815c806f078402a80cf032616fc1138d6905f204e426288c702ae00da081c1e1067e02ba046c8fb0b1a057202ac90900aa089c0f0808d0706040c03c816d02de0c540b98cd9065220f4463859b06d905ce17c815c82df07845d7821682db004c11389ed0f3a271c30181e1021e3c9c0a7cbfb0cbd040e046805503c2002408182f9015e053c0aec2270c06189c3cd89450022222c46b881f150a21ca0a7c62115dd040e0f080af002612542d5838d09ce2b9c08140c3802230c4445408d8026078402a825d1ad200dc1c1808d0b46053c66c408d844e0be40b64037802607846b4803704ba00241c180ad015e125406181df007230646d484e7010210b41618a0906ca0e6c2a085430119030e00984950012378401c8c19010210b41b2839e815b09ac05640558026089c0f080c30046291c0ab816f02e60be43f9815d00a905ce00985a319b22a4c2bc40558026030c13980cd044e008c17c87f3027212e402a80ae82df07841138a3f1bc6162c1c1816d9e4e05765fd813882af004c13980cd06d2008c004896d141e0b0c695858882ab0c1430189ed0f3a263c4e3841d0cc634cc43c414d978221e2099c2cb098a3e4a06ac0131b520354022412794ae222a090c60313da047e4e4808e82370bf41408b271129044e009825d00fa3582051c01304ba35845058cff02fe028a062c1450189044617588bc821312e40964105898a22fa080c0130006008c09f40fb9c96004a07cc01304be02ca00fc0130d32007c0eb8043007503760098499010e09cc0a280dd013a013207bc6030c4e27245ae40bb802600a412e8d61141601f404a80ba81eb271c13c405b82d223a4301802900b62c9a074c013010e1274513402f8f8221e40b0802e81a7004c0148a0b00e6025432680bb11d5031e0098273010e083c0c08b4d0c2e10941a681b88177004c00881b319660a6445b840519e102e66b080a9141502d6009860302d200a40018d61141602a4084808e8153004c0438a5b183102961ba82c7097e099444a40a1915624fc454409f81a6048a04bc1f7002501fe0ff8c2510f101d60098261141e30e4043817905a633b421a83451cf101ce0098261168d01a6153866680cb004c2628cf100ce327463c84770526235a031c2991671018600984250afa05fc14a405f84da1f1202cc013069a0d142b98058803f004c12e803f058a044c76e801e80bb004c60f83dd00c901660408c96809f004c1398487012100e6009849500d900ce14c8a048063136428f402f802a327c74f8c9c803b0e5c616401583e2004e11d8189002603645b540138026047c12b81b5009e00bc00a801d0066166c01880390f3a18a43268fb0807300a40098257138e06744a04031855a231c46b887308ba2784018821b03ca2ce43ce80730e0205b46ab4033809e00541568013023e095c02c8033005200d626289408067013c0098257023e007400a82f3064a0e1200ec015009e004c08f801d04ae00cc01a8599116a228c0148039098a202c0638352806b00cc00a802f009e0ab4009811f04ae06d4313879d006a00a43288336806b1be402e4033803a004c08f8baf00bd00560198651006a004c08f805f003a0024017801104ae0052019c0350026047c02f801d001200bc12b81b500c61e740198628806b00d43288013023e017c00e8009005e013c1568257015e22d443984810b32079402c898717cd00d600e8013023e017c004802f009e004401a859910be21dc0de870d192100d6027802f0026047c02f801d0012017457d82ad04ae06d43138059006a2f9a02ec8b510e63ee4445402f809e00bc030805d00d21944192406980ba0184017804f055a004c08f801d04ae0ce419b807501e61e741504063837a2ffa030c02f009e0ab4009811f00be007402e806107262ebc7ce40618026095c0da862700b21e742628b23066d0176009811f00be007412b81b5001201743ce80610c4d01760de8bff0ca21be2017c0290026047c02f805d0b3600bc41e406187263e7202ec013023e0e140148257036a0184313404f80261bc2017c393003b0a4455a890306be004c017890310a221ac00e82570052013c45f819d0f661c3c125404f956a004c017804f00be00744288257036a0ab443581e500ba162c755859b069620d4031815508ae2e0c088405d92062144017886b03ca00741568013009e017c0148257036a333c050805916220d44082879d097212fc0af8067138e23a449d8c55036216fc46788ad185615e411681e6806b) (ReplayFast.packedGroup 6 0x2514061400f802609745a68c5305cd001633e8013008e00cc02481e10a1a3e74301803700a6024c315879d138e04e433084b90532011402b80051a160084645400580261a640448425000a0d3421585730216082c17b8554800b004c28680570d323e1c2be8081040e003c18881410009015e00986990155011e0098015009200dc02981e1012600cc2868f9d0c0618ac3cd8945008a193401e8025110a234443681ed1b3101160098049006e014c0f08093006614347ce86030c5624240098053008e0d340228da908023caa022c013069a1e8c35d8053008a325c0af883d116a2d2440f404580260d347008345011210ac040804502f20774105830306021ffa023c0131f0e15dc2be8f7d1b5210d42178081035a081c10483af008d014e009827309320242010c013086a10c42b98020808f04d46194037802600cc02481e10a1a3e74174860302d2189c3ce87a5138e1b8401b80470b7e04e459386610972132c264883110fe1f3c45482a50d6a1bbc02b8435030a10c2023c013006e00cc02481e10a1a3e7430181690c4e1e94370879d138e0ba4023805302722c9c33084b909961324418887f0f9e22a414c82a50d6a1bbc02b8d0b00b210d202bc01300ce021c409813b022d014e00a801303c200cc024850d015e00943268f9d0c0605a431380ed10d9011e0098037006601240f0850d1f3a180c0b486270f361d6c2bc811d084a05e4057858106b2078432688eb0452004c0448373008e0012024c03300ae0bfc16f805700a6012202bc03300a602a402b802905fe19f43f980770271015e33e80568157097416c8d6106161e3a02bc03305fe014c3f9860301520784056803d01ba02ac315879d0efa06a43d286e10a4a02fc20b82e9005203dc09c8885020e132415286cb0d6a1b54377813b00ad02b601982ff015200a402980ac817f00cc054802900a6078405f80cf01ba37d4436803305fe014c30180ab0c5603b63cd894500223c8a067c2ff015b1fcc05640bf80660bfc054802900a61fcc0f0803d015b05a413d813880d3132c0344057802a22bc40c8057106d02a60298908811b22342c988968117397409040538c9a02b4301803305fe189c3ce89c700a6022c44540538c9a014c019808d01e60bfc30180ad0c4e1e744c7809981520e0a046c64d0026014c01982ff0c0602b4313879d138e02347938661053225b40ae408d802600cc046828b05fe180c0f080ad0c4e1e744e3825d1bc230640438f270cc20a64105815f01310236029803305fe180c056862707060234326879d131e03cc30180a8811b193400981e100a602c405788fb011a2aac25c8e4a8163004c0b88c47071a010c1d685bd02b206fc50780f880a702b4029864d042e0e0a056c64d044d014e326803305fe0784057805309723c9c09c405389020e94217805303760012054c8c71d6a02fc46b409b898a0cd204cc8b5107a065c40f408b91420bac47d40559b0e0152042c2e50025015600a865f0cc2041c17f887710f222040b0833302d500de01480ae8067180c0f0803305be00dc00480850052193402a808b077a0752045c01303c200dc042864d0052002401982df0c0607647db80c90b7e024c59c89ed05321e7444d8153131e271c7598067193a21e2042c90903c200dc004803305be180c1c18055062a02140ea879d138e2fec463865f0b7e3364194815506760d8c0a6408580260e0c0f080370012015418a80330ffa0324194809317f6055202ac1e1175e00de019860303c200dc014808501160be419e84db098a01544e483748117021404d808b0fe600dc014803305be03dc09c82bb098a02641654085811600cc16f8085002602a404d808b00660b7c30183a902b61e744e38b0516b902a601b80ed03c1026e009803301160b7c01b82370091026664c88788117193401b408585f2012658280f6806f24240198603006e012402a879d138e0dd45fd838280ab0b7c30189ed0c4e0cec19e835508ba2332024c037042e040a01bc013006600dc16f860300aa01241d482f9051e189c3ce89c70b82198415d888b19322282024c033006e0b7c301804880ab0784019803705be180c1b5896f0b0202542c586f1051e189c3ce879b138e251459d82eb10b50126119815a806f064c01b803305be180c0f08d6905f2189c3ce89c717f60dd201cc79d138e049a01bc01303c2180c01982df1ad20be4313879d138e0dd425c8193014a00e40c6849502c602b47938661053230e42c1858906d22f241c58b1d086d00ce33e80130066078401b80090b46043c0248003012619340148603002227b43ce879b131e271c3ad8baf00aa01b603b865e80ab004c014831501260ac4468886d0652026c2c0865d06b210744ab4049802a004c012825d05b235840898ce71c42012433d82d1061e1e3a024c0290c0607543ce89c70cc2023c14c8699061100ce33e801303c200dc0198003009201e4014860313da1e744e3864d00ee04b2024c67d002600540f080370066000c01482e90c06004402482f90c4e1e743cd87a50efa271c4a286e100aa01b429284950c9a02c43f980f7025a07040d484b90996132415a803910da10c436586b502a207b403384130dde1d8c04288d102760264661881480db180c313879b0eb625143ce89c7058e01b4593886710262654465406d83de))) (q (q (ReplayFast.packedGroup 6 0x4c01182ff016e00ac174802d000208c402d80310c9a00dc0fc805d053219f405f405d80261a6474181af041500c617f8007005a00a40b48e5d17fe026c18b802f052e1ea43ce87a50b8e17240f787d31156271c3bb83f70062088a02dc013004600ac01680290cfa016c01b88bf098a193417d405b805a00a472e809b0f5223ca017c007023e0dfa015c01300760004015824d0442015a015c03b005a0004015864d0776091440c402b802600b40ca8029000208c40088023010e030401782ff02d2006c0f5879b0f4a1d6c02d80fd0246049413a8501012a00aa02dc16905fe006c0f5879d138e1df4115802d00520b1c050805b119a239c280824680b7004c00a801b0b821ea405f806909721324178832902d500ee009802d000208c4505803b00b63bec0168df5053e00ec02d805d05c600b46fa828705b207ac3ce802701e901760168df5156a004c0168a0b000208c416c8d3b0762115c3268df500b600a405e816901360bea02dc013005a00ec000823105b234ec6fa8d6114162d341c6805b079201ac70e8061010210a40d58187055e368434c830e80b700b46fa8ab500ba00b46fa829f1bea0b640138287003607ac3ce89c700b50176009802d05b20d0a01dc013002a00b40008a0b012a37d410a819505d200a400880b70046029c12d8717017a3aac0b4801b0076001c1bf879d0f36263c4e3875b00be220c13a809b011e0e0433185c7054e1ac201dc0131416029c05e801b02d237d40118eab012a00a4008822103d61e743cd89c70eb6016c13a402d800200b401d813080ab01b4447403b805a000401d807680930d3c2c68f988077240c042802d800200ec016804880a320ac12c880c809b38bc11e402d8076000401680fe809720a4121885e8083398c415402d96d6013401f80410096001c01d8227000208c448180cd148e02bc0a2805100aa01740388f9d005a03cc312407187f6168c1b4834901a101761c78395070e03aa02ac0ef1b0a035a01fc01303ae00fc30b404d80760004024803b000203fc01d80af05f2012c003822700e22dac46b88fb118e17041d98192809700ec000804b0091007602e801c80970004118803b009601340578013028a3482025c01312da36ec16180d5015d00ee000803b0e162dac00980230096240c0708013002a008c0258007032a089c17f888b11f6231c45a8eb50b8211cc16680bf0f521e7415384d70efa05aa025c0c300772dac009803b044e240c0ec804b00f2015414d879d131e08ac0d38099121101560098165188d012e00980150076240c0ec8215015e06541748001016e008c038825b0e2e2dac11382ff01e607ac3ce898f00be271c3be822b00aa235c47d88c7116a0df419883810d6100ee009890300960b5c62382c903b202bc113800104620e940608b4d071a02c40598da10086139c0fc8e39007601ec10682ff053202fc0cf40c3815e000438580c1813a004a05fc6030f5e1892030c34d04c60182046c2b9011902b60be8243048102ae12082450295027e04f80e6815305f412c814a8127045411f833a8117078c11f8240811327c411780f080ef0a24450406f9bbe117419d806d84aa20aa032c1e304aa05f2031c1cf0025016641982591029015e40b824510d5012641e8259103d01164308245101900f6418824310cd00ce4188259102500be0098487071a33d41ec8312800b37d402b400180020364002400f802600a4207818b1402025468b400596d6000600282df000a0124019860303c2003c014803d005e1e744e380390c9a000201ec013009200cc30181e1007a01143018661001e0014023c64d1609011600a801303c2003c00280490066180c2df80251f6e19344368f9d110a226c0f68e9b0c4d003e00280490066180c0f0800f005e1e744e38193118e13d464f40398266197a007c90900660014022860303c201240078f9d0072189a007c0130b4a08840bf8b0d012602240074045800a13d40098603006601240f085bf1f6e3e7431387a70d7e001479f403d8f6627c431386291f3a0884049400f80c60842002c67d000a0124019860303c200bc3ce89c7001e00a4326800100d900de03780c501e50006009801500521cbc4e3898f0c0616fc2e3888506323edc03b8663038e0a9c45787d9106e230446e86cb081232743c98a5f0daa0002007c1e10c0600cc0248005005e1e744e3800f0b7e197c5fd8192805f004c313858b0bd63e7200bc0130b4a094a000c00102be005a007c013001e180c019804903c23edc7ce80450c4d003e0098603006601240f08fb71f3a189c0078005032600b63ce89c7131e231c64f829900c9003e009800505d2078402480330c0605a472e89ed0f3a1e944c789c70eee02bc014809b0116198c2df81c71f6e00bc153864d11d6171c00788af033620da007c7d91712088a002c67d002600dc0f080050b7e00cc024850d1f3a180c02980930c561e744e381390cc212e414c800f00ce335a007c013006601240f0850d1f3a09a401b8053001e193401e80570c06024c315879d138e00142df86610272132c26488190f4a1b844f287a30d76149417483bb008e0a9435a86ef0276330c06088a5005a20b2023c0150c0621dc41280db1dd9003e0098005009200dc02981e10a1a09a4007801300663e74301804903c2024c31580458f36) (ReplayFast.packedGroup 5 0xb4003800100062d2c16c80a90c0600a411880330cfe00645a6800903ae0b3c7ce80430c4a051c3ce879b138e1d6c0d980170532052200cc013002a0004118802d000e000c5a5800d005202a401984bf0cfe3584301805100fa0bd418a80170eba1b444c789c70f4a1074593823d065216fc01280e48013004c0008003000e08c45a5800d015200cc33f8b4d0012075c00e801b002e1b443d2804c802f004c0008007000600cc0168b4b1416025401483b5077e0964416400d805a001c000800316960b64013800d0002001c0018059015200b40148033059e0722006c02d000e00040018b4b05b2009c0008007000601640168b4b015200a41188033097e1ea400d82f5046a0032001c013000e00b401480010462005c001817d015a282c09f8073012a049407e83b50da21e9400c81230b3e05a411c80871c1e008200cc17d01d205a42cd82388007004c00b8007005a00a40008231004600c4001804100961024262847300321a640a28f9d0cfa2b640158329053225c4188857c8033004c0008007004600c40208003009611cc0168029098a10245ff8603016e0ba401e867f1f3a04dc56c83f7005e00ac26187a5003217241538777044500c60118017000e00b409f8073003605a40188f9d06fe1e743cd898f138e1d6c0694031802e291c6f180071c5e001c016813f02d2005c039801b00460dfc3ce879b131e271c3ad864d017623aa015c60313960dfa011c013002e001c0168029000208c404380e900a6013c7078021007a012c1dd8243105a140412440218026021c5058d61007e031c73c834d00420f3c193857f0321005e0098007005a00a4000822b0046059c0568a0b027e005c04a80a7024a0aa407e83b50da21e940b486248047001c01680290002008c015813f0202010402584c508e61ea47b4402b8026008c05b82e90056000c018402b802600b40148023013602dc00382e91416029c00d816900620a5c16a879d138e02d2011c013000e00b400b800301ba004c003802d002e000c0718001009608ac014803d0cfe12fc23c81eb0f3a271c326812c802f02e40094007800200ec0038023002e015a011c02d0052000401d8007015600ac02284c5197e1ea403c8db0800f016c00380171569001e02d8017053e004c011802d0056016c0bf805f00ba031401b800700520dfc3ce89c700c20ca42be85bf020a197a030c31506da22fa02fc01302fe008c2c580cb1d550176009802d005200ac04d80231cba05a402d817f016e001c174802f06fe16fc2e385c90f3a1e942be898f138e1ddc194807f0cc60a64153862300ce32743e288bb1cde088a02dc02d01b2)) (q (ReplayFast.packedGroup 4 0xa4000822b000a24840328257000e015426283750f6627c416a82cd00de025c74282551051001e009800505f20004001892100ca08c40438a0f18721f540ba8d2b05a6354c07d800304ae08ac0168029014a006c7c840058456000c0168029000200140458009011a095c14785c1001a001c01c8e850f6608fc4f88861059a217a006c013000a002400080030116023414785c1013a0004001808b045600b401482fd023602243d940098002000c002808b045600b4014825700920a3c2e08009018200e43d989f103d6024c26d89251131002600980010006022c016802901060af401740058026000c0168011000a0274097800901e6095c14d879b0eb6001c07e800f1569001e001825705361e744e3822b005a00a45ff8375000e0b2a004c013005a09bc55a8013000600b4002825704de0a1c04e822b00520024312879d138e0dd401c84c5040900260028013013a04bc016826f145d001e1b18110800b08ac001802d00520bf40028007062e1e744c789c7014a027a003c00505fe000c17e822b005a00a4031801b0c4a1e744e3864d014a067a002c01300060bf4115802d0052025c1378083003608dc1bf879d138e029455a4003802600b40008231000e000c5a58d61001a00240028017052a3b6c0c84017803e028a004c013001a) (q (ReplayFast.packedGroup 3 0x4003800304ae0024118802d000a2484006806f0052019402a84c5008e00aa006cb470025002600a80130002000c003806512420014016823100ea03a40488c390232009422b829905fa066405f400780260014001802d005200040bf82210192095c003808b0252048c1e4824f081211cc2cc80670305001e009800304ae0014064822102fe00040048007001a003c2cc885f047e2232007c013005a00a42628001046200ac1bf82990f3a084c4c78404801b001c001800108e63a1411f885e8013004c0018257000a0324110802d00523b740ec82e105323aac06f80350055001e0018ba9000100160098003005a) (ReplayFast.packedGroup 2 0x6000413840038c9a002c000c0010ca2242432a80018002000c002802d0c9a0bb2002c0150026000c0168029000208c4002800712420194301800900aa1314006806f04ae003c2c583231c5e166c012882700720a743d981a30ea6019c10681e90c9a30941948176801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h23 h55 h56 h122 h123 h125
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u8 := (R u23 (R u7 Z286 7) 23)
  have u3 := (R u23 (R u7 Z293 7) 23)
  have u15 := (R u23 (R u7 Z295 7) 23)
  have u39 := (R u23 (R u7 Z297 7) 23)
  have u87 := (R u23 Z1110 23)
  have u24 := (R u55 (R u23 (R u7 Z1120 7) 23) 55)
  have u21 := (R u55 (R u23 (R u7 Z1126 7) 23) 55)
  have u19 := (R u55 (R u23 (R u7 Z1129 7) 23) 55)
  have u31 := (R u55 (R u23 (R u7 Z1130 7) 23) 55)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u56 (R u55 (R u23 Z2810 23) 55) 56)
  have u51 := (R u56 (R u55 (R u23 Z2813 23) 55) 56)
  have u63 := (R u56 (R u55 (R u23 Z2815 23) 55) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4015,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1293,(R Z2060 u120 120),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z457,Z4083,Z457,Z457⟩,Z1420,Z2250,Z3277⟩,⟨⟨(R u6 Z648 6),(R Z4156 u51 51),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1630,Z2383,Z3564⟩,⟨Z889,Z1821,(R (R (R Z2641 u113 113) u119 119) u123 123),Z3780⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4032,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1353,Z2140,Z3058⟩,⟨⟨Z504,(R Z4101 u63 63),Z504,Z504⟩,Z1487,Z2266,Z3309⟩,⟨(R u71 Z721 71),(R u65 Z1670 65),Z2432,Z3613⟩,⟨(R Z977 u24 24),Z1850,Z2675,Z3861⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4049,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1383,Z2193,(R Z3103 u123 123)⟩,⟨⟨Z553,(R Z4118 u53 53),Z553,Z553⟩,Z1513,Z2333,Z3341⟩,⟨Z775,Z1722,Z2475,Z3654⟩,⟨Z1057,(R u6 Z1918 6),(R u56 Z2764 56),Z3911⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4066,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1404,Z2228,(R Z3180 u61 61)⟩,⟨⟨Z590,Z4137,Z590,Z590⟩,Z1579,Z2360,Z3437⟩,⟨Z847,Z1773,Z2548,Z3721⟩,⟨(R (R Z1212 u87 87) u120 120),(R u71 Z1988 71),(R Z2801 u120 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4019,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1312,(R u57 Z2070 57),(R u57 Z2950 57)⟩,⟨⟨Z466,Z4088,Z466,Z466⟩,Z1426,Z2254,(R u56 Z3281 56)⟩,⟨⟨(R u70 Z661 70),(R (R Z4161 u53 53) u63 63),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1635,Z2414,Z3570⟩,⟨Z928,Z1828,(R (R (R Z2646 u113 113) u119 119) u123 123),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4036,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1371 u89 89) u123 123),Z2156,Z3075⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,Z1492,Z2271,(R Z3316 u120 120)⟩,⟨(R u71 Z729 71),Z1693,Z2437,Z3617⟩,⟨Z981,Z1879,Z2682,Z3866⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4053,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1387,Z2205,(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z560,Z4123,Z560,Z560⟩,Z1522,Z2337,Z3373⟩,⟨Z787,Z1731,Z2479,Z3661⟩,⟨(R u70 Z1086 70),(R u6 Z1925 6),(R u56 Z2768 56),Z3919⟩⟩,⟨⟨⟨Z424,Z4070,Z424,Z424⟩,Z1408,Z2232,Z3184⟩,⟨⟨Z607,(R Z4141 u51 51),Z607,Z607⟩,Z1587,Z2367,Z3446⟩,⟨Z863,Z1778,Z2564,Z3735⟩,⟨(R u57 Z1225 57),(R u71 Z1999 71),(R u56 (R u55 Z2865 55) 56),Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2078 57),(R u57 Z2954 57)⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R (R Z1451 u31 31) u61 61),Z2258,Z3291⟩,⟨(R u70 Z670 70),Z1639,Z2419,Z3577⟩,⟨(R Z947 u87 87),Z1837,(R u56 Z2660 56),Z3831⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4040,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,Z1375,(R (R Z2166 u105 105) u122 122),Z3095⟩,⟨⟨Z521,Z4110,Z521,Z521⟩,Z1499,(R Z2297 u61 61),Z3320⟩,⟨Z739,Z1705,Z2458,Z3632⟩,⟨Z992,Z1889,Z2689,Z3875⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4057 u51 51),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1391,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3144 121) 125)⟩,⟨⟨Z568,(R Z4127 u53 53),Z568,Z568⟩,Z1531,Z2342,Z3380⟩,⟨Z792,Z1742,Z2485,Z3708⟩,⟨(R u70 Z1095 70),(R u70 Z1941 70),Z2784,Z3924⟩⟩,⟨⟨⟨Z437,Z4075,Z437,Z437⟩,Z1412,Z2236,(R u125 Z3240 125)⟩,⟨⟨(R Z628 u69 69),(R Z4146 u63 63),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1613 u24 24),Z2372,Z3491⟩,⟨Z873,Z1786,Z2580,Z3759⟩,⟨Z1269,Z2022,(R u57 Z2917 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4027 u53 53),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1344 u19 19) u31 31),Z2126,(R u57 Z3003 57)⟩,⟨⟨Z490,(R Z4096 u51 51),Z490,Z490⟩,Z1481,Z2262,Z3300⟩,⟨(R u70 Z677 70),(R u1 Z1649 1),Z2427,Z3589⟩,⟨(R (R Z973 u19 19) u24 24),Z1846,(R u56 Z2664 56),Z3854⟩⟩,⟨⟨⟨Z189,Z4045,Z189,Z189⟩,Z1379,Z2170,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z529,Z4114,Z529,Z529⟩,Z1508,Z2329,Z3333⟩,⟨(R (R Z760 u8 8) u15 15),Z1716,Z2463,Z3644⟩,⟨Z1003,(R Z1902 u69 69),(R Z2698 u120 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4062 u63 63),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1395,Z2224,(R u125 Z3155 125)⟩,⟨⟨Z577,Z4132,Z577,Z577⟩,Z1567,Z2348,Z3424⟩,⟨(R u65 Z824 65),Z1746,(R u57 Z2497 57),Z3715⟩,⟨(R u70 Z1102 70),(R u70 Z1949 70),Z2788,(R Z3929 u53 53)⟩⟩,⟨⟨⟨Z450,Z4079,Z450,Z450⟩,Z1416,Z2240,(R (R Z3262 u119 119) u123 123)⟩,⟨⟨(R u6 Z638 6),Z4151,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1621,Z2378,Z3512⟩,⟨Z880,Z1798,(R (R Z2589 u113 113) u122 122),Z3763⟩,⟨Z1283,Z2038,(R u57 Z2922 57),(R Z3978 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4016,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1294,(R Z2061 u120 120),(R u57 Z2947 57)⟩,⟨⟨Z459,(R Z4084 u51 51),Z459,Z459⟩,Z1421,Z2251,(R u56 Z3278 56)⟩,⟨⟨(R u6 Z650 6),(R (R Z4157 u51 51) u63 63),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1631,Z2409,Z3566⟩,⟨Z892,Z1823,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4033,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1356,Z2141,Z3059⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,Z1488,Z2267,(R Z3311 u120 120)⟩,⟨(R u71 Z723 71),(R u65 Z1673 65),Z2433,Z3614⟩,⟨Z978,Z1851,Z2676,Z3862⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4050,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1384,Z2194,(R Z3104 u122 122)⟩,⟨⟨Z554,Z4120,Z554,Z554⟩,Z1518,Z2334,Z3352⟩,⟨Z777,Z1724,Z2476,Z3656⟩,⟨(R u6 Z1074 6),(R u6 Z1920 6),(R u56 Z2765 56),Z3914⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4067,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1405,Z2229,(R Z3181 u61 61)⟩,⟨⟨Z599,Z4138,Z599,Z599⟩,(R Z1581 u87 87),Z2361,Z3439⟩,⟨Z854,Z1774,Z2551,Z3722⟩,⟨(R (R Z1213 u87 87) u120 120),(R u71 Z1991 71),(R Z2802 u120 120),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1317 u89 89) u122 122),(R u57 Z2072 57),(R u57 Z2951 57)⟩,⟨⟨Z468,(R Z4089 u63 63),Z468,Z468⟩,Z1427,Z2255,(R u56 Z3282 56)⟩,⟨⟨(R u70 Z664 70),Z4165,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1636,Z2415,Z3572⟩,⟨Z933,Z1831,Z2647,Z3828⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,(R (R Z1372 u89 89) u123 123),Z2158,Z3076⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,Z1493,Z2274,Z3317⟩,⟨(R u71 Z730 71),Z1695,Z2439,Z3618⟩,⟨Z984,Z1880,Z2683,Z3868⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u87 87),Z4054,(R (R u71 (R Z314 u69 69) 71) u87 87),(R (R u71 (R Z314 u69 69) 71) u87 87)⟩,Z1388,Z2214,(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z563,Z4124,Z563,Z563⟩,Z1523,Z2339,Z3375⟩,⟨Z789,Z1733,Z2482,Z3665⟩,⟨(R u70 Z1089 70),(R u70 Z1935 70),Z2770,Z3920⟩⟩,⟨⟨⟨Z425,(R Z4071 u51 51),Z425,Z425⟩,Z1409,Z2233,(R u125 Z3186 125)⟩,⟨⟨Z612,(R Z4142 u53 53),Z612,Z612⟩,(R (R Z1609 u24 24) u31 31),Z2368,Z3469⟩,⟨Z866,Z1780,Z2565,Z3746⟩,⟨(R u57 Z1226 57),(R u71 Z2002 71),(R u56 (R Z2885 u24 24) 56),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4024,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1321 u122 122),(R u57 Z2081 57),(R u57 Z2955 57)⟩,⟨⟨Z473,Z4093,Z473,Z473⟩,(R (R Z1453 u21 21) u61 61),Z2259,Z3294⟩,⟨(R u70 Z673 70),Z1640,Z2420,Z3578⟩,⟨(R Z950 u87 87),Z1839,Z2661,Z3833⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z4041,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,Z1376,(R (R Z2167 u105 105) u122 122),Z3096⟩,⟨⟨Z522,Z4111,Z522,Z522⟩,Z1500,(R Z2299 u61 61),Z3321⟩,⟨Z751,Z1707,Z2459,Z3635⟩,⟨Z998,Z1890,Z2693,Z3876⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4058 u53 53),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1392,(R Z2221 u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z569,Z4129,Z569,Z569⟩,Z1561,Z2343,Z3403⟩,⟨(R u1 Z800 1),Z1743,Z2486,Z3710⟩,⟨(R u70 Z1097 70),(R u70 Z1944 70),Z2785,Z3925⟩⟩,⟨⟨⟨Z440,(R Z4076 u63 63),Z440,Z440⟩,Z1413,Z2237,(R u125 Z3241 125)⟩,⟨⟨(R Z630 u69 69),(R Z4147 u51 51),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1616,Z2374,Z3495⟩,⟨Z875,Z1789,Z2583,Z3760⟩,⟨Z1275,(R u56 Z2023 56),(R u57 Z2918 57),(R Z3968 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4029,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1345 u31 31),Z2137,(R u57 Z3015 57)⟩,⟨⟨(R (R Z500 u3 3) u15 15),(R Z4097 u53 53),(R (R Z500 u3 3) u15 15),(R (R Z500 u3 3) u15 15)⟩,Z1482,Z2263,Z3302⟩,⟨(R u70 Z679 70),(R u1 Z1650 1),Z2429,Z3591⟩,⟨(R (R Z974 u19 19) u24 24),Z1847,(R u56 Z2665 56),Z3858⟩⟩,⟨⟨⟨Z190,Z4046,Z190,Z190⟩,Z1380,Z2188,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z550,Z4115,Z550,Z550⟩,Z1509,Z2330,Z3335⟩,⟨(R (R Z763 u8 8) u15 15),Z1718,Z2464,Z3651⟩,⟨Z1035,(R Z1903 u69 69),(R Z2699 u120 120),Z3881⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4063,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1396,Z2225,Z3158⟩,⟨⟨Z578,Z4133,Z578,Z578⟩,Z1570,Z2351,Z3432⟩,⟨(R u65 Z830 65),Z1748,Z2541,Z3716⟩,⟨(R u70 Z1103 70),(R u70 Z1950 70),Z2796,(R Z3930 u53 53)⟩⟩,⟨⟨⟨Z451,Z4080,Z451,Z451⟩,Z1417,Z2241,Z3264⟩,⟨⟨(R u6 Z641 6),(R Z4152 u63 63),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1626,Z2379,Z3514⟩,⟨Z882,Z1799,(R (R Z2591 u113 113) u122 122),Z3764⟩,⟨Z1290,Z2039,(R u57 Z2926 57),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1295,(R Z2063 u120 120),(R u57 Z2948 57)⟩,⟨⟨Z460,(R Z4085 u53 53),Z460,Z460⟩,Z1422,Z2252,(R u56 Z3279 56)⟩,⟨⟨(R u6 Z651 6),(R Z4159 u53 53),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1633,Z2410,Z3568⟩,⟨Z894,Z1824,(R (R Z2644 u113 113) u123 123),Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4034,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1365,Z2142,Z3073⟩,⟨⟨Z507,Z4103,Z507,Z507⟩,Z1490,Z2268,(R Z3312 u120 120)⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),Z2435,Z3615⟩,⟨Z979,Z1852,Z2677,Z3863⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4051,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1385,Z2201,(R u125 (R u121 Z3132 121) 125)⟩,⟨⟨Z557,Z4121,Z557,Z557⟩,Z1519,Z2335,Z3353⟩,⟨Z784,Z1727,Z2477,Z3658⟩,⟨(R u6 Z1076 6),(R u6 Z1923 6),(R u56 Z2766 56),Z3917⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4068,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1406,Z2230,(R Z3182 u61 61)⟩,⟨⟨(R (R Z601 u5 5) u15 15),(R Z4139 u63 63),(R (R Z601 u5 5) u15 15),(R (R Z601 u5 5) u15 15)⟩,(R Z1584 u87 87),Z2362,Z3441⟩,⟨Z856,Z1775,Z2562,Z3724⟩,⟨(R u57 Z1220 57),(R u71 Z1993 71),(R Z2803 u120 120),(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1318 u89 89) u122 122),(R u57 Z2074 57),(R u57 Z2952 57)⟩,⟨⟨Z469,Z4090,Z469,Z469⟩,Z1428,Z2256,Z3283⟩,⟨⟨(R u70 Z667 70),(R Z4166 u63 63),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1637,Z2416,Z3574⟩,⟨Z939,Z1833,(R u56 Z2658 56),Z3829⟩⟩,⟨⟨⟨Z161,Z4038,Z161,Z161⟩,(R Z1373 u123 123),Z2161,Z3077⟩,⟨⟨Z516,(R Z4107 u51 51),Z516,Z516⟩,Z1494,Z2275,Z3318⟩,⟨(R u71 Z732 71),Z1701,Z2450,Z3619⟩,⟨Z986,Z1881,Z2687,Z3873⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4055,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1389,(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3142 121) 125)⟩,⟨⟨Z564,Z4125,Z564,Z564⟩,Z1525,Z2340,Z3376⟩,⟨Z790,Z1736,Z2483,Z3670⟩,⟨(R u70 Z1091 70),(R u70 Z1938 70),Z2771,Z3921⟩⟩,⟨⟨⟨Z431,(R Z4072 u53 53),Z431,Z431⟩,Z1410,Z2234,(R u125 Z3187 125)⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,(R Z1610 u31 31),Z2369,Z3470⟩,⟨Z868,Z1783,Z2567,Z3756⟩,⟨(R u57 Z1229 57),(R Z2005 u119 119),(R u57 Z2914 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4025,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1322,(R u57 Z2083 57),(R u57 Z2956 57)⟩,⟨⟨Z474,Z4094,Z474,Z474⟩,(R (R (R Z1454 u21 21) u31 31) u61 61),Z2260,Z3296⟩,⟨(R u70 Z674 70),(R u1 Z1644 1),Z2421,Z3579⟩,⟨Z951,Z1842,Z2662,Z3835⟩⟩,⟨⟨⟨Z187,(R Z4042 u51 51),Z187,Z187⟩,Z1377,(R (R Z2168 u105 105) u122 122),Z3097⟩,⟨⟨Z526,(R Z4112 u63 63),Z526,Z526⟩,Z1502,(R Z2301 u61 61),Z3327⟩,⟨Z752,Z1710,Z2460,Z3641⟩,⟨Z1001,(R Z1900 u69 69),(R Z2695 u120 120),Z3877⟩⟩,⟨⟨⟨Z368,Z4060,Z368,Z368⟩,Z1393,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z574,Z4130,Z574,Z574⟩,Z1564,Z2345,Z3415⟩,⟨(R u1 Z802 1),Z1744,Z2487,Z3712⟩,⟨(R u70 Z1099 70),(R u70 Z1946 70),Z2786,Z3926⟩⟩,⟨⟨⟨Z442,Z4077,Z442,Z442⟩,Z1414,Z2238,Z3247⟩,⟨⟨Z633,(R Z4148 u53 53),Z633,Z633⟩,Z1617,Z2376,Z3509⟩,⟨Z876,Z1794,Z2586,Z3761⟩,⟨Z1277,(R u56 Z2025 56),(R u57 Z2920 57),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4030,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1346 u19 19),Z2138,Z3052⟩,⟨⟨Z501,Z4099,Z501,Z501⟩,Z1485,Z2264,Z3303⟩,⟨(R u71 Z717 71),(R u1 Z1656 1),Z2430,Z3593⟩,⟨(R Z975 u19 19),Z1848,(R u56 Z2666 56),Z3859⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u8 8),(R Z4047 u63 63),(R (R u6 (R Z264 u5 5) 6) u8 8),(R (R u6 (R Z264 u5 5) 6) u8 8)⟩,Z1381,Z2191,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z551,Z4116,Z551,Z551⟩,Z1510,Z2331,Z3337⟩,⟨Z771,Z1720,Z2467,Z3652⟩,⟨Z1037,Z1905,(R (R Z2749 u113 113) u119 119),Z3907⟩⟩,⟨⟨⟨Z391,Z4064,Z391,Z391⟩,Z1402,Z2226,Z3178⟩,⟨⟨Z579,(R Z4134 u51 51),Z579,Z579⟩,Z1572,Z2356,Z3433⟩,⟨(R (R Z840 u89 89) u113 113),(R (R (R Z1769 u3 3) u39 39) u51 51),Z2545,Z3718⟩,⟨Z1105,(R u70 Z1951 70),Z2797,Z3933⟩⟩,⟨⟨⟨Z453,Z4081,Z453,Z453⟩,Z1418,Z2242,(R u56 Z3275 56)⟩,⟨⟨(R u6 Z642 6),(R (R Z4153 u51 51) u53 53),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1628,Z2380,Z3515⟩,⟨Z884,Z1800,(R (R Z2592 u113 113) u122 122),Z3776⟩,⟨Z1291,Z2042,(R u57 Z2927 57),(R Z4006 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4018,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1309,(R u57 Z2067 57),(R u57 Z2949 57)⟩,⟨⟨Z463,Z4087,Z463,Z463⟩,Z1425,Z2253,Z3280⟩,⟨⟨(R u6 Z653 6),(R Z4160 u53 53),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1634,Z2413,Z3569⟩,⟨Z926,Z1825,(R (R Z2645 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4035,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1370 u89 89) u123 123),Z2143,Z3074⟩,⟨⟨Z510,Z4104,Z510,Z510⟩,Z1491,Z2269,(R Z3314 u120 120)⟩,⟨(R u71 Z727 71),(R (R Z1687 u105 105) u113 113),Z2436,Z3616⟩,⟨Z980,(R (R (R Z1875 u5 5) u39 39) u53 53),Z2681,Z3864⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4052,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1386,Z2203,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z559,(R Z4122 u63 63),Z559,Z559⟩,Z1520,Z2336,Z3372⟩,⟨Z786,Z1730,Z2478,Z3660⟩,⟨(R u6 Z1077 6),(R u6 Z1924 6),(R u56 Z2767 56),Z3918⟩⟩,⟨⟨⟨Z421,Z4069,Z421,Z421⟩,Z1407,Z2231,(R Z3183 u61 61)⟩,⟨⟨(R (R Z602 u5 5) u15 15),Z4140,(R (R Z602 u5 5) u15 15),(R (R Z602 u5 5) u15 15)⟩,(R Z1586 u87 87),Z2366,Z3445⟩,⟨Z860,Z1777,Z2563,Z3733⟩,⟨(R u57 Z1223 57),(R u71 Z1997 71),(R Z2805 u120 120),(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4022,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1319 u89 89) u122 122),(R u57 Z2076 57),(R u57 Z2953 57)⟩,⟨⟨Z471,Z4091,Z471,Z471⟩,(R (R (R Z1450 u21 21) u31 31) u61 61),Z2257,(R u56 Z3284 56)⟩,⟨⟨(R u70 Z668 70),(R Z4167 u63 63),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1638,Z2418,Z3575⟩,⟨(R Z945 u87 87),Z1834,(R u56 Z2659 56),Z3830⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u8 8),Z4039,(R (R Z162 u3 3) u8 8),(R (R Z162 u3 3) u8 8)⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2164 u105 105) u122 122),Z3078⟩,⟨⟨Z519,(R Z4108 u53 53),Z519,Z519⟩,Z1497,Z2276,Z3319⟩,⟨Z735,Z1704,Z2456,Z3620⟩,⟨Z990,Z1884,Z2688,Z3874⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4056,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1390,(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3143 121) 125)⟩,⟨⟨Z566,(R Z4126 u51 51),Z566,Z566⟩,Z1526,Z2341,Z3378⟩,⟨Z791,Z1741,Z2484,Z3707⟩,⟨(R u70 Z1093 70),(R u70 Z1940 70),(R Z2778 u53 53),Z3923⟩⟩,⟨⟨⟨Z433,Z4074,Z433,Z433⟩,Z1411,Z2235,(R Z3210 u122 122)⟩,⟨⟨(R Z627 u69 69),Z4145,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1612 u24 24) u31 31),Z2371,Z3472⟩,⟨Z870,Z1784,Z2579,Z3758⟩,⟨(R u57 Z1235 57),Z2011,(R u57 Z2916 57),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4026 u51 51),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1343 u19 19) u31 31),Z2117,(R u57 Z3002 57)⟩,⟨⟨Z484,Z4095,Z484,Z484⟩,(R Z1475 u89 89),Z2261,Z3297⟩,⟨(R u70 Z676 70),(R u1 Z1647 1),Z2425,Z3582⟩,⟨(R (R Z972 u19 19) u24 24),Z1843,Z2663,Z3837⟩⟩,⟨⟨⟨Z188,(R Z4043 u53 53),Z188,Z188⟩,Z1378,(R Z2169 u122 122),Z3098⟩,⟨⟨Z527,Z4113,Z527,Z527⟩,Z1505,(R Z2324 u105 105),Z3331⟩,⟨Z758,Z1715,Z2461,Z3642⟩,⟨Z1002,(R Z1901 u69 69),(R Z2696 u120 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4061,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1394,Z2223,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z576,(R Z4131 u63 63),Z576,Z576⟩,Z1566,Z2346,Z3417⟩,⟨(R u65 Z821 65),Z1745,(R u57 Z2496 57),Z3713⟩,⟨(R u70 Z1100 70),(R u70 Z1947 70),Z2787,(R Z3928 u51 51)⟩⟩,⟨⟨⟨Z446,Z4078,Z446,Z446⟩,Z1415,Z2239,(R u125 Z3253 125)⟩,⟨⟨(R u6 Z635 6),Z4150,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1619,Z2377,Z3510⟩,⟨Z878,Z1795,(R (R Z2588 u113 113) u122 122),Z3762⟩,⟨Z1280,(R u56 Z2028 56),(R u57 Z2921 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4031 u63 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1347 u19 19) u31 31),Z2139,Z3057⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,Z1486,Z2265,Z3306⟩,⟨(R u71 Z720 71),(R u1 Z1659 1),Z2431,Z3602⟩,⟨(R (R Z976 u19 19) u24 24),Z1849,Z2667,Z3860⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4048,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1382,Z2192,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z552,(R Z4117 u51 51),Z552,Z552⟩,Z1512,Z2332,Z3339⟩,⟨Z772,Z1721,Z2469,Z3653⟩,⟨(R (R Z1051 u69 69) u87 87),(R u6 Z1912 6),Z2753,Z3909⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4065,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1403,Z2227,(R Z3179 u61 61)⟩,⟨⟨Z580,(R Z4135 u53 53),Z580,Z580⟩,Z1573,Z2357,Z3434⟩,⟨Z845,(R (R (R Z1772 u3 3) u39 39) u51 51),Z2547,Z3719⟩,⟨Z1200,Z1952,(R Z2800 u120 120),Z3934⟩⟩,⟨⟨⟨Z454,Z4082,Z454,Z454⟩,Z1419,Z2243,Z3276⟩,⟨⟨(R u6 Z647 6),(R Z4155 u51 51),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1629,Z2382,Z3563⟩,⟨Z886,Z1803,Z2630,Z3778⟩,⟨Z1292,Z2048,(R u57 Z2928 57),(R Z4014 u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
