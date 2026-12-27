import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1835506 : Store4 := (node (node (node (node (node (node (lf 1335443) (lf 8389501021) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (lf 119310502125765) (lf 123710025212121)) (node (node (lf 1261056277933662230) (lf 3195179) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 101717107957927) (lf 8781650092566125297862) (lf 131407143526599)) (node (node (lf 106113677910169) (lf 3457387) (lf 106113677910169) (lf 106113677910169)) (lf 9224227824150620029082) (lf 119311441748119) (lf 139104396091627)) (node (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 106115557171377) (lf 8191345281055680184474) (lf 1085498367919390896))) (node (node (node (lf 1695919) (lf 1024097) (lf 1695919) (lf 1695919)) (node (lf 1080969475564880040) (lf 125359358771296) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 7969930299079227113608) (lf 6913040483)) (node (node (lf 7969822186296669536392) (lf 3359035) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558553) (lf 1080987069898670284) (lf 57731139051561)) (node (node (lf 12013854883) (lf 3441021) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 48934106603545) (lf 9298240007368016167084)) (node (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15235342531) (lf 121510733455517) (lf 811059))) (node (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 129207314800843) (lf 1603340847951945826)) (node (node (lf 837756402579759250) (lf 3391829) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 1744981) (lf 15638241449)) (node (node (lf 1026919682362613922) (lf 1785946) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1564735) (lf 123709622493385) (lf 7449927727)) (node (node (lf 1053937981860438178) (lf 117660227125306) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1026937276696404162) (lf 1826911) (lf 974951))) (node (node (node (lf 118208171548823) (lf 3490073) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163571348) (lf 1695823) (lf 1062975421309026468)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (lf 32439015923739) (lf 119311307415701) (lf 131407411962027)) (node (node (lf 127005338427555) (lf 123155503644696) (lf 127005338427555) (lf 127005338427555)) (lf 864796144299327646) (lf 104576584825608357357961290) (lf 62129856913457)) (node (node (lf 3288719399) (lf 131954281152576) (lf 3288719399) (lf 3288719399)) (lf 127007486173379) (lf 122610245099727) (lf 8389615707)))) (node (node (node (node (lf 110512261243017) (lf 139105067049149) (lf 110512261243017) (lf 110512261243017)) (node (lf 106114751783085) (lf 123159664394326) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035271) (lf 123710025113761)) (node (node (lf 119307280507029) (lf 3375413) (lf 119307280507029) (lf 119307280507029)) (lf 101717107859607) (lf 62128917192777) (lf 1044962122311188646)) (node (node (lf 123705863938201) (lf 3391859) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 122609976631495) (lf 130307900350669)) (node (node (lf 128104984289447) (lf 100067638165556) (lf 128104984289447) (lf 128104984289447)) (lf 7121298999747529801888) (lf 9224371956382669815962) (lf 1007733))) (node (node (node (lf 12013707411) (lf 794689) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 138553498501216) (lf 3959857203) (lf 3959857203)) (lf 8560262142083443753096) (lf 15772459235)) (node (node (lf 155035032076315) (lf 3178813) (lf 155035032076315) (lf 155035032076315)) (lf 31339638497305) (lf 6107603027) (lf 128108608659657)) (node (node (lf 8338730055520019054755) (lf 3441023) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557138589) (lf 53332287332425) (lf 9298240007367613317292)) (node (node (lf 163834346455083) (lf 116560447045686) (lf 163834346455083) (lf 163834346455083)) (lf 112713432342723) (lf 139103322218709) (lf 2056403))) (node (node (node (lf 117110136348821) (lf 3162383) (lf 117110136348821) (lf 117110136348821)) (lf 1387172460663054386) (lf 1053962173263995074) (lf 130307766132963)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (lf 12416622745) (lf 12544308438262711230546) (lf 15638012073)) (node (node (lf 30239724216359) (lf 1917034) (lf 30239724216359) (lf 30239724216359)) (lf 4228341815) (lf 119311307448473) (lf 132507192058063)) (node (node (lf 11879686315) (lf 126456320278586) (lf 11879686315) (lf 11879686315)) (lf 47834058006599) (lf 6510338135) (lf 7986798647))) (node (node (node (lf 118209782145171) (lf 3277083) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 6375989319) (lf 61029942616103)) (node (node (lf 10671579287) (lf 3457381) (lf 10671579287) (lf 10671579287)) (lf 105016045559987) (lf 972894631594852500) (lf 9224444023324234498250)) (node (node (lf 1035923583082487970) (lf 131951596797976) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 1581121) (lf 138003676373211) (lf 132507192107241)) (node (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (lf 1035941177416278210) (lf 1008928926708908190) (lf 1007675)))) (node (node (node (node (lf 1417373) (lf 139104999932092) (lf 1417373) (lf 1417373)) (node (lf 132504104607919) (lf 131955757547606) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 123709622460577)) (node (node (lf 101715631349909) (lf 3506485) (lf 101715631349909) (lf 101715631349909)) (lf 828762948696850582) (lf 123709085573321) (lf 62129454243941)) (node (node (lf 1008894837821505688) (lf 3539315) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 68723839311925) (lf 999917878962176198) (lf 139104396091621)) (node (node (lf 101716168319113) (lf 116560312827956) (lf 101716168319113) (lf 101716168319113)) (lf 869299194036617376) (lf 68725718605909) (lf 1007735))) (node (node (node (lf 14161207443) (lf 7584096321) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 138553766936676) (lf 12148170915) (lf 12148170915)) (lf 181426532761675) (lf 15504007363)) (node (node (lf 120407194837147) (lf 3342663) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 14295916739) (lf 132506789404841)) (node (node (lf 125905692565667) (lf 1376296) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 123709622509781) (lf 62129856929871)) (node (node (lf 102815948431523) (lf 125356540198966) (lf 102815948431523) (lf 102815948431523)) (lf 125907840311491) (lf 139103053717709) (lf 1728691))) (node (node (node (lf 954862087519248530) (lf 3326223) (lf 954862087519248530) (lf 954862087519248530)) (lf 101716973740181) (lf 15906480331) (lf 125909316706469)) (node (node (lf 14832378013) (lf 3473751) (lf 14832378013) (lf 14832378013)) (lf 7084382990303170461848) (lf 121510599237843) (lf 109412288176133265261609034)) (node (node (lf 1324114369164197927) (lf 98966247473176) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 106115691405495) (lf 15101272217) (lf 1080995317913796814)) (node (node (lf 11879686309) (lf 109964048269376) (lf 11879686309) (lf 11879686309)) (lf 1468220762757857351) (lf 6376087583) (lf 1900728))) (node (node (node (lf 963870386017198226) (lf 3227943) (lf 963870386017198226) (lf 963870386017198226)) (lf 30239992635415) (lf 14966989007) (lf 108203214755541699262988326)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 52232641470535) (lf 9224435015574619766954)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 4362477601) (lf 121510733373595) (lf 132507192074417)) (node (node (lf 16040468655) (lf 128656283091016) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 6510338141) (lf 16980599019)))) (node (node (node (node (lf 647215) (lf 909375) (lf 647215) (lf 647215)) (node (lf 132504104607913) (lf 126458467762266) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 1013431976714698912)) (node (node (lf 119309428007061) (lf 3424567) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558581) (lf 132506252353741) (lf 62129454243881)) (node (node (lf 11476967587) (lf 3219847) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 999917328870719638) (lf 139104396091565)) (node (node (lf 6789194545579406164104) (lf 125356405981236) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161584323) (lf 139103322218715) (lf 1007715))) (node (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 131957099724906) (lf 12282388627) (lf 12282388627)) (lf 129206375243971) (lf 8634112179769926238370)) (node (node (lf 102815008776339) (lf 3490121) (lf 102815008776339) (lf 102815008776339)) (lf 12953526455) (lf 14430134419) (lf 16175145189)) (node (node (lf 125906229469349) (lf 1572928) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 123709622509769) (lf 61030076833839)) (node (node (lf 129204361715875) (lf 138550679928886) (lf 129204361715875) (lf 129204361715875)) (lf 125908377215173) (lf 9298167940976811344028) (lf 8389566517))) (node (node (node (lf 47832447000599) (lf 3277079) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447573) (lf 14832738501) (lf 130307497435301)) (node (node (lf 8117414157133615939732) (lf 3391835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 121510330785941) (lf 131407546245323)) (node (node (lf 100617059377319) (lf 109961363914776) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372703) (lf 52233044189259) (lf 1076488969238724782)) (node (node (lf 15906218149) (lf 123158187999296) (lf 15906218149) (lf 15906218149)) (lf 118211393167559) (lf 123710025195727) (lf 15571026104))) (node (node (node (lf 31338296188951) (lf 3457321) (lf 31338296188951) (lf 31338296188951)) (lf 93696104730989123407855638) (lf 16040714443) (lf 128108608643239)) (node (node (lf 53330676293657) (lf 3539303) (lf 53330676293657) (lf 53330676293657)) (lf 105015911211163) (lf 103367511432038939215151126) (lf 68727060930667)) (node (node (lf 1333122667527872550) (lf 117659019165736) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 106115691421857) (lf 122610245001371) (lf 132506789224625)) (node (node (lf 12819226791) (lf 119860995244116) (lf 12819226791) (lf 12819226791)) (lf 1477237858288345158) (lf 53332555735073) (lf 16846250171))))) (node (node (node (node (node (lf 1597587) (lf 114852565098911132447113276) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 131955623329876) (lf 35737416622121) (lf 35737416622121)) (lf 128106595147973) (lf 123710025212065)) (node (node (lf 10330573028833030774806) (lf 3260715) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 101717107957911) (lf 1712209) (lf 131407143297191)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 9224227824150619963546) (lf 122610110881991) (lf 132507057873101)) (node (node (lf 101716168335525) (lf 128654135607336) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171361) (lf 9224371956933029675162) (lf 1085498367650955440))) (node (node (node (lf 13825851550) (lf 1024065) (lf 13825851550) (lf 13825851550)) (node (lf 1080969475564863656) (lf 126458870415456) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 8560226109437932765320) (lf 7181475939)) (node (node (lf 7969822190145161576584) (lf 3391803) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772715033) (lf 1080987069898653896) (lf 62129453998121)) (node (node (lf 15235080355) (lf 3359103) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 53332287348809) (lf 8855504637150434525356)) (node (node (lf 8560118009301034107016) (lf 102266795671606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161633475) (lf 139103053766861) (lf 679987))) (node (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674337476658) (lf 129207314768067) (lf 1603345245998456930)) (node (node (lf 981871590655615122) (lf 3424597) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526453) (lf 51133264076883) (lf 128108474212521)) (node (node (lf 1026919682631049378) (lf 1835104) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244535) (lf 15101272277) (lf 132507192090855)) (node (node (lf 1053944579064430763) (lf 119859250413626) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026937276964839618) (lf 53332690034775) (lf 974935))) (node (node (node (lf 118209782161559) (lf 3522841) (lf 118209782161559) (lf 118209782161559)) (lf 828761849185206420) (lf 5436465227) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 3375461) (lf 10805829783) (lf 10805829783)) (lf 67623924883483) (lf 121510330671253) (lf 138004750229675)) (node (node (lf 127005875298467) (lf 125354526933016) (lf 127005875298467) (lf 127005875298467)) (lf 864796144299262110) (lf 104576584825608357357961242) (lf 7584210993)) (node (node (lf 7449485359) (lf 138551351017536) (lf 7449485359) (lf 7449485359)) (lf 127008023044291) (lf 122610245099679) (lf 8389615675)))) (node (node (node (node (lf 11275534473) (lf 139104127525053) (lf 11275534473) (lf 11275534473)) (node (lf 132503030849709) (lf 125358687682646) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906183) (lf 123709890961617)) (node (node (lf 101715631349911) (lf 3391797) (lf 101715631349911) (lf 101715631349911)) (lf 105015642841239) (lf 1513271053890756686) (lf 1071984270166769830)) (node (node (lf 123708011454621) (lf 3424627) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 122609976631447) (lf 130307900350637)) (node (node (lf 128104447402121) (lf 102266661453876) (lf 128104447402121) (lf 128104447402121)) (lf 869299194305118384) (lf 1810525) (lf 958563))) (node (node (node (lf 14161191059) (lf 8389533793) (lf 14161191059) (lf 14161191059)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (lf 1663051) (lf 15369789635)) (node (node (lf 155037179559963) (lf 3408193) (lf 155037179559963) (lf 155037179559963)) (lf 35737953443865) (lf 6107619411) (lf 128108608659625)) (node (node (lf 99517145063587) (lf 3473791) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 53332287332377) (lf 1957999)) (node (node (lf 96218878664867) (lf 117659958689846) (lf 96218878664867) (lf 96218878664867)) (lf 117111478853827) (lf 123709890928797) (lf 2056371))) (node (node (node (lf 810733705035423890) (lf 3211535) (lf 810733705035423890) (lf 810733705035423890)) (lf 1387172460931489842) (lf 14027432139) (lf 128108474425541)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (lf 12953526441) (lf 1531287650886656082) (lf 8855486620552901755048)) (node (node (lf 56628003282983) (lf 1966192) (lf 56628003282983) (lf 56628003282983)) (lf 4228341807) (lf 14564368537) (lf 132507192058031)) (node (node (lf 11611234469) (lf 128655343566906) (lf 11611234469) (lf 11611234469)) (lf 56630151028807) (lf 52232909938767) (lf 7986667575))) (node (node (node (lf 118209782210711) (lf 3178785) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930775) (lf 7449862223) (lf 65427989127207)) (node (node (lf 12819095707) (lf 3506533) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 990909030104334484) (lf 9224444023324234498218)) (node (node (lf 1035927981128999074) (lf 138548666662936) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 35738356162593) (lf 122610379350171) (lf 132507192107217)) (node (node (lf 11879702699) (lf 123158724870216) (lf 11879702699) (lf 11879702699)) (lf 1035945575462789314) (lf 1008928926440472734) (lf 8255266907)))) (node (node (node (node (lf 1679517) (lf 1139548160517701820) (lf 1679517) (lf 1679517)) (node (lf 106114751766697) (lf 138552827412566) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 1013431976714764496)) (node (node (lf 119307817394325) (lf 3522869) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552431766) (lf 132505178595529) (lf 57731273498697)) (node (node (lf 1008911880453079196) (lf 3252619) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 1423205656265465914) (lf 999917878962176150) (lf 132507057823949)) (node (node (lf 128105521160357) (lf 117659824472116) (lf 128105521160357) (lf 128105521160357)) (lf 869298094524989600) (lf 68725987057749) (lf 974947))) (node (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 128658296356966) (lf 12148170899) (lf 12148170899)) (lf 113813212455107) (lf 15504007331)) (node (node (lf 102814874558611) (lf 3375433) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 14295916691) (lf 15638257865)) (node (node (lf 125906229436579) (lf 1474612) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 119311441764553) (lf 7584211047)) (node (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 125908377182403) (lf 139103053717661) (lf 137454121795762))) (node (node (node (lf 954862087519273109) (lf 3162391) (lf 954862087519273109) (lf 954862087519273109)) (lf 103915996995749) (lf 14027432133) (lf 130307766132933)) (node (node (lf 12684861589) (lf 3490135) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 119311307530437) (lf 109412288176133265261609002)) (node (node (lf 96218610196643) (lf 100065759117336) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 14564270233) (lf 1080995317913796782)) (node (node (lf 12685025453) (lf 116561118134336) (lf 12685025453) (lf 12685025453)) (lf 1468229559387799623) (lf 6376054815) (lf 1769656))) (node (node (node (lf 963870386419859607) (lf 3260711) (lf 963870386419859607) (lf 963870386419859607)) (lf 34638307581975) (lf 16040730831) (lf 108203214782563847118569510)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 52232641470487) (lf 9224444022773874507946)) (node (node (lf 57727649128487) (lf 105564391079976) (lf 57727649128487) (lf 57727649128487)) (lf 96716463925156082222497824) (lf 122610245066955) (lf 132507057856721)) (node (node (lf 11745452199) (lf 131954818023496) (lf 11745452199) (lf 11745452199)) (lf 12101532535098593321030) (lf 6510338129) (lf 16980599003)))) (node (node (node (node (lf 148439304618014) (lf 778303) (lf 148439304618014) (lf 148439304618014)) (node (lf 864788446912544936) (lf 128657491050586) (lf 864788446912544936) (lf 864788446912544936)) (lf 128107668971721) (lf 1013431976446263456)) (node (node (lf 101715631349897) (lf 3473719) (lf 101715631349897) (lf 101715631349897)) (lf 31339772813353) (lf 132506252353737) (lf 57731273269289)) (node (node (lf 12013838499) (lf 3375485) (lf 12013838499) (lf 12013838499)) (lf 139101174472891) (lf 1777753) (lf 139104127590605)) (node (node (lf 8560118009301034123428) (lf 126455917625396) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15235326147) (lf 123709890977949) (lf 1007699))) (node (node (node (lf 117108257235091) (lf 3350935) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824099) (lf 138554169589866) (lf 12550824099) (lf 12550824099)) (lf 129207314784459) (lf 1876069)) (node (node (lf 120407194820755) (lf 3195211) (lf 120407194820755) (lf 120407194820755)) (lf 12416639145) (lf 14698569923) (lf 132506789388489)) (node (node (lf 125906229502117) (lf 1638472) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 15101272279) (lf 7449960527)) (node (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (lf 125908377247941) (lf 9298167940976811278492) (lf 7852564565))) (node (node (node (lf 1252047979033116695) (lf 3375385) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 101716973625493) (lf 15906480325) (lf 1062977070778040516)) (node (node (lf 2214846487) (lf 3440987) (lf 2214846487) (lf 2214846487)) (lf 33539064422427) (lf 117112149942421) (lf 131407546245291)) (node (node (lf 127005338443943) (lf 116558433779736) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309487) (lf 52232909905995) (lf 1974385)) (node (node (lf 15906349229) (lf 125357211287616) (lf 15906349229) (lf 15906349229)) (lf 127007486189767) (lf 123710025195679) (lf 2056315))) (node (node (node (lf 48930482233367) (lf 3506473) (lf 48930482233367) (lf 48930482233367)) (lf 93696104703966975552176150) (lf 14966972615) (lf 131407277777095)) (node (node (lf 1297089473536073758) (lf 3359083) (lf 1297089473536073758) (lf 1297089473536073758)) (lf 102816351084699) (lf 103367511405016791359471638) (lf 68726792478821)) (node (node (lf 1333122668064743462) (lf 119858042454056) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 106115691389105) (lf 138003676356763) (lf 1085498367919587536)) (node (node (lf 16040452263) (lf 123159530176596) (lf 16040452263) (lf 16040452263)) (lf 12101532535098593321030) (lf 6510321697) (lf 16846119099))))) (node (node (node (node (node (lf 1597603) (lf 139105067180253) (lf 1597603) (lf 1597603)) (node (lf 62126769446953) (lf 138552693194836) (lf 62126769446953) (lf 62126769446953)) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 1261056277933719577) (lf 3178801) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 105015777091751) (lf 53331750412361) (lf 1071984270166999238)) (node (node (lf 123708011454623) (lf 3482023) (lf 123708011454623) (lf 123708011454623)) (lf 9224218816401005428890) (lf 122610110881943) (lf 132507057873069)) (node (node (lf 128104447402149) (lf 131952670539816) (lf 128104447402149) (lf 128104447402149)) (lf 106115557105825) (lf 9224371956933029609626) (lf 1085497268139327664))) (node (node (node (lf 10134659219) (lf 925793) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 128657893703776) (lf 1466419) (lf 1466419)) (lf 8560262138234951729288) (lf 7181492323)) (node (node (lf 7969822190145161560200) (lf 3440955) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953542185) (lf 1728595) (lf 132506789404901)) (node (node (lf 12013887651) (lf 3383707) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 53332287348761) (lf 9298240007368015970476)) (node (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (lf 15235375299) (lf 139103053766813) (lf 111830139851395718072385586))) (node (node (node (lf 117108525703317) (lf 3547567) (lf 117108525703317) (lf 117108525703317)) (lf 11363716799950966136882) (lf 981897982156300482) (lf 1603345246266892386)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 12544308438262711230546) (lf 16175145161)) (node (node (lf 1026919682631073957) (lf 1867876) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4362592315) (lf 123709622493337) (lf 132507192090831)) (node (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1026937276964864197) (lf 53332690034767) (lf 974903))) (node (node (node (lf 100615985488019) (lf 3162395) (lf 100615985488019) (lf 100615985488019)) (lf 846776247694688404) (lf 5436465223) (lf 1892455)) (node (node (lf 12819112095) (lf 3391845) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550665770) (lf 990910679573217476) (lf 131407411765419)) (node (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 864796144030826654) (lf 104576584825607806998102042) (lf 7584194609)) (node (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (lf 127008023109831) (lf 1008928926708973774) (lf 1007723)))) (node (node (node (node (lf 13423018121) (lf 139105000063196) (lf 13423018121) (lf 13423018121)) (node (lf 106114751783081) (lf 126458199326806) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125705) (lf 123709890961569)) (node (node (lf 119307817394327) (lf 3424565) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552530086) (lf 123709085573325) (lf 1071983720075411622)) (node (node (lf 123708011454617) (lf 3473779) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 118211661586583) (lf 139104127639757)) (node (node (lf 101716705222821) (lf 105565196386356) (lf 101716705222821) (lf 101716705222821)) (lf 869299194305118368) (lf 53332555817045) (lf 958547))) (node (node (node (lf 10403111059) (lf 8389533761) (lf 10403111059) (lf 10403111059)) (node (lf 12282405043) (lf 128658162139236) (lf 12282405043) (lf 12282405043)) (lf 58829979639883) (lf 15369789603)) (node (node (lf 87421711769747) (lf 3547567) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 14430150867) (lf 16175145191)) (node (node (lf 125905424130211) (lf 3506559) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 48933972287513) (lf 62129856929895)) (node (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (lf 125907571876035) (lf 139103322218701) (lf 1859795))) (node (node (node (lf 954848893111279762) (lf 3244303) (lf 954848893111279762) (lf 954848893111279762)) (lf 1387172460931514421) (lf 13758980293) (lf 128108474425509)) (node (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (lf 12953526425) (lf 1531287651155091538) (lf 1925227)) (node (node (lf 56628540153895) (lf 2064508) (lf 56628540153895) (lf 56628540153895)) (lf 4228341791) (lf 15101272265) (lf 131407411994831)) (node (node (lf 12684992683) (lf 131953878499386) (lf 12684992683) (lf 12684992683)) (lf 56630687899719) (lf 6376087639) (lf 15638143161))) (node (node (node (lf 819742003801809042) (lf 3277089) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339772698647) (lf 14027448523) (lf 108203214782563847118798918)) (node (node (lf 14966579355) (lf 3539301) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 990910679573102740) (lf 8781713157805590528170)) (node (node (lf 1035927981531660455) (lf 98967321215016) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 35738221944865) (lf 121510733439179) (lf 132507192107185)) (node (node (lf 11879702695) (lf 125357748158536) (lf 11879702695) (lf 11879702695)) (lf 1035945575865450695) (lf 1004422578034032798) (lf 8255266875)))) (node (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 132503030833321) (lf 123159932829786) (lf 132503030833321) (lf 132503030833321)) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 101715094446217) (lf 3359031) (lf 101715094446217) (lf 101715094446217)) (lf 855784546461073558) (lf 132506252353743) (lf 57731273498665)) (node (node (lf 1008911880453062808) (lf 3449251) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557187765) (lf 972895731106496662) (lf 132507057823917)) (node (node (lf 101716705222793) (lf 119858847760436) (lf 101716705222793) (lf 101716705222793)) (lf 13356277955) (lf 123709890978005) (lf 974931))) (node (node (node (lf 14161240211) (lf 3219847) (lf 14161240211) (lf 14161240211)) (node (lf 12550856883) (lf 131956831289446) (lf 12550856883) (lf 12550856883)) (lf 120410416455883) (lf 15772442819)) (node (node (lf 120407060603027) (lf 3408201) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 14698602707) (lf 15638257833)) (node (node (lf 99517413531813) (lf 1490998) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 14564384981) (lf 7449960551)) (node (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 117111747322053) (lf 9298167940976811344076) (lf 8389566565))) (node (node (node (lf 1237015) (lf 3211543) (lf 1237015) (lf 1237015)) (lf 103915996995733) (lf 14832771277) (lf 130307766132901)) (node (node (lf 14832345237) (lf 3539287) (lf 14832345237) (lf 14832345237)) (lf 34638710399019) (lf 119311307530389) (lf 131407546245347)) (node (node (lf 100616656707747) (lf 102264782405656) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 8265118743802991411352) (lf 1080995317913600174)) (node (node (lf 15906250925) (lf 117660629778496) (lf 15906250925) (lf 15906250925)) (lf 118210990497987) (lf 105784551419033653416149022) (lf 15571026104))) (node (node (node (lf 963870386419851410) (lf 3375401) (lf 963870386419851410) (lf 963870386419851410)) (lf 65424633159703) (lf 13893198023) (lf 108203214782563297027211302)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276715) (lf 47834326425623) (lf 1941613)) (node (node (lf 1333096279248805926) (lf 109962437656616) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 106115691421881) (lf 122610245066907) (lf 132507057856689)) (node (node (lf 12819226795) (lf 138551887888456) (lf 12819226795) (lf 12819226795)) (lf 1477229061658452038) (lf 6510338081) (lf 16980598971)))) (node (node (node (node (lf 1433759) (lf 14093861976347205419070) (lf 1433759) (lf 1433759)) (node (lf 1080961229026328744) (lf 131956025983066) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 119311039013001) (lf 1013430876934635680)) (node (node (lf 6789122479188201341064) (lf 3506487) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772813337) (lf 1008921229322191048) (lf 62129454227529)) (node (node (lf 15235063971) (lf 3391869) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 53332287348821) (lf 139104127590573)) (node (node (lf 8560081976655523119240) (lf 128654940913716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 121510733455565) (lf 1007667))) (node (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 138554572243056) (lf 12550824083) (lf 12550824083)) (lf 120410416439491) (lf 13134604257418583777378)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (lf 12416639129) (lf 14698569875) (lf 132506789388457)) (node (node (lf 810742502202319010) (lf 1736788) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298010295745849426076) (lf 14564384969) (lf 7449960495)) (node (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 954875284611965122) (lf 9298154428528259072156) (lf 7852564533))) (node (node (node (lf 100615582834835) (lf 3408153) (lf 100615582834835) (lf 100615582834835)) (lf 103915996881045) (lf 15906611405) (lf 1062977070778040484)) (node (node (lf 2080595991) (lf 3342687) (lf 2080595991) (lf 2080595991)) (lf 34638576050203) (lf 121510599237829) (lf 130307900334251)) (node (node (lf 127005875314855) (lf 117657945423896) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309471) (lf 52232909905947) (lf 7584211053)) (node (node (lf 8707709976289488486564) (lf 126456722931776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023060679) (lf 123710025162959) (lf 1024123))) (node (node (node (lf 48932092846103) (lf 3522857) (lf 48932092846103) (lf 48932092846103)) (lf 93696104730989123407757334) (lf 16040714439) (lf 131407277777063)) (node (node (lf 106113677910173) (lf 3391851) (lf 106113677910173) (lf 106113677910173)) (lf 7010609527555859234970) (lf 103367511432038939215052822) (lf 68727060930661)) (node (node (lf 10920940896786848227366) (lf 123156577386536) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 106115691389089) (lf 120410684874907) (lf 1085498367919587504)) (node (node (lf 16040583343) (lf 125358553464916) (lf 16040583343) (lf 16040583343)) (lf 1477237858288402505) (lf 6510223393) (lf 1135045110511911098))))) (node (node (node (node (node (lf 13020446866) (lf 139105067180221) (lf 13020446866) (lf 13020446866)) (node (lf 1369155863667154990) (lf 119861129461846) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 119311039013063) (lf 123710025179297)) (node (node (lf 101715094462613) (lf 3260721) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091735) (lf 62127843434569) (lf 1071984270166999206)) (node (node (lf 106113677893785) (lf 3359091) (lf 106113677893785) (lf 106113677893785)) (lf 9224227823600260169882) (lf 119311441649815) (lf 139104127639781)) (node (node (lf 101716705222823) (lf 138549740404776) (lf 101716705222823) (lf 101716705222823)) (lf 106115288670369) (lf 9224362949183415074970) (lf 974965))) (node (node (node (lf 10403094675) (lf 925761) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 131956428636256) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443769480) (lf 15504023779)) (node (node (lf 1269787) (lf 3522875) (lf 1269787) (lf 1269787)) (lf 35737953542169) (lf 5839167571) (lf 15638257893)) (node (node (lf 15235113123) (lf 3408255) (lf 15235113123) (lf 15235113123)) (lf 106115557138605) (lf 48934106505241) (lf 9298226494919463764140)) (node (node (lf 163831125229611) (lf 109963377180726) (lf 163831125229611) (lf 163831125229611)) (lf 8338874188302428700867) (lf 123709890928845) (lf 2056419))) (node (node (node (lf 117110136316053) (lf 3383707) (lf 117110136316053) (lf 117110136316053)) (lf 11363716799950966136882) (lf 1053955576194228418) (lf 1603345246266916965)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (lf 12416622761) (lf 1531274456747122770) (lf 16175145129)) (node (node (lf 1368103) (lf 1884262) (lf 1368103) (lf 1368103)) (lf 4362592311) (lf 14564368585) (lf 132507192090799)) (node (node (lf 97318390292645) (lf 125356808634426) (lf 97318390292645) (lf 97318390292645)) (lf 1630279) (lf 6510338139) (lf 7986798679))) (node (node (node (lf 118208171532435) (lf 3195163) (lf 118208171532435) (lf 118208171532435)) (lf 846777897163456660) (lf 5302214727) (lf 57731273482279)) (node (node (lf 14966595743) (lf 3424613) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665754) (lf 990910679573217428) (lf 129207851638955)) (node (node (lf 819750800968704162) (lf 128653061865496) (lf 819750800968704162) (lf 819750800968704162)) (lf 860289795624386718) (lf 122610379350219) (lf 62129722499121)) (node (node (lf 4228243495) (lf 117661166649416) (lf 4228243495) (lf 4228243495)) (lf 963883583378350274) (lf 1008928926708973726) (lf 1007707)))) (node (node (node (node (lf 13423149193) (lf 139105000063164) (lf 13423149193) (lf 13423149193)) (node (lf 132503030849705) (lf 128657222615126) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147913) (lf 123709890896033)) (node (node (lf 119309428007063) (lf 3473717) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552530070) (lf 132505178595533) (lf 1908841)) (node (node (lf 864779649745649816) (lf 3506547) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723570860085) (lf 122609976533143) (lf 139104127639725)) (node (node (lf 128104984289445) (lf 109963242962996) (lf 128104984289445) (lf 128104984289445)) (lf 869299194305052832) (lf 68725987057755) (lf 958515))) (node (node (node (lf 12013723795) (lf 8389402689) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 131956697071716) (lf 12550840499) (lf 12550840499)) (lf 181425459019851) (lf 15772475619)) (node (node (lf 102815008792731) (lf 3227975) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 14698586323) (lf 132506789404873)) (node (node (lf 99517413499043) (lf 1245208) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 53332287234073) (lf 7584211051)) (node (node (lf 129204361732267) (lf 123157516910646) (lf 129204361732267) (lf 129204361732267)) (lf 117111747289283) (lf 139103322218653) (lf 1859763))) (node (node (node (lf 954862087250813074) (lf 3260687) (lf 954862087250813074) (lf 954862087250813074)) (lf 101716973740197) (lf 14832738507) (lf 130307497681093)) (node (node (lf 12684894365) (lf 3424599) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 1531287651155116117) (lf 61030076801099)) (node (node (lf 1324087980348211239) (lf 92369177608216) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 4228309039) (lf 123709622395033) (lf 131407411994799)) (node (node (lf 15906218155) (lf 138550948364346) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 6376087631) (lf 1900760))) (node (node (node (lf 963857191877664914) (lf 3211559) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307680279) (lf 14027448519) (lf 108203214782563847118798886)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 1761367) (lf 9224444023324234301610)) (node (node (lf 1035927981531652258) (lf 100066832859176) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 4362575905) (lf 121510733439131) (lf 132507192074449)) (node (node (lf 12819243183) (lf 126457259802696) (lf 12819243183) (lf 12819243183)) (lf 1035945575865442498) (lf 1843297) (lf 8255135803)))) (node (node (node (node (lf 13691617436) (lf 909407) (lf 13691617436) (lf 13691617436)) (node (lf 132504104607917) (lf 125358956118106) (lf 132504104607917) (lf 132504104607917)) (lf 119310502109321) (lf 1013431976714764448)) (node (node (lf 119307280490633) (lf 3408183) (lf 119307280490633) (lf 119307280490633)) (lf 1515577) (lf 123709085556937) (lf 62129454243913)) (node (node (lf 11208532131) (lf 3187075) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 999917878962077846) (lf 139104396091597)) (node (node (lf 128104984289417) (lf 123157382692916) (lf 128104984289417) (lf 128104984289417)) (lf 13624713411) (lf 123709890977997) (lf 974899))) (node (node (node (lf 7748434236364146507923) (lf 3252619) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 138553901154406) (lf 12282388643) (lf 12282388643)) (lf 120410282221763) (lf 15772442787)) (node (node (lf 120409073885339) (lf 3457353) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 14430134467) (lf 128108608430249)) (node (node (lf 125905692598437) (lf 1523770) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 119311441764505) (lf 61030076833871)) (node (node (lf 102816082649251) (lf 131953610063926) (lf 102816082649251) (lf 102816082649251)) (lf 125907840344261) (lf 8265136760400524181660) (lf 8389566549))) (node (node (node (lf 47830836387863) (lf 3227927) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 15906513101) (lf 128108474179749)) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (lf 34638710399003) (lf 121510330785989) (lf 138004750246123)) (node (node (lf 127004935774371) (lf 105563317338136) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372719) (lf 1794139) (lf 1080995317645164718)) (node (node (lf 12684992677) (lf 119859653066816) (lf 12684992677) (lf 12684992677)) (lf 127007083520195) (lf 123710025195735) (lf 15571026104))) (node (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (lf 93696104730989123407855654) (lf 14966972619) (lf 128108608643271)) (node (node (lf 1318945) (lf 3506535) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 103367511432038939215151174) (lf 62129722712165)) (node (node (lf 10920940896786848227366) (lf 116559507521576) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 106115691421873) (lf 138003676356811) (lf 132507057660081)) (node (node (lf 16040452267) (lf 117661971955796) (lf 16040452267) (lf 16040452267)) (lf 1477237857751474246) (lf 6510321745) (lf 16846250203)))) (node (node (node (node (lf 1695903) (lf 1024113) (lf 1695903) (lf 1695903)) (node (lf 1080969475564880044) (lf 138553095848026) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 8560262142083443769540) (lf 1859683)) (node (node (lf 7969714099905612644488) (lf 3522871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558569) (lf 1080978823360118984) (lf 62129454227497)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 48934106603593) (lf 9298240007368016167116)) (node (node (lf 8560118005452542083208) (lf 131953475846196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14161600707) (lf 139103053766869) (lf 811091))) (node (node (node (lf 117108525670547) (lf 3449251) (lf 117108525670547) (lf 117108525670547)) (lf 6863008549520194945170) (lf 129206509461699) (lf 13134604257418583777378)) (node (node (lf 120409073868947) (lf 3375445) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 8043744303020015894674) (lf 15638241481)) (node (node (lf 1026915284316102818) (lf 1753174) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 9298023808193998979228) (lf 14564384921) (lf 7449927759)) (node (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026932878649893058) (lf 9298167940976408625308) (lf 7852433461))) (node (node (node (lf 100615985504407) (lf 3473689) (lf 100615985504407) (lf 100615985504407)) (lf 846777897163571364) (lf 8707854109071898132676) (lf 1044961022799544484)) (node (node (lf 6375596059) (lf 3408225) (lf 6375596059) (lf 6375596059)) (lf 67624193450011) (lf 121510599237781) (lf 130307900137643)) (node (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (lf 864796144299327662) (lf 52232909840411) (lf 62129856946257)) (node (node (lf 3288719403) (lf 128655746220096) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 123710025162911) (lf 8389615723))) (node (node (node (lf 10330573028833030774806) (lf 3162411) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 93696104730988573316399126) (lf 16040845519) (lf 128108608413863)) (node (node (lf 123705863954589) (lf 3441003) (lf 123705863954589) (lf 123705863954589)) (lf 9224227824150620029098) (lf 119311441748167) (lf 132507057873125)) (node (node (lf 1333122668064800809) (lf 125355600674856) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 106115691323553) (lf 9224371956933029675210) (lf 8892402629997261095088)) (node (node (lf 8781505959783715651750) (lf 126458065109076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 114912455614661) (lf 106389051217826615441096736) (lf 2072701))))))
set_option maxRecDepth 524288 in
private def p1835506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc185893d127214d4570c2b90fa522be0a38aef126608a42e28ae5108e172c335c34106d60a4c15c89388b8b080407b85c48b97080407b88a105ca1716184836d12720ae41c9448787f211ae16d887a87a724fc0b9814700f601e406e805504e209cc0a68149128e171456f893b07a61e243cc879b08d620f445a848688d7222c46088e50492132c3218933127a251429a86a715da1f54161893887a7080449f894701ee172c00d884b109a20d441b8867115e02a41e983f9116622d4423883d1142222c23582e48b97080407b8465116622d4423883d1142222c2e582e5048624dc4998aed12720c54333c2c30725172e10080f708d70c241b6893907260b0c49982490f7e1ef449e894505c714d4170c6a70f9d0b761fc82db908622e20d3c7070fe2203a0b9c14700f2037402a81e5034e0b7417082db05c605cc2e5814d126a11ac34786670d3619a4335893b15de24cc1218889108e241c49185f5127e207427987a50f7e24f456ec5470f9d11ae49a80dd034e0b6c170807900aa2b821e7c3cf09ee11ac33645cb82e603740f281a705c60b6c17082dd028e01ec03c8055128e2bf449a815110de21c44398835106e20e4433884d10b202ac00d805b0b9612ac570868f15de24cc1218889108e232c48387c315b92c0e27b8b01903a2bfe467891512512b860bf8877107a222c5704afd928e051c03d807901ee015402c8275127e17143478adf12761a8435189451296189c34386890e561d2c1e385f50e92008c4918847111222cc12183f51266121400d8849106622f424580f915f724e457cc2c30fa117d640e85f511f71f3c29d8942890b120c24289430a7621a62ef861a8b8b24fc4a3817f10f6210c45c8adf1276121e23283f900360f4c4268913115d05ce06e81e5034e0b8c16d82e1028e01ec03c805502e621a40558487126a171449f84ab11f61f1c57288471196241c573801b109620d444081a90c4a1e94577893304861efc3de888b127a251441e88b515e62bde49d8af5879a0fe2579c54715d31afc3e74ae78f8e12ac2e583cf09ed2b964448ae184862bbc49948fb895624d40f28147128e05444378871106a20dc440884d0352006c21685cb15de24cc12188891116223c4488847107a210442188cb11f6241c45a88e9118e2b843598add0f0e1e4c32184cb128a24f431383b90d0e196c39586f50da12b7627b83c70d12187c31387a5110f1ef44a245c5926a07940a3805509de016c42a885710b220d441b88391102213443981a90036054421686250e6e2bbc49982431112222c4478891108e20f4420884311ae23bc45a88e9118e2b8429e8887078e19b43c387950c86132c4a2893d077212b42e284e50b161582443c87f0a2a24f425287bf0995121e06e81e5034e0b8416d8869015605cc0a3807b00f2015402c814d090d220e25484ca90ff12b429985148b8b12b42e085c50a2614c44a14487927e251c10081a705c60b6c17080f715be24ec243801b10922134419883710d6221445783d307f222d441e888b048624cc5768ae6890f080407b8465116a20f444582431266121c57681a9127221fc161883310d6221407d8ae5040d121e2168aed12720b0c2438887107221b407d84850b8a0ff4459884711ae17ec3e985610a6a1cc6254893c890f24e416182070e62121c1fe88b3108e23ec3b287d10da21a9c311894490d305cc0f2814700aa21944338869106620d441c884b10aa21bc441801b03522b744998ae915e324d4577c22d05660a42574c88510d601640a6893f128e2ba4576c0f9040a250c4a5853b15d71ab43e74ae9840203dc573c93901f6081c1618ae590560e4c195894c95c70cac4074add828e01ec03c8055048622244458847107a23bc45a8add00b2053449f894715be2b8649d846587f211941fe4adf87ba1acc29e86890f5a1452526c3dd0d6614f45264add80b605443e383cf0c4a1cdc33641a78152069c434890311052b6e114830f04892b66113829b029a09243388ad791122b5649288ee95a7116400b4ad18f76190a567c6210c7d2b362a887d295970c9c00b4ac98fd612a43d24a9d889e2a72563c4ad0a6a144a562c65f0cba116c38a80169587197c32e845b07792b0623e8aac957f11f40114abd837a1bca55dc6230dee1b4a55cc1570d6a1a2255bc1fd156b1d240114ab38e861bca558c6230df61b42557c92511f52ab60fe80229557110c0de800695531144553c1cf002d2a960a38128954711442c34aa191de2a7e4928874953b11444064a9b8f620bc42c14a99835a0c0a54bc62d0f652a5644d8a93920a23d2548c11501e92a3e05f8582951b21044744a8b80b209e2544c79b0f12147c2624a87852e2a160a682769507232c540c847117d29fe330865b0d8204f253ec68f0f9d29ee444824694f3161c53bc4bd14eb12ec0034a738b46005a538c32514b929be1928323002d29b611d8a6b847a001a534c6eb0de6076c228801694cf10ec00b4a658e5a19ba531c63508861bc2530c9251129297e477866c94bb1c3c386801694b708bc18a8300948f1ebc5234a5987ba144252bc7c70cd9295621e83a694a7212c00d4a51907e2482527c39b072e1ba2526c427084a114c2504a4b896e12e40034a4980c61452523c15d0d1129161d984e8948704ac1314a41808e13a251fc0c7002d) (q (ReplayFast.packedGroup 6 0x408b825f04c60ca459c804c96d314ec5b28933045209245b3c88b107a21dc53e817a96cb0acc3e948938576224c4a38b6382ba1ad4148815107c6291a449cb63127203ec2e38b65126608a41248889108e248c40e873f11252d965778b2f02b205541ac8a4b0046118400d8741103a248c42388bf110624f4563853508f614525b1c2bb01f2250c5b0c53b0fa52d7e29d82bb045a2bbc147815902aa2d5e1b18a4b0bbe144a59ac7c516692d5629a87ce966b2d3c4998b3512622d544a38afb04ee1e843d18b5712722d6e1618b5b16bb1a3c3e84b5b82f621dc41e88c111ca132c3218b59927a251429a86a70fa92d5e07c8aed128605d429d887710f620f442188c11172132c49e84ad0a2a0f1c1ee893b0f9e1a3c1fc4afb912a211c43a817502f62bb43478afa96ab2d54242c68f09092d560bd887510ee211c41e889511de230413b87a10f4619c426583c7127a14d42568514966b2d3c4998b35128e2d4e35a8b51858e1f425a7c227049209dc5a5ca6111112cd65a5894301f224e41658b35044a1e84113822b126624dc18a883904be1f4409c86c90d8e251449d8b3d12952cd65a5894304ee2cd444a8535108e24f445f85fb099d2d363f98582969714ec59a87a1044e24cc58b88390d821b1c4a2894b0c862d2639988e50cde2d1e41e88f0966b09dc44a8847111209244998b1710721b24360893b128a188459a4b2f845a0ab414748718bc614620f3c7e9126d053e2578b2e8033015406e807900f600640f38059029e1a3c49a893103cb0aec3e8414f926a13bc498814701ee01dc15d8aef05220a4c49982250f5608d41a0893703ca090c445883d116a21c44a387e9029d2b9e221858890e3054435a8a47078e0f5c437c3f912750796184830f0616253449c87d30fa2203c40883930d92117410980170b5e16cc2aa414f8486222442388a111960b940f2814f10de21c441a883710ce21340558ae700352cbe2ca858291271d0400d4873908a224a0f3c1e7127e006441c893090b30b2c10c81a090731a3c5904275865a005a0f3c93f003224c40a3807901ba015413a893500b6214c42a8859106620d441c886b10ce21cc05480ab029e1fbc0f381e5165e24cc1148afd1112211c45082e5061624e407d848b0d8e2d16412894a9687247c4458248965f08b4157829084eb24fc00c893100f60154138827516421b2436086c70d6a24ec4a2894b128e188459e8943166e1e243cd8913165d2d062658b3f9086231a59ec0f9091224e41fe82cb116a20f44728ad1167724f459cc5350fa52cde29d8b350f7a24cc16387d2966b190c47188e5108e20f448388b50f4a0fe42528b33878e1452598c945165f24f4596c6431657132c594c8e9120a2312593c4cb164b09244638b2391c22242590c8fb12722c7e16587d0963b22d458dc91f11812c6607a8022962f0b1c3ea4b158492190c589ca8d111d23ee07c88fa962314ec3e74913895a14c428985d70fce250245ec925124509364a281738c42190a00cc14700f601e406e805502e205cc126868f0032016449a8aef126622f448987890f361e7412488911086231c265893d091624e407c88af12852c3e3ee894c961b24dc3f1894c922711840a38aef126603dc0538913126e02a411a886705220a5441a82b90682212c49c801b01f207a44a18b0d1246211c444824306120c444a68aa78fea2044182880f0b5e11745534b0d8f8620742e085cd104e208c4a0894b129a166424a861892272bbc49980f70cd608a444488471142122c49c830b068a0b9245ecaef126603dc5858b0d127224dc07c830b0cd608a44a188891122211c42188a1118e0d1417287890f36132c49e88af8a861f3a0a8c239046e001a0a4c01b02a221344898870803309343478173028e01e406e8055127e052449a805b15de215442b8859126620d441b883910ce213443980a9015608a457e87ef1112211c45080190036079c172830b1272122e15c87d080331a3c00c8151090b1a6c49d83d38a7a1f3a0a4c1470d1e01ec03c80f700aa09c413a8273029a05244a38adf12761a8435189451296189c3448687078e0f9439587430e96252401187e50bea248c423888911660fd4242801b109220cc45e848b01f224e41e7c7d10f9e0b0c29a8933127a0dbe3df8248849b05cc0b8814700f601e407b80dd00aa0f4c02c893515de24cc1e7817f10ee20f4445866b126e08d414882b912720dbc121c2430f1e0932335caef126608a4121824906120c2c18787bd127225344a282b916160a443e8802107261eac35c880f0e3a08721e7c935028e07843358791115e05441e7801b109620d44338ae581521fbc055466b828e24d433581e115de24cc57287870f2e1f1c1248151111221bc42388351142219c05485c505c92b960a389350cd607845778933115e05441e7801b109620d443380a90452171457282e50b97211c45043cf95de24cc2308b0b12720db458689370452172c57287990f36211c46588ef079d2c3611a8b070529172e2308b0b12720db41b58aef126608a457289250b9522be437883510ce02a405587ef115d2c2e15c829316130d641ab8022960f0d74582c35b00450f4e0b9814700f2037402a893f07a624d402d8855106a219c05480ab0fde2bbc4998afd111620f443b88af02fd2bf611482490486) (ReplayFast.packedGroup 6 0x24e449a82b9149a0a3c1498933044a08dc435894d0f720924445883d10ee0e443e88201031205d2435c38d07221f4419681ed031208743568168907324e449a80f70bde03ec435883310ca02a441c82b9156e25345ad87b70fa6150c49e4b5b96b62d5c56d8932956f0ae455b87d31266150c114893d0f7e2d7a55bc35706b2008c195822d055a0e4c12f829103a2045c0c0813f043a05a438884950d4a2adc3bd4839927224d415c8a4d071a24cc18482430fa62d6c2a1883896db0cac156838c96bf2d6c124417582ea24c259ac235051d0dc607c894306d2071c02c893501ee01dc02a8b3506e22d7c4a687b70f7224f44998b678a862d925afcb5d12661ef43df8945127a150c2d487cf0c2e187435f86b908e2127c5838013002a1c6c19a881496bb08b457782b303f21f4c3e88543127a1eec4a286a70d8205a4000811704be098c199804c86e303e44a181c700b224d400c807b00f2029c02a8371129a2d5c4998b5b0622090a5adc88b112220f44218877118e2bec49e85430fa61f3c15d868f16b305ec498437180aa0dc45ab89330492090c112822906122a9c49b4b5795de0acc3e987d10a861534347893d1276129c26588c1107a21dc45a817b167b0fe449883cd02ba251a59ac0f91286071c02c893501ee015459a8a4d12661ef43dc87bf128a253449e85430b521f3c30b861d0d7e1ae4238849f07761c6c27287a910192cee1dd8016966b071c053807900f6006402c893501f2250c59a8b379046253259ac055149a24cc1b8824304920c241858225126e2c863fa830086e3224442188c706e224c415d87d30a862c2e49e8afb894e132a1b8c88b107a21dc1b8817495db132c49e4a4d845a0acc14748538f7224ca425c88f02f60d3e420887885a71e944448925120d071e06e80a7127e071c3ed82d306820b7c49b80a910ce20d4425885500b6214c49c87dd0fce1f941a7894d1282252400d831b096a11841808303047a06ec55580230bc61622429c75f05a7071c3ed893f003201e405382d3128603e449c88530fd21f9c3f28937128225241aa8353096a008c48ec5e108821622429c7db0f221e243f487dd126e253452d831b12660c045a7823512690b4e49f80a70fb61f743f3894d128212d42cc85d70b05071e49f80f7014e0154169834110a61d7c49c81c7126e0d2449a82b9165e24cc3df8b3a838f071c49987bd0f721efc4a2894d127a1fd418d88f59022203c2d885b310df1c7400b485385a60d0449f807b00f2037402a875f1272214c49a805b05722cbc42a828f126620d411287b102a20924433888b112202ac41e8843116a231c441893d0a6a1f5428a868f078e0f54437485392720d0400c807b00f203dc06e80a700ee09bc429894706920d3c49b80a9038e21944338933106620d4124886b110a212c44580fb003620f42f7846110ee224c498800b02ea05ec103875b0d46293449d48938d6a2c7a429c939068203dc0538349069e24dc0548865106621ac44280fb10a624c40e389330492222c41e887702ea209410341c7858608bc18a8a5b07120bf412f87f9038e07ac08c81c090a724e407b82cb072208644a587d10d1e1b24360893b128a188459e475f81ba0d141a380a900b6219c48c88548beb16c44064485923e2472169c93f003201e406e805511261e1c3c78485128e1d7c49885f504ee24d402d8855106a219c05482d312720ae442989330f7a1efc5ac485395de2cbc0b2816306b2292c01183e50a2a146429a847f127a1eec4a287618c4e1a9c34242d385a60da407c8aed128605d45ab8877126620f44458afc8beb1d7c4988787112a2264423883f10ea24a40ba817b04021a3c2fa8afb0e561d84499894b0f7a1ee43be89450e22253241cc7bf12791d7e35a8b208e7f25343db893c890b224c3c7878b0f0e24fc00c807b00f2037403b80550cca121449a805b10a6215442b8833106a20dc4358867109a02a4055875f126223d44a180f90b8e24e415c8b6b107224cc39f8afd11f7207445e888891eb14ec5b2893316ce2bf23afc2d3127e1e2c3c382bb0ebe24e407d85c71072118439f8b0b103a05644918023108e0d644448b2f110f2bf4499483980361d0440e8929107e23cc5ae866e8ebf0aec1b480f9128614ec5af87d512661b04443448584ee225442388750ebe24c4242817a8ebf09dc44d884111ea225442388e3116620e433788fb12720b2c3e886c90d821b1c49d894512960ff43af864091f720e407c88fb12861b24360893b166e2512449c93f003201ec03c80dd00aa2cd449a805b10a6215442b8833106a20dc435888510ce213405480ab11261e4c3ca87970f82251c5b1893116da24e415c8b5b126609244458891107a210c43b88c702f6220c347893d16d314d43ea4b6385762d8a449c89312622da44a38b6d127203ec2e38b6f126608a412488891116211c41e892310ee20740ba817b0ec2078c1034b6f95de2cbc0b2816306b2292c011846107ca006c28a8535127a220c45f88c1108e20f44918877103a078c0ba4b6d85a60da407c894316ae24cc1148249111620f443b8aed02e92d5e29d822d15de0acc147816502c62d5a5b4c93100ee19945b4894301f2171c49c8b6b126608a412488891116211c41e892310ee20740ba87330e82081a5b5c2b9045a2bbc59781f902d2))) (q (q (ReplayFast.packedGroup 6 0xdc4498879d0f22053413b8895108e21d45c849138a5e14b44a18913127929461dc865a91531c4c3c248818e2e2dea2e7c297054e0aac499893115de05743e889470d1e1b243e3893b11020f3416ec2dd11ed0b6652888c28153015400c80a900b224d41b982d9052e01dc2e789390ece211c47788a912660aa44988a818f861f44449868f0d921b1c36089471276252c4a283cd0e66237e310866c91531f0c02a822d15de29345b283570fa2220445489470d4e1ab40b1894b104a207c4a1894d03120cac306825f102a22ae0ec813e915319940b48001022e097c131832b0652253402688839042150c4a148818d1e051c0ae86c90d82251c49d8945079a219631086708ecf0a5c03b88b302f224cc15489310c8f21343e8417991c622cc43a822d15de29345b2814706ae1f44347884d126205e442b89470d661a9c356893b128a252c1fe87670c8319043c5864690af19940b48001022e097c1318329009a151c57b484d8d1e224c3648af7128d173e14b82ab12621f443638b3685b3021442f884110f222dc39d89330862217441e888b0b9e24e415c8833126e0b6412487d10fa61efc3de893d128a150c35c8837968a250a419c35116691cf60ae86868e772bbc15981470fa21a3c5c7817b167a24ea2e7c0a700ee208c414894d1286173c49b85ff12660c2c21845ff95de29340a38b5d16ad173e11a8aa706120c84231c43112650dce02c89350a36149c03e893b05af1f4c5b287cf05760ae4499868f0d8a1acc35f89311272252c4a38945040a1ef4310817f0c86071e5c08876835311f43c140ab87ba1a12054c0dd038e09a402d8855106a219c05580a9127e006402a81a906820b5c526893306e610c414b82a912621f443e9868f0d921b1c360853b0a6a24ec4a58945128624f424487bb11062c741fe4431810a090c1fa885c86e7071c0d4851b0fa60ae40efc75f127106a606e81c704d2016c42a883510ce02ac0548857106e213445d893f003206a40ef82970fa614ec29a8943127a163425484c7117e2304423883d11ae248c46f85c70ac217fc41284631296006c218873d0fa2207435687c1128d09c60fc802284d72a0449141df810a217441e888b11822bf44998b650a7614d44a1893d0b1a131a0d4c0dd038e09a402d8855106a219c05580a910ae20dc42688810032146c03e8ae10a3624fc49c8b6512662bf4114830b1112222c423883d1142248c45582e506e6077c00d81a904d6209c3e0894b15d6251a135c5cf0e7620720e3c93f0032037449a81c7127209c4135827304de24e4189808510ba217c41e8841111621e445b83cf0d1e2e3c0bd893b12620ff416586c70fa6252c29d848912850c4e49c851b171a24cc5ac8877107a222c12482430f720b5c0548865106622a41894b598a362e4449d852f12862c443e9868f05962d625c8c7cf171f1a3c3648b58971b0b0c3e94b8b84921f4c161893296fb21fc3e787d3078e0f7434786c90d7e0b0c4a38931128a24cc3de862115b10fd648f888a84e3006402a87c516fa09b41388839010a216c42e885f108e20f442089231116230445b83f496431a3c5908b8987fa19a6244894a8bef132c44184a5128217c62eb851287eb051c5b7893b170e14ec29a8943127a2094263894b0bee17c459083fd07ea207433483c70e561a2c4a34b8796fe1f4c49e82c306de24ca5b7c53d16dd2b7e12489329073146c0a38b7f127a14b449d8b0f15be1f5c4a382cb10712dfe56385c10fa61f3c16182cb0d1e2c844998931129605344a386a7128a1ef43aec2491112223c4238841124623a440e875d0c8d2df600c8b7d16fe0a5c15189310fa21f4c449868f0d921b04363853b0a6a251c49d89451296250c49e8b8589121eec5c1c62107fa190c45a8b81923e23925bfc08510b62174423883d112a230413b878f0f46132c49e853516f12df628d807d16f12dee38c801696f31f4c3e782c305961a3c4998931044e05ec13b8b7794c221d2430c8e110c1071e49f8055038e24fc28d8b7596ea24f4296893b0f9e1b1459b4b758a362dc25b9c6c50f9d2dc656384ad0f9e145423d8823104e20a44a6894b12861b1435685a907d20e542724b6f8f9e2c3e0a38adf161d2d7e3db84cc966f209c4a54b218d5a1b1c41c8946961f251c3648839829a24c2267c14d128d0dc63648b16838f24d4150801900aa021442d885d108e20f444a88c106e2071c59b834106d224d405387c504ee08943c787a3044e08ac2658933126e24f43fa8321060a2b1c0fa80f306c9131e263878d099d0dc642d8847112a071c59b80a70f8a0d1c13b8225044e08ac499893706422c820e3c27100f614ec0bac829128501ee42f884110f2217441e888b0fa61f3c03c8931058e1b0449989450f7a092203cc68f029a05fc4a382050d5a252a00cc0dd00aa01e403d8019038e01641b8817488d711ac1a881e688d72c3c3ed81e7046a0c6c1804175927224d407b8839128605d41ab8351126e11ac5adc82112992ade57d87d10fa624f4347854702f624ec49883f9079a224c4a3446b85721f443e9868f031224cc1148ab704921efc3de893d128a151c36086b9127624c44a5848902f611ac1fe4ab78d1e222c41e887702f62094498886b8d8e252a0c4c2b90fa20cac1168aef04be0e4c08b818503a2087435c813e82eb) (ReplayFast.packedGroup 6 0x20cc49b8243010a05e4499822908ca250c2a1893d094e1efc593446585721f4434780f7106624dc23287870f161efc3de893d128a151c35c86c10d4e24ec4a5894709120f341fe88b3116a211c41e88ef111619c40a3866a88cb0ae4419893704521f4434782491112222c4488847107a210c4508877116a231c55b8647028e24c4149817f06821714173417980b6016449a8055003201ec02b8149040624e415c87d10d1e20cc49b8243010a03dc03b8b2f15de08b40bc8357028e211c0c488ef15022534498817b10f6210c45c843190ae251c356836d903e252a121c85d10be20f4420888b10f222dc39d8933045209243e887bf0f7a1a3c49e89450a8e150c35c893b1712250a101c077040603e44a18543127a0db449987bf15f623144638841108623a4448824304920c24188830b044a1e844a689370fea2a9c407881101961bd422e80170c8a1c744a2436d95de17fc0a3894d0f6e2d5a101c08510b6217442f8847107a210446b88c110f222dc39d89330862121c184830b129a24dc3fa88110b16131c49e85430b3e250c4a084ab0b86158a0a4c9350292080c07c894301ee2d9449987d30f9e0b5c15d868f127624c41b6817f10ee21ec41e88431116230445c824307fa0c44241894d0c3a162c2d484c712790db6347836d040a090c4a5888f0d5a1ae44208947128a23a43de8172829324d40a4820395c224e20a4c08510be210445b8879126a1f4c3e782d705761a3c49d893108ca0fe40bd817f04060f340a44487862210c21e7c7af0dd5016e03d8055127e016c24383cf128614ec3f389410be312d42f843cf8f3a1e6c3c485fd0a6a14f449e893b09962304463883d108621744488085049203e4499893905860f3c49a88399066079a2fec79d0f361e242fe808501f224e45c5888f112221044218839118e17ec49e45fd90ba217c41e8841118220e4576405b927e01ec02a805b090f121c49c82730a7a24ec29a893d0a76250c14b87d10d1e17f449982a90f7e24c444986c70d82251c4a5894509122e0a2fec2970fa21a3c243893904e614f449d8535127a14ec4a180770bfa131c460883d116a0ff4244894b0d8e1ab44988b6b054624d22fec58b0b2616344a689410fe60c4a243c2730a7a24ec29a893d0a76250c14b82a1055624d44988b630fa2251c34786c70d82252c5c2894484e70a5c3e9405b927e01ec00c805500b614ec29a853d128624f449d8273068217f424389388bfb17ec46088c7107a210c44883cf126a0ae44198a4d110e24da2fdc4c70b16164c2c6894d12821fcc408880d06120cac197832d0dea24cc00b87bf04861c6c265888f128a1e7c2fbc84111d21912243c34101f20d1c042893510ba293441e8933111623043df82490f46132a1e7c4630fa20f3c161848688c722d443b868f164205ec1fe8931091221aa139c53b128614d449e853d127620a449c827308c617f426388c1118e20f442188b511220ff434787d1079e0ae41618935090f089c49944638b16164c2c6894d12821fcc408830906560c6c4998937048608a444682e7107e2292139c08510ba20f446084c70b16164c2c6894d12821fcc40883090656118a02dc93f00f6015402d8939171a2b844998935044e1f142fd8273090e24f43df82491116224441e884310ba21dc45a88c7010a2e442fb84c71276250c2fc8a7d07f9121e5708935095a2df428a87d30f9e24ec1e382cb0d1e24c4243817a8bf72e344998ae1126a089c3e28b7916fe2e1c49e888b11221efc41e884310ba231c04285f7098e17ec4a1405b80aa006403d893f16e224f441488271286252c3e7868f0d8a1ae449d894500b61eec2fb405b917e2304423883d11ae217445a808507f20ff407b83c70906145c28a861d0b82175c252858b00b520e63e7868f095a14541e38879116e0fe449d82d7171e2dbc49a4835872a0fa23c8c593098d0dce3fb87b283bf089c124407d85661f5203dc37303be1e743c4893f00fa146c02a807b12722b845c589351116244c41e887716b11d7e0bd81c702e519d605f830688d71c4c00b43138656204216fc84510f9077e49f807d0a36015403d8939171a24cc57089350f8a089c0ef827316b221d443b8847107a23bc44583cf17161e2c3df87bd127a251425686a70d7214544a3894b078e1ccc33a41df8a36015403e8b8d12661f14113883916f1037645e88e2815303cc0fc836280f724fc28d805516e9016e2b189408033015400c80a900b6016449a807b014e11ac49c85cf0f3a1e24042885d10be20f4420888b10f222dc124873b126501ee1b9805b862603740548ae510ce20d442a805b127e1f6c3ce87890032029c3af808500f621741a082df107a24dc445824903be24ca3afc79b0f321e2414b82a3053a0a84498893312722e343e885350d1e1b04598407b8f3a1e6c3c4808510ba20f444588c1099624f429a807b171624e203dc79d0f22216c423889500f609da189c07d01ba02a45728867106a215402d893f0f3a015457b893315fa09cc18980a900aa03745728867106a24fc42a805b00fa2bdc499875f15fb1e243c88b4f1227244c49d8b0f0a361f3a57bc055015224fc57e8947122624ec03e851b01ba2b94433883510aa016c3ed80a715ee0d0416f893703bf296c0ef4afd922624ec28d83dd0a2a1f9c25a894095ef)) (q (ReplayFast.packedGroup 6 0x189c09c86ab0cbd231e4638b23048d2fbe37b8be297db016415088cb068e2fae5d6827897d3000400284be97cf08a41234be58612203a5f1c6230c7d2f86395878097bf2edc13c4b89800602fc5c44bdd8f62110c53182fb0b112f6e37e863c97b30ae41c84a9f8f4a05ec54f890697af1d5c3744bd5845e0c025e9c04701492f4615e80a2979f1cb45e6c6250cd92cce02a8b3297970f1c04080550a292f265d487b2912b1ef456747678ece22525e3c6e1060d2f1629f873a97871bd431e4bc195aa22fa5dfc3dd0d6614f42134bbd8a7a1f525ddc14d0cdd2ee61138b47829a1e943378b4712112ede4948899922a22625dac92911e724544794bb38f7609145898ad0925b2d8c4964bb1869220725d7c34110392eb646988e111392eae04c808f006d2ea600080030c712e9e466891f12112e963e38ba3894e0f3441dc83b16e1232e3e588ca840b08140be4ba18f7e2dc2465c05909f1211e45f87cb00b2211c46584f897372e6c1234b9f861209125cec11d0f652e6e2318888973312f406040dd81ba18fa5cbc2bb05212e563d38b9382c61a325c8c1630d112e3e3f9859910212e2e2f686189713111c2c44b878e6a19b216cc2d910052e16159822d04bd2e0e39a866e96ff1ab43e84b7d912a249442d4b7b80b209ea5bcc22704f12dd62e0861896e3129c2644b6f965618f25b5c3cd09ed2d8e59f84c896bb18f459484c4923b1fdc25a891c96b32c4c31f4339872e11341e143378672004419b4b57895e160a5a7cb3d04ea1c5c2fa4b3d9022203c2d98880966b0924125829706120e4a454c49911512cc6017806c964f05740d04275865e09d2590c45708a6196a587c74b02c21a1a585c2b505192bde57b85ad0e36203257bc86f15ed2bf608585af0c2d2bde406880f0b5e09d2578ca9d088921361f2884c95db117400b85af0e4d2b9622c83bc959b12dc1f18ab70d0a14643a5874900d6008a55bc00507c62ad63428aa78d121d2c0b34aa1944214ec5054a81950227ac29d89e6950314f42a68a0894e711641e148c1918229cc4ba869f13d929ce351869d12fd248e3a587829183230451748e991ba1c6c38e88e89227189c32f48ef91ba1c6438b88e99142005c472c32f10212376406880f065a2282467c2a9010923064f986a1130922e645b89ef0d42260245bc6930d2a25d245ac0e301de0e3a450c5a514e5222e23c846d0f05153e2a7861a910f0cac130487d87b61a1243dc7ad09d121e63a58ab490d7034422e8b7a90cf083c3c1485f8f0a215e0f8877a90ab05541484851920a22da426c7490d0921164a486fb128919a60eb80168913187c0a3868684db0b243e8407980f219a43c58787052e006449780550fa21f4c347851b0a96154c2a8853f127a24ec4a1893f0f7e1eec49989450d721a9c4a5894709120f341fe88b3108e23bc338814704da2bc2421c8e30e6620fe4238923103919a600c892f107e19a41394841828e0a42334c68f0a36152c2a985510a7e24f449d8943127e19a457d483f852e1f4241ec53f0fa9093600780a284871a3c35f86b3049901e600c892f048624cc41e87870f161efc3de893d128a152c3e98019125e152c02a82bd059a0b3c49a89391262210449f87cf0d1e1afc35380791276251c43a83cd107d210625687cf0a2a1a3c3538079078e251c43a883f829a211c4778670907b00644978243126620fc49f88430fa21a3c3e9851b0aa61544422893b128619a646088c5107a210445a88e90cd20ff2421c2bd059a0b3c49a89391262089c124888b112220f44218877118e01e43e788458a36152c585483f803224bc29f87d3003224bc29f824312660af416682cf126a24e449882270492222c41e88770f9e01e63478078907305443d946698b9e19a23b3c92511c5191e48a88ce8bf72a840bd42438c8e0064497883912721d9c5c68019125e0b243e880550a96154c2a8893d1276250c12185fa90772a0c27b4463924a232a121c8c1118a20f44208463048624d241cc019125e0b244148acd12851d9e28d873b85921f4a03cc07902f519ae16487d48c8f006449782c9127e17fe29f87d28bfb2b5447145cf8d1e1ab435c824d849a251a2e2c48d08bd062619983310311121e1e6866c88cb18a43d941898e2e005a0a4c22f062a097a03dc8dd00b7006c41d8850803301ec02a805b00b2015c49a8019031224cc0a48297054e0aa42328938829324d40c489330f3a1e2412481491116224441e884310ba231c0428afb127a150c4a180f912720ae441c41898f120acc3ee894d0312173c41c89388313293457781f9028e2d5c4a182431082217c04280f701f2062449c424390f222dc39d401980b6016449a807b00aa006414b85cf1272090c49982a908cb24c43e8884d11261a3c36088b5128e2514218c83d0c421ef447286428487015402d8059126a006414b807b0b9e24e43b388470fa623bc03b8a4d15de08b43e883571502090c4a18431129a0cac0c4825f0c1a045c40a8655115510c602a805b00b224d400c829700f6173c49c8767108e1f4c03b82431286150c49e88ef149a2a043e8868f06ae08b457787b715f6230441e88b50861090e526835906ae08b42f78821129a0cac0c48261019a0442101c30f05cd05e647789251165006603d805500b6016449a801900ae052410189390572) (ReplayFast.packedGroup 6 0x152c6a54d5d8d661f3a6adc7f11a9e16cc2d88a5d04ea203a6acc8d7117e13226abc7ef1281355611488e09aa71f0c4fb4d51857a1f426a7c7f1101a20441978a5c9a9b08dc0b44d4b859a1f4a6a4c8e1124d351e54e83a708b611644064d458dea20326a1c9950b86264a6a0c8c311b52f6e1858bda9a7f1fa43f389c29a7b34f450a85cd141134f62e385c9140d34ee11582769a7306bc3774d3789d20e5428a4d3588e211ec2134d3392e61a7c4f04d31837a1c82697c04906520982696c05909f934ae4da86fb136134a607381109a4f0eec3304d2583ee07ec0944d2382c21a32690c02108ee1bcc56481be9a3f1abc3424d1d8fc61f7c4e54d1b88f611dc1d34d198a4e232a68bc47b07dd2e0e31287c1170534561a283491349344e07680c09a2330a437d863c8df31be451c86fb145d343e00e85ea8bcf18dc11887b28bcb179c00f85e49a1b12c431a87b29a1703c40374d09975a09ea683c0f100e9341631886849a0709841338231027d340667f896f0542253a67fc2ab053e254a37cc6f90dfa28b267ecadb131133ee4af8059135933e667b85bb09c933de27480d509c933d611984b30f6533ce034828e99e308740ea8cef83921baa676c397075e33a2672c00104663392675c013018113d627a827a99d31ba45648728956f046455b4ce78d222602672c04119c7098c13081d7027d337e25784430876159c1df84e4984f1acc3ea4bdb84520a941224ba588860e9a5c4c547159b1afc3ea4ac98dd2073c3794ab7839604f2492c239000d247e3dd8ac892331a5461349158f76337a488c6311599243e3188ab692171edc5ed49098ff62e22481c51f174923be3f988ee8037240c00d48bb923222ea483c9151215238648f890891b3247c46c48a3923e228a46bc925120d22b649288d6914f22b44534863915a218a469c8e111a51e9648887a4921b243c3d2490b92161e92483c9070f49213e48687a48037213c00d4ce188ba005a55ec6370ff22af2564c62315912b663e48ad88e431fe43904bed8f962fb25d9c6a11765309e3de8c2698371eec60d4c238c42308a66fc69316b900d6019803497b71a5c5ed4b89897a2e225d2c7bb17490f3e3fc83ce98af1f2c62b4bdd8fee2f7264ac2cf192931a63488c6899bb1b0458f4c5f846e317a646c2cf1919312e15b8c4a912b1a5444a4b0f8c662c3a56dc7b915b52ace3178ab2957318cc55c4a9b8f562a6a558c7df15612ef635f8bbc82930b0c0a44c7f857e31fa531c7f714c530962268c2499b71b043ea4cd981ae16fc66bc015067d3356220857e99a700340d081a3022e05ba435c86b072533460858392999f11fc2388782999b1df4239878499371fd464d4ccb888218bc3a686e8999320844fd4905872a1a22480c9051201331e00480a4911b245444648fd923e23f2662c0c50719330e2e48ca4998306b40ff4cbf81960c0265ec0ed060132ee24c861890d7203c435881099731c0c3828016996f06d417f4cb587ca1202424c849003532ce0e781c0979b0f345e64cb18b9a12ac27b4caf8f620c0205cc0b9000d32b62c789f8995718443c24ca98efa115c3c14ca781ce0e42652c2270f96016414e827b175a13f2651c38b071a075422e8ca181a2005a64fc10b071d327631089fc879f0f3c17f4c9b8636203a64cc68713fd325e37b8a00992b1b242a987d69927009c06380509923048408f82fe991f1cac1e38684991b00242a980a2991701644ad4c8981c601d2643c1cb05fd32160a3827a990706f417f4c8188fe008a63fc1390291301611e8c0498fb12d43d94c7b81c203140884c79820a02f407a4c77801a068a63ac6c10fa131ce22c83c498e30e441c580cf022131be25589f898db126c3c14bc9876e196a390c30705fe0324534446b8e2a11aa38fc71f002a1c8201ac035179131ae3fb86ea98d318843e087330cdd319e0ae828c98cb08ac1a482e698c71f143e189aa98c31f0c5064c5f82c60a5262ec01300221c8a62dc4af0b3e20445ab8c598afe076c0648a9d002d2fae3c7878d0f0e01645f58c5686c303bc0798ac686bf0d8400e835e972318cc5c84c5780b2149c27d4c5586020bf43fc81f70381314e2d985b1002d31462d685af002d06460c981910851313e009801506693136131825f01a60132625c35900be0a3a624c45709392d763108b5c988f0a7c622c22b068609da621c6c716a1242648487a498831ae44a24b1d898a2c741fc4c3f8f92053460c866c987b14a461dc4a9098930e629e8b72986f1ae43314c35918e1312619c229044e268a618c7bf0f7a27f260ec4ad18392b26564863d151a2432617c4550f01309e6138894985b000c0028bfe9857160c2c283a3088d30a631086231465245e0648586838f071c0bd4849922e2122613cb13048930961cb8446984719b4610c5fd0c79307e0698880974f1e945d384f6983b14d42734c1b898a2ca43214c038f8e300a60cca9504ed305e4908802982b089c5454c13846a0a5252fc92514bd230e48a88c2982308d43d948e7922a239a607c6210d2a190a44fc8ad113d30363738306981700cc0604c098c4e301e11687b297b718845ed4c05805a0c02601c4f70cda300654988d097ff08fc3d94bfd8e561ba25fdc22f17f318a43fc87b297ef1a9c3434bf584661eca5f9c4450de12fc625685109647)))) (q (q (ReplayFast.packedGroup 6 0x2e320bec621029a1f2469d889711362e041a78851152618f40be83fd0cde1bd4100848317c107a60f482489b4b1efc56882490f3e3692772c53f1dc70b3c3e943fb879a1a3c29084a7111e2224448885108c62cfc43083fb16d613244678ee1890617042c580f70c313b7e4698c5694af0f343128a5697371efc25385211736232a76ec52117d93b6e2e68bec9db31f2c5454ed78f5e0a043e686889dab1acc1f34ed38d921f52768c51d094e232c5418d9e9d9f18946014ecd88ee161a670c1d919c12dae3e38b6a94af1cb452b4e458a623912765c70b0e12005a764c04704c13b1e00980110e4d3b163e384fb1d873004338436b829a01643e383cd0d36315c46888d5069e218c44f817d01060dac13e4ec18d8a10a275fc3cd0a4e38bc62b4ebd873e11bc1f74ebb86620ccc00b4ad3901e2034198833315a53ae6407880d0cba035c3344eb386460c947594eb784f23ad644f87a49d67314c00b845b10193ac648b859f1022203419183251d5f116c00b4ead894e148426548c7894e148446384ca9d570e541f74ea989361872753c14d1d4b1a543af4ea3860207341834b498d22188444a814d16913a865ea830503ea32ca74fc1390cb93a7611d800697df1ef43118e4917dd3a6e473888d0c7e3a663d0824499bf1fdc2578e530b2a38142c18cdf0b0d397e2d4880d1022076c72f801708ae184c30e83831d2f039c0874e5f819e034c72f4e958f7612a46eb4e9381a6005a748c44f002d369e3178da69d1f0acc1464e8d91ce2b3a745c7bf061e164461a4e8981d201b2743c6311d0b18cc0034e8382ba0aec0cf4e8189ce13a406b8b3a94cb18945324e7f8caa195c22f4e7d821a029273dc7430d0d39e628a847b106939de2a18ae09ceb1dcc30e4dad8dea1c046d64e738b9a282a738c8d711120922737c217071d39b610b87809cd70aa403c4e698a3601e26fcc22900f301e41248df9125d399e43188d49ccb132c731cb3f1219398615382469cbf16a4276861d0c2e11c422987cf0826127a72ec4a712ed396e0678e5983b60cd272bcc1d09d2169c72ac403072a0efa729c4af0b2a139a16ac8e305aa2abc55d45d58d3e2fba03dc07b0ba9394630b861d08e2127a71dc8f30c8e149c71d4e4f8a9a2ba257bcaf70b5e2392726c5430fa5390e6a785af1c85392e2ef85dd00453926546884e90df1c6c4374e478b52391625684e69c87353c62d8e41865a314262dc7f118b538fe31288e09c7b1bdc31e4a538c4e294a71dc3cd1c7319b43cf84f69c6f1ab43ea4e07846e381a71ac14d1a7538ce1cb8e31889a0efa43dc5470d7e0ee443d865e9c5f22cc1f94e2d895e167c273434d8fe20d32715c553159938a632e86610d7e0ef2713c2a9048d38964db8969143a36645084e238d72276a710c3b909d122ce23188b29c3f129c27b4c278aa6309a5e8c0630a7e2f4252cc53d14b1387668985869c37151c6fa486d90da15fa70cc6ff0cb5385e3308e15956e1bc2709c4bd1c2308e43d94e0f846e383631b87b29c1703b401b486d81da161a00dc01b10d9382622180069c0f057c1464e05818e009c0254e03818e13aa529c6a901550d36383881286970d341a58a529aeb08ac6ba4e0188961272656c593195937fe2a5892e9bfb1ae42454019803202026fdc3b90cc537e64488df790c202026fac3b909c937ce1d984e49b3312d429f8d989be32a4c4274def8c422eca6f6c623133937ae440880e9bd3267c399899a9bcf1fcc408880f0e3a22826f2ca230e6a28922fcca270e5e28920f4c89110c22cfc4478851151a14ac0f488cf0bf20ff26f1c6290cb9378608f81be9bbf370452e88dc9bbb154c5744ddb918e2dc26ecc6231baf235c471863e9bab14fc6b24dd38a3237462f080229b9f0f9401141e98d4213143cf8ad083c7078c0f481769b9b147457d4dcb941e17fc4b34dc98a7a35726e3ca2f0e5e28b26e2c623141d370e16682b912a523763f988dc9b831fcc2d288e4973f2e7c4074dbf92c6282c2ffc2cd0bfd36f64ab853f1ad136ee2a98d5c9b731ae43e84db78c6e06cc6354db5894e13e26d9c0e7071d36c631386a50cb936be02c896a98b31fcc408880d18b2160a6d6cbe31401316e52e880e922f1fcc2cf8811101a076c2578c5b122e1c1c38d80170192034c2c384eb1b5711dc61249178fe6167c408880d03b612bc62d891701a6005c54e8587004e344a48bc1db095e167c3f984e709d6151c22d83bf002e0e5c48b4da9901e075c09e4da78e861a126d2cb411121368e58982488d9f1b3c2b04b25964a367a6d0c9db0d4e27726cfc52b0991221640788110b662972103c885040d367607c80829b372e043214d9980c6144a6cbc30b048d365632f865b03b204f26c9cb2109393646031828e95e31fc43838af11b1f314c4064d8d829a2e0a6c5c9d10572269a578c71d0c521fc440781d7039a198437586f1076611e45784d898c4a35626c3c6290fe21c1c406880f0cb611646c2c0d70b6d360e0b38d81800a045c5614d7f9afe27ec28f89ea9aff147429189e494f7235c53d4d7d879a300a6bdc6b90cb935e61a48a848fb30b343ec4d7785362a126bac34904f135ce23e83e69ae3232c4db4d6f8e22196a6b6c4b107660e9a6b5c6270cb535a63e982b9057a255a6b3c54b1acb0af43e94d63844a358602a828e9abf) (q (ReplayFast.packedGroup 6 0x2e6e1138b9a8d9b1b346884b87853a30522eac7bd0ba91d4e3e08b868ea308e467945b98ea200843a945b58b6a004c2dc4d9b8f7a366a1fdc7bf07f53bde3e48ef69fff1eec7744fed8f7a40a26d2c6a11b4907a635081e886d70a7c1b54b258f7e2c927f4c72d1fd138e63e38e389f7f10cc7df4fd58f863fb27a0c5211e813a2e1148e8a9bb71efc6ed4e9b8f7a3a6a71dc7c71c753b463df8ed097370a745cd4ced873633b2688c7b51a2134de2588d369f73188c7dc40578f86015a775c7c51dd530563e58c149e7b0a9479e4d9f8f7e367a713c7bf1c4d348623f8d209a5b1f2c6964b878c4a2e1a7d7c69714ad3cde3118fd482b71d2c0ad4f258f6e3c92777c7c31e6d348e3198d2297b71ef45ed4c658fd23192723c6371f5d332e3fb8cca856b0ad477745318a62391a6b6c62b1ad937860f98de09f9f11d47ff464f8c9e3f3a7aec1191eb93a260168e8890fb21f40114f47805a3d1a827c2bd1c553c5618d8f14a09b0d2469d504b8fe631f2824c00102663132482c9050779411e35e8e9ea08b08ec3d950438fea203a820c1170d1140fe08b8fb4856308b403182b1052140f6000804a90971efc4258248a07708b46268fe700023ed281cc003018140de35c8af8a06b2fa43d95033853a091a162c047058a098a818c3471eed40be090816689eb13d4465502d844e40ae77f88f8a0530a6c3208b1317cd409e090816ea04b046409f50238642204a2a4c54909cd40860de86eaa03f0554146501d844e09ea80dc00507cd406613d8b7702f5405e6af8b8d00954056001804aa0272b842ff806ca0233b047558426a01f1884337500d828a04a2805c22d1d1d402625a8c10a00f1ed4802c6fb17c5400e08b813ea00324a43238db49fff0e741f44ffd8e022032545c7c50b9214945458bad1a593fee25585cd16d533b61d98cec9ff30af43ea4ff78ff22f526a6c28f1a9a0a4a7fac6a70fa13fce1b2811f060d3fc625d87b28ba70a843db8311044e3c147f6405780ae174c27c4fef897a02fc3fd85829fdb0d1c5454feb888615fa7f4c6970c4a3e6a7f3c263004a31327f2c3a107d13f8e1d083ee9fc3051c0ce4fdf817e0c127eec09900a53f6e2538d7c9fb3154c2a380529faf0e6c1e14fd58f761a7471e4fd3817e161a7e8c39b077d2d263e48b489f9f0e6c7b24fcd8b22306a7e5c22b1be13f26470889715153f1e6488166806300c401787b29f8b0294051802500e93f0e02384e69f83109c75584289f7f1c241d886e908fa0e9a7dec30d13452d663508b5917b53eee36381e49f731bdc36844f58f961e8c27a4e31949e38c27dbc9a31b1a272a7dac2911e560a3a7d9c0d515ca3ec6001804c9f5f1fe40de86f09f4f098c12f80d31f4d3eb6117825f1f570c7418f80169f5308c4316826304be197432f80d308b63e9e0ed80169f4b1ad458b4e3995aa118c71c4fa3858e0b240054fa1863202dc06c4f9f8aaa002c2114ba18a422e827cec1fd06ce007c3aa4f9b8a4e35f27cbc4ad1f2d3e6631686609f2f14d42724f9588ba035c00b4f93818a030a7c8c57f0b021fec07080c501813e3e7c587f50b5e31444408f8d8646203a7c5c7f51022203419288809f131fc452e833310213e1e473888d1d32190a0adc6b102b61a1a7c2cf83071a03f400b4f83842e0e2a7c0c62b0c5a001a7bfc2190f093df61188233000d3b362578ecd16ad3dee25984b1000d3de60188d0a9e0f089c3e587bd1e0d3dde113829904ed3dd63d8828d05223dce077806e9d7b10a475e84249ee300ac0274f6f81a6012a74cc78b1d313db64c7899f13261a5c1e68c030e5a26727b5ce350f9609dc13c814d00b225927b4c99f131a20c44cb4e35941a27043e48e349ecf035c06583029ecb116c1df4f6388a2111a7b0c44d08893d7e06480c09ebb072c0df4f5b86560df406880cd10223d663d582609eaf03341c74f5581a204427a9c0cb01853d461308265058e04fa5bac10f0c31078e0a581e30cdd01fe27c8b7500fd3d3e02c807e9e9b1b147a14f4b8a9a35727a4c6c70fad3bb63fc862f0e9e3bb27a3c0e900dd3d163b5861896571ef43508b2b1b493d0e2a687ce9e831a5457a4f3f97022b4279ec30b1e7708a448c4f219e4205a279cc1ed07213c860fd8f209e6f12ac79b4da59b4a1e84568484180aa210279bc5cd09f13cd625585c309f13a0e35a8e829e67129c4704f318afe11fc3744f2f83de087a15bc2b700dd3cb660084fa9e5707e40b44f29820a1852770cbad09f5020e44b889b113a2c6c428886111a62dc41fe80831dc236d25bac0f716e91f7e3ef8e3e9e4f14844654f25895216442644f2383760c1a790c1f30dd53c7e0dd86f29e3b07f41b24f1b83820c1278cc6b50fa9231e3df88c69e2f1b1c1684ddb8a42376a78ac7f51021131e29684c69e2712a43df852116e2173442341e98f7e07a25bec08116fa09ea788c14d194b0f346524f0f8d8a1f5a6d2c6a11b493c360b386869e17059c3464f09895e13aa783c621174d3c165a582469cfb154473e4f0384c60dd41324f01828e342277fc89f04f53bf676f889c9d1712a47454bef8d3e2fba77dca951a753be618a82fe9def1cb45a3c625168d3bd60f8821c9de7043404e4ef1841a07fa777c15906ae0a4a776c1bb0dd53bae1a382769dd32c6c2624ee781e603b418142018a76) (ReplayFast.packedGroup 6 0x104422983bca2fb08bc3fd86eb0e0632e4850cfab214145ee07780e9060d45e60fc8364a12303a401680748ddf1f1484843f3879a129c1f982db12191bb637787a70dd90cf60098015067945de0528cdb001d45d6152817aa2e708f41834feb8fee12ec7f54a8f897a2a3a8b8c7ad0c4e1454289847b1fc91ce60a587390cdd45be22984590c392f3e3128bcea2db0d5c1c8516b86621c644074b6f8f762dba27ac8cd112e13d28b4c4af1d9a30942c351679efa09928b2c59f095e379c406870710de03240698ecd0b0e309427551638f021dec0f581c90d7a086a8b0cb71098a12a4503454f8936153a8afc7af04c5457625c80670a31456e0968ac2a2b3011c29b515783f2059a853c239004605948535155865e21ba8a9c58d1b3d291e2748cf700951ade35b83d7148d45464dd8e8b13c5453e1f18006a29b18742ee849ea2970d441805149893e18728a3c1ef0f0145162158560955b11fc0798aaca2871e0c3bd81d504354506235877ea27f110c85c513d845a0abc633513b819e043a892c22d055e449289cc0d5009944de0058426a26b005c1dd84e4a26731340268011027d44c60e8821ca25f11bc1f3512d8a8a4304273512b8266098a73fc26304c2338c73f8acaa157176c8555129894e1f0c5d3512783da0872402c45d100a449c1c7838b01a20b3400b81cf06060bfc63d80e1047a1664061512788ba20140ea801701963d9c18081eb0476087438081c099430b2c1c5838d042632820dfc7f10dde1ba409381bea24b05741484acb86522b2a757cc1d1f2e034c7574a6794ce160a891c4af16ae299e2bf80b714cd44863d487ad0de62b246f0511f897a001a88ec26d0e76154c365511b8a6a2fc265bc7f9064632da74bc61d1d2e184a88cc7ed0fd6270a0aacf7502aa001a88bc86f0ca6034c2764189967a062488ac80f101a16c475d51138fea1eca888c6b30fa1443e096865ea21b20440c4880ca2172f6c3de862105a535ce3438d730d1144260058420837306e40115107914a0b92882c7b1025e0cc41324d278d1a1a1c35483e689b3136419883331a4d13663d887a904ca440c26c886f1025440e3d8804904c9440618c8317002d43fe408880d064a21ba693c7ad002e21bc69350fd879a17344f450fb8b9a3e6a87cc1b105fd43de3da87b9133143d63a287470045152601d85489ea70c1417f80eb1ea543ce17f8301036a43c605b80168d5f1abc3a483db0d1543be2d0859d002d43b625585c316d514de256853709d143ae02380cf01a23b243d884e6a1d3075c0a150e78192030a872cebb101e07641324b9588f611fc5ca50e38fee1ba2870c7ad08b611742754e9f82723a7c32f90df88b63e9a86ec34713c1436e4d7814d1445436630b861b08aa127a86bc1db03b2099a86ac0430582340a869c6b30846107c2a9800aa1a3297437550cf8fea0c9419182ed002e228421d85849f7f0a443448fbf0d0d4336065905aa197432428984ad09720132864c02500d932f60798cbca18f0d1c1a489e30292273a862c29b162b1a5431087bd1629430e0fd81669c5f38bc27d454189ce13ac2a083bea183169c2d58016a17f08e40008aef0566009467150bd8a462daa85dc59d0b0d3e263ee87e7143d355e3ed8df51f121c1c4058a5d0e1e032c06a8d57045e0c140de8f509aaf355c49b50b98de21ba40fb81bea16f01c407a4f899aae1f6c4078321126d355e3ed8df51f12355a85ac6e90dde18dc0fa81bea16727343f78a1c9f13168c2d28ebb18b537d67c4880c97931c445e48eb899c30ee46fa865b0cbe33dc67050b185961f4a857c14d0d3619c27a4c2cb1e9130061e685270f8e3ebc27ecc0109f9382e3d787ad01e2382a856c475073a1112855c43b002e166c0588582a1531ad434350a780d20a52852c00300dd416e074905aa147033408750a1816e0c1284fc73513394276079907aa137085c1c950998efa1dec10b849918a209d440a509781de00da84ac6f509061dea849c161004540468088195832a002a663c2cf198d42461a4822b04fd423e24f8612a11b1d1c837508b8efa072410d4b0b8c12042c65c878082b3056458550898dea2452843c53d1f9d421629d8510a1072384493881ca10310ac558507f879a41f639a8c22a0f71764011507982ca41de15c828ca0eb1534411881f131a267c362849b1e1e0b34165800b202131b62a68823103e26344cf86c51e1e31b416682cb0422002c69a8022a0e7016476250718a3e129c3108b6b10022332837c81f133d41b6220844307cd19b628f87c3094e18841e68693100223344788b6b102e19b2400cb81163618f440084c4a0d71b1424d854d1e1e184c16682cb00163b04213839514e541a61e690678d26308a832c4a70a3e2452831c98b04562622830c44f088d1bf64e689c712e2272437e89a2a0bf0a64152896ea0bb00442df505b805a030282cc6930d2227ca485c99f1322266c485898e995b32b44fd85911429415e19c85890afe032c22c85bea0ab1fac5e7cdf1179d414e0ac828c9b3b0a9c6ce505181a60cfa814c2bb1fab0c1c08f816880ff089c25380590a420a7476c8897113a2c6c43088d30992162c03f4f059e0a3b627dfc0ef15813bde0fd8022969301ac28946fd8dfa2d22688c6991ded07a615481e886d7149c1b54cf38c6a3efa60ac2a11fa9))) (q (q (ReplayFast.packedGroup 6 0xc67551c98826114c1e2500d88a61e0270ec013002a0cea5cac403072a0f02110c2211c3a48240118b950ff647fc80691c8a3ff18b432b91fca3932e541108e1d2412008c3fd916905da204c1a981ef03fa001490086c50f02114c1df4b9584423874904802303de07d40fe8271095e00148ff862d0cae0ee4635812923da47246128231046e45a42bf851b172a032406285c11026482c69186b90d82152c3e685350a860e4c9068f6923163c42906c9f5147628dc5098a3d12d630044dc4f11946a26144f989b712d23c445084c0180b23002905c50307cd482607980eb16ae16043fb8c24a3ff47fc31b87f723f147fe0fa81f9003a3874257800123fe10548e486c909ce1f4c12d81450022405c02582bd06bd481e14387d2a39312bc00091ed239245a28f6c7a723d947fe8ff8221184a07bc0fe801d1c3a001400083bf0026114c06091690b021e9c5ca87810d96064c3e98535240b150c2f552038f7a190a8ffc1fd23fe100c69151ff8c66088461281fd003a3874257800500020efc0098015172a03042c08d2307ce140c27386b5028a096c3e946f98df247fc518500d8c6e47e270ec221000a38743fd900d0c5a195c8fe8023017a03cc2c08c25087606f41de86eb0d521aec3ab51fd847607e48c1c1b70251403670e823b0ff6088400283c306720f0400a8453082a460c079802304e206dc1a986c90d8a480481191fd201948068c78a3d104e278a8c7c81f231d47fe51d86f7147947f63fd87ad10260bb42c35183a3061b148fdc613239547d65da8d8ca3e328d441389dc9c3b001400091f10f4e1eb432583c30672004c70e857ea3e308848f886bf23e947e60fe81f50dd547d611091f1082a00141e1833900262e5400a91f506be1b245c68144a3ef1f043e289b2a3eb2d943648144a3e7462451887bb140947c600283c1077a18b432b8013089a2e565ca91ef81e603ac2c0c5810f5216125cac02304e22e540fa91ed8f5604a25cac001004609c406081f50b0e1ec4094422184422e5420a801f0833008420c51c989ce2e7606380c0972b007c110802106c62e745ca83bb2392007c010836706c647ae35c91e99cee472a8d7c997235b20944cf4b95803e08840108367046e0d8c5ce84af000a000434783bf0026113422980c11d9a16043ed87f70fe617042f085d908fe2e548d683410d1e46bc36387811abe1f4c1bb806f09c20a441308147237e28c44c389a1146e25ac3de82a90ebd479e8db91e5904228828f1c821132d46fe63091bea3c3105427342038452080a8efca39139a28bc51e8985136e1bec8eec30f1fd9476e4cd8993133a3ebc4c74ccb82421eca5cec005173a18b432b8ccb086a38a28ecc0a10146033402851d78c4a19ba8eaca03094e28428e9ca010c4a27fa8e8d0db12f9470625a851099972e7432b862d0442008400f800500020d9c66586b91c52004c06091c10bb247348e7c7f31019473635c91cba322465a8e0d1c10b0947263f982751025471e56591c5855a097a8e1c9c1094e26fa8e0c01f000a00043d487f70b0216e40608013077a100c2098480a37710542018510999708dc32b862d0042001466586a902c60ef4094801503852e761108021003e00141e0841508330d9c570836284431fec11d8419095e2a5c3fd8419095e088411d80050d8a0efc00a844d08a62e748dd51bfa37e464c47388f3236a1ed432151bb8ff612bc2bf85e10d5a318423f85d90b82391c36386c51d9a0bb440983410d1e46ec1a88149233a1f748de91bf925220744108de4a37b239c47991b7236946ee36380212373086c3c051b7a32643dc32151b5945a282c51589ed23670f343a951b18fba1f9451d51af86f61e028d1c2c11d9131f651687351455106611080050d8a1ae41e0422184761fec63e84af152e1fec11d8c7d095e341c76682ed102602dc17c80012346178423b85d91c8e46bc20a84190d920ed42738221002d46be34791ada32e46a640f91a8a3570b1c12f51a98df228d451c8a2f1422467c6308735234f1ed461151a38ff608ec63e84af1d9a0bb405b82f9000a00042bf843508ea0efc00b911b082a106436484e704432e74110519d946228dc4c389b91342431611390c4a32b284c2e48a28a31b463450551819422172451342218042007c0ee822106f60dfc1a881491f8a012a683c6330f6531f63fd8005230218b435f8657077a31f4009844d0bc21764723919d094a20342e086bf0d82003c35380010d1e468c683851b1d9e465434786bf0d4e469640f8ecf942228d451c919f0e6a3b3a8d1d191234327d451e8a13147628dc7f4896aa33f28d41e689f2a33b08ec8cdc7fb0f6546660b68128a3031fec00283c306720f0422984030d6646042ec9191101a465a630c7c118c1465e51e9195904a28a28c9cc29145a18945155191903e20845134d078042007c6b283651a0e052416680510141463e41189e0a303391c2dc848098fb31f432b862d04761fec00283bd2302113472385850b720be433e812898fb18b411d87fb18f946362e48a20a31720b441589d8a3131ed43db89fca30f461c8c4895b0a4a27ea8c4c51d0a4225828c3ca0913ee14ac4ae5185a30a1f2c3e48a0ca30b26ac3e389b2a3071fec2c282ed1025460632b862d04761fec00283bd089a114c2c2848105f20fac33f8128a2ff) (ReplayFast.packedGroup 6 0x1c20a8403082615242738b9d0082009401f8b5710fe005c2f586c9028207749078e96a5071fdc19c91ef0af6008c53b857f1a4211fc7eb90b5802a42d2919c015217115ee0fe8d39216900ce110857b00661fec91983b3246a45a2919c2210af600cc3fd864b0d7e49e47e98007097648ca92cc7fb151e38e42bf5009804611dc7e9c7fb097a3f4a708c7fb201100ce8e78e1124b215ec1108033076612bc1dc83bb0d721a9c8f583670042001c612849f07d24a0c94285eb0a864852942cc1d0a6a009428a52839c764a062a191cc894727c45198af5141d00ce708857b0cae192c110868f09461ae435386c10d7e34741a08033250249748e585d724f54a062e0925906ce00846128a770586427456583b1171a001c28d82331e0600e48e585d7241a207c8ea8ecea4ff28ec4dc8a371b1a261a019d25906ce008441a8c2514ee34741a080330b021eac5ce8f032492497493dd27d103e273c51d89b9140a284c51b898724f6268293eca39139a28444db8a35130a267c8cf82290c4a1cd414d8c3ea4f708a4908525da4ba28143df89a0a4bb1ee43db8990a42f264c4cf898b131226744c8896d242e266a924c5190a2214fc744509d84be099c3d58b9d0b0d3ede4e48fb712e1128e708835724b215ec11086bf24f2128c84e91cc89471a9c36081690d7216e415c86bf0c96160425191cd15c2154492482910f621eac01944a38b0212d4011803324ba1eac29d8fb520b6141c00984a3090149e6226839707794976289925d238149de82d85809c6b26ac71a8978a4eb289c5118a25135e48bc4be527395960992708d2590af6192c110835f06c6008453b8c2524e61fcc40985870192384406052738af649c635c9200a4df00f401b526d845a3f9c1484019803224ba935d1c3137627044d189bd139225c41b58954a4cb28044fb89a913ca27fc4ad8c011405496600f8c2523dd491e114830b05cd3e7629d91ca966b1f0451b40338f66160c2bf80331c7115ee2bd8b350ff608848b480bf05ee3e728f4c73510393e7625791fa9c730e5c0034b35a39e15ec90484af1c722cd48f483671f3a00840fc92472396175c92c854309ce2e748b487a70d1a1f4c165921308261b2a931c22d04c5497e9218006a4a343dc92f5243804a3ed271dc4af24c6160259ace391a3a15ec90483410d1e38ec9218367004207f40fc81ef248e1e0492885c10bae104c229860918c63f449328d5f171a49a48de90f71252207463e91b711da21cc84f8c331669427e84f899aa0ff1bec83f5269947626e44d08a13146e25ac39a9267970e2edc40e5265a4b21a32931cb9d09cd490e71d8e391cee15ea611c3cd184538ee2bd92091c760d9c01081fd03de490a925c025000d38ee71c8d1d0af608841a0868f2496170457084150a6a1ab42a58c61237e28ec5098a3712d627d439a881d1c7624a2930c2a915b5497e51887bd1341492e90484af0d8a1b1c3568e331e562b842bf858109c21eac925525d80d20f7c0034e399c72480292dc041000d4966201924ca4af0aec3e9525380d2001a71cc57b24120d8c92385c103de07f4010835f1a3a0d0434792430bae494436286c70d5a31845b28d6724a6273c5188a3b13c626845098a37130e25ac4fa8bdb0e6a149c1e68e391111494e92992559046276a929d1b711c622f4411881d13be1cd44ee52518c0a1e02904c01f2411491e2bd84af004200746128581173a139c923924f8a86472a926c39507cd492e60e854b0f9a0a44924c02d00dd491e2bd84af003a2e7427381ef03fa00842a19242a48b28ec39a8a36a48748fc3c0518ba31627844178a26a48327b44d88a2d1456282c6008962905b20b44c6523f8826114c24e523d8282077291dc4a718053c2e35a8f0aa47314a4504523794ee1fec2c39235817e001a919c58724630bdc3d9521f9042487c4fd522f829a29922bdc57b244f1fec19c822114ee161c05f82f723f7001c1cd87b28af708848fd857b101a489a916c22d110d489e19c91ef244e33ac0118a770afe48ae2ec92298d8a472a913c33914f115ee3f991fb23922e5419c922701d615ec675802309021b1435985b8a44f47ec19c858101e60d9c1b19227082a2b82913d1fb06721604079836306ce08842e087ab23920f1401180150bc2176423f91cb057234748f9868f0d8e1ab43c08ae1027e464c1bb851b04be488e911922599922812911d21f139e27d45098a37134208a4910c3cd2251487e41089eb144628848388a08a41f0de430e51fba3f60ce41108a770b0e483c00e8ceb0d6600d47af8812a43b1fa43f289caa41f007419c91fb044229dc2c38b9d19d610542bf81fd23921a3c9078d1d24020d5c35986c923ee472c30e85d706f2042c060800300660f0c00a8f5118da273c5188a3b140a28f44dc898714262684115921b894e2fba636c81f23be31b25cec0271739486651e89e3106228a2453c8a70f49347668e89cf0fda28ea90bc22b2423129c688520f803a1b1467551fb83f207f400e91c9172a1e9c3f9868d241e48441ab91fb0b82472c2eb91a9082a48563e9921386fa18728d4d1cb0d1e1b2c16587d30aa246a490651fba3920ce42c08ceb082a47ea908c7f3240138f65188a3b1c7a28f2907c1fd03de47243c051ff8f2e1f044ff8981145627bc4cd8a2303d22592675c3c1078a)) (q (ReplayFast.packedGroup 6 0x4b0e4da8d2b17c54af62c0861501c238ea958ce33077e11642bf528b939e0d144f1523193960d144ef4c818b3e29ca20cc59514e50ba6000813e838b0d0c4ed4033806611640e287fb251612ec1cb839b19021064174865707661ae460892bd00224ac40118365193616fc2ec92309d7f28d44f98a11136e475475f8968a57f4afc399872f14654afe51a873514710ba601992bf0b2a167c8e581c50ff64a2c25d839b00664afc60890ef09c6320420c80050d8e4b0c1b2831705d24ab40a091fb85860982174c033257e43bc0e287fb251612ec1cd8c11190210649618365042e001400182e923f54b0e36381ef0f664ab417452bf838a1fec9458c81097610641cd8395072e00cc22c83c523921b1436486b309764af400885b90ff64afc2df920106a6008c960c5d909014afe6088c9b06460d9495a92ad0f654af645080172577166c8e5528b806611640e287fb2516192c32b8e29095e4aba95ccdd122354a2e0198459256e4a2c1e152ad845e4ab295bc6b90d8a0efa95ac1f503de077278dc35b046a3c6a640c39b072e12ec3fd86f123f2293c17c858901e63202918d2310b114ace0da86f0a5631fec0f782e90f6510660798418a55f29b43d94dc59b8a282a956c23b02814aae3d78637228d4aa650989a113722e1c4b54549845e1522953c7fb23f206d4421cc6b0de211043ab440381de008a174c2f505d207720e2c03308b20714325865708061fdc8fc88430d7238a4945c5950b3e472a652c9c5134625c44c589bd139227044aa814d0b92148c65252338fee20e2421c7f7000a48cc421527d8ace438c23f8756a4f7097c13382330099210e25d87f70006110c4214403838a195c019845906821a3c20185c10ad203cc94583ad243a1ae435386c1001e49ec63092a70bb2166c30185990c02008c00b81f503de0774954833706ae0dd493e8fc5103e49a2954cb6515960d7a953c0f30bd600841b188e9239949ee35c80f30ad217842eb8023239a49ec1ab92a5a546289c41389d8a5472094950c82913c14a7e2cd8016a51b03cc2f08271004607f4346527b91d20d7a781ca05094e284a201c1c50cae00cc22c83410d1e4a2c00184bb072e0e541d683b3080616243ed87ab0fe64a3435386c10b723c0c92e8f9d239a480493d835706b22b84011860b09013e767ce85109e074a5c2df8f0306be0acc94ed03b253715446b252998a3e2dc2781cf0315960134160825ea52f035406b8264a5170714019928b0b2a167c8e64cd5803e335294ac2af24c54a4e4e0805912a94a468ed899ea51f28ec4fa8a13146e3ebc51e528d8d720712945c1c50cae192c01984591c5148a61be861aa38f08b48e34e3d940638c64fd883113a534864d0807f12d515ee502830d13a5071601981c50fee38f407985670af634846408a4e9a4307143fb80331c7a159c2bd80f31c6211645398fd7000a348271ec1c50fee00cc1108e3d0b2a167c9144cf599ea001a944c30f061a26328a3c037000d38f619c8a73000612ec421422188b20f1471983bf095e16842c4800304410a2e0fe9146838b00cc145859f0b2a48a471e803308b20a2c26e859f21de16541df8005239607143639287042e1f4c5c6837524794a1e9079257945248ae41489e2a41f208c41089d89c7b00cc22c8e55051613742cf90ef0b2a00840fe81f903de48fc71e83ab07361a349078e6d2395483e1af878124ae1b2a71ec033051638c62ca84590b3e48a41df4cd580420d9a421c4030b11106600f80eb184a1622145c03308b20ce45ca8a731fae0f1400184bb082a100c42187f30b321624079828b083217aa145c5150f660a2c59885ff06bd2ffe75d8bfe908700cc22c83c519aa03cc421922b0045210e2e08d1d23e60d0434786c50d66464c718920f147a38f44218a36a44f20fc471520fa3261be468e91f3231e464440f83570bae273451791d5136e48261158dd69c6347dc3e0835723e13356019845906722e548e483c5082a38c436286b30b72335424091970046039430d4e31806611641e28415172a47247eb91f30d1e07f40fc868d23261b143648cd5147a38f4471882715aa278c1ab927e99ab463c8c8887f8c360df43e944038196088607580c08067088401987f719aa100c32591f91c620ecc904887f0fee4a32718c4030d7e4a2c66a803324f24a222a4cfab04c9100e913920919aa4a2c201900900660884943854890ff402400345499c664a22201d28b244e48242578cd500661fdc110802103fa0d4c1ad8e31241e38cc20a84030826152427390c9007e21fc74b85eaa51b2a3c003528b844200cc3fb8cd5151e3fac0035227a44e3352944caad241d4a0e36286b30ead483e3fb90e30dda1eb417c85869c6307f4527800699ab483c90480330fee38c432591f904420ecc69087f723f23354003520f80661fdc718864b23f20884907923381e634866908022a41f00cc3fb8e310c9608847f586bf216933563fb84bd19aa008a8f0c0eb000e12f42c150b5a4f248cc1de4e31a41e08840199283241212bc3fb9285216a000c0118ecd08fe2e748f08e30a16b08840199283241212bc85a92878756001a85ac7f71c66161c060801300223f4485c4e319c6242d41df5285895e15fc2c18e33173a4782907c22100664a0c90484af0fee00840fe81f503de15ec5278e310876) (ReplayFast.packedGroup 6 0x4a1c988838ca16b12bc27392c90fb61fdc9438ae1202e357c8fb8027216a16042e091bfa3d6329441091bf24ef0d244d74d0f8042343a3afc6c51c664adc009845923be0054363868f250e0b0c3e984e10a9614d413190031d1e1d7c4e78a3713ea261c4dc92c3142625ac51483cd045649da3afc8211442288c4be8961135e47443da82a30ebd4c466948c7b0b014af627087d2a3bf1eac990508da3961bf669084af00721a3c20c85431ca61bf435986ad0d6a38cc1df92c908a61fdc95e86f9239a49446368e771abe1f4c83182971e52207c51889b92586284c51d896b17c61d9c76c4f29a3be267a636c6ad24011bf669085431ca600e420c84af0d1e1bf436286c7256e38cc00984530c26187496492bd0b821f6c3fb8c610fa6464c14b80911d2e0b0c73b838724a21e0439592c7237a24a440e900511c623b456a88731f6e0d2467e46fd9a42150c01c86fd0d9642c490046fd9a42150c7298039083200cc34784130d920ed49989201262239dc7948c61258a18742e085d902160434011801700960824000816b161a1bf42dc8c6c8dfb418c0d781ff0e56423437e8a3714624b0c310933b903a366c49346fd903e1bf45178a35130a28444db89690c420a6c1a48ed91b36225a998cd21239b150c71dcb8d2401348601c83c10d8a472c71d803907821acc36486c5082a472453991f3239a4c4463092c50c3a17640868ae10fa60a5c9988a0513724b0c6908a12a663418c83a881f0dfa280c508896925030c3c4634c6d98da47ae9619268a39b00e41e086c5240138ee01c83c10d8a48042bbc415171900e601c87f322ca00e43f986bf15ca203201cc6b9007215dc2ca91ca9b6f1ee44cf882b132d15de01c83bb095e1afc36086a70d72192c99892711b6e4a04273933b23d647342bb8e3b257a472a85ace05216a160295ec5d725794736257928109ce1afc36086a70d7247346af8e05267a1704788881f24194cf62c0861308da30926dbd24f095e1fdc41c906323ee3cc424f84e71b6e2d5c2e091cb0c3a175c0868f11103e28dc4fa8987142626844dc933d12d53c464f98a11133e25a42938f10a67f25b45dd8988a67b053414d80590a4e2df299dc4af259245a4612801f173915de7e7857722354ce604387d2a66300e41dd865724e20b0c5658f7d04bd49de1518a8aa16b178c2f090c907d2145271dc49f003e11c471d4bd78fee4b8c7988bd6856f192c3d940398d7e1a9c35c86570c9600cc7148ae524f2004c00a8453216a0adc3d487ab00720cf49389331239649dc908c6a70d7e1b0435c91cb20c6497468e868f265e154499b8a37147a261c51d8a13140a48444dc53378d7e1b0435386b9103e273451a89f3130a280c508899f12d24cd61fd9333861e389a997c7d30c260b3499753318d821ae415c828d224e0e2a93bc53b0bae49da995c2bd1d2d00e615b87ab08a6005435f927915ca1b0435386b90cae1a3c90082c304c64cac5c68039266208048e55331a662155201cc03901260e4410e81eb03da47b40035331a65a4c0c5ce8581265f17049985277a4ee144a995c2c3265640ea15bc453002a004c35f927915ca192c9909271265e0adc3d95331a41a4684779c81f23a90ade35c86a70b721afc360800f0d1e129425a84bd239a0fac02892c12606030415b80750b0a17048d082cd1de546868d09265103e27cc508851f1d9d4cbe35f927926421b0435c86570c960b0c13192c9097a013439d8093072208740f581ed025229da996c55117194cae1618263149a02245c65329945626044ee8bdb13354c9e11682b324c61ecc08e8ce2a64b179c92d4c01937a27244e689c112aa268c60089caa47327741a189b2a433129c28e8c1aa317462c90c4d7f9afe279c91c89f6a647099412f82c900994c863d8858710da302a98fc3c70ea5311e0a68c46a63b12d42eb857ea637289441489dea6331de41c85317937a0d144e853158a8a3f0a989c47b07d14c4625a85d723754c3e8518616a61b12f4976402d805a001a438c4b510e14c2e4e789c50b2626fa984c9c9068a2772982c0f126094c1e41089c4a60b03a42c053038bb64c0c2c05163a2c631aa981c0e10c314c060628c0a9e631fdc2208f30a5cb08240ee4db79b6e2e7285ac7f724f20ef485a86e90de24b8c009800125ca007c3ab52ff8192302a97ec7f7088217642bf42b78f624b3415b92ec9e53176c79452fb941a232c4b252f9941e232c4b352f79a22253a976c02325da001a97ac6e5036616140588016998b032466252f3952642ba978c9c1135627541a18e34a5df269c5b589b2a5db1ec40af8294a5d727fc4fb89fb217a2792532ca2514ca288a7abc0d31ead4ba69718022a5cf008c6918006a5cb1fdc06081b908fe1612971c6e903ee1bc2846d08d13414b865098afb140936de00e87571b6d4b7e00e8756a5bb207c4db52db903e278296cc4a71bad41ee2ed907aa5af26ec1a389a2a5ab492c28a52d38c6e06e463552d18c6e06cc3784db7816202ec6db8016a59f005c01fc03f000d4b262bf92c90b0d36de6db8006a0c730cc83152cd851a001c0af8022a5970d244d452c981da2e72963c9f5146e284c9618487176b2ed440e52c3939e0d244dc5005a5860d248024c89814a339464480a0a58b10542098612a00b40144e352c3a58626c2802d0051395))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc9b151a7a0261452261c2f1255a0772137d1cf00820e5c1cd85db0bb2008c9b380330d5a175c36386c50d72170425d800500061a3c13791a719d60f142c380150f5604fc26187cd0aa2181c626833d26ca4c52261c3c522de4c548d88c610985469e8d886ad0d72318436284bb00061a3c2a184e726de18743bc8b9526e2208c4ed89df13aa27744e886fb0e6a0f348d35371947627d451b8a1325161cd45da8bcc9e77208c4ed89df137627744b9898d0df64a2479d44c3821a2e3457084c2a6df12ec00184e70fa6033480b8091021d130e83184c29983239c2e74b959eae405a137c041072e0e6c2ed85d900464d9c2eb80330d5a1b1c36286b90b8212ec00280030d1e1fec2c380b71982181c5ca83c5002a04fc1379315a3e648ee8c99075982628ec4fa8a05146e48ec5094c139046276c4e989d513ba41c44e8426f8c1246c463085c1042204340a487811a161cac77b8c1323e6464c8ce91bd1252207426187a3262a190c83a88e311d62b5423182db04de4dae25189e70a5a2572251c51f0a422562137c4a326d61e8c137531593da282c5158f9b12c5130e8f99193262a4db432188e311d6235c59f9075094e130c4f384c712b941d683a8a00a6db27b44fe852d12c54c568f99193262a190c47188eb15aa235c16d84a320ea129c9b5c979141a36344d5531593da27f4505922114552e565ca839b000a000c1d784e71822005c80b820b021e4c540a0919d03ba208c18489db13be26944ee8973131a1bec14d8227123133061cb84bb0ff6161c05b85db0bb2008c2eb86ad0d8e1b1435c839b198247cc60887b3045e0bc48ce93651046276c4e989d513ba4da633689d084df36d413792ee99831ab4363839b000a150c1d78c110c3a005c0b587790ede33029b3c7f725c54b1e51d8a370e6a4b1a91dc735247505663d5815896f726a45bd895a838b07144e353658bb24d7e1c78211004548ee1e6851f24754d4e1888bb2a5d32e0436652e59f560bfa962d07f23334ab417f50f1862e41fe0d692e4a0eb28144fb89e520fe27fa806c4a716d52e560f58b949e6311c423f8780972b06b40fb900d002d012e25d886d1e624ba2020c6fd0ff62e544068041151e15fc878844d256e472c02592c524b23094719823b1a0e06c4010865726bd012e37e844d256e1fec0199201000e0c5c64140418dfa1fec5ca880d26a636ac4368fd3008200cc34791b1000e08ec683804b2402472c2dc85d90bae008c63081b705fe440415b92510df2464c8cc86cb082a0ed48b7838503fe057c8ce9075103e28bc8ea89b726a3089c6eb5199841a4d42025c6fd0ff62e54020880d26a636ac7e980070476341c2c380b710da00cc34786b90d8a1b1c95b83c1002a114c0a2936505fe0cfc025802108fe17648cc878102460e041469362a6cb1fec0db8127004630442ec9363a33a479e8f388e315aa4d864108a2523a22e0c511535f8c961b048cc535d904a28829adca25104a28e2902c9b5141e2e6c4b3519998224662025cd5f0096139c60e9204a6b3049c3d9535380661bf49a9923700661bf49a98b950ff630349abca6b0f654a0e3ab92830d4e38ca9aac2fb0de14d4e3fd8e470af23202606c7af0ff615e46064c838476320a640c23b19014d460a981fea1e31fec2bf8583089a43c29a7c9b5068e277a947c0bd060d406614d80592031468623d847f0d19424e11d86332126460a88fc1b102512e5637e84af097a447c19c91eb0dfa1fec40684af223e0f0436291cb097a447c25790f907821b1400385b9172a0ce48e487b10dfa1fec01993412582008c0db83070aea4b1288fc4af097a1bf435f927923d61bf43fd880d0f5a12bc32b8e2908a612d487c86bf07d649e435c87b1094a1bf43fd804100661a3c88f85b92396480498192c100464d140db83070aea1864309810d0a3646845e0d25d251e2f0497051a1a4ba41bc8e58c61103e46845018a1112d226dc40d807ea69b089c6885331903e28d287cc6a70d660f0286ed0dd136d408e3d887ad2661321e97789aa990306f418340418dfa1fec019822f1902010422c84e321de3eac64385488083320425786fd045e1fec9a68041082a13843e68e3304c61ecc7e9811d000d010664084af09ce010400386fd19021fec81184af21f24ac408e8149250d4ac611787b2a483490451750f99902150c7298041009200cc25793150dfa1fec9a690f91c660efc958886d08a61764003822f004606dc17f83151d2d43e611783b51f56005c87c8006a69b08bc15b51a3845e0c548d14c81990229cc35f8ae4a6971f342a88c4ca68f099404c825ea663008c0a9918299031bf40198c811fa61fec811933107860f048e48b9500261b143599347000e4d2c18a918aa69708bc17f811926454d264a1859314014d1e7e987fb204608bc9a080071c8e16e49608023036e0bfc18a9200a68b008c0af9182a68715d41835341817a176c2c053318dfa195c35c81490ff6408c900532193521edc4dc5183a306008a988ca931b1947ae7238006a16b438c9718756990308bc3fd844d06723eac32b82ff17aa152405f8a3f036238e237ec0390dfa1fcc640880c8ebf271c4b889c9218a268a37ec6fd0ebe423635691ca9a434c14037475f8dfa348401c80330d1e423436286c7256e38cc00984590ebe0cf485a854b0f9a) (q (ReplayFast.packedGroup 6 0xe2020c0330082116496385950b3e423201cc4bb004602f42c44033806646fc0208459213a4242019c159237e010422c8039078a0f0c25d91bb0d92427420a868f006603043fb920115c22e3479440c1806646fc020845900720f141e184bb000610548e4833902b2415c2c4859b0182038430d4033a37e010422c8039078a1b2484e83c3097647247eb83391caa056401987fb20ae16242cd80bd002e4acc2dc8481004648048d383a88073010401c8599237e116484e921e80731b040208459237e427475f8039075a0e5425d80050006195c0ac80331f3a4dbc3d587f7257616fc900937717822b2c9914bc180a2418c5e08551021a0b348bb4bc1a66e2f029bbc2b915c20a343068f3902d14dd600f80e321b14dbe020845902b246fc75f803909760e5c1d6909d000600cc2c480cb0182005c2df801f01c2480486c87cd071a074c1c84e6f8b3618347378016a6cf25e45068a0f135605348eb53638ff61ec42b78ea29d7f1ae43fd86570c9646fc0ac804108b21b0435f8e2924f2000c25d83951822162406580bd002e4acc9978ebf2123166490f4ebf8196000c02885b9001e1a3c2df9085212248045ca80230902120c305860f013e3afc40f8bc0a65f3eac1179322978328145e084a314254c164bb814d135148fe41189dea3cf125496051bf8082165490f80410b2a167c26e815908b21a3c35c86c50d8e395488d923f0fee1fec9438ae11abe2e348f39195237d48fe0ac804108b21ae495b80030d8a38cc2ca859f21de168425780330b124c1499780c1003e007491f87591cda4a1a997d32f250d4d862a4822f03964b92997c21722020e3c1c582cd18f54c1635c86c51c6612bc0ac8589008211647e892b70b2a167c8778033149e298c9b387450ee2073401180e1071e4a1a974c621090d344e10b910103b90566020845902b2344c963c6a70d660f1227ec7c709f9488e5048997118e2582689c04108b2056484e8033243e488c7eb83c507861b246895223808211640ac909d243e00cc32586570d82344c714521fa39623749524d13800a159c2b485990c02166c2ec860320f6480400b90b50b72344a84ec6b90d8a0f120acc04108b21374271859f0b2a42340ac85e3250e472c95b8003202634da0acc0410b2a167c87785670ad2116401992872396056468782170d8a3f44798923f0bd639b40738759071e07343784f91947a1ed45174a6ba2020c0a27ecbcd079a13f237ecc3113221eec4cc4159808215ac2b48033076643bc37e815914d63a8a689c20915c20e3c0b581cd03fd33ae4de897513de269c62389d090e307dc0f9868c88270c8c54c4159847606c4183404180660104001800509760e5c1cd9363041a056443891cb24b216047c886190826114c24f801f0182480466287cd0c2d21c61cb84bb0afe1eac3ed800524b216041ca868f0d721b1436386ad2326344c8f98ceb23920074982816910e20a54981909d235335fc4e789f5146e284c51489b9140a0f342e4822b2251427690f93611042463447892e9144941e659789a09a270e5c25d800524b216040018f91075e09bc94386c70d72357c84e8e0509ce1f34662838d0722074c00b426f8a86185a106c7f31026161c43687b305e23d7a0acc20d04de01041cb839b26c600cc0ac91ca8aef01346714159a6de4dd42e0839709760014001868f0bae344c0ac84150d9248042bb8ae11e51056600e83c519d6004c2c391df20f21ad49008159235148468c99222a0f3005434786cb027e480483c92111e53318c68e8f2920c64b1a908d34b1719344e2eb936f26ea00841cb84bb000a000c3478657075a1a9c36083b1093e480468985870f564ddc908934b265d4dde15c8ae11f6a154469053658586097a689cd1326ca03143e6861ca6df472c9ba802107560ebc24f801d0a864dbc30e5375a0f6472a9b9c5e10bc6008a95cc47f0ea9405e2ed8022841b09bc10691ca965f27d45028987146228a40f4896a8753405c00281410d960ea45ca420d80820e5c25d87fb0b0e02dc436826f07364d8c01985d90bae008c9008b2f059608341c8860721612cbe90091a7165e4ae298aca03142226dc5cd8968a57348048d8839b1822318c95c51a7845e0c5416191a6a573405c8f986f907361a3c3d9822525724b1e40f8a3b140a261c5098a312436268295cca3923aa3764517522391ce23cc31e91b4a34f0bfc0f5838aa0ff27c44c18a0f133a280425384a31655405e32b83b1172b440483f8016965f000c2a1901709cd09be8e7931504de1ab436386c50d7201041cb839b26c60e5425d8005000600cc5ca91c9165e0f1273fc211071d2cbe0098015027e477c8f992871a3a464c2e0868f234e0b0c6268e7f171a14fc044921f18c22cbc96351a780264a1c68e91930d1e0cf49118ae1234d488e8f985c10d1e146c3e6838d1a5214fc91151a7a50e17043e982cd237e178c8d34b95a50e0e541cb84bb000a000c1d786c70d7242745ca8ae10572359c29a93651a16161c3d5828ea13b2b2c1618f831f0a04fc84e4b958d5a1b1c36286b90b821a3c5ca854b0a6a46fa5cac6ad0d8e1b1435c85c10d1e139c3e982cd172a08448df85e3257146fe8fb8d1d237d4d966628d12a62b1fec4069314a6c71fdc025531584de1ab436386b900820e6c1cb84bb0d1e1fec0258c110f66) (ReplayFast.packedGroup 6 0x50ca799d1f318c2464c7998a0d1426283c50594390df618f44718ad516124d9a8e0c53b096a17c47e5c5111f9e4332799c34109de2c2413f92d89e131bec6eb42218d721b142ca814f1e1203ac110427f89de31848c98d1d23e64204279848704fe23c44e78a051e6626e2279c97513e227944de89a7094e3f2c6c6427f890e23c447c8a93113e24ac40e827f094e19b447089b10456271a13fc9bf13524c14115827f09e6213a840c4ef18c250b4a1793890e6a129c1e68983284e26d279fc6b90d8a1a3c66a84951cee47cc79f91c118c2279c5098a0f14161bec90888ff141a283c37d943920ce0f1c8408480a38314ec25a85f1238211d486654398e6a283a79fc6b919aa39dc8c986c50d1e3cfca1aca2b146627fc4f78a370df6129c28f8b6e9e7f13bc63086b919aa39dc8f991930d8a1a3ca1a8a3b140a27d45189245179a3cfc478543589de3184a158cd51cee1ae48c986c70d8a1a3ca189435286f13bc63082b9232627b44fe8a2d138e46d41e684a70a3e23c447b87df1aaa234c112899909f6471c02a903fa07e2bbaa1ac93b286739dc243866d11e24e5c500543199aa39dc24a86b923261b14347942d094e31f4a17851f1836162c30c837f0f021bd45b7542f8e6a27c2a16c735140150ae00f80130b2e10d45cc53ff939e27d44c389e327fe26e296cd18523e6464c68e89c914664b6451b54298e36168c40652d9945627fc50689b30df608ac96c5427845650966f890aea19b15fc8668588a84708a43df8bcea843226476c456d914215b438792d0a83f1c740988660a83b26044c1862512ee25e44c1896d094e4f1aa0dc9d306de26326cec9c5131626ec6ce8954a83311e4223541793c226dc6238984a82b283c76c8966a52b04e494a472d941628447dc8a0d0e5a2842a09c3431db150464d789a91312367c4a9540f933218844cd540d93c20c2c4cf540b88fa11e49bc54099f3a42ac2bf54078266001a564c4411591501631088d69e6708ac79953f7a3aa4fdc4db5403802611745cc5401940a284c5d089a0a7ff0f349fecc47152a42ba9cfc4bd273d3ca63148f28973b03845ce53fb889e1622942c9ff260a2dea45dc7e311753c265ab8f0901d62e72110c22125094fe665c8f28a78f1fb49e353f7845623829fad3f313d921262b58848a6934d2451d53f3945627f48068a0aa7e327944f3898f094e4f1a9f7c9ff13ee4ba44f253ed84560b9a025c6350886012a9f5cc6b0f5e0c1a3a0c4bb0e8114e62cf84af0fe6204440683211d76116c22892c91e1110262cc853908114fa652e85a50fe64f9e53888108813175c20453e59c0a45a2552c1a515494f8e0da8fdea7c32284109838a9aab1fa46aa53df808a394a9dbc4b502a90afe15f832b0b46228409a8213276e471c12f823102de07e41c5527b857e0cac2cf88a10b4a04d493d53dda1ae43ba9edc81f144d055625d84bd02a94f660de8128a7af03340678260881312d430984090a214f562cb84970c254f4e501881f14094f46508881f142538063c08e010dd94f3e3819122a23f08ec88f53cd84760c129d6c773275a22026d9c0f31b654f2e113829b1b1a2d0c47853c983ea0c029e3c22911ad32ee18b91011f3a32ea9e2c435278a117a585c2110e8e2c2a5ccc57f173216129e2c76909014f0e5948894a783227c13e53bf8fe6167c59e8ffd101a220460f80c922d23c22884c607021a44229dec4a713514eee38c832d102934e665c87471a714ee68808353071d4ede15f813503314ed65d4823d0f654ece25784e4a76327041148992a1e727141148996a03f08dc80f4ba5a20243ca217c49917490d2e1a5842ea27f1fdc0028635227d4ebe05b87f71f3a4dfc9d6c0cf0c31448e21d8e46a12f1fdc8914a8f847a2a3c84b8022a7571fdc31a84431e52417401c53a9816e1622850c22f2142005a9d3c7f70f5a15b4959539989324e629d0c7f727414e9625a87f7017e08f4547891d060e178c9d1c1bb004534c631b823b1a614e867238c83087644029cfc23d151d448e8779122a73b08bc7d590f2a7373aec40950f38fee43ca5d2c70300824e623a0c6351749052e0a58741201d45de00b810b22ed4e66381843b204b165c22f41cb839640929cbcb81200d4e560709393818a043a9c8c97f177626c29c7ca35170628e29c6cb09051d4e2e39a89dea713272439a89caa707007c2ed8c2aa4bf17244ea4f21845a1984131862b0c5a497a021c04304cd29062578a4090873c849c1815f10854e1e28c840b0a254e164dc92c315094e0e08f8f2091770c3c11482e4869722ec1a540338ca600ca9c0d10122954dfe53385810f621b7c182514b846a452a9bed0ef16ad4dee2238fd2a6f30e9c003537793ea0f34509536f80464cde17b843d0b114aee19188a0a53f05346c68227152a3baa7efc23d1fbd46fe25d90e388860e9c871847d216946ee25d85830afe02dc21b8016951f02fc5478ea3060216248778f9d01ae113c2df51779f3a106a848c3171922447a20dc6190836185a846c7b1060d41763a381bb18d53e762cb929e9e5311043a290e29cff0d4c73f4d7d8a3e35f275fc13b0a91212675190ee840f21241034bc18e6a300a20ac43d00450eb600a905c875325f45128d8d135d0ce65ea830503ea07020acc1d7067d030625a8589017e06c40d6800707be))) (q (q (ReplayFast.packedGroup 6 0x8ac506851f12ca0a8c02c80831ed501ee03d894c829f011c164854b191101ee03d87f7175e053c79d4f839b3623c25d7c07b161a1fdc35c86c523e62ebc8e088231f06276c4e9936913a93e0e36287f7238210bc36386b9210227b44fe89c712fe282c25393331f0644fc4cc896304524cd2999c6c50d7227b450583cd0d8e25fc3e089b123ba0d240a6934b12c5420636287f7238242044e089bf0cda26f2840c621085e1f0436386b90d8a42047c1913f238e25d44f293f1131e256444482292665471e31091c7278319b449e50818c421f0436386c50d1e4774840920fa41e18843e083cd0cda25dc4d4930512b608ac85782a3152a2dea9cbc3fb1c4d4d2e62b805905464f0446a534991122f6a99ec97913aa264c152822917654c66469890ca597147c1e686210f824b2c0be8934a597255c9fe89529e831fdc5b282b305b6154425e84bb1e8240ea907c97913ee26ac4ae852d02f940664bb89a9260a264480c895aa3bb1b14363800f059a04342a880a30c363f140779318a38f25e44fb895d132608a4187915f85522eca89fc2b90d8a1b1c007810d0aa2028c052861700ba166c028508192b225d44f289e7134e0164253822b029a3ad4377507d8a3e149c4ad5005821a15440518fc501de0e327e5c8d711c62b427c1c2c30fee0b6c8e3932d097a12ec7a0cf751883045c0034baf8d7247cc03d87f70d8e1b146208621241e20844be89eb13f627143368a09175e358c8f190f30a7e0c3c5d982a912c13cfe5c085ce9cbb39744bc4d63896a3f2c28942db85660b6a5d7c4b50fee0b0c2f382db175e3f3c2c4857f01960eb465c813f227e42e4003802722bd2ebe25a87f70bce415c28c92490e8243342c1924b08760eb42df80d71a050b6e2f3822d264e1ecc7da8635249501ee4a3807b129905e69cb88f080f72524362893b0e6a1a3c35c807b05b6479437d81790f821ed46b14179a2360f1c0bc8b35904228920bcc7c10f6a05e216dc07b05b62cbe51185f3904228da16dc07b250e01ec35c91931a3a1b1c362868f1e7e273c51d8a0513ea28a4922852905b646541fecfdb14250b6e50289f5145214a4518898723e60b6c4dc817d0bfe25aa16dca29146227d45028b350bfe0b6c4d08229165d0b6e294822d15a2238c47588bd15aa0b6c5c183fd028e17cc5d78e8e9e7f01ec79d417d86920a8c0be4f3b9042250a724c93d1c923cce41089ea9c9335fc8c98e49141631f48c68fda9c9331847248a0f144a4d24784c5c9120539268f986fb0e6a358e611814b9042282203dc07b095e16542a1861309ca1dcc020407b80f6052c5e6ca370d9b208c4ee414b8d7201ec8c986c70d8a1a3c0a586cd0a762d943e982970be23cec4e789f51462261c4f189a1173b08a41858bb28d9b2534279925512921b34558c82313a91b3636688e315aa46ca2f8ca050443208c4e9414b8d7247cc8c986c70d8a1a3c8fb814b096a42141e38221139e27d44c389e327fa26e2110c22109e7208c4e84221a4aa47dc8c982211396260c4da93fd13bd08868fb81798df641f20a5c14b173901ee36386b90d1e05e403d89c9130228ac5198a0d146e1bec29d820115c2266c8ee89b280f705e403d87ab0bde1ae434784f304420ae4570828d0a762a840a38c611426283ca1c8ab1201d08860bc86b900f61ea411091f30d8e1a3c5ce853b040242142f887d3078e015414b8bcd1476261c4dc93cb13412f368318d63179a46da6b1d1931362271c4bf8c7d069230fa5e6d1f711c623b456a8a6110e63edc6ba8cfc973b47dc5098a0f141650e49b38ab18bfa1b32279c17909e62b8429d893e89e701ec3d482210d8e1ae4362868f19aa3ccc29d85ff210a17c41f480ef08c3000c03641798d7201ec3d4822123261b143478179286908862ca85431abe139c5c684e51c0a4cf20bcc4ef18c201ec3d586c70d721b1434791f30442052c7998ae10aa2118451d8a0513ea28c44c3896b248a2f340bc8f4088c31b14279893b15c2146c15c84ef18c21ae48c986c70d1e0f3423084a7090e23c447b88d309f601547da82910002045c9a5866d138e35544cc44f38e5650c2230c4ef18c22804a1684f30bfa2f3203dc6c70d721b1434791c118c201ec0a791f3044228345098a0f141650e437d86cd2422238c47f8ad515624d9c5c1842b0572051c149828d0f624332110d193044250d20a7c4af0b2a053c2a1826f173a139a110cc61232634748f9814b057211844e78a3b140a27d49228bcd094e147c1e688f10442355402a8a4d1341118615c919308c227c44f289bd13da129c784822504520a3c146898f265a3f9c80183271f05118615c9193079a118424388f111ee2e0446984f3094e147c4708d6309f513ce500900713f911861e69193285a31f4253851f04420154526828f236e089472442219d8a13ec0a388cd051a0894470414ba3e631848c98d1d04fe420427992c3090e23c45c0900481bf4b2c4df407b8d8a470463085ef1a3a1b1c35c868f0aae0d0411091f31e66007c2308cd51e7e1caca1389c112f228345098a0f14161bec366921111c622944948ad5103a052c5c1807b028e037c1018993265a2bbc85f806ea84f1a3c36286b90442464ca1a868f0d8a1ae436391c104423ccc79f872b285633548f9894d0d8a470463086b90d8e1a3ca1b893b2326) (ReplayFast.packedGroup 6 0x342f7948f175e509c3f18621116e483c4f28a8112b2269c4ba84a704560d2402c82a31d6d43a610c81a10346045c8748143072607646554baf930227fc51589b313de1a841a48baea84f27f455089b112c627b44bf84a706920f34a13548f843206840d1811702de07ec0fc87830c220e42a46c9530456522e310895912ba129c6f8cdf107e5522614c829d12ad2b5e56b8bbaa90f18844a253dba7b628a2a37c22b11c2225c60a5095a12a4a1a7bac22d097a12ec7ba8c4118994256a379477052e0b2c15c91f716b628a44e28997135e474456d8349169634ea1f9c4a70c42213c546869325d20fcc31e872b2129521601380c70099520e29f9481859e1f52a3fc9d1098e255aa3ec17d12ad51ee3108d589e13269c4d58f09136151e6510899712fa28944d78695279551d622e9474a8ef01ec3e8547588aa1e12a39c30f176551c62aa87ce9927324c04e546f80f62be20aac69b12fd01ee03d891702a951b64ed8831144141964cd89911332264c832898ea87b50f451a546b9412376c4b0545f93aa26944e9897313b2255c253829b16494eb6511883113b949ee01a927aa70f1f4c04e8554a4f7000c25e94190b113d8e0ec880e82ab01ec3f981551ec616645c79429101a1c1c43785858192033c615858508da18627b1c07b0fe6055447486b92549358e0348fb497cb27943df898e88371fcc6f394291d75055603d87f324f605542cc8b8f101a4eb40ed8199189e0cd439180c9019e161430c84410836127a0cccb8f0b321fcc6e08275153a115c9818b9882ab055403d87f317ca3d8c36486c7287e358c3e6853f001a4a9445085a311ba09d410981d927c20664866c39319aa03941384f6397ca12d403d87f328be1b149c3853d219a14441ce8475254a23746ef8f62a8bf2f940aa927b20c601ec3f986cb287e358c47785a50a7e5174440880f0612517c4ff944f1445517ea2e90630c42515ca27897d13d6265c4ec8cff1765513e41489d112e626340f4895697cb055493d8be50d921b1c9aed063238230a64e68a35140628bc3f486210f762dc25f2c15523ee49ec03d8be50d8a513c614935ca89f517c51a4be580f61b2c5f288ef1cb7288c204c82913b9055603d87f31cb61b2415d81550811486e45085a50b460aec13a821327c20e4c1ac8110881310248e0c8251285396e204875b24f601ec3f986cb238238942cc854d171e106c5708e5b101947063f984b5270e14f403490cd0a220e7423a8007046e412c31b944e9c4b31849ae875b185330a46ef92a49853308c90e882521e625f44cb8a0924362892611c82513f5102693d807b0fe6102436486c70576280c517899f184605562cc91c102a9308e51a86210f7627343f4822913e609a403d868f0aae289c5b884ef096a389462c858b098e2314546863d1052308a5b8c9f3144e14a45089181233e44a2204d27b00f61fcc20489c9146a27fc5158981133608a436288ef13de277418582a5176630a47fe85991052288a204c07b28be2dc4362853d081251a657092a496e3366425a927b00f61fcc36591c11ac623bc62c85a51102203c184945d0c42515ca3184ef28ce51a45b88a80a8d351a44be899713b225841558bb2a8d320a44b9898d03d236f2a33d0f304525196414898ca8bf49ec03d8c6117ca1b144e68a03145e267c4c291d50fd21eec310822911ae238c444889517b6308e37a88dd13c12f9603d87f30d962f945c78599275a20325f2c07b0d9623bc630927b0fe61a3ca2e945f17ca204462c880d0612129437a8c2328c72714a30c8291375308e90e9457289231846118975131e3cf44e84c238c424cf46118dd70452427a5f2c8ef28ba1fcc2c585a514be22045f2545fa8ba1c047fe880f0b160c2452f545d93b6516e4148a2094bf35fc310944928ae297c8e18c1a94bf297ca2cc9eb16e320a44e84a5f8c424cf45b88903079a22fc40b8a5ea8af27ec41489d2a8931ef43dd8990a4f701ec15f927b289151564128a22a4f7513404b92a4857f1fcc2cc8b8f101a3aec22884572606500a04bc2c70fe62374189927b057e228439d809721ad055694d815518b1514e3dd8b2ca8a347bc5cc544980f65134365911d28924a92a27c4470026168c82d8b4ca89315345c793d51d754476a2687f311ba0b0c6e0832b0626228488e81d921ae512412f544d8fe645ac450910ca8971b04159864d180d5126014804ca88f46149b38a951c694e5e14d82a912a531ae72e897512f231ac4c1492595c24802421c7f713421b044c386bf13ea00cc94d82b912d6210c9cb870b1d960c2449251bf8aa2043416690d9003e3f12635c62528892496085838d07260d5c10e48438c5219848df8843156e1bc463584410eae0d5c7038925051951166f88486a8870fac24050698f8e41a2a20d3d1103e27cc8cf9066a87f12d42c1857f1f9e4922a1eca11140628bc83289f2a8771ccc51e54378e6628ba96fc01f25bd242e4858998a80350044b5543588ba1ca2a19c20903fd3c864c289b715b2267a326c64d0c923c82747c22d003a0d640b48e8ea86312bc2ca854309c950ae1e684a7284f05349a55407897a12eca0353f1858641261189048a6d301cc01b5335a496338a999c1d103a6099289fc54d171901ee03d894ca10327ec4158a0280f70db403d8946991320845114baf9392)) (q (ReplayFast.packedGroup 6 0x322c6f38711101a22843e781d303ae15543c28411186d322e8c388ef289a1fcc0ca858b0b4a2284440880f03a6075ca2f877d199a1d640fd819b052e515c64584a7078727544148a08832b1fcc4068c591022220438b84bb01921f443e783c30b0230ac2aa888b08ea11b40ca8422a93b26fc4e289c1238626ec4aa89a30b923b72a2fd49b1a2a517aa4dd465132d517ea2b918728be417c6458829094e2822645c6fd2326461464589a51312254c4da830b2935322e37e919300f2264c4a8899d19163b62a4dd3c711123982a4cc7f328521c4475c5497945a27c45d9898299171fb475a45d3991627da04dc07b0ba62c4403d809b0f9d51de54a8672813751dc94382b90136174c16682cb05860a5c277807b0a7a472c56bd1f7165e418c9e08ad71372261c51d89f50d364e14a23ca951b192b5e8fb8b2f20c6478c6648ad7061e4c1a56bd1e3104225845408a25135e25f471386250e6a1a6c56b52f3a5e61a6c34b8984a5e727cc34c8974a50310540034fa988a2196a377cc61137e27fc4fb895b1352037c4f28977260a01641e686ef2696226c3cf92f29a3b1fdc94047df82663ea23c8c51d0f21174e03d85d315f2174c03d848b24ba174c04d8d1d129a1f7ca239495903e2842a23c7df126e41bc03d901120c624d418783491e0a24ba89bc81f14051f7e03d901120c63aac3ef89c11356264c4ae8349061e0a74123888914c2337471a4eaba02218a437f93c11e52196c2a6849b1d56525489b47df80f646148089063288e27244df91c31316268c4e589550fbe148414e805910ba0202a23c07b2022418ca23899b1366259418783491e09511e8c2807b202224f425387dd20c6511c4c4899d12a20d243ef852100b2225c466827909f60a5c1e687d70a9a263aa23c4a7230a0c3ca2389b50c4a52063d288730495511e18784a700f640441a48f0512ce18943ef889711e2511c2a68959079a3374857894ea88f1f5c7a482971ed6253a782c29d1e0934764a68d1d2395331e2a98cc6a617283450889790d32511a68ec5d3013601ec77e8d1d128d3bf683193c129023bf44aa89bf138a4c2c8e1898b13460a745924efd8296478c6648821135e3bf44b054959e9208642088784a903154c3ec4d1da60e052c03d85d320c6461466484a71a3a0b343e8547383fa1d6268ed25d1042478c4d78a2512c20d243ef8897170d174e04d807b250e174c5028a13094e347490089e3142628dc7a18df90cd627d400689b912d64e4c1b589869a3b48042e989e3139e2684185822924ba281450984a7146e1f1c943809b00f651cc7dd8ff90f9e261c4b5854d1c4e52344448d1d1476189446b5473a50e174c4d0925d1426281451b809b00f63d0ca3993c1a7825232a39cb0d13c6273c18584a70f8e28eca39862512d64ffc935c5512901174e04d92870ba6480403d8f431bf219ac006939324d6524e6fc800d2726318468a942b904627744e989d5134a255c4e8942b12e54e4e09c82c71f52068c0cf820f02dd19ae2a8866a9ff315447fc45d38ba648023a9c619272616022e9d25d250e026c03d8f430ba63eeca46893f128e31843ee925d104626ec4e989d1131a277c4b984a70d3608a4312873528890b761e6869b05ba1d4aa46c7f70c521bfc32d865d24f23852a39c2291cc2222446b86251291174e03d8f4318c224fc2e98946a513522415089508ba7418c3e887cf052e154416893c10ba626ec4e98957131a4a2446345d3a0c651cc4df898b1346174c4aa5473a51224f449a84a7125e2bec44b83f50fbe39844ce54138fee18a437f865b0cba49e409d813321714f063fb86290dfe196c32e9279026e04b485c5353a4f23d769718f5d0de14b2e16787d0a50318a4603509581a203d26f8c51f094e1f1c3108df08137026c4a650118aa21f6277ec22b061e0a744634ec1a4521244011409b81360db26fcc2b30fa12bee11582a12825026e84a91f300f651dc14b893d01360ae483582c305960b34588906315f6271c50589992502258a57dd06307e622dc4e091c3131625c44aa89bd0946483a1f9ca0d09460fca45bc621116e279c4c9947312f122de31087e31172461425388d711c605ca1f9ca0d133626044b293c113dd026e84a807b16224254a3b893d00f6026c15982bb057a0fcc4e389c12386262c4b889550a42483c7a189bc87e701ec3e794770136146c15982bd23e60a5c6fc8932813747cc84a9477127a0a5c03d83f31392271c8e189bb1346188445b855105920b3c04d898b20c625c49a989bc916f27044e4807b12aa22dc4de854d202122de29083cd18ae153e4668b1b15f50fce4a383f3128910662a6855113da258c1e68efd1db10fce8f9909528ee4b2c49f86210fc6461449e807b094e22dc16482cf20c6238444b88f1013633ac28f83f28137126c2a7861301363b042138395083122de3f19185052e01ec80884a3116e5232808c49b0c36184c0688f9d021e007c00e901129231e143c187050eb14b2e8c2909528ee24f403d893f23e6146c2a687e30aa2523414b88b79a2a509c831822b058e269c4b788b72595509e253862111c2225c4788ed907e6269a9e0c4a7241f0aa45954eb7861e08a43f1851b1d6e522c90791c71501483e31084a711ae238444488f11c4e0fcc4ba4eb793ca4f044fb4baf8fae14ec63085510a9a) (ReplayFast.packedGroup 6 0x318420e92a496972f6c5a58c468c7b28bc82c863c8013154c00486c91a6a17ac07880e7191918f651789f3201a240c31e88cc82e72a340b95479854e254a9ffc2cf18e9351615d81e50aaa1f4a0f2c6c903c9107620e89368c7b2e0431e858b1a89107603d85c1045224f43df9287078651e49ff8d7f083a274452fc3cd0fd244a220ecd7f094e322c3f987bf0452297c3638fbb083a48745d383cd283b20a44f54a5f86160904a2e941d1172162c52f547987861efc11484a728f2255c3f488d7117e3ab2a3cc4a70f7e08a4185944b28df398444487e911ad512e41489609be3269c6f889b0a67b279c185933ca83b22e43df880d283a1bd44718640a83b09044068ffd0dea3cf4a0e5445861608a47308bdb129d322e35c8c8b0f9d4b2e36392caa853000c002823ea83f115c25053ff8d8a51e29fec6c70ef940ce3df90328333066446e50198f8e4062934d1b124d12ffe4048bfea7971fa49fe52f58f7e4f2a547c7fb151d01fe3df807ea437166490d51638f9a4bd2838c6ff22c53dd634990709ac7089c6b14bc9896a3dd211cc00104711936325864c900b201464d46bb8d762f2286ac32921a94ba634992e8a3771fec8dd53b38ff64e7a946c3e3251948be34c922ea55718d49554ead8f7e3ab27d9c75b27653abe5cc8eae9beb1fc46fa4af19f662bc28b5d16b18a24432041c521010540663499018a3532c348d45269a30a49a25a1c7bd16852ffe5378bfe9be31eec6f853fd8f9651ba9f0c7c728894ebe3e393fea70b1f049c24a8f817e2a3a82ac62520a901fe3e5807e90031ed44004c099812512a9a5c7cb26954d9e8c29366a6ff00449d7532b8ff24dfa97ac2b926554b8692e92e0a16b1fdc85a46e38dc64bd28b1c62922c541c63da907090970aa44254e5f8a86397a782c5992939358e3df8f04847308e46b151098c1244229efc7c927f91936313864ca3bb4774808529f97324f82941c2a5253d424623c9282867308bc19c4edd84764242737c5971cdd202e2538edc900b202c40250678f76419a872c01521c919b63db866ca1ab004486a4f878f7a3e1a5acc7bd16b13a861178ea09cc31efc73048498f7641a22b4c5691091469e1a991a6a5d31f1c9744bbb8f922eea689c0151a2500e63fd8038a6c300549b0528d8c624a32917c7c9245d478607991e0a5571eb4955530d89764c329a2c2372689460e11d9182a41f14b490751179016445a39cc6250e71121e3e3848694cf1fe453350ab8fee42aa857c7c9215d3ac63f98eb09b0f2bc46c345458a8a4f7a69cc0111a712b263fb8ac8a01b147c80653e38ff24f8a2b6c7f10ad94ece33292bea5671fe495950a18ff64282209c7f5082540268048fee988f1f2462342038fc6080a757c1db1d5d3ff63f88ffca60312a48a94b938c662e4a876c52321d942ee25790baa1a31fc48684d758f8a35d2759c7f51d654a261b49288a5ff18b4a0f522d8b3e4eca905c7f328513f7e3fd8fde91d31fcc4744c838ff2320a640c7f919014596156922ca25711ec9054fb38fe645927cac23122553e4e2718fb29ef30bc497f4f6181c24c02794c0e11f25142e2858f789bc70e5c7b04b9983b63e520cac7071bc5026e37f8f2880f701ec04d81951732377c9528ddf0fe6166415f8b8f101a313c52e80c9019e1f3c2c086190a9a110424f53538c521c1c32d93530cb952863d684bb1585421e28990870a314fde3df8d549ae3461c8ea8a1112d246046b852fb945e1eec9fb50cda5f626ca7cfc9f713a6256c57d89a89bb711443914ccb81123ed2614c2291ab12e660ca809b00f616145cc848b254916163f98599057e2e3c40681db0332313c2c283349733065404d87f31852332c04d807b18b21f3c3e887f3101a20440ed84bb096a065462e8723153a116c22b8b99003e0fbc6ed8c4f05920b1c7cf4ddb859a0b2c7cf4c29832a026c3f98c29199723a49524c298136065403d8ccb04da418c95282cd0bfe43343eb945f0aa620946144ccb8136065403d8ccb16a244749524ccb8b16065404d807b20c6332c866945f1bb61f3c29e949fa42e51ae412927b945e267c4b489f303d2261290bcc231405433645088dd03aa07642d1827505964f84866819a9bb71bf490e945f242e20945018a1112d226dc8c08ed099974a940cac09b0fe601eca2688ef032a1c047fe880f0b161664a4e8309187210746a887d1052e518ca4d82291bb510763f98ffd0b325274a3c87f31ffa1c0440788a1289a1664a4e81d30efa1d1c3c281d711de1fcc3e887cf05a210740ce816f0ada18dc6654195813623bca2687f3032a16645c7880d189e220406780c90c3212546154195813601ec3e78c8b032a12d461c949d18b1322e3f98de70e225264406862b1142075c0e98c3722fe1e120cac09b00f6322c3e882971aa223bca2687f3032a162c2d185a511422204407830903a61df4666875924f600740fe81fb00de0a541128ddba8ae526ca35882913aa376c4ab4c8b813601ec645949f28f25272a4fc8ef0fe6203462c881111021c5c25d80c90fa2160461582cf283200842369142a93b1fcc2d185a51142220440781d3093951e62a987cea8bf1bf4a3c8a229917026c477944d00f6322c25a8c390fa2316416885a30b4a228410a8881093b1e14666849c9917026ca26906311de1fcc03d949d1a2a)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc651489b9235214743f4834b290225aa16dc7f705b61eb49fc409791d2025c88e4e2791e242ba663c997198e46b26b2c22520ee418a663c8ef194f478c4d04c8da89a4a1a634cab11425210e004884325492ede4b9922f13492a1e16386c90fa124064b189b111f7232c5d68afa916f347416d4843a50e5134a4d434b84564c644654243a75e284a004c07b0012090c1a589368c7b1fdc2cc870710190d2e2ec85db0b820d2c52f863d146e0c3c9988023141a27fc2e08241014608444b28b9b13660ae46fe835723262c2c1c8463d94be1e843cc8c6104821884312893d116e23ec480863d142628eca1d89f5201a191c494881d2586210c245463d861e207ca4a89f3201a23341fa8cdd001e26147138969021a0b3431e49018c42217a47dc241014623ec6fe86b92782323247dc00d048228c450589ed12c60c3c80688cd07ea389c653897e916f3184120854d116e1cb442f86bf15c240443eb829711f64b0ca1d8987103a2edc9c248fb861e23ea42fca31103e28ba396c2cb1da518f62a88d651f890d2e1a587f30b32203439691f10c4a18f43838a39104e277a31ec6210c791cb66458ffd232518f64ed8827145d0d2e4a382410c4218941a592010e5a1ae49e0863c8e5b4954518434b8bb2176c9008625290e0d2c37f863da47e28ea1a5c85f0045090e4a3893700f6002463085d90bb617042ab822904861fcc2cc880d10221bd40ed8a8711d2377c4778dc104ea30c490e85b91bb6115c8ef8cc71ebe18f44f38a11141650e45078f3720ce238c1e588bd155e20741a5872c8c7b129c31e890d109e23847d988d315262404493900d13e2008c4f68bef157620746348975034a0d040a38ef09ebf153430e8d6187061f4a663d21d18c227dc0118a0313fa50b45008691198e146c2a6855113ca499427e82b906ae3582663cae10c3a26a406f810d103a256c494829d28412a1e3f98599101a20440ed830918c209046278335019e034c5438e25198e127c30e851b20e21fa47af507193aa413e4138a109ebf1efc1148c61094e2e9c1e6919f1e1f209c4e84cc79c4a1bd43f48cc7094e475477ec82713a93ade36487ce998f153471287bf0452235c3d288e111c6222444f8927198e3adc94d8d151d56505a75bc2290f9e1afc5b88895288a25ca663ccc703ca345498a8eab8e662072712c9d31b6b209c5014a878fe616644088241101a076c19a80cf0dea08a46308c8b0e0230c490e893d150e36d44ea89e7141650e41a28693103a48444944db5894e243447088d3124e40344e8942f068a2072543c54d1d51090e03d80090486253245bc0a30d8a3512121c2410bb617642e08a87127a49741148c610fc622dca4a84a7121a234c8068243103e27ca121c7e30452525425388d711c60c3c2a6824320221f5c15c88fb903e4c5245bc7e304822a1c49e925d0452318405188b70d721b1c36288fb1b6a282a47dc7e3061e08a412088fb238e279a47dc4a71eea235c4ac89751112389a45bc7e3061e08a463082411a8a22dc6da895d141637f475589ab28720d2447d90329b6b129c251890d174e234c1e693f51b6a25646fe8059134d22de006822918c217bc120863b18923adc3eb8297057222da6a2c54d09363d240058fc08147404408682cd0aa25204363800f1f8a0294051805d0046014410883571ead329e3638c49859643a47a44a878482497449e893f18c2129c9008c49150e278c51887e9068a35544668927201a20744fa872b248a126c8384a87894e08a418787e3121a235c3d288d31112227c8068ca70aa2208c4ed89d10d72325482787d712e6345454389a4994f2dc435c88231e862742624d201094e08a46248ca713c61fa46aa88d7119a22248068bdb13ea32544c34ca78aa208a41878f750046208c4e886c510be32543eb86f512e60a5c48c4c49a402129c1148c4913c625ac185946e9893129c114830f0fc63dd446b8889104627442a68247052e3c3a42fc6c50936217a5b8c9db1cc2258a59ac20f27f9002603d8009128e2dc452f89370f3e18843128b71239617044779225166a52046539058966b23bc1208c490d724f0459a8a3a994f23bc1209187189237f435c8c8d1dfa25ac4dc92c311962eb45c34c8d94760c3c9024c4b8596086466785eb01e6329a624d1e514612dc69528621250e322ca2e4a5f91d2377c8c9441d8f0631243be4009928e01ec20e893f14be00244e688251389002664684a70f7e31846878a5f0b8208a46258d45239623a46ef88dd243a1bd44278a8d23821efc5b88a2f001249da6a2c229094e1efc6308241230e472c4748ddf11ba487437a88e1109e23345468db500aa3d7c1b38d451c4a28bc93bc8951309312e6468d0f14be170412080f301e2039c7af82cd239623a46ef88dd1b820e441c681d51732376c10e91df0012312c9ae4f5f8452129c3df8c612396377c90e890711c224a44668f5f1ae23ecc40e882524ed3d7e15c8d451a99323652f9216806b161c01a8f5e94bf31844778a5f260e273a52fc24111de49742e08c8d244a52046bf90590452527452f89f4a93b129c11487e3174e0f347995481859a4b862a98f0ea44b23bc9124c8d91de48946469059941220845094c8d8452090492e84a7191a28a43f4830f2901323625391870452090492e88210fd2235c45f92e0883b) (ReplayFast.packedGroup 6 0x8d46c887fb096a5084829901f0046001c21e83df0b1215fc05b921b0b7e115422c845d09021d042dc82190d8e1e12782c9c513b226bc623897c959b1fdc25a86b90c521bfca0987b30cba14f41278acc8acf4a94646809b297601ec2f092a52052418c9438c8b0fe6159c61c91932992169478288810d1e1b1c407945f289e0c2429f87d3052e515ca4d9497105227744d292f512e553263f984b51022203462788810192161c2238003000a0e9411f904aa8cf1b1ca4145678fee026ca5d807b0bc617842b392a4a05340a4a5d92a501363eec61c8dd5289f526ca2b945d289e271451189d912c225f44f590f306160aac6f7544fa89e20a4a3389ba8acf3ff445085671a72008a5a1cb43124d531e11787fb264602dc9e454c58c5a41129e4d3c906094fa67c093e8a9871fec31a844326e61d1c78f54c188aa52fe3c2877b03e2086a924c3a507424922a5eca2312fa1a6c1d454bba54a4a1ca5ccf5f1f16169444054b7940a25ac83c89a11462261c4fa87a3241d492625a92490b11383611d8e0ca95728c44fa8a3b0d262b442fec5fd1705508615d905326e514be25a85110a2650841ec94aa8a5714bc4f2852b12b114be294852f12b54ff625a85110a263f3c9fe54b593b626c4623897ea9670b2441e54b1938a27ec4ec8961132e0c2c730419f8d820b1c0cf54af95de09c452654ada5e628d44c086a313dd31d615d8c74a9573a24830c58920c2160aa54c4b50a265084744806d0b122d3400f9060a0a708d41ad9052a94f27744c6897325ea277aa52c299053e25b25bcc29916f1528e4d889b50dee26daa4ec0d300a5524e0a6884aa90f28d44cf898528df4a0c51c420d8ff60834409843714dd508625a85110a260e749fece890b114fe60eb8144a7d3411400353cf896a14447e7857ea783076c19f4aa383b62a8a42ac06310a94ebe22d83c4a7274fa47af4d998a7e12d46cc80631c2217847f2851497af18a43fd8bd724ee161a9c2c39306aa3d529b8ce631b3d4d760e582fea62b18843498b2c8137026c41b88ef260f2d6c4a152fb8d8a122a96ec6c7163d4b661b6894ca577110453c5123859a1552679d12319e549f647491caa4ef02dc7654cf394ee33ca715c2cd1c55448e3849122a44b46ec003517d845e1fec31b81bd242245f43a28023017a0c149e78faa8137026c64692a49077129c41d52118e8e06ec8be51c7839604fc0eb8fdea3834f8c0034aa38e5250d455150e38976110c5eb90e325c649f482b51a9802204ec5624fad845e3eac7d682610276467ea428338a23b0f348574cf38c521fec384843b25c642d45eb927d19e6162405f91eaa1d31b041638e9ea1ab1984020865c813740a404d50779d46070282cc2d10fa140a69438c8b25493ece7ef8006810b232443180849f0b18ac0034f75846a0a3216dc6b905b537364bb82a513524c141138eea972f482c537409b813625120b9c235172d026e04d8943127e24f437e894b128e1a446e6817311893d7e3fd880d2576203a79cc44300713bc622186f29d1b32040034deb875a50d204dc09b0ff639247c585a30b4a29bc6f54e499616253270cc235051e40a414a4cc78c6a3fc25e6c7fb08824ea49fc4b0b904624e213fc07b0bb617643f180970b8209fc5858bafa66228da585c09727a2210c1a4822b27a647cc3f48c61094e0db4518943b0c42420a421d2dd137109fe04b91f300f6176c2ec87e3058609fc0118a370a9e4b643478bae84ff01ec2ed85d90fc609fc49e47e385862b841168b09051a181c79c802284ff09fc49f454f84221d1c5858393159610bc654427f80f617641fe809723e6170413f900d0a3e153a13fc09723e60b0c03d85d90bb6269c4fa802306922ebc108868f0d8e09fc585842f15960e4a3c8c5511f89090e121893687fb1b143c8424392660ff420d8bcd04861894900807b0bb21ae433587912826524c51d4243a40201ec2ec86b90cd637e43c89493001a4e4c12147918a9a126c3eb8fa31f8117ce2a68acc87fb251c499807b18c217041fe85f30fe651342cc880d102237d437a8c5d1d76464c90e8457257e1f8c68a8791103a282c50889290f761a4474647e38fe616644088ebb153a37d403d85db05664a6c5e480348f23129c68a881d1252249c32392fb201a1e443dd89ed0a9a1cec74b47919a2a207449489070456209c4d245f398d21fa4a43920123e60ff403d8c610b8217cc6fc8fbb0d1e1b147a08c1326e117ce25391f30be6278c4dc822b101623844b588970cd6311c36389868be7129c41189db134a3dd44e886c50cd6255c290834a87fb274c2f8944d1b69067e09c87df0346067c0f6816e85b718a470c409b8012210c16d8a5f165e210c00483fd05b6297c30f807b0c4218942f98a311476472c161809a8be7002442182db14be472c004884305b60ff4310903723c9164e02c8d0881371bfc04d86b90cb617aca0983b701e62b2c7c243fd85b6297c65342db85b6288c4cd80970be50b6e6638097239624dc04b807b0b8224f47af85eb0b2637f42458ae11f761a3c362851b0aaa435416d8e4913ea49141fe4593812e416404b807b206e47cc49e8c610b82129c7789037127a1edc3f184a718c22be436289430b263c24115890d167e1e427afc93d012e01ec07980f1149a40dc82c91f318c201ec2e084a71e76)) (q (ReplayFast.packedGroup 6 0x160c2bf925902d608bc05e80b705f6347400b80072866105268ec01508a229fa390d1b1146e28f451d92450c4a3862246cfef0ff608d415c8e01091a3dd441984bb000e047c8bd437d968600d401e8d1d06fa25343fd858b0b2e3e7488093e30e42407c3d686371d19407e95386f51f0b207ca1e47219f3a4f8c3fd8c8326c63a321bec035007a34749e9894d16863fbc7f5800704763e14421872106820d541a98023088247ac2c08abd0dea0bb439584730c3204341be94851f3209849e8807f131e2664424899a8e433fbc7f58007037a18dc11d91f3129a31849d087210dea1cac9988fdd903e51045174fa9844e40ca7ccc81f12d13e161a882b90916407c3654d1d806a2d0c7c28f99088233cc68e87b129762e927cccfeb1fde47ac93b85809f0b33cc31487fb0b363e7476581b5254e4acc2b88a6a9ebf04ec9974f399f3a299a790c81f21b93a36003863508863fac2cb83c519d21d04a0583ec9c33284c50289f5094e1a5c9f047258ff61604751830724f206dc08c80231f3210d4392448d89760fac3d88fef0ff600d470c80b70afa29d474692c1091a005c1de81b102620bfc0ed8f989d1b1ec496692ed057a3d1a70cc7b11fde1fec01a8581060e29dc0db811f004638647ba846d00de022c30c4e01a98a3e146084deb960e3a3268ecfeb1fde1fec9f44ba98cbe076432d4b43806a2b5e01e9200959b284c51b89f512d6261c1b589b891df179c05e93b31d191d467f780068bcf007400f8f38887b02f43fd93410b064e0c93c87ad1f510f7e1678cda856b02f400e87fb046a0d7470c83071d464ecc180805f1f3a46ec69080071556047c9c1900b0137004c19f403d8ff616645c78f5f1e2a0c945378457153a186430993410aa2043a01ac09b056a30e48e5843d0ace026c15a8c390a7a0f7c01e921d00f6178c2e084b511ba025c6e085ff15c21f4c396803528be418c69491f7052e22845cc81d5071e0d0495f8825103a267c5a18a2e887b159c04d82b5187249f215ac03d01360f7c2b382b511de4b742ff843d23e6179c3a88af9171a1a3c28d8fdd1042271451189af12c225f44f5817d1441247667187b3175244ca3a8cf21296d179e2b382b5013617fc1ef807b0bc6178415c8d1c887b026c2b382b50bfe4b7447783df09de37f435c90370fa21f3c14b8ad6856b00f404d83df00f6178c2b384b5087a472c46e80971b8217fc69482b520c600d44508b9903aa0e4c165949f28bd00d63f98811065a376c01a42b58bc61784570848b0a0a0ad4365443da4fa159a15ac2b5004500f604d85671bbe10f42b38ddf0fee026c1ef807b0bc6178425a8751159a247496e85ff1bd60b0c2f38af9171a140c011803d0f5e08cc00384430e824b8c22d909c807b1fdc6638ce30e8e0844003803d197234a470081f507213f768f98a37139e261c4dc8a3113ea05f44b54deba0c6008c83c87470422107434791e3199220844b08dd3a3a2212c4be4dd1a0de2682566c3df0ace026c48e92dd159a1ae4a46491d8ace377c8e547518ace377c04d83df00f6178c2f082b9123a1d442ff8d1d804631c6108835718e11d463fb802306ae1d447038007198e18d422190e31bd6477c52fc01300221ca248ec56705721fdc04d83df00f6178c2f084b50c521ecc7098237123a00cc011800706ae110c3a0850f14bd247648e87f7013612d431487b3046e159c68e82b907be01ec3ea8d950a0a49e49b9835714bf0a4c0f981fb0de5247604d856705720f7c03d8cdb0a0a0ad49b943df813637441ef443d9872472a1efc56707be1fec04d843d234e4dca21ec43d20a6297c48e90870136159c8298a5f07be472c2ff85e30bc21fec25a94c50d7240dc3e887cf0a0a222c00393730c560d4c1088d951b261e0c1d881f7277231ec535488b8ff608f405f8023006e4f240698fdc87bf159c6e98a5f0ff6026c21e943f075a247482984b511164ed41ef823b0f6604740a49087a33a3c86410945e87bf17fc3fd84b5000e49243d983df06aa0d4c9b743df896a001c3fd929f1eaa01b484385190b120f7c7bc935e9117026c2ff87fb287e12d435c87d1270a0dec1aa835328ea008c2df888b2751247604d891d1ba330e46e943d98a7a1fec25a85110a260f641ea8e0d096a001c92593a506a62a3a48eca5f087a1fec2b3809b096a374c48e94c31ba238340034dd18bc61784a2793a4923b1fec04d84b5123a38346e887032756001a6e9ca5f239537463fd809b096a486ca1f4a5fa0a610f43fd8567013612d46ef88e9205217fc9da835506a6297c29e8dd12951297e21e809b0ace17fc829902906aa12d447487fb1bbe4ed4036835314be0f1c6e94a5f8ace23bc82994ad012e23a421e8ddf28be297c79094c9904a28d2790c6fd104a3c82a5dc355289f0d4c0115421a5ba472aa09c9a11372089c4d089b912d60a741b750538136159c96e905323954e1604d84b50ff653141d693b3253e01b484385190b12001c05b9249072a16fc22e865aa53f1fec00f801d017a001c01c81c1089e29aa769c53d1da524769d280bf06aa0d4c48e8022a43716fc05b8e090b11414e16588dd06363c542ff88a1253e084c9c2443d8ace0d4421e82350572026c6c88f750ff612d4608812302d207b40f9830718f60e42814c8051e2910f604d8567057220cc03583510ea2) (ReplayFast.packedGroup 6 0xd42f383c127320d0405e87fb18c21df43c284830c16160c8f086e3094a1ec4182830923e610f442bc7e3127a24fc28d8419044e25444c7899b133201641e686931c5d10663ee89470a361064a13948a8fc7284c50289a11ac625aa21ecb0513710c9e05e801f0d8e49ac7dd8f8f0ff64ecc47780710eb203d43e7860d0c224c0c9c184510ef5026e01a81970d72026c19385d90bb610f43f180231216215c78e81ef03ea22a43be87152141215e3fd8ac5016e52142359361002e126442b88a8958b08bc5ea83071f5607ac4544ab183de1e0a3f1c0350fc6065a300c0051b2910f601a83270bb6176404d81970d721fec935800d033e008c10788a90c02166c05b843d06124f2411e87cf009e181c06c443d832e00d47c7809b064e176c2ec86b924d600340cf8023087a46c410788a90c0202dc2cd85c10ff62b145eb8f1d22f22cd40ce86f5025a2ac453b8587085631fa5ebc197006a026c19386b924d600340cf85db0bb2008c21e820f1152180405b87fb17ad31fe49e87a118fe089c657c823131931fe4d589b3134e26d480687350da2301647e88cc97af17049358f8f0046083c3e786050f0607dc183822515632b141108b0515622f5c4ab8b9b13192f5e405892e960b208c4d24ac593c626e41a39268887b1bfc314905c864f026c0cb86b9006a3e3c193843d004212541b293b3158a1f8c37785970b363e747af9058958b125435c926b0dde166c7ce846b042a3332377c7fb0c324e540878583019e32ba21ec035032e0c9c21e809b0dde1f8c5628023160a165c2cd8f9d12123d7a582cfef160a531c099813b24492dd67f781b7035a4892582cfab063e12645ba4ac58fc6242e35c90588fc71ae43a9c5510f9d1bbe01a843d0d721fec935800d0046083c45486010b3602dc6154601841e1ae42358017166a04dc77b819c887b0b6c37f927927562b941de84990c2615443a943278d7200d47c7801f003a1f3c193843d0eb2166c305846b0ef50c9e16d85e711de49e457291ee8137065c35c80351f1e1fec94d8c751bf21f3c3e8948d064e17642ed860100460d6c2468e0101363014445448d8a164c3204dc2350ff63044700862b017e026c7e94327806a065c63a929b0d723e3c15a8327004212548a184790ea6165c2cd8f9d08d61e140e88c37158a0e6e1cd83bc864f00d40cb8f8f056a4a6c58287fb27663804037930c85bb284c51b89f514760b744c34197806a065c004807b048617642ed89330fc60c9c13f809706fb273440f89ce864f00d4004824312660b0c03d85db0bb217044748cf3001a41240cf94ad0dde0c9c9069495094e128c8d243278fee18a4193837d091a07bc8fc839302163b2a246c629071a0e2c08581f103d63b2c375437d86ce1d5c678838a864f18a43fb8acb064e10ec38490b8832f00d41be85d90bb612340cb86030b2e3e74011872184124ee20cbc03506fa17642ed848d172e17043fd8f150e42008c9e9884306a6469c4a693d1094e065c7cc8f27119a2e0458d8ead1215065e80882cd021a15447e286cb032e0e42390c035091a3c541be85d90bb62e5c2e087fb17ae41ec8d38c7f0e4133ce80882cd021a15447e286c1001d31fe66e800f0f22207c7884791859a04343c84bd7891a1fec679910117ae08bc0a482c318fe469c09d91311d1b098400b8d1d819a0e4a5ebc035091a33cc880862906fa17642ed8b970ff633740078c7717ae15cc22192ae97af33cc88086290bb23f4c5eb90b5009e15d4765810b01b131de1669004972f2b841a882b90c0e0e447ba81ed0045123601a848d0b324802246d20106fa170463b848d172e00d43fd880d0dea386495f926524823474838884923e138964138a349c33154477186cb0f9d31de9c99200891b4804246837d0b824afc5cb9193006a176c2ec87fb1022203494d8325064229bc22884571fa63a5c685851b18ee52b468e90711c4a3f6c6f5c3f31455347678789f28f3b1e743f28a01292e267263bc235057605cc138828e891b08d401a837d0bb21fec6638b07091a303431b9236972f2d0c900409b888e3a8c04d4b438ff62e5c408448d806a0df42ec87fb046a30447098cc70aea37aa1bec035007a0df424686f9129a2d0c2c58f84968700d401e848d27a625341be91b11686318463b94ad0d96122c57c8e19108531de01a8b43091a31dc01e93d3129a0df48d887fb18c20b2c3e8868f1a3a210c70c822f02920c5409a82610256467a70cd3d1094e464c37c91f31c3228ac9a8899a9c334afc37c91f31fb934763fd93b710663d1c2c14c77a022154477186ca98d70b2c3608213026e404463b448d86fa00d45a1803d0ff63374007848d0b2e34741a891bf18d60b0c8248fac98d731ac3904d1d806a12347ce859b0b2e2d0c66e800f007a0df43fd93b326c63d7c7008721237e31ae7798c6a8e4b4ef44d5448d806a2d0c66e800f06fa00f4246835506a20d4c8df8725094a29dc9f88c6a8e4b3fbc3fd94c5250215fa246cfef006a2d0c66e837d0b7200f424687251f023472392c0351fde003c8df807118f212943d88a770e4a521463582c31f2931ae8d8925d18c224d44a392bf295a31ac948898f12a2264c47b83cd1dbd31ae1138c6b1c32284451c89f30c4a4f8270cc2271a222522390d25d1372268411387209a3b3fbc3fd94c50f66))) (q (q (ReplayFast.packedGroup 6 0x5640cb80351f1e026c2bb868f02be0d6c8ce828b23921dcc49a8bc900420fb400e803525a61d040038fef0c162aaa145c35b051633cc779415f8aee1a3c15a802107da05640cb80351f1e026c9d98a99239224740af919d1de70884678c823155327744b9898d13be4bd44d2415f832e00d47c791b101364ecc15a801d004205648f987fb046a4a6c59a806f261a0a5460881f302be18e41d282ff0afe0c242c58aa9237a2482554d23f10061bec92a4a99803a1fec3778f9d035a082c3c081ff1732324417f823502d515de15a802107da05640cb80351f1e026c2bb919d0ea612641e28a9903de07e43be893515522f265e48220955332e43828aa90b3612f45334bc9928a22e441194a69553007401087410e0a001c0a2863723052a6601a8753093215dc7c78a991537182c3e74a998ff62dd454d80b7002e082c3be81ff278232440b5491d9a621d040034753803a1e0c0f7820b1f3a1bba2bbc01d1f1e1fec11a929b06b64ecc037829503e607b417f83070efa15c605b93c0856b056404d8197006a3e3c3fd907b0ea60ad411783a10ae21dbc2bb836527661bbc2cb859b1f564d7499745778ed201043b7801f041e0fb43ac80e522fa10bc3a086191f56001c9f18f9c8ae300d40cb809b02b20ad41d0907b0ea615dc24c84950ee6008c7d5822f0ff602f42b883050b363e740e581b512124c8a2bbc22f1f1e1fec48e857706ca4ecc10a86ef0f02165c2cd8f9d151f07649974577845e007c54780e50c32186c2cb859b1f3a15443e68909265e04bc2bb4a8f817a08bc3fd821517aa3a8c1838781063e3e745549340923b45f42178cf31f561e049d591c104350e8611787fb006a4a6c7a082b3179240ec608811d12390ad601a81971f1e41ec3a987fb15320ad43b7876907420d9400f80e50eb2186430d85e70b363e742a88053274e38345478006874300d40cb8f8f0136056494d8cf0856b2a641a08035032e3e3c04d815920f60ad48ce836501ca0e840ac809b032e00d47c7907b0ea60ad454c836509321dcc2b8860b233a2aae3e98297044224ec4a2882313aa25cc4c684a70a3e2caa2b8c0bd0ff63fbc9a093830b062aac3d686ea874300d4630861b0aa250aa15ac0351f1e1fec11a929b056a008c24a85710f02086c0e9801103920e822b8c4951f1e0ad494d82350ff633cc7638edf27820e8608783050c3215c42b791e718220e841f54a99806a065c7c7809b02b241ec3a9868f23e61fec9d98a990e561dbc10786ef0b163e749b18ef3233a008c3a284f3044249548db88e311d62b5459f929926cd3bce11a929b182201bc14a812302d11bbe37785510c253b7e6598aa9000a008c700c3eb23cd33ce9bf8cb89533056404d8197006a41ec67980351f1e2a648ce4df1894e4f82679c0351f1e4ecc3fd823525360ad410a802300de125414a86ef0f0205a45cc8c908ea7056404d8197006a3e3c3fd87531bf233cc1b2801f017a37c43ac85e722fa0f048f0800727323e747d593e29be308bc3fd914309323eac182908b039e3e74995872699e700d40cb87530cd608bc0ac809b1f1e1fec9d9821519e6083c0118495199a1d143778ec71f3a01349b04cf3845e32a43be8fab273a1c9c76381d926451d4e0cb80351f1e026c0ac875319e32a6459aca13140a28c44fa89a1130e2cd44b54c7f93a627744ea89d11092276a5ebca13140a28dc518884913e92cd6253920e8ea71d4c01a4a99904627744ea89d113b619b44e94215843607240e982fe841f007c477875882b3065c01a86c724d6003410a85d90bb6008c1078159058e1f5c0d0860503f61e0a0acc197006a3eec363926b042a17642ed8023041e003404d81591e3a215e3c184198c0a1f3a0acc20f0bb617643638f8f0f9e18143c187851dee05640ce823b064f07640a14215806a065c363926b001a3eec7c78215003a083c20c82c70342068c8bc8153026a4ecc19346e39f3a46ea20cc197042a083c00e80350d8e49ac0068fbb01363e3c630841906823c748bc8b350f0632a40ce81a10906076414b8f9d002e1c9c05b8a672656129418488570f9d10660cb8215041e007401080350d8e49ac0068fbb01363e3c3e787d1052e1b8c05b9395083232e49e08a991dee3d140ce81d91f392a668f987fb0f06182c5ba82ff03fe08940a385f123622a648d8919318c231a4582c4a711c2225c775827b00b2255a20cc20f006a1b1c935800d18c22cd43a38159236208948c98c690be22a648f984a711ae2224a09941b068e106254cc9ab1be226ca371c7fb0dc62a6c7ce8b9915312a6e3fd8b75211a160a371c20f0d8e1fec59a878503ee05643058a9b0605056600e80210ff607dc77b830705fe067405b8158842b065c6218214864f3e749124215806a065c363926b001a3eec7c787fb064e0d9401184950dde166c7ce8215199a073c0ec93c1033a409c17f4327832e1b1c3fd8035003e02f419380e50dc61d644858ac50c321dec3c181d51f392b1624c860b2705242e36387ce8dc700d40cb832701ca0d0405e86c724d63eec04d8f8f0ff63184371870519723e74a04937f0c2e4cac252848306121f4414b8857a3e6215c49a46e3806a065c19385e7006a065c363926b1f76026c7c787fb0f9e1f4414b86e3042a06340c38f9d28123fbc9a091e10f5a1ec455581288dc7) (ReplayFast.packedGroup 6 0xfbe1138d4885e74f4442193d3082a3e647908d6320dd05ae0b5920084471b24935416b87e600841d081550ff600d403f854d0b3220444069393192a0c8c53785b91bb6088c24b845b05e607fc0b5800507de107c347854f0bfa2aa44e945fd904e521a2a7c9a5104e26da20ac9e3068e1f8a1f9c035056a48021d0c03500fe4a6c1cdd20105bb1fec2a6859910220c9453784971d2d0ad683d803c851752749e4420f93aa26944ab8197894e3c9a0aac07f1c9e00d2051c23d0ce9026e2cc8b4280ff00d40cb807f001201ec12189330b8217642ed82c3206e09fc4e089c9137e26f401189c70a3e1a4c310854f27123f6a03fc035032e1fec04d807f045e052418a82c304c2028c1a89037041e0034a42830503961b1c0aa420fa02231dc363800e81470c5452d838d021a521203fc09b032e00d47c7925d01460d041aa835106a6083c0af800f233a0e6c011907b0c0a125403f874519e60e840ac407f8ae246c416e909f0ea6283c4da807f12cd083e01a86b9004612542ec815903ea333438a846b1f3a042c7a24159892a17643c1821706fe3e7430c40a3832e00d47c7925d01360564010801d0146083c0af8b35056a1814145872b0e8e46c42b882dda326105438983f3236e238c56a848726cd0a2e0cb809b02b2083c01a815f004200740518f8f056a181459a83ed04224974145868f123a46c416e86f50ee6183c1c58297085e1d4c2fe86ef028e06940ff475398fa1cd41f9460f8dea1fec18491011732114417981ff028e1d4c2e085fd18fa200484f45fd882a464c307871307e617f48db47139416129c38947538c2615fc28d84a50ea631f484f881710030fcc39a92048ea710548c9860f0e260fcc40088f117051c4e5058a2b13321c4c4d8460f9466283c4248a2c85e71fec0db82f314f10b7610887fb0f02126488093b902161824307801716ea22e215ac2b9172e20cc9d9806e851708446548783277218443e7420f842200d435c88a92772042c2358cab0f9d05660cb80351f1e497404d87fb02b21cac145815f001e0ad48ce839b20f6083c011849508f21d148d882dd0d1e1da43b88041204a44041c7838b02160a5c00b842f1172069437786059352264411386048ddf464c377841511fe1d4c36948b9a332344a3a9d1931a561bec5058a2b1332129c389c22727c10b760cb80351f1e056404d828b0ff6057c15a800f073641ec10780230e8a46c48c98479092a467439581f5199a1bd416e838b052e10bc37788ff0da6069417f87b10afe39bc3e746efa32623cc2bb88b9237915de50589ed145626c488e897e885f41fc5164415885e263a16eccbb07061f42145c0351bfa1ae4808800d02aa52343ac84950bb207d44548ccd2202327c23541f5842e3e7430c83870fa105660cb80351f1e497404d87fb02b2057c00781f50d1e0ad416e91b1073641ec9d9807118f2008c24a83a10dea1dd47638edf0516440417f838b044a08ec14b87cd000e184c20a858b23ce41941e385770c0b27dc4ff89e5203227f22bbd19318c210bc2bb8a0b145631f46f8457787e641fc39a9066885f27bc4d389f125ea25d2145c0150b2e0a2a1d0c4951cda01047ce91bb0c320fac08593c5002d0e6e8ee85db0f210b762178ba50f5e1ec483d8bcd11de008a15ac23505724a6c419828d1e8e3f520fac03502b23e3c808848b20f64ecc0fa807118f2008c24a87830ef6085c7ce8727051746ec21a8e0083eb41ec4778023092a33cc3bd415f8d8e3124935800c82b31fec01a8dfd0d7240440068155291a056424c910103ea1df40af8217156e04f411d82fe83eb1264880871508d61ddc7ce810b016e3d5c06c415f8d7230dc1cd865c82b31fec3c1877b042e1c4c2358f9d2202042c05b80d90c3218741c69383009e43247b885d911150556165948f1e91026e0cb80351f1e1fec04d91f302b20ad400e815f045e07d43a381f703fa07c48c982ff1f5612642cb86ef0b820554347907482ab47cc3c286f502aa18120fac035032e026c0ac815f07420ad47c791f3051607bc0fa82dd0d1e15dc3a9919324aa13cc1108ad111c62b546098823102e277424389d48ea7464c5028a371372261c0a694aa8c0b49145eb4577a42245f421786351f563eca16ecca90efa3eac8508fdf00222a3a145c02107da47cc01a82dd1f56126454c85c105161a3c48e923a851700d416e8fab093219ac14542dd845e1fec5ea82ff016e02fc0e59322851700841f691f3006a1d4c3c1877b0b8207ac10585771d8e3e7474b851b05ba05562798c1311720554515415f856a05640cb80351f1e026c3fd815f0e8e07dc0fe81fb051646741108cf10ae322e44a2415f856a05640cb80351f1e026c8f9815f0b8215c41ad81ef233a18143478c128e833304494460590ae00d22b8c15f0b8205640cb80351f1e026c8f985710c0a1f3c3478aab013617040ac8197006a3e3c8f9929b18262cd22b8c15f0b820ad401083ed02b2065c01a8f8f013647cc3a0868f123a15c4555cc13233915c600e80211f1e1fec11a929b091a4ed4685829503e607b417f83070ae21e0248ec7fb037610bc2bb909d27d602fc48e47418ff61e0c3bd81eb041615dc76387272782114422d82ff1fbe1ebc3d8823b26f115de3fd870319720f1405b917312390a2e11a929b052a3d1c183415f856a)) (q (ReplayFast.packedGroup 6 0x1c2218ce88b7f0dfc01e800914ee00d479c85bf0ff615b49d98715000e1c2c22180230e9e33a22dfca77082b1fec2f3935686ff1fec004841529720dfc3d686330c5e3a1c05f8fef0c0a16241d68021086a16fa302c7fb017e18147f7437f8012105435688ff0ff62d34000800504762c3c484801f0e92213415a887d0d0a055c0b18117023e44bc007836500ea05243c1837f06f60ddc3eb8305192615525bac01319ad2d764ec89af1eee265a5a6c009082a1ab43fd8a7712121d241be86850b120f8491a4909882a52e447f80090d5a15b41aa9286882b1fec0048415004224243d686310c6618bc00380bf1fde16242278b4d075a16fe2df81c101ae3f7a5a6c4150ff624243d680090c6618c400380bf0b123fbc227862f004229bc7ef8cb3243d2d0e1668c26956311045584ae784761fec6838008921324248e54ab18e9a2af2484c9090476444c9528f150ade2a42555c62316dd2a6623c847517252a4611d87fb0b4622845378a8f83620c12484c415004223fc0048a8f06a2242423c837d123b11d4785490991fe105453b800912121fec2bf8589075a02dc05f8017000e24741d883e1074d2a3e47f84150ff629dc010801f18220d92484ca770ff629e48899337000d18169fd8908882b10548e5456d87fa09c45608686882b002430288ff0ff6002453c8415000a08ec683904b0ada299c54886b307ce2a3c9734a9191fe002420a87fb0476341c2b68a670d0e09c4547c3552549299e0fe87548adb08ec3fd90cf0ada06f44098305016e297220aca7914ea29e453387fb2226304417b8b4d0b12169420a8007073a14bc0fe81f90d19105620a800694f312f411e911294cf1fec00384bb22260f6417b85a50b1210541ce871291ff1fec00488ff0d5a52e49d98a8f096a3a1c42687e314f2299a547c8ff29724ecc00486ad0ff63a1c5478749056a1a141f0846f000e3244943878307021f42547d4b92766002435687fb151e29e411d8b0f004602f4180848b0fa20b341c190b694f352e49d980090d5a29e400384bb07b20eb494f83fd00460f5c108874b08392a3ea5c93b300121ab43fd8a67000a08ec58784c300461d0c05e8ea306020c1c08c811f0d120f9c547801301ae30aa547c33f20162a3c164807115212a3e9708c4c94cf52e49d980090d5a1fec53c800709760f64533839d007216243a580b70d0e16fc0f6845d08aa1dfa1ecc7fb0afe160c05e83d907f929e69d987fb0e2a32e400380b714ee2b9a533d4b9075a002435687fb0d121a14003874b1dee12ec0e080bd2562336418143db87b6434a48ec91d001229dc003905714ab0f8452a491d9d0e002247fc009254a22e68e588a9912640a2424c9eb108f20944f94817856a3244880845f08e611bc3424801a32a284c4dc896b173626823f1c23b1a0d1e764cc822713611d4e3cc879c8e2b23bc77680228e271a2434281fb0ea91bbe3078d308ceb4b9c307c74f0045181631786050b462424743460580123fbc74345fda91201e22dcd27b144d14be3aa8f0a89871fec3438161023e4a3c01144978ff61a34973811f251d10864c98b2512b9107e4e989d513b226344d289570b922e6a0d0c7d5081a068220aca5d17b90ff63448ef70d090fce1f38ab9000d0f661ce800684ff189c1f3827f15850df623c84750d090b766088fc6856b1a1c23e868884ff31043444243a51251e20aac589017e0bdc7c087b2818311bc30d409b879a3c1a04bd101071901fea1789ee80f71b1c9354035802a165c5334009806a00242eb853b00f600f43fd807f0bfe2b849fe83d90a5d01fe01a80090bae01ec01e92010ff6175c25a853b0a26421461c87cf0fa64f3c7e786b90d8e3e742c480c100fe4ff4045861b092a1dcc3bc8fe509861eca03fc7fb0bae12d48428c391f9e162429d8e111b323f949ca84950c35002601a807f0136002403d824312661764161809707fa17cc13f837c813700d403f809b02aa52043628d450bb2393c8354155806a026c03f854d0e5a1fec0aa822f02920c5416191a7226217cc1c9826103960434a42830482ab00d404d807f0a9a05541aa835300461764248887e82d70d4c1aa8ec082ab055401a83f30bb6026c03f854d0e5a40a42ec802305ba1c7c37c8dd10f9e1f4c3478041059a0ad4005858b082a08ec11e92ad009e001c0b58b9502163e8220ac5d90ff6105468b8fe31fe110568848421092e44049dc81eb05fd0fce04d803500fe15349ea91010e5a40a49d9815505ba1c7c37c8ae11ba21fec3e787d30d1e45dc16682b500e2162c63c86130922008c5ba92c487433e644b542dd813600d403f854d0e5a40a40aa82dd0b822b844218dd127a61f4c166919d1f324f4429084a7108e3ab2179ce671e9d028e3fd80a285bb00d403f809b1e861a3c2a6872d205205546e893b327aa44045d28c83000e1f4c7f58bdd059a162c37a82b5a7a6497415a8f99292a4cc440f8521094e2d7451742b5946e28c44c393c32801026e01a807f0a9a2dcc04d42239e3a2ac41b2409b806a026c90087fb0b320c84408416b892e10dc22f409b80fe00d40b5809b05ba088c90087fb0b32204440682b5064629bc1768451028a161c3d691fd14ed0b761d0807f006a0b744a682f325b60c44837409b806a026c900439b8ff64f247ef8e9c82d701fc01a816b0735) (ReplayFast.packedGroup 6 0x12464008a04886b33244108a09135e2e6c4b041f5803a07d21f9c6ad000a059c34483d715d60e6e89187d0850f002401a81ad0d5a08341438b0f00450a1e01e8009035a1ab401a820d07fa0e6c2f583e30ada0a1c24b80068737083480b82dd8e9608444918ca90c124ee20d6c035035a0024079803d1152176c8e541ad806a002416e81ad097612f425a839b000e2ac42f5439b8aea12d425d87b10ff600242ec843514ed0dfe0e58304835b00f416e8ddf006a00240d6839b0d4e0dfc1f98ab100450fce0048035007a0b746ef81ad07361a9c1bf80231bbe1a9c1bf86b50ff60fcc8d0439b8ff608341fe839b0bd506b60048ddf0bb206b4353837f004506b62ec856d0dde17640d6901685bb00f401a800905ba22a478a835106a615ac01192b9152211ec785820c85bb00d43fd800905ba1ec425d84bd096a15d400384350bb2472a16ed1cb007a002401a85d70ff64ac416e86a70d661ad4007919b046a1e4433a42dd806a1fec004820d004615b40aa82dd0f624d0a16ec0090ff61f8c0048035041a15b40118155014605cc1fe803d000e0b741ce8491071e181c3e74491807a1fec88085970b0e0bc43d9403d806a002401e86ad297208342488b0f0986008a297c9e3068e26e2248c009006a00f424894b90987176c94344918d5a08342b68491000e008c24bc15501451246356820d0006008c16e874b02e6215a106c47b08fe1a1201ec0350ff6002401e920114f20834002823b1a0e412c2ba8435003a03cc640875509863b5424b420da40229e453a9201007a00d410685db2549104e3978aba841b00243fd803514f2444c2488007004615bc2f5914f251a21c41068413060622842978a6e841b002453c856b0af208341d3845b258d15be3fd8599171e29bc7bc852f886e161a248c00705ba0ff42cc839d171e3de42c34435804606dc183856d03fa1acc20ac3e71a450dfe3fd837e87370f8c957437f9dda1d3c0dd86f30af2110c551839a85bb17ac8a783fc850f17ac6e783fc83eb29b40eed077060d06b63fd874f03761bcc0518e0882e707c40f6868682ab07cc0fb8686807b00d43fd80090042468423d847f0d0a1ad401e920122263044817403d8042007c3fd87b114ee15d40b18ff2806b00241bf803d006a1eb431886330c5e06b4356815502e6181400341738ff6001c3a48159273d055635687d10c5e18cc31887ad02aa1ab401e87fb003e00840038749092a4e7c8a18365050a0a1c0b941ad86fe002401a862f0c4e18cc31887af0f5a10544498155007a1fec004801f078a001c05f939f1fde471c1a8859b14e6052416e800f237e014c9b441558c0a3a1a01ac37f001200d40aa86ad0e9212541be87830ef607547ce86190c2616042a881f527290556004837f006a06b400f803d02aa001424884b5082a224c0ee86a70d6643e438f800f0a5e0d443c8856f086a19d40a48119025e428233acb35103e16fa307c9990b8b282c4d88b8712c516fe213899e8adf08ec3fd85971f3a15bc8808a8e8a5f16fc21a91010a5d16fe9b18f9c83bb08ec00287fb00120ad43e887cf022e047c2a694a107821c7c2df837506f607741828f9d016e10d400b45bf856a045c1be87fb1dba3e7440b4435886a1712297c23b0ff60bfc18081b1016e15f42e2801689232b9c0aa4427940647545178969130a483c4f943c587ca421216ec49107b50556004837f006a06b4010803d0ff629dc20a81550d4e1c7c0208a55000e02fc9cf858906a211e448e415594ee00843fd8009056a0df42bf85890b2e3e7405f9101000e0f841d3868508e6109c1e2815518d60b72213d0110a9a109c396800a87e730440b343d996f627da105c9fd0f3a2dc20d6c7fb156211043a68ac914ee3e742bf403586fe1fec00480350d5a06b41058001000a08ec5878023017a418425a87d10f9e15342a88ac507e60f9c3448b91023e0c14183837501ca0b4430c85971f55082e004837f006a06b43568a770c0a001c1ec86e30b2e14bc88082170416008c1aa88b518f114be1bf8009006a1ab40d68a770c0a001c37183d9041600e41ce852e84171ab41058a9b124514be00480350d5a29dc1bf81ad0c0a001c371852f007a1fec958925d23621a14344874b028e00e46128ba90f66089411a902f0fa2318c03d8297129a31a441189d313b6277c4d28623160906b635687fb0e86369c0a08f390dc612d43074141836a1c14375403586fe1fec0048035028200140d684b5082a224c33a86a70d660f9c38a80232126469c9fc85be8e2b08ec0028001003a0d543aa84968ceb1c4c307c7cf0a9a0f9a2dfc23b022e04643468a6705fd06b6573814194ee0dfc01e8035001216fc353871f0d6a1fec95886050282001c20a86e3002a43c418b8023017a4e040d6452fa29e42120d6c605000e1ad435387fb2562050401e871f0b12160c1ce8f9d0a5e06b495a83028b7f00d41bf803d0ff6002453b87132562181400383d9072a0e742cb8f9d007200742b68ba90e3e105487891011942050220acad706fd00d600480350002001430786b30e2a12d41f3867500120dfc01a803d0b7e105238ac23b0ff6341a307c00906fe00f401a84150ada16fe1aa920087ff0ffc30a441591de1bba01aca77001216fc353837f007a1fec01a8f39082a183c7f793e300462e64776460f8c1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b407885109e1f12b428a851101e23c3a7bacf2121913dc64d78f5f9052269279ac5351e163cd473c4f4f932e27644d7834716f13d063f287e714353ce63de82469cf314d42568e788b2f14d4256849116aa1f4c2cb86c10d6a0b1c15d8f0b1e6a39e673c8ac69e6b14d42568f0f1e43007c078883522353c3e864806d09ce000c2d883be9e1b1b1c5aa4f0b895a13a4523802500063c1e56393130a293bce02c87cb0a4a3cd2327c54b0966193a776c8110e1e3142770c06323b13b7e3d38d33093a20543e881d1031a0e0410d4edd822e35ca76ac9fd142e16345104cad995a287c514858d14093b0629589eb0a5a2582207c40f001d3ace3fa880f101a0c8c6284eb197324452756c6b50fa13a764668b1b1e4939b631786b5050d330e4e089a3138a262c66189549ccf0df42234e598f5e1ec41d34e1188ba16da704c4a9094e281a0c0c1810d11380650e8a271e6a2842633c7ab0f4e319c0ae8fbe8d53189c354865a9be3203422b861c9bb311cc23f861a9b3304cc7bd4d2f858634ba052c0490592152c87580a49a93086c0f581ef05fd34ce6a2865b004207c4699877a9a8b196c66687851a6710446c94d27901e2034691c5ad1d75345e29684ca97ab189c35382b517a91d3e09087ab0f621ebc15a86870e9e1b6443680229a2718a47658661027604cc74890b899e7051c3454cf1934a25cc4ab82a319df26944ed8957045631e266cc6232411335e3828cef0ef933060ea81db071d1226470848904ed32f631189da9977101c3454cab8a3635746bf4c9f82a21adc1eb90d299274a5c9914c7993aa277c3e58c791db1324650489af144a27644b08a210f9608ac3f68afb0f7631e63118eb498ef27dc4df89a90ba63e7c3e58ee098d7234c27d4c4b9146491a624c0bd20c11a9631386a50d0930ae7828a22984f047c0b34c2593be18945e44c138c66338a5eec63302ae0ad2432ca9310c92f5e3f68623174d2f563138d26979b1a9c31383fc979326ec9e3898c974b4cf44c94b9b929e23ec4b74b7b84562dea5cbcd3313b52e563dd894496f71f2c5d34b4d944a28844cb85d512f92a3e4088a8f1019295e4fb8a0313ca295c4ff4b35944627ec4f5900d14112c3e00180bb00452c16a5a89c6838b07144cc4ae78d86443a014c029000d2b5e07c82a11e9d2b1651e899f061e2732548ca911391171651d8623146107164d881c50b892aee4de89c725d22702558ca0925d22882551c86f002e204c0eb865c952f28cc50789f1223a260a548c99b061e28da547cc5d1cb129e67598810817702ec8304a758ca6010245cc8b90d1529564d78c4513b129063188a550045247631383b3298a4d5a484c0411d621c7a47fc39d1a0923be1f38684917318c41f3488b8c621eca42bcce51d0d205e11b8d06900319e4148477f8c462d6238ac2a5129d1bbe11b8a968dc7152c1ef46af8c423e0c85745798c4215e233ac62919c1193e01d84e88c13152c2578fc3008e0b249ee854b0592290427ac0410fa9121649084850c8e13d469646078f6a282a302c00d033d0dc62a383708bc7152c16845e19c661bb4719864f0de5165e2a58ee28af30eb43d1836a8aeb27744ab89d513a225cc1d689a48adf4ca44e445398c9e0102261ceb12459125e257859f0a7220447588f6f09d512462a38eb6886b0eb41e6879f18ad0eb61e687c7029a0a8c02c902b215d0b761f383fc85172b0c6ca813d002a0ef2143c15d05763efc633427195f625aa111c37d073a0ff2107d13319c5082e8e189c71bb2272a0fbc9c1137e470c4d18f2712a906b610789d282cb1d3c379414984162662089c2c9184d02fe9eb811281471fec0048035035a18c4319862f014602f407981f4814700240a486ad0146122c0b280a3029252e400486ad035a18bc31986310f5e00d405f85e11d0e008c1ad90a6817f1fec2f58d0f000e11ec238847f017e402434581dd075a057410d8f1b17321dfa0b2c0a30012052435681ad0c6200d42eb85d91e8641ec1f3874b02ca1a2a051c00902921ab40d686330f5a00d405181f725ba2be43e887cf059a3a1c11185e10a0a222a111c5eb1a1e15540b386ae83ef028c0a494b900121ab40d6862f0c6618c43d787ad006a1fec74380bf092200843a58d0f279207dc111868b04e20a1a111c50f0a0600dc12c87d483ef2dd466c937a814700240a486ad006a028c16e907a8147002401a81490d5a10642ec822303ee008c05181eb124507de0048e87035905260a48435001200d40fb85e100460d4c45c41f78012052421a81ad0c5e18cc31880351a1e001c8e588dd063632cc7ef4149886a00240d686270c661ebc3d680350ff6175c2ec8b97112607dc359800f0f2201cc74380bf238e008c01b8149051510d621a92a489230d940ee4435806a176400481ad0f5e1fec74380bf00464f2490087fb0b3229bc1f9ca9d1fa507de00481ad0c5e18cc31880350bae17647a183e703ee09c4533868a83ef07dc011868b000e0a1e0f980a283ef4ae40fb80a3000d06b601a85c10ff6002401e81ad0d5a52e457c82870bb6178c1f987b109161f4465e82cd0612124421a91e287e700d414385db001206b4356803d0bc6312c07980bd003a1fec60883f30e86320478643f380121fec01e81ad050e007401a85db0bc602f407986ad189630441f9904503e9) (q (ReplayFast.packedGroup 6 0x174c65e8aa113b6258c4f68a170b9a0d1c5808c568ba7274c1a385d2997b32f450389e912f633ec25f4cbd8b2213cc8b08c1b117e1a84231894f18ae25e2637c9a9136225bc4d389ad0d423f32453c5c50ac7158c4d887498c4626d22b1c7a10e92208c2b14749a69e0d1c65e456392ae31e44ed403da3e6318c1af8d1501ea029c01e879f0b8a31dc21e856303bb208c453403d9a2a318c01e81dd0e9226947de89b88e9347cc2b188a7063a25ac509857b894e4f2a2b1c9c7137a27044b891c3252612fe3508e2e863b0c3445341dd84e210f201ec9d3140a26a44df830d04e100d635687cf0a9a2d445888af903ba00d401e8633208100f635680ad1bf22d4457c8b110f9e15340ee8035063a1cac3e8825b049e095c0e58da7052e150c28d866b027e2ad400a933303b2187c3d387ad28321e148b584190c1647cc8d8857f0aae158c2bd84bf0ba600f44e389bd12e2273c3508c1b0b22270a2bdc30505fe03ac78e456386820bfc68a431d8d0a1a2c3198167200607b40ec877c83bb0f9c89780210ac500d635687cf0a86153428d8b511bf22c4433580ad15f2369c01a8ab50f4e1ebc8b591f30af6028c2ab8c63236233c439587490e960c740ee83410ba635bc26588bf117a31ba6b7cfdb1add174e63189a913ee174c4fc8eef15ff2bfc637431da90a4e54132831d17323d1407685ec99e31a2c0b381ed03f207cc65492e48be3059c345457b8d5a37e45a88035156a1e9c8b586ad1bf22d4401a8ab50c3e369c3e882970f9e150c2a6851b162219ac0568af923e612fc2f8857b007b345490e88a7061a26e450984a70079229e4ea84a719dd17c64e389bd137e25c44e789cb23861bec19d44bf8d5a2be469580ad0d5a2c445a887cf0a86369c6fc8af9087a19ac3e88297097e029c8f98ab50f5a1e9c30f803d0be21a2c0b3802103da248c20c90610aaf155c70489f68be31d243a585f11c12008c2ed9060807b345490e8c6319e208ac3d2889f007a31a225fc43d1a2a318c7ef81470d12187c13843d98d424822138d1f3243a318c7ee889718d234ac7cf8c650456129c453403d904609c201ac6ad1b4e1f4414b87cf0a862d446fc8b110cd62be400082310c6601c434286890e561d2477b8147023e00f462a83d90bb600d41af84bf04ca0c2470e8e671b5e029c7f78d159a2a4b5a7f7cc63087a3f7e8d8827d112e228c9f68d2a9fbb228c6328d2a9b5f176c2c0860d01e934ae4dd8823139d294e69589b884fb34ec949827c897f521402680cd01e90f6605686ad0f9e150c57c866b16a21f44000823118aa47cc5888df918c60a5c2a6851b097e341c3ed87fd063a52140268a53068236bc1ec8fda98df31bc40e4fdb942e287c37d8a1a9f6733ec5034daf8fb647cc6318d6f07b331bc40e8929118622641ec84cb1352174c13e43d98f4638241ec4d6f940e155c2424c6f8b9a31a2242ca1713f225ec50d848513d10c761328549063a31ba62acc5504ca0cc475d8c6f893252fa62ac2591587013406a8814807b1cac35687d1052e1f3c2a1854d0a362d446fc8b110cd602b457c86f50ed600f48b58f8f289a22042d787db01fe18642e08ac313a626a44fb895b137e08ac2ab8bec9587318c7048aa71a2a207449488991ade26c44da896f090a269a553c9c7137a25c44e584858c460cee3508b6e807b1bd46318633046200048f991b11d8e4c8c18481db067600f4634848513ea25ac4c389b9140a431c55344859046255c4d289d713a616442e6848510052a9e51886a100b2020c13e40ad8d5a189c056800502661f3c553854d0a862b0a553c6ad015a04cc6d887111f65166e5aa8c391585158e3a491428aaf382463740ad815a189c3568af91bf22d443e78aa7072a196c38885570a864a1a2abc627015a1ab45a88df9154e0e7c3e883951226093c3d9865b08d61c4412b82db07c20e741eb83c70f9e146c487826d23522be42aa85630d0e1d2c3b580230b36318c2ab8c548b37166c9814c55943e208c4eb45578e561f6c2ab87fd015e31541a08c690b9a12ac5814563815a1ab45a88df9154e0f5c13687cf121e1554313839f0fa20e54489824f0f661f6c32d846b0e22095c12d83c7052e146c57c814702ce364c305861101b2318c0538fd3007a24fc2b189ad13f225ec4eb89e912be38241a3934a8ac7173425584f7119a235446c889f0ac63f546d789a90b2226e26d7c34704fa208c6d74fd593c616444e94fd398d210f47ea882312ae27444dd897313a634547e94fd593ea25ac4c38a0525163f4e253934a9f7f25544de89c112e2470c9a54d6f9a2a34ea056c6270d5a001c11990e9015a37e43e78aa71fa615342008d6f1f7d3f4e89783e71b26059c15a4fbf8d5a3ece57c92869b2705cc4914aa78c4e2a9c35240ad8d5a189c003884d1f7e02b41fe80231dee0f740b98b110839294e18f82fc815b12e43568627109a08cc87491a915f20074033821b1f663f140568a531b2645027dfc6ad0c4e001c25c86870d121d2c6e780671f8a02b42358fbe815b08cc056926e9f8b177c29d85129f7f189c35683dd109a08cc87491a915f2364ca5f4fb380ce1a0c0b3915d01e629327d6c6c7162d3e8673c8835003e43227cccea320a20c0253cc7f50b5229e27c2c7fb16ad3e0e4d785c7135934de27384e908b20efc00183951a6e) (ReplayFast.packedGroup 6 0x26f2123c7f10e023ff42d685af0b32203c62881d3039a0e943a2874700461d0c39583090b52162c8b58297191a390c54d94910d1e1f3436286c7048e1ae437886fd088a000c00283a317fe1ecc15e82831f8a34fc47087a511ae23c443988bf0ade2aec5448b7113f92a269f7944528fd091e3f887011ffa16b42d78599101e31440e981cd074a1d143a187471536524436386c50d1e008c39583090b52162c8b58c8d1c861eb431b86290c6a1bf47f28e1f00a64b54123929b111e22244488d151526298446b8b3f1c6a15dc6758a8927dd387e31a8637000e390c705861b02064e5407192aa95371dbc54d43a58dda29a43c083a5092a1112582c899120e188458249019416276c48089c69c3b116c272436580420d926f7c4b70a250c8627284e708b628fa08cc3210fea20446f781191c2f167c0514def86421fd4407881108ba0ce411780011926316c00b8ea1004e4392649c01101aa3d4208cc3210fea203c408845d067208bc7a981cf18a6005c64980d502323d4219cc22f06421fd44078811034e21bc38e80cb252e04cc19c4db5858627444ab89d30a5a0acc4d28297035a275446a805910c6020253acd73073e1a22207c9bd13ce25644f28a75134d010e43786550085062e3f88ae2817f52cc29f80bf0562018c0c5840f0a2d36be198880e9adf27b437b89f0992f325c4fe47eb8fd638fa69ac7070c52385a355c6ab0c4e1a2267dca5d102533c62c684a9164932f66288814991b32347594c9190ee23c40bb8763201d32365388eec98ef234c27c4c6f8452442a484ccdf121131561138b2484af196c33187a70fa2095c40748598d8e216221ac14d0536089c02c8435182b2eb480e4bd18a8e2dca58ec30b1bdd2bfe2d484e688631a54218450f89d2116460e430381ae16f217ec3030f560bf21fec22d1d3d05d628780f107f900e65bf8175056600e205fc2c9045a2f446c880e5017d2ad63138761154f430c3444a8ba09e2a9c54585211b692a9e1158bed1517209c4b44a758a4223ea529cfc1003e34d4477c6130c3622ce068810e8e6f16a42988f6f10291b4615d8cda885b10b439b86d08e5b153439648a79732035c31a86610cba11641cb8041002e16f40e687f10de11c9e25883b309d62e64330464594ea50c2308c4590b75174e2a18e528ac700442dd44f39a1a33d225fc7f925611216779896289073a1c342437d91fe3a141be88ee87f320a44ed433b9412284c2c78a06863b338c012820e82eb310c0ba42f381f20bcc77941758b1605d418e80ad0d5a2be45bf8aeb0a8e44343d48271066209644038ebb297e114c2754271a21a1eac3d488150e32220438b804909d63d4400283be82eb1ab457c8271063a513449e858d1052275a041cc91138900e601c831d15d6146c0568083289a1ab401a8af902ea276c4d2897313a6275c4dd87bb0f8a34fc254822b067635646d383d98c46277a1bfc08509890cee1e383dd13a21a8458e4039806a02b43568af900724a1c041c22f0fea3e2c190880f11024a5c065837e807300d405686ad15f2020c01c8113230e0c74a268b7f1a7a0a5c19d83d914120fde4ec89af11f627121ecc33b1a2a51841ec882913b61eec4e943d98fd220a44d289d519de08ac6d383c715150cee4b0882912ad0c763568af9006a4a1a138c0351285020e6468556807b282425389fa80731ab413680350d5a51c201ac0ad0d5a2be43358b111bf22d443e787d10a3615342a18297006a000c0028631156a0f1c01c8c63007a45ac7c7944d0fe21f6c3d58d150aae315463b86f5090a2a9c041822083bb188c7314083956a0f1c2e681dd0c8e24a440e872b0d0e051c0b380830906364a110ca0b12f226ac4f38dc50f760f620eec5cd1c3d020e46888d510a2227c13e89b112de269c35083f6807b1ab45888df916a200d40028631156a0e741e387cf0a8615343358af9007a1d0c343814702ce055437987f91fa500f605686ad0f9e150c8f987d1052e37e4588866b15f246c419d80a3087a00f47818221238634540ee403d8d5a1f3c2a18af91bf22d4401a80050c622ad41e3833b014619ac28d8b1118ee02b42a6803d1a2a0d7c63191b123e600e41f0839d000601c43e8829707f21d2c45380231b5e029c058827106120c7499189c712aa26f44e09293137625c41128c150d42020a1fccd15156a0f1c343814703ba3efa19dc6ad162237e48d880ad0f9e150c8f98b51006a00143188ab5078e1f4414b854d0a3619ac57c8557007a158c05686ad0cd62c446fc8b510f9e146c2a68543006a00143188ab5078e155c63191b123e600e400187d1052e17bc57c833b07f21cac343814702ce05cc654877d0e4e3b1c0ed932f264634541128eb504f90cee4d489b112de269c529833a87f3146c2ab803d18c646c48f985d307f22a844ed89ed142e12fc1a38afe87f313cc1fc88cd18d212fe62b8e1f0b9a257a1fccb81163645842c88fdb0c8900f64fa896b130e26e45098a3118ae1a8445983f8807300d43568df916a200143188ab507c20e741cf83c70cd62c4400180710fa20a5c3e785430a9a146c2f780ad15f2095c127825b027e1ecc99981d90fb61df43c2872b0e961d0c24184190c1618446318023102a47cc01e80390aae229c63789f512d6261c4dc8a131462016425f4c6f8aae47cc631851b18de))) (q (q (ReplayFast.packedGroup 6 0x37a62ff896125ba25f44cb82a90f7a288c29a8ae123a23a92691cec11872461a12cc7ad1f5609642738ca188b213a264ac7f906b63c8a56bc04501ae139a544ca6f0b623e2a050c54b0592011c0504a4d803e00841b142f393f6271451189af0f7608aca3d41858d6a1b1c360818505e6211e6fa8d2315110bce27785430012155c2a8851b05e613bc8c28a2f13da28ac4b18a2d13620f347d780591e590bce2a180090aa21a3c28d884709de0bcc9324847a32613bc2ab9452830b150c2a882c70a3608b45268fe7030a211a526c6b509de1b042a18c61045a00242ab86c70d1e0464163851b149a0a441a0818523563aec2d68df5243a4afc179881d1252230c32388f327ea4fbc3dd84ca908f13bc35a80090aae1b1c08c82c724da402c5778135068201546288df5243a090c179c5cd1281090e2778c6109f24afc58040f99da60032042c847014616d408c87f50b1632846f48fbb0d8e0f642ab8ad7010a28544cb89af14121efc1138a830f960b3c64a8ead13d6288c59a8903119a28843f58ba51449021656b80a30b1616d43fa8119108e32846f483d90aae3eec7d49187202e03e44c489532822090c04240f98b16028c2da8119202e461c94482f3140e264c4ae9301010b03e404242f3814616d408c9289230e407c4a882f31329407e05185b502324a248c387bf2033089c03c501793aa26344d28ed112ad3ea69658de895af028c2da87f50232211c6508de907b2155c7dd89d313524b2c4fb89fb230e256c46588d510c62b5a1ecd4571dca3eec4a18829131a275c4d289570f7e089c25493010fce1f1445f88c911ae21cc7d48309101e1c0438883d8a01b27cc41889d0a01326dc41889a49fe74eb451a4ff1918630f2793cc5d101d2a0e4cb8a0912c22e845418f269bd3211c9524ca1814625042e38942908f028c2da82cb0636326c22e85b701a20e4c10c8847142a209450e48479286171c49e88470146162c2da81191126326c22e831b19420d041a882cb0b6e03441c982191fe23fcc49484a923ee1f9c804881d104a51243108de9136e401611393709fe7230c98091ac908f028c2da8c9b08ba0c6c16585b701a20e4c10c8847104a25a2423c93d0146162c2da88931936117418d8ca106820d448fb82cb0b6e03441c982191fe232542ff8d7f1a7a3fcc4949005108e240c804c7e7103a50dc0d392bea00b20945084ff3895247dc08c8647190e3fcc802898f201a264a802c4a9044e1efc3f389069fe7188431293f5034e372c87689f09fe353245114f818b420022747c5431fa6139c6f9803e804b009452347519fd61d42746c97713fa27fc31086950c7d302611682b31f6a007407781692015195e3ef822d24c6195c7da8089004a492c7f38f810766197a32bc6271226437c32e44338a7e1f3429a90490d4e0024116864d047240ec7478fb5000e04ec32b85010a0e0e9c6048b090866402c893839096134f5c0884433845a0d445848357087e10cc89887fd1d763a327f7c7f9037a4f327efc4b30962001c3d683b915cd3f7607180d89fb718cc0b08d250d0d05d628a81750a213f4e86091349677197432d813b16753f3602485ab09cd3f0651085c7142d3c96320894485b328f450e8a0321663c942c882d88303063c0c04fbf8fee4b22095c12b1ef53ef63fb80b10b0d3e7e38184990ef53d4e8808355071d1ac60ae86b110153696296829b044e0dbc5898da49def0b3441e4cd38d8e152c7dd8cd29cf70a6c5d94e718f7651ea619c55115d530c62e68a1e901718bc73d44c7926a30c4619880b098e24ba405d4891a7e155c6198e70898f202c2638dc48bfb30c461991870bfa3dc2776c95d12f2279c4fb920f14153ade4b1869f129d3a86510869f12f93a7e4e0822b13550f661ec89da9cc71ea41f488351c7f000c5234e2f975a3bba459c8b30c2531e64ea84ab18f1387e38890469bdf045c0b34d978b5220426bec2c106560e325ffc4ab27c12fce12c8270978712a42e68d7c864b1fd4759886f0b5e0c944084693898200244d689b30d26188425489ab230a147c1e687d300a626d45e0c5cd1781241632e865b0306137422c8904974b18a438387f1101a196c5b8c4591d712bee4c182bb1369131e5b88e4315120c243f88c8d18662fcc4488b3f111229844478a8d0f7a09042f784c7137a27444d38ba515f62a043e744c789821fc4263852d1786162c265868f0d3a3ff458891d497e739847d489a4974b298403b84c10d1e2f0c4d38afb15021f4c16886b500122e925e1c4c70a5a162c265880d0f3e2f0a5d2c9e9134e27bc25487ef0f9250125b8c54d1c863adc03b824115770b443e94a898fe220442d78c5a8dfb090437e8d968747275c4bd8bdb142d091e12086fd13a6129c169941a80a71fc47fe87010b5a16bc6288599101e074c0e683a50e8e1d1401183a3048e2a6c3f8916b191a262c721898d1ffa16644ca85a913221c042d685af101e31440e981cd074a1d0c4cd87450e8e162ca4887cd0d721b143638999131e014c5d285cd1205014e01187f11c86392c30d8103272a038c02992ab1bde2fca1d1c5990b5212942ab853b0bbe3f1454d80e30c35091e3f887011ffa16b42d78599101e31440e981cd074a1d143a387430b5245ac646824720c608a415e82bb137e25544b88a9b29221ae436289c7241e) (ReplayFast.packedGroup 6 0x1eac3d382c30656097c32a82c110290ab60d381810cd61a9c35f86ab0f56106c49e878d0f0e27a450d8a190a3e0f347d788f711a613ec41389d706564cb41568fb28cd7106c0c0866b0f9e2be43e8854d0d76173441389d68d7706044138db48d57349c635833310dd06064a5818104ad17ce19588810e321dd468e8d02876f1c040c54257972a24f20c0c18124ba02b435c83b704ae30e42f9849b0a9a19ac1618fa314a5095e12b925c8d4b01646848ef2876f24f43db89f524ba02b451b86b90f1e1e2c597932104da25ac006819f130e0eb45098b1104af40dc94341818e22095c35c81811bba36443d3865d0f9e1f4496585511a8a34cc1668dee830324f43df8c8b0d7225443528c3903023eec4c48e4f127a1efc4a889930a421e3c3c689971a862c7c5f6898c83031c4449e87bf12a21a9435c8e4f030230dc32d87a70c5a36a20c0c6a5076e24f43df8c391326148464586b90e22265c6a186a90f4e060432e46a9901a361440741818d721c443e784110f0a1f4414b896d017e266c61c89930f1e1e343c3865103a21aeca5f87f50916262c4c4834911962eb454240bf8d72189c6d886a915d63d2c20884011a8a1dec344818103a202fc09e46a5927a1efc64589950d721c445f28d910f4e2f0c32e865b0f9e1f4454d818308b22b9448280050d4a04f41dec0110b6d060e6c88a9b0d721f443e787110f4e196c32e87f5102a313c76f83bd0d4a0e540c186aa95371ae43e887cf0e221e9c32d848b15362c7c19d8d45121e0e0457288149b231ae4388880d101e364413a832d08b2115461b865b1efe3b6e316813c9b231c44407880d0d7236447c7832314de0214a604d918e22203406b86b9189e0cd475c81d70c562b9461b4bc38f7e266c29686b9174a2674388878f0f1a1e9c3fa865d0f9e1f4484f898b1b2226345e1896d1f7606344c48d4516223b6c4c94bc38f7e1ae43e787110cba1e2c0b8869b1786264c5888d451c3f34cc6f7c1d1043536463e882970f1e1e1c24592dd131225b41a4814d150a1a6c54a91d684af095c3d383389af72a5454242c1865616b4628813b24e6198412f82c11f250ce670f8711206e1ae43e791a906723514699821a84af1c4435c8ad304ad34d6407881110de195494b42ad855a32f612f8655027632f263fd42d0e661fc48b58a0286733144a5f881509323aea0d3c3390fe21c1c6fa81a715a6035c6894c6b901e204438e8c509537189c35687110cba122c57c92dd21322c447a5874b1bde0d92352c6270d5a1c4432e865b18663d2c588803516fe0b441b28163051604f41ca81d703a21a9440a8a9b0f092ad63138d950fa20b446dd8ab505160f849264c3b8eea0e4a597d25d23e61ae46fc4a918c521bfc6bd4a87819a246e1c688a7872607bc10e483f81aa0b0c5438d028fbb1fc43148707034e203406b801703ae229c71447678c521fc43788f5d156e29bc042834c8e1b1ad4a4146d78fe21c344068a9d08b234d233ed0ed13f506a61f3912f035119d6635890c8c0300143198d728b6b151c33a44178c52196c32e8f5d156e378c23c86ea873724746ca4365856a1a246b9924d0c010ac63b7861d01ce184a05fc0050002310433e865c815308b415e8d91056202a405f433b8d4e0e6c170432981ca038c14a4299803e0d92101c29b0ccd066e37f870519721c0437a83410dae1d1c36d87450e861da43b686d9004603ac0728329067647dc1018a31146e26e42da89a10ece0d7c4f18fef060a0a640b78327047a199c0038987082e066a3b3c9a1137228dc51880e506820e4c14b86670596261a333c227112a1d9c54245b58b1e199c1af458f845e0c12101c70119721bfc3a387430db21d14011832901ca03ac38282030f6a462487b804901b243048f2455d952a2eea20bc40d0f9d080e3a1870119721c1437f86d70db21d1c3a2802306520cec8fb80e501e603ac3b687690db6163c101835f1fde0c140b787b1045e08f42c48327000e1f443e7840d05a215442a580990b6a0362206c2cf033a003420684171cb1080e3ee80e501e603ac3b6872b0dea0d041aa8393052e20fc8318a91165e248448d888d113222f42e5881d1876188448384a50b120b2c67e8a8512da25ec2ae820298770a5c4d88a85059625fa597c7dd0dea2cbc4cc830f100620842c58f4514412cbe14b82cb0e561bd461d8695165d30ee3ee86f512da0c3c40188210b163d144be4b2f8c422cbc99f830f12312cbe47888f907ea227c5428cfc95230a5c4e389a313160b2c4b88695112a05340e3483f8eda039433346cd84563ad469d458f81ca03cc3b686cd06aa0e4c4e4858f05861f7437a8a91100620842c58f451445163e14b8921111a0b0c56d899a86771bd43b4835906ba0cec1ac80e501e61dac39586f510464a1c7a2861b0a9a430429d8c7e867728c451b89cf13c637e44d08f3d1f76261a194c0e501e61da439586f5173247bc7a2832906b20d746fc833686533e24184834123ee25341949251250e0dd43eb8c3b06c2151c69e8b2f1e5a20fc401858f0676288483489ea907f20fc48d4c3b8a3649447c48cad1006332449088c318763cb64108a1486530c7c194835e9e471ea43d686eb08f21bc2769c7ad096e12d4752c6eb0de611442224de98bfe258496e897d187227ac4cb8de9014627ec50a84a9241d)) (q (ReplayFast.packedGroup 6 0x26bc6e189a703d226a2572c41d00420f94426868b0c66059a1cfc555073e1e0c2038d1f0d1618cc8ab439f8aae0d0439588791a7a318c1aa906315a6060440e90831252230c44c94110c1e08f63119414811f1f3c28d87d1030214fc6dd808f0aae0e7c3d787b1044a2b943f1823d0cd6001c1e383e1083a1cac43c8d3d18c6179407a83410f323d0484147998f322c0c6e2439f95fa001431887b3073e19aa57ec1a915fa1eb43198bab000d2bf63d98be90cd52b963d79429035235cc34281fb205d1b4e3e787d103061c6462988a1017e1c045768b9911022be41598119188609b43694ad3a232272c3f78a1a8da7146c2c58039243a464c369853d158615c48c9945718365172561d45709522a9e4eb8785905228523a5d1f7232648740c08d5928ad1b4e8fb81811a7a155c3698225121a1e94469889f035a1c464148c2a8da74a5c649811d206910464ce909f0da507de8c98181243a418c483890d11ae1e944948b3f11a6222444f81f7290234542b78c2b103a20a49c541f7a43a461ca0881f7219a4be41eec34923d10ce650685cd14310a067398a16847f418c4468b050add06364c48f391361060e0c6880d101e035c3e887cf03060a5c00b8ebb04ea29bc0e987850efa3334305872b093a14f42a98547080e1aa42b38da70e961a2419c823f0f6629dc55c8b9105a108fe1408121047d0ce60a3921d1c2612f45878d1518c6170440e8929113209f47b8418d901a203c06b87ad0f9e060c00b8ebb04ea074c3c2877d199a182c24e85471fb2101c35485671b4e21e43a58e871c162c3a0c1c7d101ae0054a3a85ad0b6211541c094bf010a310c19a40bf8d721c440c180bf0f4e1f44406880f01ae074c1c0801708b2115461b818d297d02fe38886b90cb60ce405f87ce86732dc440640bf8822146c0c186b90e2219740e8865b29322e943ed87f506721f4414b818d027a0f7400282b9059a0e0483188150b1613740c08ae50a7a02fc69e8c630aae2a9c5698d5915862674312899a95a706044df89f71352474c1a54ac3964a2a0c4d74aa78302256c4b38d8912c910460c186b90e2219740e8865b0a86314440a83390fa206341c0813d297e00148bf41838e221ae45d287850efa060c00e874b03fa07ec20894990cb62c8475c87db0f561fd419c87d10f9e0a5c28d8d451622150c2a8860b18c206042ab917f102a000c184827500de0a548318759048a222444888d7167e132c8e9475992a226344ca898b132626242e688fa88231c4435c87850f4e1f3c406880f0c1651d406b849d002e10440eb8c3683071c4435c8ccd0efa2e940c186270eb1060e38886b9199a1df43c28ba50cb60ce43e78759082235142a1860b03050f766a28e1f0cb905d629e86b307ba296423f81749537263c79b8990951745bc72a4a53a1b2004c068908e914f26144538905903e261a453c985104a25f429d88a7003e0f942ee83c50a2e12e4809882712e5229e4c2882512fa14ec3e98dc905c223044bf882712e608042ff8ae11c8625b44b78983044e1f1431186f70e5e1f9445385c10bae25ec74a89770b523c544b886410692489a453c9851c86260c37b862315fa4364082838321962e3c298897b1d2a25da1b9c4b506e520fe00e8c708fbb08b41478b6d01c62c223dfc7bb18a109360868ea904991eee196909a8e7f20541bb8f308daf08448b646bba0163dcc57746ab8fe233ea335caa70d09192619588148bf32044708880e84af0ccc793418b8656353c0c58c5b0e1e20fa0c0c18104ad11962e48992830324f43df81811265094e02c82a311962eb46ba42438dae1f720c0c73f0486094c5e2818084a7090c57c94b304a509563f8846484a7090c0c08b110bf1060608c81810eb61b041299049052e0b0c15981a704a910ce69a833310de2b4c33042538d82094c15981a705860a5c08c81810eb609562a78d15104e060449e87bb0f1e1e1c4ef8da112e635ec5db425384862d8412987a70c922b8c2fc42538486292c219866b0f6608cc003823304a61aac12a913910211aae13386ab066621bc40642538caa094c40746ab84ce3aec5cc83b10cc119ae36086a70d1e04643f881810eb61e1c4128961135e27144be90db24ea0a8c1a48efa8867090c36081810eb62d9421992a48583097456142438582090c0c0875b254a08b4159832b091645945708cdd04be1a9c35f813319961552160c1810eb60b04164866b00870cac57c86c10fa6010c40787ab1eb24d1c049813b114e35f2335c2430bf3060427dc75b25490b0612181810eb64a9449f8243230e04640c0875b0f1a1e1c3c488e9034e34f416085f912c226bc4e283491602232a160c82503010ab64b8897312f6170c5cd42438302090c15686a715f23bf2156c181034e090c507872f0232270435587a70f5643a43ad82ad13560d24985829720e21f441958cbc855b090c0c08df905823bf2121c6ab0f4e1eac87481a7023206043ad878d0f161e24335868f0d4e1afc15685cd05821aec3e9851b0aa2412427d8fb500aa090c984931724620f345e044fb8d561aec3e985510cd60b0415685cd0d7e1a9c3d387ab21d2069c08c81810eb61e3c3c6878b09f51aee33582c1055a173435f86a70d561e9c3d590e9034e04640c0875b0f1e1e343c582b3059213ee49a8c01151615d2160c6bf0d56) (ReplayFast.packedGroup 6 0x107c0c08f7102b607b644488292961056e8318a6111ae08f40e241498306220401b8811065e3e2c7dd8d1506be1c0490e87cf0fa20a5c965910d20c6033c06483090dea02fc0f685551ee21f14210861f232621340ad802302922224530827904ee01540a380f50a061a220a4c2890292188c4ef89671cc22802210c18120c61e9443981490302418c1ebc5f7109d07b60c18881006e20441978f8b1f7634541af8701243a1f3c28d87d1052e4b2c8869063019e032460f8717017e4efc786808f0eb234f42f287ad096212cc480800700e21ef407a8421232607b41eb81f688432f7416e43d798c6241c3d2890d0d9a24a444f88d3028e505430083dd219907de4c589c1138e27244e289c3137a170c04d41eda30a26244d989b1135e26ac4d383cd0f7a17245d3408f89d63d947e88c2c80cf264c4cb8d43131a23ec4a8406599de26ea01bc06503061c6462988a1017e1c045768067006e021410c8fbb0f9e1b4c965851b082100de05f81830e021c64450806718a6019444080cb17321bd401b808f0da6162c0f687cf18c2464c2ab8f410302213c5468e8d0a3635620f6c22520c63524180837b0fa1023e1eb8037817e060c380871915da22840338d3d18a6155c032876d11020354065858b16fe2bac01c8cab052e07dc10d81ef03da07ac0b9868b1ece187c3d687af0c623a141e38ad3006e2eac02a808f0f2e4ec427b88d510c63674114949a811f06042108675011d07de14b8d3d0aae0ae41bd82cd18c640a48318ad3011e07dc1ecc2b9030226244d889af1b8626d458289a883ef418c0c081f71196233446a8b1b11c2227c1448ba101be1222144cded133107de4aa896312ce0d243118bd70d9a0f1c679408f8302264c4fb8a0912ba37149b84067830601943bb876d11020344065871918a6228405f870115da162c38b86f509de30e43e887cf0da614fc1ec82b925ba08441bd902920c62bf43e2808f121e019c895868b0d0a048c0b3408f95a6418c2b881f7011e0a2455041f79322037c0fb408f8ae2023c4cc899d123e2652047c5712326060422484a926e2023c4b144499436286497a897a80cf24442248cb5004603d4283806709050f6636981830e32314c45080bf0e022bb41ec87cf0a7e1b4c3e8806503061c6410d82d1004200740f783d7214e3a1c0b9406583061c6462988a1017e1c0457687d10f9e146c36980652596021415d92dd0bfb0f64208c5570bfa1d6200cc8e110ba00620fbc9ff13fa080c4bb406583061c0405f80650da61f3c28d87d10e32314c44080d1019622845768b990b161c5c37a83d723ee07dc20882cd0a7e155c83294571e821a0411384928d0326cc78489ae8927464c211c1811ab110463e882d1071e108c66a83410f9e15548fb851b08223f047c18de90b8e265450c820312f5108ea39841c88230e3c1a093b91ea6008c6678411094a4ed4036851908de2b043c144119e8247dc8c98127044a1e7418281a50822207403f909f044e26cc48a89a8882324a449388c311fa5044113841083ef47dc38080bf23261f3c3e8871918a6060444080d111422bb45cc858b0e2e14f42a985571a7a002c16881f71e820e3c9dc8f530682008c24987830e5611f48418423044a3f5c539839922250f5e0c18701017e1b4c3e7851b0fa20a5c38c8aed0dea122c6a8949b28ba396c1eb840792e61006414897c87af2254475835d90c20062144ca25142a247c4fd41279e8215c48c9818111c2249c0478c7d1f822072047c1811bad019636987cf0fa2060c44080cb0e32314c05f870115da2e64047848b1aa2049c1ae87a321e6019429e945d12762c04a4d8285845226fc907895480cb0d743cb87a3044a060c380871911422e6444080cb0fa2023c0938ad31aa2122c36980bf028a1f3c06a80d118a62bb438b85551a7a1794142828907ae101c3c1892310f21a0c34081c300ca03d2142c5550a360d04142877f0e561dac40e89290c8e0f0c57284f686bb060c38087191732220406587d1011e049c6a8848b0da60a5c3e780d501a2314c45080bf15da162c38b835d0aaa155c5698145052e34f42f2842116060a241eb840708021e0c49188790d021a0c0e180f5193e01960948065000d0a2676b8b0f1a3e1a2c68287ad1d0a0a2401b4b0f8ed621e486980f51fae0a243444b038a3606041a082850efe1cac3b5879915cb0f1c8698fd70d11108621087c3141110866a987c308411e663cc90828eff32ec3c1435d8e32314c45080bf0e022bb42c586f50efd049e11a830106ba0c1478d828510f2049c343477f8a7a0e7c49d83f916022b4c572877e960320a44b9477f8efe526a572c1810f261e7c3118b0314011dfe35081810c7e23ac4768b3f10e6506c37e89c3187a26fa1cfc53d09de28944cb897d13d62a844ec826b8efe2712047c6d30fa20a5c3e7818311020344065871918a6228405f870115da2e642c586f5011e0b441c78341073e13bc29e8ae50e5621e41aa906315a62bf43e2826b144a28544be89eb15422c044fd426b8f8a060413589f913fa28044bb89e50b8e188c35080dd103909ae13584a9132a285c4af89e91b4a25ea135cb0313323f046df881d04d6367a581cb03133a25b44ca8b01131d2c0e5818983129e2c16311937096072c944af896712b22c0631186a11d292bf64c489b112de)))) (q (q (ReplayFast.packedGroup 6 0x12346318d1520c6526c1e193f700ca225c2b88711155101962469083191e44a200cc0370f9e146c3e882970fe21fd43f987db017e0064032853b038a0acc62182c328ae00e601c817d1ee2518c25491f7232634540c086cd045647442c6874a82fb15c40c08a1713d225ec4af89c3135a05f450c41c5806e1f3c032853b0032146c3e887f10fea1fcc3d387db017e071413581dd052e06043d1807884d7060414b841f0572418c57e87c5085e09ac06f89fb13fa28044df85c70c46420c366872b285a051c64c426b885e1f141358963129e259c4b089590c460e7a135c181048e0d241358a21133228b476a8fc126024dc445f88bd115a1b3c40e426b84d6111c4cb828903d909ae4c1826b12f9111e6d28cf113d510be50b89e912f626544af8da513f1107ea2e848d28ae107c50a89e912f626544af828503d1107e20f897d13d625849078996883f0b441348b01083e0e7e2c686a1183507160c087cf0a361f6c58f8fbb20c651747b887c5038a256c4af896712c212a4135c62303db16346ac41c59ee22b0c0e241dd932a12a44c841c5a8ba526c3e29063030207144ec89df13a6275c0ee9300838b1f14831848d0302235c0f64065838a00dc3f9855700321f3c2aa81810a361f4414b87f10fea1f6c05f826b163e3eec8318d1518c61d64032839f085e27046e2830b14f510be2ab8181085e17345f68934885f286c4d6848913850e7e63187f50fe6256c4b1895d12be1734263426b838a00dc3f98557003206043e882970fe21fd43ed80bf085e120c13587c312a2256c4b1894f12b20a1431186a11f9509ae05f8019006e1fcc2ab81c509061f4414b87f1085e06043e7851b0fea1f6c123826b06d20ae48318c63073e122422389b08913104402c8897113a238446986231dde285a241ceed1325111e4c4896f241e26a2208c3491db10e7e4f689e713d2362c31185cd069509ae05f80370fea1f4414b87cf0a3600643f98557038a091c3f8842f03021f6c13589ed131e279c4f289d10c461222135c0bf128a02fc01b87f50fa20a5c3e7851b00321fcc2ab81c5048e09ac4b9896d08920c2c223426b806e1f4414b81c5017e1fc400c842f0c461fd43e7851b0fe6155c1238181084209ac4c88d53278e4d22135c0370fe6155c0e2920f1265091e4c589bf138e25c459589bc838b00dc3f9855700321f3c2aa81810fa20a5c3f887f50fb602fc1598035188624d41618d1518c6464c2b880650106023c4e089c712e226f42bc89c8811f08ac9e588e1112e4bc2041c95512ba259c4ac896504561cd49f04019830200dc3e787d1052e1fc43fa87f30fb602fc29e8f4d0aae006415982c31a2a515c03288290105006601b8f4d0f9e14f428d87d10fe21fd43f987db017e00647a687cf0a7a146c58f8fbb0821006669e8557052e023c15c8c63038a06048318018838b155c6e282890306188c51089fd1362258c76a8ed0830726d44e5898304a6259a047d45d091a0e7a01bc0bf03061c0444080371f164434408832f011e1f443e7829704d6071429e8f4d0aa64874a2e848d048e0fe63e183c2848f0f0c123945d126e0604a4d94570452129c1699444873f0e7c4ea87c3048d0e7e1cf949b0aae060411486fd1112235c6a987c3140e2824678895c873f20a44e24247931a27544dd8229048d071613587d10f9e023c0c18881006e2044197910d1f161c0437a80bf038a14ec1cf853f05a209a420f83f9160220a44ab898d13a626ec11481e8883f20a46c541c58fa20a5c01b88110612443404781830e0202fc135875303021f3c44080c9065e3e2c38b86f5083e154415e945d20c6318c24681c50906235c4c789bd12ea4d244e841c5894a07142ab448d8c464c6a241cc630302101c3508dd6883f1f4414b803710220c24886808f03061c0405f826b0ea622041978f8b0dea10bc20f89450aae0b441348181052e188c241898f13ce27944de8d8b09131f0ca22822905a5120e2ab84830912111a20fc26b0f9e15540478037221a1f440c1888110220cbc1688f8b0e021614004841f20f610640f789228913188c350842109122ecc5ac89be891326544c989910f86247a241c449050a24ca224c971045225b2223c94f12ee25e4463896c8843255c4c6920f13a5107e6a8826b0306220401b881101923e2c38b87010b0a176c004907b083217642468d930b0e18c4223426b8f9e1f440478183110200dc408832f061244347c587010dea02fc9df85350a8e150c14b84072936517413589c11b8a27545ac89e684d71ef43e1826b13ae277c4dd84ab0c462f244448be684d720a4512826b13d508f644687bd17ce3a6c4b886a11379056ea2c86a1080d05264c18975236625e2047cfbb030600dc4088c1f221a3e2c38b80bf029212940ad8491011d056e01b8f8b221a060c4408811065e3eec965815b02921c0438b80c9094a071405f87cf0a3617f20e2c5670b0e160c23b84470c6230b20adc1490f9e00dc7c581830e0214ec2a185570b0a176c00485d9083221e443380228293060c440803710220cbc7c58fbb1a2a1c0490e87cf0fa20a5c965910d20c602fc0a4853b0a86318c0c0823d1112298446b815b0e92071211ec18120c62b7a0a4c183110200dc408832f1f163eec68a8701243a1f4414b92cb0f9e44348318309017e052429e854718c6) (q (ReplayFast.packedGroup 6 0xe8c44b88f11abe3edc113808306920a742088e34824f006435691f7044e014c3de8037055a1b14363868f017e049c0fb8e4323262b4c1d1884f11e2249c5468fb7152e0f7456889fe83ef00dc11380190d5a47dc09383a500a61ef415686c50d8e02fc0fb84890b16353c1d18446891302fc00c86ad0d8a0ab40298227006e47dc09381f7074a1b1c24441f79afe34fc1a481f6891347dc113848912ee35dc4ff44899afe3ffc223cd7f23ee089c46681cd05362a144a34127855a006436286ad0d8e02fc7c78f151936201437a87010682049a1d2c0530f7a006479f88968747464c56988e0839b25d44bc8b6b1301014e01b80bf13321e744d880bf00321ab451587c90d8e25fc14d814d00a609dc1a083492052271a029c0bf00321a3c3568a2b0d8e25fc0a6829b00a628841568a170d8a27b444b889b113a2c6c54988d31b1a43b45168dbf1ab64c044fe40538f923e3c72189c7145a0d2469d8a95170500de15680190d5a1b1c34780bf23ee00dc4cc897f1362276c50b8a2b029a4a0c3f383471eee28b444c8ffd0e021fc4494880f1052207406b8a210e5631442d681cd03a60e9201bc0190d5a251c00c86c7088e122401b8973218a269201bc44709121ef431080bf00321a3c36386ad0d8a0e8c82f803712de014c8318b1480a7006436382ad135a18843478f8f1f1601944d7858b1b9a12a42948c1a806f0064363905f0d5a00dc8fb8227055a0064363868f068e2de4542805512f61f9c246853b1f1e1f4c4b8805313061cd41ee908312521294479931f0a29123600c86c70801122600c86c712da26244c68c4713163e3c4148996888f188400c86ad006e47dc363868f11362a4c244898d267e20a484f8447132d122644b8b810c42006434786c70d5a00dc8fb84b309121234831806515a226a2259c89b069e25cc4d2814d053605ea246c89707ea2e0405f80190d8e1ab401b91f720be12244b7818d112a2f6c18486f52086268a244c8991252188415680190d8e1a3c217897b068e1f9c414881d0e6a25f44c184478a76014c3e9442f91360d3c0a69174874747dc4f6898f12ea27444d389ef0f7a089c14d814d068e3bac9418667112e27c437a83f50fe22e7a01bc2ad00321b1435686c7017e461401b806520c60e8c4f6898f13ce26f44f489ef19d61ef425587ef0c423ad21d1c03700ca0ab400c86ad0d8e02fc1d1897f138e282c4d889db142e28aca5a83cd113a4f7c469919321da3ff42d48a20874700dc03280190d5a1b1c1d189c1132627544d58979169628321d1c03700ca418c00c86ad230a0ab436380bf0746266c4e48a1913ba15bc91c87bd09561fbc18588890b9622b446b82e50c3e464c0d28ffd0e021fc4378858b22890e8e01b806500321ab48c282ad0d8e0e8c4d2898912de268c4d684ab0fde31ba1d1c0bf00321b1c35682ad230a00dc03283a3079a18848578930874723c41fa842f095626541d189c2885f2a4c49588f9113e23dc469862120c642f461585a91ffa2b4c4278d150f7a427c40e403780321ab48c282ad0d8a1b1c34780bf0aae00dc7c7842f13ee27f44f2897713fe26a4975814d079a2194468442f806e3e2c2c580190d8a3e3c6bf82ad030245844628a8d0302173c00c409b93f21fbc1fb4037855a155c00c86ad230a1b1436380bf1a7e0fdc1fc840f0a3e10bc05f80190d8e1ab415691850aae345469f8181047e24a440e840f0d8a0fe41fb8037088e154434987d30136006435680bf213e503c029409b8a3e34fc04d8946888f46142ab8d3f07ee103c28f949b1ee2026c72d442f92fe271c4d889db27ea28ac5d68c46881f282c4e0899313aa25e46378a0c87f327b44c789bd12ea274463789ee87ef27f44df897713fe264463789d2855b006435693bf001100de00c86c705a21f4c00c86c50d5a1b1c05f851b006e15542ab8f8f055a103c4e842ad920209ac8318483055a25444ad8955129e255c4b2948916390ab68318901119623341fa856f0c420eb42ba8b9b12e109ae4c4896f1352254c90789a682b710bc4d6403780321b1435686c70a86019428d8037154d01963fa8a89167900de6528f71006e25cc1fc89d4806f3dc483183c309562fb4a254019817e00dc3ed87f30fea1fc43e887cf052e146c00c85350a86152c0328b1f1f76310c7b88d1520c634f4135815b12ae26344eb87bd18f1056e69e83c318c6418c135931b293620a43de8961138a056c2444065806e1fcc3e780190a6a150c69e854b0a361f443fa806505660b0c55383c309560ab41fb8960855b12ac1568f5f28c20fe62558253125d09ae50589010956285a032c0370fe61f3c00c85350a8634f42a5851b0fa21fd405f80650572107c135897f138e282c4d8896307f2285a20fc96d132a264c4c4898b12a20fe6255825284d71ef4135439f8f3e3714311818284d700dc3e780190a961f4403282b90fea0a5c8318e6880cb00dc3e780190a86151c29a851b0fa20a5c05f83f900ca51740e2c7bd126501963f887f50fe61e9c3ed8d3d02b60194a2e415b878612ac5534065891a518ca4d83c30452355446b8ba710ee233444483c702b651645b5856f0d121a140a3872b21060d140bd8972803300dc3e7851b0fa21fc43fa87f30f4e1f6c05f81810032154416482cd0a7e154c15e92cb1a7a51742ab945728c6) (ReplayFast.packedGroup 6 0xc2c26081cd047e04640c081dd055a006436286ad0d1e02fc2b383a5048e45ac04787f12325023e00c86c71a0204641568d3f0d5a31840ee86c50d1e45ac49a87f10106023c4b889c906d627022b3c4c10302077400c86c50d5a1a3c05f8b650a3615548b584c58fe2464c596430b8982073411f811903ba0ab400c86c50d5a1a3c5e2830b074a1004123cd3d098235fc41482468803154439d43a5898206044d289dd13aa26ec11586211a7e173428f92208617006435681cd178a130411f81dd055a1a3c5b2929b0a3634f4123858d10520e944ea42479446282431083cd12062f042c58df5144908fe08c818103ba0ab400c86ad0d8e02fc4ed8247047e4a6ca2d423f96ca02fc15680190d8a1ab4347936d047e155414093f322d623443f88a932369091e51587c1138e276c4d894b50456225c1d187f1105245ac510423f89de2d944148aa0839b13040c081dd055a006436286ad0d8e02fc11f81cd1baa10044cc897f13b6285c515945d26da258c15287e70f823e3c12382290616222444888d7167e464c264858b1ff9100611f81cd1baa077415680190d5a1b1c204840112f62654907895e8813266c4c0920f12c9100600c81dd0d8e130411f81cd1baa1f9c0c086210f8210244b9894f0a5a132c45f88d708923e3c200440983ba130411f81cd1baa1f043f38421126613040c0920f18de303c4aa88eb1f1e3e2c59f89610b1630f20e6c23f03ba0ab400c86ad0d8e02fc0e6829f8982060450b8a0712f628644ca920f12be303c94d88e3142a34f423190bc839b006435681dd055a1b1436380bf053e3e3c7c58d3d0b1625142608d7f0302131445f88c508c62a3459a81cd074a303c50643a59206102214fc7e700321ab4630823f03ba1b14363868f017e103c2e683a525360a7c72d43a5853e37aa185c229054e1bf214fc51f16d623444288af4847f077415680190d5a1b1c34780bf23ee00dc0fb823f1a7a3e3c69f85cd081d08fe00c86ad128e006436380bf047e276c4b989a5218a263211fc0bf00321a3c36386ad055a07dc01b85c123ee13040c081dd053e26643ce897f13623f0414d814d1f1e14ec3f38347250608fc4e387d3145a229418586cd05a23ff4172861f0b5e0694868876f21ea040c30d429f80321ab48fb81dd055a1b1c05f829f12de26247c187e71f1e31bc3af429f8c42006435691f7098206040ee86c7294a0a7c4b687e70b8e0d1c0a689970d9a3e3c4c5429f80321b1c3478931044e52940a6856e83ef25ec4d68a1913ae2654113814d053d077615680190d5a1b1c34787a303ee155c27885790ace17dc25489ad029a0e942ff8bc513ae077414fc29f0adf10bc77543a58bee12a42b380190d8a0ab40fb856f0d5a1b1c05f815b074a0464296817c8acf0ab40fb85570b96159c0ee8b650a762b0a2b3c2ad03ee155c6ea83a5003202fc2b386c709e21e8c3cf868f055217dc5688b1306dd17de0fb893c8b970ab40fb85571baa0e9400c86c709e21ab405f87a30f1a2b8415c851b04720b0473581dc8af3286425489fe8adf27a425489e48acf285c25489fc89e325ec2548976874b256c254895e868b005400885b727750b068b2822d0be60b0462641f780321b1405f81f7068a2b841d29165065609c21d2c2ad068a07dc5708535169e1eac6ad82b91ace1e5400c86ad0d8e1a3c1d28979141a2574507899328720aa42788359051a051c2fd91d689e30d145a787ab03ee0ae473b8d67094a006435686c709e2159c13a856f277613ac40a80170eea34722b7cc531eaa1eea2b3c7170b6220542758f6f0002490a278c1f7068a39dc6b382b9107e008c1568ae10a6a179469e87950f1a1e6c00c86c50d5a02fc26e8e3309e22054197827502220ebc22983eb09021cac3b8839106821d0440e44f18ee61c5c3b48e5509010d160fb8d6700321b1435684f10a6a2d947858e7900d201ac1a285298b5214c439b90a31ce90d160fb84f10a6a129405f80190d8e1ab43628d6716ca3c2c03287d31cf20a0c28185290a2217043f8868f2936518c49c87950f3e1e6c41483451442288c5128735267514a67318e55004211f423780150e2e46e2281cb3d0f66313c7e844f1855a24fc1d2c4ab128107de032879f094a0ab400c86c50d8e003c356868f017e07dc1d284c70912053c2558037142e27a44bd8995135a286427886ae898f152c00c80bf178a1f4c01b85c1158e2fc404384e709d216c472a43a580321b1435680bf0d1e1b1c3cf806503ee0ab41d284891e6a06243f88535094a1f4c14b848d078e13dc7b889471a2a1e8c3cf84c712ea01fc61f44f780321b1405f85a917e614c2263cd150f461e543cf84b3150a2c0461544b391362a4c8578b010751123628885151e1e03c486484e8891327544d58979141a2704623889b085e2a4c4c98bbb03121fc4a1c41f7855a006436286ad0d8e02fc5a78d5f03ee0e94223899305862e341958f5904e3137c13844479abe006436286ad017e14d45c68f34874b1e8c3cf84ab13d225ec4af89ad075a28620fbcd5f1ab60ab400c86c50d5a02fc1208f3503ee26ac25589ac83ef0ab400c86c50d5a1b1c34781f712f22834507829b029a17ec6c641f78f2a12ac4f4897b12be10d450c412780321ab48fb822700a61ef401b82ad0d8a1b1c34780bf024e356c032919315a6))) (q (q (ReplayFast.packedGroup 6 0x3634135410d80a601fc01c80190d8a1b1c00785ff021a0b343c8855123ba1efc078824c80a7027400c86ad00fe47dc01c84c10302077415686c5017e04fc029817d0bfe0b3469e8d7f041e326c40690630b161a0469f812728f6266a0bec053013a01fc01c84c103ba006436286ad0d8e02fc691823904d605f483182271e2a326c4c7858b211105f605f80190d8e1ab436281dd013a08e40298621098201fc156815b0fce47dc01c818111c205f4478858b0b1a353ca5e89ea80a7027403f82ad017e3f04029417d817e006436281dd013a1b1c260807f055a056c3f38d230d5a47dc211413f813a0064356807f23ee00e4260818103ba0ab436286c70d1e02fc3ed87f50fe2418c8c988e111e204fc2ff8d2302fa08e40f683a8827f0064363807f0fea1a3c3f886ad017e464c3ed84c1030247dc0ee809d20c623844788fb7124e233415686c51a7a35fc6438127152e0f744cd409d80321ab403f91f7007213040c081dd055a1b14363868f017e046416183b7065617cc8c98ad3101e20543d58f590b16097c5c6851b054a13241a288bf027e2b5446b80011f6e44e411585ff0d0101fe01c84c1055a006436380bf15c20ae40df87ab03f60d1404e807f0656459412f93d701260ba4026407f83f606fc3f887f50fb600e4570851b03ba0ab400c86c50d5a1b1c05f81e900fe07320f4c09d03f6006435680bf037e1fc48c987f50f561f6c01c8ae10a360ae4260818103ba0ab436286c70d1e13bc6ea81e923fe051c146832906820de47aa8293102a3b5414286f51bad073604e81fb00321ab405f81bf0fe2464c3fa87ab0fb600e457082b9098206040ee82ad0d8a1b1c3478c611a7a15541858107011a2204147829106820de40a3881d102a0e14494858b1fe20a7a04ec1fb00321ab405f81bf0fe2464c3fa87ab0fb600e4570851b057213040c081dd055a1b14363868f0dae0bcc04e8275065620241b585ff039a318469e848f048e051c0b480050782117c215807f06160ddc1c2c9ef137a263c33793f711e10dde2608181053e163461e8d410ac10c2e4f58a1521e6288c5ff8a0880ff34f46309193098201fc84f938906160a7c9fb858d119a2cd2123c28d05220ddc5f0824686d70ab4260803903f6006436380bf013a0cac0df87f50fe20ae435691930f561f6c570851b03020774362868f0aaa13bc8ff81e9028e0a341a082931daa0a1411fc8d711c6173a0f4c239098247fc8c98181047e3b5414288e111e219bc5c1807f213e372c4c181e914490a16260844921e61634142423fa32613040c0830b0cde3ba44784239945610244f7409d803200e415c81bf05e61b5c0fd8ae109820ab436286ad0d8e20541c6839306b21de43b88023013a03542db844f047e155411c804c847f07ec0df87ab00720ae457082ad00321b1435686c70bfe02242f28fb5090200141f5409d80720ae41c68341003206fc17988150b1607ec3f887f50fb62b8428d84c103ba0ab436286c7001e1ab405f9165052617fc04e8c611a7a0154249830b047d0a4e8c984c1030247fc149830ba32613040c0909f18524e22179c807187507ee0df8039057200640fd8881100e1dd466841fb80722b8415c82a50a764a6c0df87ab055a006435686c7102a09d424c81fb0dae186417983590e7e17b2179c28f051a0bcc68541fb870a0de40828781051e0a3403781fb05e700040b442a58c1a1efa0dfc03905720064107880f101a390400c80390572083c4068ae109820ab435686c7037e375441f86a9153a11541528d4d0a0a01ac28380231eaa12043b88390854b02fc00c86c503ba06fc6ea86c7098200e415c86ad04720b04156820f193634fc8ff880d0b162b8428d818106820d64152872b21ea464c149c2931f82356422490f30b8e0a164f4828513290a4e69f84c103020a4a107c7170eea09d443541bf855a130401c834505722b8400c86c50bca155410782f30112023402f91650dae008c0df82a50e2e1dd413a8392837f00e415c86d700321ab46308ae10a3613040c081dd055a1b1436380bf20520e341c882750ef21dd454e880d037e12042c5919315a60fac00281691aca3562179c20f00720ae426082ad00321ab436382f3101a1aa415284551a9a08443c042f380722b8400c86c509821554440810700321dd401c82b909821b14363800f270e307c1c942a580721304156880f101a1aa41bb8c2e841f00e457080190d8a13042aa82ad1a7a1ab4630851b057206040ee86c7017e1cac3b4877115c6326c406858b041e07343a2919315a6091c6a68341052724b440e42478a3613040c08055011a0e441a09083047f207480093b0841f07f40fd86d7011a0a4a0e6c02300be0d646a6408f933628ac4ee898113920a945ce403980321b1449d84c1055a073411f803913ae023c2008784811f0ab400c86ad143213040c081dd12be14b498a40398982073411f818103ba006435686c70d1e02fc185808f00720acc5b2822d207608e428d820f023a045c5778501098a1eca01cc08f0982073411f80190d5a1b1c01c853b126a1f4c14b8947126213040c08ea6807313041858d23039a08fc08c818100321ab4363868f007225cc4d289dd28fa26ea01cc1cd02320ab469f84c10616348c00c86ad23ee08fc0ee86c50d8e02fc68080391bea162c41482f2811f) (ReplayFast.packedGroup 6 0x25a4678899e824f006495140f98d82520c0cf82c701f102fe3fa90fe8113259c50d93011339020e4b28a191446454c4cd406999ba1b04588806580324a9202bc22d0466453c33540538ff24aba01cc0190a86397c3e94037a54a356c9ad40198eb602fc00c868f0d8e1ab436282ad03ba00dc029836915c2146c03480650072356c6af85350a86464c5698c611a7a020c51589ef1302259450689c9133628cc3de82a9045206246aa8bd711a621dc1e4805702fe05ec0f0820681070ab401b805315c200e429a85431a7a00640328d5b15a602fc6af806903ba1b1449d86ad23261a3c08680830112258c5058c7d1f35020e4e0808312a904364a88993213e3e6a044c6ad18c21ef4114823e807300e449e4069806e014c15c8ae1055a006436380bf22ca049c19585f3102a2e14152834520062bbc85f80890581014e01b803900a601a45b285350a76515a034c03700a6375401c80190d8a1ab408689ff13ba14d47858e79105201a4035852914450436032803700a6375401c81dd055a006436286ad0d8e1a3c05f809b0a6a12b43e98f0b1cf201a403582830a061f6c3f8852928ba464c20394630f8204344cb8c6f13b1043608687bd293504363e0864311c620a4612409b937e1f0404d40658072019449e40538072077415680190d8a1ab4363868f017e014c7c787f51f1601944fd8d7f030227f44f289f913fe27dc2e190ed0c420f3460188cd0e562e046d686a9002a2a7422a8781043607ac376942c80a7014c49b4083a7123e6a029c053006e00e40ee82ad00321b1435686c70d1e02fc04189fd13f227fc4fb86210fde1f1c1fb8b65021a4a6ca2b410d93ee256c2aa8c7f21f5020e02981dd055a006435686c7017e020c0868a1712f628644eb8995140e1f1c3f48c6e821b014c04180190d5a1b1c34780bf021a07b40f48a2b0f8e282a0f6c99b0f8e264a0f4c79303d21f1c49f41e9a652223c5469202821b0064356810d128d06263de82291219043605f80190d8e1ab40ee87ef00a6020c20783cd006e359c134868f0b9a04342d485431ffa1f4c8c9813f0a4e3e6c5e08c7d213e2bec63789de827f258c4a78d6918de2542086c10d0a46149c4b0410d9ff62334a2e8621038a3554a4d4083806e359c0ee82ad00321ab4363868f017e0acc5b2818919ca146c2a187f10d76318469e9193028e396c1e1807f879a3b0c5b54053806e00e40ee82ad00321b1435686c7017e27a44f789e5137a279c4e887ef0f8e0fe45b28543283900de086813f00321b1c05f86c5001e014c041814f006e0ab4140810d027e006436380bf0d8a003c0298083029e00dc356806500fe0ab43478621091217340fb41cd8b9a25ea09fc10d00fe014c01c82ad00321b14363868f017e27f44f289f912ee26a44e98621027e27dc5e28991085e373209fc3cd215e4f7c47b89bf11a63e3c33e410d80fe014c01c81dd055a006436286ad0d8e02fc2ff91851abe06044fe89e513f225dc4d489f70c420f3485788f111ee234c87689fb1f1e390c2009063074501fe029803900321ab44ff8d5f0072006435689ff00fe020e02984ad098d01fe01c80190d5a27fc02982ad0d8a1b1c00780bf029e0ce401b405380a60064356894680a724d4029807f024e0064356818923ee1fc408c86c50d8e1a3c0418ceb12ea511c4f8408380a601fc0c48119024e345400c86ad017e1fc48c987db03ba0ab436286c70d1e0434041878f0aea122468083cd17d6253c9ef8954824f06243d580190d8a02fc161832b110e09c45c64083a32647dc093814d2326020c151813f079a27040dfc3490d9904fe8c990af11e223dc1d188d318ae3a7a093c97b12f2253c4b883cd0a4e17345bd410d80321ab405f805300fe06243f8919323ee1ea408c86c50d8e1a3c29a84470fa6123468a829709ee0f1c2598f051602053469d946080ff014c08c803903ba0ab400c86c7017e06044fe89f912ee26a44ad89bf260a18843e482a30fde037c36640538072077415680190d5a1b1c347805300fe01940c089f912ee27fc4d4895b13224c1431087c90552089c0bd88770fce238203fc03903ba0ab400c86c50d5a02fc03f899b136627fc79a8339024d01fe83180530072077415680190d8e1a3c310807f030227e44bb89a912b626444df93050f920aa43f78a9e80ff014c310906303ba0ab400c86c50d5a02fc79a918500fe269c4d689a3135626244a987ef079a149c3de85cd174d01fe00c86ad0d8a02fc79a918500a6188483181dd055a1b1c03f897b12ea25e44b6894f12e20f3429380590f7a1fbc33a407f80321ab436280bf1e6a4614029862120c60774156814d00fe27a44f389bd131e256402c87ef0f7a0a6c75a827a80ff006436286ad017e3cd4029862120c601fc4a8809d875a264a03fc0190d5a1b1405f8f35230a014c310906303ba0ab434787bd024e0a6c03f895f0b9a257203fc14d075a05ec4e087e905be1e92029c03900321b1435686c7017e26644bf89ed145627f44d889631e6a1f2421a8a0a8073077415680190d8a1ab4363868f017e13040c0803900fe47dc04e80531f1e390c831919315a60e8c486889711e22cfc7db810d0472056c09f853b0fa60a5c0df8c7d272106fe260818104d60d24542817d92ea345c4a7413f8472464c26084830aee052425185cd0306)) (q (ReplayFast.packedGroup 6 0x225c77541b78cca12b425a84b7036e145c1f4846f004211f430d8613021216f400a845d237106de0a682970d1e1f2402a842f2039054e0ad8153005e06dc21e4153805e292c3d882bd02a6215400741b78032289c94d89b682b700bc3ad815b1dca003c0a9854e82b700bc29f8ee302b609a4256875b00d61994017853f030212d425289431c32064c1928ad320c6209c0d5c9731a22277a0c9c7cf04861b2a0adc75b240101ae017806b0e1a251a035c02f0a7e12b425a8a4b0f621ea43d6800f00d6250c0a9815b00322c4434787d3052e065486e899f130a28745018a35136e1f143f382270d4e28bc0c981ab139a3acc64686f5123e28e20d5c99f044e2784a068bdb1f0e22244528a6105ca2a947bb4195904e24e20adc94300d600bc9008c33128d054e29f84ad09720af4770406b8bfe00be0178943168a00bc00c9287005e006465381530d721f4414b8dfd005e12d42568019195a1294035896b1452281462a89b880d712b401781531bfa12dc3d686b90b3601ac27f84b918821a2496e8cc91042288c4b089eb12fa26bc8e8869b044e212a0a9d2dd003200bc25684a5296e478c4108cc912c227ac4be920f1441026e410897c80d74b7401784b5095a006457087cf0fa61ae414b94b702b601ac410809a80d701aca5b409b8f9e1ae45758de9144101ae8f18821199227147608e8a805f12b40c084b5097212dc52587b10f52129429d802f16222b8434787d3052e0b2c04d80190d5a1ae47c491f7032a054c1f481ab0b82177c011806b20c606dc0a28015088a34e48c983a30f4a225c47888731f6e2b6c67e899b1af225b20dbd063004647dc2568181096a292c3d884a50f5a34940ee83a3232623c449389070f4a3edc452887319fa0d24366881d028e427c09481a5117506ae00c8b110a7612b425a84b90a2e404c07186170c3612643bc83031169054e25684b50972007c2ee849500da145c30d861308fa0e1c08585bd08ba1e0204dc02f0a761f4c1658ae1162212e43d4815315ee1b2c0c981ab0bba026a0d5c10514961ec43d487ad0046058409488710356142462890d9070620420c9c7a9028a4fe47b141538a7600bc08287d305960a5c5888ae1095a12d425c8a4b0f621ea425281530d4e06540db85dd032506de25284ad032a12e425a8a4b0f621ea404d8193804601ac0c9419592d6281414189f4820b007c08285df21b1054e25a82970d1e12b425c84b70f621ea403681950a2e0fa423792290c360e0c794830102a5065625a868f095a12e452587b10f521774011806b02a7418c5d781530327043c89b415392d626845028987292626e2087c81f143a27cc4b4899f139a14b4745408f867a0e0c181914880d706dc1a9830721ce0bfa017cb1100d617742ef80230a76292c3d887a90f5a00bc36086c702a648043e981930252408c0dc81ab18a22a3a017c06b0bba177c011850b0a7612b425a84b9096e1294087802f00321ab435c8f89041e4bb458381fd011d00be29d87a9032a1b2c0179200832b01ac2ee85df0a16142425c84b714964b9c5568c5f032901ae29d806b15762c4410d806b0a7612e425b86c7047e145c9ba806c848f4b6c4f1421b962214ec03586b51575065629d8aba8137007c0ca406b8a76026c588806b048e2c1c1f2821a80d71ab4525853b18be14340358b9304e2376423988b2848f1ab429d8a4d04e2039486c413f91861332087c10f12ae1c544a8410f821e0aa41538972821f2634155896c813714ec25b87d3057608fc28b806b049a09c400c84a5095a14ec3e982bb0f9e12dc11f851700d6093413886b900460a5c25a8a4b0f621eb47c4810f002205146929345011f07741239193011e026c3e083f9027e208c141c9a1130e483c518413f894a04fc4aa410f821e185c30d84990b7909c686c8a53021d093629d87a9049a184c30b849522762044900424d8a761f3c25684b50f520934087861b092a1154365802f0b7909362d780d10c361254900424793a6255c4e8852d040d08fe1f4846f003e23ba10dd2070a2d023e4ff808f13dd083e3e78f170fa502260448a24840f274c4c6915113ad07a64d7897d144a4d3451341dd94961ea40dc8ed2832b0f940368516824b267c54d899881130224500402f824a1c74437871b03ba1eb43d88a4b095a065425a84a50d4e00bc00c87d3040e162c95282b9128653248fb81811e8220944b48a031472267c0f489b6840f049438e886f0e36077400c881104ea4a920eec01918a22044067914d0c2d04963d687b1149612b40ca84b7024a203440785ad18a2075c7144195826610ca092c4ad030212d425286a70d1e00bc0348019101a1f4c2c5829700ca0ae464d906315a604940d381dd032a370c0fdc96725ee25920d3c181140625dc50089ff1a2226a20cacb2503ba266c4b6899d1a222622092c96113f6374c4cb402f80d200bc08dc1a7048500be08d86a70e0e1fc400c8535095a09540178f971e1633dc08c8d12805f1a9c31483b31cf200bc0038237024a01b437886eb003a424208dc7070fe201a4588819503f6081c29a84ad0faa0954127811b005229b47168416840f18a4383865b032a1fc49a99279023238520fdc6290e0e196c0ca87f107660ec41cb935302321d9a0fbc181099507b6316915a83d3189480241e1a51252244c641dd943a) (ReplayFast.packedGroup 6 0x15e01085f0809b08c402b403d80be017402685a30b3222842c58019041e002405181f911d2237413a81d51126018c15c82c320c6023430f80a9007a372457e88a7104a03744fd403da0c6318c01e40a98302280c5138969136e267c2dc87c526e237248ea408d809a166402e85a304ea228446e81d500c60ae414b8019041e002444981d9039e23a42c580a303021fcc0fc808d20c6412c3d98c63094a12ec25e83d9000e04a40a3818d147227345178623037d0236026859900ba168c13a88a111ba075403182b90032083c004889311d2169405187f30f620894a14808d19823354054856d18160d9c359906115fa343c453921701bb16e4412896113d6265c6d28a20815336cc0759060811b34a463d8f55003e4182031c393071603947aa405d809a168c2cc88a10b160064107800901461fcc06e805d00be23a446e85ff0fa21f4c13a8c73039e07640ea81ab0d1e0e4c1c58093011a040486b806301521ec47b0819906ce3354a148d0f20c106663d883571c2608dc520800681531ecc25d84bd000e02a4094816319a9018e0fc861f0f5e06648318c63007a280c5138a2f2432284202fc04d0b32019202ec04d0b32006416692a4809b0064107800901461fcc026805d0aa20b843e9873b059a2a3a02ec05d041e013406e81c300c60af400c800901461fcc3d687b1097612f4003816305220a3402f80a9153229348d08dc128a102a61f38a6725cd01760e1804d041e00243f9805d0f6608b4054405d857a1ebc743805d052219e43e840a98386013415e87d10fe6006410780090f66028c3538811151e09d41978a9d23bd018e15e800901461fcc25a85ff0a7e1c340318a49015220f400791d90cee384a0e1c04d038607b62ff80648387013410780090356318c02680dd041e028c0c087f3003207e403288e911ba230437a881106260c24831820b038600f6412803d0319070e460899f145e26dc7f68984831b20944cb8a2112fa2fbc51240dd8032083c0048b43254901360c6804d0006083c00487f3101a070c35386270836482c43787d11c26399c06e82d083871fcc406881103b6013425e8c59031a0064107800901462a3c6ed872316a621b422d845703da37240e141ed8032083c004804d0006063405187f3151e3df45a984bd101a20440ed8ddb25922fd460993270c3e31642e092a5263a36d44138181139a28444b489b723aa4f2a0c6c04d097a0064107800901461fcc47488dd11261bd462e881106263164005830904ea2a7422d84570b0e21b48ef80a720b61ecc30f819920c6063498e8bbf114e485ca358997144227ac73d89ae825b1e543e2812c831b066444981c318c6224c460819920c606040fc818d0415066615c88010915063630f889303f20664245818c83870f6c7a585ea831b23040c641998c3e07e434786b30cf2063415c8290831b06040c687250692319445288e7113218fc307418d8302241c4528c65025b09ac4d8404d8032083c00480a30fe6086c743804d11d223744498c5d10220c4c8ef830927f2412c3d984bb000e04b435981990aaa2b84831818c83331fcc3d984bb2096066483d85d91a4a10520c6c0190b7e15543e98825052e488c4fd412d8032083c0048e870fe6086c051804d11d2237462e91df0f6612ec00384a5102209d422b904b065a224c18993f9061206040fc848b0fa21f3c7ed8c6320c60a5c28d81c30252051c096871300460f1c9818cc303da08fc0c680a70b0217043cc8ba70306188c6e341ed8302037c1a4881b136226ac1cf9128831b418c17388a5111a226413e818c825b007c1069402809b083c0048e870436028c3f9804d0d4e04b443791df1546204c32e87b3280e313a096c019041e002402686a71d0e028c096820d0b0a4a92096c019041e086c026812d000a4a9400486a70fe64c747a5827e825b1fcc09640dd8032083c00487f301ba04b653b85870192379a06ec6a7000a07b40968bdd02ae2ae457390a9080a1d540b9819c809b006410780a30fe62a3c10d8019041e002405187f304e201348ef80dd04460932138c01318ba4e6a06ec21b041e002405187f323be0374126c0070976222a06ec20f009a1fcc004821b0146477c6839105002e18cc8258d21094a00140c081f9049a1a3c35980651a4e0afc37a84570b8217642ed8e9707ce52bc973851b18c634543958901103a0e7c06e424d8032083c00480a323be18cc8258005239e115c9528f4b057e4c0c2ec82dc847f26ac6e286cd1381088e1638a4284371fcc4068019041e00243f9845104361a9c39181db1021086e10d88ff1d0a399a10dc4790eaa506400e8e870445083e48b87f3036d07e63ed8f41236206dc90e41dd8dee1a7c6d18640836f385c05184c31022152c53783f3092d06ae1678eac82b702fc629871d1f19054e4c682270355040e0fc816c80d700bc2ff802f02b601aca33894a80d7054c0ad806b0cca00bc29f84ad020600644cf89e125e626140c9946e820701ac0a9815b1286252c017853f16221ae43e98931096a3e243e484ad03021294081898d13b6089c31088d711c6303a081c10310462682081c4b51f120a5c25684a5044e083c0db90f50ede040c43441b7894a12b414b8665096a3e24113820f096e06dc1f481dd00c2177c28b41b78bba06da107c14d0f9219940c0919311c2))))) (q (q (q (ReplayFast.packedGroup 6 0x152c3ea4345902a034c8b1849f003e11c4987433d9b321362194c7a90f4e197459d813b0092139c2d990ef0ff90c2e24f846f0bba2fc2181c5a72182180c39042f39ef61eca174c62100fd064e00c8192821b04344cd42218fd20882173c7bd26a10b663f6942285831a4464841c78546071a15fc7cb069509c67bd827083df13bc0f7407f8f8e01fa11ec17104790ab63128bc085571f941ee42a59ef63a3a14fcf7d26690a4e115841084071f24101428b8c4a10b2142c7c915090a0e3e4843483eb02e40fa41f794964b520f5ca7724b1028625780a082ab08d464a4107896237ca07fc63d007902ce35b815080a3377c01e40078166001a01dc03b000d00ae0158006804f009c003400380060142061c003018501c6001807080030004061406d800201b2037c00100dd033e25384c103ed025e7ea89d6811f1bfc3838ecb009e03fc04780cf02aa07ac360870918ea49ac8c292010596042c1418097050a44da04bc1070682025c9614285a92a164440f899f12d23c4c4db4283943a087640f8a1e82ab023c38386ff02aa07ae66e918a82ab023c3608b10819f023c0678284821f134c3e740cf8d823f7c2da40c5819e03147f7408f8dfe1c1c3848ecb011e472c9008af30505023e04780ff009e1c2c76587090e0e1bfc37a8181239648045d7848b15c24a6c08582b90d7e146c29d891b06124404087881f05b1043e0c089a1130e28144b589f51426273c15483fb17cd023e37f87070526023a083c557143e26e450292a912d6284c44e80590a42173463b408f811e47dc383804f1f1203fc37f94ad020e17bc5d7836d134226e44c3943b044e0a6c0a68a851136226454989290ce620741e390fd0b82284c0359084820f1c1c37f91ca811f1c1c37f91cb011e041c14f828b0682055407f804f1d961c1c37f810b03d6037c10e8b99021e328a10ec6ff0e0e013c07f828b020e05540478b1106820a7c765810b03d6037c3858709054a08740878390854b008400e849f171507ae38587090dfe18a43fc910119060e3c6ca821d1dea07ac93c86f2811f041c14f828b0682055407f804f0e163b2c38487070dfe023c3fc82a4854f020c4ff42a5a202472c085891b071e1f3410e81eb00423d9c8a4408f8682037c04791cb0216246c087c297021e4b0a047c303019e0a941c887cd2396023c30e84710c2d0a9610e8021003a127c8e5861d0c3214ec2f641078dfe0a7c007834102aa3b2c3838107059a0e340698e7d23950a7e38386ff05272ba42a691ca8517055414286bf0a8e0ee42da8e2b095a002c75e428582aa1c1c76587090dfe472c141c5ab0a86042c728427f8a563b044fd427d941a1a644bc427185160e646ca4031806201c2121cacd13c507be8c290cd25de13e45b5805912b106e6680895712e60a8c4d24165938a26bc4ec896111f628220aac7070dfe480207fc7070dfe48043848acb05861c2c76586ff15f21b0432a8a8704cd02de4e789b91426261c129896a816b0e4c0f7838c816349844bb404f8e0e1bfc8e5870b1f3a1fdc7658629009e000400184bd016a160c97e8e8f0bae176c00486a71e960b72027c70b1f3a1fdc314804f000e12ec7f5844320f63a3c00486a702aa0592027c0b71d961c24058804f046204cc7d382c905860acc1af80ff001201242e940ff826608c43fb86290f661a9c7ed8373095e09f4a508071048603fc07a40b18e163e7405b87f71d961c243148a3f0162174c00486a70e9e1ecc2be81b90e9a448415a404f8e163e747658629009e12bc25a80090d4e09f42c084410db20df45fb876104e2153408b8023122603fc1ff427d8fee176c2ec85730373008c0dc8164809f1c2c7ce87f71d96161c2c192fd21561b642eb802304e200242a2804f0ba509c6002816117a9013e76580cd0e163e7497e87090dfe013c70d8543229102de05b80a284db32045568abc816f3b2c05b87f70e1612bc8778587088609365368bf88487008c3a6887c847f13bc119c5ef230107be0f79130829f07e46ab8242814b1f2431287eb1c4d028602285a109cd01d602382c90a96003c0528bd30142038c11f8bc500ea053c11983bb1d9219a4131423f81420b242a58bd301c6193c8ac807484471fe4608421f8fea22141918a711b1d086e17093ff0d4e189c6ee854b04da2ad46c08364841f152c3e9420d80ba1b2a105c5470fa507c636382cb1e9208642a38cd3004210720ecd2450f6a31f20e1c607142506fe29a8fac80bb017401e871f239648042a19431059613d20d5c8790d1506661938143002a12720c6c21f004207c445c817281531ad415d80a8830f07844a98989054e26920bad4310b2a4f92046c4af011a162471c8a4681bb1fec624407b8a960b3c78c405d81ba017401e817500f64a1a0bac05d059e002402f85511e3102ae0ba80aa81bb00f402e92dd00121ad480891ca80bf00f48e5405d80be4b74004805d0d6a00f4588928681533a0c0c38b2680bb017400486b5014600f406e800d01520aec0ae8e83164e18040c3c1d1028502a649e8181015226344c589510512264c2bd8988815334540548d2b18d2208c18789d312ae358c4d240dd801200f47a59286815302a44b540bb8d0e061c3c140a9830217144e78f031426278c9e589b8811b12f4001801f0175017e004803d1126480202ecb530011) (q (ReplayFast.packedGroup 6 0x2a0c4fd45039c9e03fc35f89371bba140c24583d30aae34f48c38505104a26bc4be896104a62822282c98512d226dc1298a1087a71afc1e945039c9e13ca07fc8e901fe13ca280c6bf15f23d0c2794193861e064a055c6b3095a02aa27fc54717190a7e037829e89ef37dc44e44f587660932279c065250d04ee023813a83db07b42794087810e39e2279c5ff250d136607890c90a1d133629a8aeb07fa3c2a060c4ad0a6a446c28a80f1018110c621888f084b300ec2734129845e343412c84f3037a34c40818128899303ac0004259845e18dc12c925b04c9131e11784f3037a29a47f744798dd61bc423c8444898b17344eb44c3898600220f4c1e9144509f613e9366897b1afc1dc8b69012a14da25dc2c306560e2c1c980e51eb60442089c11300e9124e50587bd1325105e50489af142a28844cb849312c1074615e834a82bb3a0c20b815d05762c9c3d7828d03a23cba25cc65f022e3652204c4ad0a6a307420484e8896f14d40ef84e90ca2099225acaf9231d12ce2e09084840b2ddc10244a18a4e094a228c5430fa616a43fa8a791b2e114401c449793e627a44f889ed13ce35bc4d3898f0956125a24cca15144a28844d7899709561bdc24bc6230f960b9a249c7bd091312ac14e8227089111d67798bad1db111866298b9903aa018a22dc22d0fba02d41ac8b08882714b45b743df92921cbc4a543d9895634621e0c54317190efe0ef83a98c9613a21c6c3c1264d088e3fb8235198e12bc3fb82231c1e1d4491a81550b0e3b3401191e118190e0e3f88c8c86ef1a9c6b5434f8ffe4644198d2dd250d0c2e3f2872f1f7102d619580b504bd0c0e2938ffa84c738147cc425b8a6a1a9c35f8f0a827707fc09d8e8109d209841d98f7c83ff098c0ff826684930ee435f854708521094237838c847b0f342938d2c8413082431387ad0c3e07fc131887b058e0b2415989a5047a3eac4dd822b0aea14d4274864b0f9d08f65cc801508b23a043e686628413035c5cc9271167507fe3d787271ef906be6298331035d077e3168376835f16cc629886f027606bc13287af1efa0ecc33041af98a604ec2d9886f09c6198497f8376832b1fec1834193814624da084ca95050900a6256809f0a7600a484285150bbe064c08490c907b1064e2568029210a177c20d819302ff027c29d8f971c8a428c30e916f061500a629d8b55095a027c0bf80290836103c851819315163e5a0bfc4ad0a76395a014c53b0fa60a5c5aa868f025e12b404f817f072a3e4c72a8fa11eca004c00a916f08a60f9433d86770cfe40f422d8e97005217042ef9213070e0e0c3d9802303fe20543ed81a524a2065402986f910be190447188ed155e21cc0d7881f136e077c4cf41af947a104c51d4195a0c624dc9288195103e28c44d089b925861f143ae4195a0c628bc4db899f158a0d247c3910682ff14ec3e9829716aa1a3c09784ad013e3c2ca1884e519ee1ad41f2867b0cee0f8c33f858b0b4e43042d4903d05a211147c4924b0052041456387b30046170418182090ffa06bc37681ff0dea0d04453906324a206544d08a3d13721f14124888f11120d3c45e817f0ec620720cad251103e28bc4cf8ac5047a305a097c4ad013e14ec5aa87d307522d9416385a7218216a436581091caa19dc1f1867f09d23df492d825b0f66447c0974109895a14ec84285150bbe03068648461077e13a204fc5ff011706544a540038a76000c3e7400f81a60bf2001c6a70a760f7c00785ef00d617fc04585130a2a45c42ee883507d2001406080030212180c04f866114fe075c40a9200813f21bc9004003813e187406a8003032716a490040c1893e115c00a8a7e811714ec3e985ef00d6022c0c985c10181064e29d87d3010e015494d85ff0d4e0f7c0c983252401064e8fb853b0fa60a5c49b8d15240214c43f48193257e207449488991aea153a060c51101824362152c2a5207a13b222dc0172182184c22984e4880707f4201409d9312263c4a8809d12d9114653784ed012237c2224c7cb1f91111e31081899682062221ac9ff1402279434b8a568867266c50c8e8b13fd10be9cb8951054626220b0c365085e008400e816105ba2f341ca8d94885f360c1b2442d933a18947b644238df645845948be2883714ec57044178d6a1cf220ac9351cee47944a4893509161ab457085351cee2f4464488451e66052c39a87b520d110462a187d6881f177c5a4440988b23f42202c535057a0acc78543ff9ace0e14363807487fb14d45c642458d2a089c122888f11122a4c5308bbb10320a121fdc54b15d50fe61688b7e87ef1fec05e8a5a87e711ec23a857e87bb1f0c65843db8b2220ea1ecc5a718390a1e116938c81d30a1c0748000850f00b407480c281670ae43eb40a98d6a0a1c0598ff9046e08b400680a88793150c57543c38c5e48ca1dbc2b3045a0a3457780ef214906ce159822d02c60eda097d43121821ff409781b323d90f0611688170f6618c492d43b7851a2bbc1d8c0ef00dd0ea62a18b8d095a3e5c7e68e9708a60c2a1d2c54b20290e8e2a38d5c816702cc736439f850a1e845dd43998d721f3a1c8d2531cf10e361dc941f0942294433180151db50e162a587d886fb0ff494a87df06ef18ac92d43739cf213a21b5c8851d6237d20e3c14d038e22521b3c5531a950d7e7ae90d48697) (ReplayFast.packedGroup 6 0x3c04465433d830202b434788af003208fc3c684bd00a2122c6af8af316aa1f3ca56833d0a36189c1b284b909ba02fc49b8d3d104a141225ec1810d1e22bc279449d897a092211fc0ad047e25140c0868f115e00643de899f132e1a7434f898f12da151c8589464847f02b4347818116aa08fa221c4430d3e339a221c9850d2a28d211fc68f15f206044578019088608fc2a394590d3a4a84513446b92b21a744a5423f8886046449b868f15f2060445780190f1a1f5458b807d05922e5c235823f1d6e252a235c9790d3e284211fc46b144e08fc292850488d720a475044438d1e2be40c088af28b902b6347894d015a49445a8868f0302110c56e88c08887494422182c308ce15c47a684f288cf1ed40c082c30792276c4178a2088871a3c0c087d50a8e15c45bf88c088773dec2568163058910de0ff8f7a82730f345f540ad830202b437183f702720b1c1b881a30c090fde429894c8713150c1cc40ad929a1ee4347818114fa146c2a385430a6a152c056878f0f1a1e2c3c38af9091625b44cb899312a22624217809d08ca0164465899b11aa189c1b2889f190902b60c08a7d0a86151c4a687b9231e0e24417899712fa02b4199438993a226344b9869b015a2772199c33313d50df64f3869b1419025604a800a867b27ac4be86a3144d0cce34d8a22855f06040e484e919ee077c23542a5854a067a0ffc1570c0107d62a381f4827304e47d282c7164613840ff42a58d7a0abc1be41f583020ee40e484e903be33820e4c1810f5a3dec099865e81bb037404cc181035e21bc1998098826b06041dd801500260a92080c181035e026440a40f38b6209d204cc86f03020cf4024809881cf06049cd83bb01bb060419e81af09d6077c330825d1029026604c865909d502f691a84668133440c0248134811b026401e808d01e5026606e84af0ff6179c221863510da43bc0da92b303b63b9a046c0dd000a143405e87fb06aa0fdc0fa80991f0a4df42cf859d062e29ac0e781c901ce0404046838b0a8e1f3424e91ca81cf0d543fd80bd01323e142ce8a6b08764df204cc1f506aa0fdc06e8005017a12bc3fd80e70a2e21b4233843709d613942fe910114d600440e4901501320e2228bc7fb01ce0d5405e90ef0b3a29ac21dc1c91ea507d61aa80dd017a12bc3fd844310da42ec87781b514d5037605e80dd1f0a167c3fd937d14da3a8c1aa80f38a1a4a1a06ec0dd14da12bc3fd80f301e215a421d886c81bb29b405e801f095e1fec06e80f3032a4d640fa443b8ff602f41808ea30876320428b80168bfb001400e84af0ff643bc0e0886d09d63b9c21b8a6f01a6440419f45fb895e1fec1d9824d22d117de8e586b90fad17ce579814e8be3264c25589948bdb00643ff8a350c4217122f5c73328a9177e6c386c10235176e64e89fe892b125450645d79326263c2de89508b9f0db42e1439f95aa29841cf45cb92ee256c4fb89e50b7b1a6c2de45c5945e0064518423d904e276a0e6c979039a25b44a78975170e2eb411e45c38b6e261a181c993132a2544181898e8b7b0f340a680590a4e0a8c62b8ec511aa1e8477f44118d8e0b1c20845b9844e14dc2dc895912c6253c1e68621284916e611380590b7218843d288e1113e233413d823d029a25d22dcc97f050627b22dbca1313ea25ac14189a086230c4490645b5976a403a10ed3d10b9a087450e45af920a261204dc09b130d13f602c84fc8433497c4ec41f183e23d2416582190e8e151c66945ad8d7211ae2358b3a8a3f0f3428f883a8b4b401c51885c50c85168e3fc8e47089e142a1d8c29107620a322d0c52d1229166e8608e448b332bbc805929b076116364668b811e49161680689ea8b071bcc23b8ea48aff0c547fb457d81d2145205ac32b016a246c2bd87ab1b5d15ee1c981d5123504de6fd813718a5130e0048543098514860f4899687eb11944cb43db80322872188cc31142506660af8198812f155c1ed831112ae27544e989d7012e3c4a188c227030e0c44818889707ea3a6447043db9356254c4d489ad0a4217341ed457793b24b7451342c58f5a29d209ac1af09d60eec1d98ebb22cd04ae09a812b058904d602382c5026a44b22b9c22d065647122b7c52d119d15b61d584e48acf0cac9b24555998a03a22a9c4cb118a2a34320454f859e011c7648fc30c1213a456b86108937087c48b41a38d820df20ccc2cb04321b1c42c8c430346045c0cc44958c42282a0b9c77b0efa1a1c3428495093605cc80d816687531eb41d442858f920a140a694768a8b0b2c66d4537848210bc4b7829d129d02c6058895a8a571f044a591f7145637f44ee424b84520fd418787b9049502a631780a888d30eac80a84e888cf29dc3fd81eb1b56161a1b5c7f106d50f461e8846708d21582294c7f927ce203228bca7701ae034c7de8443228d14363fd8595017a176c5ab450b800a18dc23c4509a35e1ee48cb44c583ae3a4a0d6c9d5098a06b210ed3d10b9a087212bd13f029e2be4359800925b20b0c195818b06ce12ec28187ab04ae17e2281c32b016a097c584801d226114067c480a31619053e96c80ff9c9e13cc2818e4f01fe140435f8c9b20520c6c78a8ba5029e122c1e9871d10de0d042c580d107be155c69e8c63103a246c49482cd118622648c394110a1226444fb8b8712b514260c091608a0f))) (q (q (ReplayFast.packedGroup 6 0x227c13d805500b2284c29a8b55171a49445798e7904b5012601c8369240201240ce826919fe00e402680ad025206920e5c7b512c5069619e814d0f1e1e2c0ec855d1dd504a61b4811d83020e24279404982e2013421582c9009218a404786b915221bc411f8ab680930b240ce826919fe05c401c804d015a10ac0c0878f0f161e1c928833d029a0d0c44b889b11462a4c5dd86710e560f1c09487050e0632e40249251042a24dc1b4826903021e3c3c68789068e04743d78f7d0de639640d283ab05ca03041868242823b494410a893703021e3c3c48d0d023a0c245cc8eaf05ca069437987ad0a82139c2a380b6823b3d44132811d03961bca10ac22f157a3eac7a8412986d209a40c0878f0f121ba437687af0c6a18dc0d281cb24b609946718309068e0b9449b81bb0252152417582150f9a32a21a1c14d1dd50cf651587b5146d0b261b4803924010ad611781bd05e5093e1c49200833b060412782cd00720674023894d0f7232ba127c20f030107fe023803b0c5629fa023c54b0592011a0cec1ff24a100e601c824f033a07fe0c0854b0e7500e600c8039129503ce0ff89da80730604079836b030200e412782b4866b4b7c1b14327864e0426084922e81e7093c18980f2864f28ac3de899a862700640c085a90a8611446cb880d0072076c62e873b1abe0cd214fd00b076e03bc14f40f38032093c3ff818100ca03cc11e82dd824e0ad6412835c847b357c11e424f856a093a04ac3b91712386c35f8ebd09da3f7c04a42b583020ad400c92a522aa03ca15ac5a90a8622bc63591171019098677385e88493165c00c8e4f04921274005425184a20ecc2024251895a10143778390849f23d40c041378d8616cc4378136846700542b142319b4207fe3de898c839326743de8a2c809b013435381c9033903ce0c0880f01e620320e4c04d0302072411886a70d661f3435a85430a6a08140ff8233045e02dc88a823d89760c4c0ea8c528467060429a820510ae150c3d984d109aa0c4c1308315016d07fe0c0804d0d4e1ad411881c90a6a08142a186ad0d6607fc08c918a83ff060429a854303fe02da118c1c90a96060209dd25b09cd011e023813b1f2a3dea0e4c1c90fa502de0e1878d126e08c43da896b13ea465429380b68463258c4bf89b113da46342504205871a06cc7bd41c9809a1ab416182c9039207fe0c0803909f6289c19e89e083930b0c636804d809a1f3a073c4671299013602680e703921f4416181810a8607d692b87b528b9072607381810c4e1f3c0e487b31efa0ecc32f824f1fe907260c084d30391074e0c087b31efa094452241c583ea06020b2ca290f72265a0aec021003a0b72090c9870f7225b2073c04d07ed019e51e87b9133d01360568181115e019c0ae804d06ba039c5aa84930fa20e8c00681650dea0174028858d0241049e4cf87bd0b890486093834d02423bcc3de8950833b07144a2418d92fe1ef44b6405d830222bc1ae8b5509261f441d1800d02ca0a5c1a6801905a207fc19381d31022076c0c68147047a126c02e418d831a06720e9c34d0302167c629823d03aa3f820b2c297069a0604406880f0b62167c6298275047a075c0e98fe105a1049e4ca87bd142d01360c0804d05920d2a026c18107462d441028067056a1ecc026820500ce2d4415a87b31efa0574118866b072a060409384eb04a21f42093c20500ce0ad43d98181024e094426f87d4824f0604457820500ce2d4415a87b31efa0574118866b072a0f1c57c84e90a3606e408c893700321e342c28f710466049c0b2433d80320cf2119c2190686100c4188232880728245f58960856b06043d786330c62496c15a90e518a50ad60c084eb1eca20320e8c0210f6640bc15a415d840a019c00c818103a2122c21b8119071a0dc489e9125001a2934201815c887720c44c644378302019c457848b00323da43de848b0ffe17140c088af06ba20c44ed4205830208141d1843a86bb28843de8996840b060425684af00ce22bc00c80ad0f121f3c2a3854b058a051c1028d5b0fa22be414b8493069a08f424c8a26869b26c43de8988847b1e3c3c3823d0f7a26543528950847b26644b1812100b23052102c0670ffe081449987bd047a1712102c181095a1f3c2a384370a9606e41628147115e00640568787023224dc102900904aa0cf6418894a84ab060425684af0f1e1e1c4ab89d70d4a2752102c1b9144e29544ec820512f9048650b84851361019e0c0834d021e019c073c1810a961f3a033c181069a019c26e87ce80cf06041a683bb0c4e2a8c47281810c4e0d341dc83b3067a039c033859705a22da2033c42b01ce0604313834d07720ecc19e818707762a8c48e89370f66095445780190f1a1e1c6b9894b028e048401f84e70a36019c7b884bd02ca0d74258895713ae016460a8ef2897b1e1c3c4821910620d0c6228517142912c60c389d506ba26aa1a6c6270302196c5d4865f0e36314c7cb834d09d61314408434d8c4e3dec2588117074635ca19ec43b107108fe0c0865d0cb604cc1d98cf482030eec13a40e7830206bc04c80e6815b08fc0568181067a03741dd8ebb02010cf611f833d19ba12f212ac181095e167c01e886d0b0e09547bc834c8abf258450489af00b23d3a28bc8970abe312a033c06713110d7628d8787188a0d7444e450d80b2) (ReplayFast.packedGroup 6 0x2b32026d1cb145213cc621882915f2261c35681d8809300e401287a703021e3c3c6878724a20124353804d03460b847fa851b0a860a5c0b291cb09e6208496e8a13232a14341b2404da4a20124353803903020e1410d4049a4a2060402683890d7201241c284f2809306049288389007202b40248243024207c4279404d833a494401c80250302019c02686e3034601bc49b834900fa207c4d0407d8f720a7451b8139142501be0c092510dc6019c3fd87f9103e0c42026c039030204849008d5f009308543dc85b7146d00e605681810f1614d401c804d01ce04a402480dd0242019c21781af00de3c2c73c805500fa24dc5d78d75103e50ec2ae407d835e048401280ad0ff201f40e5889b152649fc6c687b91335072e3c78787099e09ea037c06f24a106be4dc87b913110376024804d03021ffc5aa80dd0d4e00a416e40dd804a1fd449b80490252039c0268039030214d43c78f0b1cf20714864853116720a5c01b894b104a26bc4be8a2301330d24084404981ce00e40c08535004a01240e587f10fea06bc04c80dd183a0ca435381be839701340c085351c7506fe7ba8e7883732ccc5be40498302012459c41a593ea1ed44f6417f839625aa099ca290f6a2882024c2c3030201340244129830204a41638b38825306042cb9251023b1b045aa40e7809a027a037c2e30301013601c818100320134a33807524a20e2435c8165070a48ac02681810072519c03a8852809b00640c0804d037e0fda026c019034a00e40c08535004a06e40379251023a0f1c02680e71c6d0136094804d015a1e3c3c58787067a053433888f9113e09dc29787b524a904760c085350f52145406084d917e101be00c81a5023900e601c813300de37f4279406f826601bc0c08535007205fc15c85f6834725ac3dc8950833b27d43dc898e82ff01bc900413380de060429a8039023f0e24492407d94761ee44ce406f830214d401287a900322b8403785a9081e05fa037c019030214d4a344039830214d401c801915c2012601492a48073060429a81d2804b00e44a68039004a012402687b524a206045b391e4809b26c43da89b8804b012401c8025137201340c083890f72262481b8f70809b01240128039108500960ce8039009a10ac0c080250c5a1bbc11b84ad00fa023c72392d10dd24b8c3788f5d023e2a4433083bb09b6135c00b813302e20ae419b8335052a3d1c7ee806e82e308dc1d8413385663e5203ec181004a1bbc25684af02e2067401c804d015a0824099807d03460acc7ca84d50fa5068e0c0806704a239dc6db413383020aec0d1407d8d7206041c480250dde12b40b8819d007201340568243056601f4099865684131e344b58a3713ea28ec5099377143e149c156402582e2067401c804d015a10ac0c08f7b047e009415982b90412093c12142518f7220b2121c1650f1a1e2c12187b912d628dc4fa8a13248a46547cd42438f1a1e2c1214209830218a404788390dd235b423e83ec804b060401c80250347068c0c086d10a8614240c086d10a860cc2012c181009a06747bd8039004a150c104862b0766301c6ca86b90a1108260ce8181009a05c411f8f7b107218a401282090c9a37e2104c1810a8605c40ce8039009a02b43c6878b02ca08243dc8243931e1194086402583023dec3ea824302a220e415b8fb5077e00941d44243830218ac1d98c071c7d08fe7bd853504a21b4411f862b0766301c785423f82a2494c7da417183022bcc0c08049007205c44dc854703a72d9492841718302151c02480390f6a05c49288b651361067e92d8c09214905c65798180825f0ee4212842908de3f8c75e8ce0809300e40c0812f24a22bcc01c8171025e019c928819d009a02b4215878d0f1608243dc899b12a2263c0248993079a315c4688a93033e476a024c12f0072494402481210d822d540c041c59e4239e20cfc4870c52023c5fe412f825e067c35f81c4833f04bc0248269033a0134006819f126104be01c81d3009206740268181067a04a41638371025e1ed44b189ed1672276c15081c3068e04e2097c181007201240948371009a0cf40e9817104d206744b589e313ea0a8411f812f0a5e04e40e1423f807205c48e541f588b2395406041d382e200e40e981f5041300e44a641f59f2206041e087b5105628820e9c2c303020f040b8804904d2067401c804d171200340cf8987130a20ac4be4171809200e40b892dd024240dc09441718092067401c804d030205c41c481d302ca25340efc7b928c9074e0b886b903020e240e2800d054a101a0b8c18124a204a420881f48253261c3da897e809309a40ce8039009a06043c7878b02e2012409481d90f6a1ee411f89db037226344ee83890d7205344ec81c504aa15d429a8b69055e074c32887af03be12dc1048c1c847f06043c6878717a2069410a9037067a258c0e185bd13d908563c687870bae266a0d2c18117a206920ecc1810f1e1e2c4b589e3146e2f444fa83ad142606961fe84cd16aa49441dd83b3256d04a61b68039240204a40b8819d009a02b421581810f1a1e2c4b58a37029a06945c6851b0a6a151c9bb90731425069651b826903024944314808f15e61ba437885c3156e12b433087b325be2cc473c4129833a00e402680ad03021e3c3c5878707be48041b6896b146e0a8c0a68bbb11f2)) (q (ReplayFast.packedGroup 6 0x62425585cd03ba188c4da80e712cd077631d87e91bae420c1a494a283131ef45078a1103ba25e20b5c63b00a2250400c8e4307be24dc3f481810312280c4c88a0113ca325c34e82290c46080c10485570836037c31f88e3117a05ac40e42098406390c50086230032280c0c08bef11c225dc47882cb11261f4c29d843484071f146a9841b135106260c080511282390c3f48177003212a40c4895112ce25a423582290c461bdc6eb87c30f8a257420d8952831324ec02889410952060431d8e430fd214b410182cb11261f4c8c9853b18c20624499420380a22504254863b0032390c0bb82031622106c365826b1266369445342038c76230425485bf09061f0c4998229241e260c37b891e83e731ac3d488af0b52150c40a865309c9078e254841282ef15443e982cd1272049e00c8b368117253400c854d0fa6049c166808a824f25342a687d3052e0b5c02dc54d0fa60a5c3e786c90d7e3d2c2618127003207cc5c68e4307be082402d8341205224dc8318349136e26d4a518989136225bc44a82d51231016e00c8f4b0a9a1f3c35f86c90fa60a5c8fb81f3171a390c104868f00b628e44c289b7133e36340a682271831016e00c8f4b0a9a1f3c35f86c90fa60a5c0f98b8d1c8608241ef868f00b6260c4da8a2d133a0e7c0a6820310ea1d940bb405b8a9a1f3c36481f300b624c20b5caaf11ae156c185405b80323d2c2a687cf0d7e1b243e98297171a390c104805b0f3a04244d8405b80323d2c2a684c3024e1f3c35f86c90fa60a5c8fb8b8d1c8608241ef91930d1e25041f886f702d626242ea88e311da22f456a8aaf115a0b7c40e88df03c60c2c14585cd0ba2016c2ad855911620f420b5c0191e96153426181270f9e1afc36487d3052e47dc5c68e4304120f7c3478109029a418c2da90290b8205aa104c9b31456260451a899b1466089c3de81dc83e73d2c2a687d3052e1f3c364868f00320b4408c8847126e34540f98e251a2a07cc8fb88271472505c4c29447136d07ce4ef89e1134a27744b9822b021107c6310814d04e6089c47082c083bf14d426681f50f9d03ee65c81b5246a1bb40aa84410045006e00d80fa83b318842188bba83a70a6475241cb8c8a22ba0e4cb730a8a17ca04ac5470129070e22286ec837f07cc6134117822e05a20d7cb3916aa0b2c36541a5809e1fdc1af417982f236320d1c7e30c4e1a9c1cd419d801212bc3fb88b682cb1ffc0ef8164831f250c2e4893e831b27ac5588a2282ff1eb42734139901e31742fc4135856600d45b3929c826718843da829b048904ae3fc8015042e06d4285923c82530ae441983510aaa452a093c1f91f120e0c69f41218fe20064161832b016a37d406885f8823f3e5c0df8c1c81bb2bc42ef40ad9cb229b2048c22f1df101f69d68019146901be3138edd0cb901368fa82aa80730f341564025809a00644a58827004a013401c818100921fc43fa8937127200643ff81810a8e1e3c5708b8d0fa63574248834d024e072414b818d06920c9a026c181004a00e4024854724a22e3401c804d0d8a060401280491f22209c123404d83022b7401c40498a8e1ea43d386bf19c100e601c80250f561ea43d3842b0302012402682b300de024403e86a71ace06cc671925b076e19fc95e83a680ff038c147406f809201346fc8049009a0acc01c80ad03021e343c5806f01ba047c35c86c7038604cc19e85c9034a148c03f814715de083c14f411f81ba01bc8e540dd809201341598e4d030101be024804d0566060472680490302359c024804d09e6019e00c82b30ae612ec0c7845a809b0124012804d00ce0064037807d023e0374424411f80321ea40c0854315c216a457f87d309ca0aec36581350ca60d1206ec06f00ce006401287f107be1fcc0268049007202b43c6878b1a7a13cc570851b1d9e20944b08a091f36288a03ec049030222bc03e409185761ad4633406f8092019c03780190ffe0b74353807d891613ca037c66500321ffc0c0854315c222bc1708231104e049a033c04924a2060403384f31bfa472a033c543023d01360248d67030101260c0804d00ce012400c8d5f25490126033804d004a0604024854b0f561ea42a7807480cf013401287ab0302019c0378049809206ba037c12b00e9019e0c0854b0f5200642d48aff09ca083c048916f1ca1013601c893f00de00e401281810f0e1e2449a80dd009a019c00c87f10fea01f41ef893713d627a41a485430b9a1f4c40e829712522264149406780ce24d2026c935007200943f9804c81bb24d40378039030225644b0807d0a8601240bf8b8d07122cdc4ab407d925e00943f9878f0f1a149c03e8bed104e17341ed407d804a1fd449b834900321fc41ef87f3030201f406e854301cf149c02c87d3052e13dc14940dd8f0e1e244cb8d3d24cd01f601287f5126e00643f883df0fe61eac056818100fa0f0425d82c30ace2be40c7850280fb149c3c6878b13ae01f42e68f9b13b901f60c0878d13b2275c2a185cd1f4a094c4b9406f926a17bc037806700322122037c06f0072013429185c9004a1e343c3878900321fc43fa83df126e0d2440e89290c8e232c497406f807224fa033c039009b012402687b51042208c03391cb09e640dc51040678302150c5c687cf1c464802026c1810f1a01342a18b8d0f9e278c90086ad0d8e) (ReplayFast.packedGroup 6 0x41404b87ff0f6e207c4a580a9098200244a084a904721f042c888230a0217bc05d89ed26da258c4bf82a909963a2c45f88c9126e118c43187f91ff602042418aa100aa01ac0b085150a263f147e785dd21ea3c7c01140bb898200244a084a90c4204a44ac89d112ea0aa405d82d306dd02ee00480ba825318842608009128212a40948957129e303c47188d7017708941148227017624da080c7f9020104a631084c100122504254920f0a5a111c4b98d59126e089411380bb8ff2040413540a996fe025c40f81050ffe02a416682b90176267c4b489f3145e26dc6d285ae817702a415c82cd0c5e025c0828f3b09821ffc3a186ad10163e7c34281bf078e02ec4a090ad09522acc3fc8b11126e120c9b585cd07ba2334125841e81771d0c31782b901460552054c0971e76208c08284c1231e26344e889db12e61ab440586a1028e02a415e842112ae1e8c42540a998660b4204bcf3b104604143ff84c10a021edc0b581690c5e02a435a926b1d5a224c3e7918f131a14ec3a18da70176202c09483c70832182c89781471fd6025a0b4c16b104604143ff84c10a0200244a084a90b2205cc15d82cf059647dc4d2898d13b605a44ee82271ce105ce0b58f3b104604143ff836d02be1b1c4e889db13ba1f5c336853b18d105ae79d881f020a1ffc1638c4316a61f4c4f98a2f266214ec33693d08117099c12f808b1ef905a64ab852d13a105863d685150a2617747f241178802310c01a8135045a045c5778599063905662ee83c482ab1ab4575853b02aa2dfc342868702e63b1c0ac8005073a059c00e8d9320721064305858082b314ec89583e7225e06a40ac8381070e39bc30c41558fee18bc3a1880b1b4e335c6f0906d156504fe2a88d4a81b7189c3538b110916036a094cb111f76318a093c9d51e262692092c9b11e26258a085c7b7027d041679d8f4d06d9040615c835102520a3c146831901d232040aa816881bf132418240cf853625ca052c51d019d013e00486270146013c0d2927906ed022e7d88011150d01964a680650037006c093894c8037253404581770032006c1c187f51d6606dc19284510dea250405280e713a227844ab89df13b61a7406f89d281cf1fd40db831b025102963fa81b712823acc37a8383064a0c4c228811902ee006407380a50f46089c4c68951131e26744c881251e2a14b4475858b16c5039e4db89b51362254c4d389a90d3a037e31181e2814b3acc08c81770032029414b81e10fa60c6c78a860d18a20e4c109857a814b1fd40db894108a21cc43e287f5036e250475986f5070607e422883250232006407380a5133e263c4ce89990d3a247a052c119064a11441c181f901ce1f143fa81b712823acc37a81770bde006405280df13e627c44e8895917de3c544ba858b05963c4c54087d281bf05dc00c81010d1e230434e87d105962782052c7f5036e250419281770bde276c06f8a0b154242c4052410183f23a5448f919313be259c449920f1305039e4fe89d30412264206fc9db12c63c542c58f12814b1f1400c838307be07e4192811902ee2c4429d802f0d961f4c1689029020a0d041a98dcf02d5006e4a6808b1272039c00d89450a761f4c1658297126e039c085841b20c62c443478177005e01444a08e430fd2006435391f70202037c0c081a7014a26dc4da8953134e26cc3f5852d20aa21745e540a5805e0f7c3f4834902d60f1c0b08a39146a261405289f282c307ec0b0894682d714ec84285150b8201545ef881c82c314ec0b0898313e20a140a6852d037105863128bcf21060f1c25940df895228044d480df09e215e40848a02820305dc2d4811e8037253404589371272039c08580511282390c0bb801900361e8c2558557141622bc73b8cdd0d4e026200dc94d011624dc49c80e7021601444a081770036418c080899912c627b450589b1053a0a4c02c85271c5d040663180511282006472183df0fd205dc66e8af70f4e036c04c85cd1e2205841a4881d125223cc080853723b505864da8953134e3fa44d9410180a225042e68af70f5233740bb88990c8e07bc28d84a3250a16a40f9810109c902664c98a0f142226ac4bc8a0d0a6e026206dccdd0d4e22bc0b0401b929a022c49b893901ce042c02889411c861fa40bb85ef00322b842458e770a361a3c0c0894519ba1a9c630816b13ce264c5078a11276225744fb8979141a0aa45e787eb07962174478856f01021ce406d801a82d71a9c0c0868f128217340c2893b02d6060c4b3803912c90616216899a830708a4735416b930600e44c0410b80a22504721817700320f045c68af904020b0c28d868f0aae042c4f68a0b145a05ac01c81850ae60624515410b85862e3400c8cdd016a1834085886f0c9105ae28d81771362258c505828104a606144bf40e780a225047218937003218ec07383c1171a2be410081810a361a3c2ab818302d608ac4d494a30aa5060e1e080510402155c57c868f171a146c161863b1c8605dc00c8573030606143658189816a06cc30688ab0c91060e31d818282d71a3c28d863b02d6060e6e2945313ed05ae631868f0a36060400c83df126e05dc2e681850306188c0ee40e78c7601444a08e43126e1fa40bb801902d622bc01485431cee1a3c3e9906318c60a5c1658497031225444c980e71311062600c83df0f7a)))) (q (q (q (ReplayFast.packedGroup 6 0x60c1598101007a0af415c87fb01ce02341ad8023032638140c24193807a3b342ca9286830b174c943418381ce082c0738101046a1fec25787b3030a060c3e8803d129a06140c4c6b9232106162a194310a721f520c1c101007a25340738269250e10548c8413b81ae0cfa04bd3c1012d0406080813a82fb3dec2a58258828b042c9fc814500221aaa085c637021505ae4a6801908861714515869912fd05a606380cb183904060b582b9020236e40b4417781c60442080c16b02ee039c11a826902d24b74080841482d305a48c8417782d205ac15c817396fe46420b5c7ff02d24a1a055c3c9015600a20b4c0e71cee2c2a0b1c3c92401057e3fa8cbf0bf1056631a86dd000e0c12073c0e702ab013c4a6413b929a039e3ff801b01ce13ca06fc0df05fd04d627283a509d504b631c82f2825318dc81041278a66388205fc7f5017e032c2fc412581c20e3a08bcc83190203b4064800081f73dec2b680fa821708ec9ec4105806a253207dcf7b09ca139c1da92ce81ef3dec09d404b8ff202340258a6d246a065476693a28177077c08f40b39046006a054c235011a1fec2578e0d21ea088c6868f8101f643ba04bc7f9037a320c5ba850a80d7150c2ca94310ff612bc2fd8107298a48d2027c93d006b2c2c04b8f3b103e041401a816b02bd00d603580971e76207c08285ef098202cc054804f094e47544f38aa1132600d405d404f81523cec05985510a3601ac0278097108a207c08287ff098214042f787b701ee25042c8810b18c6045c1618af90d1e04940938423145e25fc4b189b114162dfc2de8a2a824f25644f989751502269c5bf85cd032e27bc98888d0824b025c027881f14722dfc09a41178f6e263c4cc899d12da1a84211410b92821644054806b009e025c422881f020a1304245810b12961ab4832410b9e760ae4059855100d6025c260822d06da045c01083571c0e0c7414340f78982002407b82b909162dfc3478a2f155628e207bc4c1014624dc0048c63044203dc01a8a2f118228e466c89b681ef0a244b689511312418c2178349089102a679d80b30aa201ac0278097108a207c08287ff098214043db8241084e03dc24187c3015216444a0800901461ab45bf893709160a5c1258129112e258c14989b0815313040358f3b0166154404b8241020a03dc241881f084e146c02788450ffe14043db810b1242200c1878937014625042e680a9044e049c26582b9091622fc4628b7f0d1e118c5468239159e4fd2054c4c10ffe3cec28087b7009e025c422810500d602cc2a8824101ee042c4908803061e24dc051894109061f0c40f84270a36049415c8b7f232602a411c41258982090424181250f861edc0bb8d5881ef3cec2a88097020a17bc26087a30aae064c07b4129845205dc1eb40f789821e7c2538e5d13ce2a848af895c816701ac0278097108a3cec08287ff098214043db8b8d01ee25042c880b3232631842b89065027e2b840b440b3903e02ca07bc81f12961304575800880d73cec40f84c10a7601ac00480b395d6252a035cf3b040214ec0278097108a208c40f8105128212a42c8806b131e267c4cc90b102522bac11c85a112a101ae4a0859109523cec2f78105040201ac29d804f012e211440f87ff098214043db815502b2058c4a586ad0fae40440598297025a03dc0b9826b044e235c45f8b5e82e712a4260817281ef1edc79d8105103e025c100894b0b2212a42f7806b009e13043d0817726da258c745837f099630d449b80f711920c2473f88630046020402a8fc482ef188c4b38983241e27c20b4c4a9098205a40b9d36d0f3a39920b4c4a9098209ac1138e9482c70b2c78c4155840205540afc15f129505568c98941095208042608501027e08e43e080a9044e106c093c26b0f3902a625484c111ae238c45f84cb26da22540be40979e76207c04b853b0732252a04bc823127218ec0278f3b1046207c08287ff098214043db8cdd012e002429589411c120db41cc90371bfa146c2a880a9132628344bc8a0f135650e4312837d177102a670485cd1d3a07ba04bc1051e761a9c05480da809f207c04b8155009e40dc4a5404f820a3cec0aa840102c64dac04b863b103e208c093852b0982013c4a085910f6e1ffc4e88c6913ba17345d1416382aa025c79d853b040205861cc918e82ab025c40f81550d72252a0aac097024e023c2608105009e25042c886291e76208c3db87d10f9e196c32e82970a36154429d927922c222fc464846310e6055455b86f10ff224dc2198adb0605055666e8c750359049e2608105012e013c4a085911e76208c3ff86a71fea0b8414b851b0aa214ec05480db040e463c4c6815512ae1ac409341558d4e18a41688365046a2fe40b1827081533cec01a84b4812f3cec40f8097015204d401a894a826b3cec5858201171a04142f787b70982002463089410b2204d44f68a2b15420a0428f413596162be408286cb127602ee26080091282164479d82011c122e3428d82c3080204143db9161117e23142318a8d026a19b405d8978826b250450683391dde07bc02a8135045a40fa05dc7b7181d02a604b8f3b1046207c08287ff098214043db894b015200242b88941095202ec03b8551025204fc4e889db13ba19b431087c113aa2b4447188d7044e36f421e41299a96263205dc9331e76) (ReplayFast.packedGroup 6 0xebc6768a4f019e005c27380d10f9e1dd41c740d789ca33e422e844f0dd1033e6ad83af19da293c00b8f570eea1f3a01fcd5b0a8643044578d5f09ca139c80a8ced149e1dd47ab403b805634c400780c5037606d47bd87f9015234341798bf90c5e1b9c0678301007605f406b80f709ca139c07d8fd108a6492c08f83eb007e2dd46b080ef22de179201fc7f9005634c4179862f015200ec686817d001e06d406b80fb023e0fac7bd84e7249600fc5fc84e51fa2114c06786e7018a06ec2288d5b0bca0454077c4811631035e10f8535129a00ac698800f018a1fe4179862f0152343406783010612187c7bd8bf9126a035c8a393251f320404085899327a2283450592dd01dd042e02c8dfe8203150c29a851b0201035e2a18535005634c400780c50ff20bcc317851b019e0c04184861f1ef62fe402a810a807700ac3fc80cf06020c2469882f30c5e187c7bd8bf91a1a003c06281b501ae314c860801708b200ec8a3819309d2015428d810b89e604064a6818f015246144a0802b126a15fc92881b725ba24cc3f0822701ca283450580ef826625e2072c4ab263213e201dc00f03760394011802b1a6203140da8c53129a1fe4067830101ae005c22c90c105e618bc7bd8d0d264a492c01d84df1f32358407a85e503523c2a072c02b1a62003c06281b518a625343fc80cf0602035c00b90c105e61b9c3178d0d0152007c072924b09be040456380ef2321040623d819681cb3dec0d29146819f003c3fc802b1a620bcc31786e71ef6343406281bb036a001c01380b9002e008c0c980e52182116422a84e90a8e033a072c7f9005634c4179862f1ef63434013800f036a001c00b8193037602e401186e7018a05fc27585430a8e114c067c3eb0bca1202062c1bb036a1fe4046909721de008c23b8ecd246e0bec663400f805634c43fc800f018a1ebc7788a6c818b1fe468692350329003e0158d310ff203140078d0d004e0c1a007c0cf018a00ac6988f7b0ff21ebc1178a6d0de60e5c272854b202a381400740cf818a00ac3fc8f6701ca005c06781db14ba32e417f82fd045e3814075cd5f2401033e69887f9079e1bac7d58a6f22021ebc31a80271f31031606780c501cb117422786ec818b00ac3fc80cf1ece34c47bd80c51ab644042dd82ff079e150c5368cb919da13a2067c02b1a623dec3fc84e709d6151c27a85e0818b00ac6988f7b0ff2005c062805321a2050467684eb09d2150c2dd40c58056005c3d78cb71c9100ae3fc80a900560bdc17c80eb1a1a03147bd9235004e0bcc0038bf9019e3c7408080e514ba16c414c81c2820305fc27585470bc1039606780a90ff200ac17c82f71a1a03147bd9235004e001c0758f1d240232e43768299088a378c22784ea819f1fe401582f7018a0bcc317861f1a1a48d47bd8bf9000e00b401382f905da02a449a8d5b297647ec8fb80cf25b22f4496e8cb90bc204ac3768e9109d5033e6ad8f8924a225041a0872b155a1d14563821d27a2374440e84ab07dd03163fc802b05ee343417c8e0d0c6e12bc264801308f2033c6ad94bb018a066c3a6808f14bd03163fc8e0d095a02a406784af1ab63e244a6802b09920bdc69794bb06d2032c0628941094a18dc68682f9014e0d0449a8abd0b0610ac23681851a7a159446d8899103e20848f18d5f0aee258450482270a6e3b62067c02b05f21fe470684af05ee343431b80eb015201ce78e81d280570d043fc80a9126a04044a0802b00e6383431b81bd1fde12b40d681b30a16391c09491f91e460054226844b0e562ab401194bb01ca2dd4631818500321f9c69e894b1e5e1d5c40e8377125222640dc810b028a051c21d82272062033c13b410b8ff2383425680051572055c35a83e70342042c2a3819083731fe470684ad0152157c5ae807b028e05120d9c10100e63fbc0d681bd0c6e1fe4538894d03660c64880837914d232e422b8aad0c3206de41093da836701cc7f78a71250e01cc7f78a7100564f040628b75020206b40de8637000a1fe40548299088a3a94136819b030a297c579849e835b06f45cc85a2830712ac49f4073843e39247bd802b02020d040548d5b129a3e240c1824d00a601cc30f8375041e1f4c59c85431042105a0c1cd5b129a52ec3fc8d0d0c6a10fc17a86f3155a1d14239882127b6150c43f4073815224d40808d5b129a0d54a5d8f7b00561fe4536824d00a60c1430f862f036a1b7437386e10306451c6af80730812166c0d4cbd1232106967bd819300e6152c650817c832714d428741839f1225041a0803f249600ec00b818308e211ec0c990c109be065e0fb85e48327117c27081f7242a17920c1c94d21ee2b1c0778dd1074212249e840ef97a2123ca21402b8ff208bc68680ef062a47ec7f7802b264903be08081190ff202a407787ad1ef60ad47f78fab063e131c5568f1d01ca060c2d18e4708964a1c0c2c5430c29060e65c920081df1fe41178d0d0152383425f8bfb264a451c07781831e3a06140da82eb1ea106163fc858f0dda43847d541838ff21b9c2c78fab089e113427541018ff212bc70680e7095e1fe4a5d92bb088216748778589220206d455683050f5e2b22073c21f1c9102a611a80e702021fec25781831a1a088c1e1859f0b2a02a48e54183820200f411a87fb01ce060c15c82bd0566064c13181848327)) (q (ReplayFast.packedGroup 6 0x3bdc017402b927a00d40324013927a00d44a680190036224c952400f809e006a003c00f003600d4003893c801f001c0aa800f193613ca007c00700320464294858b001e29c452e802b0ff2004c3d98a4b0e1e021406880a302be129405180a9009634f44a589350532246c16688250a0d004e52e852901961c1c538801901521ec401d86db05fa07f401f8031003e11fc23e801280631b6c36c8a6d000e028c3fc875704c200c201fc0070076297429480cb14e21b6c17e8341044a0344042870f0e0e00fc3a6804ba97613ca01fc0a31a7a155c4a087e70e56046400c818101524614279891b059a420c14b918700f2503a01dca5d0a52001c042800f14e200ac2798a6d0ff240a417a94bb087e1bca018c7b107c629649d78e5880571fe43d781588027144428c853f1661003e00380a30ff202a40028637037a003c5388a5d19063fbc06580af1e2a01ca007c00701461fe40de85a31019001e10f80310056001c7bd8c81095e320c0648001003e029c0d68941094a00ec007894d007e004c0298e470096357c81e40539972472a025c18f0fc21cac2158de30aca13b446d854711e64644410874305b6063201fc031000e00ac7bd81bd0ff2024494340318056001c7bd8c81095e320c064800101c206b408b826e8027320464180c9012d001e007802b0ff23834009803114da014c003923501721b8487a82ff007e012c22890c1062e3922025c04b0b62472a025ca6f0b7500fe3fc8e0d0062004c013805302fe003c05c90f5043e493a018c01300561fe4686863505f600fc378839700623d9c701403180261fe468682fb0c6a00fc378839708723834025822f006204d410f85ba8063004c3fc8d0d05f618d401f86f1072e08bc2a184e90062405201fc0130ff2343417882fb005600fc7b3845d14ba32e400b894d03aa018490091910ba6049406140618056004c3fc8d0d05f600fc7b3822f14ba32e4038403f8ff234341178013007e13ac27280c7074900fe1d783b3007e297465c801703aa018427387f91a1a08bc038c0eb202901863fc8d0d00260bc401585430a9631ec1c79200807f003c0098011015e43d410f872880271fe4706800f005602a401f8d0d045e004c36d86d905fa076c5cc8a7100c20ebc1d9801714d61ca40a180d315661d1c3b6876909ce05bc3e8840d0bc5018627584e501a60e92009c7f90056003c01f8d0d1c1a004c030808f09d213ac10f854300e1023e1d780cf002d01c62a3804b129a00ec3fc8d0d001e13742dd8439015a11f41f68743232101863fc802b001e00fc0098d0d045e4054018821f1abe4a1a025c0c514c500c66af8b0b0035004e3fc802b001e00fc31a8e0d007602a4009806101a6035402280cd05fa012c409803103761b9403883ab09c2023c050802322920ac445740a188fe11cc30a408f81422532038c7f90056003c01f8d0d007602b467b847d0a86023c01140618056003c01f87f900c20e5c3728f6709d5018601d80a90056003c01f86350ff201842a580310a86383437880c51a1a0bbc97185e50182204c06c807101fa4a1a038c94d0a8601c2060c4dd01a202b407a8abe80c31fe4706802b001e00fc31a86f1018a004401d84e718a64304068894d00c202862f280f500e343d48c84061807602a403887d3059a4a1a01dc00f00561fe405484ad1c1a00ec0308007007d0186256853519ee004400983ab07660e5406085150a220284022912d00c211fc2f4403f8ff203da01dc03b0ff212b4706800f005600fc00b819301ce03bc07bca6d178e014a077c7f9095a00fc00b81931a1a0ebc1178f97202a43040f640e78ff2009c686863508724d52067c7af14da0e5c959403f805612b429a803b007e0c5c1918e48807f06d43fc82ff05fa1ebc53692b314c60e742be403b8ff212b47068535001e00ac36a80d70db61b6475782f3097e014c17e803b002e297465c8ecb007e033c05684e907aa381401481ec819f14d425683ab072a00a4288856b046500fe29a84ad09ca30741ca8e052672145201dc0111ece0c82007c02b0ff202a46988f7b001e06d40dd803b0f5e29b401f8535019e035c00b8cf707560ecc1ca85110182392c0f640d788ba3872067c6e9149e10e467b8016807f00fc073408f8bca03d201fc00f00760bec1778a6d045e08943d7802b1a6203144a081bb036a3dec3fc80a9126a356c4a68f8918c600fc0c785e5019e146c2a3854b0062035c27090150026033407a8023087e1ba405683c707c2023c9288ce925ba15c40778993141a25e424a8ad881af02a401d87af0ff200ac6988f7b001e06d40628a6d05de08bc01f80cf0a9600c42f282fb0376035c27580f70dd210e421f8017212a008a07bc02b1a623dec06b84eb015200ec3d787f9001e06d40628a6d05de08bc01f80cf0a9600c42a3851b0bca356c4a6818f18c63e2417d8225128206ec49a86f50dbe11740568017078e034407a802307c2023c928943525ba15c40778993141a282c4ae81c712f103be2558ba7281e16e464440d78ff200ac6988f7b001e06d4062803b0f5e29b4177822f007e033c2a585470a3617946ad894d031e02a463182fb044a25040dd8935075e13746768397072a293c00b92dd01b2059c07e868d004612043bb838b052e052c25581ef0216235444f827b10424742067cd5b01ae) (ReplayFast.packedGroup 6 0x332428d868f0d8a20848d18a0914463794512896109fa27aa011c01f0032329a010c01d1271007e8e58119235d00761b480b309e5005e2a386bf025d004609b8094800700640aa4001802200644a6803500060004009801713fe25dc4fe86950039005e0088019129a208c0008b55002e1a3c4ed801d802200644a680350006004c00380a9126a007450089ff02f225da00ec011003225343da8823000e000442280030026464c0548935002e277c4ee89731842363200bc0111872000400980a90bfe02ea008c0030002004c00380a9126a0f7c00880172402463c08c845100fa05ac7b4894b28da07644b9883112f9005e0088017231e006a00bc0112402004471e81191296028c4a081810022000c009800703f202a449a84a90a4201f441881528023000400885350a76005c4a680352101005e05180070fea0c6c09c4011800600040098007002e1ffc01e81190fea17fc18d8f152052326c00d813918a60d8462e84ad035e073c008846901be04b200bc94d006a4f4c0008007129a0f7c0018013015224d48e588af078237443478baf0b5e207c0ec8a2e802312b400980a9045e29b4598851507aa0e5478540038006165c4a6801125ba2c2a008c0030b2e253400081b70b2e253429a890b00521cb45854003927a00d44a6801b010a3c5427940018002007c00e8023003a004400b8001014625040c08013000e07e405483df000612a401a894d02321fd418d90291936148405f83d323ee0d041a9802f0b8e531440e8cb31252249c18288c3044a0a9c3f58088803b000400d853b006a0e6489b40118022006c29d81608023008400e80010022008e00c93068023028c4a081810026001c0fc80a9126a0f7ca568023023224cc7f982270f9200445018a39130a12a45a34011830238c4254801102a5008e4a680351c790086000801e803b000400e801f80d2055200ecbbd002e000405482d10232055200bc53f0732027a008c011095238c2008c18110621482001c93d000312b429a8001000a18ac1d9810719ee004402386e31b2a1afc35c8003003a005c3fa815a803b13a400a80d703fd005e003805f0b75004629a8001095a0ecc2748cf70c5602a480a8119256216b43fd80112196346c8e685e8802300041d9862b095a14d467b84e9202a4ac43fd8119020e0014003801d06c2005c5638fc501da004200bc01d003e4ac43fd804919ee16b408c84e9000e02a474480e301e24364008c5bb0466035c0e0866104ba0bf2000c4ad002602a401194c50092000407c8075002201b400f80f107d2446a008c535095a3c1a000c4ad004653140248535002602a40008f0b1cf207140364001804618b40088131223e06c425694c50ff601240008535002602a4371816d0206008400e82fd07d2076c5f8865d0bd21ae40014011802212b401194c50026012429a80171fa60eec0f68f0a802312b401194c5002602a40248535002233dc73c81c500da01142cd81ec804714d425680232496139c01385b30b5625340c48b54804f12b4011924b0326005c75f84ad0046492c29a84e900aa29b408e8b550d1e1ae415b87f516720a5c00980a923ee2534003893520de2ebc2d7881f029a40b49c740238a6a12b40098ac70a2a11ec57983e8800314d425680130002009c016812706e500060b484ad298a1fec074800101da2b1a009c0310096008c37a802b00261a9c0548af306ee0ecc5aa862700de0d940ae8166805700ac01186f5000e2114821894c8057008c37a8013000e00ac422894d0fea17d4537402b80461bd402580310026189c57986a706ee19741dd83b3098a075c09e910114de01bc09d8c1c8047014c0118057005601743fa91ca80bb008c353801315e6189c0258031034612b4162810f0971015e025803100261fec25781a2805700c4009804b0152015c4a08019129a008c00986a715e6189c029804b006202a449a838516fe2d5414b8365028e1f148f1882112c227ac5048059182a00fa011c0530096004c00381f9015224d401580190d5a253492887c509e6478c410838515d6008c5aa8d3d044e289451089611412146c4a0862300b2039202bc3fb07f1008e009808d10f21fec25787e30d5a00c40548bd100461e0c20e846f00ad008e0098b7f011a12bc3fd86ad006202a4108821706f60e047e3802321de0fcc0d5402b80a600c4009800701520e8c02f802b095a14d40f692a5239640a424683e5297500ae029803100260e8c460804b000e07e4054894b104a00aa029c04b0026001c0fc80a9126a006c1e4805312820194313805d07923724014406580260f24228804b00ca2bcc06d920080cb014c4a0800700260f2400d804b03f202a449a80ab00bb017434780618f8a207ca4a8a39133e28bc255862305cd0176457801280a7004c1e48451000e1fec2578595286201ac3f181eb017a1c7c2ec8631072a0104389404b8096004c1e0811902c5012e08c894d00960b0c0b9404b82324a1a01fc18f07b22822018cb53112600c201dc535095a34da018c01300f602a401d894d0d6a1f3c2a181650a36061c018949a8077006400984510fea01ec05481870d6a056c3e7805d0a363da4018c01300f602a480c8934805712645044013927a00d44a687f50232006400d80a3000e02a4009802b11520c6ca5d81390c4e1a9c07f833b03a2))) (q (q (ReplayFast.packedGroup 6 0xac01689931322266c2f8813f0b9a39dc2a18951126a42c4293834904a60732016c01b004e250400283f10042000449b824b119a00b425585cd005e27fc6af8e7712ca149c0f7402f9282009c0168001126e006c12588cd000a00847fd802f027e41f2017c005000224dc00d824b119a2504013802d1ff6146c44b822907e200846af8e770fa624d414b82cb06923dac0e6402d800224dc00d824b112e00844fb8d5f1cee150c4ae89350fa60d2414e82cb1c6900ae0138941000a0084000893713f6265c5118a091ab6357c255894d12c2063c1258527119a2daa013c941000a0fc4010801f000224dc26080350952253400d8019004e289c4cb8a2321e61a5c0158d7f14121f1c1e682d9144a03746a78a210b1639c2015c005006a006c4a68019004e289c5118697000243cc4cb8021098206044a084a907e2007c49b85ff04fe25843e084471442337408d897d03d2289415482b90c4a4f1c82a87eb10b60f1c4788081007a21045324027806a2534012c0191689005601a88250b89002e0498f590271001649d800b000a1afc7a18015029e005e00c8026802b33740104005801600ac0f28021091600940168c61005e00242ab81810042007c36280170ffe0d9c570801b081634f401e8031002a0cb41979127008e0d04795800517d2048c02488390fe2464c1ef90828093000449b8229235a43ca023c02105720a3c0bb8bd8802b1ffc00d8021057200546a788150af63174088835900fd00560319127002a0ef201ec7ff0036008415c87af0f621eac0a88d4704ea1aa42fc881101a215ea018d1870012155c4a0802105720a34148834100aa00c401e8eef1c0201164128a08807b002400f88cd0c8e2c6c49480831d56252a018c0091282060400f8001126e27dc2ed899104520392017c02103ca4bec12b402d80420ae4888402b80160094015802d129a002c027402d8d6624d40058021000224dc00c80511e960d9c4498cab0f9e155c69e8505104a2a044b0825312f900ae49a8025004200242ab802b002e0d9c02d91871a7a00b401785ed2326062c6a7858b104a2a0a017c0091a7a155c0008937126a0d241158c630302007c4709083119a17ac6b8402d8012155c0c0801f000224dc4fb895b0bb60afa012c025005700647a68027929a00d46644025804200946e48009128247dc49a853d0302005c1b390b1171a016c90b801f0952252c412899712fa28840f88a22804b14f45708020802f253401a93d28017002c49d8017004a13fc0104025804237242a38025129a07244108026804b00845e88dc90a8e000449b87ff00a2165c1248ae1003605ac4a08027126a47dc2e38947006e20940268984802f0e8c2a3802117a24f445c680012762008449b8d5b1abe2b848588098801700840008937004a002c4f5801b1cee357c1e08543126a1f4c4ac9063131e0d2414b824b112e3b62005c3a30a8e008427787d305960b340058017004f00845e885470fa60ae400082c320c624d416682cb052e24dc013801b00b6374499885af103e0c3c0998a2e804f000449b83490042289c511897d27b604246ad8a24804b0084012893b0a8e2b82012c0211abe24d40108001126e24ec2a3802500a21f4c14b8349128224d40008937045611d4497402597a2008e2f791ca803f00040f3401d9ace01ec089401389561fbc3118fb9004a0afa008c22d19c6067c7da40078a6a12b42738f97010e047a000c001003a2d6a000c021004e00744a680350022008c0548935003e089c0008013000e28245118a2513f625f43128bd11abe27ac1d68960804f008c8e5801d8042004401180a9126a007c11380130002461400381f9003200f478a902907be25042c58d3d0682252c40e8929124e230c44c88f311b209f42558b870ac200940fd908303d2357c05291d28023007449c80230022021449e8f1502090046011801d0022508449c40118022151c2a58023003a00040098007003200f44a0802705963c542308c9a804f275410c89df13ba27844ab89d109563fa2008c023015224d400f8227048200740098001230a001c0fc8027129a006401e89412162275410c89df13ba27644f084ab0c4a1f4c16789570a4a01647f480e513a200440794027869e008e00d8b0b006a008c49e82cb1c99008e011801f0482001c013854300561fec0ba8e528057004c00d801f004e22bc34780a90002461400381f9126a25040158a0d095600b48c9884505ce28aa016c0130056006c01388af0ffe1ae45d7402b9282006c00f8027115e1a3c0008007015224d401584ab12f250e40ec8a0b0d725252015c0130036007c01388af0d1e1ee40548935044e09040009185000e07e40159193109e2a4c0168bd1152e36340a4402d908a01844a0402b8036007c01388af00461ffc05489350482000435c8af30b9d009e011801b006a004c00f80a9126a089c0009185000e07e4051855713fe172c7a681a68047006c01a8b0b1abe24f200fc01f0036004c0548001230a001c49a881f004604fc013899d1336267c3128f4d25ba02744b687a30bad009e00d8035078224f2011c01f0036207c01a801d002602a40009185000e24d44f089d513be27744c689d31e9a1894208840113a225cc4ab85750f4616f200fc4f30002007c00c894d031e00d40098007015224d40118b8d15f2) (ReplayFast.packedGroup 6 0x2884000893511260032000c015128212ac0028527001e000449b8013180a232a006c015000e000c000800b003a004400687fd040900560038003001200841e080268017008400380030782002c511800929910046010800707fa000a007c0030042001c1618b390042001c00183c1031d002e00580091296008400380030782357c41289608017002c00780070042000c00483c10956009c4a0400b8016003e0048021000e000c1e082c316720114508400b80ee000449b800b069224d4006800925b10036010800700060f040338af88017001429386650042001c00183c1001600bc0048021000e000c1e08005239600dc02880391281002e3e380090042001c00183c1000a007c2e490bd0c8e472c01b892923d10026010800700060f0400c8c430016002404d400b800600141f88019129a008400383ff07820032004c009001e0534005800507e2001c0108c43206e000c1ff800100320f041fe8269016e24dc1a482c316fe318400f82a30b7a1254366400f800600644a68021000e0b0c5bf83c11911002e0018021000e310c00c83c10136000c00283f100322534010800707fe0f04005800d90422582005c7a30f3e000c00280090042001c1fe83c1003225341d6814a8013002400c894d0042001c1618b7f188640dc0018935033a1052004c021000e000c1fe89410306008400382c316fe251c0108003000e0ff449f8021000e2e3428d8af90d1e000c1e083fd031e0b0c5bf800507e20ffc6219037001224d40088171028e0ba44a24009800a0f340108003000e0ff41618b7f18c22e3428d83c1003225340c783f107fe310c81b801f000224dc134822b016e2e9c41086211441000e0018009001e0084003894b02aa014457c8b8d0bfe155c347851b002e002c35a800d28a61884a2a400d801e005c00a800c80170084003815506562e3402880150012003c1618121001602d200bc94b001e308a00ac00902aa008400382c3008500260078021000e0b0c49e8035129a006457c832b0976002466e808b0a0619543d58ae28013003c49e8009001b00545104009800e003c010893d006a253457c8051128212a400283f10d1e09fca2986210c460034412802100a200640078007146a002451c400d80420144007800714462894004c8930241001e006801b001200d40039136801b20dc003c017000e00141f8802101b6002400c894d006a008400386ad2022256c002800d12ee26441548001126e092c43b818113fa02c4350817b111e051c546880b0b4a2802006c00507e2008400386ad2022003466e8198802f005c004c0070042000449b80251abe00a4028894d104200241e486ad16fe122c8f18a0912c20a5c49a824b112e0a4a004c021005201444a68d5f001200141f89191115e150c4849430805325040148021000e1ab42458935003225341e48d5f004a0014000893723c620841258961119a00fa014c02906da006a014c9410056252c4128028805700846ad91ca805300840038893004a002400f8001132e43cc5048a2112fa289425587c317dd00960108535004a25345708935000e1f140008937069200141f880090fa60a5c8318aeb0b2e23046ad83df00a22504014801f005600dc41285c7103a28bc49386231b36267a015c997144e0d746d18b4c804b002400283f1000e14d457580292321002601080070d4e2d542458c63000a0fc4003802101b61a9c1c28b5505c2146c7fa8297091624d4000906319ba189c1b28147001200940168d3d005500b600283f1000e00843538b551fea0a5c2458935000233743138365028e413449b402b8042007c0008937112e22641258929129a00646ad83df176100964c983f50be225443e585931195002601080070d4e122c66e800507e22d543138365028e24d47fa829701b6000449b805118c6253482688970496478a003c005004200940288009129a00ac96e8d5f000e00b41c48dfd126a20844cb8a23141200cc4be402d805a00c43e7402d80420094028802b000e00246af92dd129a00140188ae1005a24d42ca8c8923c6208404d8a0900670a0c4b0403180420094004805111062532016c025001200846af84af00a200141f8800109ce13940208e331eca3efc7639014800f00240108d5f000a0fc429a84cd16722d54570803303ea001a015c02d00560094004800507e200840e58d5f0a86337a016c0250056002400283f103960834457402b804a0084013c05123950096013802516b6009e013802b005a27ec29a802100762b84018403b9abe0082018c001126e24d41a48a230f8214d48798997000a0fc401089611e16047c14e8e7909c6015401d82790a8a225c44d824b152625346ad94bc805b009c010803113fe39dc8fb802c806314ec01087c1005a00f409f8030807b207c00d4031804e000449b801b132208a40c087c10042250400f8a0307323d242ed80b111121cc446b402d803614ec010800507e2000449b8b391abe2d5473b8007052e3c2c49a90630b4e07d41d98e7906924adc02a8279103e225c125899e8057009c4a08005004200ac018802d132626444cd899d0be204fc2e688af0c4a1a3c0864031928200ac0138005004227ec5118a09144a357c25583cd12c2149c156802f944600141f8802106d20ccc34b857712f900ae0138941000a0fc40108001126e)) (q (ReplayFast.packedGroup 1 0x1c001800b003a002401083c1058612ec28187ab047a2b8a000c007001600841618ff50042001c00183c1144a0044504800b003a25840048a2707be) (ReplayFast.packedGroup 0 0x21000600040038009078200aa000c00b000e2d4c00080090046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835506 : (runProg 6 (evenMask 217) (s1835506,get4 s1835506 0) p1835506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2741 := (m.upC 52 1 [54, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h2 h60 h63 h64 h122 h123
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u6 := Z247
  have u70 := Z248
  have u14 := (R u6 (R u2 Z258 2) 6)
  have u22 := (R u6 (R u2 Z259 2) 6)
  have u38 := (R u6 (R u2 Z260 2) 6)
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u2 Z3895 2)
  have u67 := (R u2 Z3896 2)
  have u8 := (R u2 Z3899 2)
  have u72 := (R u2 Z3900 2)
  have u124 := (R (R u2 Z3933 2) u60 60)
  have u4 := (R u6 (R u2 (R u1 Z36 1) 2) 6)
  have u10 := (R u6 (R u2 (R u1 Z40 1) 2) 6)
  have u18 := (R u6 (R u2 (R u1 Z41 1) 2) 6)
  have u34 := (R u6 (R u2 (R u1 Z42 1) 2) 6)
  have good : Claims4 f s1835506 := ⟨⟨⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3172 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,Z4118,Z1163,Z1163⟩,Z1827,Z2462⟩,⟨⟨(R (R Z551 u4 4) u10 10),Z3519,(R (R Z551 u4 4) u10 10),(R (R Z551 u4 4) u10 10)⟩,Z1350,Z2005,Z2632⟩,⟨⟨Z771,Z3806,Z771,Z771⟩,Z1477,Z2200,Z2781⟩,⟨⟨Z978,Z4042,Z978,Z978⟩,Z1624,Z2324,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u64 (R u63 Z3267 63) 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1214 u72 72),Z4140,(R Z1214 u72 72),(R Z1214 u72 72)⟩,Z1847,(R u57 Z2490 57)⟩,⟨⟨Z577,Z3589,Z577,Z577⟩,Z1381,(R Z2061 u72 72),Z2663⟩,⟨⟨(R u65 Z832 65),Z3876,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,Z2227,Z2801⟩,⟨⟨Z1002,Z4061,Z1002,Z1002⟩,(R u65 Z1682 65),Z2362,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z457,Z3335,Z457,Z457⟩,Z1269,Z1892,(R (R Z2564 u18 18) u34 34)⟩,⟨⟨(R Z627 u69 69),Z3708,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,Z2117,(R u124 Z2688 124)⟩,⟨⟨(R Z895 u66 66),(R u2 Z3921 2),(R Z895 u66 66),(R Z895 u66 66)⟩,Z1534,Z2260,(R u63 Z2824 63)⟩,⟨⟨(R Z1053 u69 69),Z4080,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1743 u66 66),Z2382,(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨⟨Z507,Z3437,Z507,Z507⟩,(R Z1318 u122 122),Z1958,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1445,Z2158,Z2739⟩,⟨⟨Z937,Z4024,Z937,Z937⟩,(R Z1583 u127 127),Z2297,Z2866⟩,⟨⟨(R u7 Z1116 7),Z4098,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1784,Z2419,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3194,Z187,Z187⟩,⟨Z1191,Z4124,Z1191,Z1191⟩,Z1831,Z2470⟩,⟨⟨Z557,Z3563,Z557,Z557⟩,Z1356,Z2028,(R Z2644 u123 123)⟩,⟨⟨Z778,Z3835,Z778,Z778⟩,Z1481,Z2207,Z2785⟩,⟨⟨Z984,Z4048,Z984,Z984⟩,Z1634,Z2328,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R u64 (R u63 Z3274 63) 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1223 57),Z4145,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1851,(R u121 Z2519 121)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u14 14),Z3598,(R (R (R Z601 u5 5) u9 9) u14 14),(R (R (R Z601 u5 5) u9 9) u14 14)⟩,Z1389,(R u57 Z2070 57),Z2676⟩,⟨⟨Z840,Z3883,Z840,Z840⟩,Z1519,Z2234,Z2805⟩,⟨⟨(R (R (R Z1027 u5 5) u17 17) u22 22),Z4066,(R (R (R Z1027 u5 5) u17 17) u22 22),(R (R (R Z1027 u5 5) u17 17) u22 22)⟩,Z1720,Z2367,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z466,Z3382,Z466,Z466⟩,(R (R Z1293 u10 10) u18 18),(R Z1903 u69 69),Z2568⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1417 124),(R Z2140 u10 10),(R u124 Z2693 124)⟩,⟨⟨Z903,(R u2 Z3929 2),Z903,Z903⟩,(R u63 Z1547 63),Z2264,Z2838⟩,⟨⟨(R u70 Z1086 70),Z4084,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1751,(R u63 Z2388 63),(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z516,Z3446,Z516,Z516⟩,Z1322,(R u7 Z1976 7),Z2601⟩,⟨⟨(R u71 Z723 71),Z3780,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1455,(R Z2167 u122 122),Z2747⟩,⟨⟨(R Z947 u67 67),Z4028,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1587,Z2305,Z2886⟩,⟨⟨(R u7 Z1129 7),Z4104,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1795 u67 67),(R Z2432 u127 127),(R u63 (R u57 Z3118 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z3207 u122 122) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1198,Z4128,Z1198,Z1198⟩,Z1836,Z2479⟩,⟨⟨Z565,Z3569,Z565,Z565⟩,(R Z1372 u123 123),Z2042,Z2648⟩,⟨⟨(R Z787 u72 72),Z3841,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1494,(R Z2217 u123 123),Z2790⟩,⟨⟨Z991,Z4052,Z991,Z991⟩,(R Z1638 u128 128),Z2335,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u64 Z3284 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u121 Z1251 121),Z4151,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R (R (R Z1875 u5 5) u33 33) u38 38),(R u121 Z2528 121)⟩,⟨⟨Z610,Z3651,Z610,Z610⟩,Z1404,(R u121 Z2098 121),Z2680⟩,⟨⟨Z878,(R u2 Z3905 2),Z878,Z878⟩,Z1525,Z2250,Z2809⟩,⟨⟨Z1035,Z4070,Z1035,Z1035⟩,Z1725,Z2372,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3390,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1298,(R u70 Z1941 70),Z2577⟩,⟨⟨(R u70 Z674 70),Z3721,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1422,Z2144,Z2721⟩,⟨⟨(R (R Z924 u3 3) u17 17),Z4016,(R (R Z924 u3 3) u17 17),(R (R Z924 u3 3) u17 17)⟩,Z1561,(R u124 Z2268 124),(R Z2853 u127 127)⟩,⟨⟨(R u70 Z1095 70),Z4090,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1768 u3 3) u33 33),(R u63 Z2398 63),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R Z524 u67 67),Z3501,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1336,(R u71 Z1993 71),Z2618⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,Z2181,Z2751⟩,⟨⟨Z951,Z4034,Z951,Z951⟩,(R u64 Z1607 64),Z2311,Z2892⟩,⟨⟨(R u71 Z1146 71),Z4108,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,(R u64 Z2438 64),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),(R u64 (R u63 Z3220 63) 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1207,Z4134,Z1207,Z1207⟩,Z1841,(R Z2485 u128 128)⟩,⟨⟨Z569,Z3575,Z569,Z569⟩,Z1376,Z2051,Z2654⟩,⟨⟨(R u65 Z824 65),Z3868,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,(R Z2222 u123 123),Z2794⟩,⟨⟨Z998,Z4056,Z998,Z998⟩,(R u65 Z1675 65),Z2358,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z450,Z3324,Z450,Z450⟩,⟨(R u121 Z1258 121),Z4158,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1884,Z2537⟩,⟨⟨Z618,Z3658,Z618,Z618⟩,(R u124 Z1408 124),(R u121 Z2106 121),(R u124 Z2684 124)⟩,⟨⟨Z886,(R u2 Z3913 2),Z886,Z886⟩,Z1530,Z2254,Z2819⟩,⟨⟨Z1043,Z4075,Z1043,Z1043⟩,Z1733,Z2378,(R u57 Z2953 57)⟩⟩,⟨⟨⟨Z484,Z3427,Z484,Z484⟩,Z1307,(R u70 Z1949 70),Z2586⟩,⟨⟨Z682,Z3735,Z682,Z682⟩,Z1434,Z2150,Z2729⟩,⟨⟨Z929,Z4020,Z929,Z929⟩,Z1566,Z2278,(R Z2858 u127 127)⟩,⟨⟨(R u70 Z1102 70),Z4094,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1777,Z2410,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨Z533,Z3512,Z533,Z533⟩,Z1345,(R u71 Z2000 71),Z2624⟩,⟨⟨Z758,Z3792,Z758,Z758⟩,Z1468,Z2193,Z2755⟩,⟨⟨(R (R Z974 u4 4) u18 18),Z4038,(R (R Z974 u4 4) u18 18),(R (R Z974 u4 4) u18 18)⟩,Z1616,Z2317,Z2904⟩,⟨⟨(R u71 Z1153 71),Z4114,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R Z1823 u4 4) u34 34),Z2450,(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3183,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1168,Z4119,Z1168,Z1168⟩,Z1828,Z2465⟩,⟨⟨(R Z552 u4 4),Z3522,(R Z552 u4 4),(R Z552 u4 4)⟩,Z1351,Z2011,Z2639⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,Z1478,Z2201,Z2782⟩,⟨⟨Z979,Z4043,Z979,Z979⟩,Z1625,Z2325,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u64 (R u63 Z3268 63) 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1215 u72 72),Z4141,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1848,(R u57 Z2493 57)⟩,⟨⟨Z578,Z3591,Z578,Z578⟩,Z1383,(R Z2063 u72 72),Z2666⟩,⟨⟨(R u65 Z834 65),Z3880,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,Z2228,Z2802⟩,⟨⟨Z1003,Z4063,Z1003,Z1003⟩,(R u65 Z1684 65),Z2363,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z459,Z3337,Z459,Z459⟩,(R (R Z1290 u10 10) u18 18),Z1895,(R (R Z2565 u18 18) u34 34)⟩,⟨⟨(R Z628 u69 69),Z3710,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u124 Z1414 124),Z2118,Z2689⟩,⟨⟨(R Z896 u66 66),(R u2 Z3923 2),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1535,(R u124 Z2261 124),Z2833⟩,⟨⟨(R Z1054 u69 69),Z4081,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1744 u66 66),Z2383,(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨⟨Z510,Z3439,Z510,Z510⟩,(R Z1319 u122 122),(R u7 Z1962 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3775,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1448,Z2161,Z2741⟩,⟨⟨Z939,Z4025,Z939,Z939⟩,(R Z1584 u127 127),Z2299,(R u64 Z2868 64)⟩,⟨⟨(R u7 Z1120 7),Z4100,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1786,Z2421,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3204,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1193,Z4125,Z1193,Z1193⟩,Z1833,Z2472⟩,⟨⟨Z559,Z3564,Z559,Z559⟩,Z1360,(R (R Z2035 u8 8) u38 38),(R Z2645 u123 123)⟩,⟨⟨Z781,Z3837,Z781,Z781⟩,Z1482,Z2209,Z2786⟩,⟨⟨Z987,Z4049,Z987,Z987⟩,(R Z1635 u128 128),Z2329,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u64 Z3278 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u57 Z1229 57),Z4147,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1852,(R u121 Z2522 121)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u14 14),Z3615,(R (R (R Z602 u5 5) u9 9) u14 14),(R (R (R Z602 u5 5) u9 9) u14 14)⟩,Z1392,(R u57 Z2076 57),Z2677⟩,⟨⟨Z873,Z3884,Z873,Z873⟩,Z1520,Z2236,Z2806⟩,⟨⟨Z1031,Z4067,Z1031,Z1031⟩,Z1721,Z2368,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3384,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1294 u10 10) u18 18),(R u70 Z1935 70),Z2570⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u124 Z1419 124),(R (R Z2141 u10 10) u34 34),Z2696⟩,⟨⟨Z905,(R u2 Z3931 2),Z905,Z905⟩,(R u63 Z1549 63),(R u124 Z2265 124),Z2839⟩,⟨⟨(R u70 Z1089 70),Z4085,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1752,Z2393,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z519,Z3469,Z519,Z519⟩,Z1328,(R u7 Z1978 7),Z2603⟩,⟨⟨(R u71 Z726 71),Z3782,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,(R Z2168 u122 122),Z2748⟩,⟨⟨(R Z948 u67 67),Z4030,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1595,Z2306,Z2888⟩,⟨⟨(R u71 Z1139 71),Z4105,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1796 u67 67),(R Z2433 u127 127),(R u57 Z3122 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R Z3209 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1200,Z4130,Z1200,Z1200⟩,Z1837,(R Z2482 u128 128)⟩,⟨⟨Z566,Z3570,Z566,Z566⟩,(R Z1373 u123 123),Z2043,Z2650⟩,⟨⟨(R Z789 u72 72),Z3854,(R Z789 u72 72),(R Z789 u72 72)⟩,(R (R Z1505 u14 14) u22 22),(R Z2219 u123 123),Z2791⟩,⟨⟨Z992,Z4053,Z992,Z992⟩,(R Z1639 u128 128),Z2341,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3318,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 Z1252 121),Z4153,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1879,(R u121 Z2529 121)⟩,⟨⟨Z612,Z3652,Z612,Z612⟩,(R u124 Z1405 124),(R u121 Z2100 121),(R u124 Z2681 124)⟩,⟨⟨Z880,(R u2 Z3907 2),Z880,Z880⟩,Z1526,Z2251,(R u63 Z2811 63)⟩,⟨⟨Z1037,Z4071,Z1037,Z1037⟩,Z1727,Z2374,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3422,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1300,(R u70 Z1944 70),Z2579⟩,⟨⟨(R u70 Z676 70),Z3722,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2145,Z2722⟩,⟨⟨Z925,Z4017,Z925,Z925⟩,Z1562,(R u124 Z2269 124),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z1097 70),Z4091,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1772 u3 3) u33 33),(R u63 Z2401 63),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R Z525 u67 67),Z3503,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1339,(R u71 Z1994 71),Z2619⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,Z2183,Z2752⟩,⟨⟨Z958,Z4035,Z958,Z958⟩,Z1608,Z2313,Z2897⟩,⟨⟨(R u71 Z1148 71),Z4109,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1820 u34 34),(R u64 Z2443 64),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u64 (R u63 Z3221 63) 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1210 u72 72),Z4135,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1842,(R Z2486 u128 128)⟩,⟨⟨Z570,Z3577,Z570,Z570⟩,Z1377,Z2054,Z2657⟩,⟨⟨(R u65 Z826 65),Z3873,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1511,Z2223,Z2796⟩,⟨⟨Z999,Z4057,Z999,Z999⟩,(R u65 Z1676 65),Z2359,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z451,Z3328,Z451,Z451⟩,⟨(R u121 Z1260 121),Z4160,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1886,Z2541⟩,⟨⟨Z619,Z3663,Z619,Z619⟩,(R u124 Z1410 124),(R u121 Z2107 121),Z2685⟩,⟨⟨Z889,(R u2 Z3915 2),Z889,Z889⟩,Z1531,(R u124 Z2255 124),(R u63 Z2820 63)⟩,⟨⟨Z1045,Z4077,Z1045,Z1045⟩,Z1736,Z2379,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u9 9),Z3432,(R (R Z500 u3 3) u9 9),(R (R Z500 u3 3) u9 9)⟩,Z1309,(R u70 Z1950 70),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z691 7),Z3737,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1436,Z2152,Z2730⟩,⟨⟨Z931,Z4021,Z931,Z931⟩,Z1571,Z2287,Z2859⟩,⟨⟨(R u70 Z1103 70),Z4095,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1778,Z2412,Z3105⟩⟩,⟨⟨⟨Z534,Z3514,Z534,Z534⟩,Z1346,(R u71 Z2002 71),Z2626⟩,⟨⟨(R (R Z763 u8 8) u14 14),Z3801,(R (R Z763 u8 8) u14 14),(R (R Z763 u8 8) u14 14)⟩,Z1471,Z2194,Z2758⟩,⟨⟨(R (R Z975 u4 4) u18 18),Z4039,(R (R Z975 u4 4) u18 18),(R (R Z975 u4 4) u18 18)⟩,Z1618,Z2318,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z1155 71),Z4115,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1824 u4 4),(R u64 Z2451 64),(R u121 Z3150 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3192,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1181,Z4121,Z1181,Z1181⟩,Z1829,Z2466⟩,⟨⟨(R (R Z553 u4 4) u10 10),Z3545,(R (R Z553 u4 4) u10 10),(R (R Z553 u4 4) u10 10)⟩,Z1353,Z2016,(R Z2641 u123 123)⟩,⟨⟨Z775,Z3830,Z775,Z775⟩,Z1479,Z2203,Z2783⟩,⟨⟨Z981,Z4044,Z981,Z981⟩,Z1627,Z2326,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u64 (R u63 Z3272 63) 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1216,Z4142,Z1216,Z1216⟩,Z1849,(R u57 Z2499 57)⟩,⟨⟨Z579,Z3593,Z579,Z579⟩,Z1386,Z2064,Z2674⟩,⟨⟨(R u65 Z835 65),Z3881,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,Z2230,Z2803⟩,⟨⟨Z1004,Z4064,Z1004,Z1004⟩,(R u65 Z1685 65),Z2365,(R u57 Z2929 57)⟩⟩,⟨⟨⟨Z460,Z3339,Z460,Z460⟩,(R Z1291 u18 18),(R Z1900 u69 69),(R (R Z2566 u18 18) u34 34)⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R Z2138 u34 34),(R u124 Z2690 124)⟩,⟨⟨(R Z897 u66 66),(R u2 Z3925 2),(R Z897 u66 66),(R Z897 u66 66)⟩,(R u63 Z1538 63),Z2262,Z2835⟩,⟨⟨(R Z1056 u69 69),Z4082,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1745 u66 66),Z2384,(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨⟨Z512,Z3441,Z512,Z512⟩,(R Z1320 u122 122),(R u7 Z1965 7),Z2594⟩,⟨⟨(R u71 Z720 71),Z3776,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1450,(R Z2164 u122 122),Z2742⟩,⟨⟨Z942,Z4026,Z942,Z942⟩,(R Z1585 u127 127),Z2302,(R u64 Z2874 64)⟩,⟨⟨(R u7 Z1122 7),Z4102,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1789,(R Z2429 u127 127),(R u63 (R u57 Z3116 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z3205 u122 122) u128 128),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1194,Z4126,Z1194,Z1194⟩,Z1834,Z2474⟩,⟨⟨Z560,Z3566,Z560,Z560⟩,(R Z1370 u123 123),Z2039,(R Z2646 u123 123)⟩,⟨⟨Z784,Z3839,Z784,Z784⟩,Z1485,Z2211,Z2787⟩,⟨⟨Z988,Z4050,Z988,Z988⟩,(R Z1636 u128 128),Z2330,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u64 Z3279 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u121 Z1246 121),Z4148,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1866,(R u121 Z2523 121)⟩,⟨⟨Z607,Z3620,Z607,Z607⟩,Z1402,(R u121 Z2093 121),(R u124 Z2678 124)⟩,⟨⟨Z875,Z3885,Z875,Z875⟩,Z1522,Z2238,Z2807⟩,⟨⟨Z1032,Z4068,Z1032,Z1032⟩,Z1722,Z2369,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3385,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1295 u10 10) u18 18),(R u70 Z1938 70),Z2571⟩,⟨⟨(R u70 Z670 70),Z3718,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u124 Z1420 124),(R (R Z2142 u10 10) u34 34),Z2700⟩,⟨⟨Z907,(R u2 Z3935 2),Z907,Z907⟩,(R u63 Z1550 63),(R u124 Z2266 124),Z2844⟩,⟨⟨(R u70 Z1091 70),Z4086,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1754,(R u63 Z2394 63),(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R Z521 u67 67),Z3472,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1330,(R u71 Z1988 71),Z2615⟩,⟨⟨(R u71 Z727 71),Z3783,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R Z2169 u122 122),Z2749⟩,⟨⟨(R Z949 u67 67),Z4032,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1601,Z2307,Z2889⟩,⟨⟨(R u71 Z1142 71),Z4106,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1797 u67 67),(R Z2434 u127 127),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z3210 u122 122) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1202,Z4132,Z1202,Z1202⟩,Z1839,Z2483⟩,⟨⟨Z567,Z3572,Z567,Z567⟩,(R Z1374 u123 123),Z2045,Z2651⟩,⟨⟨(R Z791 u72 72),Z3861,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1508,(R Z2220 u123 123),Z2792⟩,⟨⟨Z994,Z4054,Z994,Z994⟩,(R u65 Z1670 65),Z2356,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3320,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 Z1255 121),Z4154,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1880,(R u121 Z2531 121)⟩,⟨⟨Z613,Z3653,Z613,Z613⟩,Z1406,(R u121 Z2102 121),(R u124 Z2682 124)⟩,⟨⟨Z882,(R u2 Z3909 2),Z882,Z882⟩,Z1528,(R u124 Z2252 124),(R u63 Z2817 63)⟩,⟨⟨Z1039,Z4072,Z1039,Z1039⟩,Z1730,Z2376,(R u57 Z2951 57)⟩⟩,⟨⟨⟨Z474,Z3424,Z474,Z474⟩,Z1301,(R u70 Z1946 70),Z2580⟩,⟨⟨(R u70 Z677 70),Z3724,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1430,Z2147,Z2727⟩,⟨⟨Z926,Z4018,Z926,Z926⟩,Z1563,Z2271,(R Z2856 u127 127)⟩,⟨⟨(R u70 Z1099 70),Z4092,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1774,Z2404,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R Z526 u67 67),Z3508,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1342,(R u71 Z1997 71),Z2620⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,Z1465,Z2185,Z2753⟩,⟨⟨(R (R Z972 u4 4) u18 18),Z4036,(R (R Z972 u4 4) u18 18),(R (R Z972 u4 4) u18 18)⟩,Z1614,Z2315,Z2898⟩,⟨⟨(R u71 Z1150 71),Z4111,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1821 u4 4) u34 34),(R u64 Z2445 64),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),(R u63 Z3237 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1212 u72 72),Z4136,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1843,(R Z2487 u128 128)⟩,⟨⟨Z574,Z3578,Z574,Z574⟩,Z1378,(R Z2059 u72 72),Z2659⟩,⟨⟨(R u65 Z828 65),Z3874,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,Z2224,Z2797⟩,⟨⟨Z1000,Z4058,Z1000,Z1000⟩,(R u65 Z1679 65),Z2360,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z453,Z3331,Z453,Z453⟩,⟨(R u121 Z1261 121),Z4163,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1889,(R Z2562 u34 34)⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,(R u124 Z1411 124),(R u121 Z2109 121),Z2686⟩,⟨⟨(R Z892 u66 66),(R u2 Z3917 2),(R Z892 u66 66),(R Z892 u66 66)⟩,Z1532,(R u124 Z2257 124),(R u63 Z2821 63)⟩,⟨⟨Z1048,Z4078,Z1048,Z1048⟩,(R Z1741 u66 66),Z2380,(R u57 Z2955 57)⟩⟩,⟨⟨⟨Z503,Z3433,Z503,Z503⟩,Z1312,(R u70 Z1951 70),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3757,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1442,Z2154,Z2733⟩,⟨⟨Z933,Z4022,Z933,Z933⟩,Z1572,Z2289,(R u64 Z2861 64)⟩,⟨⟨Z1105,Z4096,Z1105,Z1105⟩,Z1780,Z2413,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨Z537,Z3515,Z537,Z537⟩,Z1347,(R u71 Z2003 71),Z2627⟩,⟨⟨Z768,Z3803,Z768,Z768⟩,Z1475,Z2195,Z2764⟩,⟨⟨(R Z976 u4 4),Z4040,(R Z976 u4 4),(R Z976 u4 4)⟩,Z1619,Z2320,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z1156 71),Z4116,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R Z1825 u4 4) u34 34),(R u64 Z2455 64),(R Z3155 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3193,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z1187 u8 8) u22 22),Z4123,(R (R Z1187 u8 8) u22 22),(R (R Z1187 u8 8) u22 22)⟩,Z1830,Z2468⟩,⟨⟨Z556,Z3548,Z556,Z556⟩,Z1354,Z2017,(R Z2642 u123 123)⟩,⟨⟨Z777,Z3833,Z777,Z777⟩,Z1480,Z2205,Z2784⟩,⟨⟨Z982,Z4046,Z982,Z982⟩,Z1630,Z2327,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u64 (R u63 Z3273 63) 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1220 57),Z4143,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1850,(R u121 Z2516 121)⟩,⟨⟨Z580,Z3596,Z580,Z580⟩,Z1387,(R u57 Z2067 57),(R u124 Z2675 124)⟩,⟨⟨(R u65 Z837 65),Z3882,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1518,Z2232,Z2804⟩,⟨⟨(R (R (R Z1025 u5 5) u17 17) u22 22),Z4065,(R (R (R Z1025 u5 5) u17 17) u22 22),(R (R (R Z1025 u5 5) u17 17) u22 22)⟩,Z1687,Z2366,(R u121 Z2939 121)⟩⟩,⟨⟨⟨Z463,Z3341,Z463,Z463⟩,(R Z1292 u10 10),(R Z1901 u69 69),(R (R Z2567 u18 18) u34 34)⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1416 124),(R (R Z2139 u10 10) u34 34),(R u124 Z2691 124)⟩,⟨⟨Z898,(R u2 Z3927 2),Z898,Z898⟩,(R u63 Z1541 63),(R u124 Z2263 124),Z2836⟩,⟨⟨Z1084,Z4083,Z1084,Z1084⟩,Z1746,(R u63 Z2385 63),(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z513,Z3443,Z513,Z513⟩,(R Z1321 u122 122),(R u7 Z1971 7),Z2598⟩,⟨⟨(R u71 Z721 71),Z3778,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1451,(R Z2166 u122 122),Z2745⟩,⟨⟨(R Z945 u67 67),Z4027,(R Z945 u67 67),(R Z945 u67 67)⟩,(R Z1586 u127 127),Z2304,Z2875⟩,⟨⟨(R u7 Z1127 7),Z4103,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1794 u67 67),(R Z2431 u127 127),(R u63 (R u57 Z3117 57) 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z3206 u122 122) u128 128),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1196,Z4127,Z1196,Z1196⟩,Z1835,Z2476⟩,⟨⟨Z563,Z3568,Z563,Z563⟩,(R Z1371 u123 123),Z2040,Z2647⟩,⟨⟨(R Z786 u72 72),Z3840,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1488,Z2214,Z2788⟩,⟨⟨Z990,Z4051,Z990,Z990⟩,(R Z1637 u128 128),Z2332,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u64 Z3280 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u121 Z1249 121),Z4149,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R (R (R Z1874 u5 5) u33 33) u38 38),(R u121 Z2525 121)⟩,⟨⟨Z609,Z3645,Z609,Z609⟩,Z1403,(R u121 Z2096 121),Z2679⟩,⟨⟨Z876,(R u2 Z3903 2),Z876,Z876⟩,Z1523,Z2241,(R u63 Z2808 63)⟩,⟨⟨Z1034,Z4069,Z1034,Z1034⟩,Z1724,Z2371,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3386,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1297,(R u70 Z1940 70),Z2573⟩,⟨⟨(R u70 Z673 70),Z3719,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u124 Z1421 124),(R (R Z2143 u10 10) u34 34),Z2712⟩,⟨⟨(R (R Z919 u3 3) u17 17),Z4015,(R (R Z919 u3 3) u17 17),(R (R Z919 u3 3) u17 17)⟩,(R u63 Z1552 63),Z2267,Z2845⟩,⟨⟨(R u70 Z1093 70),Z4088,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,(R u63 Z2396 63),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R Z522 u67 67),Z3500,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1334,(R u71 Z1991 71),Z2616⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,Z2170,Z2750⟩,⟨⟨(R Z950 u67 67),Z4033,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u64 Z1603 64),Z2309,Z2891⟩,⟨⟨(R u71 Z1144 71),Z4107,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u67 67),Z2435,(R u57 Z3124 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u64 (R u63 Z3219 63) 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1204,Z4133,Z1204,Z1204⟩,Z1840,(R Z2484 u128 128)⟩,⟨⟨Z568,Z3574,Z568,Z568⟩,Z1375,Z2048,Z2653⟩,⟨⟨(R u65 Z821 65),Z3866,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,(R Z2221 u123 123),Z2793⟩,⟨⟨Z996,Z4055,Z996,Z996⟩,(R u65 Z1673 65),Z2357,(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z417,Z3322,Z417,Z417⟩,⟨(R u121 Z1257 121),Z4156,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1883,(R u121 Z2532 121)⟩,⟨⟨Z616,Z3656,Z616,Z616⟩,Z1407,(R u121 Z2104 121),Z2683⟩,⟨⟨Z884,(R u2 Z3911 2),Z884,Z884⟩,Z1529,Z2253,Z2818⟩,⟨⟨Z1041,Z4073,Z1041,Z1041⟩,Z1731,Z2377,(R u57 Z2952 57)⟩⟩,⟨⟨⟨Z481,Z3425,Z481,Z481⟩,Z1306,(R u70 Z1947 70),Z2583⟩,⟨⟨(R u70 Z679 70),Z3733,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1431,Z2148,Z2728⟩,⟨⟨Z928,Z4019,Z928,Z928⟩,Z1565,Z2276,(R Z2857 u127 127)⟩,⟨⟨(R u70 Z1100 70),Z4093,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1775,Z2409,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z527,Z3509,Z527,Z527⟩,Z1344,(R u71 Z1999 71),Z2623⟩,⟨⟨Z739,Z3791,Z739,Z739⟩,Z1466,Z2191,Z2754⟩,⟨⟨(R Z973 u18 18),Z4037,(R Z973 u18 18),(R Z973 u18 18)⟩,Z1615,Z2316,Z2901⟩,⟨⟨(R u71 Z1152 71),Z4113,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1822 u4 4) u34 34),(R u64 Z2449 64),(R u121 Z3148 121)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z312 71),(R u64 (R u63 Z3266 63) 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1213 u72 72),Z4138,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1846,Z2488⟩,⟨⟨Z575,Z3579,Z575,Z575⟩,Z1380,(R Z2060 u72 72),Z2660⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,Z2225,Z2800⟩,⟨⟨Z1001,Z4059,Z1001,Z1001⟩,(R u65 Z1681 65),Z2361,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z454,Z3333,Z454,Z454⟩,Z1263,Z1890,(R Z2563 u18 18)⟩,⟨⟨Z625,Z3707,Z625,Z625⟩,Z1412,Z2112,(R u124 Z2687 124)⟩,⟨⟨(R Z894 u66 66),(R u2 Z3919 2),(R Z894 u66 66),(R Z894 u66 66)⟩,Z1533,(R u124 Z2259 124),(R u63 Z2823 63)⟩,⟨⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1742 u66 66),Z2381,(R u57 Z2956 57)⟩⟩,⟨⟨⟨Z506,Z3436,Z506,Z506⟩,(R Z1317 u122 122),Z1952,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z701 7),Z3759,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1444,Z2156,Z2736⟩,⟨⟨Z935,Z4023,Z935,Z935⟩,(R Z1582 u127 127),Z2291,Z2862⟩,⟨⟨(R u7 Z1113 7),Z4097,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,Z2415,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z550 u10 10),Z3517,(R Z550 u10 10),(R Z550 u10 10)⟩,Z1348,(R u71 Z2004 71),Z2630⟩,⟨⟨Z769,Z3805,Z769,Z769⟩,Z1476,Z2198,Z2780⟩,⟨⟨(R (R Z977 u4 4) u18 18),Z4041,(R (R Z977 u4 4) u18 18),(R (R Z977 u4 4) u18 18)⟩,Z1621,Z2323,Z2908⟩,⟨⟨Z1158,Z4117,Z1158,Z1158⟩,Z1826,Z2457,Z3158⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835506 ok1835506)
